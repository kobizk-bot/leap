//! Random-access binary layout for `artifact::Section::Constants`:
//! - Section-local tables of names, levels, level lists, literals, metadata maps and expression nodes.
//! - Names of exported declarations, `wf` and `structural` entries are interned first so `Zygote::install` reads only
//!   the directory header and name table prefix without touching constant bodies or expression nodes.
//! - Expression nodes are partitioned with all non-proof nodes first (`0..num_non_proof_nodes`) and theorem-proof-only
//!   nodes second (`num_non_proof_nodes..num_total_nodes`), so decoding types and definitions never faults in proof pages.
//! - Each constant, `WfEqnInfo`, and `StructuralEqnInfo` has an O(1) offset for on-demand decoding in a lane.
use crate::env::{Block, Const, Env, Hints, Kind, LazyExpr, RecRule, Store, StructuralEqnInfo, WfEqnInfo};
use crate::expr::{E, Expr, KV, KVal, Node, ProjIndex};
use crate::level::{LNode, Level, LevelStore, Levels};
use crate::name::{Name, Part};
use bytemuck::{Pod, Zeroable};
use num_bigint::{BigInt, BigUint, Sign};
use rustc_hash::FxHashMap;

/// The type, or value, of a constant [`ConstSection::decode_const_shell`] decoded: no term.
pub(crate) const UNDECODED_TYPE: Expr = Expr(u32::MAX);

pub(crate) const MAGIC: &[u8; 8] = b"leapcst\0";
const VERSION: u32 = 1;
const HEADER_LEN: usize = 128;

#[inline]
pub(crate) fn is_const_section(bytes: &[u8]) -> bool {
    bytes.len() >= 8 && &bytes[..8] == MAGIC
}

#[repr(C)]
#[derive(Clone, Copy, Pod, Zeroable)]
struct LocalName {
    pre: u32,
    num: u32,
    val: u64,
}

#[repr(C)]
#[derive(Clone, Copy, Pod, Zeroable)]
struct LocalLevel {
    tag: u32,
    a: u32,
    b: u32,
}

/// Per-module decode memo in a lane: caches section-local IDs already interned into the lane's `Store` so multiple
/// constants decoded from one artifact share common names, levels and subterms without scanning the whole module.
#[derive(Default)]
pub(crate) struct DecodeMemo {
    pub(crate) names: MemoMap<Name>,
    pub(crate) levels: MemoMap<Level>,
    pub(crate) level_lists: MemoMap<Levels>,
    pub(crate) bignats: MemoMap<u32>,
    pub(crate) strs: MemoMap<u32>,
    pub(crate) kvs: MemoMap<KV>,
    pub(crate) exprs: MemoMap<Expr>,
}

impl DecodeMemo {
    /// In a forked lane: what the memo holds becomes a base the lane only reads (its pages stay the zygote's), and the
    /// lane's own entries go into tables of its own.
    pub(crate) fn freeze_for_lane(&mut self) {
        self.names.freeze();
        self.levels.freeze();
        self.level_lists.freeze();
        self.bignats.freeze();
        self.strs.freeze();
        self.kvs.freeze();
        self.exprs.freeze();
    }
}

/// A memo table by section-local ID: a read-only base a lane inherited, and the entries made since.
pub(crate) struct MemoMap<V> {
    base: Option<std::rc::Rc<FxHashMap<u32, V>>>,
    own: FxHashMap<u32, V>,
}

impl<V> Default for MemoMap<V> {
    fn default() -> Self { Self { base: None, own: FxHashMap::default() } }
}

impl<V> MemoMap<V> {
    pub(crate) fn get(&self, id: &u32) -> Option<&V> {
        self.own.get(id).or_else(|| self.base.as_ref()?.get(id))
    }
    pub(crate) fn contains_key(&self, id: &u32) -> bool {
        self.get(id).is_some()
    }
    pub(crate) fn insert(&mut self, id: u32, v: V) {
        self.own.insert(id, v);
    }
    /// The entries so far become the base, read and never written again. A memo is frozen once, in its lane.
    fn freeze(&mut self) {
        assert!(self.base.is_none(), "a decode memo frozen twice");
        self.base = Some(std::rc::Rc::new(std::mem::take(&mut self.own)));
    }
}

impl<V> std::ops::Index<&u32> for MemoMap<V> {
    type Output = V;
    fn index(&self, id: &u32) -> &V {
        self.get(id).expect("a memoized section ID")
    }
}

/// Callbacks for interning decoded values into a `Store` (either `&mut Store` for eager full-module decode or `&Store`
/// via interior-mutable persisted segments for lazy decode in a lane).
pub(crate) trait InternSink {
    fn intern_name_str(&mut self, pre: Name, s: &str) -> Name;
    fn intern_name_num(&mut self, pre: Name, k: u64) -> Name;
    fn intern_level(&mut self, node: LNode) -> Level;
    fn intern_level_list(&mut self, ls: &[Level]) -> Levels;
    fn intern_bignat(&mut self, n: BigUint) -> u32;
    fn intern_str(&mut self, s: Box<str>) -> u32;
    fn intern_kv(&mut self, entries: Box<[(Name, KVal)]>) -> KV;
    fn intern_node(&mut self, node: Node) -> Expr;
    fn rename_decl(&self, name: Name) -> Name { name }
}

struct Writer<'a> {
    st: &'a Store,
    name_map: FxHashMap<Name, u32>,
    names: Vec<LocalName>,
    sym_map: FxHashMap<u32, u32>,
    sym_ends: Vec<u32>,
    sym_bytes: Vec<u8>,

    level_map: FxHashMap<Level, u32>,
    levels: Vec<LocalLevel>,
    level_list_map: FxHashMap<Levels, u32>,
    level_lists: Vec<[u32; 2]>,
    level_list_data: Vec<u32>,

    bignat_map: FxHashMap<u32, u32>,
    bignat_offsets: Vec<u32>,
    bignat_bytes: Vec<u8>,

    str_map: FxHashMap<u32, u32>,
    str_offsets: Vec<u32>,
    str_bytes: Vec<u8>,

    kv_map: FxHashMap<KV, u32>,
    kv_offsets: Vec<u32>,
    kv_bytes: Vec<u8>,

    expr_map: FxHashMap<Expr, u32>,
    nodes: Vec<Node>,
    name_chain: Vec<Name>,
    level_stack: Vec<(Level, bool)>,
    expr_stack: Vec<(Expr, bool)>,
}

impl<'a> Writer<'a> {
    fn new(st: &'a Store, const_hint: usize) -> Self {
        let name_cap = const_hint.saturating_mul(4).max(32);
        let expr_cap = const_hint.saturating_mul(16).max(64);
        let mut w = Self {
            st,
            name_map: FxHashMap::with_capacity_and_hasher(name_cap, Default::default()),
            names: { let mut v = Vec::with_capacity(name_cap); v.push(LocalName { pre: 0, num: 0, val: 0 }); v },
            sym_map: FxHashMap::with_capacity_and_hasher(name_cap, Default::default()),
            sym_ends: Vec::with_capacity(name_cap),
            sym_bytes: Vec::with_capacity(name_cap * 8),
            level_map: FxHashMap::default(),
            levels: vec![LocalLevel { tag: 0, a: 0, b: 0 }],
            level_list_map: FxHashMap::default(),
            level_lists: vec![[0, 0]],
            level_list_data: Vec::new(),
            bignat_map: FxHashMap::default(),
            bignat_offsets: Vec::new(),
            bignat_bytes: Vec::new(),
            str_map: FxHashMap::default(),
            str_offsets: Vec::new(),
            str_bytes: Vec::new(),
            kv_map: FxHashMap::default(),
            kv_offsets: Vec::new(),
            kv_bytes: Vec::new(),
            expr_map: FxHashMap::with_capacity_and_hasher(expr_cap, Default::default()),
            nodes: Vec::with_capacity(expr_cap),
            name_chain: Vec::with_capacity(16),
            level_stack: Vec::with_capacity(16),
            expr_stack: Vec::with_capacity(256),
        };
        w.name_map.insert(Name::ANON, 0);
        w.level_map.insert(LevelStore::ZERO, 0);
        w.level_list_map.insert(Levels(0), 0);
        w
    }

    fn sym(&mut self, sym_id: u32) -> u32 {
        if let Some(&local) = self.sym_map.get(&sym_id) {
            return local;
        }
        let s = self.st.names.sym_str(sym_id);
        self.sym_bytes.extend_from_slice(s.as_bytes());
        let local = u32::try_from(self.sym_ends.len()).expect("local symbol count");
        self.sym_ends.push(u32::try_from(self.sym_bytes.len()).expect("symbol bytes under 4 GiB"));
        self.sym_map.insert(sym_id, local);
        local
    }

    fn name(&mut self, n: Name) -> u32 {
        if let Some(&local) = self.name_map.get(&n) {
            return local;
        }
        let base = self.name_chain.len();
        let mut cur = n;
        let mut pre = loop {
            if let Some(&p) = self.name_map.get(&cur) {
                break p;
            }
            self.name_chain.push(cur);
            cur = self.st.names.prefix(cur);
        };
        while self.name_chain.len() > base {
            let cur = self.name_chain.pop().unwrap();
            let entry = match self.st.names.part(cur) {
                Part::Str(s) => LocalName { pre, num: 0, val: u64::from(self.sym(s)) },
                Part::Num(k) => LocalName { pre, num: 1, val: k },
            };
            let local = u32::try_from(self.names.len()).expect("local name count");
            self.names.push(entry);
            self.name_map.insert(cur, local);
            pre = local;
        }
        pre
    }

    fn level(&mut self, l: Level) -> u32 {
        if let Some(&local) = self.level_map.get(&l) {
            return local;
        }
        let base = self.level_stack.len();
        self.level_stack.push((l, false));
        while self.level_stack.len() > base {
            let (x, ready) = self.level_stack.pop().unwrap();
            if self.level_map.contains_key(&x) {
                continue;
            }
            let node = self.st.lv.get(x);
            if !ready {
                match node {
                    LNode::Succ(a) => {
                        self.level_stack.push((x, true));
                        self.level_stack.push((a, false));
                        continue;
                    }
                    LNode::Max(a, b) | LNode::IMax(a, b) => {
                        self.level_stack.push((x, true));
                        self.level_stack.push((b, false));
                        self.level_stack.push((a, false));
                        continue;
                    }
                    LNode::Zero | LNode::Param(_) => {}
                    LNode::MVar(_) => panic!("a module's output mentions a universe metavariable"),
                }
            }
            let entry = match node {
                LNode::Zero => unreachable!("zero is level 0"),
                LNode::Succ(a) => LocalLevel { tag: 1, a: self.level_map[&a], b: 0 },
                LNode::Max(a, b) => LocalLevel { tag: 2, a: self.level_map[&a], b: self.level_map[&b] },
                LNode::IMax(a, b) => LocalLevel { tag: 3, a: self.level_map[&a], b: self.level_map[&b] },
                LNode::Param(n) => LocalLevel { tag: 4, a: self.name(n), b: 0 },
                LNode::MVar(_) => unreachable!(),
            };
            let local = u32::try_from(self.levels.len()).expect("local level count");
            self.levels.push(entry);
            self.level_map.insert(x, local);
        }
        self.level_map[&l]
    }

    fn level_list(&mut self, us: Levels) -> u32 {
        if let Some(&local) = self.level_list_map.get(&us) {
            return local;
        }
        let ls: Vec<u32> = self.st.lv.list_get(us).iter().map(|&l| self.level(l)).collect();
        let start = u32::try_from(self.level_list_data.len()).expect("level list data");
        let len = u32::try_from(ls.len()).expect("level list len");
        self.level_list_data.extend_from_slice(&ls);
        let local = u32::try_from(self.level_lists.len()).expect("local level list count");
        self.level_lists.push([start, len]);
        self.level_list_map.insert(us, local);
        local
    }

    fn bignat(&mut self, i: u32) -> u32 {
        if let Some(&local) = self.bignat_map.get(&i) {
            return local;
        }
        let bytes = self.st.ex.bignats[i as usize].to_bytes_le();
        let off = u32::try_from(self.bignat_bytes.len()).expect("bignat bytes");
        self.bignat_bytes.extend_from_slice(&(bytes.len() as u32).to_le_bytes());
        self.bignat_bytes.extend_from_slice(&bytes);
        let local = u32::try_from(self.bignat_offsets.len()).expect("local bignat count");
        self.bignat_offsets.push(off);
        self.bignat_map.insert(i, local);
        local
    }

    fn str_lit(&mut self, i: u32) -> u32 {
        if let Some(&local) = self.str_map.get(&i) {
            return local;
        }
        let bytes = self.st.ex.strs[i as usize].as_bytes();
        let off = u32::try_from(self.str_bytes.len()).expect("str bytes");
        self.str_bytes.extend_from_slice(&(bytes.len() as u32).to_le_bytes());
        self.str_bytes.extend_from_slice(bytes);
        let local = u32::try_from(self.str_offsets.len()).expect("local str count");
        self.str_offsets.push(off);
        self.str_map.insert(i, local);
        local
    }

    fn kv(&mut self, kv: KV) -> u32 {
        if let Some(&local) = self.kv_map.get(&kv) {
            return local;
        }
        let entries = self.st.ex.kvs[kv.0 as usize].to_vec();
        let keys: Vec<(u32, u32)> = entries.iter().map(|(k, v)| {
            (self.name(*k), if let KVal::Name(n) = v { self.name(*n) } else { 0 })
        }).collect();
        let off = u32::try_from(self.kv_bytes.len()).expect("kv bytes");
        let push_u32 = |buf: &mut Vec<u8>, x: u32| buf.extend_from_slice(&x.to_le_bytes());
        push_u32(&mut self.kv_bytes, entries.len() as u32);
        for ((_, val), (k, n)) in entries.iter().zip(keys) {
            push_u32(&mut self.kv_bytes, k);
            match val {
                KVal::Str(s) => {
                    self.kv_bytes.push(0);
                    push_u32(&mut self.kv_bytes, s.len() as u32);
                    self.kv_bytes.extend_from_slice(s.as_bytes());
                }
                KVal::Bool(b) => {
                    self.kv_bytes.push(1);
                    self.kv_bytes.push(*b as u8);
                }
                KVal::Name(_) => {
                    self.kv_bytes.push(2);
                    push_u32(&mut self.kv_bytes, n);
                }
                KVal::Nat(x) => {
                    let bs = x.to_bytes_le();
                    self.kv_bytes.push(3);
                    push_u32(&mut self.kv_bytes, bs.len() as u32);
                    self.kv_bytes.extend_from_slice(&bs);
                }
                KVal::Int(x) => {
                    let bs = x.magnitude().to_bytes_le();
                    self.kv_bytes.push(4);
                    self.kv_bytes.push((x.sign() == Sign::Minus) as u8);
                    push_u32(&mut self.kv_bytes, bs.len() as u32);
                    self.kv_bytes.extend_from_slice(&bs);
                }
                KVal::Syntax(s) => {
                    let bs = bincode::serialize(s).expect("serialize syntax");
                    self.kv_bytes.push(5);
                    push_u32(&mut self.kv_bytes, bs.len() as u32);
                    self.kv_bytes.extend_from_slice(&bs);
                }
            }
        }
        let local = u32::try_from(self.kv_offsets.len()).expect("local kv count");
        self.kv_offsets.push(off);
        self.kv_map.insert(kv, local);
        local
    }

    fn expr(&mut self, e: Expr) -> u32 {
        if let Some(&local) = self.expr_map.get(&e) {
            return local;
        }
        self.expr_stack.clear();
        self.expr_stack.push((e, false));
        while let Some((x, ready)) = self.expr_stack.pop() {
            if self.expr_map.contains_key(&x) {
                continue;
            }
            let node = self.st.ex.get(x);
            if !ready {
                match node {
                    E::App(f, a) => {
                        self.expr_stack.push((x, true));
                        self.expr_stack.push((a, false));
                        self.expr_stack.push((f, false));
                        continue;
                    }
                    E::Lam(_, _, t, b) | E::Pi(_, _, t, b) => {
                        self.expr_stack.push((x, true));
                        self.expr_stack.push((b, false));
                        self.expr_stack.push((t, false));
                        continue;
                    }
                    E::Let(_, t, v, b, _) => {
                        self.expr_stack.push((x, true));
                        self.expr_stack.push((b, false));
                        self.expr_stack.push((v, false));
                        self.expr_stack.push((t, false));
                        continue;
                    }
                    E::Proj(_, _, y) | E::MData(_, y) => {
                        self.expr_stack.push((x, true));
                        self.expr_stack.push((y, false));
                        continue;
                    }
                    _ => {}
                }
            }
            let local_e = match node {
                E::BVar(i) => E::BVar(i),
                E::Nat(k) => E::Nat(k),
                E::BigNat(i) => E::BigNat(self.bignat(i)),
                E::Str(i) => E::Str(self.str_lit(i)),
                E::Sort(l) => E::Sort(Level(self.level(l))),
                E::Const(n, us) => E::Const(Name(self.name(n)), Levels(self.level_list(us))),
                E::App(f, a) => E::App(Expr(self.expr_map[&f]), Expr(self.expr_map[&a])),
                E::Lam(n, bi, t, b) => E::Lam(Name(self.name(n)), bi, Expr(self.expr_map[&t]), Expr(self.expr_map[&b])),
                E::Pi(n, bi, t, b) => E::Pi(Name(self.name(n)), bi, Expr(self.expr_map[&t]), Expr(self.expr_map[&b])),
                E::Let(n, t, v, b, nd) => E::Let(Name(self.name(n)), Expr(self.expr_map[&t]), Expr(self.expr_map[&v]), Expr(self.expr_map[&b]), nd),
                E::Proj(s, idx, y) => {
                    let s = Name(self.name(s));
                    let idx = match idx {
                        ProjIndex::Small(i) => ProjIndex::Small(i),
                        ProjIndex::Big(i) => ProjIndex::Big(self.bignat(i)),
                    };
                    E::Proj(s, idx, Expr(self.expr_map[&y]))
                }
                E::MData(kv, y) => E::MData(KV(self.kv(kv)), Expr(self.expr_map[&y])),
                E::FVar(_) | E::MVar(_) => panic!("a module's output mentions a free variable or a metavariable"),
            };
            let local = u32::try_from(self.nodes.len()).expect("local node count");
            self.nodes.push(Node::of(local_e));
            self.expr_map.insert(x, local);
        }
        self.expr_map[&e]
    }
}

fn push_u32(out: &mut Vec<u8>, x: u32) {
    out.extend_from_slice(&x.to_le_bytes());
}

fn push_u32s(out: &mut Vec<u8>, xs: &[u32]) {
    push_u32(out, u32::try_from(xs.len()).expect("slice len"));
    for &x in xs {
        push_u32(out, x);
    }
}

fn push_fixed_params(out: &mut Vec<u8>, perms: &[Vec<Option<u32>>], rev_deps: &[Vec<Vec<u32>>]) {
    push_u32(out, perms.len() as u32);
    for perm in perms {
        push_u32(out, perm.len() as u32);
        for k in perm {
            push_u32(out, k.map_or(0, |k| k + 1));
        }
    }
    push_u32(out, rev_deps.len() as u32);
    for deps in rev_deps {
        push_u32(out, deps.len() as u32);
        for dep in deps {
            push_u32(out, dep.len() as u32);
            for &k in dep {
                push_u32(out, k);
            }
        }
    }
}

fn pad(out: &mut Vec<u8>, align: usize) {
    let n = out.len().next_multiple_of(align);
    out.resize(n, 0);
}

/// Encode a module's constants, `wf`, and `structural` equation sources into the random-access binary layout.
pub(crate) fn write(st: &Store, cs: &[&Const], env: &Env) -> Vec<u8> {
    let mut w = Writer::new(st, cs.len());

    // Pass 0: intern declaration, wf, and structural names first so `Zygote::install` touches only the name prefix.
    let const_meta: Vec<[u32; 2]> = cs.iter().map(|c| [w.name(c.name), c.lparams.len() as u32]).collect();
    let mut wf_entries: Vec<(u32, &WfEqnInfo)> = Vec::new();
    let mut structural_entries: Vec<(u32, &StructuralEqnInfo)> = Vec::new();
    for c in cs {
        if let Some(info) = env.wf_get(st, c.name) {
            wf_entries.push((w.name(c.name), info));
        }
        if let Some(info) = env.structural_get(st, c.name) {
            structural_entries.push((w.name(c.name), info));
        }
    }
    let wf_names: Vec<u32> = wf_entries.iter().map(|&(n, _)| n).collect();
    let structural_names: Vec<u32> = structural_entries.iter().map(|&(n, _)| n).collect();

    // Pass 1: non-proof fields of every constant, plus wf and structural terms.
    struct PreConst {
        name: u32,
        lparams: Vec<u32>,
        ty: u32,
        unsafe_: bool,
        kind: PreKind,
    }
    enum PreKind {
        Axiom,
        Def { value: u32, hints: Hints, all: Vec<u32>, partial: bool },
        Thm { value_expr: Expr, all: Vec<u32> },
        Opaque { value: u32, all: Vec<u32> },
        Quot(u8),
        Induct { nparams: u32, nindices: u32, all: Vec<u32>, ctors: Vec<u32>, is_rec: bool, reflexive: bool, nnested: u32 },
        Ctor { induct: u32, cidx: u32, nparams: u32, nfields: u32 },
        Rec { all: Vec<u32>, nparams: u32, nindices: u32, nmotives: u32, nminors: u32, rules: Vec<(u32, u32, u32)>, k: bool },
    }

    let block_names = |w: &mut Writer, b: &Block| -> Vec<u32> {
        match b {
            Block::Alone => Vec::new(),
            Block::Mutual(all) => all.iter().map(|&n| w.name(n)).collect(),
        }
    };

    let mut pre_consts = Vec::with_capacity(cs.len());
    for (&c, &[name, _]) in cs.iter().zip(&const_meta) {
        let lparams: Vec<u32> = c.lparams.iter().map(|&n| w.name(n)).collect();
        let ty = w.expr(c.ty);
        let kind = match &c.kind {
            Kind::Axiom => PreKind::Axiom,
            Kind::Def { value, hints, all, partial } => PreKind::Def {
                value: w.expr(*value), hints: *hints, all: block_names(&mut w, all), partial: *partial,
            },
            Kind::Thm { value, all } => PreKind::Thm {
                value_expr: env.thm_value(st, value).expect("completed theorem in artifact"), all: block_names(&mut w, all),
            },
            Kind::Opaque { value, all } => PreKind::Opaque {
                value: w.expr(*value), all: block_names(&mut w, all),
            },
            Kind::Quot(k) => PreKind::Quot(*k),
            Kind::Induct { nparams, nindices, all, ctors, is_rec, reflexive, nnested } => PreKind::Induct {
                nparams: *nparams, nindices: *nindices,
                all: all.iter().map(|&n| w.name(n)).collect(),
                ctors: ctors.iter().map(|&n| w.name(n)).collect(),
                is_rec: *is_rec, reflexive: *reflexive, nnested: *nnested,
            },
            Kind::Ctor { induct, cidx, nparams, nfields } => PreKind::Ctor {
                induct: w.name(*induct), cidx: *cidx, nparams: *nparams, nfields: *nfields,
            },
            Kind::Rec { all, nparams, nindices, nmotives, nminors, rules, k } => PreKind::Rec {
                all: all.iter().map(|&n| w.name(n)).collect(),
                nparams: *nparams, nindices: *nindices, nmotives: *nmotives, nminors: *nminors,
                rules: rules.iter().map(|r| (w.name(r.ctor), r.nfields, w.expr(r.rhs))).collect(),
                k: *k,
            },
        };
        pre_consts.push(PreConst { name, lparams, ty, unsafe_: c.unsafe_, kind });
    }

    let mut rec_eqns = Vec::new();
    let mut wf_offsets = Vec::with_capacity(wf_entries.len());
    for (name, info) in wf_entries {
        let lparams: Vec<u32> = info.lparams.iter().map(|&n| w.name(n)).collect();
        let ty = w.expr(info.ty);
        let value = w.expr(info.value);
        let decl_names: Vec<u32> = info.decl_names.iter().map(|&n| w.name(n)).collect();
        let non_rec = w.name(info.non_rec);
        wf_offsets.push(u32::try_from(rec_eqns.len()).expect("rec_eqns size"));
        push_u32(&mut rec_eqns, name);
        push_u32s(&mut rec_eqns, &lparams);
        push_u32(&mut rec_eqns, ty);
        push_u32(&mut rec_eqns, value);
        push_u32s(&mut rec_eqns, &decl_names);
        push_u32(&mut rec_eqns, non_rec);
        push_u32(&mut rec_eqns, info.num_fixed);
        push_fixed_params(&mut rec_eqns, &info.perms, &info.rev_deps);
    }

    let mut structural_offsets = Vec::with_capacity(structural_entries.len());
    for (name, info) in structural_entries {
        let lparams: Vec<u32> = info.lparams.iter().map(|&n| w.name(n)).collect();
        let ty = w.expr(info.ty);
        let value = w.expr(info.value);
        let decl_names: Vec<u32> = info.decl_names.iter().map(|&n| w.name(n)).collect();
        structural_offsets.push(u32::try_from(rec_eqns.len()).expect("rec_eqns size"));
        push_u32(&mut rec_eqns, name);
        push_u32s(&mut rec_eqns, &lparams);
        push_u32(&mut rec_eqns, ty);
        push_u32(&mut rec_eqns, value);
        push_u32s(&mut rec_eqns, &decl_names);
        push_u32(&mut rec_eqns, info.rec_arg_pos);
        push_u32(&mut rec_eqns, info.num_fixed);
        push_fixed_params(&mut rec_eqns, &info.perms, &info.rev_deps);
    }

    let num_non_proof_nodes = u32::try_from(w.nodes.len()).expect("node count");

    // Pass 2: theorem proof values (exclusively proof-only nodes land at indices >= num_non_proof_nodes).
    let mut const_records = Vec::new();
    let mut const_offsets = Vec::with_capacity(pre_consts.len());
    for pc in pre_consts {
        let thm_val = if let PreKind::Thm { value_expr, .. } = &pc.kind { Some(w.expr(*value_expr)) } else { None };
        const_offsets.push(u32::try_from(const_records.len()).expect("const_records size"));
        push_u32(&mut const_records, pc.name);
        push_u32s(&mut const_records, &pc.lparams);
        push_u32(&mut const_records, pc.ty);
        let unsafe_bit = u32::from(pc.unsafe_) << 8;
        match pc.kind {
            PreKind::Axiom => {
                push_u32(&mut const_records, 0 | unsafe_bit);
            }
            PreKind::Def { value, hints, all, partial } => {
                let (hkind, hval) = match hints {
                    Hints::Opaque => (0u32, 0u32),
                    Hints::Abbrev => (1u32, 0u32),
                    Hints::Regular(h) => (2u32, h),
                };
                push_u32(&mut const_records, 1 | unsafe_bit | (u32::from(partial) << 9) | (hkind << 10));
                push_u32(&mut const_records, value);
                if hkind == 2 {
                    push_u32(&mut const_records, hval);
                }
                push_u32s(&mut const_records, &all);
            }
            PreKind::Thm { all, .. } => {
                push_u32(&mut const_records, 2 | unsafe_bit);
                push_u32(&mut const_records, thm_val.unwrap());
                push_u32s(&mut const_records, &all);
            }
            PreKind::Opaque { value, all } => {
                push_u32(&mut const_records, 3 | unsafe_bit);
                push_u32(&mut const_records, value);
                push_u32s(&mut const_records, &all);
            }
            PreKind::Quot(k) => {
                push_u32(&mut const_records, 4 | unsafe_bit | (u32::from(k) << 16));
            }
            PreKind::Induct { nparams, nindices, all, ctors, is_rec, reflexive, nnested } => {
                push_u32(&mut const_records, 5 | unsafe_bit | (u32::from(is_rec) << 9) | (u32::from(reflexive) << 10));
                push_u32(&mut const_records, nparams);
                push_u32(&mut const_records, nindices);
                push_u32(&mut const_records, nnested);
                push_u32s(&mut const_records, &all);
                push_u32s(&mut const_records, &ctors);
            }
            PreKind::Ctor { induct, cidx, nparams, nfields } => {
                push_u32(&mut const_records, 6 | unsafe_bit);
                push_u32(&mut const_records, induct);
                push_u32(&mut const_records, cidx);
                push_u32(&mut const_records, nparams);
                push_u32(&mut const_records, nfields);
            }
            PreKind::Rec { all, nparams, nindices, nmotives, nminors, rules, k } => {
                push_u32(&mut const_records, 7 | unsafe_bit | (u32::from(k) << 9));
                push_u32(&mut const_records, nparams);
                push_u32(&mut const_records, nindices);
                push_u32(&mut const_records, nmotives);
                push_u32(&mut const_records, nminors);
                push_u32s(&mut const_records, &all);
                push_u32(&mut const_records, rules.len() as u32);
                for (ctor, nfields, rhs) in rules {
                    push_u32(&mut const_records, ctor);
                    push_u32(&mut const_records, nfields);
                    push_u32(&mut const_records, rhs);
                }
            }
        }
    }

    let mut out = vec![0u8; HEADER_LEN];
    let emit = |out: &mut Vec<u8>, align: usize, data: &[u8]| -> u32 {
        pad(out, align);
        let off = u32::try_from(out.len()).expect("constants section under 4 GiB");
        out.extend_from_slice(data);
        off
    };

    let off_const_names = emit(&mut out, 4, bytemuck::cast_slice(&const_meta));
    let off_wf_names = emit(&mut out, 4, bytemuck::cast_slice(&wf_names));
    let off_structural_names = emit(&mut out, 4, bytemuck::cast_slice(&structural_names));
    let off_name_nodes = emit(&mut out, 8, bytemuck::cast_slice(&w.names));
    let off_sym_ends = emit(&mut out, 4, bytemuck::cast_slice(&w.sym_ends));
    let off_sym_bytes = emit(&mut out, 4, &w.sym_bytes);

    let off_const_offsets = emit(&mut out, 4, bytemuck::cast_slice(&const_offsets));
    let off_const_records = emit(&mut out, 4, &const_records);
    let off_wf_offsets = emit(&mut out, 4, bytemuck::cast_slice(&wf_offsets));
    let off_structural_offsets = emit(&mut out, 4, bytemuck::cast_slice(&structural_offsets));
    let off_rec_eqns = emit(&mut out, 4, &rec_eqns);

    let off_levels = emit(&mut out, 4, bytemuck::cast_slice(&w.levels));
    let off_level_lists = emit(&mut out, 4, bytemuck::cast_slice(&w.level_lists));
    let off_level_list_data = emit(&mut out, 4, bytemuck::cast_slice(&w.level_list_data));

    // Pools blob: bignat_offsets, bignat_bytes, str_offsets, str_bytes, kv_offsets, kv_bytes with a 24-byte subheader.
    let mut pools = Vec::new();
    let mut psub = [0u32; 6];
    pools.resize(24, 0);
    psub[0] = emit(&mut pools, 4, bytemuck::cast_slice(&w.bignat_offsets));
    psub[1] = emit(&mut pools, 4, &w.bignat_bytes);
    psub[2] = emit(&mut pools, 4, bytemuck::cast_slice(&w.str_offsets));
    psub[3] = emit(&mut pools, 4, &w.str_bytes);
    psub[4] = emit(&mut pools, 4, bytemuck::cast_slice(&w.kv_offsets));
    psub[5] = emit(&mut pools, 4, &w.kv_bytes);
    pools[..24].copy_from_slice(bytemuck::cast_slice(&psub));
    let off_pools = emit(&mut out, 4, &pools);

    let off_nodes = emit(&mut out, 4, bytemuck::cast_slice(&w.nodes));
    pad(&mut out, 4);

    // Fill 128-byte header.
    out[0..8].copy_from_slice(MAGIC);
    let header_words: [u32; 30] = [
        VERSION,
        const_meta.len() as u32,
        wf_names.len() as u32,
        structural_names.len() as u32,
        w.names.len() as u32,
        w.sym_ends.len() as u32,
        w.levels.len() as u32,
        w.level_lists.len() as u32,
        w.level_list_data.len() as u32,
        w.bignat_offsets.len() as u32,
        w.str_offsets.len() as u32,
        w.kv_offsets.len() as u32,
        num_non_proof_nodes,
        w.nodes.len() as u32,
        off_const_names,
        off_wf_names,
        off_structural_names,
        off_name_nodes,
        off_sym_ends,
        off_sym_bytes,
        off_const_offsets,
        off_const_records,
        off_wf_offsets,
        off_structural_offsets,
        off_rec_eqns,
        off_levels,
        off_level_lists,
        off_level_list_data,
        off_pools,
        off_nodes,
    ];
    out[8..HEADER_LEN].copy_from_slice(bytemuck::cast_slice(&header_words));
    out
}

/// Validated header offsets of a mapped `Section::Constants` payload, cached once per mapped module.
#[derive(Clone, Copy)]
pub(crate) struct ConstSectionLayout {
    num_consts: usize,
    num_wf: usize,
    num_structural: usize,
    num_names: usize,
    num_syms: usize,
    num_levels: usize,
    num_level_lists: usize,
    num_level_list_data: usize,
    num_bignats: usize,
    num_strs: usize,
    num_kvs: usize,
    num_non_proof_nodes: usize,
    num_total_nodes: usize,
    off_const_names: usize,
    off_wf_names: usize,
    off_structural_names: usize,
    off_name_nodes: usize,
    off_sym_ends: usize,
    off_sym_bytes: usize,
    off_const_offsets: usize,
    off_const_records: usize,
    off_wf_offsets: usize,
    off_structural_offsets: usize,
    off_rec_eqns: usize,
    off_levels: usize,
    off_level_lists: usize,
    off_level_list_data: usize,
    off_pools: usize,
    off_nodes: usize,
}

impl ConstSectionLayout {
    /// Where in a Constants section of `len` bytes, of which `bytes` is a prefix holding its tables, its theorem-proof
    /// nodes begin, which end it.
    pub(crate) fn proof_nodes_at(bytes: &[u8], len: usize) -> Result<usize, String> {
        let s = Self::parse_in(bytes, len)?;
        let end = s.num_total_nodes.checked_mul(size_of::<Node>()).and_then(|n| s.off_nodes.checked_add(n)).ok_or("nodes: overflow")?;
        if end != len { return Err(format!("nodes end at {end}, the section at {len}")); }
        Ok(s.off_nodes + s.num_non_proof_nodes * size_of::<Node>())
    }

    pub(crate) fn parse(bytes: &[u8]) -> Result<Self, String> {
        Self::parse_in(bytes, bytes.len())
    }

    /// How many nodes precede the theorem-proof nodes: those a partial artifact's prefix has.
    pub(crate) fn non_proof_nodes(&self) -> usize {
        self.num_non_proof_nodes
    }

    /// The layout of a partial artifact's Constants section, of `declared_len` bytes, from its prefix `bytes`, which ends
    /// at the section's first theorem-proof node.
    pub(crate) fn parse_prefix(bytes: &[u8], declared_len: usize) -> Result<Self, String> {
        let s = Self::parse_in(bytes, declared_len)?;
        let at = |n: usize| n.checked_mul(size_of::<Node>()).and_then(|n| s.off_nodes.checked_add(n)).ok_or("nodes: overflow");
        if at(s.num_total_nodes)? != declared_len {
            return Err(format!("nodes end at {}, the section at {declared_len}", at(s.num_total_nodes)?));
        }
        if at(s.num_non_proof_nodes)? != bytes.len() {
            return Err(format!("the prefix ends at {}, not at the first proof node {}", bytes.len(), at(s.num_non_proof_nodes)?));
        }
        Ok(s)
    }

    /// The layout of a Constants section of `len` bytes from its first bytes `bytes`: its tables within `bytes`, its nodes
    /// within `len`.
    fn parse_in(bytes: &[u8], len: usize) -> Result<Self, String> {
        if bytes.len() < HEADER_LEN || &bytes[..8] != MAGIC {
            return Err("not a random-access constants section".into());
        }
        let mut w = [0u32; 30];
        for (i, slot) in w.iter_mut().enumerate() {
            let off = 8 + i * 4;
            *slot = u32::from_le_bytes(bytes[off..off + 4].try_into().unwrap());
        }
        if w[0] != VERSION {
            return Err(format!("constants section version {}, expected {VERSION}", w[0]));
        }
        let s = Self {
            num_consts: w[1] as usize,
            num_wf: w[2] as usize,
            num_structural: w[3] as usize,
            num_names: w[4] as usize,
            num_syms: w[5] as usize,
            num_levels: w[6] as usize,
            num_level_lists: w[7] as usize,
            num_level_list_data: w[8] as usize,
            num_bignats: w[9] as usize,
            num_strs: w[10] as usize,
            num_kvs: w[11] as usize,
            num_non_proof_nodes: w[12] as usize,
            num_total_nodes: w[13] as usize,
            off_const_names: w[14] as usize,
            off_wf_names: w[15] as usize,
            off_structural_names: w[16] as usize,
            off_name_nodes: w[17] as usize,
            off_sym_ends: w[18] as usize,
            off_sym_bytes: w[19] as usize,
            off_const_offsets: w[20] as usize,
            off_const_records: w[21] as usize,
            off_wf_offsets: w[22] as usize,
            off_structural_offsets: w[23] as usize,
            off_rec_eqns: w[24] as usize,
            off_levels: w[25] as usize,
            off_level_lists: w[26] as usize,
            off_level_list_data: w[27] as usize,
            off_pools: w[28] as usize,
            off_nodes: w[29] as usize,
        };
        let within = |limit: usize| move |off: usize, count: usize, elem: usize, what: &str| -> Result<(), String> {
            let end = count.checked_mul(elem).and_then(|n| off.checked_add(n)).ok_or_else(|| format!("{what}: overflow"))?;
            if end > limit { return Err(format!("{what}: past end of section")); }
            Ok(())
        };
        let check = within(bytes.len());
        check(s.off_const_names, s.num_consts, 8, "const_names")?;
        check(s.off_wf_names, s.num_wf, 4, "wf_names")?;
        check(s.off_structural_names, s.num_structural, 4, "structural_names")?;
        check(s.off_name_nodes, s.num_names, size_of::<LocalName>(), "name_nodes")?;
        check(s.off_sym_ends, s.num_syms, 4, "sym_ends")?;
        check(s.off_const_offsets, s.num_consts, 4, "const_offsets")?;
        check(s.off_wf_offsets, s.num_wf, 4, "wf_offsets")?;
        check(s.off_structural_offsets, s.num_structural, 4, "structural_offsets")?;
        check(s.off_levels, s.num_levels, size_of::<LocalLevel>(), "levels")?;
        check(s.off_level_lists, s.num_level_lists, 8, "level_lists")?;
        check(s.off_level_list_data, s.num_level_list_data, 4, "level_list_data")?;
        check(s.off_pools, 6, 4, "pools")?;
        within(len)(s.off_nodes, s.num_total_nodes, size_of::<Node>(), "nodes")?;
        if s.num_non_proof_nodes > s.num_total_nodes {
            return Err("non_proof_nodes exceeds total_nodes".into());
        }
        Ok(s)
    }
}

/// Zero-copy view over a mapped `Section::Constants` payload.
#[derive(Clone, Copy)]
pub(crate) struct ConstSection<'a> {
    bytes: &'a [u8],
    layout: ConstSectionLayout,
}

impl std::ops::Deref for ConstSection<'_> {
    type Target = ConstSectionLayout;
    #[inline]
    fn deref(&self) -> &ConstSectionLayout {
        &self.layout
    }
}

struct Cursor<'a>(&'a [u8], usize);

/// A constant record's head ([`ConstSection::record_head`]).
struct RecordHead<'a> {
    name: u32,
    lparams: Cursor<'a>,
    ty: u32,
    flags: u32,
    rest: Cursor<'a>,
}

impl<'a> Cursor<'a> {
    #[inline]
    fn u32(&mut self) -> u32 {
        let x = u32::from_le_bytes(self.0[self.1..self.1 + 4].try_into().unwrap());
        self.1 += 4;
        x
    }
    #[inline]
    fn byte(&mut self) -> u8 {
        let x = self.0[self.1];
        self.1 += 1;
        x
    }
    #[inline]
    fn take(&mut self, n: usize) -> &'a [u8] {
        let s = &self.0[self.1..self.1 + n];
        self.1 += n;
        s
    }
    fn u32s(&mut self) -> Vec<u32> {
        let n = self.u32() as usize;
        (0..n).map(|_| self.u32()).collect()
    }
    fn fixed_params(&mut self) -> (Vec<Vec<Option<u32>>>, Vec<Vec<Vec<u32>>>) {
        let perms = (0..self.u32()).map(|_| (0..self.u32()).map(|_| self.u32().checked_sub(1)).collect()).collect();
        let rev_deps = (0..self.u32()).map(|_| (0..self.u32()).map(|_| (0..self.u32()).map(|_| self.u32()).collect()).collect()).collect();
        (perms, rev_deps)
    }
}

impl<'a> ConstSection<'a> {
    pub(crate) fn parse(bytes: &'a [u8]) -> Result<Self, String> {
        Ok(Self { bytes, layout: ConstSectionLayout::parse(bytes)? })
    }

    /// The Constants section of the artifact `a`: a partial artifact's has every table and the nodes before its
    /// theorems' proofs, which a reader of a proof completes the artifact for (`env::MappedModule`).
    pub(crate) fn of_artifact(a: &'a crate::artifact::Artifact) -> Result<Self, String> {
        let (_, len, _) = a.place(crate::artifact::Section::Constants)?;
        let bytes = a.section_prefix(crate::artifact::Section::Constants)?;
        let layout = if bytes.len() < len { ConstSectionLayout::parse_prefix(bytes, len) } else { ConstSectionLayout::parse(bytes) };
        Ok(Self { bytes, layout: layout.map_err(|e| format!("{}: its constants section: {e}", a.path.display()))? })
    }

    #[inline]
    pub(crate) fn from_layout(bytes: &'a [u8], layout: ConstSectionLayout) -> Self {
        Self { bytes, layout }
    }

    pub(crate) fn const_count(&self) -> usize { self.num_consts }
    pub(crate) fn wf_count(&self) -> usize { self.num_wf }
    pub(crate) fn structural_count(&self) -> usize { self.num_structural }
    pub(crate) fn non_proof_node_count(&self) -> usize { self.num_non_proof_nodes }
    pub(crate) fn total_node_count(&self) -> usize { self.num_total_nodes }

    /// Prefault only the name-table and declaration-name prefix pages of this section without touching constant bodies
    /// or expression nodes (for parallel cold-disk indexing in `deps_snapshot`).
    pub(crate) fn prefault_index(&self) {
        let touch = |start: usize, len: usize| {
            let end = start.saturating_add(len).min(self.bytes.len());
            let mut p = start;
            let mut acc = 0u8;
            while p < end {
                acc ^= self.bytes[p];
                p += 4096;
            }
            if end > start {
                acc ^= self.bytes[end - 1];
            }
            std::hint::black_box(acc);
        };
        touch(self.off_const_names, self.num_consts * 8);
        touch(self.off_wf_names, self.num_wf * 4);
        touch(self.off_structural_names, self.num_structural * 4);
        touch(self.off_name_nodes, self.num_names * size_of::<LocalName>());
        touch(self.off_sym_ends, self.num_syms * 4);
        if self.num_syms > 0 {
            let sym_bytes_len = self.u32_at(self.off_sym_ends, self.num_syms - 1) as usize;
            touch(self.off_sym_bytes, sym_bytes_len);
        }
    }

    #[inline]
    fn u32_at(&self, off: usize, i: usize) -> u32 {
        let p = off + i * 4;
        u32::from_le_bytes(self.bytes[p..p + 4].try_into().unwrap())
    }

    pub(crate) fn const_name_and_lparams(&self, i: usize) -> (u32, u32) {
        (self.u32_at(self.off_const_names, i * 2), self.u32_at(self.off_const_names, i * 2 + 1))
    }
    pub(crate) fn wf_name_id(&self, i: usize) -> u32 { self.u32_at(self.off_wf_names, i) }
    pub(crate) fn structural_name_id(&self, i: usize) -> u32 { self.u32_at(self.off_structural_names, i) }

    #[inline]
    fn name_node(&self, id: u32) -> LocalName {
        let p = self.off_name_nodes + (id as usize) * size_of::<LocalName>();
        bytemuck::pod_read_unaligned(&self.bytes[p..p + size_of::<LocalName>()])
    }

    #[inline]
    fn sym_str(&self, sym_id: u32) -> &'a str {
        let start = if sym_id == 0 { 0 } else { self.u32_at(self.off_sym_ends, sym_id as usize - 1) as usize };
        let end = self.u32_at(self.off_sym_ends, sym_id as usize) as usize;
        std::str::from_utf8(&self.bytes[self.off_sym_bytes + start..self.off_sym_bytes + end]).expect("UTF-8 symbol")
    }

    #[inline]
    fn level_node(&self, id: u32) -> LocalLevel {
        let p = self.off_levels + (id as usize) * size_of::<LocalLevel>();
        bytemuck::pod_read_unaligned(&self.bytes[p..p + size_of::<LocalLevel>()])
    }

    #[inline]
    fn expr_node(&self, id: u32) -> Node {
        let p = self.off_nodes + (id as usize) * size_of::<Node>();
        bytemuck::pod_read_unaligned(&self.bytes[p..p + size_of::<Node>()])
    }

    pub(crate) fn decode_name(&self, id: u32, sink: &mut impl InternSink, memo: &mut DecodeMemo) -> Name {
        if id == 0 { return Name::ANON; }
        if let Some(&n) = memo.names.get(&id) { return n; }
        let mut chain = smallvec::SmallVec::<[u32; 8]>::new();
        let mut cur = id;
        let mut pre = loop {
            chain.push(cur);
            cur = self.name_node(cur).pre;
            if cur == 0 { break Name::ANON; }
            if let Some(&n) = memo.names.get(&cur) { break n; }
        };
        for cur in chain.into_iter().rev() {
            let ln = self.name_node(cur);
            pre = if ln.num == 0 {
                sink.intern_name_str(pre, self.sym_str(ln.val as u32))
            } else {
                sink.intern_name_num(pre, ln.val)
            };
            memo.names.insert(cur, pre);
        }
        pre
    }

    pub(crate) fn decode_decl_name(&self, id: u32, sink: &mut impl InternSink, memo: &mut DecodeMemo) -> Name {
        let n = self.decode_name(id, sink, memo);
        sink.rename_decl(n)
    }

    fn decode_level(&self, id: u32, sink: &mut impl InternSink, memo: &mut DecodeMemo) -> Level {
        if id == 0 { return LevelStore::ZERO; }
        if let Some(&l) = memo.levels.get(&id) { return l; }
        let mut stack = vec![(id, false)];
        while let Some((x, ready)) = stack.pop() {
            if x == 0 || memo.levels.contains_key(&x) { continue; }
            let ln = self.level_node(x);
            if !ready {
                stack.push((x, true));
                match ln.tag {
                    1 => stack.push((ln.a, false)),
                    2 | 3 => { stack.push((ln.b, false)); stack.push((ln.a, false)); }
                    _ => {}
                }
                continue;
            }
            let get = |k: u32, memo: &DecodeMemo| if k == 0 { LevelStore::ZERO } else { memo.levels[&k] };
            let node = match ln.tag {
                1 => LNode::Succ(get(ln.a, memo)),
                2 => LNode::Max(get(ln.a, memo), get(ln.b, memo)),
                3 => LNode::IMax(get(ln.a, memo), get(ln.b, memo)),
                4 => LNode::Param(self.decode_name(ln.a, sink, memo)),
                t => panic!("unknown local level tag {t}"),
            };
            let l = sink.intern_level(node);
            memo.levels.insert(x, l);
        }
        memo.levels[&id]
    }

    fn decode_level_list(&self, id: u32, sink: &mut impl InternSink, memo: &mut DecodeMemo) -> Levels {
        if id == 0 { return Levels(0); }
        if let Some(&us) = memo.level_lists.get(&id) { return us; }
        let p = self.off_level_lists + (id as usize) * 8;
        let start = u32::from_le_bytes(self.bytes[p..p + 4].try_into().unwrap()) as usize;
        let len = u32::from_le_bytes(self.bytes[p + 4..p + 8].try_into().unwrap()) as usize;
        let ls: Vec<Level> = (0..len).map(|i| self.decode_level(self.u32_at(self.off_level_list_data, start + i), sink, memo)).collect();
        let us = sink.intern_level_list(&ls);
        memo.level_lists.insert(id, us);
        us
    }

    fn pool_base(&self, slot: usize) -> usize {
        self.off_pools + self.u32_at(self.off_pools, slot) as usize
    }

    fn decode_bignat(&self, id: u32, sink: &mut impl InternSink, memo: &mut DecodeMemo) -> u32 {
        if let Some(&i) = memo.bignats.get(&id) { return i; }
        let off = self.u32_at(self.pool_base(0), id as usize) as usize;
        let mut c = Cursor(self.bytes, self.pool_base(1) + off);
        let len = c.u32() as usize;
        let n = BigUint::from_bytes_le(c.take(len));
        let i = sink.intern_bignat(n);
        memo.bignats.insert(id, i);
        i
    }

    fn decode_str_lit(&self, id: u32, sink: &mut impl InternSink, memo: &mut DecodeMemo) -> u32 {
        if let Some(&i) = memo.strs.get(&id) { return i; }
        let off = self.u32_at(self.pool_base(2), id as usize) as usize;
        let mut c = Cursor(self.bytes, self.pool_base(3) + off);
        let len = c.u32() as usize;
        let s: Box<str> = std::str::from_utf8(c.take(len)).expect("UTF-8 literal").into();
        let i = sink.intern_str(s);
        memo.strs.insert(id, i);
        i
    }

    fn decode_kv(&self, id: u32, sink: &mut impl InternSink, memo: &mut DecodeMemo) -> KV {
        if let Some(&kv) = memo.kvs.get(&id) { return kv; }
        let off = self.u32_at(self.pool_base(4), id as usize) as usize;
        let mut c = Cursor(self.bytes, self.pool_base(5) + off);
        let count = c.u32() as usize;
        let mut entries = Vec::with_capacity(count);
        for _ in 0..count {
            let key = self.decode_name(c.u32(), sink, memo);
            let val = match c.byte() {
                0 => {
                    let len = c.u32() as usize;
                    KVal::Str(std::str::from_utf8(c.take(len)).expect("UTF-8").into())
                }
                1 => KVal::Bool(c.byte() != 0),
                2 => KVal::Name(self.decode_name(c.u32(), sink, memo)),
                3 => {
                    let len = c.u32() as usize;
                    KVal::Nat(BigUint::from_bytes_le(c.take(len)))
                }
                4 => {
                    let neg = c.byte() != 0;
                    let len = c.u32() as usize;
                    let mag = BigInt::from(BigUint::from_bytes_le(c.take(len)));
                    KVal::Int(if neg { -mag } else { mag })
                }
                5 => {
                    let len = c.u32() as usize;
                    KVal::Syntax(bincode::deserialize(c.take(len)).expect("syntax metadata"))
                }
                t => panic!("unknown metadata value tag {t}"),
            };
            entries.push((key, val));
        }
        let kv = sink.intern_kv(entries.into_boxed_slice());
        memo.kvs.insert(id, kv);
        kv
    }

    /// Lean.Expr.foldConsts in first-occurrence order, reading local edges without interning the expression.
    pub(crate) fn used_constants(&self, root: u32, sink: &mut impl InternSink, memo: &mut DecodeMemo) -> Vec<Name> {
        let mut nodes = rustc_hash::FxHashSet::default();
        let mut names = rustc_hash::FxHashSet::default();
        let mut out = Vec::new();
        let mut stack = vec![root];
        while let Some(i) = stack.pop() {
            crate::units::unit(crate::units::Path::Traverse);
            if !nodes.insert(i) { continue; }
            let n = match self.expr_node(i).view() {
                E::Const(n, _) => n,
                E::Proj(n, _, b) => { stack.push(b.0); n }
                E::App(f, a) | E::Lam(_, _, f, a) | E::Pi(_, _, f, a) => {
                    stack.extend([a.0, f.0]);
                    continue;
                }
                E::Let(_, t, v, b, _) => { stack.extend([b.0, v.0, t.0]); continue; }
                E::MData(_, b) => { stack.push(b.0); continue; }
                E::BVar(_) | E::Sort(_) | E::Nat(_) | E::BigNat(_) | E::Str(_) => continue,
                E::MVar(_) | E::FVar(_) => panic!("a variable in an imported expression"),
            };
            let name = self.decode_decl_name(n.0, sink, memo);
            if names.insert(name) { out.push(name); }
        }
        out
    }

    pub(crate) fn decode_expr(&self, id: u32, sink: &mut impl InternSink, memo: &mut DecodeMemo) -> Expr {
        // Postorder traversal of the section DAG. A visit supplies one result, either
        // from the memo or from interning the node after all its children. Carry those
        // results to the parent so finishing it needs no further memo lookups.
        let mut stack = smallvec::SmallVec::<[(u32, bool); 16]>::new();
        let mut values = smallvec::SmallVec::<[Expr; 8]>::new();
        stack.push((id, false));
        while let Some((x, ready)) = stack.pop() {
            if !ready && let Some(&e) = memo.exprs.get(&x) {
                values.push(e);
                continue;
            }
            let node = self.expr_node(x).view();
            if !ready {
                match node {
                    E::App(f, a) | E::Lam(_, _, f, a) | E::Pi(_, _, f, a) => {
                        stack.push((x, true));
                        stack.push((a.0, false));
                        stack.push((f.0, false));
                        continue;
                    }
                    E::Let(_, t, v, b, _) => {
                        stack.push((x, true));
                        stack.push((b.0, false));
                        stack.push((v.0, false));
                        stack.push((t.0, false));
                        continue;
                    }
                    E::Proj(_, _, y) | E::MData(_, y) => {
                        stack.push((x, true));
                        stack.push((y.0, false));
                        continue;
                    }
                    _ => {}
                }
            }
            let e = match node {
                E::BVar(i) => E::BVar(i),
                E::Nat(k) => E::Nat(k),
                E::BigNat(i) => E::BigNat(self.decode_bignat(i, sink, memo)),
                E::Str(i) => E::Str(self.decode_str_lit(i, sink, memo)),
                E::Sort(l) => E::Sort(self.decode_level(l.0, sink, memo)),
                E::Const(n, us) => E::Const(self.decode_decl_name(n.0, sink, memo), self.decode_level_list(us.0, sink, memo)),
                E::App(_, _) => {
                    let a = values.pop().unwrap();
                    E::App(values.pop().unwrap(), a)
                }
                E::Lam(n, bi, _, _) => {
                    let b = values.pop().unwrap();
                    E::Lam(self.decode_name(n.0, sink, memo), bi, values.pop().unwrap(), b)
                }
                E::Pi(n, bi, _, _) => {
                    let b = values.pop().unwrap();
                    E::Pi(self.decode_name(n.0, sink, memo), bi, values.pop().unwrap(), b)
                }
                E::Let(n, _, _, _, nd) => {
                    let b = values.pop().unwrap();
                    let v = values.pop().unwrap();
                    E::Let(self.decode_name(n.0, sink, memo), values.pop().unwrap(), v, b, nd)
                }
                E::Proj(s, idx, _) => {
                    let s = self.decode_decl_name(s.0, sink, memo);
                    let idx = match idx {
                        ProjIndex::Small(i) => ProjIndex::Small(i),
                        ProjIndex::Big(i) => ProjIndex::Big(self.decode_bignat(i, sink, memo)),
                    };
                    E::Proj(s, idx, values.pop().unwrap())
                }
                E::MData(kv, _) => E::MData(self.decode_kv(kv.0, sink, memo), values.pop().unwrap()),
                E::FVar(_) | E::MVar(_) => unreachable!("no fvars or mvars in constants section"),
            };
            let expr = sink.intern_node(Node::of(e));
            memo.exprs.insert(x, expr);
            values.push(expr);
        }
        debug_assert_eq!(values.len(), 1);
        values.pop().unwrap()
    }

    /// Constant `idx`'s kind as [`ConstSection::decode_const`] reads it ([`Kind::tag`]), without decoding its names or
    /// terms.
    pub(crate) fn kind_tag(&self, idx: usize) -> u8 {
        (self.record_head(idx).flags & 0xff) as u8
    }

    /// Recursor `idx`'s `all`, without decoding its type or rules.
    pub(crate) fn recursor_all(&self, idx: usize, sink: &mut impl InternSink, memo: &mut DecodeMemo) -> Vec<Name> {
        let RecordHead { flags, rest: mut c, .. } = self.record_head(idx);
        assert_eq!(flags & 0xff, 7, "constant {idx} is not a recursor");
        // nparams, nindices, nmotives, nminors
        for _ in 0..4 { c.u32(); }
        c.u32s().into_iter().map(|id| self.decode_decl_name(id, sink, memo)).collect()
    }

    /// Constant `idx`'s undecoded type node id and flags word, without decoding its names or terms.
    pub(crate) fn const_type_and_flags(&self, idx: usize) -> (u32, u32) {
        let head = self.record_head(idx);
        (head.ty, head.flags)
    }

    /// Body node of a safe, non-partial definition, in this section's numbering.
    pub(crate) fn definition_node(&self, idx: usize) -> Option<u32> {
        let mut h = self.record_head(idx);
        (h.flags & 0x3ff == 1).then(|| h.rest.u32())
    }

    /// Whether constant `idx` is a non-partial definition (`Kind::Def` with `!partial`).
    #[inline]
    pub(crate) fn is_non_partial_def(&self, idx: usize) -> bool {
        let flags = self.record_head(idx).flags;
        (flags & 0xff) == 1 && (flags & (1 << 9)) == 0
    }

    /// Decode name node `id` into a [`crate::kernel::worker::WireName`] without interning into `Names`.
    fn decode_wire_name(&self, id: u32) -> crate::kernel::worker::WireName {
        let mut chain = Vec::new();
        let mut cur = id;
        while cur != 0 {
            let ln = self.name_node(cur);
            if ln.num == 0 {
                chain.push(crate::kernel::worker::Component::Str(self.sym_str(ln.val as u32).to_owned()));
            } else {
                chain.push(crate::kernel::worker::Component::Num(ln.val));
            }
            cur = ln.pre;
        }
        chain.reverse();
        chain
    }

    /// Structural names of non-partial definitions in this section that appear in `visibility["axioms"]`,
    /// reading only constant record headers (no types, bodies, or proofs decoded).
    pub(crate) fn unexposed_defs(&self, visibility: &serde_json::Value) -> Vec<crate::kernel::worker::WireName> {
        super::artifacts::unexposed_names(visibility, (0..self.num_consts)
            .filter(|&idx| self.is_non_partial_def(idx))
            .map(|idx| self.decode_wire_name(self.record_head(idx).name)))
    }

    /// View expression node `id` in place without decoding into a [`Store`].
    #[inline]
    pub(crate) fn expr_view(&self, id: u32) -> E {
        self.expr_node(id).view()
    }

    /// Whether level node `id` might evaluate to `Level.zero` (`0`, `Max`, or `IMax`).
    #[inline]
    pub(crate) fn level_maybe_zero(&self, id: u32) -> bool {
        id == 0 || matches!(self.level_node(id).tag, 2 | 3)
    }

    /// Canonical structural key of name `id` for duplicate-name detection without interning into `Names`.
    pub(crate) fn name_key(&self, id: u32) -> Vec<(bool, u64, &[u8])> {
        let mut chain = Vec::new();
        let mut cur = id;
        while cur != 0 {
            let ln = self.name_node(cur);
            if ln.num == 0 {
                chain.push((false, 0, self.sym_str(ln.val as u32).as_bytes()));
            } else {
                chain.push((true, ln.val, &[][..]));
            }
            cur = ln.pre;
        }
        chain.reverse();
        chain
    }

    /// Look up already-interned name node `id` in `names` without mutating `names`.
    pub(crate) fn find_name(&self, id: u32, names: &crate::name::Names) -> Option<Name> {
        if id == 0 { return Some(Name::ANON); }
        let mut chain = [0u32; 32];
        let mut len = 0usize;
        let mut cur = id;
        while cur != 0 {
            if len == chain.len() {
                let mut vec = chain.to_vec();
                while cur != 0 {
                    vec.push(cur);
                    cur = self.name_node(cur).pre;
                }
                let mut pre = Name::ANON;
                for c in vec.into_iter().rev() {
                    let ln = self.name_node(c);
                    pre = if ln.num == 0 {
                        names.find_str(pre, self.sym_str(ln.val as u32))?
                    } else {
                        names.find(pre, crate::name::Part::Num(ln.val))?
                    };
                }
                return Some(pre);
            }
            chain[len] = cur;
            len += 1;
            cur = self.name_node(cur).pre;
        }
        let mut pre = Name::ANON;
        for &c in chain[..len].iter().rev() {
            let ln = self.name_node(c);
            pre = if ln.num == 0 {
                names.find_str(pre, self.sym_str(ln.val as u32))?
            } else {
                names.find(pre, crate::name::Part::Num(ln.val))?
            };
        }
        Some(pre)
    }

    /// Constant `idx`'s record up to its kind's fields: its name's id, a cursor at its universe parameters' ids (a
    /// count, then the ids), its type's node and its flags word (kind in the low byte), and a cursor after them.
    /// The theorem whose proof is node `node`, if one's is.
    pub(crate) fn theorem_with_proof(&self, node: u32) -> Option<usize> {
        (0..self.num_consts).find(|&i| self.kind_tag(i) == 2 && self.record_head(i).rest.u32() == node)
    }

    fn record_head(&self, idx: usize) -> RecordHead<'_> {
        let off = self.u32_at(self.off_const_offsets, idx) as usize;
        let mut c = Cursor(self.bytes, self.off_const_records + off);
        let name = c.u32();
        let lparams = Cursor(self.bytes, c.1);
        let n = c.u32() as usize;
        c.1 += 4 * n;
        let ty = c.u32();
        let flags = c.u32();
        RecordHead { name, lparams, ty, flags, rest: c }
    }

    /// Decode constant `idx`. When `lazy_module` is `Some(mod_idx)`, a theorem's proof value is NOT decoded and is
    /// returned as `LazyExpr::lazy(mod_idx, proof_node_id)`.
    pub(crate) fn decode_const(&self, idx: usize, lazy_module: Option<u32>, sink: &mut impl InternSink, memo: &mut DecodeMemo) -> Const {
        self.decode_const_with(idx, lazy_module, true, None, None, sink, memo)
    }

    /// [`ConstSection::decode_const`] with a definition's or opaque's value left to its node, which it gives, and, unless
    /// `typed`, the type not decoded either: such a type or value is [`UNDECODED_TYPE`], which no reader may use (a
    /// lazy value root stands for the value).
    pub(crate) fn decode_const_shell(&self, idx: usize, lazy_module: Option<u32>, typed: bool, sink: &mut impl InternSink, memo: &mut DecodeMemo) -> (Const, Option<u32>) {
        let mut value = None;
        let c = self.decode_const_with(idx, lazy_module, typed, None, Some(&mut value), sink, memo);
        (c, value)
    }

    /// [`ConstSection::decode_const_shell`] with `typed = false`, also returning the constant type's artifact node id so
    /// the caller can wrap it in a lazy root without decoding the type expression.
    pub(crate) fn decode_lazy_shell(&self, idx: usize, lazy_module: Option<u32>, sink: &mut impl InternSink, memo: &mut DecodeMemo) -> (Const, u32, Option<u32>) {
        let mut ty_node = 0;
        let mut value = None;
        let c = self.decode_const_with(idx, lazy_module, false, Some(&mut ty_node), Some(&mut value), sink, memo);
        (c, ty_node, value)
    }

    /// `typed`: the type is decoded; `value_node`: a definition's or opaque's value is not decoded, its node given there.
    fn decode_const_with(&self, idx: usize, lazy_module: Option<u32>, typed: bool, mut type_node: Option<&mut u32>, mut value_node: Option<&mut Option<u32>>,
                         sink: &mut impl InternSink, memo: &mut DecodeMemo) -> Const {
        let RecordHead { name, mut lparams, ty, flags, rest: mut c } = self.record_head(idx);
        if let Some(slot) = type_node.as_deref_mut() { *slot = ty; }
        let name = self.decode_decl_name(name, sink, memo);
        let lparams: Vec<Name> = lparams.u32s().into_iter().map(|id| self.decode_name(id, sink, memo)).collect();
        let ty = if typed { self.decode_expr(ty, sink, memo) } else { UNDECODED_TYPE };
        let kind_tag = flags & 0xff;
        let unsafe_ = (flags & (1 << 8)) != 0;
        let read_block = |ids: Vec<u32>, sink: &mut dyn FnMut(u32) -> Name| -> Block {
            if ids.is_empty() { Block::Alone } else { Block::of(name, ids.into_iter().map(sink).collect()) }
        };
        let kind = match kind_tag {
            0 => Kind::Axiom,
            1 => {
                let partial = (flags & (1 << 9)) != 0;
                let hkind = (flags >> 10) & 3;
                let node = c.u32();
                let value = match value_node.as_deref_mut() {
                    Some(slot) => { *slot = Some(node); UNDECODED_TYPE }
                    None => self.decode_expr(node, sink, memo),
                };
                let hints = match hkind {
                    0 => Hints::Opaque,
                    1 => Hints::Abbrev,
                    _ => Hints::Regular(c.u32()),
                };
                let all_ids = c.u32s();
                let all = read_block(all_ids, &mut |id| self.decode_name(id, sink, memo));
                Kind::Def { value, hints, all, partial }
            }
            2 => {
                let val_node = c.u32();
                let value = match lazy_module {
                    Some(mod_idx) => LazyExpr::lazy(mod_idx, val_node),
                    None => LazyExpr::ready(self.decode_expr(val_node, sink, memo)),
                };
                let all_ids = c.u32s();
                let all = read_block(all_ids, &mut |id| self.decode_name(id, sink, memo));
                Kind::Thm { value, all }
            }
            3 => {
                let node = c.u32();
                let value = match value_node.as_deref_mut() {
                    Some(slot) => { *slot = Some(node); UNDECODED_TYPE }
                    None => self.decode_expr(node, sink, memo),
                };
                let all_ids = c.u32s();
                let all = read_block(all_ids, &mut |id| self.decode_name(id, sink, memo));
                Kind::Opaque { value, all }
            }
            4 => Kind::Quot(((flags >> 16) & 0xff) as u8),
            5 => {
                let is_rec = (flags & (1 << 9)) != 0;
                let reflexive = (flags & (1 << 10)) != 0;
                let nparams = c.u32();
                let nindices = c.u32();
                let nnested = c.u32();
                let all = c.u32s().into_iter().map(|id| self.decode_decl_name(id, sink, memo)).collect();
                let ctors = c.u32s().into_iter().map(|id| self.decode_decl_name(id, sink, memo)).collect();
                Kind::Induct { nparams, nindices, all, ctors, is_rec, reflexive, nnested }
            }
            6 => {
                let induct = self.decode_decl_name(c.u32(), sink, memo);
                let cidx = c.u32();
                let nparams = c.u32();
                let nfields = c.u32();
                Kind::Ctor { induct, cidx, nparams, nfields }
            }
            7 => {
                let k = (flags & (1 << 9)) != 0;
                let nparams = c.u32();
                let nindices = c.u32();
                let nmotives = c.u32();
                let nminors = c.u32();
                let all = c.u32s().into_iter().map(|id| self.decode_decl_name(id, sink, memo)).collect();
                let nrules = c.u32() as usize;
                let mut rules = Vec::with_capacity(nrules);
                for _ in 0..nrules {
                    let ctor = self.decode_decl_name(c.u32(), sink, memo);
                    let nfields = c.u32();
                    let rhs = self.decode_expr(c.u32(), sink, memo);
                    rules.push(RecRule { ctor, nfields, rhs });
                }
                Kind::Rec { all, nparams, nindices, nmotives, nminors, rules, k }
            }
            t => panic!("unknown constant kind tag {t}"),
        };
        Const { name, lparams, ty, kind, unsafe_ }
    }

    pub(crate) fn decode_wf(&self, idx: usize, module: u32, sink: &mut impl InternSink, memo: &mut DecodeMemo) -> (Name, WfEqnInfo) {
        let off = self.u32_at(self.off_wf_offsets, idx) as usize;
        let mut c = Cursor(self.bytes, self.off_rec_eqns + off);
        let name = self.decode_decl_name(c.u32(), sink, memo);
        let lparams = c.u32s().into_iter().map(|id| self.decode_name(id, sink, memo)).collect();
        let ty = self.decode_expr(c.u32(), sink, memo);
        let value = self.decode_expr(c.u32(), sink, memo);
        let decl_names = c.u32s().into_iter().map(|id| self.decode_decl_name(id, sink, memo)).collect();
        let non_rec = self.decode_decl_name(c.u32(), sink, memo);
        let num_fixed = c.u32();
        let (perms, rev_deps) = c.fixed_params();
        (name, WfEqnInfo { lparams, ty, value, decl_names, non_rec, num_fixed, perms, rev_deps, module })
    }

    pub(crate) fn decode_structural(&self, idx: usize, module: u32, sink: &mut impl InternSink, memo: &mut DecodeMemo) -> (Name, StructuralEqnInfo) {
        let off = self.u32_at(self.off_structural_offsets, idx) as usize;
        let mut c = Cursor(self.bytes, self.off_rec_eqns + off);
        let name = self.decode_decl_name(c.u32(), sink, memo);
        let lparams = c.u32s().into_iter().map(|id| self.decode_name(id, sink, memo)).collect();
        let ty = self.decode_expr(c.u32(), sink, memo);
        let value = self.decode_expr(c.u32(), sink, memo);
        let decl_names = c.u32s().into_iter().map(|id| self.decode_decl_name(id, sink, memo)).collect();
        let rec_arg_pos = c.u32();
        let num_fixed = c.u32();
        let (perms, rev_deps) = c.fixed_params();
        (name, StructuralEqnInfo { lparams, ty, value, decl_names, rec_arg_pos, num_fixed, perms, rev_deps, module })
    }
}

/// Eager `InternSink` backed by `&mut Store` (for full-module decoding, dependency snapshots, and comparison).
pub(crate) struct MutStoreSink<'a> {
    pub(crate) st: &'a mut Store,
    pub(crate) persist: bool,
    pub(crate) renamed: &'a FxHashMap<Name, Name>,
}

impl InternSink for MutStoreSink<'_> {
    fn intern_name_str(&mut self, pre: Name, s: &str) -> Name { self.st.names.str(pre, s) }
    fn intern_name_num(&mut self, pre: Name, k: u64) -> Name { self.st.names.num(pre, k) }
    fn intern_level(&mut self, node: LNode) -> Level {
        let l = self.st.lv.mk(node);
        if self.persist { self.st.lv.persist(l).expect("persistent level segment full") } else { l }
    }
    fn intern_level_list(&mut self, ls: &[Level]) -> Levels {
        let us = self.st.lv.list(ls);
        if self.persist { self.st.lv.persist_list(us).expect("persistent level list segment full") } else { us }
    }
    fn intern_bignat(&mut self, n: BigUint) -> u32 {
        let i = self.st.ex.bignats.intern(n);
        if self.persist { self.st.ex.persist_bignat(i) } else { i }
    }
    fn intern_str(&mut self, s: Box<str>) -> u32 {
        let i = self.st.ex.strs.intern(s);
        if self.persist { self.st.ex.persist_str(i) } else { i }
    }
    fn intern_kv(&mut self, entries: Box<[(Name, KVal)]>) -> KV {
        let kv = KV(self.st.ex.kvs.intern(entries));
        if self.persist { self.st.ex.persist_kv(kv) } else { kv }
    }
    fn intern_node(&mut self, node: Node) -> Expr {
        if self.persist {
            self.st.ex.intern_persisted(&self.st.lv, node).expect("persistent expr segment full")
        } else {
            self.st.ex.intern(&self.st.lv, node)
        }
    }
    fn rename_decl(&self, name: Name) -> Name {
        self.renamed.get(&name).copied().unwrap_or(name)
    }
}

/// Lazy `InternSink` backed by `&Store` via interior-mutable persisted segments (used in lanes during `Env::at`).
pub(crate) struct SharedStoreSink<'a> {
    pub(crate) st: &'a Store,
}

impl InternSink for SharedStoreSink<'_> {
    fn intern_name_str(&mut self, pre: Name, s: &str) -> Name { self.st.names.str_shared(pre, s) }
    fn intern_name_num(&mut self, pre: Name, k: u64) -> Name { self.st.names.num_shared(pre, k) }
    fn intern_level(&mut self, node: LNode) -> Level {
        self.st.lv.intern_persisted_shared(node).expect("persistent level segment full")
    }
    fn intern_level_list(&mut self, ls: &[Level]) -> Levels {
        self.st.lv.intern_list_persisted_shared(ls).expect("persistent level list segment full")
    }
    fn intern_bignat(&mut self, n: BigUint) -> u32 { self.st.ex.bignats.persist_shared(n) }
    fn intern_str(&mut self, s: Box<str>) -> u32 { self.st.ex.strs.persist_shared(s) }
    fn intern_kv(&mut self, entries: Box<[(Name, KVal)]>) -> KV { KV(self.st.ex.kvs.persist_shared(entries)) }
    fn intern_node(&mut self, node: Node) -> Expr {
        self.st.ex.intern_persisted_shared(&self.st.lv, node).expect("persistent expr segment full")
    }
}

/// Decode all constants, `wf` and `structural` entries from a random-access `Section::Constants` payload.
pub(crate) fn read_all(
    st: &mut Store,
    module: u32,
    bytes: &[u8],
    renamed: &FxHashMap<Name, Name>,
    persist: bool,
) -> (Vec<Const>, FxHashMap<Name, WfEqnInfo>, FxHashMap<Name, StructuralEqnInfo>) {
    let sec = ConstSection::parse(bytes).expect("random-access constants section");
    let mut memo = DecodeMemo::default();
    let mut sink = MutStoreSink { st, persist, renamed };
    let mut consts = Vec::with_capacity(sec.const_count());
    for i in 0..sec.const_count() {
        consts.push(sec.decode_const(i, None, &mut sink, &mut memo));
    }
    let mut wf = FxHashMap::default();
    for i in 0..sec.wf_count() {
        let (n, info) = sec.decode_wf(i, module, &mut sink, &mut memo);
        wf.insert(n, info);
    }
    let mut structural = FxHashMap::default();
    for i in 0..sec.structural_count() {
        let (n, info) = sec.decode_structural(i, module, &mut sink, &mut memo);
        structural.insert(n, info);
    }
    (consts, wf, structural)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn mapped_fold_visits_projection_then_child_and_deduplicates_names_and_nodes() {
        let mut st = Store::empty();
        let a = st.names.of("A");
        let b = st.names.of("B");
        let c = st.names.of("C");
        let x = st.cnst(a, &[]);
        let y = st.cnst(b, &[]);
        let xy = st.app(x, y);
        let shared = st.proj(c, 0, xy);
        let repeated = st.proj(a, 1, shared);
        let value = st.app(shared, repeated);
        let thm = Const {
            name: st.names.of("T"), lparams: vec![], ty: st.prop(),
            kind: Kind::Thm { value: LazyExpr::ready(value), all: Block::Alone }, unsafe_: false,
        };
        let bytes = write(&st, &[&thm], &Env::new(Vec::new()));
        let sec = ConstSection::parse(&bytes).unwrap();
        let mut reader = Store::empty();
        let expected = ["C", "A", "B"].map(|s| reader.names.of(s));
        let mut memo = DecodeMemo::default();
        let mut sink = SharedStoreSink { st: &reader };
        let Kind::Thm { value, .. } = sec.decode_const(0, Some(0), &mut sink, &mut memo).kind else { unreachable!() };
        let root = value.source().unwrap().1;
        let before = reader.ex.persisted_len();
        // Six distinct nodes and one hit on the shared projection, on both cold and warm name tables.
        for _ in 0..2 {
            let visits = || crate::units::by_path()[crate::units::Path::Traverse as usize];
            let start = visits();
            assert_eq!(sec.used_constants(root, &mut sink, &mut memo), expected);
            assert_eq!(visits() - start, 7);
        }
        assert_eq!(reader.ex.persisted_len(), before);
    }

    #[test]
    fn decode_shared_terms_across_a_frozen_memo_preserves_operand_order() {
        use crate::expr::BI;

        fn terms(st: &mut Store) -> (Expr, Expr) {
            let name = st.names.of("M.shared");
            let ty = st.cnst(name, &[]);
            let n = st.names.of("M.x");
            let shared = st.proj(name, 1, ty);
            let mut body = st.nat_lit(37);
            for _ in 0..1024 {
                body = st.app(shared, body);
            }
            let annotated = st.mark_borrowed(body);
            let binding = st.mk(E::Let(n, ty, shared, annotated, false));
            let lam = st.lam(n, BI::Implicit, ty, binding);
            (shared, st.pi(n, BI::Default, ty, lam))
        }

        let mut st = Store::empty();
        let (ty, value) = terms(&mut st);
        let c = Const {
            name: st.names.of("M.t"), lparams: vec![], ty,
            kind: Kind::Thm { value: LazyExpr::ready(value), all: Block::Alone }, unsafe_: false,
        };
        let bytes = write(&st, &[&c], &Env::new(Vec::new()));
        let sec = ConstSection::parse(&bytes).unwrap();
        let mut reader = Store::empty();
        let mut memo = DecodeMemo::default();
        let mut sink = MutStoreSink { st: &mut reader, persist: false, renamed: &FxHashMap::default() };
        let c = sec.decode_const(0, Some(0), &mut sink, &mut memo);
        let Kind::Thm { value, .. } = c.kind else { unreachable!() };
        let root = value.source().unwrap().1;
        memo.freeze_for_lane();
        let result = sec.decode_expr(root, &mut sink, &mut memo);
        assert_eq!(sec.decode_expr(root, &mut sink, &mut memo), result);
        assert_eq!((c.ty, result), terms(&mut reader));
    }

    #[test]
    fn non_proof_nodes_precede_proof_only_nodes_and_round_trip() {
        let mut st = Store::empty();
        let prop = st.prop();
        let nat = st.names.of("Nat");
        let nat_e = st.cnst(nat, &[]);
        let zero = st.nat_lit(0);
        let one = st.nat_lit(1);
        let proof_only = {
            let a = st.app(nat_e, one);
            let b = st.nat_lit(999);
            st.app(a, b)
        };
        let def_val = st.app(nat_e, zero);
        let c_def = Const {
            name: st.names.of("M.d"), lparams: vec![], ty: nat_e,
            kind: Kind::Def { value: def_val, hints: Hints::Regular(2), all: Block::Alone, partial: false },
            unsafe_: false,
        };
        let c_thm = Const {
            name: st.names.of("M.t"), lparams: vec![], ty: prop,
            kind: Kind::Thm { value: LazyExpr::ready(proof_only), all: Block::Alone },
            unsafe_: false,
        };
        let bytes = write(&st, &[&c_def, &c_thm], &Env::new(Vec::new()));
        let sec = ConstSection::parse(&bytes).unwrap();
        assert_eq!(sec.const_count(), 2);
        assert!(sec.non_proof_node_count() < sec.total_node_count());

        // Decode only the theorem lazily (without its proof), then resolve the proof on demand through `&Store`.
        let mut st2 = Store::empty();
        let mut memo = DecodeMemo::default();
        let mut sink = SharedStoreSink { st: &st2 };
        let thm = sec.decode_const(1, Some(0), &mut sink, &mut memo);
        assert_eq!(thm.ty, st2.prop());
        let Kind::Thm { value, .. } = thm.kind else { panic!("expected theorem") };
        assert!(value.get_ready().is_none());
        let (mod_idx, proof_node) = value.source().expect("lazy proof handle");
        assert_eq!(mod_idx, 0);
        assert!(proof_node as usize >= sec.non_proof_node_count());
        let mut sink = SharedStoreSink { st: &st2 };
        let resolved = sec.decode_expr(proof_node, &mut sink, &mut memo);
        let expected_nat = st2.names.of("Nat");
        let expected_nat_e = st2.cnst(expected_nat, &[]);
        let expected_one = st2.nat_lit(1);
        let expected_999 = st2.nat_lit(999);
        let expected = {
            let a = st2.app(expected_nat_e, expected_one);
            st2.app(a, expected_999)
        };
        assert_eq!(st2.ex.get(resolved), st2.ex.get(expected));
    }

    #[test]
    fn kind_tag_is_the_decoded_kind_of_every_record() {
        let mut st = Store::empty();
        let prop = st.prop();
        let u = st.names.of("u");
        let n = |st: &mut Store, s: &str| st.names.of(s);
        let t = n(&mut st, "M.T");
        let t_e = st.cnst(t, &[]);
        let mk = n(&mut st, "M.T.mk");
        let consts = [
            Const { name: n(&mut st, "M.a"), lparams: vec![u], ty: prop, kind: Kind::Axiom, unsafe_: false },
            Const { name: n(&mut st, "M.d"), lparams: vec![u], ty: prop,
                kind: Kind::Def { value: prop, hints: Hints::Regular(1), all: Block::Alone, partial: true }, unsafe_: false },
            Const { name: n(&mut st, "M.t"), lparams: vec![], ty: prop,
                kind: Kind::Thm { value: LazyExpr::ready(prop), all: Block::Alone }, unsafe_: false },
            Const { name: n(&mut st, "M.o"), lparams: vec![], ty: prop, kind: Kind::Opaque { value: prop, all: Block::Alone }, unsafe_: true },
            Const { name: n(&mut st, "Quot"), lparams: vec![u], ty: prop, kind: Kind::Quot(0), unsafe_: false },
            Const { name: t, lparams: vec![], ty: prop, kind: Kind::Induct { nparams: 0, nindices: 0, all: vec![t], ctors: vec![mk],
                is_rec: false, reflexive: false, nnested: 0 }, unsafe_: false },
            Const { name: mk, lparams: vec![], ty: t_e, kind: Kind::Ctor { induct: t, cidx: 0, nparams: 0, nfields: 0 }, unsafe_: false },
            Const { name: n(&mut st, "M.T.rec"), lparams: vec![u], ty: prop, kind: Kind::Rec { all: vec![t], nparams: 0, nindices: 0,
                nmotives: 1, nminors: 1, rules: vec![RecRule { ctor: mk, nfields: 0, rhs: prop }], k: false }, unsafe_: false },
        ];
        let bytes = write(&st, &consts.iter().collect::<Vec<_>>(), &Env::new(Vec::new()));
        let sec = ConstSection::parse(&bytes).unwrap();
        let st2 = Store::empty();
        let mut memo = DecodeMemo::default();
        let mut sink = SharedStoreSink { st: &st2 };
        for i in 0..sec.const_count() {
            assert_eq!(sec.kind_tag(i), sec.decode_const(i, Some(0), &mut sink, &mut memo).kind.tag(), "record {i}");
        }
        assert_eq!(sec.const_count(), consts.len());
    }

    /// A constant's record decoded with its type and its definition's or opaque's value left to its node (the shell an
    /// imported `ConstantInfo` is built from without a mapped signature) is the record the full decode gives: the same
    /// name (a private one included), universe parameters and type, through the same sink and memo, and the value's
    /// node decodes to the full decode's value.
    #[test]
    fn a_typed_shell_is_the_full_decode_with_the_value_deferred() {
        let mut st = Store::empty();
        let prop = st.prop();
        let u = st.names.of("u");
        let nat = st.names.of("Nat");
        let nat_e = st.cnst(nat, &[]);
        let succ = st.names.of("Nat.succ");
        let succ_e = st.cnst(succ, &[]);
        let value = st.app(succ_e, nat_e);
        let private = {
            let p = st.names.of("_private.M");
            let p = st.names.num(p, 0);
            st.names.str(p, "d")
        };
        let t = st.names.of("M.T");
        let mk = st.names.of("M.T.mk");
        let t_e = st.cnst(t, &[]);
        let n = |st: &mut Store, s: &str| st.names.of(s);
        let consts = [
            Const { name: n(&mut st, "M.a"), lparams: vec![u], ty: prop, kind: Kind::Axiom, unsafe_: false },
            Const { name: n(&mut st, "M.d"), lparams: vec![u], ty: nat_e,
                kind: Kind::Def { value, hints: Hints::Regular(3), all: Block::Alone, partial: false }, unsafe_: false },
            Const { name: private, lparams: vec![], ty: nat_e,
                kind: Kind::Def { value, hints: Hints::Abbrev, all: Block::Alone, partial: true }, unsafe_: false },
            Const { name: n(&mut st, "M.t"), lparams: vec![], ty: prop,
                kind: Kind::Thm { value: LazyExpr::ready(value), all: Block::Alone }, unsafe_: false },
            Const { name: n(&mut st, "M.o"), lparams: vec![], ty: nat_e, kind: Kind::Opaque { value, all: Block::Alone }, unsafe_: true },
            Const { name: t, lparams: vec![], ty: prop, kind: Kind::Induct { nparams: 0, nindices: 0, all: vec![t], ctors: vec![mk],
                is_rec: false, reflexive: false, nnested: 0 }, unsafe_: false },
            Const { name: mk, lparams: vec![], ty: t_e, kind: Kind::Ctor { induct: t, cidx: 0, nparams: 0, nfields: 0 }, unsafe_: false },
            Const { name: n(&mut st, "M.T.rec"), lparams: vec![u], ty: prop, kind: Kind::Rec { all: vec![t], nparams: 0, nindices: 0,
                nmotives: 1, nminors: 1, rules: vec![RecRule { ctor: mk, nfields: 0, rhs: value }], k: false }, unsafe_: false },
        ];
        let bytes = write(&st, &consts.iter().collect::<Vec<_>>(), &Env::new(Vec::new()));
        let sec = ConstSection::parse(&bytes).unwrap();
        let st2 = Store::empty();
        let mut memo = DecodeMemo::default();
        for i in 0..sec.const_count() {
            let mut sink = SharedStoreSink { st: &st2 };
            let full = sec.decode_const(i, Some(0), &mut sink, &mut memo);
            let (shell, node) = sec.decode_const_shell(i, Some(0), true, &mut sink, &mut memo);
            assert_eq!((shell.name, &shell.lparams, shell.ty, shell.unsafe_), (full.name, &full.lparams, full.ty, full.unsafe_), "record {i}");
            match (&full.kind, &shell.kind) {
                (Kind::Def { value, hints, partial, .. }, Kind::Def { value: deferred, hints: h, partial: p, .. }) => {
                    assert_eq!((*deferred, format!("{h:?}"), p), (UNDECODED_TYPE, format!("{hints:?}"), partial), "record {i}");
                    assert_eq!(sec.decode_expr(node.expect("a value node"), &mut sink, &mut memo), *value, "record {i}");
                }
                (Kind::Opaque { value, .. }, Kind::Opaque { value: deferred, .. }) => {
                    assert_eq!(*deferred, UNDECODED_TYPE, "record {i}");
                    assert_eq!(sec.decode_expr(node.expect("a value node"), &mut sink, &mut memo), *value, "record {i}");
                }
                (full_kind, shell_kind) => {
                    assert_eq!(node, None, "record {i}");
                    assert_eq!(format!("{shell_kind:?}"), format!("{full_kind:?}"), "record {i}");
                }
            }
        }
        assert_eq!(st2.names.display(sec.decode_const(2, Some(0), &mut SharedStoreSink { st: &st2 }, &mut memo).name), "_private.M.0.d");
    }
}
