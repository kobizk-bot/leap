//! Building the environment snapshot from the binary lean4export streams of its modules (`leapexport --modules`,
//! see `bench/term-elab/export/LeapExport/Binary.lean`): their records in order, each a tag byte and its fields.
#![forbid(unsafe_code)]
use crate::env::{Block, Const, Env, Hints, Kind, ModuleRec, RecRule, Store};
use crate::expr::{self, E, Expr, Node, BI};
use crate::level::{LNode, Level, LevelStore};
use crate::name::Name;
use num_bigint::BigUint;
use rustc_hash::FxHashMap;

struct Builder {
    st: Store,
    /// The module whose export is being read, and the functions defined by well-founded recursion so far.
    module: u32,
    /// Stock declarations paired with differently named auxiliaries of this module's own-built imports.
    renamed: FxHashMap<Name, Name>,
    wf: FxHashMap<Name, crate::env::WfEqnInfo>,
    structural: FxHashMap<Name, crate::env::StructuralEqnInfo>,
    consts: Vec<Const>,
    index: FxHashMap<Name, u32>,
    /// Constants a later module's export has again (a constant several modules realize, which Lean's import merges),
    /// as (module, constant): the first module's is the environment's.
    dups: Vec<[u32; 2]>,
    partial_definitions: Vec<(u32, Name)>,
    names: Vec<Name>,
    levels: Vec<Level>,
    exprs: Vec<Expr>,
    /// Whether the terms, levels and literals are made in the store's persistent segment, as an environment's
    /// constants keep them, instead of the declaration's own and persisted when added.
    persist: bool,
}

/// A cursor over the export.
struct R<'a> {
    b: &'a [u8],
    at: usize,
}

impl R<'_> {
    #[inline]
    fn byte(&mut self) -> u8 {
        let x = self.b[self.at];
        self.at += 1;
        x
    }
    #[inline]
    fn u(&mut self) -> u64 {
        let (mut x, mut shift) = (0u64, 0);
        loop {
            let b = self.byte();
            x |= ((b & 0x7f) as u64) << shift;
            if b < 0x80 {
                return x;
            }
            shift += 7;
            assert!(shift < 64, "a number beyond 64 bits");
        }
    }
    fn u32(&mut self) -> u32 {
        u32::try_from(self.u()).expect("a number beyond 32 bits")
    }
    /// A natural number of any size.
    fn big(&mut self) -> BigUint {
        let mut digits = Vec::new();
        loop {
            let b = self.byte();
            digits.push(b & 0x7f);
            if b < 0x80 {
                return BigUint::from_radix_le(&digits, 128).unwrap();
            }
        }
    }
    fn projection_index(&mut self) -> Result<u32, BigUint> {
        let start = self.at;
        let mut index = 0u32;
        for shift in (0..32).step_by(7) {
            let byte = self.byte();
            if shift == 28 && byte > 15 {
                self.at = start;
                return Err(self.big());
            }
            index |= u32::from(byte & 0x7f) << shift;
            if byte < 0x80 {
                return Ok(index);
            }
        }
        unreachable!("a projection index finishes or leaves the u32 range")
    }

    fn bool(&mut self) -> bool {
        self.byte() != 0
    }
    fn bytes(&mut self) -> &[u8] {
        let n = self.u() as usize;
        self.at += n;
        &self.b[self.at - n..self.at]
    }
    fn str(&mut self) -> &str {
        std::str::from_utf8(self.bytes()).expect("a string in UTF-8")
    }
}

impl Builder {
    fn name(&self, r: &mut R) -> Name {
        self.names[r.u() as usize]
    }
    fn decl_name(&self, r: &mut R) -> Name {
        let name = self.name(r);
        self.renamed.get(&name).copied().unwrap_or(name)
    }
    fn decl_names(&self, r: &mut R) -> Vec<Name> {
        (0..r.u()).map(|_| self.decl_name(r)).collect()
    }
    fn names_of(&self, r: &mut R) -> Vec<Name> {
        (0..r.u()).map(|_| self.name(r)).collect()
    }
    fn level(&self, r: &mut R) -> Level {
        self.levels[r.u() as usize]
    }
    fn expr(&self, r: &mut R) -> Expr {
        self.exprs[r.u() as usize]
    }
    fn mk(&mut self, e: E) -> Expr {
        let n = Node::of(e);
        if self.persist {
            return self.st.ex.intern_persisted(&self.st.lv, n).expect("the persistent segment is full");
        }
        self.st.ex.intern(&self.st.lv, n)
    }
    fn lasting_level(&mut self, l: Level) -> Level {
        if self.persist { self.st.lv.persist(l).expect("the persistent segment is full") } else { l }
    }
    fn add(&mut self, c: Const) {
        if let Some(&j) = self.index.get(&c.name) {
            self.dups.push([self.module, j]);
            return;
        }
        let i = self.consts.len() as u32;
        self.index.insert(c.name, i);
        self.consts.push(c);
    }
    fn binfo(r: &mut R) -> BI {
        match r.byte() {
            0 => BI::Default,
            1 => BI::Implicit,
            2 => BI::StrictImplicit,
            _ => BI::Inst,
        }
    }
    /// A constant's name, universe parameters and type.
    fn common(&self, r: &mut R) -> (Name, Vec<Name>, Expr) {
        let name = self.decl_name(r);
        let lparams = self.names_of(r);
        (name, lparams, self.expr(r))
    }
    fn record(&mut self, r: &mut R) {
        match r.byte() {
            1 => {
                let pre = self.name(r);
                let n = self.st.names.str(pre, r.str());
                self.names.push(n);
            }
            2 => {
                let pre = self.name(r);
                let n = self.st.names.num(pre, r.u());
                self.names.push(n);
            }
            t @ 3..=6 => {
                let l = match t {
                    3 => LNode::Succ(self.level(r)),
                    4 => LNode::Max(self.level(r), self.level(r)),
                    5 => LNode::IMax(self.level(r), self.level(r)),
                    _ => LNode::Param(self.name(r)),
                };
                let l = self.st.lv.mk(l);
                let l = self.lasting_level(l);
                self.levels.push(l);
            }
            t @ 10..=21 => {
                let e = self.expr_record(t, r);
                self.exprs.push(e);
            }
            30 => {
                let (name, lparams, ty) = self.common(r);
                self.add(Const { name, lparams, ty, kind: Kind::Axiom, unsafe_: r.bool() });
            }
            31 => {
                let (name, lparams, ty) = self.common(r);
                let value = self.expr(r);
                let hints = match r.byte() {
                    0 => Hints::Opaque,
                    1 => Hints::Abbrev,
                    _ => Hints::Regular(r.u32()),
                };
                // `DefinitionSafety`: unsafe, safe, partial.
                let safety = r.byte();
                if safety == 2 && !self.persist {
                    self.partial_definitions.push((self.module, name));
                }
                let all = Block::of(name, self.names_of(r));
                self.add(Const { name, lparams, ty, kind: Kind::Def { value, hints, all, partial: safety == 2 }, unsafe_: safety == 0 });
            }
            32 => {
                let (name, lparams, ty) = self.common(r);
                let value = self.expr(r);
                let all = Block::of(name, self.names_of(r));
                self.add(Const { name, lparams, ty, kind: Kind::Opaque { value, all }, unsafe_: r.bool() });
            }
            33 => {
                let (name, lparams, ty) = self.common(r);
                let value = self.expr(r);
                let all = Block::of(name, self.names_of(r));
                self.add(Const { name, lparams, ty, kind: Kind::Thm { value: crate::env::LazyExpr::ready(value), all }, unsafe_: false });
            }
            34 => {
                let (name, lparams, ty) = self.common(r);
                self.add(Const { name, lparams, ty, kind: Kind::Quot(r.byte()), unsafe_: false });
            }
            35 => {
                for _ in 0..r.u() {
                    let (name, lparams, ty) = self.common(r);
                    let (nparams, nindices) = (r.u32(), r.u32());
                    let (all, ctors) = (self.decl_names(r), self.decl_names(r));
                    let nnested = r.u32();
                    let (is_rec, reflexive, unsafe_) = (r.bool(), r.bool(), r.bool());
                    let kind = Kind::Induct { nparams, nindices, all, ctors, is_rec, reflexive, nnested };
                    self.add(Const { name, lparams, ty, kind, unsafe_ });
                }
                for _ in 0..r.u() {
                    let (name, lparams, ty) = self.common(r);
                    let induct = self.decl_name(r);
                    let (cidx, nparams, nfields) = (r.u32(), r.u32(), r.u32());
                    let kind = Kind::Ctor { induct, cidx, nparams, nfields };
                    self.add(Const { name, lparams, ty, kind, unsafe_: r.bool() });
                }
                for _ in 0..r.u() {
                    let (name, lparams, ty) = self.common(r);
                    let all = self.decl_names(r);
                    let (nparams, nindices, nmotives, nminors) = (r.u32(), r.u32(), r.u32(), r.u32());
                    let rules = (0..r.u())
                        .map(|_| {
                            let ctor = self.decl_name(r);
                            let nfields = r.u32();
                            RecRule { ctor, nfields, rhs: self.expr(r) }
                        })
                        .collect();
                    let k = r.bool();
                    let kind = Kind::Rec { all, nparams, nindices, nmotives, nminors, rules, k };
                    self.add(Const { name, lparams, ty, kind, unsafe_: r.bool() });
                }
            }
            36 => {
                let n = self.decl_name(r);
                let lparams = self.names_of(r);
                let (ty, value) = (self.expr(r), self.expr(r));
                let decl_names = self.decl_names(r);
                let (non_rec, num_fixed) = (self.decl_name(r), r.u32());
                let perms = (0..r.u()).map(|_| (0..r.u()).map(|_| r.u32().checked_sub(1)).collect()).collect();
                let rev_deps = (0..r.u()).map(|_| (0..r.u()).map(|_| (0..r.u()).map(|_| r.u32()).collect()).collect()).collect();
                let w = crate::env::WfEqnInfo { lparams, ty, value, decl_names, non_rec, num_fixed, perms, rev_deps, module: self.module };
                self.wf.insert(n, w);
            }
            37 => {
                let n = self.decl_name(r);
                let lparams = self.names_of(r);
                let (ty, value) = (self.expr(r), self.expr(r));
                let decl_names = self.decl_names(r);
                let (rec_arg_pos, num_fixed) = (r.u32(), r.u32());
                let perms = (0..r.u()).map(|_| (0..r.u()).map(|_| r.u32().checked_sub(1)).collect()).collect();
                let rev_deps = (0..r.u()).map(|_| (0..r.u()).map(|_| (0..r.u()).map(|_| r.u32()).collect()).collect()).collect();
                self.structural.insert(n, crate::env::StructuralEqnInfo { lparams, ty, value, decl_names, rec_arg_pos, num_fixed, perms, rev_deps, module: self.module });
            }
            t => panic!("unknown record tag {t} at byte {}", r.at - 1),
        }
    }
    fn expr_record(&mut self, tag: u8, r: &mut R) -> Expr {
        let e = match tag {
            21 => {
                use crate::expr::{KV, KVal};
                let child = self.expr(r);
                let entries = (0..r.u()).map(|_| {
                    let key = self.name(r);
                    let value = match r.byte() {
                        0 => KVal::Str(r.str().into()),
                        1 => KVal::Bool(r.bool()),
                        2 => KVal::Name(self.name(r)),
                        3 => KVal::Nat(r.big()),
                        4 => {
                            let negative = r.bool();
                            let value = num_bigint::BigInt::from(r.big());
                            KVal::Int(if negative { -value } else { value })
                        }
                        5 => KVal::Syntax(bincode::deserialize(r.bytes()).expect("transport syntax")),
                        _ => panic!("unknown transport metadata value"),
                    };
                    (key, value)
                }).collect::<Vec<_>>();
                let kv = KV(self.st.ex.kvs.intern(entries.into_boxed_slice()));
                let kv = if self.persist { self.st.ex.persist_kv(kv) } else { kv };
                E::MData(kv, child)
            }
            // The export keeps one kind of metadata as the annotated expression, the compiler's `borrowed` annotation
            // (`@&`); `noindex` comes with its entries.
            10 => {
                let x = self.expr(r);
                let e = self.st.mark_borrowed(x);
                return if self.persist { self.st.persist(e).expect("the persistent segment is full") } else { e };
            }
            11 => E::BVar(r.u32()),
            12 => {
                let n = r.big();
                match u64::try_from(&n) {
                    Ok(k) => E::Nat(k),
                    Err(_) => {
                        let i = self.st.ex.bignats.intern(n);
                        E::BigNat(if self.persist { self.st.ex.persist_bignat(i) } else { i })
                    }
                }
            }
            13 => {
                let s = r.str().into();
                let i = self.st.ex.strs.intern(s);
                E::Str(if self.persist { self.st.ex.persist_str(i) } else { i })
            }
            14 => E::Sort(self.level(r)),
            15 => {
                let n = self.decl_name(r);
                let us: Vec<Level> = (0..r.u()).map(|_| self.level(r)).collect();
                let us = self.st.lv.list(&us);
                E::Const(n, if self.persist { self.st.lv.persist_list(us).expect("the persistent segment is full") } else { us })
            }
            16 => E::App(self.expr(r), self.expr(r)),
            17 | 18 => {
                let (x, t, b) = (self.name(r), self.expr(r), self.expr(r));
                let bi = Self::binfo(r);
                if tag == 17 { E::Lam(x, bi, t, b) } else { E::Pi(x, bi, t, b) }
            }
            19 => E::Let(self.name(r), self.expr(r), self.expr(r), self.expr(r), r.bool()),
            _ => {
                let structure = self.decl_name(r);
                let mut index = match r.projection_index() {
                    Ok(i) => crate::expr::ProjIndex::Small(i),
                    Err(i) => self.st.ex.proj_index(i),
                };
                if self.persist {
                    index = self.st.ex.persist_proj_index(index);
                }
                E::Proj(structure, index, self.expr(r))
            }
        };
        self.mk(e)
    }
}

/// The environment of the module exports in `dir` (`leapexport --modules=DIR`): `i.bin` for the `i`-th module
/// of `modules.txt`, each numbering its names, levels and expressions from its start.
/// The environment of the module exports in `dir` (`leapexport --modules=DIR`): `i.bin` for the `i`-th module
/// of `modules.txt`, each numbering its names, levels and expressions from its start, with the record of each module
/// and the table of the terms. The modules up to the first whose export differs from what the snapshot in `snap`
/// was built from are not ingested again: the snapshot up to them is the state after them, as ingesting appends.
/// The last result lists partial definitions from the ingested suffix before merging duplicate names.
pub fn build(dir: &std::path::Path, snap: &std::path::Path) -> (Store, Env, Vec<ModuleRec>, Vec<u32>, Vec<[u32; 2]>, Vec<(u32, Name)>) {
    let n = std::fs::read_to_string(dir.join("modules.txt")).expect("modules.txt").lines().count();
    let export = |i| -> Option<memmap2::Mmap> {
        let path = dir.join(format!("{i}.bin"));
        let file = std::fs::File::open(&path).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
        if file.metadata().unwrap_or_else(|e| panic!("{}: {e}", path.display())).len() == 0 {
            return None;
        }
        Some(crate::artifact::map_immutable(&file).expect("map module export"))
    };
    let hashes: Vec<u64> = (0..n).map(|i| hash(export(i).as_deref().unwrap_or(&[]))).collect();
    let mut recs = if crate::env::export_format(dir).expect("export format") == crate::env::export_format(snap).expect("snapshot export format") {
        crate::env::read_modules(snap)
    } else {
        Vec::new()
    };
    // Recursion metadata and constants share the same retained module prefix.
    let old_wf = crate::env::read_wf(snap);
    let old_structural = crate::env::read_structural(snap);
    let keep = if old_wf.is_some() && old_structural.is_some() { recs.iter().zip(&hashes).take_while(|(r, h)| r.hash == **h).count() } else { 0 };
    recs.truncate(keep);
    let prefix = recs.last().map(|r| r.bounds[4] as usize);
    let (st, consts) = match recs.last() {
        Some(r) => crate::env::load_prefix(snap, &r.bounds),
        None => (Store::empty(), Vec::new()),
    };
    let index = consts.iter().enumerate().map(|(i, c)| (c.name, i as u32)).collect();
    let wf = old_wf.unwrap_or_default().into_iter().filter(|(_, w)| (w.module as usize) < keep).collect();
    let structural = old_structural.unwrap_or_default().into_iter().filter(|(_, x)| (x.module as usize) < keep).collect();
    let dups = crate::env::read_dups(snap).into_iter().filter(|[m, _]| (*m as usize) < keep).collect();
    let mut b = Builder { st, module: 0, renamed: FxHashMap::default(), wf, structural, consts, index, dups, partial_definitions: Vec::new(), names: Vec::new(), levels: Vec::new(), exprs: Vec::new(), persist: false };
    for i in keep..n {
        b.module = i as u32;
        (b.names, b.levels) = (vec![Name::ANON], vec![LevelStore::ZERO]);
        b.exprs.clear();
        let bytes = export(i);
        let slice = bytes.as_deref().unwrap_or(&[]);
        if crate::build::const_section::is_const_section(slice) {
            let (consts, wf, structural) = crate::build::const_section::read_all(&mut b.st, b.module, slice, &b.renamed, b.persist);
            for c in consts {
                if matches!(c.kind, Kind::Def { partial: true, .. }) && !b.persist {
                    b.partial_definitions.push((b.module, c.name));
                }
                b.add(c);
            }
            b.wf.extend(wf);
            b.structural.extend(structural);
        } else {
            let mut r = R { b: slice, at: 0 };
            while r.at < slice.len() {
                b.record(&mut r);
            }
        }
        let st = &b.st;
        let bounds = [st.names.len(), st.names.sym_count(), st.lv.len(), st.lv.list_len(), st.ex.len(), st.ex.bignats.len(), st.ex.strs.len(), b.consts.len()];
        recs.push(ModuleRec { hash: hashes[i], bounds: bounds.map(|x| x as u32) });
    }
    // The table of the snapshot's terms is the one a full build makes: its prefix's with the new terms inserted in
    // order, when it keeps its size.
    let table = match prefix {
        Some(p) if expr::table_cap(b.st.ex.len()) == b.st.ex.base_table_len() => {
            let mut t = crate::env::prefix_table(snap, p);
            for (j, hash) in b.st.ex.local_hashes().enumerate() {
                expr::table_insert(&mut t, (p + j) as u32, hash);
            }
            t
        }
        _ => b.st.ex.snapshot_table(),
    };
    let mut env = Env::new(b.consts);
    env.tables.wf = b.wf.into();
    env.tables.structural = b.structural.into();
    (b.st, env, recs, table, b.dups, b.partial_definitions)
}

/// The constants of one module's export `bytes`, their terms made in `st`.
pub fn read_module(st: Store, bytes: &[u8]) -> (Store, Vec<Const>) {
    let (st, consts, _, _) = read_module_rec(st, 0, bytes, FxHashMap::default());
    (st, consts)
}

/// The constants and recursion equation metadata (`wf`, `structural`) of one module's export `bytes`.
pub fn read_module_rec(st: Store, module: u32, bytes: &[u8], renamed: FxHashMap<Name, Name>) -> (Store, Vec<Const>, FxHashMap<Name, crate::env::WfEqnInfo>, FxHashMap<Name, crate::env::StructuralEqnInfo>) {
    read_module_with(st, module, bytes, renamed, false)
}

/// [`read_module_rec`] with its terms, levels and literals made in the store's persistent segment: the module's
/// constants (a restored module's, a stand-in's) join the environment, which keeps them, so each is interned once.
pub fn read_module_persisted(st: Store, module: u32, bytes: &[u8], renamed: FxHashMap<Name, Name>) -> (Store, Vec<Const>, FxHashMap<Name, crate::env::WfEqnInfo>, FxHashMap<Name, crate::env::StructuralEqnInfo>) {
    read_module_with(st, module, bytes, renamed, true)
}

fn read_module_with(mut st: Store, module: u32, bytes: &[u8], renamed: FxHashMap<Name, Name>, persist: bool) -> (Store, Vec<Const>, FxHashMap<Name, crate::env::WfEqnInfo>, FxHashMap<Name, crate::env::StructuralEqnInfo>) {
    if crate::build::const_section::is_const_section(bytes) {
        let (consts, wf, structural) = crate::build::const_section::read_all(&mut st, module, bytes, &renamed, persist);
        return (st, consts, wf, structural);
    }
    let mut b = Builder { st, module, renamed, wf: FxHashMap::default(), structural: FxHashMap::default(), consts: Vec::new(), index: FxHashMap::default(), dups: Vec::new(), partial_definitions: Vec::new(), names: vec![Name::ANON], levels: vec![LevelStore::ZERO], exprs: Vec::new(), persist };
    let mut r = R { b: bytes, at: 0 };
    while r.at < bytes.len() {
        b.record(&mut r);
    }
    (b.st, b.consts, b.wf, b.structural)
}

/// A hash of a module's export, to tell whether it changed.
fn hash(b: &[u8]) -> u64 {
    let mut h = b.len() as u64;
    let mut words = b.chunks_exact(8);
    for w in &mut words {
        h = (h.rotate_left(5) ^ u64::from_le_bytes(w.try_into().unwrap())).wrapping_mul(0x517c_c1b7_2722_0a95);
    }
    for &x in words.remainder() {
        h = (h.rotate_left(5) ^ x as u64).wrapping_mul(0x517c_c1b7_2722_0a95);
    }
    h
}

#[cfg(test)]
mod structural_source_tests {
    use super::*;

    #[test]
    fn structural_equation_source_survives_module_transport() {
        let mut st = Store::empty();
        let name = st.names.of("source");
        let binder = st.names.of("unused");
        let prop = st.prop();
        let bound = st.bvar(0);
        let outer = st.bvar(1);
        let body = st.mk(E::Let(binder, prop, bound, outer, false));
        let value = st.lam(binder, BI::Default, prop, body);
        let ty = st.pi(binder, BI::Default, prop, prop);
        let info = crate::env::StructuralEqnInfo {
            lparams: vec![], ty, value, decl_names: vec![name], rec_arg_pos: 1, num_fixed: 1,
            perms: vec![vec![Some(0), None]], rev_deps: vec![vec![vec![1], vec![]]], module: 0,
        };
        let constant = Const { name, lparams: vec![], ty, kind: Kind::Axiom, unsafe_: false };
        let bytes = crate::build::write::Writer::module(&st, &[&constant], &FxHashMap::from_iter([(name, info.clone())]));
        let mut b = Builder { st, module: 0, renamed: FxHashMap::default(), wf: FxHashMap::default(), structural: FxHashMap::default(), consts: vec![], index: FxHashMap::default(), dups: vec![], partial_definitions: Vec::new(), names: vec![Name::ANON], levels: vec![LevelStore::ZERO], exprs: vec![], persist: false };
        let mut r = R { b: &bytes, at: 0 };
        while r.at < bytes.len() { b.record(&mut r); }
        let actual = &b.structural[&name];
        assert_eq!(actual.ty, ty);
        assert_eq!(actual.value, value);
        assert_eq!(actual.decl_names, info.decl_names);
        assert_eq!(actual.rec_arg_pos, info.rec_arg_pos);
        assert_eq!(actual.num_fixed, info.num_fixed);
        assert_eq!(actual.perms, info.perms);
        assert_eq!(actual.rev_deps, info.rev_deps);
    }
}
