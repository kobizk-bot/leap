//! A module's output in the binary form of the per-module export (`leapexport --modules`, see
//! `bench/term-elab/export/LeapExport/Binary.lean`), the form build-env ingests and the equivalence check reads: the
//! names, levels and terms its constants mention, numbered from the file's start, each before its first use, then
//! the constants. A definition's, theorem's or opaque's mutual block (`all`) is not kept in the environment and is
//! written empty, and a partial definition is written unsafe; metadata is dropped, as the export drops it.
use crate::env::{Const, Env, Hints, Kind, Store};
use crate::expr::{E, Expr, BI};
use crate::level::{LNode, Level, LevelStore};
use crate::name::{Name, Part};
use rustc_hash::FxHashMap;

// A kernel batch can touch just a few terms in each populated block of the persistent store.
const EXPR_BLOCK: usize = 128;
const EXPR_WINDOW: usize = 4_096_000;

pub struct Writer<'a> {
    st: &'a Store,
    env: Option<&'a Env>,
    out: Vec<u8>,
    names: FxHashMap<Name, u64>,
    levels: FxHashMap<Level, u64>,
    exprs: FxHashMap<Expr, u32>,
    persist_start: u32,
    persisted_exprs: Vec<Option<Box<[u32; EXPR_BLOCK]>>>,
    stack: Vec<(Expr, bool)>,
    /// Each distinct Expr contributes at most one record. The store excludes u32::MAX,
    /// so zero-based record IDs fit in u32 with u32::MAX free for an empty slot.
    n_exprs: u32,
    metadata: bool,
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::expr::{KV, KVal};

    #[test]
    fn expression_ids_span_sparse_blocks_and_the_hash_table() {
        let st = Store::empty();
        let start = st.ex.persist_start();
        let mut w = Writer::new(&st);
        let offsets = [0, EXPR_BLOCK - 1, EXPR_BLOCK, EXPR_BLOCK * 3, EXPR_WINDOW - 1, EXPR_WINDOW];
        for (i, offset) in offsets.into_iter().enumerate() {
            let e = Expr(start + offset as u32);
            assert_eq!(w.get_expr(e), None);
            w.put_expr(e, i as u32);
        }
        w.put_expr(Expr(start - 1), u32::MAX - 1);
        assert_eq!(w.get_expr(Expr(start - 1)), Some(u32::MAX - 1));
        assert_eq!(w.get_expr(Expr(start + 1)), None);
        assert_eq!(w.get_expr(Expr(start + 2 * EXPR_BLOCK as u32)), None);
        for (i, offset) in offsets.into_iter().enumerate() {
            assert_eq!(w.get_expr(Expr(start + offset as u32)), Some(i as u32));
        }
    }

    #[test]
    fn ordered_transport_preserves_shared_terms_across_expression_blocks() {
        let mut st = Store::empty();
        let mut term = st.prop();
        st.set_checkpoint();
        for _ in 0..(2 * EXPR_BLOCK + 256) {
            term = st.mk(E::App(term, term));
        }
        assert!(term.0 >= st.ex.persist_start() + 2 * EXPR_BLOCK as u32);
        let a = Const { name: st.names.of("a"), lparams: vec![], ty: term, kind: Kind::Axiom, unsafe_: false };
        let b = Const { name: st.names.of("b"), lparams: vec![], ty: term, kind: Kind::Axiom, unsafe_: false };
        let (packet, order) = Writer::transport_ordered(&st, &[&b, &a, &b]);
        assert_eq!(order.iter().map(|c| c.name).collect::<Vec<_>>(), [b.name, a.name]);
        let mut hashed = Writer::new(&st);
        hashed.persist_start = u32::MAX;
        hashed.metadata = true;
        hashed.constants(&[&b, &a], |_| {});
        assert_eq!(packet, hashed.out);
        let (st, cs) = crate::ingest::read_module(st, &packet);
        assert_eq!(cs.len(), 2);
        assert_eq!([cs[0].ty, cs[1].ty], [term, term]);
        assert_eq!(Writer::transport(&st, &[&cs[0], &cs[1]]), packet);
    }

    #[test]
    fn smart_unfolding_annotations_round_trip_in_module_definitions() {
        let mut st = Store::empty();
        let prop = st.prop();
        let mut term = prop;
        for key in ["sunfoldMatchAlt", "noindex", "sunfoldMatch", "borrowed"] {
            let k = st.names.of(key);
            let kv = st.kv(&[(k, KVal::Bool(true))]);
            term = st.mdata(kv, term);
        }
        let other = st.names.of("Other.sunfoldMatch");
        let kv = st.kv(&[(other, KVal::Bool(true))]);
        let annotated = st.mdata(kv, term);
        assert_eq!(crate::env::strip_unexported_mdata(&mut st, annotated), term);
        let c = Const { name: st.names.of("f._sunfold"), lparams: vec![], ty: prop,
            kind: Kind::Def { value: annotated, hints: Hints::Abbrev, all: crate::env::Block::Alone, partial: false }, unsafe_: false };
        let packet = Writer::module(&st, &[&c], &FxHashMap::default());
        let (_, cs) = crate::ingest::read_module(st, &packet);
        assert_eq!(cs[0].ready_value(), Some(term));
    }

    #[test]
    fn transport_preserves_metadata_and_keeps_module_exports_identical() {
        let mut st = Store::empty();
        let n = st.names.of("transport");
        let numeric = st.names.num(n, u64::MAX);
        let entries: Vec<_> = [
            KVal::Str("λ\nmetadata".into()), KVal::Bool(false), KVal::Name(numeric),
            KVal::Nat(num_bigint::BigUint::from(1u8) << 130),
            KVal::Int(-(num_bigint::BigInt::from(1u8) << 140usize)),
            KVal::Int(0.into()), KVal::Int(17.into()),
            KVal::Syntax(crate::expr::syntax_value::SyntaxValue::capture(
                &crate::syntax::Syntax::ident(numeric), &st.names, &"".into(),
            ).into()),
        ].into_iter().enumerate().map(|(i, v)| (st.names.num(n, i as u64), v)).collect();
        let kv = KV(st.ex.kvs.intern(entries.into_boxed_slice()));
        let prop = st.prop();
        let ty = st.mk(E::MData(kv, prop));
        let c = Const { name: n, lparams: vec![], ty, kind: Kind::Axiom, unsafe_: false };
        let exported = Writer::module(&st, &[&c], &FxHashMap::default());
        let packet = Writer::transport(&st, &[&c]);
        assert_ne!(packet, exported);
        let (st, cs) = crate::ingest::read_module(st, &packet);
        assert_eq!(cs[0].ty, ty);
        assert_eq!(Writer::module(&st, &cs.iter().collect::<Vec<_>>(), &FxHashMap::default()), exported);
        assert_eq!(Writer::transport(&st, &cs.iter().collect::<Vec<_>>()), packet);
    }
}

impl<'a> Writer<'a> {
    pub fn new(st: &'a Store) -> Writer<'a> {
        let mut w = Writer {
            st,
            env: None,
            out: Vec::new(),
            names: FxHashMap::default(),
            levels: FxHashMap::default(),
            exprs: FxHashMap::default(),
            persist_start: st.ex.persist_start(),
            persisted_exprs: Vec::new(),
            stack: Vec::new(),
            n_exprs: 0,
            metadata: false,
        };
        w.names.insert(Name::ANON, 0);
        w.levels.insert(LevelStore::ZERO, 0);
        w
    }

    fn with_env(st: &'a Store, env: &'a Env) -> Writer<'a> {
        let mut w = Self::new(st);
        w.env = Some(env);
        w
    }

    /// The output of the constants `cs`: a constant of an inductive block comes with the block, written where its
    /// first type is.
    pub fn module(st: &'a Store, cs: &[&Const], structural: &FxHashMap<Name, crate::env::StructuralEqnInfo>) -> Vec<u8> {
        let mut w = Writer::new(st);
        w.constants(cs, |_| {});
        for c in cs {
            if let Some(info) = structural.get(&c.name) { w.structural_eqn(c.name, info); }
        }
        w.out
    }

    /// Like [`Writer::module`], resolving lazy theorem proofs through `env` if any constant in `cs` is lazy.
    pub fn module_in(st: &'a Store, env: &'a Env, cs: &[&Const], structural: &FxHashMap<Name, crate::env::StructuralEqnInfo>) -> Vec<u8> {
        let mut w = Writer::with_env(st, env);
        w.constants(cs, |_| {});
        for c in cs {
            if let Some(info) = structural.get(&c.name) { w.structural_eqn(c.name, info); }
        }
        w.out
    }

    /// The declarations and equation sources needed to reconstruct a checked module, in the random-access binary
    /// layout (`const_section`) with non-proof nodes partitioned ahead of theorem-proof-only nodes.
    pub(crate) fn checkpoint(st: &'a Store, cs: &[&Const], env: &crate::env::Env) -> Vec<u8> {
        super::const_section::write(st, cs, env)
    }

    fn wf_eqn(&mut self, name: Name, info: &crate::env::WfEqnInfo) {
        let name = self.name(name);
        let lparams = self.names_of(&info.lparams);
        let ty = self.expr(info.ty);
        let value = self.expr(info.value);
        let names = self.names_of(&info.decl_names);
        let non_rec = self.name(info.non_rec);
        self.out.push(36);
        self.nat(name);
        self.nats(&lparams);
        self.nat(ty);
        self.nat(value);
        self.nats(&names);
        self.nat(non_rec);
        self.nat(info.num_fixed as u64);
        self.fixed_params(&info.perms, &info.rev_deps);
    }

    /// Declarations exchanged with the kernel process retain every metadata annotation.
    pub fn transport(st: &'a Store, cs: &[&Const]) -> Vec<u8> {
        let mut w = Writer::new(st);
        w.metadata = true;
        w.constants(cs, |_| {});
        w.out
    }

    /// Like [`Writer::transport`], resolving lazy theorem proofs through `env`.
    pub fn transport_in(st: &'a Store, env: &'a Env, cs: &[&Const]) -> Vec<u8> {
        let mut w = Writer::with_env(st, env);
        w.metadata = true;
        w.constants(cs, |_| {});
        w.out
    }

    /// The transport and the declarations in the order its reader reconstructs them.
    pub fn transport_ordered<'b>(st: &'a Store, cs: &[&'b Const]) -> (Vec<u8>, Vec<&'b Const>) {
        let mut w = Writer::new(st);
        w.metadata = true;
        let mut ordered = Vec::new();
        w.constants(cs, |c| ordered.push(c));
        (w.out, ordered)
    }

    /// Like [`Writer::transport_ordered`], resolving lazy theorem proofs through `env`.
    pub fn transport_ordered_in<'b>(st: &'a Store, env: &'a Env, cs: &[&'b Const]) -> (Vec<u8>, Vec<&'b Const>) {
        let mut w = Writer::with_env(st, env);
        w.metadata = true;
        let mut ordered = Vec::new();
        w.constants(cs, |c| ordered.push(c));
        (w.out, ordered)
    }

    fn structural_eqn(&mut self, name: Name, info: &crate::env::StructuralEqnInfo) {
        let name = self.name(name);
        let lparams = self.names_of(&info.lparams);
        let ty = self.expr(info.ty);
        let value = self.expr(info.value);
        let names = self.names_of(&info.decl_names);
        self.out.push(37);
        self.nat(name);
        self.nats(&lparams);
        self.nat(ty);
        self.nat(value);
        self.nats(&names);
        self.nat(info.rec_arg_pos as u64);
        self.nat(info.num_fixed as u64);
        self.fixed_params(&info.perms, &info.rev_deps);
    }

    fn fixed_params(&mut self, perms: &[Vec<Option<u32>>], rev_deps: &[Vec<Vec<u32>>]) {
        self.nat(perms.len() as u64);
        for perm in perms {
            self.nat(perm.len() as u64);
            for k in perm { self.nat(k.map_or(0, |k| k as u64 + 1)); }
        }
        self.nat(rev_deps.len() as u64);
        for deps in rev_deps {
            self.nat(deps.len() as u64);
            for dep in deps {
                self.nat(dep.len() as u64);
                for &k in dep { self.nat(k as u64); }
            }
        }
    }

    fn constants<'b>(&mut self, cs: &[&'b Const], mut written: impl FnMut(&'b Const)) {
        let w = self;
        let by_name: FxHashMap<Name, &Const> = cs.iter().map(|c| (c.name, *c)).collect();
        let mut done = rustc_hash::FxHashSet::default();
        for c in cs {
            if done.contains(&c.name) {
                continue;
            }
            match &c.kind {
                Kind::Induct { all, .. } | Kind::Rec { all, .. } => {
                    let block: Vec<&Const> = all.iter().map(|n| by_name[n]).collect();
                    let ctors: Vec<&Const> = (block.iter())
                        .flat_map(|t| match &t.kind {
                            Kind::Induct { ctors, .. } => ctors.iter().map(|n| by_name[n]).collect(),
                            _ => Vec::new(),
                        })
                        .collect();
                    let recs: Vec<&Const> = (cs.iter().copied())
                        .filter(|r| matches!(&r.kind, Kind::Rec { all: a, .. } if a == all))
                        .collect();
                    for x in block.iter().chain(&ctors).chain(&recs) {
                        if done.insert(x.name) {
                            written(*x);
                        }
                    }
                    w.inductive(&block, &ctors, &recs);
                }
                Kind::Ctor { .. } => {}
                _ => {
                    done.insert(c.name);
                    w.constant(c);
                    written(c);
                }
            }
        }
    }

    fn nat(&mut self, x: impl Into<u64>) {
        let mut x = x.into();
        while x >= 128 {
            self.out.push((x % 128 + 128) as u8);
            x /= 128;
        }
        self.out.push(x as u8);
    }
    fn big(&mut self, x: &num_bigint::BigUint) {
        let digits = x.to_radix_le(128);
        let (last, init) = digits.split_last().expect("a number has a digit");
        for &d in init {
            self.out.push(d + 128);
        }
        self.out.push(*last);
    }
    fn str(&mut self, s: &str) {
        self.nat(s.len() as u64);
        self.out.extend_from_slice(s.as_bytes());
    }
    fn bool(&mut self, b: bool) {
        self.out.push(b as u8);
    }
    fn nats(&mut self, xs: &[u64]) {
        self.nat(xs.len() as u64);
        for &x in xs {
            self.nat(x);
        }
    }

    fn name(&mut self, n: Name) -> u64 {
        if let Some(&i) = self.names.get(&n) {
            return i;
        }
        let st = self.st;
        let pre = self.name(st.names.prefix(n));
        match st.names.part(n) {
            Part::Str(s) => {
                self.out.push(1);
                self.nat(pre);
                self.str(st.names.sym_str(s));
            }
            Part::Num(k) => {
                self.out.push(2);
                self.nat(pre);
                self.nat(k);
            }
        }
        let i = self.names.len() as u64;
        self.names.insert(n, i);
        i
    }
    fn names_of(&mut self, ns: &[Name]) -> Vec<u64> {
        ns.iter().map(|&n| self.name(n)).collect()
    }

    fn level(&mut self, l: Level) -> u64 {
        if let Some(&i) = self.levels.get(&l) {
            return i;
        }
        match self.st.lv.get(l) {
            LNode::Zero => unreachable!("zero is the first level"),
            LNode::Succ(a) => {
                let a = self.level(a);
                self.out.push(3);
                self.nat(a);
            }
            LNode::Max(a, b) => {
                let (a, b) = (self.level(a), self.level(b));
                self.out.push(4);
                self.nat(a);
                self.nat(b);
            }
            LNode::IMax(a, b) => {
                let (a, b) = (self.level(a), self.level(b));
                self.out.push(5);
                self.nat(a);
                self.nat(b);
            }
            LNode::Param(n) => {
                let n = self.name(n);
                self.out.push(6);
                self.nat(n);
            }
            LNode::MVar(_) => panic!("a module's output mentions a universe metavariable"),
        }
        let i = self.levels.len() as u64;
        self.levels.insert(l, i);
        i
    }

    #[inline(always)]
    fn get_expr(&self, e: Expr) -> Option<u32> {
        if e.0 >= self.persist_start {
            let idx = (e.0 - self.persist_start) as usize;
            if idx < EXPR_WINDOW {
                let page = self.persisted_exprs.get(idx / EXPR_BLOCK)?.as_deref()?;
                let v = page[idx % EXPR_BLOCK];
                return (v != u32::MAX).then_some(v);
            }
        }
        self.exprs.get(&e).copied()
    }

    #[inline(always)]
    fn put_expr(&mut self, e: Expr, id: u32) {
        if e.0 >= self.persist_start {
            let idx = (e.0 - self.persist_start) as usize;
            if idx < EXPR_WINDOW {
                let page_idx = idx / EXPR_BLOCK;
                if page_idx >= self.persisted_exprs.len() {
                    self.persisted_exprs.resize_with(page_idx + 1, || None);
                }
                let page = self.persisted_exprs[page_idx].get_or_insert_with(|| Box::new([u32::MAX; EXPR_BLOCK]));
                page[idx % EXPR_BLOCK] = id;
                return;
            }
        }
        self.exprs.insert(e, id);
    }

    /// The index of `e`, its records written first, children before parents.
    fn expr(&mut self, e: Expr) -> u64 {
        u64::from(self.expr_rec(e, 0))
    }

    fn expr_rec(&mut self, e: Expr, depth: u32) -> u32 {
        if let Some(i) = self.get_expr(e) {
            return i;
        }
        if depth >= 256 {
            return self.expr_iter(e);
        }
        let st = self.st;
        let node = st.ex.get(e);
        match node {
            E::App(f, a) => {
                let fi = self.expr_rec(f, depth + 1);
                let ai = self.expr_rec(a, depth + 1);
                self.out.push(16);
                self.nat(fi);
                self.nat(ai);
            }
            E::Lam(x, bi, t, b) | E::Pi(x, bi, t, b) => {
                let ti = self.expr_rec(t, depth + 1);
                let bi_id = self.expr_rec(b, depth + 1);
                let tag = if matches!(node, E::Lam(..)) { 17 } else { 18 };
                let x = self.name(x);
                self.out.push(tag);
                self.nat(x);
                self.nat(ti);
                self.nat(bi_id);
                self.out.push(match bi {
                    BI::Default => 0,
                    BI::Implicit => 1,
                    BI::StrictImplicit => 2,
                    BI::Inst => 3,
                });
            }
            E::Let(x, t, v, b, nondep) => {
                let ti = self.expr_rec(t, depth + 1);
                let vi = self.expr_rec(v, depth + 1);
                let bi = self.expr_rec(b, depth + 1);
                let x = self.name(x);
                self.out.push(19);
                self.nat(x);
                self.nat(ti);
                self.nat(vi);
                self.nat(bi);
                self.bool(nondep);
            }
            E::Proj(s, i, y) => {
                let yi = self.expr_rec(y, depth + 1);
                let s = self.name(s);
                self.out.push(20);
                self.nat(s);
                match i {
                    crate::expr::ProjIndex::Small(i) => self.nat(u64::from(i)),
                    crate::expr::ProjIndex::Big(i) => self.big(&st.ex.bignats[i as usize]),
                }
                self.nat(yi);
            }
            E::MData(kv, y) => {
                let yi = self.expr_rec(y, depth + 1);
                if !self.metadata && !st.is_exported_mdata(kv) {
                    self.put_expr(e, yi);
                    return yi;
                }
                self.expr_record(node);
            }
            _ => self.expr_record(node),
        }
        let id = self.n_exprs;
        self.put_expr(e, id);
        self.n_exprs = id + 1;
        id
    }

    #[cold]
    #[inline(never)]
    fn expr_iter(&mut self, e: Expr) -> u32 {
        let st = self.st;
        self.stack.clear();
        self.stack.push((e, false));
        while let Some((x, ready)) = self.stack.pop() {
            if self.get_expr(x).is_some() {
                continue;
            }
            let node = st.ex.get(x);
            if !ready {
                match node {
                    E::App(f, a) => {
                        match (self.get_expr(f), self.get_expr(a)) {
                            (Some(fi), Some(ai)) => {
                                self.out.push(16);
                                self.nat(fi);
                                self.nat(ai);
                                let id = self.n_exprs;
                                self.put_expr(x, id);
                                self.n_exprs = id + 1;
                                continue;
                            }
                            (fi, ai) => {
                                self.stack.push((x, true));
                                if ai.is_none() { self.stack.push((a, false)); }
                                if fi.is_none() { self.stack.push((f, false)); }
                                continue;
                            }
                        }
                    }
                    E::Lam(_, _, t, b) | E::Pi(_, _, t, b) => {
                        let (ti, bi) = (self.get_expr(t), self.get_expr(b));
                        if ti.is_none() || bi.is_none() {
                            self.stack.push((x, true));
                            if bi.is_none() { self.stack.push((b, false)); }
                            if ti.is_none() { self.stack.push((t, false)); }
                            continue;
                        }
                    }
                    E::Let(_, t, v, b, _) => {
                        let (ti, vi, bi) = (self.get_expr(t), self.get_expr(v), self.get_expr(b));
                        if ti.is_none() || vi.is_none() || bi.is_none() {
                            self.stack.push((x, true));
                            if bi.is_none() { self.stack.push((b, false)); }
                            if vi.is_none() { self.stack.push((v, false)); }
                            if ti.is_none() { self.stack.push((t, false)); }
                            continue;
                        }
                    }
                    E::Proj(_, _, y) | E::MData(_, y) => {
                        if self.get_expr(y).is_none() {
                            self.stack.push((x, true));
                            self.stack.push((y, false));
                            continue;
                        }
                    }
                    _ => {}
                }
            }
            if let E::MData(kv, y) = node
                && !self.metadata
                && !st.is_exported_mdata(kv)
            {
                let i = self.get_expr(y).expect("child written");
                self.put_expr(x, i);
                continue;
            }
            self.expr_record(node);
            let id = self.n_exprs;
            self.put_expr(x, id);
            self.n_exprs = id + 1;
        }
        self.get_expr(e).expect("root written")
    }
    /// The record of a term whose subterms are written.
    fn expr_record(&mut self, node: E) {
        let st = self.st;
        match node {
            E::BVar(i) => {
                self.out.push(11);
                self.nat(i as u64);
            }
            E::Nat(k) => {
                self.out.push(12);
                self.nat(k);
            }
            E::BigNat(i) => {
                self.out.push(12);
                self.big(&st.ex.bignats[i as usize]);
            }
            E::Str(i) => {
                self.out.push(13);
                self.str(&st.ex.strs[i as usize]);
            }
            E::Sort(l) => {
                let l = self.level(l);
                self.out.push(14);
                self.nat(l);
            }
            E::Const(n, us) => {
                let n = self.name(n);
                let us: smallvec::SmallVec<[u64; 8]> = st.lv.list_get(us).iter().map(|&l| self.level(l)).collect();
                self.out.push(15);
                self.nat(n);
                self.nats(&us);
            }
            E::App(f, a) => {
                let (f, a) = (self.get_expr(f).expect("child written"), self.get_expr(a).expect("child written"));
                self.out.push(16);
                self.nat(f);
                self.nat(a);
            }
            E::Lam(x, bi, t, b) | E::Pi(x, bi, t, b) => {
                let tag = if matches!(node, E::Lam(..)) { 17 } else { 18 };
                let x = self.name(x);
                let (t, b) = (self.get_expr(t).expect("child written"), self.get_expr(b).expect("child written"));
                self.out.push(tag);
                self.nat(x);
                self.nat(t);
                self.nat(b);
                self.out.push(match bi {
                    BI::Default => 0,
                    BI::Implicit => 1,
                    BI::StrictImplicit => 2,
                    BI::Inst => 3,
                });
            }
            E::Let(x, t, v, b, nondep) => {
                let x = self.name(x);
                let (t, v, b) = (self.get_expr(t).expect("child written"), self.get_expr(v).expect("child written"), self.get_expr(b).expect("child written"));
                self.out.push(19);
                self.nat(x);
                self.nat(t);
                self.nat(v);
                self.nat(b);
                self.bool(nondep);
            }
            E::Proj(s, i, y) => {
                let s = self.name(s);
                let y = self.get_expr(y).expect("child written");
                self.out.push(20);
                self.nat(s);
                match i {
                    crate::expr::ProjIndex::Small(i) => self.nat(u64::from(i)),
                    crate::expr::ProjIndex::Big(i) => self.big(&st.ex.bignats[i as usize]),
                }
                self.nat(y);
            }
            E::FVar(_) | E::MVar(_) => panic!("a module's output mentions a free variable or a metavariable"),
            E::MData(kv, y) if self.metadata || !st.is_borrowed(kv) => {
                use crate::expr::KVal;
                let entries = st.ex.kvs[kv.0 as usize].to_vec();
                let keys: Vec<_> = entries.iter().map(|(key, value)| {
                    (self.name(*key), if let KVal::Name(n) = value { self.name(*n) } else { 0 })
                }).collect();
                self.out.push(21);
                self.nat(self.get_expr(y).expect("child written"));
                self.nat(entries.len() as u64);
                for ((_, value), (key, name)) in entries.iter().zip(keys) {
                    self.nat(key);
                    match value {
                        KVal::Str(s) => { self.out.push(0); self.str(s); }
                        KVal::Bool(b) => { self.out.push(1); self.bool(*b); }
                        KVal::Name(_) => { self.out.push(2); self.nat(name); }
                        KVal::Nat(n) => { self.out.push(3); self.big(n); }
                        KVal::Int(n) => {
                            self.out.push(4);
                            self.bool(n.sign() == num_bigint::Sign::Minus);
                            self.big(n.magnitude());
                        }
                        KVal::Syntax(s) => {
                            let bytes = bincode::serialize(s).expect("serialize syntax");
                            self.out.push(5);
                            self.nat(bytes.len() as u64);
                            self.out.extend_from_slice(&bytes);
                        }
                    }
                }
            }
            E::MData(_, y) => {
                let y = self.get_expr(y).expect("child written");
                self.out.push(10);
                self.nat(y);
            }
        }
    }

    /// The fields every constant record starts with (its name, universe parameters as a list, type), after the
    /// records they mention.
    fn common(&mut self, c: &Const) -> Vec<u64> {
        let (name, lparams, ty) = (self.name(c.name), self.names_of(&c.lparams), self.expr(c.ty));
        let mut v = vec![name, lparams.len() as u64];
        v.extend(lparams);
        v.push(ty);
        v
    }

    fn constant(&mut self, c: &Const) {
        let head = self.common(c);
        match &c.kind {
            Kind::Axiom => {
                self.out.push(30);
                self.raw(&head);
                self.bool(c.unsafe_);
            }
            Kind::Def { value, hints, partial, .. } => {
                let value = self.expr(*value);
                let all = self.names_of(c.all());
                self.out.push(31);
                self.raw(&head);
                self.nat(value);
                match hints {
                    Hints::Opaque => self.out.push(0),
                    Hints::Abbrev => self.out.push(1),
                    Hints::Regular(h) => {
                        self.out.push(2);
                        self.nat(*h as u64);
                    }
                }
                // `DefinitionSafety`: unsafe, safe, partial.
                self.out.push(if c.unsafe_ { 0 } else if *partial { 2 } else { 1 });
                self.nats(&all);
            }
            Kind::Opaque { value, .. } => {
                let value = self.expr(*value);
                let all = self.names_of(c.all());
                self.out.push(32);
                self.raw(&head);
                self.nat(value);
                self.nats(&all);
                self.bool(c.unsafe_);
            }
            Kind::Thm { value, .. } => {
                let expr = match self.env {
                    Some(env) => env.thm_value(self.st, value).expect("completed theorem in artifact"),
                    None => value.expect_ready(),
                };
                let value = self.expr(expr);
                let all = self.names_of(c.all());
                self.out.push(33);
                self.raw(&head);
                self.nat(value);
                self.nats(&all);
            }
            Kind::Quot(k) => {
                self.out.push(34);
                self.raw(&head);
                self.out.push(*k);
            }
            Kind::Induct { .. } | Kind::Ctor { .. } | Kind::Rec { .. } => unreachable!("inductive blocks are written whole"),
        }
    }

    /// Fields of a record whose records are written already.
    fn raw(&mut self, xs: &[u64]) {
        for &x in xs {
            self.nat(x);
        }
    }

    fn inductive(&mut self, types: &[&Const], ctors: &[&Const], recs: &[&Const]) {
        // Every record the block's fields mention comes before the block's record.
        let mut heads = Vec::new();
        for c in types.iter().chain(ctors).chain(recs) {
            heads.push(self.common(c));
        }
        let mut ty_fields = Vec::new();
        for t in types {
            let Kind::Induct { all, ctors, .. } = &t.kind else { unreachable!() };
            ty_fields.push((self.names_of(all), self.names_of(ctors)));
        }
        let mut ctor_fields = Vec::new();
        for c in ctors {
            let Kind::Ctor { induct, .. } = &c.kind else { unreachable!() };
            ctor_fields.push(self.name(*induct));
        }
        let mut rec_fields = Vec::new();
        for r in recs {
            let Kind::Rec { all, rules, .. } = &r.kind else { unreachable!() };
            let all = self.names_of(all);
            let rules: Vec<(u64, u32, u64)> = rules.iter().map(|ru| (self.name(ru.ctor), ru.nfields, self.expr(ru.rhs))).collect();
            rec_fields.push((all, rules));
        }
        self.out.push(35);
        let mut heads = heads.into_iter();
        self.nat(types.len() as u64);
        for (t, (all, cs)) in types.iter().zip(ty_fields) {
            let Kind::Induct { nparams, nindices, nnested, is_rec, reflexive, .. } = &t.kind else { unreachable!() };
            self.raw(&heads.next().unwrap());
            self.nat(*nparams as u64);
            self.nat(*nindices as u64);
            self.nats(&all);
            self.nats(&cs);
            self.nat(*nnested as u64);
            self.bool(*is_rec);
            self.bool(*reflexive);
            self.bool(t.unsafe_);
        }
        self.nat(ctors.len() as u64);
        for (c, induct) in ctors.iter().zip(ctor_fields) {
            let Kind::Ctor { cidx, nparams, nfields, .. } = &c.kind else { unreachable!() };
            self.raw(&heads.next().unwrap());
            self.nat(induct);
            self.nat(*cidx as u64);
            self.nat(*nparams as u64);
            self.nat(*nfields as u64);
            self.bool(c.unsafe_);
        }
        self.nat(recs.len() as u64);
        for (r, (all, rules)) in recs.iter().zip(rec_fields) {
            let Kind::Rec { nparams, nindices, nmotives, nminors, k, .. } = &r.kind else { unreachable!() };
            self.raw(&heads.next().unwrap());
            self.nats(&all);
            self.nat(*nparams as u64);
            self.nat(*nindices as u64);
            self.nat(*nmotives as u64);
            self.nat(*nminors as u64);
            self.nat(rules.len() as u64);
            for (ctor, nfields, rhs) in rules {
                self.nat(ctor);
                self.nat(nfields as u64);
                self.nat(rhs);
            }
            self.bool(*k);
            self.bool(r.unsafe_);
        }
    }
}
