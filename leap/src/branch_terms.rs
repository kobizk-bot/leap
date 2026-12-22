//! A compact graph of declaration-local terms that can be moved between elaborator stores.
use crate::env::Store;
use crate::build::const_section::{InternSink, MutStoreSink, SharedStoreSink};
use crate::expr::{BI, E, Expr, KVal, ProjIndex, syntax_value::SyntaxValue};
use crate::level::{LNode, Level, Levels};
use crate::name::{Name, Part};
use crate::syntax::Syntax;
use num_bigint::{BigInt, BigUint};
use rustc_hash::FxHashMap;
use std::sync::Arc;

#[derive(Debug, PartialEq, Eq)]
enum NameNode {
    Inherited(Name),
    Anon,
    Str(u32, Box<str>),
    Num(u32, u64),
}
#[derive(Debug, PartialEq, Eq)]
enum LevelNode {
    Inherited(Level),
    Zero,
    Succ(u32),
    Max(u32, u32),
    IMax(u32, u32),
    Param(u32),
    MVar(u32),
}
#[derive(Debug, PartialEq, Eq)]
enum Value {
    Str(Box<str>),
    Bool(bool),
    Name(u32),
    Nat(BigUint),
    Int(BigInt),
    Syntax(Vec<u8>),
}
#[derive(Debug, PartialEq, Eq)]
enum Projection {
    Small(u32),
    Big(BigUint),
}
#[derive(Debug, PartialEq, Eq)]
enum ExprNode {
    Inherited(Expr),
    BVar(u32),
    FVar(u32),
    MVar(u32),
    Sort(u32),
    Const(u32, u32),
    App(u32, u32),
    Lam(u32, BI, u32, u32),
    Pi(u32, BI, u32, u32),
    Let(u32, u32, u32, u32, bool),
    Nat(u64),
    BigNat(BigUint),
    Str(Box<str>),
    Proj(u32, Projection, u32),
    MData(Vec<(u32, Value)>, u32),
}

/// Terms reachable from `roots`, including their names, levels, literals and metadata. The packet
/// keeps free-variable and metavariable numbers so a branch can recreate its contexts separately.
#[derive(Debug, PartialEq, Eq)]
pub(crate) struct BranchTerms {
    names: Vec<NameNode>,
    levels: Vec<LevelNode>,
    lists: Vec<Vec<u32>>,
    exprs: Vec<ExprNode>,
    roots: RootIndices,
}

/// Native handles at a branch boundary. Names and levels may be used by the context without
/// appearing in an expression root.
#[derive(Default)]
pub(crate) struct TermRoots {
    pub(crate) names: Vec<Name>,
    pub(crate) levels: Vec<Level>,
    pub(crate) exprs: Vec<Expr>,
}

#[derive(Debug, PartialEq, Eq)]
struct RootIndices {
    names: Vec<u32>,
    levels: Vec<u32>,
    exprs: Vec<u32>,
}

/// A proof's nested declarations share the same roots for on-demand
/// lookup and for source-ordered publication into the module.
pub(crate) struct BranchDeclarations {
    pub(crate) terms: BranchTerms,
    pub(crate) entries: Vec<BranchDeclaration>,
    pub(crate) records: Vec<serde_json::Value>,
    pub(crate) realizations: Arc<BranchRealizations>,
}

#[derive(Default)]
pub(crate) struct BranchRealizations {
    pub(crate) constants: Vec<u8>,
    pub(crate) exports: Vec<crate::modules::Exported>,
}

pub(crate) struct BranchDeclaration {
    pub(crate) name: usize,
    pub(crate) levels: std::ops::Range<usize>,
    pub(crate) block: std::ops::Range<usize>,
    pub(crate) kind: crate::elab::decl::AuxKind,
    pub(crate) ty: usize,
    pub(crate) value: usize,
    pub(crate) unsafe_: bool,
    pub(crate) partial: bool,
    pub(crate) exported: crate::modules::Exported,
}

impl BranchDeclaration {
    pub(crate) fn constant(&self, terms: &TermRoots) -> crate::env::Const {
        use crate::env::{Const, Kind, Block};
        use crate::elab::decl::AuxKind;
        let value = terms.exprs[self.value];
        let all = if self.block.is_empty() { Block::Alone } else { Block::Mutual(terms.names[self.block.clone()].to_vec()) };
        let kind = match self.kind {
            AuxKind::Thm | AuxKind::ExposedThm => Kind::Thm { value: value.into(), all },
            AuxKind::Def(hints) => Kind::Def { value, hints, all, partial: self.partial },
            AuxKind::Opaque => Kind::Opaque { value, all },
            AuxKind::Axiom => Kind::Axiom,
        };
        Const {
            name: terms.names[self.name], lparams: terms.names[self.levels.clone()].to_vec(),
            ty: terms.exprs[self.ty], unsafe_: self.unsafe_, kind,
        }
    }
}

/// Syntax and source ranges transported without sharing their thread-local `Arc` nodes.
pub(crate) struct BranchSyntax(Vec<u8>);

impl BranchSyntax {
    pub(crate) fn capture(stx: &Syntax, st: &Store, source: &Arc<str>) -> Self {
        let value = SyntaxValue::capture(stx, &st.names, source);
        Self(bincode::serialize(&value).expect("branch syntax"))
    }

    pub(crate) fn replay(self, st: &mut Store) -> Syntax {
        let value: SyntaxValue = bincode::deserialize(&self.0).expect("branch syntax");
        value.to_syntax(&mut st.names)
    }
}

struct Capture<'a> {
    st: &'a Store,
    shared_prefix: bool,
    packet: BranchTerms,
    names: FxHashMap<Name, u32>,
    levels: FxHashMap<Level, u32>,
    lists: FxHashMap<Levels, u32>,
    exprs: FxHashMap<Expr, u32>,
}

impl<'a> Capture<'a> {
    fn new(st: &'a Store) -> Self {
        let mut names = FxHashMap::default();
        names.insert(Name::ANON, 0);
        let mut levels = FxHashMap::default();
        levels.insert(Level(0), 0);
        Self {
            st,
            shared_prefix: false,
            packet: BranchTerms {
                names: vec![NameNode::Anon],
                levels: vec![LevelNode::Zero],
                lists: Vec::new(),
                exprs: Vec::new(),
                roots: RootIndices {
                    names: Vec::new(),
                    levels: Vec::new(),
                    exprs: Vec::new(),
                },
            },
            names,
            levels,
            lists: FxHashMap::default(),
            exprs: FxHashMap::default(),
        }
    }

    fn name(&mut self, n: Name) -> u32 {
        if let Some(&id) = self.names.get(&n) {
            return id;
        }
        let node = if self.shared_prefix && self.st.names.is_stable(n) {
            NameNode::Inherited(n)
        } else {
            let parent = self.name(self.st.names.prefix(n));
            match self.st.names.part(n) {
                Part::Str(s) => NameNode::Str(parent, self.st.names.sym_str(s).into()),
                Part::Num(k) => NameNode::Num(parent, k),
            }
        };
        let id = self.packet.names.len() as u32;
        self.packet.names.push(node);
        self.names.insert(n, id);
        id
    }

    fn level(&mut self, root: Level) -> u32 {
        let mut pending = vec![(root, false)];
        while let Some((l, ready)) = pending.pop() {
            if self.levels.contains_key(&l) {
                continue;
            }
            if self.shared_prefix && self.st.lv.is_stable(l) {
                self.levels.insert(l, self.packet.levels.len() as u32);
                self.packet.levels.push(LevelNode::Inherited(l));
                continue;
            }
            let node = self.st.lv.get(l);
            if !ready {
                pending.push((l, true));
                match node {
                    LNode::Succ(a) => pending.push((a, false)),
                    LNode::Max(a, b) | LNode::IMax(a, b) => {
                        pending.extend([(a, false), (b, false)])
                    }
                    _ => {}
                }
                continue;
            }
            let node = match node {
                LNode::Zero => LevelNode::Zero,
                LNode::Succ(a) => LevelNode::Succ(self.levels[&a]),
                LNode::Max(a, b) => LevelNode::Max(self.levels[&a], self.levels[&b]),
                LNode::IMax(a, b) => LevelNode::IMax(self.levels[&a], self.levels[&b]),
                LNode::Param(n) => LevelNode::Param(self.name(n)),
                LNode::MVar(id) => LevelNode::MVar(id),
            };
            let id = self.packet.levels.len() as u32;
            self.packet.levels.push(node);
            self.levels.insert(l, id);
        }
        self.levels[&root]
    }

    fn list(&mut self, ls: Levels) -> u32 {
        if let Some(&id) = self.lists.get(&ls) {
            return id;
        }
        let items = self.st.lv.list_get(ls).to_vec();
        let items = items.into_iter().map(|l| self.level(l)).collect();
        let id = self.packet.lists.len() as u32;
        self.packet.lists.push(items);
        self.lists.insert(ls, id);
        id
    }

    fn value(&mut self, value: &KVal) -> Value {
        match value {
            KVal::Str(s) => Value::Str(s.clone()),
            KVal::Bool(b) => Value::Bool(*b),
            KVal::Name(n) => Value::Name(self.name(*n)),
            KVal::Nat(n) => Value::Nat(n.clone()),
            KVal::Int(n) => Value::Int(n.clone()),
            KVal::Syntax(stx) => {
                Value::Syntax(bincode::serialize(stx.as_ref()).expect("syntax metadata"))
            }
        }
    }

    fn expr(&mut self, root: Expr) -> u32 {
        let mut pending = vec![(root, false)];
        while let Some((e, ready)) = pending.pop() {
            if self.exprs.contains_key(&e) {
                continue;
            }
            if self.shared_prefix && self.st.ex.is_stable(e) {
                self.exprs.insert(e, self.packet.exprs.len() as u32);
                self.packet.exprs.push(ExprNode::Inherited(e));
                continue;
            }
            let node = self.st.get(e);
            if !ready {
                pending.push((e, true));
                match node {
                    E::App(f, a) => pending.extend([(f, false), (a, false)]),
                    E::Lam(_, _, t, b) | E::Pi(_, _, t, b) => {
                        pending.extend([(t, false), (b, false)])
                    }
                    E::Let(_, t, v, b, _) => pending.extend([(t, false), (v, false), (b, false)]),
                    E::Proj(_, _, y) | E::MData(_, y) => pending.push((y, false)),
                    _ => {}
                }
                continue;
            }
            let node = match node {
                E::BVar(id) => ExprNode::BVar(id),
                E::FVar(id) => ExprNode::FVar(id),
                E::MVar(id) => ExprNode::MVar(id),
                E::Sort(l) => ExprNode::Sort(self.level(l)),
                E::Const(n, us) => ExprNode::Const(self.name(n), self.list(us)),
                E::App(f, a) => ExprNode::App(self.exprs[&f], self.exprs[&a]),
                E::Lam(n, bi, t, b) => {
                    ExprNode::Lam(self.name(n), bi, self.exprs[&t], self.exprs[&b])
                }
                E::Pi(n, bi, t, b) => {
                    ExprNode::Pi(self.name(n), bi, self.exprs[&t], self.exprs[&b])
                }
                E::Let(n, t, v, b, nd) => ExprNode::Let(
                    self.name(n),
                    self.exprs[&t],
                    self.exprs[&v],
                    self.exprs[&b],
                    nd,
                ),
                E::Nat(n) => ExprNode::Nat(n),
                E::BigNat(i) => ExprNode::BigNat(self.st.ex.bignats[i as usize].clone()),
                E::Str(i) => ExprNode::Str(self.st.ex.strs[i as usize].clone()),
                E::Proj(n, index, y) => {
                    let index = match index {
                        ProjIndex::Small(i) => Projection::Small(i),
                        ProjIndex::Big(i) => {
                            Projection::Big(self.st.ex.bignats[i as usize].clone())
                        }
                    };
                    ExprNode::Proj(self.name(n), index, self.exprs[&y])
                }
                E::MData(kv, y) => {
                    let entries = self.st.kv_entries(kv).to_vec();
                    let entries = entries
                        .iter()
                        .map(|(n, v)| (self.name(*n), self.value(v)))
                        .collect();
                    ExprNode::MData(entries, self.exprs[&y])
                }
            };
            let id = self.packet.exprs.len() as u32;
            self.packet.exprs.push(node);
            self.exprs.insert(e, id);
        }
        self.exprs[&root]
    }
}

impl BranchTerms {
    pub(crate) fn capture(st: &Store, roots: &TermRoots) -> Self {
        Self::collect(Capture::new(st), roots)
    }

    /// A reply goes back to the owner of the input version. Stop at every
    /// inherited ID, including those deep inside a reader's new terms.
    pub(crate) fn returning(st: &Store, roots: &TermRoots) -> Self {
        assert!(st.names.is_reader(), "returning terms requires a published prefix");
        Self::relative(st, roots)
    }

    /// The command's two stores agree on the published prefix. Only the
    /// local declaration context and private additions need new indices.
    pub(crate) fn relative(st: &Store, roots: &TermRoots) -> Self {
        let mut c = Capture::new(st);
        c.shared_prefix = true;
        Self::collect(c, roots)
    }

    fn collect(mut c: Capture<'_>, roots: &TermRoots) -> Self {
        let exprs = roots.exprs.iter().map(|&e| c.expr(e)).collect();
        let levels = roots.levels.iter().map(|&l| c.level(l)).collect();
        let names = roots.names.iter().map(|&n| c.name(n)).collect();
        c.packet.roots = RootIndices {
            names,
            levels,
            exprs,
        };
        c.packet
    }

    /// Intern the graph in another store and return its roots in capture order.
    pub(crate) fn replay(&self, st: &mut Store) -> TermRoots {
        self.intern(&mut MutStoreSink { st, persist: false, renamed: &FxHashMap::default() })
    }

    /// Reading a completed proof from an older environment may only add
    /// persistent terms to the reader's own store.
    pub(crate) fn read(&self, st: &Store) -> TermRoots {
        self.intern(&mut SharedStoreSink { st })
    }

    fn intern(&self, sink: &mut impl InternSink) -> TermRoots {
        let mut names = Vec::with_capacity(self.names.len());
        for node in &self.names {
            let n = match *node {
                NameNode::Inherited(n) => n,
                NameNode::Anon => Name::ANON,
                NameNode::Str(p, ref s) => sink.intern_name_str(names[p as usize], s),
                NameNode::Num(p, k) => sink.intern_name_num(names[p as usize], k),
            };
            names.push(n);
        }
        let mut levels = Vec::with_capacity(self.levels.len());
        for node in &self.levels {
            let l = match *node {
                LevelNode::Inherited(l) => l,
                LevelNode::Zero => Level(0),
                LevelNode::Succ(a) => sink.intern_level(LNode::Succ(levels[a as usize])),
                LevelNode::Max(a, b) => {
                    sink.intern_level(LNode::Max(levels[a as usize], levels[b as usize]))
                }
                LevelNode::IMax(a, b) => sink.intern_level(LNode::IMax(levels[a as usize], levels[b as usize])),
                LevelNode::Param(n) => sink.intern_level(LNode::Param(names[n as usize])),
                LevelNode::MVar(id) => sink.intern_level(LNode::MVar(id)),
            };
            levels.push(l);
        }
        let lists: Vec<Levels> = self
            .lists
            .iter()
            .map(|ls| {
                sink.intern_level_list(
                    &ls.iter()
                        .map(|&i| levels[i as usize])
                        .collect::<Vec<_>>(),
                )
            })
            .collect();
        let mut exprs = Vec::with_capacity(self.exprs.len());
        for node in &self.exprs {
            let e = match *node {
                ExprNode::Inherited(e) => {
                    exprs.push(e);
                    continue;
                }
                ExprNode::BVar(id) => E::BVar(id),
                ExprNode::FVar(id) => E::FVar(id),
                ExprNode::MVar(id) => E::MVar(id),
                ExprNode::Sort(l) => E::Sort(levels[l as usize]),
                ExprNode::Const(n, us) => E::Const(names[n as usize], lists[us as usize]),
                ExprNode::App(f, a) => E::App(exprs[f as usize], exprs[a as usize]),
                ExprNode::Lam(n, bi, t, b) => {
                    E::Lam(names[n as usize], bi, exprs[t as usize], exprs[b as usize])
                }
                ExprNode::Pi(n, bi, t, b) => {
                    E::Pi(names[n as usize], bi, exprs[t as usize], exprs[b as usize])
                }
                ExprNode::Let(n, t, v, b, nd) => E::Let(
                    names[n as usize],
                    exprs[t as usize],
                    exprs[v as usize],
                    exprs[b as usize],
                    nd,
                ),
                ExprNode::Nat(n) => E::Nat(n),
                ExprNode::BigNat(ref n) => E::BigNat(sink.intern_bignat(n.clone())),
                ExprNode::Str(ref s) => E::Str(sink.intern_str(s.clone())),
                ExprNode::Proj(n, ref i, y) => {
                    let i = match i {
                        Projection::Small(i) => ProjIndex::Small(*i),
                        Projection::Big(i) => ProjIndex::Big(sink.intern_bignat(i.clone())),
                    };
                    E::Proj(names[n as usize], i, exprs[y as usize])
                }
                ExprNode::MData(ref entries, y) => {
                    let entries = entries
                        .iter()
                        .map(|(n, v)| {
                            let v = match v {
                                Value::Str(s) => KVal::Str(s.clone()),
                                Value::Bool(b) => KVal::Bool(*b),
                                Value::Name(n) => KVal::Name(names[*n as usize]),
                                Value::Nat(n) => KVal::Nat(n.clone()),
                                Value::Int(n) => KVal::Int(n.clone()),
                                Value::Syntax(bytes) => KVal::Syntax(Arc::new(
                                    bincode::deserialize::<SyntaxValue>(bytes)
                                        .expect("syntax metadata"),
                                )),
                            };
                            (names[*n as usize], v)
                        })
                        .collect::<Vec<_>>();
                    E::MData(sink.intern_kv(entries.into_boxed_slice()), exprs[y as usize])
                }
            };
            exprs.push(sink.intern_node(crate::expr::Node::of(e)));
        }
        TermRoots {
            names: self
                .roots
                .names
                .iter()
                .map(|&i| names[i as usize])
                .collect(),
            levels: self
                .roots
                .levels
                .iter()
                .map(|&i| levels[i as usize])
                .collect(),
            exprs: self
                .roots
                .exprs
                .iter()
                .map(|&i| exprs[i as usize])
                .collect(),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::syntax::Syntax;

    #[test]
    fn replies_intern_only_the_private_suffix_even_after_owner_growth() {
        let mut owner = Store::empty();
        let base = owner.names.of("Shared.argument");
        let level = owner.lv.param(base);
        let levels = owner.lv.list(&[level]);
        let mut inherited = owner.mk(E::Const(base, levels));
        for _ in 0..100 { inherited = owner.mk(E::App(inherited, inherited)); }
        owner.set_checkpoint();
        let mut reader = owner.publish().branch(Default::default());
        let result_name = reader.names.of("Shared.result");
        let result_level = reader.lv.succ(level);
        let ty = reader.mk(E::Sort(result_level));
        let answer = reader.mk(E::Lam(result_name, BI::Default, ty, inherited));
        let local = BranchTerms::returning(&reader, &TermRoots {
            names: vec![base, result_name], levels: vec![level, result_level], exprs: vec![answer],
        });
        assert_eq!(local.exprs.len(), 3);
        drop(reader);
        let other = owner.names.of("Shared.other");
        owner.lv.param(other);
        owner.mk(E::Nat(42));
        let roots = local.replay(&mut owner);
        assert_eq!(roots.names[0], base);
        assert_ne!(roots.names[1], other);
        assert_eq!(owner.names.display(roots.names[1]), "Shared.result");
        assert_eq!(roots.levels, [level, owner.lv.succ(level)]);
        let ty = owner.mk(E::Sort(roots.levels[1]));
        assert_eq!(owner.get(roots.exprs[0]), E::Lam(roots.names[1], BI::Default, ty, inherited));
    }

    #[test]
    fn local_terms_round_trip_between_different_stores() {
        fn assert_send<T: Send>() {}
        assert_send::<BranchTerms>();
        assert_send::<BranchSyntax>();

        let mut source = Store::empty();
        let name = source.names.of("Proof.branch.field");
        let binder = source.names.of("x");
        let universe = source.lv.mk(LNode::MVar(7));
        let succ = source.lv.mk(LNode::Succ(universe));
        let levels = source.lv.list(&[succ]);
        let constant = source.mk(E::Const(name, levels));
        let fvar = source.mk(E::FVar(12));
        let mvar = source.mk(E::MVar(4));
        let applied = source.mk(E::App(constant, fvar));
        let applied = source.mk(E::App(applied, mvar));
        let ty = source.mk(E::Sort(succ));
        let lambda = source.mk(E::Lam(binder, BI::Implicit, ty, applied));
        let big: BigUint = BigUint::from(1u64) << 100usize;
        let big_index = source.ex.proj_index(big.clone());
        let projection = source.mk(E::Proj(name, big_index, lambda));
        let literal_index = source.ex.bignats.intern(big.clone());
        let literal = source.mk(E::BigNat(literal_index));
        let string_index = source.ex.strs.intern("branch value".into());
        let string = source.mk(E::Str(string_index));
        let syntax = SyntaxValue::capture(&Syntax::missing(), &source.names, &Arc::<str>::from(""));
        let metadata = source.kv(&[
            (name, KVal::Str("text".into())),
            (binder, KVal::Bool(true)),
            (name, KVal::Name(binder)),
            (binder, KVal::Nat(big)),
            (name, KVal::Int((-17).into())),
            (binder, KVal::Syntax(Arc::new(syntax))),
        ]);
        let root = source.mk(E::MData(metadata, projection));
        let extra_name = source.names.of("only.context.uses.this");
        let extra_level = source.lv.mk(LNode::Param(extra_name));
        let roots = TermRoots {
            names: vec![extra_name],
            levels: vec![extra_level],
            exprs: vec![root, literal, string, ty],
        };
        let original = BranchTerms::capture(&source, &roots);

        let mut target = Store::empty();
        target.names.of("another.name.first");
        let first = target.mk(E::Nat(991));
        assert_ne!(first, root);
        let copied = BranchTerms::capture(&source, &roots).replay(&mut target);
        assert_eq!(BranchTerms::capture(&target, &copied), original);

        let syntax = Syntax::node(name, vec![Syntax::ident(binder), Syntax::atom("proof")]);
        let source_text: Arc<str> = "proof".into();
        let copied = BranchSyntax::capture(&syntax, &source, &source_text).replay(&mut target);
        assert_eq!(
            target.names.display(copied.kind()),
            source.names.display(name)
        );
        assert_eq!(
            target.names.display(copied.arg(0).ident_name().unwrap()),
            source.names.display(binder)
        );
        assert_eq!(copied.arg(1).atom_val(), Some("proof"));
    }
}
