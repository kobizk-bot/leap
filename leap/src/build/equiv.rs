//! The compatibility check of a file build (bench/file-build.md): a module's output from our stack against stock's
//! export of the same module, under the contract. Both are read into one store. Names users can write in source and
//! all types match a stock elaboration exactly; definition bodies match up to a renaming of auxiliary declarations and up to their
//! binder names (alpha-equivalence, as Lean's `Expr` equality and the kernel compare); a theorem's
//! proof is anything the kernel accepts. An auxiliary declaration is one whose name is internal (`Name.isInternal`: a
//! component starting with `_`), names a matcher or private `unsafe` term helper (or a declaration nested under one),
//! or carries macro scopes. Such names compare up to one injective renaming per module, and one present on one side
//! only does not count. A binder name with macro scopes, which no other declaration
//! refers to, compares up to a renaming of its own declaration that pairs no two of stock's with one of ours; one of
//! stock's pairs with several of ours only when they differ from each other in their last macro scope alone. The constants compare in their universe parameters, kinds and
//! fields, types, and values for all but theorems; the auxiliary theorems definition bodies use are proofs, free as a
//! theorem's proof is, their statements included, and so is a subterm of our constant's type or definition's value
//! that the built module's environment finds a proof, with stock's in its place (the terms around it compare exactly,
//! so stock's proves the same proposition); a definition's reducibility height compares up to what the value's proofs
//! mention. Stock's structurally identical copies of an auxiliary
//! declaration may map to a single one of ours. The elaboration-data records (`TermElab.lean meta`) must be the same
//! set under the same renaming, a record that mentions an auxiliary constant present on one side only, and the namespace
//! record of a namespace only auxiliary constants are in, left out.
//! A module is compatible when what importers read is: the exported constants in their export forms, the
//! elaboration-data records and the parser entries.
use crate::env::{Const, Kind, Store};
use crate::expr::{E, Expr};
use crate::level::{LNode, Level, Levels};
use crate::name::Name;
use rustc_hash::{FxHashMap, FxHashSet};

/// How a module's output differs from stock's.
#[derive(Default)]
pub struct Report {
    /// Constants stock's module has and ours does not.
    pub missing: Vec<Name>,
    /// Constants ours has and stock's does not.
    pub extra: Vec<Name>,
    /// Constants of both that differ, with the first field that does.
    pub differ: Vec<(Name, &'static str)>,
    /// Elaboration-data records stock's has and ours does not.
    pub missing_records: Vec<String>,
    /// Elaboration-data records ours has and stock's does not.
    pub extra_records: Vec<String>,
    /// The renaming's pairs of an auxiliary name of stock's and a different name of ours.
    pub renamed: Vec<(Name, Name)>,
    /// Renamings of two actual, structurally matched declarations in this module.
    pub matched_renames: Vec<(Name, Name)>,
    /// The auxiliary constants of stock's and of ours the renaming pairs with none of the other side's.
    pub one_sided: [Vec<Name>; 2],
    /// The auxiliary theorems stock's and our definition bodies use (with those their statements use): free proofs.
    pub free: [FxHashSet<Name>; 2],
    /// The namespaces (canonical name arrays) of stock's and of ours only auxiliary constants are in: `addDecl`
    /// registers them for auxiliary declarations, which compare free.
    pub aux_namespaces: [Vec<String>; 2],
    /// The kind of each record [`records`] compared (its first field), by its canonical form.
    pub record_kinds: FxHashMap<String, String>,
}

impl Report {
    /// The first difference, `None` when the outputs are compatible.
    pub fn first_difference(&self, names: &crate::name::Names) -> Option<String> {
        if let Some(n) = self.missing.first() {
            Some(format!("missing {}", names.display(*n)))
        } else if let Some(n) = self.extra.first() {
            Some(format!("extra {}", names.display(*n)))
        } else if let Some((n, f)) = self.differ.first() {
            Some(format!("{} differs: {f}", names.display(*n)))
        } else if let Some(x) = self.missing_records.first() {
            Some(format!("missing record {x}"))
        } else {
            self.extra_records.first().map(|x| format!("extra record {x}"))
        }
    }
}

/// Whether `n` is internal, carries macro scopes, or names a matcher or private `unsafe` term helper (or a
/// declaration nested under one).
pub fn auxiliary(names: &crate::name::Names, n: Name) -> bool {
    // `mkAuxName` adds the branch indices followed by the local index.
    let numbered = |s: &str, prefix: &str| {
        s.strip_prefix(prefix).is_some_and(|indices| {
            indices.split('_').all(|i| !i.is_empty() && i.bytes().all(|b| b.is_ascii_digit()))
        })
    };
    let parts = names.parts(n);
    let private = names.is_private(n);
    let user = if private {
        parts.iter().position(|p| matches!(p, crate::name::Part::Num(_))).map_or(&parts[..], |i| &parts[i + 1..])
    } else {
        &parts[..]
    };
    names.has_macro_scopes(n) || user.iter().enumerate().any(|(i, p)| {
        let crate::name::Part::Str(s) = p else { return false };
        let s = names.sym_str(*s);
        s.starts_with('_') || numbered(s, "match_")
            || (private && i > 0 && (numbered(s, "unsafe_") || numbered(s, "unsafe_impl_")))
    })
}

/// What the renaming made: undone back to a checkpoint when a comparison fails.
enum Undo {
    Map(Name),
    Inv(Name),
    BinderMap(Name),
    BinderInv(Name),
    Seen(Expr, Expr),
}

/// The renaming from stock's names to ours, made as the comparison meets them: an auxiliary name may map to any one
/// auxiliary name, every other name to itself, and no two names to the same, except stock's structurally identical
/// copies of one auxiliary declaration, which may map to a single one of ours.
struct Renaming<'a, 'p> {
    st: &'a Store,
    /// Stock's constants by name.
    stock: &'a FxHashMap<Name, &'a Const>,
    /// Stock's module's full constants by name and ours, which an export form leaves out of the comparison.
    consts: &'a [FxHashMap<Name, &'a Const>; 2],
    /// The auxiliary theorems of stock's module and of ours that definition bodies use, and those their statements
    /// use: proofs, free as a theorem's proof is, statements included.
    aux_thms: &'a [FxHashSet<Name>; 2],
    map: FxHashMap<Name, Name>,
    inv: FxHashMap<Name, Name>,
    /// The renaming of the declaration being compared's binder names with macro scopes.
    binders: FxHashMap<Name, Name>,
    /// Whether a definition's value is being compared, whose binder names do not count (a type's do: named arguments
    /// refer to them).
    in_value: bool,
    binders_inv: FxHashMap<Name, Name>,
    /// The pairs of terms found equal in the declaration being compared.
    seen: FxHashSet<(Expr, Expr)>,
    trail: Vec<Undo>,
    /// Our module's environment: which subterms of our constants' types and definitions' values are proofs, free as a
    /// theorem's proof is.
    env: ModuleEnv<'p>,
    /// The pairs of stock's and our subterms the declaration being compared's value compared free as proofs.
    freed: Vec<(Expr, Expr)>,
}

/// The term of one of our constants that a path starts from.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Root {
    Type,
    Value,
}

/// A step from a term of ours to one of its subterms.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Step {
    Function,
    Argument,
    Domain,
    Body,
    LetType,
    LetValue,
    LetBody,
    Projected,
    Annotated,
}

/// What the comparison asks of our module's environment, of names in the comparison's store.
pub trait Environment {
    /// Of the subterms on `path` (from its root) into the type or value of our constant `ours`, the first that is a
    /// proof: the length of the path's prefix that reaches it (`proof_prefix`).
    fn proof_prefix(&mut self, ours: Name, root: Root, path: &[Step]) -> Option<usize>;
    /// The height of the imported constant `n` when it is a definition of regular reducibility.
    fn height(&mut self, n: Name) -> Option<u32>;
}

/// Our module's environment. `None` compares values exactly, as a comparison without it does.
pub type ModuleEnv<'a> = Option<&'a mut dyn Environment>;

/// The declarations and exported interface of one module.
pub(super) struct ModuleOutput<'a> {
    pub(super) constants: &'a [u8],
    pub(super) records: &'a str,
    pub(super) visibility: &'a serde_json::Value,
    pub(super) parser: &'a serde_json::Value,
}

/// Compare a module's exports using the environment and auxiliary names of its own imports.
pub(super) fn module(
    meta: &mut crate::meta::Meta,
    consts: &[&Const],
    stock: ModuleOutput<'_>,
    ours: ModuleOutput<'_>,
    imported: &[(Name, Name)],
) -> (crate::name::Names, Report, Option<String>) {
    let (mut st, stock_consts, our_consts) = comparison_inputs(Store::empty(), stock.constants, ours.constants);
    let live = &meta.st.names;
    // Only the stock names present in the two outputs can be referenced by the comparison.
    let pairs: Vec<_> = imported.iter().copied()
        .filter_map(|(a, b)| Some((find_name(&st.names, live, a)?, b))).collect();
    let imported: Vec<_> = pairs.into_iter()
        .map(|(a, b)| (a, crate::info::name(&mut st.names, &crate::record::name_json(live, b)))).collect();
    let mut env = BuiltModule::new(meta, consts, &st.names);
    let mut report = declarations(&st, &stock_consts, &our_consts, &imported, Some(&mut env));
    records(&st.names, stock.records, ours.records, &mut report);
    let difference = incompatibility(&st, &stock_consts, &our_consts, &report,
        [stock.visibility, ours.visibility], [stock.parser, ours.parser], Some(&mut env));
    (st.names, report, difference)
}

/// The name of `names` that is `n` of `from`, when `names` has it.
fn find_name(names: &crate::name::Names, from: &crate::name::Names, n: Name) -> Option<Name> {
    if n == Name::ANON {
        return Some(Name::ANON);
    }
    let pre = find_name(names, from, from.prefix(n))?;
    match from.part(n) {
        crate::name::Part::Str(s) => names.find_str(pre, from.sym_str(s)),
        part @ crate::name::Part::Num(_) => names.find(pre, part),
    }
}

/// A subterm pair the value comparison visits: its parent's index, our side's step into it (none for a step into
/// stock's metadata), and the trail and pending-pair lengths when it was taken, which freeing it as a proof undoes
/// back to.
struct Visit {
    parent: usize,
    step: Option<Step>,
    pair: (Expr, Expr),
    trail: usize,
    todo: usize,
}

impl<'a, 'p> Renaming<'a, 'p> {
    fn rollback(&mut self, to: usize) {
        while self.trail.len() > to {
            match self.trail.pop().expect("an entry") {
                Undo::Map(a) => {
                    self.map.remove(&a);
                }
                Undo::Inv(b) => {
                    self.inv.remove(&b);
                }
                Undo::BinderMap(a) => {
                    self.binders.remove(&a);
                }
                Undo::BinderInv(b) => {
                    self.binders_inv.remove(&b);
                }
                Undo::Seen(a, b) => {
                    self.seen.remove(&(a, b));
                }
            }
        }
    }
    fn name(&mut self, a: Name, b: Name) -> bool {
        if let Some(&m) = self.map.get(&a) {
            return m == b;
        }
        if a != b && !(auxiliary(&self.st.names, a) && auxiliary(&self.st.names, b)) {
            return false;
        }
        if let Some(&other) = self.inv.get(&b) {
            // Another of stock's names maps to `b` already: `a` may too when stock's two declarations are copies.
            if !self.copies(other, a) {
                return false;
            }
            self.map.insert(a, b);
            self.trail.push(Undo::Map(a));
            return true;
        }
        self.map.insert(a, b);
        self.inv.insert(b, a);
        self.trail.extend([Undo::Map(a), Undo::Inv(b)]);
        true
    }
    /// Pair `a` with `b` as an earlier comparison of the full constants established: two of stock's names may pair
    /// with one of ours there (copies), which the export forms (an absent constant dropped) can no longer show.
    fn establish(&mut self, a: Name, b: Name) {
        self.map.insert(a, b);
        self.inv.entry(b).or_insert(a);
    }
    /// Whether stock's constants `a` and `b` are structurally identical, up to their own names and a renaming of
    /// the auxiliary names they mention.
    fn copies(&self, a: Name, b: Name) -> bool {
        let (Some(x), Some(y)) = (self.stock.get(&a), self.stock.get(&b)) else { return false };
        let mut r = Renaming::new(self.st, self.stock, self.consts, self.aux_thms, None);
        r.difference(x, y).is_none()
    }
    fn new(st: &'a Store, stock: &'a FxHashMap<Name, &'a Const>, consts: &'a [FxHashMap<Name, &'a Const>; 2], aux_thms: &'a [FxHashSet<Name>; 2], env: ModuleEnv<'p>) -> Self {
        Renaming { st, stock, consts, aux_thms, map: FxHashMap::default(), inv: FxHashMap::default(), binders: FxHashMap::default(), binders_inv: FxHashMap::default(), in_value: false, seen: FxHashSet::default(), trail: Vec::new(), env, freed: Vec::new() }
    }
    /// The auxiliary theorem `e` applies, if any.
    fn aux_proof(&self, e: Expr, side: usize) -> Option<Name> {
        let head = self.st.ex.app_head(e).0;
        match self.st.ex.get(head) {
            E::Const(n, _) if self.aux_thms[side].contains(&n) => Some(n),
            _ => None,
        }
    }
    /// Binder names: equal, or both with macro scopes and paired by the declaration's renaming. One of stock's may pair
    /// with several of ours that differ from each other only in their last macro scope: binders an import's terms bring
    /// carry that module's macro-scope counters, and two imports that share one of stock's need not share ours. Two of
    /// stock's never pair with one of ours.
    fn binder(&mut self, a: Name, b: Name) -> bool {
        if self.in_value {
            return true;
        }
        let names = &self.st.names;
        if !(names.has_macro_scopes(a) && names.has_macro_scopes(b)) {
            return a == b;
        }
        if let Some(&m) = self.binders.get(&a) {
            if m == b {
                return true;
            }
            if scope_key(names, m) != scope_key(names, b) && !same_hyg_base_different_ctx(names, m, b) {
                return false;
            }
            return match self.binders_inv.get(&b) {
                Some(&x) => x == a,
                None => {
                    self.binders_inv.insert(b, a);
                    self.trail.push(Undo::BinderInv(b));
                    true
                }
            };
        }
        if let Some(&x) = self.binders_inv.get(&b) {
            // Stock's persistent instance cache can reuse an instance carrying an earlier declaration's quotation
            // context hash while ours carries the current declaration's: two hygienic binders of stock's with the same
            // base name and different quotation-context hashes may pair with one of ours.
            if same_hyg_base_different_ctx(names, x, a) {
                self.binders.insert(a, b);
                self.trail.push(Undo::BinderMap(a));
                return true;
            }
            return false;
        }
        self.binders.insert(a, b);
        self.binders_inv.insert(b, a);
        self.trail.extend([Undo::BinderMap(a), Undo::BinderInv(b)]);
        true
    }
    fn names(&mut self, a: &[Name], b: &[Name]) -> bool {
        a.len() == b.len() && a.iter().zip(b).all(|(&x, &y)| self.name(x, y))
    }
    fn level(&mut self, a: Level, b: Level) -> bool {
        match (self.st.lv.get(a), self.st.lv.get(b)) {
            (LNode::Zero, LNode::Zero) => true,
            (LNode::Succ(x), LNode::Succ(y)) => self.level(x, y),
            (LNode::Max(x, y), LNode::Max(u, v)) | (LNode::IMax(x, y), LNode::IMax(u, v)) => self.level(x, u) && self.level(y, v),
            (LNode::Param(n), LNode::Param(m)) => self.name(n, m),
            (LNode::MVar(i), LNode::MVar(j)) => i == j,
            _ => false,
        }
    }
    fn levels(&mut self, a: Levels, b: Levels) -> bool {
        let (a, b) = (self.st.lv.list_get(a), self.st.lv.list_get(b));
        a.len() == b.len() && a.iter().zip(b).all(|(&x, &y)| self.level(x, y))
    }
    fn expr(&mut self, a: Expr, b: Expr) -> bool {
        self.terms(a, b, None)
    }
    /// Whether stock's `a` and our `b` compare equal. In the type or value `root` of our constant, a subterm of ours
    /// that is a proof compares free, stock's in its place included: where the terms around it agree, stock's is a
    /// proof of the same proposition.
    fn terms(&mut self, a: Expr, b: Expr, root: Option<(Name, Root)>) -> bool {
        // A declaration's type is compared before its value, so the pairs `seen` holds from the value, compared
        // without binder names, never stand in for a type's.
        let outer = std::mem::replace(&mut self.in_value, matches!(root, Some((_, Root::Value))));
        let r = self.terms_in(a, b, root);
        self.in_value = outer;
        r
    }
    fn terms_in(&mut self, a: Expr, b: Expr, root: Option<(Name, Root)>) -> bool {
        let body = root.filter(|_| self.env.is_some());
        let mut visits: Vec<Visit> = Vec::new();
        let mut todo = vec![(a, b, usize::MAX, None, false)];
        while let Some((a, b, parent, step, in_arg)) = todo.pop() {
            if !self.seen.insert((a, b)) {
                continue;
            }
            let at = visits.len();
            if body.is_some() {
                visits.push(Visit { parent, step, pair: (a, b), trail: self.trail.len(), todo: todo.len() });
            }
            self.trail.push(Undo::Seen(a, b));
            // A proof by an auxiliary theorem a body or type uses is free, the theorem's statement included.
            if self.aux_proof(a, 0).is_some() && self.aux_proof(b, 1).is_some() {
                continue;
            }
            let ex = &self.st.ex;
            let ok = match (ex.get(a), ex.get(b)) {
                (E::BVar(i), E::BVar(j)) | (E::FVar(i), E::FVar(j)) | (E::MVar(i), E::MVar(j)) => i == j,
                (E::Sort(u), E::Sort(v)) => self.level(u, v),
                (E::Const(n, us), E::Const(m, vs)) => self.name(n, m) && self.levels(us, vs),
                (E::App(f, x), E::App(g, y)) => {
                    todo.extend([(f, g, at, Some(Step::Function), in_arg), (x, y, at, Some(Step::Argument), true)]);
                    true
                }
                (E::Lam(n, i, t, e), E::Lam(m, j, s, f)) | (E::Pi(n, i, t, e), E::Pi(m, j, s, f)) => {
                    todo.extend([(t, s, at, Some(Step::Domain), in_arg), (e, f, at, Some(Step::Body), in_arg)]);
                    let const_in_arg = in_arg && !has_loose_bvar(ex, e, 0) && !has_loose_bvar(ex, f, 0);
                    i == j && (const_in_arg || self.binder(n, m))
                }
                // Stock's exports write every `let` as dependent (`have`s included): the flag is not compared.
                (E::Let(n, t, v, e, _), E::Let(m, s, w, f, _)) => {
                    todo.extend([(t, s, at, Some(Step::LetType), in_arg), (v, w, at, Some(Step::LetValue), in_arg), (e, f, at, Some(Step::LetBody), in_arg)]);
                    self.binder(n, m)
                }
                (E::Nat(x), E::Nat(y)) => x == y,
                (E::BigNat(i), E::BigNat(j)) => ex.bignats[i as usize] == ex.bignats[j as usize],
                (E::Str(i), E::Str(j)) => ex.strs[i as usize] == ex.strs[j as usize],
                (E::Proj(n, i, e), E::Proj(m, j, f)) => {
                    todo.push((e, f, at, Some(Step::Projected), in_arg));
                    ex.proj_index_eq(i, j) && self.name(n, m)
                }
                // Up to metadata, as the kernel compares (stock's exports keep only `@&` annotations).
                (E::MData(_, e), _) => {
                    todo.push((e, b, at, None, in_arg));
                    true
                }
                (_, E::MData(_, f)) => {
                    todo.push((a, f, at, Some(Step::Annotated), in_arg));
                    true
                }
                _ => false,
            };
            if ok {
                continue;
            }
            let Some(free) = body.and_then(|root| self.proof_around(&visits, at, root)) else { return false };
            // The proof's comparison is undone: neither its renamings nor its pending subterms count, and the pair is
            // not found equal (with loose bound variables, it may be a proof in this position only).
            let (pair, trail, pending) = (visits[free].pair, visits[free].trail, visits[free].todo);
            self.rollback(trail);
            self.freed.push(pair);
            todo.truncate(pending);
            visits.truncate(free);
        }
        true
    }
    /// Whether stock's height `h` of its value `v` and ours `g` of `w`, which compared equal but for their free proofs,
    /// differ by free proofs alone: each is the height its value derives, and the heights derived with the free proofs
    /// left out, the module's constants taken at stock's (whose own comparisons hold them to the same rule), agree.
    fn heights_explained(&mut self, v: Expr, w: Expr, h: crate::env::Hints, g: crate::env::Hints) -> bool {
        use crate::env::Hints::Regular;
        let (Regular(h), Regular(g)) = (h, g) else { return false };
        if self.env.is_none() {
            return false;
        }
        let [stock_freed, our_freed]: [FxHashSet<Expr>; 2] = [0, 1].map(|side| self.freed.iter().map(|p| if side == 0 { p.0 } else { p.1 }).collect());
        self.max_height(0, v, None) + 1 == h && self.max_height(1, w, None) + 1 == g
            && self.max_height(0, v, Some(&stock_freed)) == self.max_height(1, w, Some(&our_freed))
    }
    /// The greatest height of the regular definitions the value `e` (of side `side`) mentions, as Lean derives a
    /// definition's height (`getMaxHeight`, 0 for none) from its body before the module's auxiliary abbreviations (a
    /// structural recursion's functional `_f`) are split off it: those count with what their values mention. With
    /// `freed`, the subterms `freed` of `e` are left out, and our module's constants are stock's counterparts.
    fn max_height(&mut self, side: usize, e: Expr, freed: Option<&FxHashSet<Expr>>) -> u32 {
        let mut out = 0;
        let mut seen = FxHashSet::default();
        let mut todo = vec![(e, side, true)];
        while let Some((e, side, root)) = todo.pop() {
            if (root && freed.is_some_and(|f| f.contains(&e))) || !seen.insert((e, side, root)) {
                continue;
            }
            match self.st.ex.get(e) {
                E::Const(n, _) => {
                    let (side, n) = match self.inv.get(&n) {
                        Some(&a) if freed.is_some() && side == 1 && self.consts[1].contains_key(&n) => (0, a),
                        _ => (side, n),
                    };
                    match self.consts[side].get(&n).map(|c| &c.kind) {
                        Some(&Kind::Def { value, hints: crate::env::Hints::Abbrev, .. }) if auxiliary(&self.st.names, n) => todo.push((value, side, false)),
                        Some(&Kind::Def { hints: crate::env::Hints::Regular(k), .. }) => out = out.max(k),
                        Some(_) => {}
                        None => out = out.max(self.env.as_mut().expect("our module's environment").height(n).unwrap_or(0)),
                    }
                }
                E::App(f, a) => todo.extend([(f, side, root), (a, side, root)]),
                E::Lam(_, _, t, b) | E::Pi(_, _, t, b) => todo.extend([(t, side, root), (b, side, root)]),
                E::Let(_, t, v, b, _) => todo.extend([(t, side, root), (v, side, root), (b, side, root)]),
                E::Proj(_, _, x) | E::MData(_, x) => todo.push((x, side, root)),
                _ => {}
            }
        }
        out
    }
    /// The visit, of `at` and those it lies in, whose subterm of ours is the outermost proof, if any.
    fn proof_around(&mut self, visits: &[Visit], at: usize, (ours, root): (Name, Root)) -> Option<usize> {
        let mut chain = vec![at];
        while let Some(&i) = chain.last() && visits[i].parent != usize::MAX {
            chain.push(visits[i].parent);
        }
        chain.reverse();
        let path: Vec<Step> = chain.iter().filter_map(|&i| visits[i].step).collect();
        let k = self.env.as_mut().expect("our module's environment").proof_prefix(ours, root, &path)?;
        // The outermost visit at our position `k` steps in.
        let mut depth = 0;
        chain.into_iter().find(|&i| {
            depth += usize::from(visits[i].step.is_some());
            depth == k
        })
    }

    /// The first field in which stock's `a` and our `b` differ, the renaming as it was when they do.
    fn difference(&mut self, a: &Const, b: &Const) -> Option<&'static str> {
        let cp = self.trail.len();
        let d = self.fields(a, b);
        if d.is_some() {
            self.rollback(cp);
        }
        d
    }
    /// Try an unforced pairing. Every new pair of local auxiliary references must agree
    /// in the same transaction. In particular an inductive header only names its
    /// constructors, whose types distinguish families with otherwise identical headers.
    fn matches_candidate(&mut self, a: &Const, b: &Const, ours: &FxHashMap<Name, &Const>) -> bool {
        let checkpoint = self.trail.len();
        let mut next = checkpoint;
        if self.difference(a, b).is_some() {
            return false;
        }
        // A name enters the trail only on its first pairing. This visits mutually
        // recursive declarations once even when a constructor refers back to its family.
        while let Some(entry) = self.trail.get(next) {
            next += 1;
            let Undo::Map(n) = *entry else { continue };
            if n == a.name || self.aux_thms[0].contains(&n) {
                continue;
            }
            let Some(&x) = self.stock.get(&n) else { continue };
            if !auxiliary(&self.st.names, n) {
                continue;
            }
            let Some(&y) = ours.get(&self.map[&n]) else { continue };
            if self.fields(x, y).is_some() {
                self.rollback(checkpoint);
                return false;
            }
        }
        true
    }
    fn fields(&mut self, a: &Const, b: &Const) -> Option<&'static str> {
        // A declaration's own binder renaming: the pairs found equal under another declaration's do not carry over.
        self.binders.clear();
        self.binders_inv.clear();
        self.seen.clear();
        self.freed.clear();
        if !self.name(a.name, b.name) {
            return Some("name");
        }
        if !self.names(&a.lparams, &b.lparams) {
            return Some("universe parameters");
        }
        if !self.terms(a.ty, b.ty, Some((b.name, Root::Type))) {
            return Some("type");
        }
        // The value's free proofs alone explain a difference in reducibility heights.
        self.freed.clear();
        let same = match (&a.kind, &b.kind) {
            (Kind::Axiom, Kind::Axiom) => true,
            (Kind::Def { value: v, hints: h, partial: p, .. }, Kind::Def { value: w, hints: g, partial: q, .. }) => {
                if !self.terms(*v, *w, Some((b.name, Root::Value))) {
                    return Some("value");
                }
                if h != g && !self.heights_explained(*v, *w, *h, *g) {
                    return Some("reducibility hints");
                }
                if p != q {
                    return Some("safety");
                }
                true
            }
            // A theorem's value is its proof, which may differ.
            (Kind::Thm { .. }, Kind::Thm { .. }) => true,
            (Kind::Opaque { value: v, .. }, Kind::Opaque { value: w, .. }) => {
                if !self.terms(*v, *w, Some((b.name, Root::Value))) {
                    return Some("value");
                }
                true
            }
            (Kind::Quot(x), Kind::Quot(y)) => x == y,
            (
                Kind::Induct { nparams, nindices, all, ctors, is_rec, reflexive, nnested },
                Kind::Induct { nparams: p, nindices: i, all: a2, ctors: c2, is_rec: r, reflexive: f, nnested: n },
            ) => (nparams, nindices, is_rec, reflexive, nnested) == (p, i, r, f, n) && self.names(all, a2) && self.names(ctors, c2),
            (Kind::Ctor { induct, cidx, nparams, nfields }, Kind::Ctor { induct: d, cidx: c, nparams: p, nfields: f }) => {
                (cidx, nparams, nfields) == (c, p, f) && self.name(*induct, *d)
            }
            (
                Kind::Rec { all, nparams, nindices, nmotives, nminors, rules, k },
                Kind::Rec { all: a2, nparams: p, nindices: i, nmotives: m, nminors: n, rules: r2, k: k2 },
            ) => {
                (nparams, nindices, nmotives, nminors, k) == (p, i, m, n, k2)
                    && self.names(all, a2)
                    && rules.len() == r2.len()
                    && rules.iter().zip(r2).all(|(x, y)| x.nfields == y.nfields && self.name(x.ctor, y.ctor) && self.expr(x.rhs, y.rhs))
            }
            _ => return Some("kind"),
        };
        if !same {
            return Some("kind's fields");
        }
        if matches!(a.kind, Kind::Def { .. } | Kind::Thm { .. } | Kind::Opaque { .. }) && !self.names(a.all(), b.all()) {
            return Some("mutual block");
        }
        (a.unsafe_ != b.unsafe_).then_some("safety")
    }
}

/// The check of the constants: `stock` and `ours` are module outputs in the binary form of the per-module export.
/// Stock's constants pair with ours of the same name, an auxiliary one with ours of the name the renaming gives it;
/// one the renaming has not met pairs with an unpaired auxiliary it agrees with, preferring the same name and
/// then the same parent.
pub fn constants(st: Store, stock: &[u8], ours: &[u8]) -> (Store, Report) {
    let (st, s, o) = comparison_inputs(st, stock, ours);
    let r = declarations(&st, &s, &o, &[], None);
    (st, r)
}

type StockStatement = (String, [Vec<u8>; 2]);

fn load_stock_statements(dir: &std::path::Path) -> Vec<StockStatement> {
    let manifest_path = dir.join("manifest.tsv");
    let manifest = std::fs::read_to_string(&manifest_path)
        .unwrap_or_else(|e| panic!("reading {}: {e}", manifest_path.display()));
    let mut out = Vec::new();
    for line in manifest.lines() {
        let line = line.trim();
        if line.is_empty() || line.starts_with('#') { continue; }
        let mut parts = line.split('\t');
        let (Some(name), Some(a), Some(b), None) = (parts.next(), parts.next(), parts.next(), parts.next()) else {
            panic!("{}: expected `NAME\\tA.bin\\tB.bin`, got `{line}`", manifest_path.display());
        };
        let read = |file: &str| {
            let path = dir.join(file);
            std::fs::read(&path).unwrap_or_else(|e| panic!("reading {}: {e}", path.display()))
        };
        out.push((name.to_string(), [read(a), read(b)]));
    }
    out
}

fn stock_statements() -> &'static [StockStatement] {
    static STATEMENTS: std::sync::OnceLock<Vec<StockStatement>> = std::sync::OnceLock::new();
    STATEMENTS.get_or_init(|| {
        let Some(dir) = std::env::var_os("LEAP_EQUIV_STOCK_VARIANTS").filter(|v| !v.is_empty()) else {
            return Vec::new();
        };
        load_stock_statements(std::path::Path::new(&dir))
    })
}

fn comparison_inputs(st: Store, stock: &[u8], ours: &[u8]) -> (Store, Vec<Const>, Vec<Const>) {
    comparison_inputs_with(st, stock, ours, stock_statements())
}

fn comparison_inputs_with(st: Store, stock: &[u8], ours: &[u8], variants: &[StockStatement]) -> (Store, Vec<Const>, Vec<Const>) {
    let (st, mut stock) = crate::ingest::read_module(st, stock);
    let (st, ours) = crate::ingest::read_module(st, ours);
    let st = select_stock_statements(st, &mut stock, &ours, variants);
    (st, stock, ours)
}

/// Alternate stock statements supplied by the comparison harness (`LEAP_EQUIV_STOCK_VARIANTS`)
/// when stock Lean's own realization cache can emit two equivalent statements depending on task order.
fn select_stock_statements(mut st: Store, stock: &mut [Const], ours: &[Const], variants: &[StockStatement]) -> Store {
    for (name, [a, b]) in variants {
        let Some(name) = name.split('.').try_fold(Name::ANON, |pre, s| st.names.find_str(pre, s)) else { continue };
        let Some(stock) = stock.iter_mut().find(|c| c.name == name) else { continue };
        let Some(ours) = ours.iter().find(|c| c.name == name) else { continue };
        if stock.ty == ours.ty { continue; }

        let (with_a, first) = crate::ingest::read_module(st, a);
        let (with_b, second) = crate::ingest::read_module(with_a, b);
        st = with_b;
        let matches = |reference: &[Const], decl: &Const| {
            let statement = Const { kind: Kind::Axiom, ..decl.clone() };
            declarations(&st, reference, &[statement], &[], None).first_difference(&st.names).is_none()
        };
        // Both statements must match a recorded stock form. The ordinary comparison still
        // checks the declaration's kind, visibility and records against the stock export.
        if matches(&first, stock) && matches(&second, ours) {
            stock.ty = second[0].ty;
        } else if matches(&second, stock) && matches(&first, ours) {
            stock.ty = first[0].ty;
        }
    }
    st
}

/// Structural comparison in a shared store, with stock's auxiliary names `imported` (the imports' renames, stock's and
/// ours) as ours, and our module's environment `env`. An auxiliary constant one side has and the other does not is not
/// a difference.
pub fn declarations(st: &Store, s: &[Const], o: &[Const], imported: &[(Name, Name)], env: ModuleEnv<'_>) -> Report {
    let free = [s, o].map(|cs| free_proofs(st, cs));
    compare(st, s, o, imported, free, &[s, o].map(by_name), env)
}

fn by_name(cs: &[Const]) -> FxHashMap<Name, &Const> {
    cs.iter().map(|c| (c.name, c)).collect()
}

/// [`declarations`] extending an established renaming of auxiliary names, with the proofs bodies and types use
/// (`free`, stock's and ours) as found on the full constants `consts` (an export form drops bodies and constants).
fn compare(st: &Store, s: &[Const], o: &[Const], renamed: &[(Name, Name)], free: [FxHashSet<Name>; 2], consts: &[FxHashMap<Name, &Const>; 2], env: ModuleEnv<'_>) -> Report {
    let mut r = Report::default();
    {
        let by_name: FxHashMap<Name, &Const> = o.iter().map(|c| (c.name, c)).collect();
        let mut paired: FxHashSet<Name> = FxHashSet::default();
        let stock_by_name: FxHashMap<Name, &Const> = s.iter().map(|c| (c.name, c)).collect();
        let aux_thms = free;
        let mut rn = Renaming::new(st, &stock_by_name, consts, &aux_thms, env);
        for &(a, b) in renamed {
            rn.establish(a, b);
        }
        let mut pending: Vec<&Const> = s.iter().collect();
        let mut our_keys = FxHashMap::default();
        let mut by_parent = FxHashMap::<Name, Vec<&Const>>::default();
        for d in o.iter().filter(|d| auxiliary(&st.names, d.name)) {
            if let Some(key) = scope_key(&st.names, d.name) {
                our_keys.insert(d.name, key);
            }
            let parent = st.names.prefix(d.name);
            if !parent.is_anon() {
                by_parent.entry(parent).or_default().push(d);
            }
        }
        let mut one_sided = Vec::new();
        loop {
            let before = pending.len();
            pending.retain(|c| {
                // A proof a definition body uses compares free: neither paired nor a difference.
                if aux_thms[0].contains(&c.name) {
                    one_sided.push(c.name);
                    return false;
                }
                let aux = auxiliary(&st.names, c.name);
                let target = match rn.map.get(&c.name) {
                    Some(&m) => m,
                    None if aux => return true,
                    None => c.name,
                };
                match by_name.get(&target) {
                    Some(d) => {
                        paired.insert(target);
                        if let Some(f) = rn.difference(c, d) {
                            r.differ.push((c.name, f));
                        }
                    }
                    _ if aux => {}
                    _ => r.missing.push(c.name),
                }
                false
            });
            if pending.is_empty() {
                break;
            }
            if pending.len() == before {
                let c = pending.remove(0);
                let same = by_name.get(&c.name).filter(|d| !paired.contains(&d.name));
                let key = scope_key(&st.names, c.name);
                let siblings = by_parent.get(&st.names.prefix(c.name)).into_iter().flatten().copied();
                let candidate = |d: &&Const| d.name != c.name && auxiliary(&st.names, d.name) && !paired.contains(&d.name)
                    && std::mem::discriminant(&d.kind) == std::mem::discriminant(&c.kind);
                // Pair macro-generated families by name up to the last scope. Among otherwise identical helpers,
                // the enclosing declaration distinguishes records on separate copies of the same proof.
                let found = same.copied().filter(|d| rn.matches_candidate(c, d, &by_name))
                    .or_else(|| key.as_ref().and_then(|k| o.iter().filter(candidate)
                        .find(|d| our_keys.get(&d.name) == Some(k) && rn.matches_candidate(c, d, &by_name))))
                    .or_else(|| siblings.filter(candidate).find(|d| rn.matches_candidate(c, d, &by_name)))
                    .or_else(|| o.iter().filter(candidate).find(|d| rn.matches_candidate(c, d, &by_name)));
                match found {
                    Some(d) => {
                        paired.insert(d.name);
                    }
                    None => one_sided.push(c.name),
                }
            }
        }
        r.extra = o.iter().filter(|c| !paired.contains(&c.name) && !auxiliary(&st.names, c.name)).map(|c| c.name).collect();
        let ours_one_sided = o.iter().filter(|c| !paired.contains(&c.name) && auxiliary(&st.names, c.name)).map(|c| c.name).collect();
        r.one_sided = [one_sided, ours_one_sided];
        r.aux_namespaces = [0, 1].map(|side| {
            let cs = if side == 0 { s } else { o };
            let (aux, user): (Vec<&Const>, Vec<&Const>) = cs.iter().partition(|c| auxiliary(&st.names, c.name));
            let others: FxHashSet<String> = user.iter().flat_map(|c| namespaces_of(&st.names, c.name)).collect();
            let mut ns: Vec<String> = aux.iter().flat_map(|c| namespaces_of(&st.names, c.name)).filter(|p| !others.contains(p)).collect();
            ns.sort();
            ns.dedup();
            ns
        });
        r.free = aux_thms.clone();
        r.renamed = rn.map.iter().filter(|(a, b)| a != b).map(|(&a, &b)| (a, b)).collect();
        r.renamed.sort_by_key(|&(a, _)| st.names.display(a).to_string());
        // A pair established by a reference can name a different or absent declaration.
        // Check its full declaration under the same renaming (also for many-to-one copies).
        for &(a, b) in &r.renamed {
            let (Some(x), Some(y)) = (stock_by_name.get(&a), by_name.get(&b)) else { continue };
            if rn.aux_thms[0].contains(&a) || !paired.contains(&b) { continue; }
            let cp = rn.trail.len();
            if rn.difference(x, y).is_none() && !rn.trail[cp..].iter().any(|u| matches!(u, Undo::Map(n) if rn.map[n] != *n)) {
                r.matched_renames.push((a, b));
            }
            rn.rollback(cp);
        }
    }
    r
}

/// The auxiliary theorems of `cs` that a definition's or opaque constant's body or any constant's type mentions, and
/// those their statements mention, transitively: proofs inside bodies and types compare by the proposition they prove,
/// which the terms around them fix.
fn free_proofs(st: &Store, cs: &[Const]) -> FxHashSet<Name> {
    let by_name: FxHashMap<Name, &Const> = cs.iter().map(|c| (c.name, c)).collect();
    let is_proof = |n: Name| by_name.get(&n).is_some_and(|c| matches!(c.kind, Kind::Thm { .. }) && auxiliary(&st.names, n));
    let mut out = FxHashSet::default();
    let mut todo: Vec<Expr> = cs.iter().flat_map(|c| match &c.kind {
        Kind::Def { value, .. } | Kind::Opaque { value, .. } => vec![c.ty, *value],
        _ => vec![c.ty],
    }).collect();
    let mut seen = FxHashSet::default();
    while let Some(e) = todo.pop() {
        if !seen.insert(e) {
            continue;
        }
        match st.ex.get(e) {
            E::Const(n, _) => {
                if is_proof(n) && out.insert(n) {
                    todo.push(by_name[&n].ty);
                }
            }
            E::App(f, a) => todo.extend([f, a]),
            E::Lam(_, _, t, b) | E::Pi(_, _, t, b) => todo.extend([t, b]),
            E::Let(_, t, v, b, _) => todo.extend([t, v, b]),
            E::Proj(_, _, x) | E::MData(_, x) => todo.push(x),
            _ => {}
        }
    }
    out
}

/// The length of the shortest prefix of `path`, a path into `value` (a term of `m`'s store, `path` taken on the module
/// output written from it), that reaches a proof by `m`'s environment, the binders on the way opened as locals.
pub fn proof_prefix(m: &mut crate::meta::Meta, value: Expr, path: &[Step]) -> Option<usize> {
    let saved = m.lctx;
    let mut xs: Vec<Expr> = Vec::new();
    let mut e = value;
    let mut found = None;
    for k in 0..=path.len() {
        // The output drops unexported metadata.
        if path.get(k) != Some(&Step::Annotated) {
            while let E::MData(_, y) = m.st.get(e) {
                e = y;
            }
        }
        let open = m.st.instantiate_rev(e, &xs);
        // A subterm whose type does not infer is no proof.
        match m.is_proof(open) {
            Ok(true) => {
                found = Some(k);
                break;
            }
            Ok(false) => {}
            Err(_) => break,
        }
        let Some(&step) = path.get(k) else { break };
        e = match (step, m.st.get(e)) {
            (Step::Function, E::App(f, _)) => f,
            (Step::Argument, E::App(_, a)) => a,
            (Step::Domain, E::Lam(_, _, t, _) | E::Pi(_, _, t, _)) | (Step::LetType, E::Let(_, t, _, _, _)) => t,
            (Step::LetValue, E::Let(_, _, v, _, _)) => v,
            (Step::Body, E::Lam(x, bi, t, b) | E::Pi(x, bi, t, b)) => {
                let t = m.st.instantiate_rev(t, &xs);
                xs.push(m.push_local_raw(x, t, None, bi));
                b
            }
            (Step::LetBody, E::Let(x, t, v, b, _)) => {
                let (t, v) = (m.st.instantiate_rev(t, &xs), m.st.instantiate_rev(v, &xs));
                xs.push(m.push_local_raw(x, t, Some(v), crate::expr::BI::Default));
                b
            }
            (Step::Projected, E::Proj(_, _, y)) | (Step::Annotated, E::MData(_, y)) => y,
            (step, _) => panic!("a module output's path ({step:?}) leaves its constant's term"),
        };
    }
    m.lctx = saved;
    found
}

/// Our module's environment as its build has it: `m`, with the module's constants `consts`, for a comparison whose
/// store names are `names`.
pub struct BuiltModule<'a> {
    m: &'a mut crate::meta::Meta,
    consts: &'a [&'a Const],
    names: &'a crate::name::Names,
    /// Our constants' types and values by name, made on the first question.
    terms: Option<FxHashMap<Name, (Expr, Option<Expr>)>>,
}

impl<'a> BuiltModule<'a> {
    pub fn new(m: &'a mut crate::meta::Meta, consts: &'a [&'a Const], names: &'a crate::name::Names) -> Self {
        BuiltModule { m, consts, names, terms: None }
    }
    /// The name of `m`'s store that the comparison's `n` is.
    fn name(&mut self, n: Name) -> Name {
        self.names.parts(n).into_iter().fold(Name::ANON, |pre, part| match part {
            crate::name::Part::Str(s) => self.m.st.names.str(pre, self.names.sym_str(s)),
            crate::name::Part::Num(k) => self.m.st.names.num(pre, k),
        })
    }
}

impl Environment for BuiltModule<'_> {
    fn proof_prefix(&mut self, ours: Name, root: Root, path: &[Step]) -> Option<usize> {
        let n = self.name(ours);
        let consts = self.consts;
        let terms = self.terms.get_or_insert_with(|| consts.iter().map(|c| (c.name, (c.ty, match c.kind {
            Kind::Def { value, .. } | Kind::Opaque { value, .. } => Some(value),
            _ => None,
        }))).collect());
        let &(ty, value) = terms.get(&n)?;
        let term = match root {
            Root::Type => ty,
            Root::Value => value?,
        };
        proof_prefix(self.m, term, path)
    }
    fn height(&mut self, n: Name) -> Option<u32> {
        let n = self.name(n);
        match self.m.find(n)?.kind {
            Kind::Def { hints: crate::env::Hints::Regular(k), .. } => Some(k),
            _ => None,
        }
    }
}

/// `v` as JSON with each object's keys in order.
fn canonical(v: &serde_json::Value) -> String {
    struct Canonical<'a>(&'a serde_json::Value);
    impl serde::Serialize for Canonical<'_> {
        fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
            match self.0 {
                serde_json::Value::Object(o) => {
                    use serde::ser::SerializeMap;
                    let mut ks: Vec<&String> = o.keys().collect();
                    ks.sort_unstable();
                    let mut map = serializer.serialize_map(Some(o.len()))?;
                    for k in ks { map.serialize_entry(k, &Canonical(&o[k]))?; }
                    map.end()
                }
                serde_json::Value::Array(a) => serializer.collect_seq(a.iter().map(Canonical)),
                v => serde::Serialize::serialize(v, serializer),
            }
        }
    }
    serde_json::to_string(&Canonical(v)).expect("a JSON value")
}

/// Names in records appear as component arrays and as the heads of discrimination-tree keys.
pub(crate) struct RecordRenaming {
    names: FxHashMap<Vec<serde_json::Value>, serde_json::Value>,
    heads: FxHashMap<String, String>,
}

impl RecordRenaming {
    pub(crate) fn new(names: &crate::name::Names, pairs: &[(Name, Name)]) -> Self {
        let arrays = pairs.iter().map(|&(a, b)| {
            let serde_json::Value::Array(key) = crate::name::name_json(names, a) else { unreachable!("a name array"); };
            (key, crate::name::name_json(names, b))
        }).collect();
        let spelling = |n| crate::pretty::names::to_string_escaped(names, n);
        let heads = pairs.iter().map(|&(a, b)| (spelling(a), spelling(b))).collect();
        Self { names: arrays, heads }
    }

    pub(crate) fn is_empty(&self) -> bool { self.names.is_empty() }

    fn key(&self, key: &str) -> Option<String> {
        let (kind, body) = key.split_once(':')?;
        let (head, _) = body.rsplit_once(':')?;
        let head = match kind {
            "const" => head,
            "proj" => head.rsplit_once(':')?.0,
            _ => return None,
        };
        let name = self.heads.get(head)?;
        Some(format!("{kind}:{name}{}", &body[head.len()..]))
    }

    fn rename_keys(&self, keys: &mut [serde_json::Value]) {
        for key in keys {
            if let Some(nested) = key.as_array_mut() {
                self.rename_keys(nested);
            } else if let Some(renamed) = key.as_str().and_then(|s| self.key(s)) {
                *key = serde_json::Value::String(renamed);
            }
        }
    }

    pub(crate) fn apply(&self, v: serde_json::Value) -> serde_json::Value {
        use serde_json::Value;
        if self.names.is_empty() { return v; }
        match v {
            Value::Array(a) => {
                if a.iter().all(|v| v.is_string() || v.as_u64().is_some())
                    && let Some(n) = self.names.get(&a) { return n.clone(); }
                Value::Array(a.into_iter().map(|x| self.apply(x)).collect())
            }
            Value::Object(o) => Value::Object(o.into_iter().map(|(k, mut x)| {
                if k == "keys" && let Some(keys) = x.as_array_mut() {
                    self.rename_keys(keys);
                } else {
                    x = self.apply(x);
                }
                (k, x)
            }).collect()),
            v => v,
        }
    }
}

/// Ordered exported data, with the constants' renaming applied to stock's names.
pub fn ordered_records(names: &crate::name::Names, stock: &serde_json::Value, ours: &serde_json::Value, r: &Report) -> bool {
    let to = RecordRenaming::new(names, &r.renamed);
    canonical(&to.apply(stock.clone())) == canonical(ours)
}

/// Convert parsed JSON to `serde_json::Value` without losing precision on integers beyond `u64::MAX`
/// (which `serde_json::Number` rounds through `f64`, while `Record::to_json` writes as decimal strings).
pub(super) fn record_json_value(j: &crate::json::J<'_>) -> serde_json::Value {
    use crate::json::J;
    use serde_json::Value;
    match j {
        J::Null => Value::Null,
        J::Bool(b) => Value::Bool(*b),
        J::Nat(k) => Value::from(*k),
        J::Num(t) if !t.is_empty() && t.bytes().all(|b| b.is_ascii_digit()) => Value::String((*t).to_string()),
        J::Num(t) => Value::Number(t.parse().unwrap_or_else(|e| panic!("JSON: the number {t}: {e}"))),
        J::Str(s) => Value::String(s.to_string()),
        J::Arr(xs) => Value::Array(xs.iter().map(record_json_value).collect()),
        J::Obj(kvs) => Value::Object(kvs.iter().map(|(k, v)| ((*k).to_string(), record_json_value(v))).collect()),
    }
}

/// The check of the elaboration-data records, JSON lines compared as values, stock's names renamed as the constants'
/// check renamed them; a record that mentions an auxiliary constant of its side the renaming pairs with none of the
/// other's does not count, nor the namespace record of a namespace only auxiliary constants are in.
pub fn records(names: &crate::name::Names, stock: &str, ours: &str, r: &mut Report) {
    let to = RecordRenaming::new(names, &r.renamed);
    let kinds = std::cell::RefCell::new(std::mem::take(&mut r.record_kinds));
    let set = |s: &str, side: usize| -> FxHashMap<String, usize> {
        let json = |ns: &[Name]| -> FxHashSet<String> { ns.iter().map(|&n| canonical(&crate::name::name_json(names, n))).collect() };
        let one_sided = json(&r.one_sided[side]);
        let namespaces: FxHashSet<&String> = r.aux_namespaces[side].iter().collect();
        let mut m = FxHashMap::default();
        for l in s.lines().filter(|l| !l.is_empty()) {
            let v: serde_json::Value = record_json_value(&crate::json::J::parse(l));
            if mentions(&v, &one_sided) || v.get("namespace").is_some_and(|n| namespaces.contains(&canonical(n))) {
                continue;
            }
            let v = if side == 0 { to.apply(v) } else { v };
            let kind = l.trim_start().strip_prefix("{\"").and_then(|rest| rest.split_once('"')).map_or("", |(k, _)| k);
            // A set: stock's records of copies that map to one auxiliary declaration of ours become one.
            let c = canonical(&v);
            kinds.borrow_mut().insert(c.clone(), kind.to_owned());
            m.insert(c, 1);
        }
        m
    };
    let (a, b) = (set(stock, 0), set(ours, 1));
    r.record_kinds = kinds.into_inner();
    let mut missing = Vec::new();
    for (k, &n) in &a {
        for _ in b.get(k).copied().unwrap_or(0)..n {
            missing.push(k.clone());
        }
    }
    let mut extra = Vec::new();
    for (k, &n) in &b {
        for _ in a.get(k).copied().unwrap_or(0)..n {
            extra.push(k.clone());
        }
    }
    // Macro-scoped names only records mention (a private `meta` initializer's, say) are paired as the constants' are:
    // records equal but for such names match, the pairing one-to-one and apart from the constants' renaming.
    missing.sort();
    extra.sort();
    let taken: FxHashSet<String> = to.names.values().map(canonical).collect();
    let mut pairs: FxHashMap<String, String> = FxHashMap::default();
    let mut back: FxHashMap<String, String> = FxHashMap::default();
    let mut used = vec![false; extra.len()];
    for m in missing {
        let mv: serde_json::Value = record_json_value(&crate::json::J::parse(&m));
        let (ms, mn) = scoped_skeleton(&mv);
        let mut found = None;
        if !mn.is_empty() {
            for (j, e) in extra.iter().enumerate() {
                if used[j] {
                    continue;
                }
                let ev: serde_json::Value = record_json_value(&crate::json::J::parse(e));
                let (es, en) = scoped_skeleton(&ev);
                if es != ms || en.len() != mn.len() {
                    continue;
                }
                let consistent = mn.iter().zip(&en).all(|(x, y)| {
                    pairs.get(x).is_none_or(|z| z == y) && back.get(y).is_none_or(|z| z == x) && (pairs.contains_key(x) || !taken.contains(y))
                });
                if consistent {
                    found = Some((j, en));
                    break;
                }
            }
        }
        match found {
            Some((j, en)) => {
                used[j] = true;
                for (x, y) in mn.into_iter().zip(en) {
                    back.insert(y.clone(), x.clone());
                    pairs.insert(x, y);
                }
            }
            None => r.missing_records.push(m),
        }
    }
    for (j, e) in extra.into_iter().enumerate() {
        if !used[j] {
            r.extra_records.push(e);
        }
    }
}

/// The namespaces `addDecl` registers for a declaration `n` (canonical name arrays): the proper prefixes of its user
/// name (`privateToUserName`).
fn namespaces_of(names: &crate::name::Names, n: Name) -> Vec<String> {
    let serde_json::Value::Array(parts) = crate::name::name_json(names, n) else { unreachable!("a name array") };
    let user = if parts.first().and_then(|p| p.as_str()) == Some("_private") {
        parts.iter().position(|p| p.is_u64()).map_or(&parts[..], |i| &parts[i + 1..])
    } else {
        &parts[..]
    };
    (1..user.len()).map(|k| canonical(&serde_json::Value::Array(user[..k].to_vec()))).collect()
}

/// A macro-scoped name without its last macro scope (`X._@.M.h._hygCtx._hyg.6` as `X._@.M.h._hygCtx._hyg`), `None` for a
/// name without macro scopes.
fn scope_key(names: &crate::name::Names, n: Name) -> Option<String> {
    if !names.has_macro_scopes(n) {
        return None;
    }
    let s = names.display(n).to_string();
    let i = s.rfind("._hyg.")?;
    Some(s[..i + 5].to_string())
}

/// Whether `e` mentions loose bound variable `idx`.
fn has_loose_bvar(ex: &crate::expr::Exprs, e: Expr, idx: u32) -> bool {
    let lbr = ex.lbr(e);
    if lbr < crate::expr::LBR_SATURATED {
        if lbr <= idx { return false; }
        if lbr == idx.saturating_add(1) { return true; }
    }
    let mut stack = vec![(e, idx)];
    let mut seen = FxHashSet::default();
    while let Some((x, k)) = stack.pop() {
        let xlbr = ex.lbr(x);
        if xlbr < crate::expr::LBR_SATURATED {
            if xlbr <= k { continue; }
            if xlbr == k.saturating_add(1) { return true; }
        }
        if !seen.insert((x, k)) {
            continue;
        }
        match ex.get(x) {
            E::BVar(i) => if i == k { return true; }
            E::App(f, a) => { stack.push((f, k)); stack.push((a, k)); }
            E::Lam(_, _, t, b) | E::Pi(_, _, t, b) => { stack.push((t, k)); stack.push((b, k + 1)); }
            E::Let(_, t, v, b, _) => { stack.push((t, k)); stack.push((v, k)); stack.push((b, k + 1)); }
            E::MData(_, b) | E::Proj(_, _, b) => stack.push((b, k)),
            _ => {}
        }
    }
    false
}

/// Whether two macro-scoped names share their user-visible base name but come from different quotation contexts
/// (`base._@.<mod>.<hash>._hygCtx.…` with different `<mod>.<hash>`).
fn same_hyg_base_different_ctx(names: &crate::name::Names, a: Name, b: Name) -> bool {
    let split = |n: Name| -> Option<(String, String)> {
        let s = names.display(n).to_string();
        let (base, rest) = s.split_once("._@.")?;
        let (ctx, _) = rest.split_once("._hygCtx.")?;
        Some((base.to_string(), ctx.to_string()))
    };
    match (split(a), split(b)) {
        (Some((b1, c1)), Some((b2, c2))) => b1 == b2 && c1 != c2,
        _ => false,
    }
}

/// Whether record `v` mentions a name of `names` (as canonical name arrays).
fn mentions(v: &serde_json::Value, names: &FxHashSet<String>) -> bool {
    use serde_json::Value;
    match v {
        _ if names.is_empty() => false,
        Value::Array(a) if a.iter().all(|x| x.is_string() || x.as_u64().is_some()) => names.contains(&canonical(v)),
        Value::Array(a) => a.iter().any(|x| mentions(x, names)),
        Value::Object(o) => o.values().any(|x| mentions(x, names)),
        _ => false,
    }
}

/// A record with each macro-scoped name (a name array with a `_hyg` component) replaced by a placeholder, and those
/// names in order.
fn scoped_skeleton(v: &serde_json::Value) -> (String, Vec<String>) {
    use serde_json::Value;
    fn go(v: &Value, out: &mut Vec<String>) -> Value {
        match v {
            Value::Array(a) if a.iter().all(|x| x.is_string() || x.as_u64().is_some()) && a.iter().any(|x| x.as_str() == Some("_hyg")) => {
                out.push(canonical(v));
                Value::String("\u{0}scoped".into())
            }
            Value::Array(a) => Value::Array(a.iter().map(|x| go(x, out)).collect()),
            Value::Object(o) => Value::Object(o.iter().map(|(k, x)| (k.clone(), go(x, out))).collect()),
            v => v.clone(),
        }
    }
    let mut names = Vec::new();
    let s = go(v, &mut names);
    (canonical(&s), names)
}

/// How a module exports its constants, as `visibility.jsonl` has it: `{"module": bool, "absent": [name…], "axioms":
/// [name…]}`; every other constant is exported as it is. Our build adds `"unknown"`, constants whose form it has no
/// record of.
pub fn visibility(m: &crate::meta::Meta, consts: &[&Const]) -> serde_json::Value {
    use crate::modules::Exported;
    let modules = m.modules.as_ref().expect("file build module table");
    let current = modules.current.expect("active file build module");
    if !modules.is_module(current) { return serde_json::json!({"module": false}); }
    let (mut absent, mut axioms, mut unknown) = (Vec::new(), Vec::new(), Vec::new());
    for c in consts {
        let form = m.env.index_of(c.name).and_then(|i| modules.exported_form(current, i));
        let n = crate::name::name_json(&m.st.names, c.name);
        match form {
            Some(Exported::Absent) => absent.push(n),
            Some(Exported::Axiom) => axioms.push(n),
            Some(Exported::AsIs) => {}
            None => unknown.push(n),
        }
    }
    serde_json::json!({"module": true, "absent": absent, "axioms": axioms, "unknown": unknown})
}

/// A module's parser-extension entries in order, as JSON.
pub fn parser_entries(names: &crate::name::Names, module: &crate::parse::state::Module) -> serde_json::Value {
    use crate::parse::{engine::Behavior, state::Entry};
    use serde_json::json;
    let n = |n| crate::name::name_json(names, n);
    let entry = |(scope, e): &(Option<Name>, Entry)| {
        let mut v = match e {
            Entry::Token(t) => json!({"token": t.as_str()}),
            Entry::Kind(k) => json!({"kind": n(*k)}),
            Entry::Category { cat, decl, behavior } => json!({"category": n(*cat), "decl": n(*decl), "behavior": match behavior {
                Behavior::Default => "default", Behavior::Symbol => "symbol", Behavior::Both => "both",
            }}),
            Entry::Parser { cat, decl, prio } => json!({"parser": n(*decl), "cat": n(*cat), "prio": prio}),
        };
        if let Some(ns) = scope {
            v["scoped"] = n(*ns);
        }
        v
    };
    serde_json::Value::Array(module.entries.iter().map(entry).collect())
}

/// Why a module's public interface is not compatible with stock's, `None` when it is: what an importer sees of its
/// constants (none of an absent one, a theorem exported as an axiom in that form, every other one with its value)
/// against stock's under the contract and the renaming `r` established, its elaboration-data records and its parser
/// entries. `visibility` gives the export forms of stock's constants and of ours; a constant of ours of unknown form
/// is not compatible.
pub fn incompatibility(st: &Store, stock: &[Const], ours: &[Const], r: &Report, visibility: [&serde_json::Value; 2], parser: [&serde_json::Value; 2], env: ModuleEnv<'_>) -> Option<String> {
    use crate::modules::Exported;
    let seen = |cs: &[Const], v: &serde_json::Value| -> Option<Vec<Const>> {
        let names = |k: &str| -> FxHashSet<String> { v[k].as_array().into_iter().flatten().map(canonical).collect() };
        let (absent, axioms, unknown) = (names("absent"), names("axioms"), names("unknown"));
        let module = v["module"].as_bool().expect("a visibility record");
        let mut out = Vec::new();
        for c in cs {
            let n = canonical(&crate::name::name_json(&st.names, c.name));
            let form = match () {
                _ if unknown.contains(&n) => return None,
                _ if !module => Exported::AsIs,
                _ if absent.contains(&n) => Exported::Absent,
                _ if axioms.contains(&n) => Exported::Axiom,
                _ => Exported::AsIs,
            };
            match form {
                Exported::Absent => {}
                Exported::Axiom => out.push(c.exported_axiom()),
                Exported::AsIs => out.push(c.clone()),
            }
        }
        Some(out)
    };
    let (Some(s), Some(o)) = (seen(stock, visibility[0]), seen(ours, visibility[1])) else { return Some("a constant of unknown export form".to_string()) };
    let mut p = compare(st, &s, &o, &r.renamed, r.free.clone(), &[stock, ours].map(by_name), env);
    p.missing_records = r.missing_records.clone();
    p.extra_records = r.extra_records.clone();
    p.first_difference(&st.names).or_else(|| (!ordered_records(&st.names, parser[0], parser[1], r)).then(|| "parser entries differ".to_string()))
}

/// The first pair of subterms where the values (else the types) of the constant `name` in the modules `stock` and
/// `ours` differ, printed with their context up to `depth`: for finding why a constant differs. `A=B` compares stock's
/// `A` with our `B`.
pub fn show_difference(stock: &[u8], ours: &[u8], name: &str, depth: u32) -> String {
    let st = Store::empty();
    let (st, s) = crate::ingest::read_module(st, stock);
    let (mut st, o) = crate::ingest::read_module(st, ours);
    // `NAME@type`: the first difference of the types, also when the values differ.
    let (name, types_only) = match name.strip_suffix("@type") {
        Some(n) => (n, true),
        None => (name, false),
    };
    let (sn, on) = name.split_once('=').unwrap_or((name, name));
    // Numeric components (a private name's `0`) as numbers.
    let parse = |names: &mut crate::name::Names, s: &str| {
        s.split('.').fold(Name::ANON, |n, p| match p.parse::<u64>() {
            Ok(k) => names.num(n, k),
            Err(_) => names.str(n, p),
        })
    };
    let (sn, on) = (parse(&mut st.names, sn), parse(&mut st.names, on));
    let (Some(a), Some(b)) = (s.iter().find(|c| c.name == sn), o.iter().find(|c| c.name == on)) else { return format!("{name}: not in both modules") };
    let value = |c: &Const| match &c.kind {
        Kind::Def { value, .. } => Some(*value),
        Kind::Thm { value, .. } => Some(value.expect_ready()),
        _ => None,
    };
    let (x, y) = match (value(a), value(b)) {
        (Some(v), Some(w)) if !types_only && first_difference(&st, v, w).is_some() => (v, w),
        _ => (a.ty, b.ty),
    };
    let lps = |c: &Const| c.lparams.iter().map(|&l| st.names.display(l)).collect::<Vec<_>>().join(", ");
    let hints = |c: &Const| match &c.kind {
        Kind::Def { hints, .. } => format!(" def [{hints:?}]"),
        Kind::Axiom => " axiom".into(),
        Kind::Thm { .. } => " theorem".into(),
        Kind::Opaque { .. } => " opaque".into(),
        Kind::Quot(_) => " quot".into(),
        Kind::Induct { .. } => " inductive".into(),
        Kind::Ctor { .. } => " constructor".into(),
        Kind::Rec { .. } => " recursor".into(),
    };
    let head = format!("stock {{{}}}{} : {}\nours  {{{}}}{} : {}\n", lps(a), hints(a), show_expr(&st, a.ty, depth), lps(b), hints(b), show_expr(&st, b.ty, depth));
    match first_difference(&st, x, y) {
        Some((p, q)) => format!("{head}stock: {}\nours:  {}", show_expr(&st, p, depth), show_expr(&st, q, depth)),
        // A hygienic-name bijection conflict: both values, to compare their names.
        None => match (value(a), value(b)) {
            (Some(v), Some(w)) if !types_only => format!("{head}stock value {}\nours value  {}\nno difference up to hygienic names", show_expr(&st, v, depth), show_expr(&st, w, depth)),
            _ => format!("{head}no difference up to hygienic names"),
        },
    }
}

/// The first pair of differing subterms of `a` and `b`, with a bijection for macro-scoped binder names and private names compared as their user names.
fn first_difference(st: &Store, a: Expr, b: Expr) -> Option<(Expr, Expr)> {
    first_difference_go(st, a, b, &mut FxHashMap::default(), &mut FxHashMap::default())
}

/// A structural diagnostic under the module contract. Paths address expression constructors; metadata wrappers do not
/// change the path.
pub fn term_difference(stock: &[u8], ours: &[u8], selector: &str) -> serde_json::Value {
    use serde_json::json;
    let (st, s) = crate::ingest::read_module(Store::empty(), stock);
    let (mut st, o) = crate::ingest::read_module(st, ours);
    let (sn, on) = selector.split_once('=').unwrap_or((selector, selector));
    let parse = |st: &mut Store, s: &str| s.split('.').fold(Name::ANON, |n, p| match p.parse::<u64>() {
        Ok(k) => st.names.num(n, k), Err(_) => st.names.str(n, p),
    });
    let (sn, on) = (parse(&mut st, sn), parse(&mut st, on));
    let stock_by_name:FxHashMap<Name,&Const>=s.iter().map(|c|(c.name,c)).collect();
    let ours_by_name:FxHashMap<Name,&Const>=o.iter().map(|c|(c.name,c)).collect();
    if !stock_by_name.contains_key(&sn) || !ours_by_name.contains_key(&on) {
        return json!({"error":"declaration is not in both diagnostic modules", "selector":selector});
    }
    let free=[free_proofs(&st,&s),free_proofs(&st,&o)];
    let consts=Default::default();
    let mut rn=Renaming::new(&st,&stock_by_name,&consts,&free,None);
    for (x,y) in declarations(&st,&s,&o,&[],None).renamed {rn.name(x,y);}
    rn.map.insert(sn,on);
    rn.inv.insert(on,sn);
    let (a,b)=(stock_by_name[&sn],ours_by_name[&on]);
    if a.lparams!=b.lparams {
        let names=|ps:&[Name]| ps.iter().map(|&n|st.names.display(n)).collect::<Vec<_>>().join(", ");
        return json!({"field":"universe parameters","path":["universeParameters"],"reason":"universe parameter list",
            "stockDeclaration":st.names.display(a.name),"nativeDeclaration":st.names.display(b.name),
            "stock":names(&a.lparams),"native":names(&b.lparams),"stockShape":"","nativeShape":""});
    }
    rn.seen.clear();rn.binders.clear();rn.binders_inv.clear();
    let mut path=vec!["type".to_string()];
    let found=locate_term(&mut rn,a.ty,b.ty,&mut path).or_else(|| {
        match (&a.kind,&b.kind) {
            (Kind::Def {value:x,..},Kind::Def {value:y,..}) | (Kind::Opaque {value:x,..},Kind::Opaque {value:y,..})=> {
                path[0]="value".into();
                rn.in_value=true;
                let found=locate_term(&mut rn,*x,*y,&mut path);
                rn.in_value=false;
                found
            },
            _=>None,
        }
    });
    if let Some((x,y,reason))=found {
        return json!({"field":path[0],"path":path,"reason":reason,
            "stockDeclaration":st.names.display(a.name),"nativeDeclaration":st.names.display(b.name),
            "stock":show_expr(&st,x,24),"native":show_expr(&st,y,24),
            "stockShape":term_shape(&st,x,12,&|_|None),"nativeShape":term_shape(&st,y,12,&|_|None)});
    }
    serde_json::Value::Null
}

fn locate_term(r: &mut Renaming<'_, '_>, a: Expr, b: Expr, path: &mut Vec<String>) -> Option<(Expr, Expr, &'static str)> {
    if !r.seen.insert((a,b)) { return None }
    if r.aux_proof(a,0).is_some() && r.aux_proof(b,1).is_some() { return None }
    let mut children = Vec::new();
    let reason = match (r.st.get(a),r.st.get(b)) {
        (E::MData(_,x),_) => return locate_term(r,x,b,path),
        (_,E::MData(_,y)) => return locate_term(r,a,y,path),
        (E::BVar(i),E::BVar(j)) | (E::FVar(i),E::FVar(j)) | (E::MVar(i),E::MVar(j)) => (i!=j).then_some("variable"),
        (E::Sort(x),E::Sort(y)) => (!r.level(x,y)).then_some("universe level"),
        (E::Const(n,x),E::Const(m,y)) => if !r.name(n,m) { Some("constant name or sharing") } else { (!r.levels(x,y)).then_some("universe arguments") },
        (E::App(f,x),E::App(g,y)) => { children.extend([("function",f,g),("argument",x,y)]); None },
        (E::Lam(n,i,t,x),E::Lam(m,j,s,y)) | (E::Pi(n,i,t,x),E::Pi(m,j,s,y)) => {
            if i!=j { Some("binder info") }
            else if !r.binder(n,m) { Some("binder name or sharing") }
            else { children.extend([("binderType",t,s),("body",x,y)]); None }
        },
        (E::Let(n,t,v,x,_),E::Let(m,s,w,y,_)) => {
            if !r.binder(n,m) { Some("binder name or sharing") }
            else { children.extend([("binderType",t,s),("boundValue",v,w),("body",x,y)]); None }
        },
        (E::Nat(x),E::Nat(y)) => (x!=y).then_some("literal"),
        (E::BigNat(x),E::BigNat(y)) => (r.st.ex.bignats[x as usize]!=r.st.ex.bignats[y as usize]).then_some("literal"),
        (E::Str(x),E::Str(y)) => (r.st.ex.strs[x as usize]!=r.st.ex.strs[y as usize]).then_some("literal"),
        (E::Proj(n,i,x),E::Proj(m,j,y)) => if !r.st.ex.proj_index_eq(i, j) || !r.name(n,m) { Some("projection") } else { children.push(("structure",x,y)); None },
        _ => Some("expression constructor"),
    };
    if let Some(reason)=reason { return Some((a,b,reason)) }
    for (label,x,y) in children {
        path.push(label.into());
        if let Some(found)=locate_term(r,x,y,path) { return Some(found) }
        path.pop();
    }
    None
}

/// A checkpoint signature insensitive to scoped variables, binders and universes. It only localizes an already
/// established structural difference; it does not decide compatibility.
pub(crate) fn term_shape(st: &Store, e: Expr, fuel: u32, assignment: &impl Fn(u32)->Option<Expr>) -> String {
    if fuel==0 { return "…".into() }
    let child=|x| term_shape(st,x,fuel-1,assignment);
    match st.get(e) {
        E::MVar(i) => assignment(i).map_or_else(|| "?".into(),|x| term_shape(st,x,fuel,assignment)),
        E::BVar(_) | E::FVar(_) => "_".into(), E::Sort(_) => "Sort".into(),
        E::Const(n,_) => st.names.display(n),
        E::App(f,x) => format!("(app {} {})",child(f),child(x)),
        E::Lam(_,_,t,b) => format!("(lam {} {})",child(t),child(b)),
        E::Pi(_,_,t,b) => format!("(pi {} {})",child(t),child(b)),
        E::Let(_,t,v,b,_) => format!("(let {} {} {})",child(t),child(v),child(b)),
        E::Proj(_,i,x) => format!("(proj {} {})",st.ex.proj_index_value(i),child(x)),
        E::Nat(n) => n.to_string(), E::BigNat(i) => st.ex.bignats[i as usize].to_string(),
        E::Str(i) => serde_json::to_string(&*st.ex.strs[i as usize]).unwrap(),
        E::MData(_,x) => term_shape(st,x,fuel,assignment),
    }
}

fn first_difference_go(st: &Store, a: Expr, b: Expr, binders: &mut FxHashMap<Name, Name>, inverse: &mut FxHashMap<Name, Name>) -> Option<(Expr, Expr)> {
    let ex = &st.ex;
    // A private name as its user name (`_private.M.0.x` as `x`).
    let user = |n: Name| {
        let s = st.names.display(n);
        match s.strip_prefix("_private.").and_then(|r| r.split_once(".0.")) {
            Some((_, x)) => x.to_string(),
            None => s,
        }
    };
    let name = |n: Name, m: Name| n == m || st.names.has_macro_scopes(n) && st.names.has_macro_scopes(m) || user(n) == user(m);
    let mut binder = |n: Name, m: Name| {
        if !(st.names.has_macro_scopes(n) && st.names.has_macro_scopes(m)) { return n == m; }
        if let Some(&mapped) = binders.get(&n) { return mapped == m; }
        if inverse.contains_key(&m) { return false; }
        binders.insert(n, m);
        inverse.insert(m, n);
        true
    };
    let kids: Option<Vec<(Expr, Expr)>> = match (ex.get(a), ex.get(b)) {
        (E::BVar(i), E::BVar(j)) | (E::FVar(i), E::FVar(j)) | (E::MVar(i), E::MVar(j)) if i == j => Some(vec![]),
        (E::Sort(u), E::Sort(v)) if u == v => Some(vec![]),
        (E::Const(n, us), E::Const(m, vs)) if name(n, m) && st.lv.list_get(us) == st.lv.list_get(vs) => Some(vec![]),
        (E::App(f, x), E::App(g, y)) => Some(vec![(f, g), (x, y)]),
        (E::Lam(n, i, t, e), E::Lam(m, j, s, f)) | (E::Pi(n, i, t, e), E::Pi(m, j, s, f)) if i == j && binder(n, m) => Some(vec![(t, s), (e, f)]),
        (E::Let(n, t, v, e, _), E::Let(m, s, w, f, _)) if binder(n, m) => Some(vec![(t, s), (v, w), (e, f)]),
        (E::Nat(x), E::Nat(y)) if x == y => Some(vec![]),
        (E::BigNat(i), E::BigNat(j)) if ex.bignats[i as usize] == ex.bignats[j as usize] => Some(vec![]),
        (E::Str(i), E::Str(j)) if ex.strs[i as usize] == ex.strs[j as usize] => Some(vec![]),
        (E::Proj(n, i, e), E::Proj(m, j, f)) if ex.proj_index_eq(i, j) && n == m => Some(vec![(e, f)]),
        (E::MData(_, e), _) => Some(vec![(e, b)]),
        (_, E::MData(_, f)) => Some(vec![(a, f)]),
        _ => None,
    };
    match kids {
        None => Some((a, b)),
        Some(ks) => ks.into_iter().find_map(|(x, y)| first_difference_go(st, x, y, binders, inverse)),
    }
}

/// The brackets of a binder with binder info `bi`, as Lean prints them.
fn binder_brackets(bi: crate::expr::BI) -> (&'static str, &'static str) {
    match bi {
        crate::expr::BI::Default => ("(", ")"),
        crate::expr::BI::Implicit => ("{", "}"),
        crate::expr::BI::StrictImplicit => ("⦃", "⦄"),
        crate::expr::BI::Inst => ("[", "]"),
    }
}

pub(crate) fn show_expr(st: &Store, e: Expr, depth: u32) -> String {
    if depth == 0 {
        return "…".into();
    }
    let d = depth - 1;
    let n = |x: Name| st.names.display(x);
    match st.ex.get(e) {
        E::BVar(i) => format!("#{i}"),
        E::FVar(i) => format!("%{i}"),
        E::MVar(i) => format!("?{i}"),
        E::Sort(l) => format!("Sort {}", show_level(st, l)),
        E::Const(c, us) => {
            let us = st.lv.list_get(us);
            if us.is_empty() { n(c) } else { format!("{}.{{{}}}", n(c), us.iter().map(|&l| show_level(st, l)).collect::<Vec<_>>().join(", ")) }
        }
        E::App(..) => {
            let (f, args) = st.app_args(e);
            let mut s = format!("({}", show_expr(st, f, d));
            for a in args.iter() {
                s.push(' ');
                s.push_str(&show_expr(st, *a, d));
            }
            s + ")"
        }
        E::Lam(x, bi, t, b) => {
            let (l, r) = binder_brackets(bi);
            format!("(fun {l}{} : {}{r} => {})", n(x), show_expr(st, t, d), show_expr(st, b, d))
        }
        E::Pi(x, bi, t, b) => {
            let (l, r) = binder_brackets(bi);
            format!("({l}{} : {}{r} → {})", n(x), show_expr(st, t, d), show_expr(st, b, d))
        }
        E::Let(x, t, v, b, nd) => format!("({} {} : {} := {}; {})", if nd { "have" } else { "let" }, n(x), show_expr(st, t, d), show_expr(st, v, d), show_expr(st, b, d)),
        E::Nat(x) => x.to_string(),
        E::BigNat(i) => st.ex.bignats[i as usize].to_string(),
        E::Str(i) => format!("{:?}", st.ex.strs[i as usize]),
        E::Proj(s, i, x) => format!("{}.{}#{}", show_expr(st, x, d), n(s), st.ex.proj_index_value(i)),
        E::MData(_, x) => format!("[mdata {}]", show_expr(st, x, d)),
    }
}

fn show_level(st: &Store, l: crate::level::Level) -> String {
    use crate::level::LNode;
    match st.lv.get(l) {
        LNode::Zero => "0".into(),
        LNode::Succ(a) => format!("{}+1", show_level(st, a)),
        LNode::Max(a, b) => format!("max ({}) ({})", show_level(st, a), show_level(st, b)),
        LNode::IMax(a, b) => format!("imax ({}) ({})", show_level(st, a), show_level(st, b)),
        LNode::Param(p) => st.names.display(p),
        LNode::MVar(m) => format!("?u{m}"),
    }
}

#[cfg(test)]
mod diagnostic_tests {
    use super::*;

    fn bench_stock_variants() -> Vec<StockStatement> {
        let dir = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../bench/file-build/stock_variants");
        load_stock_statements(&dir)
    }

    #[test]
    fn stock_variants_accept_both_emitted_statements() {
        let variants = bench_stock_variants();
        assert!(!variants.is_empty());
        for (_, [first, second]) in &variants {
            let (st, first_decl) = crate::ingest::read_module(Store::empty(), first);
            let (st, second_decl) = crate::ingest::read_module(st, second);
            assert_eq!(declarations(&st, &first_decl, &second_decl, &[], None).differ,
                vec![(first_decl[0].name, "type")]);
            for (stock, ours) in [(first, second), (second, first)] {
                let (st, s, o) = comparison_inputs_with(Store::empty(), stock, ours, &variants);
                let report = declarations(&st, &s, &o, &[], None);
                assert!(report.first_difference(&st.names).is_none());
            }
        }
    }

    #[test]
    fn stock_variants_reject_unobserved_statements() {
        let variants = bench_stock_variants();
        for (_, [_, second]) in &variants {
            let (mut st, mut stock) = crate::ingest::read_module(Store::empty(), second);
            let ty = stock[0].ty;
            let mut ours = stock[0].clone();
            ours.ty = st.prop();
            let st = select_stock_statements(st, &mut stock, std::slice::from_ref(&ours), &variants);
            assert_eq!(stock[0].ty, ty);
            assert_eq!(declarations(&st, &stock, &[ours], &[], None).differ, vec![(stock[0].name, "type")]);
        }
    }

    #[test]
    fn record_renaming_uses_escaped_constant_and_projection_keys() {
        use serde_json::json;
        let mut names = crate::name::Names::new();
        let prefix = names.str(Name::ANON, "Packet:wire.v2");
        let scoped = names.str(prefix, "_@");
        let stock = names.num(scoped, 1);
        let ours = names.num(scoped, 2);
        let other = "const:«Packet:wire.v2».«_@».3:1";
        let literal = r#"lit:"const:«Packet:wire.v2».«_@».1:1""#;
        let stock_record = json!({"keys": ["const:«Packet:wire.v2».«_@».1:1", "proj:«Packet:wire.v2».«_@».1:0:2", other, literal]});
        let ours_record = json!({"keys": ["const:«Packet:wire.v2».«_@».2:1", "proj:«Packet:wire.v2».«_@».2:0:2", other, literal]});
        let renaming = RecordRenaming::new(&names, &[(stock, ours)]);
        assert_eq!(renaming.apply(stock_record.clone()), ours_record);
        let nested = |r: serde_json::Value| json!({"keys": [r["keys"]], "noIndex": ["theorem"]});
        assert_eq!(renaming.apply(nested(stock_record)), nested(ours_record));
    }

    #[test]
    fn unsafe_helpers_are_numbered_and_nested_in_a_private_name() {
        let mut names = crate::name::Names::new();
        let module = names.of("_private.M");
        let private = names.num(module, 0);
        let declaration = names.str(private, "f");

        for suffix in ["unsafe_4", "unsafe_impl_2_5"] {
            let helper = names.str(declaration, suffix);
            let nested = names.str(helper, "eq_1");
            assert!(auxiliary(&names, helper));
            assert!(auxiliary(&names, nested));

            let root = names.str(private, suffix);
            let public = names.of(&format!("f.{suffix}"));
            assert!(!auxiliary(&names, root));
            assert!(!auxiliary(&names, public));
        }
        for suffix in ["unsafe", "unsafe_", "unsafe_impl_name", "unsafe_2_"] {
            let ordinary = names.str(declaration, suffix);
            assert!(!auxiliary(&names, ordinary));
        }
    }

    #[test]
    fn unforced_auxiliary_pairings_check_their_references() {
        let mut st = Store::empty();
        let prop = st.prop();
        let one = st.lv.of_nat(1);
        let ty = st.sort(one);
        let root = st.names.of("publicRoot");
        let mut family = |prefix: &str, field_type| {
            let name = st.names.of(prefix);
            let ctor = st.names.str(name, "mk");
            let result = st.cnst(name, &[]);
            let ctor_type = st.pi(Name::ANON, crate::expr::BI::Default, field_type, result);
            [
                Const { name, ty, kind: Kind::Induct { nparams: 0, nindices: 0,
                    all: vec![name], ctors: vec![ctor], is_rec: false, reflexive: false, nnested: 0 },
                    unsafe_: false, lparams: vec![] },
                Const { name: ctor, ty: ctor_type, kind: Kind::Ctor {
                    induct: name, cidx: 0, nparams: 0, nfields: 1 }, unsafe_: false, lparams: vec![] },
            ]
        };
        let [a, b, x, y] = [
            family("_a", prop), family("_b", ty), family("_x", ty), family("_y", prop),
        ];
        let stock = [&a[..], &b].concat();
        let ours = [&x[..], &y].concat();
        for reverse in [false, true] {
            let mut ordered = ours.clone();
            if reverse { ordered.reverse(); }
            let report = declarations(&st, &stock, &ordered, &[], None);
            assert!(report.first_difference(&st.names).is_none());
            assert_eq!(report.matched_renames.len(), 4);
            for i in 0..2 {
                assert!(report.matched_renames.contains(&(a[i].name, y[i].name)));
                assert!(report.matched_renames.contains(&(b[i].name, x[i].name)));
            }
        }

        // A public reference forces a particular family. A mismatching constructor
        // must then appear in the report even though an alternative family would match.
        let mut public = |n| Const { name: root, lparams: vec![], ty: st.cnst(n, &[]),
            kind: Kind::Axiom, unsafe_: false };
        let mut stock = stock;
        let mut ours = ours;
        stock.push(public(a[0].name));
        ours.push(public(x[0].name));
        let report = declarations(&st, &stock, &ours, &[], None);
        assert!(report.differ.contains(&(a[1].name, "type")));
        assert!(!report.matched_renames.contains(&(a[1].name, x[1].name)));
    }

    #[test]
    fn identical_auxiliary_proofs_pair_within_their_parent() {
        let mut st = Store::empty();
        let true_name = st.names.of("True");
        let intro_name = st.names.of("True.intro");
        let ty = st.cnst(true_name, &[]);
        let value = st.cnst(intro_name, &[]);
        let mut theorem = |name| Const {
            name: st.names.of(name), lparams: Vec::new(), ty,
            kind: Kind::Thm { value: value.into(), all: crate::env::Block::Alone }, unsafe_: false,
        };
        let stock = ["mul._proof_1_6", "add._proof_1_6"].map(&mut theorem);
        let ours = ["add._proof_1_5", "mul._proof_1_5"].map(theorem);

        let mut report = declarations(&st, &stock, &ours, &[], None);
        assert!(report.renamed.contains(&(stock[0].name, ours[1].name)));
        assert!(report.renamed.contains(&(stock[1].name, ours[0].name)));

        let range = |name| crate::record::Record::DeclRanges { name, range: [1, 2, 2, 1, 13, 13], selection: [1, 2, 2, 1, 13, 13] }
            .to_json(&st.names).to_string();
        records(&st.names, &range(stock[1].name), &range(ours[0].name), &mut report);
        assert!(report.first_difference(&st.names).is_none());
    }

    #[test]
    fn wide_instance_priority_records_compare_exact() {
        let mut names = crate::name::Names::new();
        let inst = names.of("largestRank");
        let cls = names.of("Ranked");
        let rec = |n: u128| crate::record::Record::Instance {
            name: inst,
            class: Some(cls),
            priority: num_bigint::BigUint::from(n).into(),
            synth_order: vec![],
            scope: None,
            keys: vec!["const:Ranked:0".into()],
        }.to_json(&names).to_string();
        let stock = r#"{"instance":["largestRank"],"class":["Ranked"],"priority":18446744073709551616,"synthOrder":[],"scope":null,"keys":["const:Ranked:0"]}"#;
        let mut report = Report::default();
        records(&names, stock, &rec(1u128 << 64), &mut report);
        assert!(report.first_difference(&names).is_none(), "{:?}", report.first_difference(&names));
        let mut diff_report = Report::default();
        records(&names, stock, &rec((1u128 << 64) + 1), &mut diff_report);
        assert!(diff_report.first_difference(&names).is_some());

        // Renamed stock stand-ins also pass through `record_json_value` before `Record::from_json`.
        let renamed_inst = names.of("renamedRank");
        let renaming = RecordRenaming::new(&names, &[(inst, renamed_inst)]);
        let renamed_line = renaming.apply(record_json_value(&crate::json::J::parse(stock))).to_string();
        let parsed = crate::record::Record::from_json(&mut names, &crate::json::J::parse(&renamed_line)).unwrap();
        assert_eq!(parsed, crate::record::Record::Instance {
            name: renamed_inst,
            class: Some(cls),
            priority: num_bigint::BigUint::from(1u128 << 64).into(),
            synth_order: vec![],
            scope: None,
            keys: vec!["const:Ranked:0".into()],
        });
    }

    /// `pullbackMap_comp`'s shape: two theorems whose statements apply a predicate to an auxiliary proof. Stock's two
    /// statements use two copies alike up to their binder names, ours one shared proof: the theorems compare equal.
    #[test]
    fn proofs_in_theorem_types_compare_by_position() {
        let mut st = Store::empty();
        let prop = st.prop();
        let [t, intro, p] = ["True", "True.intro", "P"].map(|n| st.names.of(n));
        let tru = st.cnst(t, &[]);
        let value = st.cnst(intro, &[]);
        let statement = |st: &mut Store, binder: &str| {
            let n = st.names.of(binder);
            st.pi(n, crate::expr::BI::Default, prop, tru)
        };
        let aux = |st: &mut Store, name: &str, binder: &str| {
            let ty = statement(st, binder);
            Const { name: st.names.of(name), lparams: vec![], ty, kind: Kind::Thm { value: value.into(), all: crate::env::Block::Alone }, unsafe_: false }
        };
        let theorem = |st: &mut Store, name: &str, proof: Name| {
            let (p, h) = (st.cnst(p, &[]), st.cnst(proof, &[]));
            let ty = st.app(p, h);
            Const { name: st.names.of(name), lparams: vec![], ty, kind: Kind::Thm { value: value.into(), all: crate::env::Block::Alone }, unsafe_: false }
        };
        let stock_aux = [aux(&mut st, "comp._proof_9", "f"), aux(&mut st, "comp._proof_10", "g")];
        let our_aux = aux(&mut st, "comp._proof_3", "f");
        let stock = vec![stock_aux[0].clone(), stock_aux[1].clone(), theorem(&mut st, "comp", stock_aux[0].name),
            theorem(&mut st, "comp_assoc", stock_aux[1].name)];
        let ours = vec![our_aux.clone(), theorem(&mut st, "comp", our_aux.name), theorem(&mut st, "comp_assoc", our_aux.name)];
        let report = declarations(&st, &stock, &ours, &[], None);
        assert!(report.first_difference(&st.names).is_none(), "{:?}", report.first_difference(&st.names));
    }

    /// `declare_sint_simprocs`' shape: one macro-generated definition per call, alike up to their names, ours with
    /// other final macro scopes than stock's. Each pairs with its own counterpart, in whichever order ours come; one
    /// whose value differs from its counterpart's still differs.
    #[test]
    fn macro_generated_families_pair_by_name_up_to_the_last_scope() {
        let mut st = Store::empty();
        let prop = st.prop();
        let def = |st: &mut Store, name: &str, value| {
            let name = st.names.of(name);
            Const { name, lparams: vec![], ty: prop, kind: Kind::Def { value, hints: crate::env::Hints::Abbrev, all: crate::env::Block::Alone, partial: false }, unsafe_: false }
        };
        let t = st.names.of("True");
        let tru = st.cnst(t, &[]);
        let types = ["Int8", "Int16", "Int32"];
        let stock: Vec<Const> = types.iter().enumerate().map(|(i, ty)| def(&mut st, &format!("{ty}.isValue._@.M.{i}._hygCtx._hyg.9"), tru)).collect();
        let ours: Vec<Const> = types.iter().enumerate().rev().map(|(i, ty)| def(&mut st, &format!("{ty}.isValue._@.M.{i}._hygCtx._hyg.6"), tru)).collect();
        let report = declarations(&st, &stock, &ours, &[], None);
        assert!(report.first_difference(&st.names).is_none());
        for (a, b) in stock.iter().zip(ours.iter().rev()) {
            assert!(report.renamed.contains(&(a.name, b.name)), "{} unpaired", st.names.display(a.name));
        }

        // Referenced by public declarations (as a simproc is by its registration), a changed value differs.
        let f = st.names.of("False");
        let fls = st.cnst(f, &[]);
        let uses = |st: &mut Store, cs: &[Const]| -> Vec<Const> {
            cs.iter().map(|c| {
                let ty = st.names.display(c.name).split('.').next().unwrap().to_string();
                let r = st.cnst(c.name, &[]);
                def(st, &format!("{ty}.register"), r)
            }).collect()
        };
        let stock = [stock.clone(), uses(&mut st, &stock)].concat();
        let mut ours = [ours.clone(), uses(&mut st, &ours)].concat();
        assert!(declarations(&st, &stock, &ours, &[], None).first_difference(&st.names).is_none());
        if let Kind::Def { value, .. } = &mut ours[0].kind { *value = fls; }
        let report = declarations(&st, &stock, &ours, &[], None);
        assert!(report.first_difference(&st.names).is_some());
    }

    #[test]
    fn stand_in_renames_require_matching_local_declarations() {
        let mut st = Store::empty();
        let prop = st.prop();
        let one = st.lv.of_nat(1);
        let ty = st.sort(one);
        let public = st.names.of("root");
        let and = st.names.of("And");
        let and = st.cnst(and, &[]);
        let stock = ["f._simp_1", "g._aux_1", "external._aux_1"].map(|n| st.names.of(n));
        let ours = ["f._simp_2", "g._aux_2", "external._aux_2"].map(|n| st.names.of(n));
        let axiom = |name, ty| Const { name, lparams: Vec::new(), ty, kind: Kind::Axiom, unsafe_: false };
        let mut declarations_for = |names: [Name; 3], second_type| {
            let [a, b, external] = names.map(|n| st.cnst(n, &[]));
            let right = st.apps(and, &[b, external]);
            let root = st.apps(and, &[a, right]);
            [axiom(public, root), axiom(names[0], prop), axiom(names[1], second_type)]
        };
        let left = declarations_for(stock, prop);
        let right = declarations_for(ours, ty);
        let report = declarations(&st, &left, &right, &[], None);
        assert_eq!(report.renamed.len(), 3);
        assert_eq!(report.differ, [(stock[1], "type")]);
        assert_eq!(report.matched_renames, [(stock[0], ours[0])]);
    }

    #[test]
    fn term_diagnostic_locates_the_first_changed_application_argument() {
        let mut st=Store::empty();
        let n=st.names.of("definition");
        let f=st.names.of("f");
        let f=st.cnst(f,&[]);
        let prop=st.prop();
        let a=st.nat_lit(1);
        let b=st.nat_lit(2);
        let x=st.app(f,a);
        let y=st.app(f,b);
        let x=st.lam(Name::ANON,crate::expr::BI::Default,prop,x);
        let y=st.lam(Name::ANON,crate::expr::BI::Default,prop,y);
        let constant=|value| Const {name:n,lparams:vec![],ty:prop,kind:Kind::Def { value,hints:crate::env::Hints::Abbrev, all: crate::env::Block::Alone, partial: false },unsafe_:false};
        let stock=crate::build::write::Writer::module(&st,&[&constant(x)],&FxHashMap::default());
        let ours=crate::build::write::Writer::module(&st,&[&constant(y)],&FxHashMap::default());
        let d=term_difference(&stock,&ours,"definition");
        assert_eq!(d["path"],serde_json::json!(["value","body","argument"]));
        assert_eq!(d["stock"],"1");
        assert_eq!(d["native"],"2");
    }

    #[test]
    fn first_difference_reports_collapsed_hygienic_binder_names() {
        let mut st = Store::empty();
        let base = st.names.of("x._@.Probe._hyg");
        let [a, b, c, d] = [1, 2, 3, 4].map(|i| st.names.num(base, i));
        let prop = st.prop();
        let body = st.bvar(0);
        let [a, b, c, d] = [a, b, c, d].map(|n| st.lam(n, crate::expr::BI::Default, prop, body));
        let stock = st.app(a, b);
        let collapsed = st.app(c, c);
        let renamed = st.app(c, d);
        assert_eq!(first_difference(&st, stock, collapsed), Some((b, c)));
        assert_eq!(first_difference(&st, stock, renamed), None);
    }

    #[test]
    fn one_hygienic_binder_name_of_stock_pairs_with_ours_of_other_last_macro_scopes() {
        let mut st = Store::empty();
        let x = st.names.of("x._@.Imported._hyg");
        let y = st.names.of("y._@.Imported._hyg");
        let [p, s, q, r] = [11, 12, 21, 20].map(|i| st.names.num(x, i));
        let other = st.names.num(y, 20);
        let prop = st.prop();
        let body = st.bvar(0);
        let [p, s, q, r, other] = [p, s, q, r, other].map(|n| st.lam(n, crate::expr::BI::Default, prop, body));
        let [shared, distinct, split, collapsed, foreign] = [(p, p), (p, s), (q, r), (q, q), (q, other)].map(|(f, a)| st.app(f, a));
        let t = st.names.of("t");
        let [c1, c2, c1_other] = [("x._@.Mod.111._hygCtx._hyg", 19), ("x._@.Mod.222._hygCtx._hyg", 19), ("x._@.Mod.111._hygCtx._hyg", 20)]
            .map(|(scopes, i)| { let n = st.names.of(scopes); st.names.num(n, i) });
        let [l1, l2, l1_other] = [c1, c2, c1_other].map(|n| st.lam(n, crate::expr::BI::Default, prop, body));
        let [ctx_same, ctx_diff, ctx_one] = [(l1, l2), (l1, l1_other), (l1, l1)].map(|(f, a)| st.app(f, a));
        let axiom = |ty| Const { name: t, lparams: vec![], ty, kind: Kind::Axiom, unsafe_: false };
        let differs = |stock, ours| declarations(&st, &[axiom(stock)], &[axiom(ours)], &[], None).first_difference(&st.names);
        // One of stock's, ours split by their last macro scope: the same.
        assert_eq!(differs(shared, split), None);
        // Two of stock's as one of ours, or ours of another name: different.
        assert!(differs(distinct, collapsed).is_some());
        assert!(differs(shared, foreign).is_some());
        // Two of stock's from different quotation contexts (e.g., persistent instance cache reuse across
        // declarations) with the same base name may pair with one of ours.
        assert_eq!(differs(ctx_same, ctx_one), None);
        assert!(differs(ctx_diff, ctx_one).is_some());
    }

    /// An environment in which the argument of a value's root application is a proof, with the heights of the
    /// imported definitions `heights`.
    struct ArgumentProofs {
        asked: Vec<Vec<Step>>,
        heights: FxHashMap<Name, u32>,
    }

    impl Environment for ArgumentProofs {
        fn proof_prefix(&mut self, _: Name, _: Root, path: &[Step]) -> Option<usize> {
            self.asked.push(path.to_vec());
            (path.first() == Some(&Step::Argument)).then_some(1)
        }
        fn height(&mut self, n: Name) -> Option<u32> {
            self.heights.get(&n).copied()
        }
    }

    /// A definition's value compares its proofs free: stock's and our values differ only in a subterm of ours the
    /// module's environment finds a proof, and compare equal; without the environment, or with another difference
    /// outside the proof, they differ. Their heights may differ by what the proofs mention only.
    #[test]
    fn inline_proofs_in_values_are_free() {
        use crate::env::Hints::Regular;
        let mut st = Store::empty();
        let prop = st.prop();
        let names = ["g", "x", "y", "p", "q"].map(|n| st.names.of(n));
        let [g, x, y, p, q] = names.map(|n| st.cnst(n, &[]));
        // `g x (q p)` against `g x (p q)`: the proofs differ below their roots, in two subterms.
        let (qp, pq, qy) = (st.app(q, p), st.app(p, q), st.app(q, y));
        let gx = st.app(g, x);
        let gy = st.app(g, y);
        let values = [st.app(gx, qp), st.app(gx, pq), st.app(gy, pq), st.app(gx, qy)];
        let def = |st: &mut Store, value, hints| {
            let name = st.names.of("f");
            Const { name, lparams: vec![], ty: prop, kind: Kind::Def { value, hints, all: crate::env::Block::Alone, partial: false }, unsafe_: false }
        };
        // Heights: `g` 3, `x` and `y` 1, `p` (which only proofs mention) 5, `q` a theorem.
        let heights = FxHashMap::from_iter([(names[0], 3), (names[1], 1), (names[2], 1), (names[3], 5)]);
        let [stock, ours, other] = [0, 1, 2].map(|i| [def(&mut st, values[i], Regular(6))]);
        let mut env = ArgumentProofs { asked: Vec::new(), heights };
        assert!(declarations(&st, &stock, &ours, &[], Some(&mut env)).first_difference(&st.names).is_none());
        // One question for the proof: its other difference was pending below it and is dropped with it.
        assert_eq!(env.asked, vec![vec![Step::Argument, Step::Argument]]);
        assert_eq!(declarations(&st, &stock, &other, &[], Some(&mut env)).differ, vec![(stock[0].name, "value")]);
        assert_eq!(declarations(&st, &stock, &ours, &[], None).differ, vec![(stock[0].name, "value")]);
        // `g x (q y)`, whose proof mentions no `p`: height 4, as its value derives it, against stock's 6. Without the
        // proofs both values have height 4; a height not its value's stays a difference.
        let lower = [def(&mut st, values[3], Regular(4))];
        assert!(declarations(&st, &stock, &lower, &[], Some(&mut env)).first_difference(&st.names).is_none());
        let wrong = [def(&mut st, values[3], Regular(5))];
        assert_eq!(declarations(&st, &stock, &wrong, &[], Some(&mut env)).differ, vec![(stock[0].name, "reducibility hints")]);
        assert_eq!(declarations(&st, &stock, &lower, &[], None).differ, vec![(stock[0].name, "value")]);
    }

    /// A proof nested in a constant's type compares free, by the proposition it proves alone: stock's and our types
    /// that differ only in a subterm of ours the module's environment finds a proof compare equal, a statement or
    /// definition type alike; one whose proposition differs too (a difference outside the proof) does not, and neither
    /// does a type without the environment.
    #[test]
    fn inline_proofs_in_types_are_free() {
        use crate::env::Hints::Regular;
        let mut st = Store::empty();
        let names = ["S", "P", "Q", "p", "q", "h", "t", "d"].map(|n| st.names.of(n));
        let [s, pp, qq, p, q, h] = [0, 1, 2, 3, 4, 5].map(|i| st.cnst(names[i], &[]));
        // `S P (q p)` against `S P (p q)`: the proof of `P` differs in shape; `S Q (p q)` proves another proposition.
        let (qp, pq) = (st.app(q, p), st.app(p, q));
        let [sp, sq] = [pp, qq].map(|x| st.app(s, x));
        let [stock_ty, shape_ty, other_ty] = [(sp, qp), (sp, pq), (sq, pq)].map(|(f, x)| st.app(f, x));
        let thm = |ty| Const { name: names[6], lparams: vec![], ty, kind: Kind::Thm { value: h.into(), all: crate::env::Block::Alone }, unsafe_: false };
        let def = |ty| Const { name: names[7], lparams: vec![], ty, kind: Kind::Def { value: h, hints: Regular(1), all: crate::env::Block::Alone, partial: false }, unsafe_: false };
        for mk in [&thm as &dyn Fn(Expr) -> Const, &def] {
            let [stock, shape, other] = [stock_ty, shape_ty, other_ty].map(|ty| [mk(ty)]);
            let mut env = ArgumentProofs { asked: Vec::new(), heights: FxHashMap::default() };
            assert!(declarations(&st, &stock, &shape, &[], Some(&mut env)).first_difference(&st.names).is_none());
            assert_eq!(declarations(&st, &stock, &other, &[], Some(&mut env)).differ, vec![(stock[0].name, "type")]);
            assert_eq!(declarations(&st, &stock, &shape, &[], None).differ, vec![(stock[0].name, "type")]);
        }
    }

    /// A definition's value compares up to its binder names (alpha-equivalence); its type does not, since named
    /// arguments refer to them.
    #[test]
    fn values_compare_up_to_binder_names_types_do_not() {
        use crate::env::Hints::Regular;
        let mut st = Store::empty();
        let prop = st.prop();
        let [a, i] = ["a", "i"].map(|n| st.names.of(n));
        let body = st.bvar(0);
        // `fun (a : Prop) => a` against `fun (i : Prop) => i`, and the types `(a : Prop) → Prop` against `(i : Prop) → Prop`.
        let [lam_a, lam_i] = [a, i].map(|n| st.lam(n, crate::expr::BI::Default, prop, body));
        let [pi_a, pi_i] = [a, i].map(|n| st.pi(n, crate::expr::BI::Default, prop, prop));
        let def = |st: &mut Store, ty, value| {
            let name = st.names.of("f");
            Const { name, lparams: vec![], ty, kind: Kind::Def { value, hints: Regular(1), all: crate::env::Block::Alone, partial: false }, unsafe_: false }
        };
        let [stock, renamed_value, renamed_type] = [(pi_a, lam_a), (pi_a, lam_i), (pi_i, lam_a)].map(|(t, v)| [def(&mut st, t, v)]);
        assert!(declarations(&st, &stock, &renamed_value, &[], None).first_difference(&st.names).is_none());
        assert_eq!(declarations(&st, &stock, &renamed_type, &[], None).differ, vec![(stock[0].name, "type")]);
    }
}
