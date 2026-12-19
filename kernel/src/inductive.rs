use crate::{
    check::{Checker, Result},
    env::*,
    error::Error,
    ingest::exactly,
    json::Value,
    nbe::Store,
    parse::*,
    term::*,
};
use rustc_hash::{FxHashMap, FxHashSet};
#[path = "inductive/dependencies.rs"]
mod dependencies;
#[derive(Clone)]
struct Ind {
    d: Decl,
    params: usize,
    indices: usize,
    ctors: Vec<Name>,
    nested: usize,
    recursive: bool,
    reflexive: bool,
    all: Vec<Name>,
}
#[derive(Clone)]
struct Ctor {
    d: Decl,
    induct: Name,
    index: usize,
    params: usize,
    fields: usize,
}
struct Rec {
    d: Decl,
    all: Vec<Name>,
}
/// Type `e` of a container member copied for a nested occurrence at levels `ls`, its universe parameters `ps` replaced
/// as stock Lean's `instantiate` replaces them: every sort and constant level argument of `e` is visited, a level
/// subtree with no replaced parameter stays as it is, and every ancestor of a replaced parameter is rebuilt with stock's
/// level constructors ([`LevelCopy::level`]), even where the rebuilt level equals the original. An occurrence whose
/// levels do not match the parameters in number is refused.
fn copy_levels(t: &mut Terms, e: Expr, ps: &[Name], ls: &[Level]) -> Result<Expr> {
    fn go(t: &mut Terms, e: Expr, copy: &mut LevelCopy<'_>, cache: &mut FxHashMap<Expr, Expr>) -> Expr {
        if let Some(&r) = cache.get(&e) {
            return r;
        }
        let n = match t.view_node(e) {
            crate::term::NodeView::Sort(l) => Node::Sort(copy.level(t, l).0),
            crate::term::NodeView::Const(c, empty) => {
                if empty {
                    Node::Const(c, crate::expr_ast::UniverseArgs::new(Vec::new()))
                } else {
                    let us = t.const_universe_args(e);
                    let mut out = Vec::with_capacity(us.len());
                    for &l in &us {
                        out.push(copy.level(t, l).0);
                    }
                    Node::Const(c, crate::expr_ast::UniverseArgs::new(out))
                }
            }
            crate::term::NodeView::App(a, b) => Node::App(go(t, a, copy, cache), go(t, b, copy, cache)),
            crate::term::NodeView::Pi(a, b) => Node::Pi(go(t, a, copy, cache), go(t, b, copy, cache)),
            crate::term::NodeView::Lam(a, b) => Node::Lam(go(t, a, copy, cache), go(t, b, copy, cache)),
            crate::term::NodeView::Let(a, b, c) => Node::Let(go(t, a, copy, cache), go(t, b, copy, cache), go(t, c, copy, cache)),
            crate::term::NodeView::Proj(n, i, a) => Node::Proj(n, i, go(t, a, copy, cache)),
            _ => return e,
        };
        let r = if t.same_node(e, &n) { e } else { t.node(n) };
        cache.insert(e, r);
        r
    }
    if ps.len() != ls.len() {
        return Err("nested occurrence's universe levels do not match its container's parameters".into());
    }
    // Without parameters no level has a replaced parameter, so every level, and `e`, stays as it is.
    if ps.is_empty() {
        return Ok(e);
    }
    let mut copy = LevelCopy::new(ps, ls);
    Ok(go(t, e, &mut copy, &mut FxHashMap::default()))
}
/// The level instantiation of one nested copy ([`copy_levels`]): universe parameters `ps` replaced by `ls`, with the
/// result of each level and stock's `is_not_zero` of each level remembered, as a level shares its subtrees.
struct LevelCopy<'a> {
    ps: &'a [Name],
    ls: &'a [Level],
    copied: FxHashMap<Level, (Level, bool)>,
    not_zero: FxHashMap<Level, bool>,
}
impl<'a> LevelCopy<'a> {
    fn new(ps: &'a [Name], ls: &'a [Level]) -> Self {
        LevelCopy { ps, ls, copied: FxHashMap::default(), not_zero: FxHashMap::default() }
    }
    /// Level `l` with the parameters replaced, and whether it contains a replaced parameter: a parameter of `ps` is
    /// replaced even by itself; a subtree without one is `l` itself; every node above one is rebuilt from its
    /// children's results with `succ`, [`LevelCopy::mk_max`] and [`LevelCopy::mk_imax`].
    fn level(&mut self, t: &mut Terms, l: Level) -> (Level, bool) {
        if let Some(&r) = self.copied.get(&l) {
            return r;
        }
        let r = match t.u.levels[l as usize] {
            Univ::Zero => (l, false),
            Univ::Param(p) => match self.ps.iter().position(|&q| q == p) {
                Some(i) => (self.ls[i], true),
                None => (l, false),
            },
            Univ::Succ(a) => {
                let (a, replaced) = self.level(t, a);
                if replaced { (t.level(Univ::Succ(a)), true) } else { (l, false) }
            }
            Univ::Max(a, b) => {
                let (a, ra) = self.level(t, a);
                let (b, rb) = self.level(t, b);
                if ra || rb { (self.mk_max(t, a, b), true) } else { (l, false) }
            }
            Univ::IMax(a, b) => {
                let (a, ra) = self.level(t, a);
                let (b, rb) = self.level(t, b);
                if ra || rb { (self.mk_imax(t, a, b), true) } else { (l, false) }
            }
        };
        self.copied.insert(l, r);
        r
    }
    /// Stock's `is_not_zero`: a successor, a maximum with a non-zero operand, or an `imax` with a non-zero right operand.
    fn is_not_zero(&mut self, t: &Terms, l: Level) -> bool {
        if let Some(&r) = self.not_zero.get(&l) {
            return r;
        }
        let r = match t.u.levels[l as usize] {
            Univ::Succ(_) => true,
            Univ::Max(a, b) => self.is_not_zero(t, a) || self.is_not_zero(t, b),
            Univ::IMax(_, b) => self.is_not_zero(t, b),
            Univ::Zero | Univ::Param(_) => false,
        };
        self.not_zero.insert(l, r);
        r
    }
    /// Stock Lean's `mk_max` (`level.cpp`): two numerals give the larger; equal levels the one; a zero operand the
    /// other; a maximum that has the other operand as an operand itself; two offsets of one base the larger; else
    /// `max l1 l2`.
    fn mk_max(&mut self, t: &mut Terms, l1: Level, l2: Level) -> Level {
        let (b1, k1) = offset(t, l1);
        let (b2, k2) = offset(t, l2);
        if is_zero(t, b1) && is_zero(t, b2) {
            return if k1 >= k2 { l1 } else { l2 };
        }
        if crate::nested_key::same_level(&t.u.levels, l1, l2) {
            return l1;
        }
        if is_zero(t, l1) {
            return l2;
        }
        if is_zero(t, l2) {
            return l1;
        }
        if let Univ::Max(x, y) = t.u.levels[l2 as usize]
            && (crate::nested_key::same_level(&t.u.levels, x, l1)
                || crate::nested_key::same_level(&t.u.levels, y, l1))
        {
            return l2;
        }
        if let Univ::Max(x, y) = t.u.levels[l1 as usize]
            && (crate::nested_key::same_level(&t.u.levels, x, l2)
                || crate::nested_key::same_level(&t.u.levels, y, l2))
        {
            return l1;
        }
        if crate::nested_key::same_level(&t.u.levels, b1, b2) {
            return if k1 > k2 { l1 } else { l2 };
        }
        t.level(Univ::Max(l1, l2))
    }
    /// Stock Lean's `mk_imax` (`level.cpp`): `mk_max` when `l2` is not zero; `l2` when it is zero or `l1` is zero or
    /// one; `l1` when the two are equal; else `imax l1 l2`.
    fn mk_imax(&mut self, t: &mut Terms, l1: Level, l2: Level) -> Level {
        if self.is_not_zero(t, l2) {
            return self.mk_max(t, l1, l2);
        }
        if is_zero(t, l2) {
            return l2;
        }
        let (b1, k1) = offset(t, l1);
        if is_zero(t, b1) && k1 <= 1 {
            return l2;
        }
        if crate::nested_key::same_level(&t.u.levels, l1, l2) {
            return l1;
        }
        t.level(Univ::IMax(l1, l2))
    }
}
/// `l` as stock's `to_offset`: its base below its outer successors, and their number.
fn offset(t: &Terms, mut l: Level) -> (Level, u32) {
    let mut k = 0;
    while let Univ::Succ(a) = t.u.levels[l as usize] {
        l = a;
        k += 1;
    }
    (l, k)
}
fn is_zero(t: &Terms, l: Level) -> bool {
    matches!(t.u.levels[l as usize], Univ::Zero)
}
/// Literal expansions mention global constants even when their syntax is a leaf: whether the name one of `literals`
/// spells is one of `names`, whatever a context resolves the spelling to.
fn literal_has_occ(env: &Environment, literals: &[&str], names: &[Name]) -> bool {
    for text in literals {
        if let Some(n) = env.name_map().get(*text) {
            if names.contains(n) {
                return true;
            }
        }
    }
    false
}
/// Whether one of `exprs` mentions one of `names` ([`has_occ`]).
fn has_occ_any(t: &Terms, env: &Environment, exprs: &[Expr], names: &[Name]) -> bool {
    if exprs.is_empty() {
        return false;
    }
    let mut todo = exprs.to_vec();
    let mut seen = FxHashSet::default();
    has_occ_walk(t, env, &mut todo, &mut seen, names)
}

fn has_occ(t: &Terms, env: &Environment, e: Expr, names: &[Name]) -> bool {
    let mut todo = vec![e];
    let mut seen = FxHashSet::default();
    has_occ_walk(t, env, &mut todo, &mut seen, names)
}

fn has_occ_walk(
    t: &Terms,
    env: &Environment,
    todo: &mut Vec<Expr>,
    seen: &mut FxHashSet<Expr>,
    names: &[Name],
) -> bool {
    let nat_lit = literal_has_occ(env, &NAT_LITERAL_NAMES, names);
    let str_lit = literal_has_occ(env, &STRING_LITERAL_NAMES, names);
    while let Some(e) = todo.pop() {
        if !seen.insert(e) {
            continue;
        }
        match t.view_node(e) {
            crate::term::NodeView::Const(n, _) | crate::term::NodeView::Proj(n, _, _)
                if names.contains(&n) =>
            {
                return true;
            }
            crate::term::NodeView::Nat if nat_lit => {
                return true;
            }
            crate::term::NodeView::Str if str_lit => {
                return true;
            }
            crate::term::NodeView::App(a, b)
            | crate::term::NodeView::Pi(a, b)
            | crate::term::NodeView::Lam(a, b) => {
                todo.push(a);
                todo.push(b);
            }
            crate::term::NodeView::Let(a, b, c) => {
                todo.push(a);
                todo.push(b);
                todo.push(c);
            }
            crate::term::NodeView::Proj(_, _, a) => todo.push(a),
            _ => {}
        }
    }
    false
}
/// Whether the sorts and constants of `e` mention only universe parameters `ps`.
pub(crate) fn params_within(t: &Terms, e: Expr, ps: &[Name]) -> bool {
    let mut todo = vec![e];
    let mut seen = FxHashSet::default();
    while let Some(e) = todo.pop() {
        if !t.polymorphic_at(e) || !seen.insert(e) {
            continue;
        }
        match t.view_node(e) {
            crate::term::NodeView::Sort(l) => {
                if !t.u.level_allowed(l, ps) {
                    return false;
                }
            }
            crate::term::NodeView::Const(_, empty) => {
                if !empty && t.with_const_universe_args(e, |us| us.iter().any(|&l| !t.u.level_allowed(l, ps))) {
                    return false;
                }
            }
            crate::term::NodeView::App(a, b)
            | crate::term::NodeView::Pi(a, b)
            | crate::term::NodeView::Lam(a, b) => {
                todo.push(a);
                todo.push(b);
            }
            crate::term::NodeView::Let(a, b, c) => {
                todo.push(a);
                todo.push(b);
                todo.push(c);
            }
            crate::term::NodeView::Proj(_, _, a) => todo.push(a),
            _ => {}
        }
    }
    true
}
/// Whether `a` and `b` are the same term, whatever their sharing. `seen`
/// holds pairs already found the same.
fn same_term(t: &Terms, a: Expr, b: Expr, seen: &mut FxHashSet<(Expr, Expr)>) -> bool {
    if a == b || seen.contains(&(a, b)) {
        return true;
    }
    let same = match (t.view_node(a), t.view_node(b)) {
        (crate::term::NodeView::App(x, y), crate::term::NodeView::App(u, v))
        | (crate::term::NodeView::Lam(x, y), crate::term::NodeView::Lam(u, v))
        | (crate::term::NodeView::Pi(x, y), crate::term::NodeView::Pi(u, v)) => {
            same_term(t, x, u, seen) && same_term(t, y, v, seen)
        }
        (crate::term::NodeView::Let(x, y, z), crate::term::NodeView::Let(u, v, w)) => {
            same_term(t, x, u, seen) && same_term(t, y, v, seen) && same_term(t, z, w, seen)
        }
        (crate::term::NodeView::Proj(n, i, x), crate::term::NodeView::Proj(m, j, y)) => {
            n == m && i == j && same_term(t, x, y, seen)
        }
        _ => t.nodes_equal(a, b),
    };
    if same {
        seen.insert((a, b));
    }
    same
}
/// Check that the inductives `names` occur in `e`, under `depth` binders,
/// only applied to their parameters as bound variables. `seen` holds the
/// subterms and depths already checked.
fn uniform(
    t: &Terms,
    env: &Environment,
    e: Expr,
    names: &[Name],
    levels: &[Level],
    np: usize,
    depth: u32,
    seen: &mut FxHashSet<(Expr, u32)>,
) -> Result<()> {
    if !seen.insert((e, depth)) {
        return Ok(());
    }
    let (f, args) = t.spine(e);
    if let crate::term::NodeView::Const(n, empty) = t.view_node(f)
        && names.contains(&n)
        && args.len() <= np
    {
        let levels_match = if empty {
            levels.is_empty()
        } else {
            t.with_const_universe_args(f, |us| us == levels)
        };
        if args.len() != np || !levels_match || depth < np as u32 {
            return Err(format!("invalid occurrence of datatype '{}' being declared: it must be applied to the parameters and universe levels of the mutual declaration", env.names()[n as usize]).into());
        }
        for (i, &a) in args.iter().enumerate() {
            if t.view_node(a) != crate::term::NodeView::Bound(depth - 1 - i as u32) {
                return Err(format!("invalid occurrence of datatype '{}' being declared: it must be applied to the parameters and universe levels of the mutual declaration", env.names()[n as usize]).into());
            }
        }
        return Ok(());
    }
    match t.view_node(e) {
        crate::term::NodeView::Nat if literal_has_occ(env, &NAT_LITERAL_NAMES, names) => {
            return Err("inductive occurrence in literal expansion".into());
        }
        crate::term::NodeView::Str if literal_has_occ(env, &STRING_LITERAL_NAMES, names) => {
            return Err("inductive occurrence in literal expansion".into());
        }
        crate::term::NodeView::Proj(n, _, _) if names.contains(&n) => {
            return Err("inductive occurrence in projection owner".into());
        }
        crate::term::NodeView::Pi(a, b) | crate::term::NodeView::Lam(a, b) => {
            uniform(t, env, a, names, levels, np, depth, seen)?;
            uniform(t, env, b, names, levels, np, depth + 1, seen)?;
        }
        crate::term::NodeView::App(a, b) => {
            uniform(t, env, a, names, levels, np, depth, seen)?;
            uniform(t, env, b, names, levels, np, depth, seen)?;
        }
        crate::term::NodeView::Let(a, b, c) => {
            uniform(t, env, a, names, levels, np, depth, seen)?;
            uniform(t, env, b, names, levels, np, depth, seen)?;
            uniform(t, env, c, names, levels, np, depth + 1, seen)?;
        }
        crate::term::NodeView::Proj(_, _, a) => uniform(t, env, a, names, levels, np, depth, seen)?,
        _ => {}
    }
    Ok(())
}
fn ind_app(
    ck: &mut Checker<'_>,
    e: Expr,
    inds: &[Ind],
    params: &[Expr],
    levels: &[Level],
) -> Option<(usize, Vec<Expr>)> {
    let (f, args) = ck.en.t.spine(e);
    let crate::term::NodeView::Const(n, empty) = ck.en.t.view_node(f) else {
        return None;
    };
    let i = inds.iter().position(|i| i.d.name == n)?;
    let levels_match = if empty {
        levels.is_empty()
    } else {
        ck.en.t.with_const_universe_args(f, |us| us == levels)
    };
    if !levels_match
        || args.len() != params.len() + inds[i].indices
        || args[..params.len()] != *params
    {
        return None;
    }
    let names = inds.iter().map(|i| i.d.name).collect::<Vec<_>>();
    if args[params.len()..]
        .iter()
        .any(|&e| has_occ(&ck.en.t, ck.en.env, e, &names))
    {
        return None;
    }
    Some((i, args[params.len()..].to_vec()))
}
/// Check that field type `e` mentions the block's types only strictly
/// positively, and none of the `earlier` recursive fields. A recursive field
/// gives the block application its Π telescope ends in, and the locals of that
/// telescope after the locals `xs` already opened. A field that is not clean
/// has its head exposed by source β, ζ and δ steps alone (`expose_head`) and is
/// tested again before every step, so no reduct read back from evaluation
/// decides positivity. A head that only an earlier recursor, a projection or a
/// quotient eliminator would expose is declined as unsupported.
fn positive(
    ck: &mut Checker<'_>,
    mut e: Expr,
    inds: &[Ind],
    params: &[Expr],
    levels: &[Level],
    earlier: &[Expr],
    mut xs: Vec<Expr>,
    argument: (Name, usize),
) -> Result<Option<(Expr, Vec<Expr>)>> {
    let names = inds.iter().map(|i| i.d.name).collect::<Vec<_>>();
    loop {
        let occurs = has_occ(&ck.en.t, ck.en.env, e, &names);
        if !occurs && independent(&ck.en.t, e, earlier).is_ok() {
            return Ok(None);
        }
        if let Some(contractum) = expose_head(ck, e) {
            ck.en.budget.beat()?;
            e = contractum;
            continue;
        }
        if let crate::term::NodeView::Pi(a, b) = ck.en.t.view_node(e) {
            if has_occ(&ck.en.t, ck.en.env, a, &names) {
                return Err(format!("arg #{} of '{}' has a non positive occurrence of the datatypes being declared",
                    argument.1 + 1, ck.en.env.names()[argument.0 as usize]).into());
            }
            independent(&ck.en.t, a, earlier)?;
            let a = unannotated(ck, a);
            let x = ck.checked_local(a, Some(e))?;
            xs.push(x);
            e = ck.en.t.subst(b, x);
            continue;
        }
        if ind_app(ck, e, inds, params, levels).is_some() {
            independent(&ck.en.t, e, earlier)?;
            return Ok(Some((e, xs)));
        }
        if computed_head(ck, e) {
            return Err(Error::Unsupported(format!(
                "arg #{} of '{}' needs a recursor, projection or quotient step to expose its head",
                argument.1 + 1, ck.en.env.names()[argument.0 as usize]).as_str().into()));
        }
        if !occurs {
            independent(&ck.en.t, e, earlier)?;
        }
        return Err(format!("arg #{} of '{}' contains a non valid occurrence of the datatypes being declared",
            argument.1 + 1, ck.en.env.names()[argument.0 as usize]).into());
    }
}
/// One source contraction at the head of `e`, its trailing arguments
/// reapplied: β of a head λ with its first argument, ζ of a head `let` with
/// its value, or δ of a head constant naming a safe definition with a body, at
/// the supplied levels. Nothing under a binder or inside an argument is
/// contracted. `None` for any other head.
fn expose_head(ck: &mut Checker<'_>, e: Expr) -> Option<Expr> {
    let t = &mut ck.en.t;
    let (f, args) = t.spine(e);
    let (head, rest) = match t.view_node(f) {
        crate::term::NodeView::Lam(_, body) => {
            let (&arg, rest) = args.split_first()?;
            (t.subst(body, arg), rest)
        }
        crate::term::NodeView::Let(_, value, body) => (t.subst(body, value), &args[..]),
        crate::term::NodeView::Const(n, empty) => {
            if ck.en.context.is_opaque_def(n) {
                return None;
            }
            let d = ck.en.env.decls().get(&n)?;
            let Kind::Definition { value, .. } = d.kind else {
                return None;
            };
            let us = if empty {
                smallvec::SmallVec::new()
            } else {
                t.const_universe_args(f)
            };
            if d.unsafe_ || d.partial || d.params.len() != us.len() {
                return None;
            }
            (t.instantiate_levels(value, &d.params, &us), &args[..])
        }
        _ => return None,
    };
    Some(t.apps(head, rest))
}
/// Whether the head of `e` is an earlier recursor, a projection or a quotient
/// eliminator, which a field's head exposure does not compute.
fn computed_head(ck: &Checker<'_>, e: Expr) -> bool {
    let t = &ck.en.t;
    let (f, _) = t.spine(e);
    match t.view_node(f) {
        crate::term::NodeView::Proj(..) => true,
        crate::term::NodeView::Const(n, _) => ck.en.env.decls().get(&n).is_some_and(|d| match &d.kind {
            Kind::Recursor { .. } => true,
            Kind::Quot(k) => matches!(k.as_str(), "lift" | "ind"),
            _ => false,
        }),
        _ => false,
    }
}
/// Classify an unsafe constructor field by the result of its reduced telescope.
fn recursive_argument(
    ck: &mut Checker<'_>,
    mut e: Expr,
    inds: &[Ind],
    params: &[Expr],
    levels: &[Level],
) -> Result<Option<(Expr, Vec<Expr>)>> {
    let mut xs = Vec::new();
    loop {
        e = ck.whnf(e)?;
        let crate::term::NodeView::Pi(a, b) = ck.en.t.view_node(e) else {
            return Ok(ind_app(ck, e, inds, params, levels).map(|_| (e, xs)));
        };
        let a = unannotated(ck, a);
        let x = ck.checked_local(a, Some(e))?;
        xs.push(x);
        e = ck.en.t.subst(b, x);
    }
}
/// The type annotation gadgets that have Lean's canonical definitions:
/// `outParam` and `semiOutParam` are `fun (α : Sort u) => α`, `optParam` and
/// `autoParam` are `fun (α : Sort u) _ => α`.
#[derive(Clone, Copy)]
pub(crate) struct Gadgets {
    unary: [Option<Name>; 2],
    binary: [Option<Name>; 2],
}
impl Gadgets {
    fn find(t: &Terms, env: &Environment, context: &crate::synthetic::Context) -> Self {
        let canonical = |name: &str, binary: bool| {
            let n = crate::synthetic::resolve(env, context, name)?;
            if context.is_opaque_def(n) {
                return None;
            }
            let d = env.decls().get(&n)?;
            let Kind::Definition { value, .. } = d.kind else {
                return None;
            };
            if d.unsafe_ || d.partial || d.params.len() != 1 {
                return None;
            }
            let crate::term::NodeView::Lam(sort, mut body) = t.view_node(value) else {
                return None;
            };
            let crate::term::NodeView::Sort(l) = t.view_node(sort) else {
                return None;
            };
            if !matches!(t.u.levels[l as usize], Univ::Param(p) if p == d.params[0]) {
                return None;
            }
            if binary {
                let crate::term::NodeView::Lam(_, b) = t.view_node(body) else {
                    return None;
                };
                body = b;
            }
            let first = u32::from(binary);
            matches!(t.view_node(body), crate::term::NodeView::Bound(i) if i == first).then_some(n)
        };
        Self {
            unary: [canonical("outParam", false), canonical("semiOutParam", false)],
            binary: [canonical("optParam", true), canonical("autoParam", true)],
        }
    }
}
/// Binder type `ty` without its outer type annotations: `outParam α` and
/// `semiOutParam α` read as `α`, `optParam α d` and `autoParam α t` as `α`.
/// Lean's inductive checker types every binder it opens this way
/// (`consume_type_annotations`), so the recursors generated here are Lean's.
/// Only gadgets with their canonical definitions are dropped, so the plain
/// type is the annotated one by δβ.
fn unannotated(ck: &mut Checker<'_>, ty: Expr) -> Expr {
    let gadgets = match ck.gadgets {
        Some(g) => g,
        None => {
            let g = Gadgets::find(&ck.en.t, ck.en.env, ck.en.context);
            ck.gadgets = Some(g);
            g
        }
    };
    let t = &ck.en.t;
    let mut e = ty;
    while let crate::term::NodeView::App(f, a) = t.view_node(e) {
        e = match t.view_node(f) {
            crate::term::NodeView::Const(n, _) if gadgets.unary.contains(&Some(n)) => a,
            crate::term::NodeView::App(g, b) => match t.view_node(g) {
                crate::term::NodeView::Const(n, _) if gadgets.binary.contains(&Some(n)) => b,
                _ => break,
            },
            _ => break,
        };
    }
    e
}
/// Reject `e` if it mentions one of the locals `fields`.
fn independent(t: &Terms, e: Expr, fields: &[Expr]) -> Result<()> {
    let indices = fields
        .iter()
        .map(|&x| match t.view_node(x) {
            crate::term::NodeView::Free(i) => i,
            _ => unreachable!(),
        })
        .collect::<Vec<_>>();
    let Some(&first) = indices.iter().min() else {
        return Ok(());
    };
    let mut todo = vec![e];
    let mut seen = FxHashSet::default();
    while let Some(e) = todo.pop() {
        // `free` is one more than the greatest local `e` mentions.
        if t.free_at(e) <= first || !seen.insert(e) {
            continue;
        }
        match t.view_node(e) {
            crate::term::NodeView::Free(i) if indices.contains(&i) => {
                return Err("constructor field depends on an earlier recursive field".into());
            }
            crate::term::NodeView::App(a, b)
            | crate::term::NodeView::Pi(a, b)
            | crate::term::NodeView::Lam(a, b) => {
                todo.push(a);
                todo.push(b);
            }
            crate::term::NodeView::Let(a, b, c) => {
                todo.push(a);
                todo.push(b);
                todo.push(c);
            }
            crate::term::NodeView::Proj(_, _, a) => todo.push(a),
            _ => {}
        }
    }
    Ok(())
}
fn ctor_fields(ck: &mut Checker<'_>, c: &Ctor, params: &[Expr]) -> Result<(Vec<Expr>, Expr)> {
    let (ps, ty) = ck.telescope(c.d.ty, |_, i, _, _| Ok(params.get(i).copied()))?;
    if ps.len() < params.len() {
        return Err("constructor has fewer parameters than its inductive".into());
    }
    ck.telescope(ty, |ck, _, a, binder| {
        let a = unannotated(ck, a);
        Ok(Some(ck.checked_local(a, Some(binder))?))
    })
}
pub(crate) fn add(input: &mut Input, v: Value<'_>) -> Result<()> {
    exactly(v, &["types", "ctors", "recs"])?;
    let inds = read_inds(input, v.field("types")?)?;
    let header = block_header(input, &inds)?;
    let ctors = read_ctors(input, v.field("ctors")?)?;
    let ctors = ordered_ctors(&inds, ctors)?;
    let recs = read_recs(input, v.field("recs")?)?;
    check_block(input, inds, ctors, header, BlockRecords::Export(recs))
}
struct BlockHeader {
    names: Vec<Name>,
    np: usize,
    ps: Vec<Name>,
    levels: Vec<Level>,
}
/// Typed blocks compute metadata and recursors; exports must agree with both.
enum BlockRecords {
    Generated,
    Export(Vec<Rec>),
}
fn block_header(input: &mut Input, inds: &[Ind]) -> Result<BlockHeader> {
    if inds.is_empty() {
        return Err("invalid empty (mutual) inductive datatype declaration, it must contain at least one inductive type.".into());
    }
    let names = inds.iter().map(|i| i.d.name).collect();
    let np = inds[0].params;
    let ps = inds[0].d.params.clone();
    let levels = input.t.param_levels(&ps);
    Ok(BlockHeader {
        names,
        np,
        ps,
        levels,
    })
}
fn ordered_ctors(inds: &[Ind], mut ctors: Vec<Ctor>) -> Result<Vec<Ctor>> {
    // The type records fix constructor order, independently of record order.
    let order = ctor_order(inds);
    if order.len() != ctors.len() || !all_ordered(&order, &ctors) {
        return Err("constructor list or recursion metadata mismatch".into());
    }
    ctors.sort_by_key(|c| ctor_position(&order, c));
    Ok(ctors)
}
pub(crate) fn add_typed(
    input: &mut Input,
    block: crate::declaration::InductiveBlock,
) -> Result<()> {
    let names = block
        .types
        .iter()
        .map(|i| i.signature.name)
        .collect::<Vec<_>>();
    let mut inds = Vec::new();
    let mut ctors = Vec::new();
    for i in block.types {
        let name = i.signature.name;
        let ctor_names = i.constructors.iter().map(|c| c.signature.name).collect();
        inds.push(Ind {
            d: i.signature
                .into_decl(input, Kind::Axiom, i.unsafe_, false)?,
            params: block.params as usize,
            indices: i.indices as usize,
            ctors: ctor_names,
            nested: 0,
            recursive: false,
            reflexive: false,
            all: names.clone(),
        });
        for (index, c) in i.constructors.into_iter().enumerate() {
            let index = u32::try_from(index).map_err(|_| "too many constructors")?;
            ctors.push(Ctor {
                d: c.signature
                    .into_decl(input, Kind::Axiom, c.unsafe_, false)?,
                induct: name,
                index: index as usize,
                params: block.params as usize,
                fields: c.fields as usize,
            });
        }
    }
    let header = block_header(input, &inds)?;
    let ctors = ordered_ctors(&inds, ctors)?;
    check_block(input, inds, ctors, header, BlockRecords::Generated)
}
fn check_block(
    input: &mut Input,
    inds: Vec<Ind>,
    ctors: Vec<Ctor>,
    header: BlockHeader,
    recursors: BlockRecords,
) -> Result<()> {
    let config = crate::limits::Limits::declaring().config;
    let mut checks = input.take_package_store();
    let result = check_block_with_store(input, config, &mut checks, inds, ctors, header, recursors);
    input.return_package_verdicts(checks);
    result
}
fn check_block_with_store(
    input: &mut Input,
    config: crate::limits::Config,
    checks: &mut Store,
    inds: Vec<Ind>,
    ctors: Vec<Ctor>,
    header: BlockHeader,
    recursors: BlockRecords,
) -> Result<()> {
    let BlockHeader {
        names,
        np,
        ps,
        levels,
    } = header;
    check_block_closed(input, &inds, &ctors, &recursors)?;
    check_block_literals(input, &inds, &ctors, &recursors)?;
    let mut used = match &recursors {
        BlockRecords::Generated => reserve_names(input, &inds, &ctors, &[])?,
        BlockRecords::Export(recs) => reserve_names(input, &inds, &ctors, recs)?,
    };
    let unsafe_ = inds[0].d.unsafe_;
    check_ind_metadata(&inds, np, &ps, &names, unsafe_)?;
    check_ctor_params(input, &ctors, &ps, np, &names, &levels, unsafe_)?;
    reject_block_nested_names(input, &inds, &ctors)?;
    let recnames = reserved_recursor_names(input, &names);
    check_recursor_names(input, &recnames, &names, &ctors)?;
    let (generated, recursive, reflexive, nested, result, index_levels) =
        generate_nested(input, config, checks, &inds, &ctors, &recnames, &recursors)?;
    match recursors {
        BlockRecords::Export(recs) => {
            if inds.iter().any(|i| i.recursive != recursive || i.reflexive != reflexive) {
                return Err(package_error(input, &inds, &ctors, &generated, "recursion metadata mismatch".into()));
            }
            verify_recs(input, &recs, &generated, &names)
                .map_err(|error| package_error(input, &inds, &ctors, &generated, error))?;
        }
        BlockRecords::Generated => {
            for d in &generated {
                used.insert(d.name);
            }
        }
    }
    install_inductive_metadata(input, &inds, recursive, reflexive, nested, result, &index_levels);
    validate_all(input, used)
        .map_err(|error| package_error(input, &inds, &ctors, &generated, error))
}
/// The block's submitted types and recursor rules are closed.
fn check_block_closed(input: &Input, inds: &[Ind], ctors: &[Ctor], recursors: &BlockRecords) -> Result<()> {
    for d in inds.iter().map(|i| &i.d).chain(ctors.iter().map(|c| &c.d)) {
        input.check_closed(d.name, d.ty)?;
    }
    if let BlockRecords::Export(recs) = recursors {
        for r in recs {
            input.check_closed(r.d.name, r.d.ty)?;
            if let Kind::Recursor { rules, .. } = &r.d.kind {
                for rule in rules {
                    input.check_closed(r.d.name, rule.rhs)?;
                }
            }
        }
    }
    Ok(())
}

fn check_block_literals(input: &mut Input, inds: &[Ind], ctors: &[Ctor], recursors: &BlockRecords) -> Result<()> {
    for d in inds.iter().map(|i| &i.d).chain(ctors.iter().map(|c| &c.d)) {
        input.check_string_literals(d.ty)?;
    }
    if let BlockRecords::Export(recs) = recursors {
        for r in recs {
            input.check_string_literals(r.d.ty)?;
            if let Kind::Recursor { rules, .. } = &r.d.kind {
                for rule in rules {
                    input.check_string_literals(rule.rhs)?;
                }
            }
        }
    }
    Ok(())
}

fn read_inds(input: &mut Input, types: Value<'_>) -> Result<Vec<Ind>> {
    let mut inds = Vec::new();
    for i in types.elements()? {
        exactly(
            i,
            &[
                "name",
                "levelParams",
                "type",
                "numParams",
                "numIndices",
                "all",
                "ctors",
                "numNested",
                "isRec",
                "isUnsafe",
                "isReflexive",
            ],
        )?;
        let d = input.base_decl(i, Kind::Axiom)?;
        inds.push(Ind {
            d,
            params: uint(i, "numParams")?,
            indices: uint(i, "numIndices")?,
            ctors: input.constant_names(i.field("ctors")?)?,
            nested: uint(i, "numNested")?,
            recursive: flag(i, "isRec")?,
            reflexive: flag(i, "isReflexive")?,
            all: input.constant_names(i.field("all")?)?,
        });
    }
    Ok(inds)
}
fn read_ctors(input: &mut Input, records: Value<'_>) -> Result<Vec<Ctor>> {
    let mut ctors = Vec::new();
    for c in records.elements()? {
        exactly(
            c,
            &[
                "name",
                "levelParams",
                "type",
                "induct",
                "cidx",
                "numParams",
                "numFields",
                "isUnsafe",
            ],
        )?;
        ctors.push(Ctor {
            d: input.base_decl(c, Kind::Axiom)?,
            induct: input.constant_name(c.field("induct")?)?,
            index: uint(c, "cidx")?,
            params: uint(c, "numParams")?,
            fields: uint(c, "numFields")?,
        });
    }
    Ok(ctors)
}
fn read_recs(input: &mut Input, records: Value<'_>) -> Result<Vec<Rec>> {
    let mut recs = Vec::new();
    for r in records.elements()? {
        recs.push(read_rec(input, r)?);
    }
    Ok(recs)
}
/// The block's constructor names, in the order of the type records' `ctors` lists.
fn ctor_order(inds: &[Ind]) -> Vec<Name> {
    let mut order = Vec::new();
    for i in inds {
        order.extend_from_slice(&i.ctors);
    }
    order
}
fn ctor_position(order: &[Name], c: &Ctor) -> Option<usize> {
    order.iter().position(|&n| n == c.d.name)
}
/// Whether every constructor record is in `order`.
fn all_ordered(order: &[Name], ctors: &[Ctor]) -> bool {
    for c in ctors {
        if ctor_position(order, c).is_none() {
            return false;
        }
    }
    true
}
/// The names the block declares, which must be distinct and new.
fn reserve_names(
    input: &Input,
    inds: &[Ind],
    ctors: &[Ctor],
    recs: &[Rec],
) -> Result<FxHashSet<Name>> {
    let mut used = FxHashSet::default();
    for n in inds
        .iter()
        .map(|i| i.d.name)
        .chain(ctors.iter().map(|i| i.d.name))
        .chain(recs.iter().map(|i| i.d.name))
    {
        if input.env.taken(n) || !used.insert(n) {
            if !input.env.taken(n) && !inds.iter().any(|i| i.d.name == n)
                && ctors.iter().filter(|c| c.d.name == n).count() > 1 {
                return Err(format!("duplicate constructor name '{}'", input.env.names()[n as usize]).into());
            }
            return Err(Error::structured(crate::error::KernelException::AlreadyDeclared { name: n }, "inductive declaration name collision"));
        }
    }
    Ok(used)
}
fn check_ind_metadata(inds: &[Ind], np: usize, ps: &[Name], names: &[Name], unsafe_: bool) -> Result<()> {
    for i in inds {
        if i.d.unsafe_ != unsafe_ {
            return Err("inconsistent inductive block safety".into());
        }
        if i.params != np || i.d.params != ps || i.all != names {
            return Err("inconsistent mutual inductive metadata".into());
        }
    }
    Ok(())
}
fn check_ctor_params(
    input: &Input,
    ctors: &[Ctor],
    ps: &[Name],
    np: usize,
    names: &[Name],
    levels: &[Level],
    unsafe_: bool,
) -> Result<()> {
    let mut seen = FxHashSet::default();
    for c in ctors {
        if c.d.unsafe_ != unsafe_ {
            return Err("inconsistent inductive block safety".into());
        }
        if c.d.params != ps || c.params != np {
            return Err("inconsistent constructor parameters".into());
        }
        uniform(&input.t, &input.env, c.d.ty, names, levels, np, 0, &mut seen)?;
    }
    Ok(())
}
fn reject_block_nested_names(input: &Input, inds: &[Ind], ctors: &[Ctor]) -> Result<()> {
    let mut seen = FxHashSet::default();
    let mut todo = Vec::new();
    for d in inds
        .iter()
        .map(|i| &i.d)
        .chain(ctors.iter().map(|c| &c.d))
    {
        if input.env.has_root(d.name, "_nested") {
            return Err(format!("invalid declaration '{}', it uses the reserved prefix '_nested'", input.env.names()[d.name as usize]).into());
        }
        input.reject_copy_name(d.name)?;
        reject_nested_names(input, d.name, d.ty, &mut seen, &mut todo)?;
    }
    Ok(())
}
/// The reserved recursor name of each of the block's types.
fn reserved_recursor_names(input: &mut Input, names: &[Name]) -> Vec<Name> {
    let mut recnames = Vec::with_capacity(names.len());
    for &n in names {
        recnames.push(input.env.str_name(n, "rec"));
    }
    recnames
}
fn check_recursor_names(
    input: &Input,
    recnames: &[Name],
    names: &[Name],
    ctors: &[Ctor],
) -> Result<()> {
    for &rn in recnames {
        if input.env.taken(rn)
            || names.contains(&rn)
            || ctors.iter().any(|c| c.d.name == rn)
        {
            return Err(Error::structured(crate::error::KernelException::AlreadyDeclared { name: rn }, "reserved recursor name collision"));
        }
    }
    Ok(())
}
/// Validate the block's declarations against the builtins they define.
fn validate_all(input: &mut Input, used: FxHashSet<Name>) -> Result<()> {
    for name in used {
        let declaration = input.env.decls().get(&name)
            .ok_or_else(|| format!("unknown constant {}", input.env.names()[name as usize]))?
            .clone();
        // Resolve syntax in the restored package, after nested auxiliaries
        // have been rolled back and supplied recursors have been installed.
        input.check_dependencies(declaration.ty)?;
        if let Kind::Recursor { rules, .. } = &declaration.kind {
            for rule in rules {
                input.check_dependencies(rule.rhs)?;
            }
        }
        let context = input.context();
        crate::builtins::validate(&mut input.t, &input.env, &context, &declaration)?;
    }
    Ok(())
}
fn read_rec(input: &mut Input, r: Value<'_>) -> Result<Rec> {
    exactly(
        r,
        &[
            "name",
            "levelParams",
            "type",
            "all",
            "numParams",
            "numIndices",
            "numMotives",
            "numMinors",
            "rules",
            "k",
            "isUnsafe",
        ],
    )?;
    let mut rules = Vec::new();
    for rule in r.field("rules")?.elements()? {
        exactly(rule, &["ctor", "nfields", "rhs"])?;
        rules.push(Rule {
            ctor: input.constant_name(rule.field("ctor")?)?,
            nfields: uint(rule, "nfields")?,
            rhs: input.expr(rule.field("rhs")?)?,
        });
    }
    let kind = Kind::Recursor {
        params: uint(r, "numParams")?,
        indices: uint(r, "numIndices")?,
        motives: uint(r, "numMotives")?,
        minors: uint(r, "numMinors")?,
        rules,
        k: flag(r, "k")?,
        induct: 0,
    };
    Ok(Rec {
        d: input.base_decl(r, kind)?,
        all: input.constant_names(r.field("all")?)?,
    })
}
/// Reject references to the reserved names of nested auxiliaries in `e`.
fn reject_nested_names(
    input: &Input,
    name: Name,
    e: Expr,
    seen: &mut FxHashSet<Expr>,
    todo: &mut Vec<Expr>,
) -> Result<()> {
    todo.clear();
    todo.push(e);
    while let Some(e) = todo.pop() {
        if !seen.insert(e) {
            continue;
        }
        match input.t.view_node(e) {
            crate::term::NodeView::Const(n, _) | crate::term::NodeView::Proj(n, _, _)
                if input.env.has_root(n, "_nested") =>
            {
                return Err(format!("invalid declaration '{}', it uses the reserved prefix '_nested'", input.env.names()[name as usize]).into());
            }
            crate::term::NodeView::App(a, b)
            | crate::term::NodeView::Pi(a, b)
            | crate::term::NodeView::Lam(a, b) => {
                todo.push(a);
                todo.push(b);
            }
            crate::term::NodeView::Let(a, b, c) => {
                todo.push(a);
                todo.push(b);
                todo.push(c);
            }
            crate::term::NodeView::Proj(_, _, a) => todo.push(a),
            _ => {}
        }
    }
    Ok(())
}
/// Identify constructor fields from their source telescope before diagnostic
/// binders are mapped back from nested auxiliary syntax.
#[cold]
fn constructor_field_origins(t: &Terms, c: &Ctor, error: &mut Error) {
    let Some(context) = error.local_context_mut() else { return; };
    let mut origins = FxHashMap::default();
    let mut ty = c.d.ty;
    let mut position = 0u32;
    while let crate::term::NodeView::Pi(_, body) = t.view_node(ty) {
        if position as usize >= c.params {
            origins.insert(ty, (c.d.name, position));
        }
        ty = body;
        position += 1;
    }
    let mut index = 0;
    while index < context.locals.len() {
        if context.locals[index].binder_origin.is_none() {
            if let Some(binder) = context.locals[index].binder {
                context.locals[index].binder_origin = origins.get(&binder).copied();
            }
        }
        index += 1;
    }
    let mut index = 0;
    while index < context.bound.len() {
        if context.bound[index].binder_origin.is_none() {
            if let Some(binder) = context.bound[index].binder {
                context.bound[index].binder_origin = origins.get(&binder).copied();
            }
        }
        index += 1;
    }
}

/// Retain exactly the declarations installed at a failed generation checkpoint.
#[cold]
fn generation_error(input: &Input, inds: &[Ind], ctors: &[Ctor], recnames: &[Name], mut error: Error) -> Error {
    for c in ctors { constructor_field_origins(&input.t, c, &mut error); }
    let mut constants = Vec::new();
    for i in inds {
        if let Some(d) = input.env.decls().get(&i.d.name) {
            constants.push(crate::declaration::Signature { name: d.name, params: d.params.clone(), ty: d.ty });
        }
    }
    for c in ctors {
        if let Some(d) = input.env.decls().get(&c.d.name) {
            constants.push(crate::declaration::Signature { name: d.name, params: d.params.clone(), ty: d.ty });
        }
    }
    for name in recnames {
        if let Some(d) = input.env.decls().get(name) {
            constants.push(crate::declaration::Signature { name: d.name, params: d.params.clone(), ty: d.ty });
        }
    }
    error.with_provisional_constants(constants, &input.t, &input.env)
}

#[cold]
fn package_error(input: &Input, inds: &[Ind], ctors: &[Ctor], generated: &[Decl], error: Error) -> Error {
    let recnames = generated.iter().map(|d| d.name).collect::<Vec<_>>();
    generation_error(input, inds, ctors, &recnames, error)
}

fn generate(
    input: &mut Input,
    config: crate::limits::Config,
    checks: &mut Store,
    inds: &[Ind],
    ctors: &[Ctor],
    recnames: &[Name],
) -> Result<(Vec<Decl>, bool, bool, Level, Vec<Level>)> {
    generate_inner(input, config, checks, inds, ctors, recnames)
        .map_err(|error| generation_error(input, inds, ctors, recnames, error))
}

/// `check_type_formers`, then `check_ctor_param_domains` over the parameters it binds.
fn check_formers_and_domains(
    ck: &mut Checker<'_>,
    inds: &[Ind],
    ctors: &[Ctor],
    np: usize,
    params: &mut Vec<Expr>,
) -> Result<(Level, Vec<Level>)> {
    let formed = check_type_formers(ck, inds, np, params)?;
    check_ctor_param_domains(ck, ctors, params, np)?;
    Ok(formed)
}

fn generate_inner(
    input: &mut Input,
    config: crate::limits::Config,
    checks: &mut Store,
    inds: &[Ind],
    ctors: &[Ctor],
    recnames: &[Name],
) -> Result<(Vec<Decl>, bool, bool, Level, Vec<Level>)> {
    let names = inds.iter().map(|i| i.d.name).collect::<Vec<_>>();
    let np = inds[0].params;
    let ps = inds[0].d.params.clone();
    let levels = input.t.param_levels(&ps);
    let unsafe_ = inds[0].d.unsafe_;
    // Type formers are checked before putting any member of the group in scope.
    let context = input.context();
    let store = input.stage_store(checks, &context);
    let mut ck = Checker::with_safety(
        config,
        std::mem::take(&mut input.t),
        &input.env,
        &context,
        store,
        ps.clone(),
        unsafe_,
    );
    let mut params = Vec::new();
    let result = check_formers_and_domains(&mut ck, inds, ctors, np, &mut params);
    let saved_locals = ck.en.locals().to_vec();
    let saved_binders = ck.en.local_binders.clone();
    (input.t, *checks) = ck.into_parts();
    let (result, index_levels) = result?;
    let recursive = has_recursive_ctor(&input.t, &input.env, ctors, &names);
    declare_checked_inductives(input, inds, ctors, &names, recursive, result, &index_levels)?;
    let context = input.context();
    let store = input.stage_store(checks, &context);
    let mut ck = Checker::continuing(
        config,
        std::mem::take(&mut input.t),
        &input.env,
        &context,
        store,
        ps.clone(),
        unsafe_,
        saved_locals,
        saved_binders,
    );
    let checked = check_ctors(&mut ck, ctors, inds, &params, &levels, result, &names, Fields::Positive);
    let saved_locals = ck.en.locals().to_vec();
    let saved_binders = ck.en.local_binders.clone();
    (input.t, *checks) = ck.into_parts();
    let (reflexive, shapes) = checked?;
    let context = input.context();
    let store = input.stage_store(checks, &context);
    let mut ck = Checker::continuing(
        config,
        std::mem::take(&mut input.t),
        &input.env,
        &context,
        store,
        ps.clone(),
        unsafe_,
        saved_locals,
        saved_binders,
    );
    let only_prop = eliminates_only_into_prop(&mut ck, inds, ctors, &params, result);
    let k =
        inds.len() == 1 && ck.en.t.level_eq(result, 0) && ctors.len() == 1 && ctors[0].fields == 0;
    (input.t, *checks) = ck.into_parts();
    let only_prop = only_prop?;
    declare_constructors(input, ctors, np)?;
    let mut recps = ps.clone();
    let elim = if only_prop {
        0
    } else {
        let n = fresh_universe(&mut input.env, &ps);
        recps.insert(0, n);
        input.t.level(Univ::Param(n))
    };
    let context = input.context();
    let store = input.stage_store(checks, &context);
    let mut ck = Checker::with_safety(
        config,
        std::mem::take(&mut input.t),
        &input.env,
        &context,
        store,
        recps.clone(),
        unsafe_,
    );
    let generated =
        recursor_declarations(&mut ck, inds, ctors, &shapes, recnames, &recps, &levels, k, elim);
    (input.t, *checks) = ck.into_parts();
    let generated = generated?;
    let known = input.context().known();
    dependencies::check(input, known, inds, ctors, &generated)?;
    declare(input, &without_rules(&generated))?;
    check_computation_rules(input, config, checks, &generated)?;
    install_rules(input, checks, &generated);
    Ok((generated, recursive, reflexive, result, index_levels))
}
/// Whether the block's recursor eliminates only into `Prop`, given the
/// universe `result` of its type formers.
fn eliminates_only_into_prop(
    ck: &mut Checker<'_>,
    inds: &[Ind],
    ctors: &[Ctor],
    params: &[Expr],
    result: Level,
) -> Result<bool> {
    let mut only_prop = !ck.en.t.positive(result);
    if only_prop && inds.len() == 1 {
        only_prop = ctors.len() > 1;
        if ctors.len() == 1 {
            only_prop = has_unfixed_data_field(ck, &ctors[0], params)?;
        }
    }
    Ok(only_prop)
}
/// The recursors of the block, under universe parameters `recps` (whose first
/// is the elimination universe `elim` unless the block eliminates only into
/// `Prop`), in a fresh local context.
#[allow(clippy::too_many_arguments)]
fn recursor_declarations(
    ck: &mut Checker<'_>,
    inds: &[Ind],
    ctors: &[Ctor],
    shapes: &[FieldShapes],
    recnames: &[Name],
    recps: &[Name],
    levels: &[Level],
    k: bool,
    elim: Level,
) -> Result<Vec<Decl>> {
    let reclevels = ck.en.t.param_levels(recps);
    // Recreate the global parameters in this fresh local context.
    let params = binder_locals(ck, inds[0].d.ty, inds[0].params)?;
    let infos = motive_infos(ck, inds, &params, levels, elim)?;
    let motives = infos.iter().map(|info| info.motive).collect::<Vec<_>>();
    let (minors, ctor_args) = minor_premises(ck, ctors, shapes, inds, &params, levels, &motives)?;
    let recursors = Recursors {
        names: recnames,
        universes: recps,
        levels: &reclevels,
        k,
        params: &params,
        motives: &motives,
        minors: &minors,
    };
    Ok(recursors.declarations(ck, inds, &infos, ctors, &ctor_args))
}
/// Check the block's type formers, introducing its parameters into `params`.
/// Returns their common result universe.
/// Type each constructor's parameter domains and compare them with the formers' shared parameters in the
/// predecessor environment, before the block's families exist: a domain that mentions one, even where no reduction
/// needs it, is not a type there. The constructor's own check (`check_ctor`) types it as a whole later.
fn check_ctor_param_domains(ck: &mut Checker<'_>, ctors: &[Ctor], params: &[Expr], np: usize) -> Result<()> {
    for c in ctors {
        ck.telescope(c.d.ty, |ck, count, a, _| {
            if count == np {
                return Ok(None);
            }
            let p = params[count];
            let pt = ck.annotation(p);
            if a != pt {
                ck.infer_sort(a, true)?;
            }
            if !ck.defeq(a, pt)? {
                return Err(format!("arg #{} of '{}' does not match inductive datatypes parameters'",
                    count + 1, ck.en.env.names()[c.d.name as usize]).into());
            }
            Ok(Some(p))
        })?;
    }
    Ok(())
}
fn check_type_formers(
    ck: &mut Checker<'_>,
    inds: &[Ind],
    np: usize,
    params: &mut Vec<Expr>,
) -> Result<(Level, Vec<Level>)> {
    let mut result = 0;
    let mut index_levels = Vec::with_capacity(inds.len());
    for (idx, i) in inds.iter().enumerate() {
        ck.infer_sort(i.d.ty, true)?;
        let (count, ty, index_level) = type_former_telescope(ck, i.d.ty, np, idx == 0, params)?;
        index_levels.push(index_level);
        if count < np {
            return Err("number of parameters mismatch in inductive datatype declaration".into());
        }
        if count - np != i.indices {
            return Err("inductive arity metadata mismatch".into());
        }
        let l = ck.ensure_sort(ty)?;
        if idx == 0 {
            result = l;
        } else if !ck.en.t.level_eq(l, result) {
            return Err("mutually inductive types must live in the same universe".into());
        }
    }
    Ok((result, index_levels))
}
/// Whether a binder of a constructor's type mentions the block's types.
fn has_recursive_ctor(t: &Terms, env: &Environment, ctors: &[Ctor], names: &[Name]) -> bool {
    let mut todo = Vec::new();
    for c in ctors {
        let mut ty = c.d.ty;
        while let crate::term::NodeView::Pi(a, b) = t.view_node(ty) {
            todo.push(a);
            ty = b;
        }
    }
    if todo.is_empty() {
        return false;
    }
    let mut seen = FxHashSet::default();
    has_occ_walk(t, env, &mut todo, &mut seen, names)
}
/// Declare the block's inductive types, after checking each one's
/// constructor list against the constructor records.
fn declare_checked_inductives(
    input: &mut Input,
    inds: &[Ind],
    ctors: &[Ctor],
    names: &[Name],
    recursive: bool,
    result: Level,
    index_levels: &[Level],
) -> Result<()> {
    if input.t.u.levels.try_get(result as usize).is_none() {
        return Err("missing inductive result universe".into());
    }
    for (i, &index) in inds.iter().zip(index_levels) {
        if ctors_of(ctors, i.d.name) != i.ctors {
            return Err("constructor list or recursion metadata mismatch".into());
        }
        let mut d = i.d.clone();
        d.identity = Some(std::sync::Arc::new(Identity::Inductive {
            params: i.params, indices: i.indices, ctors: i.ctors.clone(), all: i.all.clone(),
            nested: i.nested, recursive: i.recursive, reflexive: i.reflexive, unsafe_: i.d.unsafe_,
        }));
        d.kind = Kind::Inductive {
            params: inds[0].params,
            indices: i.indices,
            ctors: i.ctors.clone(),
            recursive,
            reflexive: i.reflexive,
            nested: i.nested,
            all: names.to_vec(),
            result,
            index,
        };
        input.insert_decl(d)?;
    }
    Ok(())
}
/// The names of the constructors of `induct`, in order.
fn ctors_of(ctors: &[Ctor], induct: Name) -> Vec<Name> {
    let mut names = Vec::new();
    for c in ctors {
        if c.induct == induct {
            names.push(c.d.name);
        }
    }
    names
}
/// Check the constructors' types. Returns whether one is reflexive.
/// For each field of a constructor, whether it is recursive and if so its
/// reduced type: the Π telescope over the parameters, the earlier fields and
/// the field's own arguments, ending in the application of a block type.
/// Each field's shape when it is recursive: its reduced type closed over
/// the parameters and earlier fields, and the number of its own arguments.
type FieldShapes = Vec<Option<(Expr, usize)>>;
/// Whether a constructor check reads its fields' positivity. The restored
/// constructors of a nested block are checked without it: they hold nested
/// occurrences, and the expanded block's check established positivity.
#[derive(Clone, Copy)]
enum Fields {
    Positive,
    Restored,
}
/// Check the constructors' types. Returns whether one is reflexive, and each
/// constructor's field shapes.
#[allow(clippy::too_many_arguments)]
fn check_ctors(
    ck: &mut Checker<'_>,
    ctors: &[Ctor],
    inds: &[Ind],
    params: &[Expr],
    levels: &[Level],
    result: Level,
    names: &[Name],
    fields: Fields,
) -> Result<(bool, Vec<FieldShapes>)> {
    let mut reflexive = false;
    let mut shapes = Vec::new();
    for c in ctors {
        let (r, s) = match check_ctor(ck, c, inds, params, levels, result, names, fields) {
            Ok(checked) => checked,
            Err(mut error) => {
                constructor_field_origins(&ck.en.t, c, &mut error);
                return Err(error);
            }
        };
        if r {
            reflexive = true;
        }
        shapes.push(s);
    }
    Ok((reflexive, shapes))
}
/// Check a constructor's type. Returns whether it is reflexive: whether a
/// field is a function into one of the block's types; and its field shapes,
/// none when `fields` is `Restored`.
#[allow(clippy::too_many_arguments)]
fn check_ctor(
    ck: &mut Checker<'_>,
    c: &Ctor,
    inds: &[Ind],
    params: &[Expr],
    levels: &[Level],
    result: Level,
    names: &[Name],
    fields: Fields,
) -> Result<(bool, FieldShapes)> {
    let np = inds[0].params;
    ck.infer_sort(c.d.ty, true)?;
    let mut reflexive = false;
    let mut recursive_fields = Vec::new();
    let mut opened = Vec::new();
    let mut shapes = Vec::new();
    let (values, ty) = ck.telescope(c.d.ty, |ck, count, a, binder| {
        if count < np {
            let p = params[count];
            let pt = ck.annotation(p);
            // A domain that differs from the former's parameter type must be
            // a type at the former's parameters, not only convertible to it.
            // Lean's kernel compares the two by conversion alone, so it also
            // accepts domains that are ill-typed there and convert by δ.
            if a != pt {
                ck.infer_sort(a, true)?;
            }
            if !ck.defeq(a, pt)? {
                return Err(format!("arg #{} of '{}' does not match inductive datatypes parameters'",
                    count + 1, ck.en.env.names()[c.d.name as usize]).into());
            }
            opened.push(p);
            return Ok(Some(p));
        }
        let u = ck.infer_sort(a, true)?;
        if !ck.en.t.level_eq(result, 0) && !ck.en.t.level_le(u, result) {
            return Err(format!("universe level of type_of(arg #{}) of '{}' is too big for the corresponding inductive datatype",
                count + 1, ck.en.env.names()[c.d.name as usize]).into());
        }
        let shape = match fields {
            Fields::Restored => None,
            Fields::Positive if c.d.unsafe_ => recursive_argument(ck, a, inds, params, levels)?,
            Fields::Positive => {
                positive(ck, a, inds, params, levels, &recursive_fields, Vec::new(), (c.d.name, count))?
            }
        };
        if matches!(ck.en.t.view_node(a), crate::term::NodeView::Pi(..)) && has_occ(&ck.en.t, ck.en.env, a, names) {
            reflexive = true;
        }
        let a = unannotated(ck, a);
        let x = ck.local(a, None, Some(binder));
        match shape {
            Some((family, xs)) => {
                let mut binders = opened.clone();
                for &y in &xs {
                    binders.push(y);
                }
                shapes.push(Some((ck.bind(&binders, family, false), xs.len())));
                recursive_fields.push(x);
            }
            None => shapes.push(None),
        }
        opened.push(x);
        Ok(Some(x))
    })?;
    let count = values.len();
    let Some((idx, indices)) = ind_app(ck, ty, inds, params, levels) else {
        return Err(format!("invalid return type for '{}'", ck.en.env.names()[c.d.name as usize]).into());
    };
    // The result indices are the constructor's ordinary data: they may not mention its recursive fields.
    for &index in &indices {
        independent(&ck.en.t, index, &recursive_fields).map_err(|_| {
            format!("invalid return type for '{}': an index depends on a recursive field", ck.en.env.names()[c.d.name as usize])
        })?;
    }
    if inds[idx].d.name != c.induct
        || count < np
        || count - np != c.fields
        || inds[idx].ctors.get(c.index) != Some(&c.d.name)
    {
        return Err("constructor metadata mismatch".into());
    }
    Ok((reflexive, shapes))
}
/// Whether the single constructor `c` of a proposition has a field that is
/// not a proof and does not occur in the constructor's result type.
fn has_unfixed_data_field(ck: &mut Checker<'_>, c: &Ctor, params: &[Expr]) -> Result<bool> {
    let (fields, ret) = ctor_fields(ck, c, params)?;
    let (_, ra) = ck.en.t.spine(ret);
    let mut found = false;
    for f in fields {
        let ft = ck.annotation(f);
        if !ck.is_prop(ft)? && !ra.contains(&f) {
            found = true;
        }
    }
    Ok(found)
}
/// A universe parameter name not among `ps`: `u`, else the first of `u_1`,
/// `u_2`, ..., as Lean's kernel names a recursor's elimination universe.
fn fresh_universe(env: &mut Environment, ps: &[Name]) -> Name {
    let mut s = String::from("u");
    let mut idx = 1u64;
    while ps.iter().any(|&p| env.names()[p as usize].as_ref() == s) {
        s = String::from("u_");
        push_decimal(&mut s, idx);
        idx += 1;
    }
    env.name(&s)
}
/// Check the binders of a type former's type, the first `np` of which are
/// the block's parameters: the first type former introduces them as locals
/// into `params`, the others must have the same types. Returns the number of
/// binders and the remaining type, in weak head normal form.
fn type_former_telescope(
    ck: &mut Checker<'_>,
    ty: Expr,
    np: usize,
    first: bool,
    params: &mut Vec<Expr>,
) -> Result<(usize, Expr, Level)> {
    let mut ty = ck.whnf(ty)?;
    let mut count = 0;
    let mut index_level = None;
    while let crate::term::NodeView::Pi(a, b) = ck.en.t.view_node(ty) {
        let x = if count < np {
            if first {
                let a = unannotated(ck, a);
                let x = ck.checked_local(a, Some(ty))?;
                params.push(x);
                x
            } else {
                let p = params[count];
                let pt = ck.annotation(p);
                if a != pt {
                    ck.infer_sort(a, true)?;
                }
                if !ck.defeq(a, pt)? {
                    return Err("parameters of all inductive datatypes must match".into());
                }
                p
            }
        } else {
            // Each index's domain is checked to be a type, and the maximum of
            // their sorts is the former's index level.
            let l = ck.infer_sort(a, true)?;
            index_level = Some(match index_level {
                None => l,
                Some(m) => ck.en.t.max(m, l),
            });
            let a = unannotated(ck, a);
            ck.local(a, None, Some(ty))
        };
        ty = ck.en.t.subst(b, x);
        ty = ck.whnf(ty)?;
        count += 1;
    }
    Ok((count, ty, index_level.unwrap_or(0)))
}
/// The indices and major premise of a recursor, and the motive over them.
struct Info {
    indices: Vec<Expr>,
    major: Expr,
    motive: Expr,
}
/// Locals for the first `n` binders of `ty`, reducing to expose each binder.
fn binder_locals(ck: &mut Checker<'_>, mut ty: Expr, n: usize) -> Result<Vec<Expr>> {
    let mut locals = Vec::new();
    for _ in 0..n {
        let (binder, a, b) = ck.pi(ty)?;
        let a = unannotated(ck, a);
        let x = ck.checked_local(a, Some(binder))?;
        locals.push(x);
        ty = ck.en.t.subst(b, x);
    }
    Ok(locals)
}
/// `ty`'s body under binders instantiated with `values`, reducing to expose each binder.
fn instantiate_pis(ck: &mut Checker<'_>, mut ty: Expr, values: &[Expr]) -> Result<Expr> {
    for &p in values {
        let (_, _, b) = ck.pi(ty)?;
        ty = ck.en.t.subst(b, p);
    }
    Ok(ty)
}
/// Locals for the binders of `ty`, reducing to expose each binder.
fn index_locals(ck: &mut Checker<'_>, mut ty: Expr) -> Result<Vec<Expr>> {
    let mut indices = Vec::new();
    loop {
        ty = ck.whnf(ty)?;
        let crate::term::NodeView::Pi(a, b) = ck.en.t.view_node(ty) else {
            return Ok(indices);
        };
        let a = unannotated(ck, a);
        let x = ck.checked_local(a, Some(ty))?;
        indices.push(x);
        ty = ck.en.t.subst(b, x);
    }
}
fn motive_info(
    ck: &mut Checker<'_>,
    i: &Ind,
    params: &[Expr],
    levels: &[Level],
    elim: Level,
) -> Result<Info> {
    let ty = instantiate_pis(ck, i.d.ty, params)?;
    let indices = index_locals(ck, ty)?;
    if indices.len() != i.indices {
        return Err("recursor motive's index count differs from its former's".into());
    }
    let cf = ck.en.t.constant(i.d.name, levels);
    let it = ck.en.t.apps(cf, params);
    let it = ck.en.t.apps(it, &indices);
    let major = ck.checked_local(it, None)?;
    let sort = ck.en.t.node(Node::Sort(elim));
    let mt = ck.bind(&[major], sort, false);
    let mt = ck.bind(&indices, mt, false);
    let motive = ck.checked_local(mt, None)?;
    Ok(Info {
        indices,
        major,
        motive,
    })
}
fn motive_infos(
    ck: &mut Checker<'_>,
    inds: &[Ind],
    params: &[Expr],
    levels: &[Level],
    elim: Level,
) -> Result<Vec<Info>> {
    let mut infos = Vec::new();
    for i in inds {
        infos.push(motive_info(ck, i, params, levels, elim)?);
    }
    Ok(infos)
}
/// A recursive field, the recursor it recurses into, and the indices and
/// arguments of its occurrence.
type RecursiveField = (Expr, usize, Vec<Expr>, Vec<Expr>);
/// The minor premise of constructor `c`, with the constructor's fields and
/// its recursive ones, which `shapes` gives as its constructor check found
/// them.
fn minor_premise(
    ck: &mut Checker<'_>,
    c: &Ctor,
    shapes: &[Option<(Expr, usize)>],
    inds: &[Ind],
    params: &[Expr],
    levels: &[Level],
    motives: &[Expr],
) -> Result<(Expr, Vec<Expr>, Vec<RecursiveField>)> {
    let (fields, ret) = ctor_fields(ck, c, params)?;
    if shapes.len() != fields.len() {
        return Err("constructor field count mismatch".into());
    }
    let (idx, is) = ind_app(ck, ret, inds, params, levels).ok_or("invalid constructor return")?;
    let cf = ck.en.t.constant(c.d.name, levels);
    let cv = ck.en.t.apps(cf, params);
    let cv = ck.en.t.apps(cv, &fields);
    let mt = ck.en.t.apps(motives[idx], &is);
    let mt = ck.en.t.app(mt, cv);
    let mut ihs = Vec::new();
    let mut recursive = Vec::new();
    let mut opened = params.to_vec();
    for (&f, &shape) in fields.iter().zip(shapes) {
        if let Some((shape, nargs)) = shape {
            // Reopen the reduced type at this context's parameters and
            // earlier fields, with fresh locals for the field's arguments.
            let (values, family) = ck.telescope(shape, |ck, i, a, binder| {
                Ok(Some(if i < opened.len() {
                    opened[i]
                } else {
                    let a = unannotated(ck, a);
                    ck.checked_local(a, Some(binder))?
                }))
            })?;
            if values.len() != opened.len() + nargs {
                return Err("recursive field's argument count differs from its constructor check's".into());
            }
            let xs = values[opened.len()..].to_vec();
            let (idx, is) =
                ind_app(ck, family, inds, params, levels).ok_or("invalid recursive field")?;
            let m = ck.en.t.apps(motives[idx], &is);
            let fx = ck.en.t.apps(f, &xs);
            let it = ck.en.t.app(m, fx);
            let it = ck.bind(&xs, it, false);
            ihs.push(ck.checked_local(it, None)?);
            recursive.push((f, idx, is, xs));
        }
        opened.push(f);
    }
    let mt = ck.bind(&ihs, mt, false);
    let mt = ck.bind(&fields, mt, false);
    Ok((ck.checked_local(mt, None)?, fields, recursive))
}
/// Each constructor's fields, and its recursive ones with their arguments,
/// for its minor premise and its computation rule.
type CtorArgs = (Vec<Expr>, Vec<RecursiveField>);
/// The minor premises of the constructors, and their arguments.
fn minor_premises(
    ck: &mut Checker<'_>,
    ctors: &[Ctor],
    shapes: &[FieldShapes],
    inds: &[Ind],
    params: &[Expr],
    levels: &[Level],
    motives: &[Expr],
) -> Result<(Vec<Expr>, Vec<CtorArgs>)> {
    let mut minors = Vec::new();
    let mut ctor_args = Vec::new();
    for (c, s) in ctors.iter().zip(shapes) {
        let (minor, fields, recursive) = minor_premise(ck, c, s, inds, params, levels, motives)?;
        minors.push(minor);
        ctor_args.push((fields, recursive));
    }
    Ok((minors, ctor_args))
}
/// The recursors of a block: their names, universe parameters and the
/// corresponding levels, whether they are K-like, and the locals their types
/// and computation rules bind.
struct Recursors<'r> {
    names: &'r [Name],
    universes: &'r [Name],
    levels: &'r [Level],
    k: bool,
    params: &'r [Expr],
    motives: &'r [Expr],
    minors: &'r [Expr],
}
impl Recursors<'_> {
    /// The recursors of `inds`, whose indices, major premises and motives
    /// are `infos`.
    fn declarations(
        &self,
        ck: &mut Checker<'_>,
        inds: &[Ind],
        infos: &[Info],
        ctors: &[Ctor],
        ctor_args: &[CtorArgs],
    ) -> Vec<Decl> {
        let mut generated = Vec::new();
        let mut minor_idx = 0;
        for (idx, i) in inds.iter().enumerate() {
            let info = &infos[idx];
            let ret = ck.en.t.apps(info.motive, &info.indices);
            let ret = ck.en.t.app(ret, info.major);
            let ty = ck.bind(&[info.major], ret, false);
            let ty = ck.bind(&info.indices, ty, false);
            let ty = ck.bind(self.minors, ty, false);
            let ty = ck.bind(self.motives, ty, false);
            let ty = ck.bind(self.params, ty, false);
            let rules = self.rules(ck, i.d.name, ctors, ctor_args, minor_idx);
            minor_idx += rules.len();
            generated.push(Decl {
                name: self.names[idx],
                params: self.universes.to_vec(),
                ty,
                kind: Kind::Recursor {
                    params: inds[0].params,
                    indices: i.indices,
                    motives: inds.len(),
                    minors: self.minors.len(),
                    rules,
                    k: self.k,
                    induct: i.d.name,
                },
                unsafe_: i.d.unsafe_,
                partial: false,
                identity: None,
            });
        }
        generated
    }
    /// The computation rules of the recursor of `induct`, whose first
    /// constructor's minor premise is `minors[first]`.
    fn rules(
        &self,
        ck: &mut Checker<'_>,
        induct: Name,
        ctors: &[Ctor],
        ctor_args: &[CtorArgs],
        first: usize,
    ) -> Vec<Rule> {
        let mut rules = Vec::new();
        for (c, (fields, recursive)) in ctors.iter().zip(ctor_args) {
            if c.induct != induct {
                continue;
            }
            let minor = self.minors[first + rules.len()];
            rules.push(self.rule(ck, c.d.name, fields, recursive, minor));
        }
        rules
    }
    fn rule(
        &self,
        ck: &mut Checker<'_>,
        ctor: Name,
        fields: &[Expr],
        recursive: &[RecursiveField],
        minor: Expr,
    ) -> Rule {
        let mut ihs = Vec::new();
        for (f, j, is, xs) in recursive {
            let r = ck.en.t.constant(self.names[*j], self.levels);
            let r = ck.en.t.apps(r, self.params);
            let r = ck.en.t.apps(r, self.motives);
            let r = ck.en.t.apps(r, self.minors);
            let r = ck.en.t.apps(r, is);
            let fx = ck.en.t.apps(*f, xs);
            let r = ck.en.t.app(r, fx);
            ihs.push(ck.bind(xs, r, true));
        }
        let rhs = ck.en.t.apps(minor, fields);
        let rhs = ck.en.t.apps(rhs, &ihs);
        let rhs = ck.bind(fields, rhs, true);
        let rhs = ck.bind(self.minors, rhs, true);
        let rhs = ck.bind(self.motives, rhs, true);
        let rhs = ck.bind(self.params, rhs, true);
        Rule {
            ctor,
            nfields: fields.len(),
            rhs,
        }
    }
}
/// Verify subject reduction for each independently generated computation rule.
/// The recursors without their computation rules, under which the rules are
/// checked: no rule reduces before every rule of its block is checked.
fn without_rules(recs: &[Decl]) -> Vec<Decl> {
    let mut out = recs.to_vec();
    for d in &mut out {
        if let Kind::Recursor { rules, .. } = &mut d.kind {
            rules.clear();
        }
    }
    out
}
/// Replace the rule-free recursors by `recs`, whose rules are checked. The
/// checks made so far saw the recursors stuck, so they are dropped.
fn install_rules(input: &mut Input, checks: &mut Store, recs: &[Decl]) {
    for d in recs {
        replace(input, d.clone());
    }
    checks.reset_keeping_verdicts();
}
fn check_computation_rules(input: &mut Input, config: crate::limits::Config, checks: &mut Store, recs: &[Decl]) -> Result<()> {
    for d in recs {
        check_recursor_rules(input, config, checks, d)?;
    }
    Ok(())
}
fn check_recursor_rules(input: &mut Input, config: crate::limits::Config, checks: &mut Store, d: &Decl) -> Result<()> {
    let context = input.context();
    let store = input.stage_store(checks, &context);
    let mut ck = Checker::with_safety(
        config,
        std::mem::take(&mut input.t),
        &input.env,
        &context,
        store,
        d.params.clone(),
        d.unsafe_,
    );
    let r = recursor_rules_preserve_types(&mut ck, d);
    (input.t, *checks) = ck.into_parts();
    r
}
fn recursor_rules_preserve_types(ck: &mut Checker<'_>, d: &Decl) -> Result<()> {
    let Kind::Recursor {
        params,
        indices,
        motives,
        minors,
        rules,
        ..
    } = &d.kind
    else {
        unreachable!()
    };
    let us = ck.en.t.param_levels(&d.params);
    ck.infer_sort(d.ty, true)?;
    let leading = params + motives + minors + indices;
    let (mut prefix, rest) = ck.telescope(d.ty, |ck, i, a, binder| {
        Ok(if i < leading {
            Some(ck.local(a, None, Some(binder)))
        } else {
            None
        })
    })?;
    if prefix.len() < leading {
        return Err("recursor type has fewer binders than its arguments".into());
    }
    prefix.truncate(params + motives + minors);
    let (_, major_ty, _) = ck.pi(rest)?;
    let (major_fn, major_args) = ck.en.t.spine(major_ty);
    let crate::term::NodeView::Const(major_name, empty) = ck.en.t.view_node(major_fn) else {
        return Err("recursor major is not inductive".into());
    };
    let cls = if empty {
        smallvec::SmallVec::new()
    } else {
        ck.en.t.const_universe_args(major_fn)
    };
    let app = RecursorApp {
        name: d.name,
        levels: &us,
        prefix: &prefix,
        induct: major_name,
        induct_levels: &cls,
        induct_args: &major_args,
    };
    for rule in rules {
        app.check_rule(ck, rule)?;
    }
    Ok(())
}
/// A recursor applied to its parameters, motives and minor premises, and
/// the inductive type, universe arguments and arguments of its major premise.
struct RecursorApp<'r> {
    name: Name,
    levels: &'r [Level],
    prefix: &'r [Expr],
    induct: Name,
    induct_levels: &'r [Level],
    induct_args: &'r [Expr],
}
impl RecursorApp<'_> {
    /// Check that `rule` preserves types: the recursor applied to a
    /// constructor application and the right-hand side applied to its fields
    /// have the same type.
    fn check_rule(&self, ck: &mut Checker<'_>, rule: &Rule) -> Result<()> {
        let ctor = ck.en.env.get(rule.ctor)?;
        let Kind::Constructor {
            params: ctor_params,
            induct,
            ..
        } = ctor.kind
        else {
            return Err("computation rule refers to non-constructor".into());
        };
        if induct != self.induct || self.induct_args.len() < ctor_params {
            return Err("computation rule constructor belongs to another inductive".into());
        }
        let cty = ck
            .en
            .t
            .instantiate_levels(ctor.ty, &ctor.params, self.induct_levels);
        let (ps, cty) = ck.telescope(cty, |_, i, _, _| {
            Ok(self.induct_args[..ctor_params].get(i).copied())
        })?;
        if ps.len() < ctor_params {
            return Err("constructor has fewer parameters than its inductive".into());
        }
        let (fields, cty) = whnf_fields(ck, cty)?;
        let (_, retargs) = ck.en.t.spine(cty);
        if retargs.len() < ctor_params {
            return Err("computation rule constructor result arity".into());
        }
        let cf = ck.en.t.constant(ctor.name, self.induct_levels);
        let cv = ck.en.t.apps(cf, &self.induct_args[..ctor_params]);
        let cv = ck.en.t.apps(cv, &fields);
        let rf = ck.en.t.constant(self.name, self.levels);
        let lhs = ck.en.t.apps(rf, self.prefix);
        let lhs = ck.en.t.apps(lhs, &retargs[ctor_params..]);
        let lhs = ck.en.t.app(lhs, cv);
        let expected = ck.infer(lhs, true)?;
        let rhs = ck.en.t.apps(rule.rhs, self.prefix);
        let rhs = ck.en.t.apps(rhs, &fields);
        let actual = ck.infer(rhs, true)?;
        if !ck.defeq(actual, expected)? {
            return Err(format!("generated recursor computation rule for '{}' is not type-preserving", ck.en.env.names()[ctor.name as usize]).into());
        }
        Ok(())
    }
}
/// The fields of constructor type `cty`, as locals, and its result type, in
/// weak head normal form.
fn whnf_fields(ck: &mut Checker<'_>, mut cty: Expr) -> Result<(Vec<Expr>, Expr)> {
    let mut fields = Vec::new();
    loop {
        let (fs, rest) = ck.telescope(cty, |ck, _, a, binder| {
            let a = unannotated(ck, a);
            Ok(Some(ck.local(a, None, Some(binder))))
        })?;
        fields.extend(fs);
        cty = ck.whnf(rest)?;
        if !matches!(ck.en.t.view_node(cty), crate::term::NodeView::Pi(..)) {
            return Ok((fields, cty));
        }
    }
}
fn verify_recs(input: &mut Input, recs: &[Rec], generated: &[Decl], names: &[Name]) -> Result<()> {
    // The stream may leave out recursors of the block, as long as the ones
    // it declares do not reduce to them.
    let omitted = generated
        .iter()
        .map(|g| g.name)
        .filter(|&n| recs.iter().all(|r| r.d.name != n))
        .collect::<Vec<_>>();
    reject_omitted_reductions(input, recs, &omitted)?;
    for actual in recs {
        verify_rec(input, actual, generated, names)?;
    }
    // The supplied terms have now been checked against the independently generated package.
    // Keep them so the scratch expressions produced by elaboration can be reclaimed.
    declare_supplied(input, recs, generated);
    // An omitted recursor's terms are such scratch expressions: it is not declared. Its name stays reserved for
    // the block (`Environment::recursor_family`).
    let decls = input.env.decls_mut();
    for n in &omitted {
        decls.remove(n);
    }
    Ok(())
}
fn reject_omitted_reductions(input: &Input, recs: &[Rec], omitted: &[Name]) -> Result<()> {
    for actual in recs {
        let Kind::Recursor { rules, .. } = &actual.d.kind else {
            unreachable!()
        };
        let rhs: Vec<Expr> = rules.iter().map(|r| r.rhs).collect();
        if has_occ_any(&input.t, &input.env, &rhs, omitted) {
            return Err("recursor reduces to an undeclared recursor".into());
        }
    }
    Ok(())
}
/// Declare the supplied recursors, with the inductive types the generated
/// ones of their names eliminate.
fn declare_supplied(input: &mut Input, recs: &[Rec], generated: &[Decl]) {
    for actual in recs {
        let mut d = actual.d.clone();
        let generated = generated.iter().find(|g| g.name == d.name).unwrap();
        if let (Kind::Recursor { induct: a, .. }, Kind::Recursor { induct: b, .. }) =
            (&mut d.kind, &generated.kind)
        {
            *a = *b;
        }
        replace(input, d);
    }
}
/// Replace a declaration of the environment by one of the same name.
fn replace(input: &mut Input, d: Decl) {
    input.env.put(std::sync::Arc::new(d));
}

/// Check a supplied recursor against the generated one of its name.
fn verify_rec(input: &mut Input, actual: &Rec, generated: &[Decl], names: &[Name]) -> Result<()> {
    if actual.all != names {
        return Err("recursor group mismatch".into());
    }
    let expected = generated
        .iter()
        .find(|d| d.name == actual.d.name)
        .ok_or("unexpected recursor name")?;
    if actual.d.unsafe_ != expected.unsafe_ {
        return Err("inconsistent inductive block safety".into());
    }
    if actual.d.params.len() != expected.params.len() {
        return Err("recursor universe arity mismatch".into());
    }
    // The supplied terms are compared after renaming the record's own
    // universe parameters to the generated ones, so they may mention no other.
    // Under the generated names the renaming is the identity.
    let Kind::Recursor { rules, .. } = &actual.d.kind else {
        unreachable!()
    };
    if actual.d.params != expected.params
        && (!params_within(&input.t, actual.d.ty, &actual.d.params)
            || rules
                .iter()
                .any(|r| !params_within(&input.t, r.rhs, &actual.d.params)))
    {
        return Err("recursor mentions an undeclared universe parameter".into());
    }
    let (
        Kind::Recursor {
            params: ap,
            indices: ai,
            motives: am,
            minors: an,
            rules: ar,
            k: ak,
            ..
        },
        Kind::Recursor {
            params: ep,
            indices: ei,
            motives: em,
            minors: en,
            rules: er,
            k: ek,
            ..
        },
    ) = (&actual.d.kind, &expected.kind)
    else {
        unreachable!()
    };
    if (ap, ai, am, an, ak) != (ep, ei, em, en, ek) || ar.len() != er.len() {
        return Err("recursor metadata mismatch".into());
    }
    for (a, e) in ar.iter().zip(er) {
        if a.ctor != e.ctor || a.nfields != e.nfields {
            return Err("recursor rule metadata mismatch".into());
        }
    }
    let us = input.t.param_levels(&expected.params);
    let actual_ty = input
        .t
        .instantiate_levels(actual.d.ty, &actual.d.params, &us);
    let mut rhss = Vec::with_capacity(ar.len());
    for a in ar {
        rhss.push(input.t.instantiate_levels(a.rhs, &actual.d.params, &us));
    }
    // The supplied type and rules must be the generated ones. The evaluator
    // computes with the installed rules: a rule only definitionally equal to
    // the generated one, by the generated rules, need not reduce (it can
    // return its own redex).
    let mut seen = FxHashSet::default();
    if !same_term(&input.t, actual_ty, expected.ty, &mut seen) {
        return Err(format!("recursor type mismatch for {}", input.env.names()[expected.name as usize]).into());
    }
    for (rhs, e) in rhss.iter().zip(er) {
        if !same_term(&input.t, *rhs, e.rhs, &mut seen) {
            return Err(format!(
                "recursor reduction rule mismatch for '{}'",
                input.env.names()[e.ctor as usize]
            )
            .into());
        }
    }
    Ok(())
}
/// The number of leading Π binders of `e`.
fn pi_arity(t: &Terms, mut e: Expr) -> usize {
    let mut arity = 0;
    loop {
        e = match t.view_node(e) {
            crate::term::NodeView::Pi(_, b) => b,
            _ => return arity,
        };
        arity += 1;
    }
}
/// Locals for the first `np` binders of `ty`.
fn param_locals(ck: &mut Checker<'_>, mut ty: Expr, np: usize) -> Result<Vec<Expr>> {
    let mut params = Vec::new();
    for _ in 0..np {
        let crate::term::NodeView::Pi(a, b) = ck.en.t.view_node(ty) else {
            return Err("invalid inductive datatype declaration, incorrect number of parameters".into());
        };
        let a = unannotated(ck, a);
        let p = ck.checked_local(a, Some(ty))?;
        params.push(p);
        ty = ck.en.t.subst(b, p);
    }
    Ok(params)
}
/// Pair binder nodes before and after nested replacement. A hidden signature
/// has no submitted binder; shared source nodes take precedence over that case.
#[cold]
fn signature_binder_origins(t: &Terms, original: Option<Expr>, translated: Expr,
    origins: &mut FxHashMap<Expr, Option<Expr>>) {
    let mut todo = vec![(original, translated)];
    let mut seen = FxHashSet::default();
    while let Some((original, translated)) = todo.pop() {
        if !seen.insert((original, translated)) { continue; }
        let node = t.view_node(translated);
        let source = original.map(|e| t.view_node(e));
        match (node, source) {
            (crate::term::NodeView::Pi(a, b), Some(crate::term::NodeView::Pi(x, y)))
            | (crate::term::NodeView::Lam(a, b), Some(crate::term::NodeView::Lam(x, y))) => {
                origins.insert(translated, original);
                todo.push((Some(x), a));
                todo.push((Some(y), b));
            }
            (crate::term::NodeView::Let(a, v, b), Some(crate::term::NodeView::Let(x, w, y))) => {
                origins.insert(translated, original);
                todo.push((Some(x), a));
                todo.push((Some(w), v));
                todo.push((Some(y), b));
            }
            (crate::term::NodeView::App(a, b), Some(crate::term::NodeView::App(x, y))) => {
                todo.push((Some(x), a));
                todo.push((Some(y), b));
            }
            (crate::term::NodeView::Proj(_, _, a), Some(crate::term::NodeView::Proj(_, _, x))) => todo.push((Some(x), a)),
            (crate::term::NodeView::Pi(a, b) | crate::term::NodeView::Lam(a, b), _) => {
                if !origins.contains_key(&translated) { origins.insert(translated, None); }
                todo.push((None, a));
                todo.push((None, b));
            }
            (crate::term::NodeView::Let(a, v, b), _) => {
                if !origins.contains_key(&translated) { origins.insert(translated, None); }
                todo.push((None, a));
                todo.push((None, v));
                todo.push((None, b));
            }
            (crate::term::NodeView::App(a, b), _) => {
                todo.push((None, a));
                todo.push((None, b));
            }
            (crate::term::NodeView::Proj(_, _, a), _) => todo.push((None, a)),
            _ => {}
        }
    }
}

struct Nested {
    config: crate::limits::Config,
    params: Vec<Expr>,
    locals: Vec<(Expr, Option<Expr>)>,
    local_binders: Vec<(u32, Expr)>,
    levels: Vec<Level>,
    ps: Vec<Name>,
    np: usize,
    unsafe_: bool,
    inds: Vec<Ind>,
    ind_names: Vec<Name>,
    ctors: Vec<Ctor>,
    mapping: Vec<(Name, Expr)>,
    ctor_mapping: Vec<(Name, Name, Name)>,
    /// The index in `mapping` of each group's first auxiliary: one group per
    /// nested occurrence, holding an auxiliary for each member of its
    /// container's mutual block.
    groups: Vec<usize>,
    next: usize,
    /// Results of `replace`, which do not change once computed: a nested
    /// occurrence met again finds the auxiliary made for it.
    replaced: FxHashMap<Expr, Expr>,
    /// Container inductives excluded during a template discovery run (R1).
    skip_containers: Vec<Name>,
    /// Next synthetic non-interned auxiliary name for template discovery, so
    /// `env.names` is untouched during `check_zero_rank`.
    local_names: Option<u32>,
}
impl Nested {
    /// The block's parameters as locals, with no auxiliaries yet.
    fn new(input: &mut Input, config: crate::limits::Config, checks: &mut Store, inds: &[Ind], ctors: &[Ctor]) -> Result<Self> {
        Self::new_inner(input, config, checks, inds, ctors, Vec::new(), None)
    }
    /// Template discovery run for a nested container block (R1): excludes the
    /// container's own members as containers and allocates local, non-interned
    /// auxiliary names.
    #[cold]
    #[inline(never)]
    fn new_template(
        input: &mut Input,
        config: crate::limits::Config,
        checks: &mut Store,
        inds: &[Ind],
        ctors: &[Ctor],
        skip_containers: Vec<Name>,
    ) -> Result<Self> {
        Self::new_inner(input, config, checks, inds, ctors, skip_containers, Some(u32::MAX))
    }
    fn new_inner(
        input: &mut Input,
        config: crate::limits::Config,
        checks: &mut Store,
        inds: &[Ind],
        ctors: &[Ctor],
        skip_containers: Vec<Name>,
        local_names: Option<u32>,
    ) -> Result<Self> {
        let np = inds[0].params;
        let ps = inds[0].d.params.clone();
        let levels = input.t.param_levels(&ps);
        let unsafe_ = inds[0].d.unsafe_;
        let context = input.context();
        let store = input.stage_store(checks, &context);
        let mut ck = Checker::with_safety(
            config,
            std::mem::take(&mut input.t),
            &input.env,
            &context,
            store,
            ps.clone(),
            unsafe_,
        );
        let params = param_locals(&mut ck, inds[0].d.ty, np);
        let locals = ck.en.locals().to_vec();
        let local_binders = ck.en.local_binders.clone();
        (input.t, *checks) = ck.into_parts();
        let params = params?;
        Ok(Nested {
            config,
            params,
            locals,
            local_binders,
            levels,
            ps,
            np,
            unsafe_,
            inds: inds.to_vec(),
            ind_names: inds.iter().map(|i| i.d.name).collect(),
            ctors: ctors.to_vec(),
            mapping: Vec::new(),
            ctor_mapping: Vec::new(),
            groups: Vec::new(),
            next: 1,
            replaced: FxHashMap::default(),
            skip_containers,
            local_names,
        })
    }
    fn fresh_local_name(&mut self, env_names_len: usize) -> Result<Option<Name>> {
        let Some(next) = self.local_names.as_mut() else {
            return Ok(None);
        };
        let id = *next;
        if id == 0 || (id as usize) < env_names_len {
            return Err("local template name exhausted".into());
        }
        *next = id - 1;
        Ok(Some(id))
    }
    /// Replace the nested occurrences in the constructor types by
    /// auxiliaries, whose constructors are added and replaced in turn.
    fn replace_ctors(&mut self, input: &mut Input) -> Result<()> {
        let mut idx = 0;
        while idx < self.ctors.len() {
            let c = self.ctors[idx].clone();
            // As Lean's nested elimination consumes each constructor's
            // parameters: a missing parameter binder is a parameter count
            // error, before any nested occurrence is examined.
            if pi_arity(&input.t, c.d.ty) < self.params.len() {
                return Err("invalid inductive datatype declaration, incorrect number of parameters".into());
            }
            let ty = self.instantiate_params(input, c.d.ty, &self.params)?;
            let ty = self.replace(input, ty)?;
            self.ctors[idx].d.ty = self.bind(input, ty, false);
            idx += 1;
        }
        Ok(())
    }
    /// Each member key of a group has the same parameter spine. Does a
    /// parameter apply a member of that mutual block to a proper prefix
    /// of the spine? The member's universe instance is unrestricted.
    fn has_own_prefix(t: &Terms, members: &[Name], params: &[Expr]) -> bool {
        for &param in params {
            let (head, prefix) = t.spine(param);
            if let crate::term::NodeView::Const(name, _) = t.view_node(head)
                && members.contains(&name)
                && prefix.len() < params.len()
            {
                let mut i = 0;
                while i < prefix.len() && t.same_nested_key(prefix[i], params[i]) {
                    i += 1;
                }
                if i == prefix.len() {
                    return true;
                }
            }
        }
        false
    }
    /// Extended rank check (R1–R4) for a zero-capable nested block that has at
    /// least one nested container. Blocks at a positive level need no zero
    /// rank; all-ordinary blocks are already ordered by `group_order`.
    #[cold]
    #[inline(never)]
    fn check_zero_rank(&self, input: &mut Input, result: Level) -> Result<()> {
        if input.t.positive(result) {
            return Ok(());
        }
        let mut has_nested_container = false;
        let mut g = 0;
        while g < self.groups.len() {
            let occ = self.mapping[self.groups[g]].1;
            let (head, _) = input.t.spine(occ);
            if let crate::term::NodeView::Const(c, _) = input.t.view_node(head)
                && let Some(d) = input.env.decls().get(&c)
                && matches!(d.kind, Kind::Inductive { nested, .. } if nested > 0)
            {
                has_nested_container = true;
                break;
            }
            g += 1;
        }
        if !has_nested_container {
            return Ok(());
        }
        // The template run may only write to `input.t` (rewound below) and stores it owns.
        let names_before = input.env.names().len();
        let t_cp = input.t.checkpoint();
        let res = self.check_zero_rank_inner(input);
        input.t.rewind(t_cp);
        debug_assert_eq!(input.env.names().len(), names_before);
        res
    }
    #[cold]
    #[inline(never)]
    fn check_zero_rank_inner(&self, input: &mut Input) -> Result<()> {
        let ngroups = self.groups.len();
        let mut group_of: FxHashMap<Name, usize> = FxHashMap::default();
        for g in 0..ngroups {
            let end = if g + 1 < ngroups { self.groups[g + 1] } else { self.mapping.len() };
            for k in self.groups[g]..end {
                group_of.insert(self.mapping[k].0, g);
            }
        }
        let mut edges: FxHashSet<(usize, usize)> = FxHashSet::default();
        for g in 0..ngroups {
            let occ = self.mapping[self.groups[g]].1;
            let (head, p_args_buf) = input.t.spine(occ);
            let p_args: Vec<Expr> = p_args_buf.as_slice().to_vec();
            let crate::term::NodeView::Const(container, empty) = input.t.view_node(head) else {
                return Err("nested occurrence is not headed by its container".into());
            };
            let us: Vec<Level> = if empty {
                Vec::new()
            } else {
                input.t.const_universe_args(head).to_vec()
            };
            let cd = input.env.get(container)?.clone();
            let Kind::Inductive { params: k_np, all: k_all, nested: k_nested, .. } = cd.kind else {
                return Err("nested mutual group is not inductive".into());
            };
            if p_args.len() < k_np {
                return Err("nested occurrence has fewer arguments than container parameters".into());
            }
            let mut g_auxs: Vec<Name> = Vec::with_capacity(k_all.len());
            let mut target_map: FxHashMap<Name, Name> = FxHashMap::default();
            for pos in 0..k_all.len() {
                let aux = self.mapping[self.groups[g] + pos].0;
                g_auxs.push(aux);
                target_map.insert(k_all[pos], aux);
            }
            // Family members: (tmpl_np, tmpl_ctor_tys, block_ctors).
            let family = if k_nested == 0 {
                self.zero_rank_ordinary_family(input, k_np, &k_all, &g_auxs)?
            } else {
                self.zero_rank_nested_family(input, k_np, &k_all, &g_auxs, &us, &p_args, &mut target_map)?
            };
            // R3 & R4: find matched head mentions and record unmatched auxiliary mentions as constraints.
            zero_rank_scan_family(&input.t, self.np, g, &family, &target_map, &group_of, &mut edges)?;
        }
        zero_rank_check_acyclic(ngroups, &edges)
    }

    fn zero_rank_ordinary_family(
        &self,
        input: &Input,
        k_np: usize,
        k_all: &[Name],
        g_auxs: &[Name],
    ) -> Result<Vec<(usize, Vec<Expr>, Vec<Ctor>)>> {
        let mut family = Vec::with_capacity(k_all.len());
        for pos in 0..k_all.len() {
            let j = k_all[pos];
            let block_aux = g_auxs[pos];
            let jd = input.env.get(j)?.clone();
            let Kind::Inductive { ctors: cs, .. } = jd.kind else {
                return Err("nested mutual group is not inductive".into());
            };
            let mut tmpl_tys = Vec::with_capacity(cs.len());
            for cn in cs {
                tmpl_tys.push(input.env.get(cn)?.ty);
            }
            let block_ctors = collect_block_ctors(&self.ctors, block_aux);
            family.push((k_np, tmpl_tys, block_ctors));
        }
        Ok(family)
    }

    fn zero_rank_nested_family(
        &self,
        input: &mut Input,
        k_np: usize,
        k_all: &[Name],
        g_auxs: &[Name],
        us: &[Level],
        p_args: &[Expr],
        target_map: &mut FxHashMap<Name, Name>,
    ) -> Result<Vec<(usize, Vec<Expr>, Vec<Ctor>)>> {
        // R1: run discovery on K's stored constructors with K's own block excluded as containers.
        let mut k_inds = Vec::with_capacity(k_all.len());
        let mut k_ctors = Vec::new();
        for &j in k_all {
            let jd = input.env.get(j)?.clone();
            let Kind::Inductive { params, indices, ctors, .. } = &jd.kind else {
                return Err("nested mutual group is not inductive".into());
            };
            let (params, indices, cs) = (*params, *indices, ctors.clone());
            for cidx in 0..cs.len() {
                let cn = cs[cidx];
                let cnd = input.env.get(cn)?.clone();
                let Kind::Constructor { fields, .. } = cnd.kind else {
                    return Err("nested container member is not a constructor".into());
                };
                k_ctors.push(Ctor {
                    d: cnd,
                    induct: j,
                    index: cidx,
                    params,
                    fields,
                });
            }
            k_inds.push(Ind {
                d: jd,
                params,
                indices,
                ctors: cs,
                nested: 0,
                recursive: false,
                reflexive: false,
                all: k_all.to_vec(),
            });
        }
        let mut tmpl_checks = Store::default();
        let mut tmpl = Nested::new_template(input, self.config, &mut tmpl_checks, &k_inds, &k_ctors, k_all.to_vec())?;
        tmpl.replace_ctors(input)?;
        // R2: instantiate each template auxiliary at G's levels and parameters and look it up.
        let mut found_pairs: Vec<(Name, Name)> = Vec::with_capacity(tmpl.mapping.len());
        for &(t_aux, t_occ) in &tmpl.mapping {
            let inst = copy_levels(&mut input.t, t_occ, &tmpl.ps, us)?;
            let closed = tmpl.bind(input, inst, false);
            let inst_occ = self.instantiate_params(input, closed, &p_args[..k_np])?;
            let Some(b_aux) = find_nested_key(&self.mapping, &input.t, inst_occ) else {
                return Err("zero-capable nested inductive block is missing a template auxiliary instance".into());
            };
            target_map.insert(t_aux, b_aux);
            found_pairs.push((t_aux, b_aux));
        }
        let mut family = Vec::with_capacity(k_all.len() + found_pairs.len());
        for pos in 0..k_all.len() {
            let tmpl_tys = collect_tmpl_ctor_tys(&tmpl.ctors, k_all[pos]);
            let block_ctors = collect_block_ctors(&self.ctors, g_auxs[pos]);
            family.push((tmpl.np, tmpl_tys, block_ctors));
        }
        for &(t_aux, b_aux) in &found_pairs {
            let tmpl_tys = collect_tmpl_ctor_tys(&tmpl.ctors, t_aux);
            let block_ctors = collect_block_ctors(&self.ctors, b_aux);
            family.push((tmpl.np, tmpl_tys, block_ctors));
        }
        Ok(family)
    }
    /// Order the ordinary groups, whose container is not nested itself, so
    /// that each comes after every other ordinary group its auxiliaries'
    /// constructors mention, and reject the block if no such order exists.
    /// Groups are numbered as in `groups`; a group's position in the order is
    /// its rank. Groups of nested containers are exempt.
    fn group_order(&self, input: &Input) -> Result<Vec<usize>> {
        let ngroups = self.groups.len();
        let mut group_of = FxHashMap::default();
        let mut ordinary = Vec::with_capacity(ngroups);
        let mut own_prefix = false;
        let mut g = 0;
        while g < ngroups {
            let end = if g + 1 < ngroups { self.groups[g + 1] } else { self.mapping.len() };
            let mut k = self.groups[g];
            while k < end {
                group_of.insert(self.mapping[k].0, g);
                k += 1;
            }
            let (head, params) = input.t.spine(self.mapping[self.groups[g]].1);
            let crate::term::NodeView::Const(container, _) = input.t.view_node(head) else {
                return Err("nested occurrence is not headed by its container".into());
            };
            let Kind::Inductive { nested, all, .. } = &input.env.get(container)?.kind else {
                return Err("nested mutual group is not inductive".into());
            };
            if *nested == 0 && Self::has_own_prefix(&input.t, all, params.as_slice()) {
                own_prefix = true;
            }
            ordinary.push(*nested == 0);
            g += 1;
        }
        // `waiting[g]` counts the edges from `g` to ordinary groups not yet
        // ordered; `users[h]` lists the source group of each edge into `h`.
        let mut waiting = vec![0usize; ngroups];
        let mut users = vec![Vec::new(); ngroups];
        for c in &self.ctors {
            let Some(&from) = group_of.get(&c.induct) else { continue };
            if !ordinary[from] {
                continue;
            }
            let mut todo = vec![c.d.ty];
            let mut seen = FxHashSet::default();
            while let Some(e) = todo.pop() {
                if !seen.insert(e) {
                    continue;
                }
                match input.t.view_node(e) {
                    crate::term::NodeView::Const(n, _) => {
                        if let Some(&to) = group_of.get(&n)
                            && to != from
                            && ordinary[to]
                        {
                            let Some(count) = waiting[from].checked_add(1) else {
                                return Err("nested inductive datatype has more dependencies between its nested groups than the kernel can count".into());
                            };
                            waiting[from] = count;
                            users[to].push(from);
                        }
                    }
                    crate::term::NodeView::App(a, b)
                    | crate::term::NodeView::Pi(a, b)
                    | crate::term::NodeView::Lam(a, b) => {
                        todo.push(a);
                        todo.push(b);
                    }
                    crate::term::NodeView::Let(a, b, c) => {
                        todo.push(a);
                        todo.push(b);
                        todo.push(c);
                    }
                    crate::term::NodeView::Proj(_, _, a) => todo.push(a),
                    _ => {}
                }
            }
        }
        let mut order = Vec::new();
        let mut g = 0;
        while g < ngroups {
            if ordinary[g] && waiting[g] == 0 {
                order.push(g);
            }
            g += 1;
        }
        let mut at = 0;
        while at < order.len() {
            let h = order[at];
            for &g in &users[h] {
                waiting[g] -= 1;
                if waiting[g] == 0 {
                    order.push(g);
                }
            }
            at += 1;
        }
        if order.len() < ordinary.iter().filter(|&&o| o).count() {
            return Err(format!(
                "invalid nested inductive datatype '{}', its nested occurrences depend on each other in a cycle through their containers",
                input.env.names()[self.inds[0].d.name as usize]
            )
            .into());
        }
        if own_prefix {
            return Err("nested container parameter applies a mutual member to its own parameter prefix".into());
        }
        Ok(order)
    }
    fn set_nested_count(&mut self, nnested: usize) {
        for i in &mut self.inds {
            i.nested = nnested;
        }
    }
    /// The recursor names of the auxiliary block, and for each auxiliary's
    /// recursor the name it is declared under.
    #[allow(clippy::type_complexity)]
    fn recursor_names(
        &self,
        input: &mut Input,
        inds: &[Ind],
        recnames: &[Name],
    ) -> Result<(Vec<Name>, Vec<(Name, Name)>)> {
        let mut auxrecnames = recnames.to_vec();
        let mut recmap = Vec::new();
        for (idx, i) in self.inds[inds.len()..].iter().enumerate() {
            let old = input.env.str_name(i.d.name, "rec");
            let mut suffix = String::from("rec_");
            push_decimal(&mut suffix, (idx + 1) as u64);
            let new = input.env.str_name(inds[0].d.name, &suffix);
            // Fresh in the environment and among the block's own declarations, as the
            // primary recursor names are (`check_recursor_names`).
            if input.env.taken(new)
                || inds.iter().any(|i| i.d.name == new)
                || self.ctors.iter().any(|c| c.d.name == new)
            {
                return Err(Error::structured(crate::error::KernelException::AlreadyDeclared { name: new }, "nested recursor name collision"));
            }
            auxrecnames.push(old);
            recmap.push((old, new));
        }
        Ok((auxrecnames, recmap))
    }
    fn restore_recursors(
        &self,
        input: &mut Input,
        generated: Vec<Decl>,
        recmap: &[(Name, Name)],
    ) -> Result<Vec<Decl>> {
        let mut restored = Vec::new();
        for d in generated {
            restored.push(self.restore_recursor(input, d, recmap)?);
        }
        Ok(restored)
    }
    /// Fully infer each nested occurrence at the block's parameters, with
    /// only the block's formers declared, so every occurrence is well typed
    /// on its own and not only as part of the constructor type it came from.
    fn check_occurrences(&self, input: &mut Input, checks: &mut Store) -> Result<()> {
        let context = input.context();
        let store = input.stage_store(checks, &context);
        let mut ck = Checker::with_safety(
            self.config,
            std::mem::take(&mut input.t),
            &input.env,
            &context,
            store,
            self.ps.clone(),
            self.unsafe_,
        );
        ck.en.initialize_locals(self.locals.clone());
        ck.en.local_binders = self.local_binders.clone();
        let mut result = Ok(());
        for &(_, occurrence) in &self.mapping {
            if let Err(error) = ck.infer(occurrence, true) {
                result = Err(error);
                break;
            }
        }
        (input.t, *checks) = ck.into_parts();
        result
    }
    /// Check the original constructors `ctors` of the block `inds`, at the
    /// saved parameters, with every check of `check_ctor` but positivity.
    fn check_original_ctors(&self, input: &mut Input, checks: &mut Store, inds: &[Ind], ctors: &[Ctor], result: Level) -> Result<()> {
        let names = inds.iter().map(|i| i.d.name).collect::<Vec<_>>();
        let context = input.context();
        let store = input.stage_store(checks, &context);
        let mut ck = Checker::with_safety(
            self.config,
            std::mem::take(&mut input.t),
            &input.env,
            &context,
            store,
            self.ps.clone(),
            self.unsafe_,
        );
        let params = match param_locals(&mut ck, inds[0].d.ty, self.np) {
            Ok(params) => params,
            Err(error) => {
                (input.t, *checks) = ck.into_parts();
                return Err(error);
            }
        };
        let checked = check_ctors(&mut ck, ctors, inds, &params, &self.levels, result, &names, Fields::Restored);
        (input.t, *checks) = ck.into_parts();
        match checked {
            Ok(_) => Ok(()),
            Err(error) => Err(error),
        }
    }
    fn bind(&self, input: &mut Input, e: Expr, lambda: bool) -> Expr {
        let context = input.context();
        let mut ck = Checker::new(
            self.config,
            std::mem::take(&mut input.t),
            &input.env,
            &context,
            Store::default(),
            self.ps.clone(),
        );
        ck.en.initialize_locals(self.locals.clone());
        ck.en.local_binders = self.local_binders.clone();
        let e = ck.bind(&self.params, e, lambda);
        (input.t, _) = ck.into_parts();
        e
    }
    fn instantiate_params(&self, input: &mut Input, mut e: Expr, params: &[Expr]) -> Result<Expr> {
        for &p in params {
            let crate::term::NodeView::Pi(_, b) = input.t.view_node(e) else {
                return Err("invalid nested inductive datatype, ill-formed declaration".into());
            };
            e = input.t.subst(b, p);
        }
        Ok(e)
    }
    /// Diagnostic binders refer to the corresponding original signature nodes.
    #[cold]
    fn source_error(&self, input: &Input, inds: &[Ind], ctors: &[Ctor], mut error: Error) -> Error {
        let mut origins = FxHashMap::default();
        for translated in &self.inds {
            let mut original = None;
            for i in inds {
                if i.d.name == translated.d.name { original = Some(i.d.ty); break; }
            }
            signature_binder_origins(&input.t, original, translated.d.ty, &mut origins);
        }
        for translated in &self.ctors {
            let mut original = None;
            for c in ctors {
                if c.d.name == translated.d.name { original = Some(c.d.ty); break; }
            }
            signature_binder_origins(&input.t, original, translated.d.ty, &mut origins);
        }
        if let Some(context) = error.local_context_mut() {
            let mut index = 0;
            while index < context.locals.len() {
                if let Some(origin) = context.locals[index].binder_origin {
                    context.locals[index].binder_origin = Some(self.constructor_origin(input, origin));
                }
                if let Some(binder) = context.locals[index].binder {
                    if let Some(original) = origins.get(&binder) { context.locals[index].binder = *original; }
                }
                index += 1;
            }
            let mut index = 0;
            while index < context.bound.len() {
                if let Some(origin) = context.bound[index].binder_origin {
                    context.bound[index].binder_origin = Some(self.constructor_origin(input, origin));
                }
                if let Some(binder) = context.bound[index].binder {
                    if let Some(original) = origins.get(&binder) { context.bound[index].binder = *original; }
                }
                index += 1;
            }
        }
        error.refresh_storage(&input.t, &input.env)
    }
    /// Specialization replaces the container's parameters by the block's;
    /// field positions retain their offset within the original constructor.
    #[cold]
    fn constructor_origin(&self, input: &Input, origin: (Name, u32)) -> (Name, u32) {
        let mut name = origin.0;
        let mut position = origin.1;
        let mut index = 0;
        while index < self.ctor_mapping.len() {
            let (auxiliary, original, _) = self.ctor_mapping[index];
            if auxiliary == origin.0 {
                if let Some(declaration) = input.env.decls().get(&original) {
                    if let Kind::Constructor { params, .. } = declaration.kind {
                        name = original;
                        position = (params + origin.1 as usize - self.np) as u32;
                        break;
                    }
                }
            }
            index += 1;
        }
        (name, position)
    }
    fn replace(&mut self, input: &mut Input, e: Expr) -> Result<Expr> {
        if let Some(&r) = self.replaced.get(&e) {
            return Ok(r);
        }
        let r = self.replace_uncached(input, e)?;
        self.replaced.insert(e, r);
        Ok(r)
    }
    fn replace_uncached(&mut self, input: &mut Input, e: Expr) -> Result<Expr> {
        if let Some((f, n, empty, d, np, args)) = nested_container_hit(
            &input.t,
            &input.env,
            e,
            &self.skip_containers,
            |param_args| has_occ_any(&input.t, &input.env, param_args, &self.ind_names),
        ) {
            let d = std::sync::Arc::clone(d);
            let Kind::Inductive { all, .. } = &d.kind else {
                unreachable!()
            };
            if args[..np].iter().any(|&a| input.t.short_bound_at(a) > 0) {
                return Err(format!("invalid nested inductive datatype '{}', nested inductive datatypes parameters cannot contain local variables.", input.env.names()[n as usize]).into());
            }
            let us = if empty {
                smallvec::SmallVec::new()
            } else {
                input.t.const_universe_args(f)
            };
            let nested = input.t.apps(f, &args[..np]);
            if let Some(&(aux, _)) = self
                .mapping
                .iter()
                .find(|(_, x)| input.t.same_nested_key(*x, nested))
            {
                let aux = input.t.constant(aux, &self.levels);
                let aux = input.t.apps(aux, &self.params);
                return Ok(input.t.apps(aux, &args[np..]));
            }
            self.groups.push(self.mapping.len());
            let mut result = None;
            let mut at = 0;
            while at < all.len() {
                let j = all[at];
                let aux = self.add_auxiliary(input, j, &us, &args[..np])?;
                if j == n {
                    let aux = input.t.constant(aux, &self.levels);
                    let aux = input.t.apps(aux, &self.params);
                    result = Some(input.t.apps(aux, &args[np..]));
                }
                at += 1;
            }
            return result.ok_or_else(|| "nested mutual group missing its member".into());
        }
        let node = match input.t.view_node(e) {
            crate::term::NodeView::App(a, b) => Node::App(self.replace(input, a)?, self.replace(input, b)?),
            crate::term::NodeView::Pi(a, b) => Node::Pi(self.replace(input, a)?, self.replace(input, b)?),
            crate::term::NodeView::Lam(a, b) => Node::Lam(self.replace(input, a)?, self.replace(input, b)?),
            crate::term::NodeView::Let(a, b, c) => Node::Let(
                self.replace(input, a)?,
                self.replace(input, b)?,
                self.replace(input, c)?,
            ),
            crate::term::NodeView::Proj(n, i, a) => Node::Proj(n, i, self.replace(input, a)?),
            _ => input.t.unpack(e),
        };
        Ok(input.t.node(node))
    }
    fn restore_all(
        &self,
        input: &mut Input,
        es: &[Expr],
        recmap: &[(Name, Name)],
    ) -> Result<Vec<Expr>> {
        let mut out = Vec::with_capacity(es.len());
        for &e in es {
            out.push(self.restore(input, e, recmap)?);
        }
        Ok(out)
    }
    /// Add the auxiliary inductive type, and its constructors, that stands
    /// for member `j` of a nested occurrence's group applied to `params`.
    fn add_auxiliary(
        &mut self,
        input: &mut Input,
        j: Name,
        us: &[Level],
        params: &[Expr],
    ) -> Result<Name> {
        let jd = input.env.get(j)?.clone();
        let Kind::Inductive {
            indices, ctors: cs, ..
        } = &jd.kind
        else {
            return Err("nested mutual group is not inductive".into());
        };
        let aux = self.auxiliary_name(input, j)?;
        let jf = input.t.constant(j, us);
        let nested = input.t.apps(jf, params);
        self.mapping.push((aux, nested));
        let mut ty = copy_levels(&mut input.t, jd.ty, &jd.params, us)?;
        ty = self.instantiate_params(input, ty, params)?;
        ty = self.bind(input, ty, false);
        let mut auxctors = Vec::new();
        for (idx, &cn) in cs.iter().enumerate() {
            auxctors.push(self.add_auxiliary_ctor(input, j, aux, idx, cn, us, params)?);
        }
        self.ind_names.push(aux);
        self.inds.push(Ind {
            d: Decl {
                name: aux,
                params: self.ps.clone(),
                ty,
                kind: Kind::Axiom,
                unsafe_: self.unsafe_,
                partial: false,
                identity: None,
            },
            params: self.np,
            indices: *indices,
            ctors: auxctors,
            nested: 0,
            recursive: false,
            reflexive: false,
            all: Vec::new(),
        });
        Ok(aux)
    }
    /// Each container's recorded result and index levels, at the universes
    /// of its occurrence, agree with those of its auxiliary.
    fn check_container_levels(&self, input: &mut Input, result: Level, index_levels: &[Level]) -> Result<()> {
        for (aux, occurrence) in &self.mapping {
            let mut head = *occurrence;
            while let crate::term::NodeView::App(f, _) = input.t.view_node(head) {
                head = f;
            }
            let crate::term::NodeView::Const(container, empty) = input.t.view_node(head) else {
                return Err("nested occurrence is not headed by its container".into());
            };
            let us = if empty {
                smallvec::SmallVec::new()
            } else {
                input.t.const_universe_args(head)
            };
            let (level, index, params) = {
                let d = input.env.get(container)?;
                let Kind::Inductive { result, index, .. } = &d.kind else {
                    return Err("nested mutual group is not inductive".into());
                };
                (*result, *index, d.params.clone())
            };
            let level = input.t.subst_level(level, &params, us.as_slice());
            if !input.t.level_eq(level, result) {
                return Err("nested container's universe level differs from its block's".into());
            }
            let position = self.inds.iter().position(|i| i.d.name == *aux).ok_or("missing nested auxiliary")?;
            let index = input.t.subst_level(index, &params, us.as_slice());
            if !input.t.level_eq(index, index_levels[position]) {
                return Err("nested container's index level differs from its auxiliary's".into());
            }
        }
        Ok(())
    }
    /// A fresh name for the auxiliary inductive type standing for `j`.
    fn auxiliary_name(&mut self, input: &mut Input, j: Name) -> Result<Name> {
        if let Some(aux) = self.fresh_local_name(input.env.names().len())? {
            return Ok(aux);
        }
        loop {
            let prefix = input.env.name("_nested");
            let base = input.env.replace_prefix(j, 0, prefix).unwrap();
            let mut suffix = String::from("_");
            push_decimal(&mut suffix, self.next as u64);
            let aux = input.env.append_after(base, &suffix);
            self.next += 1;
            if !input.env.decls().contains_key(&aux) && !self.inds.iter().any(|i| i.d.name == aux) {
                return Ok(aux);
            }
        }
    }
    /// Add the constructor of auxiliary `aux` standing for constructor `cn`,
    /// number `idx` of `j`.
    #[allow(clippy::too_many_arguments)]
    fn add_auxiliary_ctor(
        &mut self,
        input: &mut Input,
        j: Name,
        aux: Name,
        idx: usize,
        cn: Name,
        us: &[Level],
        params: &[Expr],
    ) -> Result<Name> {
        let cd = input.env.get(cn)?.clone();
        let an = match self.fresh_local_name(input.env.names().len())? {
            Some(an) => an,
            None => input
                .env
                .replace_prefix(cn, j, aux)
                .ok_or("constructor is outside inductive namespace")?,
        };
        let mut cty = copy_levels(&mut input.t, cd.ty, &cd.params, us)?;
        cty = self.instantiate_params(input, cty, params)?;
        cty = self.bind(input, cty, false);
        let arity = pi_arity(&input.t, cty);
        if arity < self.np {
            return Err("nested constructor arity".into());
        }
        let d = Decl {
            name: an,
            params: self.ps.clone(),
            ty: cty,
            kind: Kind::Axiom,
            unsafe_: self.unsafe_,
            partial: false,
            identity: None,
        };
        self.ctors.push(Ctor {
            d,
            induct: aux,
            index: idx,
            params: self.np,
            fields: arity - self.np,
        });
        self.ctor_mapping.push((an, cn, aux));
        Ok(an)
    }
    fn restore(&self, input: &mut Input, e: Expr, recmap: &[(Name, Name)]) -> Result<Expr> {
        let (f, args) = input.t.spine(e);
        if let crate::term::NodeView::Const(n, empty) = input.t.view_node(f) {
            if let Some(&(_, new)) = recmap.iter().find(|(old, _)| *old == n) {
                let us = if empty {
                    smallvec::SmallVec::new()
                } else {
                    input.t.const_universe_args(f)
                };
                let nf = input.t.constant(new, &us);
                let args = self.restore_all(input, &args, recmap)?;
                return Ok(input.t.apps(nf, &args));
            }
            let (aux, nf) = if let Some(&(_, base)) = self.mapping.iter().find(|(aux, _)| *aux == n)
            {
                (n, base)
            } else if let Some(&(_, old, aux)) =
                self.ctor_mapping.iter().find(|(an, _, _)| *an == n)
            {
                let base = self
                    .mapping
                    .iter()
                    .find(|(an, _)| *an == aux)
                    .ok_or("missing nested mapping")?
                    .1;
                let (f, args) = input.t.spine(base);
                let crate::term::NodeView::Const(_, base_empty) = input.t.view_node(f) else {
                    unreachable!()
                };
                let us = if base_empty {
                    smallvec::SmallVec::new()
                } else {
                    input.t.const_universe_args(f)
                };
                let cf = input.t.constant(old, &us);
                (aux, input.t.apps(cf, &args))
            } else {
                (0, e)
            };
            if aux != 0 {
                if args.len() < self.np {
                    let what = if self.mapping.iter().any(|(name, _)| *name == n) { "type" } else { "constructor" };
                    return Err(format!("failed to restore nested inductive types, auxiliary {what} is not applied to all parameters").into());
                }
                // Mapping values use the global parameters; bind then instantiate with this occurrence's arguments.
                let template = self.bind(input, nf, true);
                let mut nf = template;
                for &a in &args[..self.np] {
                    let crate::term::NodeView::Lam(_, body) = input.t.view_node(nf) else {
                        return Err("invalid nested restoration template".into());
                    };
                    let a = self.restore(input, a, recmap)?;
                    nf = input.t.subst(body, a);
                }
                let extra = self.restore_all(input, &args[self.np..], recmap)?;
                return Ok(input.t.apps(nf, &extra));
            }
        }
        let node = match input.t.view_node(e) {
            crate::term::NodeView::App(a, b) => Node::App(
                self.restore(input, a, recmap)?,
                self.restore(input, b, recmap)?,
            ),
            crate::term::NodeView::Pi(a, b) => Node::Pi(
                self.restore(input, a, recmap)?,
                self.restore(input, b, recmap)?,
            ),
            crate::term::NodeView::Lam(a, b) => Node::Lam(
                self.restore(input, a, recmap)?,
                self.restore(input, b, recmap)?,
            ),
            crate::term::NodeView::Let(a, b, c) => Node::Let(
                self.restore(input, a, recmap)?,
                self.restore(input, b, recmap)?,
                self.restore(input, c, recmap)?,
            ),
            crate::term::NodeView::Proj(n, i, a) => Node::Proj(n, i, self.restore(input, a, recmap)?),
            _ => input.t.unpack(e),
        };
        Ok(input.t.node(node))
    }
    /// Recursor `d` of the auxiliary block with the auxiliary types and
    /// constructors replaced by the nested occurrences they stand for.
    fn restore_recursor(
        &self,
        input: &mut Input,
        d: Decl,
        recmap: &[(Name, Name)],
    ) -> Result<Decl> {
        let name = recmap
            .iter()
            .find(|(old, _)| *old == d.name)
            .map_or(d.name, |(_, new)| *new);
        let ty = self.restore_binders(input, d.ty, recmap)?;
        let Kind::Recursor {
            params,
            indices,
            motives,
            minors,
            rules,
            k,
            induct,
        } = d.kind
        else {
            unreachable!()
        };
        let mut newrules = Vec::new();
        for rule in rules {
            let ctor = self
                .ctor_mapping
                .iter()
                .find(|(aux, _, _)| *aux == rule.ctor)
                .map_or(rule.ctor, |(_, old, _)| *old);
            let rhs = self.restore_binders(input, rule.rhs, recmap)?;
            newrules.push(Rule {
                ctor,
                nfields: rule.nfields,
                rhs,
            });
        }
        let induct =
            self.mapping
                .iter()
                .find(|(aux, _)| *aux == induct)
                .map_or(induct, |(_, e)| {
                    let (f, _) = input.t.head_arity(*e);
                    if let crate::term::NodeView::Const(n, _) = input.t.view_node(f) {
                        n
                    } else {
                        unreachable!()
                    }
                });
        Ok(Decl {
            name,
            params: d.params,
            ty,
            kind: Kind::Recursor {
                params,
                indices,
                motives,
                minors,
                rules: newrules,
                k,
                induct,
            },
            unsafe_: d.unsafe_,
            partial: false,
            identity: None,
        })
    }
    fn restore_binders(
        &self,
        input: &mut Input,
        mut e: Expr,
        recmap: &[(Name, Name)],
    ) -> Result<Expr> {
        let lambda = matches!(input.t.view_node(e), crate::term::NodeView::Lam(..));
        for &p in &self.params {
            let body = match input.t.view_node(e) {
                crate::term::NodeView::Pi(_, b) | crate::term::NodeView::Lam(_, b) => b,
                _ => return Err("failed to restore nested inductive types, fewer binders than parameters".into()),
            };
            e = input.t.subst(body, p);
        }
        let e = self.restore(input, e, recmap)?;
        Ok(self.bind(input, e, lambda))
    }
}

fn collect_tmpl_ctor_tys(ctors: &[Ctor], induct: Name) -> Vec<Expr> {
    let mut tmpl_tys = Vec::new();
    for c in ctors {
        if c.induct == induct {
            tmpl_tys.push(c.d.ty);
        }
    }
    tmpl_tys
}

fn collect_block_ctors(ctors: &[Ctor], induct: Name) -> Vec<Ctor> {
    let mut block_ctors = Vec::new();
    for c in ctors {
        if c.induct == induct {
            block_ctors.push(c.clone());
        }
    }
    block_ctors
}

fn zero_rank_scan_family(
    t: &crate::term::Terms,
    block_np: usize,
    g: usize,
    family: &[(usize, Vec<Expr>, Vec<Ctor>)],
    target_map: &FxHashMap<Name, Name>,
    group_of: &FxHashMap<Name, usize>,
    edges: &mut FxHashSet<(usize, usize)>,
) -> Result<()> {
    for (np_tmpl, tmpl_tys, block_ctors) in family {
        if tmpl_tys.len() != block_ctors.len() {
            return Err("zero-capable nested inductive template constructor count mismatch".into());
        }
        for cidx in 0..block_ctors.len() {
            zero_rank_scan_ctor(
                t,
                *np_tmpl,
                block_np,
                g,
                tmpl_tys[cidx],
                &block_ctors[cidx],
                target_map,
                group_of,
                edges,
            )?;
        }
    }
    Ok(())
}

fn find_nested_key(mapping: &[(Name, Expr)], t: &crate::term::Terms, inst_occ: Expr) -> Option<Name> {
    let mut i = 0;
    while i < mapping.len() {
        let (cand_aux, cand_occ) = mapping[i];
        if t.same_nested_key(cand_occ, inst_occ) {
            return Some(cand_aux);
        }
        i += 1;
    }
    None
}

fn zero_rank_peel_domains(
    t: &crate::term::Terms,
    mut cur: Expr,
    skip: usize,
    fields: usize,
    arity_msg: &'static str,
    field_msg: &'static str,
) -> Result<Vec<Expr>> {
    for _ in 0..skip {
        let crate::term::NodeView::Pi(_, b) = t.view_node(cur) else {
            return Err(arity_msg.into());
        };
        cur = b;
    }
    let mut domains = Vec::with_capacity(fields);
    for _ in 0..fields {
        let crate::term::NodeView::Pi(dom, b) = t.view_node(cur) else {
            return Err(field_msg.into());
        };
        domains.push(dom);
        cur = b;
    }
    Ok(domains)
}

#[allow(clippy::too_many_arguments)]
fn zero_rank_scan_ctor(
    t: &crate::term::Terms,
    np_tmpl: usize,
    block_np: usize,
    g: usize,
    tmpl_ty: Expr,
    b_ctor: &Ctor,
    target_map: &FxHashMap<Name, Name>,
    group_of: &FxHashMap<Name, usize>,
    edges: &mut FxHashSet<(usize, usize)>,
) -> Result<()> {
    let t_domains = zero_rank_peel_domains(
        t,
        tmpl_ty,
        np_tmpl,
        b_ctor.fields,
        "zero-capable nested inductive template constructor arity mismatch",
        "zero-capable nested inductive template field count mismatch",
    )?;
    let b_domains = zero_rank_peel_domains(
        t,
        b_ctor.d.ty,
        block_np,
        b_ctor.fields,
        "zero-capable nested inductive constructor arity mismatch",
        "zero-capable nested inductive constructor field count mismatch",
    )?;
    for fidx in 0..t_domains.len() {
        zero_rank_scan_field(t, g, t_domains[fidx], b_domains[fidx], target_map, group_of, edges)?;
    }
    Ok(())
}

fn zero_rank_scan_field(
    t: &crate::term::Terms,
    g: usize,
    ti: Expr,
    bi: Expr,
    target_map: &FxHashMap<Name, Name>,
    group_of: &FxHashMap<Name, usize>,
    edges: &mut FxHashSet<(usize, usize)>,
) -> Result<()> {
    let mut t_tail = ti;
    while let crate::term::NodeView::Pi(_, b) = t.view_node(t_tail) {
        t_tail = b;
    }
    let (th, _) = t.spine(t_tail);
    let expected_aux = match t.view_node(th) {
        crate::term::NodeView::Const(tau, _) => target_map.get(&tau).copied(),
        _ => None,
    };
    let mut pi_doms = Vec::new();
    let mut b_tail = bi;
    while let crate::term::NodeView::Pi(dom, b) = t.view_node(b_tail) {
        pi_doms.push(dom);
        b_tail = b;
    }
    let (bh, b_args) = t.spine(b_tail);
    let matched = matches!(
        (expected_aux, t.view_node(bh)),
        (Some(exp), crate::term::NodeView::Const(h, _)) if h == exp
    );
    let mut todo = if matched {
        let mut v = pi_doms;
        v.extend_from_slice(b_args.as_slice());
        v
    } else {
        vec![bi]
    };
    let mut seen = FxHashSet::default();
    while let Some(e) = todo.pop() {
        if !seen.insert(e) {
            continue;
        }
        match t.view_node(e) {
            crate::term::NodeView::Const(n, _) => {
                if let Some(&g_prime) = group_of.get(&n) {
                    if g_prime == g {
                        return Err("zero-capable nested inductive group depends on itself".into());
                    }
                    edges.insert((g_prime, g));
                }
            }
            crate::term::NodeView::App(a, b)
            | crate::term::NodeView::Pi(a, b)
            | crate::term::NodeView::Lam(a, b) => {
                todo.push(a);
                todo.push(b);
            }
            crate::term::NodeView::Let(a, b, c) => {
                todo.push(a);
                todo.push(b);
                todo.push(c);
            }
            crate::term::NodeView::Proj(_, _, a) => todo.push(a),
            _ => {}
        }
    }
    Ok(())
}

fn zero_rank_check_acyclic(ngroups: usize, edges: &FxHashSet<(usize, usize)>) -> Result<()> {
    let mut waiting = vec![0usize; ngroups];
    let mut users = vec![Vec::new(); ngroups];
    for &(from, to) in edges {
        waiting[to] += 1;
        users[from].push(to);
    }
    let mut order = Vec::with_capacity(ngroups);
    for g in 0..ngroups {
        if waiting[g] == 0 {
            order.push(g);
        }
    }
    let mut at = 0;
    while at < order.len() {
        let h = order[at];
        at += 1;
        for &u in &users[h] {
            waiting[u] -= 1;
            if waiting[u] == 0 {
                order.push(u);
            }
        }
    }
    if order.len() != ngroups {
        return Err("zero-capable nested inductive groups have a cycle".into());
    }
    Ok(())
}

/// Check the type and rule right-hand sides of a restored recursor.
fn check_restored(input: &mut Input, config: crate::limits::Config, checks: &mut Store, d: &Decl) -> Result<()> {
    let context = input.context();
    let store = input.stage_store(checks, &context);
    let mut ck = Checker::with_safety(
        config,
        std::mem::take(&mut input.t),
        &input.env,
        &context,
        store,
        d.params.clone(),
        d.unsafe_,
    );
    let r = restored_types(&mut ck, d);
    (input.t, *checks) = ck.into_parts();
    r
}
fn restored_types(ck: &mut Checker<'_>, d: &Decl) -> Result<()> {
    ck.infer_sort(d.ty, true)?;
    if let Kind::Recursor { rules, .. } = &d.kind {
        for rule in rules {
            ck.infer(rule.rhs, true)?;
        }
    }
    Ok(())
}
/// The nested block's auxiliary generation, on the declarations `with_saved_decls` restores: the generated block, its
/// container levels checked, its recursors restored to the original block's names.
fn generate_auxiliary(
    input: &mut Input,
    config: crate::limits::Config,
    checks: &mut Store,
    nested: &Nested,
    inds: &[Ind],
    ctors: &[Ctor],
    auxrecnames: &[Name],
    recmap: &[(Name, Name)],
) -> Result<(bool, bool, Level, Vec<Level>, Vec<Decl>)> {
    let (generated, recursive, reflexive, result, index_levels) =
        generate(input, config, checks, &nested.inds, &nested.ctors, auxrecnames)
            .map_err(|error| nested.source_error(input, inds, ctors, error))?;
    nested.check_container_levels(input, result, &index_levels)?;
    let index_levels = index_levels[..inds.len()].to_vec();
    let restored = nested.restore_recursors(input, generated, recmap)
        .map_err(|error| generation_error(input, &nested.inds, &nested.ctors, auxrecnames, error))?;
    Ok((recursive, reflexive, result, index_levels, restored))
}
/// Match an application `C a_0 ... a_{np-1} ...` whose head `C` is an installed inductive
/// container (not in `skip_containers`) with `np > 0` parameters, at least `np` arguments, and
/// a block mention in its parameter prefix. Shared by `may_have_nested` and `Nested::replace_uncached`.
fn nested_container_hit<'a>(
    t: &crate::term::Terms,
    env: &'a Environment,
    e: Expr,
    skip_containers: &[Name],
    mentions_block: impl FnOnce(&[Expr]) -> bool,
) -> Option<(Expr, Name, bool, &'a std::sync::Arc<Decl>, usize, crate::small_args::Arguments)> {
    let (f, args) = t.spine(e);
    let crate::term::NodeView::Const(n, empty) = t.view_node(f) else {
        return None;
    };
    if skip_containers.contains(&n) {
        return None;
    }
    let d = env.decls().get(&n)?;
    let Kind::Inductive { params, .. } = &d.kind else {
        return None;
    };
    let np = *params;
    if np > 0 && args.len() >= np && mentions_block(&args[..np]) {
        Some((f, n, empty, d, np, args))
    } else {
        None
    }
}

/// Conservative read-only check for whether `Nested::new` + `replace_ctors`
/// can find a nested occurrence (`nnested > 0`) or fail before `generate`
/// (syntactic parameter arity or mismatched export `numNested`).
/// Returning `false` guarantees `Nested::replace_ctors` would leave `mapping`
/// empty with no error, so `generate_nested` can call `generate` directly.
fn may_have_nested(
    input: &Input,
    inds: &[Ind],
    ctors: &[Ctor],
    records: &BlockRecords,
) -> bool {
    if let BlockRecords::Export(_) = records
        && inds.iter().any(|i| i.nested != 0)
    {
        return true;
    }
    let np = inds[0].params;
    if pi_arity(&input.t, inds[0].d.ty) < np {
        return true;
    }
    let mut bodies = Vec::with_capacity(ctors.len());
    for c in ctors {
        let mut ty = c.d.ty;
        for _ in 0..np {
            let crate::term::NodeView::Pi(_, b) = input.t.view_node(ty) else {
                return true;
            };
            ty = b;
        }
        bodies.push(ty);
    }
    let names: Vec<Name> = inds.iter().map(|i| i.d.name).collect();
    let nat_lit = literal_has_occ(&input.env, &NAT_LITERAL_NAMES, &names);
    let str_lit = literal_has_occ(&input.env, &STRING_LITERAL_NAMES, &names);
    let mut mentions: FxHashMap<Expr, bool> = FxHashMap::default();
    let mut todo: Vec<(Expr, bool)> = Vec::new();
    for body in bodies {
        todo.push((body, false));
        while let Some((e, done)) = todo.pop() {
            if !done {
                if mentions.contains_key(&e) {
                    continue;
                }
                match input.t.view_node(e) {
                    crate::term::NodeView::Const(n, _) => {
                        mentions.insert(e, names.contains(&n));
                    }
                    crate::term::NodeView::Nat => {
                        mentions.insert(e, nat_lit);
                    }
                    crate::term::NodeView::Str => {
                        mentions.insert(e, str_lit);
                    }
                    crate::term::NodeView::App(a, b)
                    | crate::term::NodeView::Pi(a, b)
                    | crate::term::NodeView::Lam(a, b) => {
                        todo.push((e, true));
                        todo.push((b, false));
                        todo.push((a, false));
                    }
                    crate::term::NodeView::Let(a, b, c) => {
                        todo.push((e, true));
                        todo.push((c, false));
                        todo.push((b, false));
                        todo.push((a, false));
                    }
                    crate::term::NodeView::Proj(_, _, a) => {
                        todo.push((e, true));
                        todo.push((a, false));
                    }
                    _ => {
                        mentions.insert(e, false);
                    }
                }
            } else {
                if mentions.contains_key(&e) {
                    continue;
                }
                let m = match input.t.view_node(e) {
                    crate::term::NodeView::App(a, b) => {
                        let m = mentions[&a] || mentions[&b];
                        if m
                            && nested_container_hit(
                                &input.t,
                                &input.env,
                                e,
                                &[],
                                |param_args| param_args.iter().any(|arg| mentions[arg]),
                            )
                            .is_some()
                        {
                            return true;
                        }
                        m
                    }
                    crate::term::NodeView::Pi(a, b) | crate::term::NodeView::Lam(a, b) => {
                        mentions[&a] || mentions[&b]
                    }
                    crate::term::NodeView::Let(a, b, c) => {
                        mentions[&a] || mentions[&b] || mentions[&c]
                    }
                    crate::term::NodeView::Proj(n, _, a) => names.contains(&n) || mentions[&a],
                    _ => unreachable!("only compound nodes are pushed with done=true"),
                };
                mentions.insert(e, m);
            }
        }
    }
    false
}
fn generate_nested(
    input: &mut Input,
    config: crate::limits::Config,
    checks: &mut Store,
    inds: &[Ind],
    ctors: &[Ctor],
    recnames: &[Name],
    records: &BlockRecords,
) -> Result<(Vec<Decl>, bool, bool, usize, Level, Vec<Level>)> {
    if !may_have_nested(input, inds, ctors, records) {
        let (generated, recursive, reflexive, result, index_levels) =
            generate(input, config, checks, inds, ctors, recnames)?;
        return Ok((generated, recursive, reflexive, 0, result, index_levels));
    }
    let mut nested = Nested::new(input, config, checks, inds, ctors)?;
    nested.replace_ctors(input)?;
    nested.group_order(input)?;
    let nnested = nested.mapping.len();
    if let BlockRecords::Export(_) = records {
        if inds.iter().any(|i| i.nested != nnested) {
            return Err("nested inductive count mismatch".into());
        }
    }
    if nnested == 0 {
        return Err("nested inductive block had no nested occurrences".into());
    }
    nested.set_nested_count(nnested);
    let (auxrecnames, recmap) = nested.recursor_names(input, inds, recnames)?;
    // The declarations are saved while the auxiliary block is generated and restored once its recursors are; on an
    // error they stay as generation left them, as the error reports.
    let (recursive, reflexive, result, index_levels, restored) =
        input.with_saved_decls(|input| generate_auxiliary(input, config, checks, &nested, inds, ctors, &auxrecnames, &recmap))?;
    nested.check_zero_rank(input, result)?;
    // Check the original constructors, including their nested parameters,
    // with only the group's formers declared, so they cannot mention the
    // group's constructors or recursors.
    checks.reset_keeping_verdicts();
    declare_inductives(input, inds, recursive, result, &index_levels)
        .map_err(|error| package_error(input, inds, ctors, &restored, error))?;
    nested.check_original_ctors(input, checks, inds, ctors, result)
        .map_err(|error| package_error(input, inds, ctors, &restored, error))?;
    nested.check_occurrences(input, checks)
        .map_err(|error| package_error(input, inds, ctors, &restored, error))?;
    declare_constructors(input, ctors, inds[0].params)
        .map_err(|error| package_error(input, inds, ctors, &restored, error))?;
    let known = input.context().known();
    dependencies::check(input, known, inds, ctors, &restored)
        .map_err(|error| package_error(input, inds, ctors, &restored, error))?;
    declare(input, &without_rules(&restored))
        .map_err(|error| package_error(input, inds, ctors, &restored, error))?;
    check_all_restored(input, config, checks, &restored)
        .map_err(|error| package_error(input, inds, ctors, &restored, error))?;
    check_computation_rules(input, config, checks, &restored)
        .map_err(|error| package_error(input, inds, ctors, &restored, error))?;
    install_rules(input, checks, &restored);
    Ok((restored, recursive, reflexive, nnested, result, index_levels))
}
/// Publish the metadata derived from the checked constructor expansion.
fn install_inductive_metadata(
    input: &mut Input,
    inds: &[Ind],
    recursive: bool,
    reflexive: bool,
    nested: usize,
    result: Level,
    index_levels: &[Level],
) {
    for (i, &index) in inds.iter().zip(index_levels) {
        let mut d = i.d.clone();
        d.kind = Kind::Inductive {
            params: i.params,
            indices: i.indices,
            ctors: i.ctors.clone(),
            all: i.all.clone(),
            recursive,
            reflexive,
            nested,
            result,
            index,
        };
        d.identity = Some(std::sync::Arc::new(Identity::Inductive {
            params: i.params,
            indices: i.indices,
            ctors: i.ctors.clone(),
            all: i.all.clone(),
            recursive,
            reflexive,
            nested,
            unsafe_: i.d.unsafe_,
        }));
        replace(input, d);
    }
}
/// Install the original inductive signatures for restored nested recursors.
fn declare_inductives(
    input: &mut Input,
    inds: &[Ind],
    recursive: bool,
    result: Level,
    index_levels: &[Level],
) -> Result<()> {
    let names = inds.iter().map(|i| i.d.name).collect::<Vec<_>>();
    for (i, &index) in inds.iter().zip(index_levels) {
        let mut d = i.d.clone();
        d.identity = Some(std::sync::Arc::new(Identity::Inductive {
            params: i.params, indices: i.indices, ctors: i.ctors.clone(), all: i.all.clone(),
            nested: i.nested, recursive: i.recursive, reflexive: i.reflexive, unsafe_: i.d.unsafe_,
        }));
        d.kind = Kind::Inductive {
            params: inds[0].params,
            indices: i.indices,
            ctors: i.ctors.clone(),
            recursive,
            reflexive: i.reflexive,
            nested: i.nested,
            all: names.clone(),
            result,
            index,
        };
        input.insert_decl(d)?;
    }
    Ok(())
}
fn declare_constructors(input: &mut Input, ctors: &[Ctor], np: usize) -> Result<()> {
    for c in ctors {
        let mut d = c.d.clone();
        d.kind = Kind::Constructor {
            induct: c.induct,
            params: np,
            fields: c.fields,
        };
        input.insert_decl(d)?;
    }
    Ok(())
}
fn declare(input: &mut Input, decls: &[Decl]) -> Result<()> {
    for d in decls {
        input.insert_decl(d.clone())?;
    }
    Ok(())
}
fn check_all_restored(input: &mut Input, config: crate::limits::Config, checks: &mut Store, restored: &[Decl]) -> Result<()> {
    for d in restored {
        check_restored(input, config, checks, d)?;
    }
    Ok(())
}

#[cfg(test)]
include!("../tests/unit/inductive.rs");
