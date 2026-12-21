//! Core expression queries and immutable cache lookups used by the symbolic simplifier and grind.
#![forbid(unsafe_code)]
use super::*;
use lean_rt::typed::Erased;
use lean_rt::view::{Array, Bool, IoResult, Prod, StRef, Str};
use lean_rt::views::{AssocListView, TreeImpl, TreeImplMut, TreeImplView};

/// The value of `key` in a `NameMap` or `NameSet` (the same size-balanced tree in `Name.quickCmp` order), borrowed
/// from the tree.
pub(in crate::elab::lean_meta) fn name_tree_value<'a, V>(mut tree: Ref<'a, TreeImpl<lean::Name, V>>, key: Ref<lean::Name>) -> Option<Ref<'a, V>> {
    let hk = key.hash();
    while let TreeImplView::Inner(n) = tree.view() {
        let k = n.k();
        let hb = k.hash();
        if hk < hb {
            tree = n.l();
        } else if hk > hb {
            tree = n.r();
        } else if key.same(k) {
            return Some(n.v());
        } else {
            match lean_rt::name::quick_cmp_same_hash(key, k) {
                std::cmp::Ordering::Less => tree = n.l(),
                std::cmp::Ordering::Greater => tree = n.r(),
                std::cmp::Ordering::Equal => return Some(n.v()),
            }
        }
    }
    None
}

/// A tree of names, as `NameMap α` and `NameSet` are.
type NameTree = TreeImpl<lean::Name, Any>;

lean_rt::prim! {
    /// `NameMap.find?`.
    fn name_map_find[C: Core](_rt: H<C>) for lean_rt::overrides::NameMapFind => (_a, tree, key) -> Obj<Opt<Any>> {
        Ok(name_tree_value(tree, key).map_or_else(Obj::none, |v| Obj::some(v.to_owned())))
    }
}
lean_rt::prim! {
    /// `NameMap.find?`'s tree lookup.
    fn name_tree_find[C: Core](_rt: H<C>) for lean_rt::overrides::DTreeMapImplConstGetAtredArg => (tree, key) -> Obj<Opt<Any>> {
        Ok(name_tree_value(tree, key).map_or_else(Obj::none, |v| Obj::some(v.to_owned())))
    }
}
lean_rt::prim! {
    /// `NameMap.contains`.
    fn name_map_contains[C: Core](_rt: H<C>) for lean_rt::overrides::NameMapContains => (_a, tree, key) -> bool {
        Ok(name_tree_value(tree, key).is_some())
    }
}
lean_rt::prim! {
    /// `NameSet.contains`.
    fn name_set_contains[C: Core](_rt: H<C>) for lean_rt::overrides::NameSetContains => (tree, key) -> bool {
        Ok(name_tree_value(tree, key).is_some())
    }
}
lean_rt::prim! {
    /// `NameMap.contains`'s tree lookup.
    fn name_tree_contains[C: Core](_rt: H<C>) for lean_rt::overrides::DTreeMapImplContainsAtredArg => (key, tree) -> bool {
        Ok(name_tree_value(tree, key).is_some())
    }
}

const TREE_DELTA: usize = 3;
const TREE_RATIO: usize = 2;

#[inline(always)]
fn tree_leaf<K, V>() -> Obj<TreeImpl<K, V>> {
    Obj::<TreeImpl<K, V>>::leaf()
}

#[inline(always)]
fn tree_size<K, V>(t: Ref<'_, TreeImpl<K, V>>) -> Option<usize> {
    match t.view() {
        TreeImplView::Leaf => Some(0),
        TreeImplView::Inner(n) => n.size().to_machine(),
    }
}

#[inline(always)]
fn tree_inner<K, V>(
    sz: usize,
    k: Obj<K>,
    v: Obj<V>,
    l: Obj<TreeImpl<K, V>>,
    r: Obj<TreeImpl<K, V>>,
) -> Obj<TreeImpl<K, V>> {
    Obj::<TreeImpl<K, V>>::inner(Obj::small(sz), k, v, l, r)
}

#[inline(always)]
fn mut_inner<K, V>(m: &lean_rt::views::TreeImplInnerMut<K, V>) -> lean_rt::views::TreeImplInner<'_, K, V> {
    let TreeImplView::Inner(n) = m.get().view() else { unreachable!() };
    n
}

#[inline]
fn unpack_tree_inner<K, V>(
    t: Obj<TreeImpl<K, V>>,
    empty_key: impl Fn() -> Obj<K>,
) -> Option<(usize, Obj<K>, Obj<V>, Obj<TreeImpl<K, V>>, Obj<TreeImpl<K, V>>)> {
    if matches!(t.borrow().view(), TreeImplView::Leaf) {
        return None;
    }
    if t.is_exclusive() {
        let TreeImplMut::Inner(mut m) = t.into_mut() else { unreachable!() };
        let sz = mut_inner(&m).size().to_machine()?;
        let k = m.replace_k(empty_key());
        let v = mut_inner(&m).v().to_owned();
        let l = m.replace_l(tree_leaf());
        let r = m.replace_r(tree_leaf());
        Some((sz, k, v, l, r))
    } else {
        let TreeImplView::Inner(n) = t.borrow().view() else { unreachable!() };
        let sz = n.size().to_machine()?;
        Some((sz, n.k().to_owned(), n.v().to_owned(), n.l().to_owned(), n.r().to_owned()))
    }
}

#[inline]
fn is_leaf_children<K, V>(t: Ref<'_, TreeImpl<K, V>>) -> bool {
    let TreeImplView::Inner(n) = t.view() else { return false };
    matches!(n.l().view(), TreeImplView::Leaf) && matches!(n.r().view(), TreeImplView::Leaf)
}

/// Lean's `Std.DTreeMap.Internal.Impl.balanceL!` (`delta = 3`, `ratio = 2`).
fn balance_l<K, V>(
    k: Obj<K>,
    v: Obj<V>,
    l: Obj<TreeImpl<K, V>>,
    r: Obj<TreeImpl<K, V>>,
    empty_key: impl Fn() -> Obj<K> + Copy,
) -> Option<Obj<TreeImpl<K, V>>> {
    let rs = tree_size(r.borrow())?;
    let ls = tree_size(l.borrow())?;
    if rs == 0 {
        if ls == 0 {
            return Some(tree_inner(1, k, v, tree_leaf(), tree_leaf()));
        }
        if is_leaf_children(l.borrow()) {
            return Some(tree_inner(2, k, v, l, tree_leaf()));
        }
        let (_, lk, lv, ll, lr) = unpack_tree_inner(l, empty_key)?;
        let lls = tree_size(ll.borrow())?;
        let lrs = tree_size(lr.borrow())?;
        if lls == 0 {
            let (_, lrk, lrv, _, _) = unpack_tree_inner(lr, empty_key)?;
            return Some(tree_inner(
                3,
                lrk,
                lrv,
                tree_inner(1, lk, lv, tree_leaf(), tree_leaf()),
                tree_inner(1, k, v, tree_leaf(), tree_leaf()),
            ));
        }
        if lrs == 0 {
            return Some(tree_inner(3, lk, lv, ll, tree_inner(1, k, v, tree_leaf(), tree_leaf())));
        }
        return Some(tree_inner(1 + ls, lk, lv, ll, tree_inner(1 + lrs, k, v, lr, tree_leaf())));
    }
    if ls == 0 {
        return Some(tree_inner(1 + rs, k, v, tree_leaf(), r));
    }
    if ls > TREE_DELTA * rs {
        let (_, lk, lv, ll, lr) = unpack_tree_inner(l, empty_key)?;
        let lls = tree_size(ll.borrow())?;
        let lrs = tree_size(lr.borrow())?;
        if lls == 0 || lrs == 0 {
            return None;
        }
        if lrs < TREE_RATIO * lls {
            return Some(tree_inner(1 + ls + rs, lk, lv, ll, tree_inner(1 + rs + lrs, k, v, lr, r)));
        }
        let (_, lrk, lrv, lrl, lrr) = unpack_tree_inner(lr, empty_key)?;
        let lrls = tree_size(lrl.borrow())?;
        let lrrs = tree_size(lrr.borrow())?;
        return Some(tree_inner(
            1 + ls + rs,
            lrk,
            lrv,
            tree_inner(1 + lls + lrls, lk, lv, ll, lrl),
            tree_inner(1 + rs + lrrs, k, v, lrr, r),
        ));
    }
    Some(tree_inner(1 + ls + rs, k, v, l, r))
}

/// Lean's `Std.DTreeMap.Internal.Impl.balanceR!` (`delta = 3`, `ratio = 2`).
fn balance_r<K, V>(
    k: Obj<K>,
    v: Obj<V>,
    l: Obj<TreeImpl<K, V>>,
    r: Obj<TreeImpl<K, V>>,
    empty_key: impl Fn() -> Obj<K> + Copy,
) -> Option<Obj<TreeImpl<K, V>>> {
    let ls = tree_size(l.borrow())?;
    let rs = tree_size(r.borrow())?;
    if ls == 0 {
        if rs == 0 {
            return Some(tree_inner(1, k, v, tree_leaf(), tree_leaf()));
        }
        if is_leaf_children(r.borrow()) {
            return Some(tree_inner(2, k, v, tree_leaf(), r));
        }
        let (_, rk, rv, rl, rr) = unpack_tree_inner(r, empty_key)?;
        let rls = tree_size(rl.borrow())?;
        let rrs = tree_size(rr.borrow())?;
        if rls == 0 {
            return Some(tree_inner(3, rk, rv, tree_inner(1, k, v, tree_leaf(), tree_leaf()), rr));
        }
        if rrs == 0 {
            let (_, rlk, rlv, _, _) = unpack_tree_inner(rl, empty_key)?;
            return Some(tree_inner(
                3,
                rlk,
                rlv,
                tree_inner(1, k, v, tree_leaf(), tree_leaf()),
                tree_inner(1, rk, rv, tree_leaf(), tree_leaf()),
            ));
        }
        return Some(tree_inner(1 + rs, rk, rv, tree_inner(1 + rls, k, v, tree_leaf(), rl), rr));
    }
    if rs == 0 {
        return Some(tree_inner(1 + ls, k, v, l, tree_leaf()));
    }
    if rs > TREE_DELTA * ls {
        let (_, rk, rv, rl, rr) = unpack_tree_inner(r, empty_key)?;
        let rls = tree_size(rl.borrow())?;
        let rrs = tree_size(rr.borrow())?;
        if rls == 0 || rrs == 0 {
            return None;
        }
        if rls < TREE_RATIO * rrs {
            return Some(tree_inner(1 + ls + rs, rk, rv, tree_inner(1 + ls + rls, k, v, l, rl), rr));
        }
        let (_, rlk, rlv, rll, rlr) = unpack_tree_inner(rl, empty_key)?;
        let rlls = tree_size(rll.borrow())?;
        let rlrs = tree_size(rlr.borrow())?;
        return Some(tree_inner(
            1 + ls + rs,
            rlk,
            rlv,
            tree_inner(1 + ls + rlls, k, v, l, rll),
            tree_inner(1 + rrs + rlrs, rk, rv, rlr, rr),
        ));
    }
    Some(tree_inner(1 + ls + rs, k, v, l, r))
}

#[inline(always)]
fn name_cmp(a: Ref<'_, lean::Name>, b: Ref<'_, lean::Name>) -> std::cmp::Ordering {
    a.quick_cmp(b)
}

fn tree_upsert_rec<K, V, A>(
    tree: Obj<TreeImpl<K, V>>,
    k: Obj<K>,
    arg: A,
    cmp: impl Fn(Ref<'_, K>, Ref<'_, K>) -> std::cmp::Ordering + Copy,
    empty_key: impl Fn() -> Obj<K> + Copy,
    on_new: impl FnOnce(A) -> Obj<V>,
    on_existing: impl FnOnce(A, Obj<V>) -> Obj<V>,
) -> Option<(Obj<TreeImpl<K, V>>, bool)> {
    if matches!(tree.borrow().view(), TreeImplView::Leaf) {
        return Some((tree_inner(1, k, on_new(arg), tree_leaf(), tree_leaf()), true));
    }
    let TreeImplMut::Inner(mut m) = tree.into_mut() else { unreachable!() };
    let ord = cmp(k.borrow(), mut_inner(&m).k());
    match ord {
        std::cmp::Ordering::Equal => {
            m.set_k(k);
            m.update_v(|old| on_existing(arg, old));
            Some((m.into_obj(), false))
        }
        std::cmp::Ordering::Less => {
            let l = m.replace_l(tree_leaf());
            let (l2, grew) = tree_upsert_rec(l, k, arg, cmp, empty_key, on_new, on_existing)?;
            if !grew {
                m.set_l(l2);
                return Some((m.into_obj(), false));
            }
            let ls2 = tree_size(l2.borrow())?;
            let rs = tree_size(mut_inner(&m).r())?;
            if (rs > 0 && ls2 <= TREE_DELTA * rs) || (rs == 0 && ls2 == 1) {
                m.set_l(l2);
                m.set_size(Obj::small(1 + ls2 + rs));
                return Some((m.into_obj(), true));
            }
            let nk = m.replace_k(empty_key());
            let nv = mut_inner(&m).v().to_owned();
            let r = m.replace_r(tree_leaf());
            drop(m);
            Some((balance_l(nk, nv, l2, r, empty_key)?, true))
        }
        std::cmp::Ordering::Greater => {
            let r = m.replace_r(tree_leaf());
            let (r2, grew) = tree_upsert_rec(r, k, arg, cmp, empty_key, on_new, on_existing)?;
            if !grew {
                m.set_r(r2);
                return Some((m.into_obj(), false));
            }
            let ls = tree_size(mut_inner(&m).l())?;
            let rs2 = tree_size(r2.borrow())?;
            if (ls > 0 && rs2 <= TREE_DELTA * ls) || (ls == 0 && rs2 == 1) {
                m.set_r(r2);
                m.set_size(Obj::small(1 + ls + rs2));
                return Some((m.into_obj(), true));
            }
            let nk = m.replace_k(empty_key());
            let nv = mut_inner(&m).v().to_owned();
            let l = m.replace_l(tree_leaf());
            drop(m);
            Some((balance_r(nk, nv, l, r2, empty_key)?, true))
        }
    }
}

/// Insert `(k, v)` into a `NameMap` (`Std.DTreeMap.Internal.Impl Name V` ordered by `Name.quickCmp`).
pub(in crate::elab::lean_meta) fn name_tree_insert<V>(
    tree: Obj<TreeImpl<lean::Name, V>>,
    k: Obj<lean::Name>,
    v: Obj<V>,
) -> R<Obj<TreeImpl<lean::Name, V>>> {
    tree_upsert_rec(tree, k, v, name_cmp, Obj::<lean::Name>::anonymous_impl, |v| v, |v, _| v)
        .map(|(t, _)| t)
        .ok_or_else(|| lean_rt::interp::Trap("NameMap.insert: unbalanced tree".into()))
}

fn name_set_insert_rec(
    tree: Obj<NameTree>,
    k: Obj<lean::Name>,
) -> Option<(Obj<NameTree>, bool)> {
    if matches!(tree.borrow().view(), TreeImplView::Leaf) {
        return Some((tree_inner(1, k, Obj::scalar(0), tree_leaf(), tree_leaf()), true));
    }
    if tree.is_exclusive() {
        let TreeImplMut::Inner(mut m) = tree.into_mut() else { unreachable!() };
        match k.borrow().quick_cmp(mut_inner(&m).k()) {
            std::cmp::Ordering::Equal => Some((m.into_obj(), false)),
            std::cmp::Ordering::Less => {
                let l = m.replace_l(tree_leaf());
                let (l2, grew) = name_set_insert_rec(l, k)?;
                if !grew {
                    m.set_l(l2);
                    return Some((m.into_obj(), false));
                }
                let ls2 = tree_size(l2.borrow())?;
                let rs = tree_size(mut_inner(&m).r())?;
                if (rs > 0 && ls2 <= TREE_DELTA * rs) || (rs == 0 && ls2 == 1) {
                    m.set_l(l2);
                    m.set_size(Obj::small(1 + ls2 + rs));
                    return Some((m.into_obj(), true));
                }
                let nk = m.replace_k(Obj::<lean::Name>::anonymous_impl());
                let nv = mut_inner(&m).v().to_owned();
                let r = m.replace_r(tree_leaf());
                drop(m);
                Some((balance_l(nk, nv, l2, r, Obj::<lean::Name>::anonymous_impl)?, true))
            }
            std::cmp::Ordering::Greater => {
                let r = m.replace_r(tree_leaf());
                let (r2, grew) = name_set_insert_rec(r, k)?;
                if !grew {
                    m.set_r(r2);
                    return Some((m.into_obj(), false));
                }
                let ls = tree_size(mut_inner(&m).l())?;
                let rs2 = tree_size(r2.borrow())?;
                if (ls > 0 && rs2 <= TREE_DELTA * ls) || (ls == 0 && rs2 == 1) {
                    m.set_r(r2);
                    m.set_size(Obj::small(1 + ls + rs2));
                    return Some((m.into_obj(), true));
                }
                let nk = m.replace_k(Obj::<lean::Name>::anonymous_impl());
                let nv = mut_inner(&m).v().to_owned();
                let l = m.replace_l(tree_leaf());
                drop(m);
                Some((balance_r(nk, nv, l, r2, Obj::<lean::Name>::anonymous_impl)?, true))
            }
        }
    } else {
        let ord = {
            let TreeImplView::Inner(n) = tree.borrow().view() else { unreachable!() };
            k.borrow().quick_cmp(n.k())
        };
        match ord {
            std::cmp::Ordering::Equal => Some((tree, false)),
            std::cmp::Ordering::Less => {
                let l = {
                    let TreeImplView::Inner(n) = tree.borrow().view() else { unreachable!() };
                    n.l().to_owned()
                };
                let (l2, grew) = name_set_insert_rec(l, k)?;
                if !grew {
                    return Some((tree, false));
                }
                let (nk, nv, r) = {
                    let TreeImplView::Inner(n) = tree.borrow().view() else { unreachable!() };
                    (n.k().to_owned(), n.v().to_owned(), n.r().to_owned())
                };
                drop(tree);
                Some((balance_l(nk, nv, l2, r, Obj::<lean::Name>::anonymous_impl)?, true))
            }
            std::cmp::Ordering::Greater => {
                let r = {
                    let TreeImplView::Inner(n) = tree.borrow().view() else { unreachable!() };
                    n.r().to_owned()
                };
                let (r2, grew) = name_set_insert_rec(r, k)?;
                if !grew {
                    return Some((tree, false));
                }
                let (nk, nv, l) = {
                    let TreeImplView::Inner(n) = tree.borrow().view() else { unreachable!() };
                    (n.k().to_owned(), n.v().to_owned(), n.l().to_owned())
                };
                drop(tree);
                Some((balance_r(nk, nv, l, r2, Obj::<lean::Name>::anonymous_impl)?, true))
            }
        }
    }
}

/// Insert `k` into a `NameSet` in a single traversal, returning `tree` unchanged without copying if `k` is already present.
pub(in crate::elab::lean_meta) fn name_set_insert_obj(
    tree: Obj<NameTree>,
    k: Obj<lean::Name>,
) -> R<Obj<NameTree>> {
    name_set_insert_rec(tree, k)
        .map(|(t, _)| t)
        .ok_or_else(|| lean_rt::interp::Trap("NameSet.insert: unbalanced tree".into()))
}

/// Prepend `elem` to the list bound to `k` in a `TokenMap` (`Std.TreeMap Name (List E) Name.quickCmp`) in one walk.
pub(in crate::elab::lean_meta) fn name_tree_prepend<E>(
    tree: Obj<TreeImpl<lean::Name, List<E>>>,
    k: Obj<lean::Name>,
    elem: Obj<E>,
) -> R<Obj<TreeImpl<lean::Name, List<E>>>> {
    tree_upsert_rec(
        tree,
        k,
        elem,
        name_cmp,
        Obj::<lean::Name>::anonymous_impl,
        |e| Obj::<List<E>>::cons(e, Obj::list_of(std::iter::empty())),
        |e, old| Obj::<List<E>>::cons(e, old),
    )
    .map(|(t, _)| t)
    .ok_or_else(|| lean_rt::interp::Trap("TokenMap.insert: unbalanced tree".into()))
}

/// Type-erased `TokenMap.insert` (`Std.TreeMap Name (List α) Name.quickCmp`), prepending `elem` in one walk.
pub(in crate::elab::lean_meta) fn name_tree_prepend_any(
    tree: Obj<NameTree>,
    k: Obj<lean::Name>,
    elem: Obj,
) -> R<Obj<NameTree>> {
    tree_upsert_rec(
        tree,
        k,
        elem,
        name_cmp,
        Obj::<lean::Name>::anonymous_impl,
        |e| Obj::ctor(1, [e, Obj::scalar(0)], 0),
        |e, old| Obj::ctor(1, [e, old], 0),
    )
    .map(|(t, _)| t)
    .ok_or_else(|| lean_rt::interp::Trap("TokenMap.insert: unbalanced tree".into()))
}

lean_rt::prim! {
    /// `Lean.NameMap.insert`.
    fn name_map_insert[C: Core](_rt: H<C>) for lean_rt::overrides::NameMapInsert => (_a, tree, key, value) -> Obj<NameTree> {
        name_tree_insert(tree, key, value)
    }
}

/// `NameSet.append`: `TreeSet.merge` folds the right tree in order into the left.
/// `Const.alter` replaces equal keys with the key from the right tree.
fn append_name_set(left: Obj<NameTree>, right: Ref<'_, NameTree>) -> R<Obj<NameTree>> {
    let TreeImplView::Inner(n) = right.view() else { return Ok(left) };
    let left = append_name_set(left, n.l())?;
    let left = name_tree_insert(left, n.k().to_owned(), n.v().to_owned())?;
    append_name_set(left, n.r())
}

lean_rt::prim! {
    /// `Lean.NameSet.append`.
    fn name_set_append[C: Core](_rt: H<C>) for lean_rt::overrides::NameSetAppend => (left, right) -> Obj<NameTree> {
        append_name_set(left, right.borrow())
    }
}

lean_rt::prim! {
    /// `String.toName` in `Init.Meta.Defs`.
    fn string_to_name[C: Core](_rt: H<C>) for lean_rt::overrides::StringToName => (s) -> Obj<lean::Name> {
        use crate::parse::chars::{NameComponent, fold_name_lit};
        let name = fold_name_lit(s.borrow().as_str(), Obj::<lean::Name>::anonymous_impl(), |prefix, part| match part {
            NameComponent::Str(text) => Obj::str(prefix, Obj::<lean_rt::view::Str>::string_of(text)),
            NameComponent::Num(text) => {
                let n = num_bigint::BigInt::parse_bytes(text.as_bytes(), 10).expect("a nonempty sequence of decimal digits");
                Obj::num(prefix, Obj::<Nat>::of_big(n))
            }
        });
        Ok(name.unwrap_or_else(Obj::<lean::Name>::anonymous_impl))
    }
}
lean_rt::prim! {
    /// `Lean.NameSet.insert`.
    fn name_set_insert[C: Core](_rt: H<C>) for lean_rt::overrides::NameSetInsert => (tree, key) -> Obj<NameTree> {
        name_set_insert_obj(tree, key)
    }
}
lean_rt::prim! {
    /// `Std.DTreeMap.Internal.Impl.insert._at_.Lean.NameMap.insert.spec_0._redArg`.
    fn name_tree_insert_prim[C: Core](_rt: H<C>) for lean_rt::overrides::DTreeMapImplInsertAtredArg => (key, value, tree) -> Obj<NameTree> {
        name_tree_insert(tree, key, value)
    }
}
lean_rt::prim! {
    fn level_list_eq[C: Core](rt: H<C>) for lean_rt::overrides::ListBeqAtSpec2 => (a, b) -> bool {
        levels_eq(rt, a, b)
    }
}

/// The children of a term, in Lean's order of fields.
pub(in crate::elab::lean_meta) fn children<'a, C: Core>(rt: &mut Rt<H<C>>, v: ExprView<'a>) -> R<smallvec::SmallVec<[E<'a>; 3]>> {
    Ok(match v {
        ExprView::App(a) => [a.fn_(rt)?, a.arg(rt)?].into_iter().collect(),
        ExprView::Lam(b) => [b.binder_type(rt)?, b.body(rt)?].into_iter().collect(),
        ExprView::ForallE(b) => [b.binder_type(rt)?, b.body(rt)?].into_iter().collect(),
        ExprView::LetE(l) => [l.type_(rt)?, l.value(rt)?, l.body(rt)?].into_iter().collect(),
        ExprView::Mdata(m) => [m.expr(rt)?].into_iter().collect(),
        ExprView::Proj(p) => [p.struct_(rt)?].into_iter().collect(),
        _ => smallvec::SmallVec::new(),
    })
}

lean_rt::prim! {
    /// `FunInfo.collectDeps` returns the sorted indices of free variables occurring in the expression.
    fn collect_deps[C: Core](rt: H<C>) for lean_rt::overrides::FunInfoCollectDeps => (fvars, root) -> Obj<Array<Nat>> {
        if !has_fvar(rt, root)? { return Ok(Obj::<Array<Nat>>::array_of(std::iter::empty())); }
        let mut indices = FxHashMap::default();
        for (i, e) in fvars.iter().enumerate() {
            if let ExprView::Fvar(v) = e.view(rt)? {
                indices.entry(NameKey(v.fvar_id(rt)?)).or_insert(i);
            }
        }
        let mut deps = FxHashSet::default();
        let mut seen = FxHashSet::default();
        let mut todo = vec![root];
        while let Some(e) = todo.pop() {
            if !seen.insert(e.addr()) || !has_fvar(rt, e)? { continue; }
            let v = e.view(rt)?;
            if let ExprView::Fvar(f) = v {
                if let Some(&i) = indices.get(&NameKey(f.fvar_id(rt)?)) { deps.insert(i); }
            }
            todo.extend(children(rt, v)?);
        }
        let mut deps: Vec<_> = deps.into_iter().collect();
        deps.sort_unstable();
        Ok(Obj::<Array<Nat>>::array_of(deps.into_iter().map(Obj::small)))
    }
}

/// Whether `root` has the free variable `fvar` (`Expr.containsFVar`), each distinct subterm walked once: Lean's
/// `hasAnyFVar.visit` walks a subterm a term shares at each of its occurrences.
fn contains_fvar_of<C: Core>(rt: &mut Rt<H<C>>, root: E, fvar: Ref<lean::FVarId>) -> R<bool> {
    let mut seen = FxHashSet::default();
    let mut todo = vec![root];
    while let Some(e) = todo.pop() {
        if !seen.insert(e.addr()) || !has_fvar(rt, e)? { continue; }
        let v = e.view(rt)?;
        if let ExprView::Fvar(x) = v {
            if x.fvar_id(rt)?.eq(fvar) { return Ok(true); }
            continue;
        }
        todo.extend(children(rt, v)?);
    }
    Ok(false)
}

lean_rt::prim! {
    /// `Expr.containsFVar e fvarId`.
    fn contains_fvar[C: Core](rt: H<C>) for lean_rt::overrides::ExprContainsFVar => (e, fvar) -> bool {
        contains_fvar_of(rt, e, fvar)
    }
}

lean_rt::prim! {
    /// `Expr.hasAnyFVar.visit` specialized to `(· == fvarId)`, as `Expr.containsFVar` calls it: the specialization's
    /// parameters are the predicate's free variable, then the term.
    fn contains_fvar_visit[C: Core](rt: H<C>) for lean_rt::overrides::ExprExprHasAnyFVarVisitAtSpec0 => (fvar, e) -> bool {
        contains_fvar_of(rt, e, fvar)
    }
}

#[inline]
fn level_normalized_native(lv: &crate::level::LevelStore, mut l: crate::level::Level) -> bool {
    loop {
        match lv.get(l) {
            crate::level::LNode::Zero | crate::level::LNode::Param(_) | crate::level::LNode::MVar(_) => return true,
            crate::level::LNode::Succ(u) => l = u,
            crate::level::LNode::Max(..) | crate::level::LNode::IMax(..) => return false,
        }
    }
}

/// Whether universe level `u` is a successor chain over zero, a parameter or a metavariable (`isAlreadyNormalizedCheap`).
pub(super) fn level_normalized<C: Core>(rt: &mut Rt<H<C>>, mut u: Ref<lean::Level>) -> R<bool> {
    if let Some((k, _)) = u.erase().external_word() && k & 0xff == super::super::handles::K_LEVEL {
        let l = crate::level::Level((k >> 32) as u32);
        return Ok(level_normalized_native(&rt.elab().m.st_ref().lv, l));
    }
    loop {
        match u.view(rt)? {
            LevelView::Zero | LevelView::Param(_) | LevelView::Mvar(_) => return Ok(true),
            LevelView::Succ(v) => u = v.field0(rt)?,
            LevelView::Max(_) | LevelView::Imax(_) => return Ok(false),
        }
    }
}

/// `Sym.levelsAlreadyNormalized`: every universe level of `root` is a successor chain over zero, a parameter or a
/// metavariable.
pub(super) fn levels_normalized<C: Core>(rt: &mut Rt<H<C>>, root: E) -> R<bool> {
    let native = if let Some((k, _)) = root.erase().external_word() && k & 0xff == super::super::handles::K_EXPR {
        Some(crate::expr::Expr((k >> 32) as u32))
    } else {
        super::super::lazy_value::type_term(&mut rt.host, root.erase())
    };
    if let Some(root_expr) = native {
        let st = rt.elab().m.st_ref();
        let mut seen = FxHashSet::default();
        let mut todo: smallvec::SmallVec<[crate::expr::Expr; 32]> = smallvec::smallvec![root_expr];
        while let Some(e) = todo.pop() {
            if !seen.insert(e) { continue; }
            match st.get(e) {
                crate::expr::E::Sort(l) => {
                    if !level_normalized_native(&st.lv, l) { return Ok(false); }
                }
                crate::expr::E::Const(_, us) => {
                    for &l in st.lv.list_get(us) {
                        if !level_normalized_native(&st.lv, l) { return Ok(false); }
                    }
                }
                crate::expr::E::App(f, a) => todo.extend([a, f]),
                crate::expr::E::Lam(_, _, t, b) | crate::expr::E::Pi(_, _, t, b) => todo.extend([b, t]),
                crate::expr::E::Let(_, t, v, b, _) => todo.extend([b, v, t]),
                crate::expr::E::Proj(_, _, y) | crate::expr::E::MData(_, y) => todo.push(y),
                _ => {}
            }
        }
        return Ok(true);
    }
    let mut seen = FxHashSet::default();
    let mut todo: smallvec::SmallVec<[E; 32]> = smallvec::smallvec![root];
    while let Some(e) = todo.pop() {
        if !seen.insert(e.addr()) { continue; }
        let v = e.view(rt)?;
        match v {
            ExprView::Sort(s) => {
                let u = s.u(rt)?;
                if !level_normalized(rt, u)? { return Ok(false); }
            }
            ExprView::Const(c) => {
                for u in c.us(rt)?.iter() {
                    if !level_normalized(rt, u)? { return Ok(false); }
                }
            }
            _ => todo.extend(children(rt, v)?),
        }
    }
    Ok(true)
}

lean_rt::prim! {
    fn levels_normalized_in[C: Core](rt: H<C>) for lean_rt::overrides::SymUtilSymLevelsAlreadyNormalized => (root) -> bool {
        levels_normalized(rt, root)
    }
}

/// Term equality, `Expr.equal` with `binders` and `Expr.eqv` without: identical objects, then equal hashes, then the
/// engine's equality on terms it has, else the structural one.
pub(in super::super) fn expr_eq<C: Core>(rt: &mut Rt<H<C>>, a: E, b: E, binders: bool) -> R<bool> {
    if a.same(b) {
        return Ok(true);
    }
    let (ae, be) = (a.erase(), b.erase());
    if !ae.is_external() && !be.is_external() {
        if ae.obj_tag() != be.obj_tag()
            || ae.scalar_field::<u64>(ae.num_objs(), 0) as u32 != be.scalar_field::<u64>(be.num_objs(), 0) as u32
        {
            return Ok(false);
        }
        return eq(rt, a, b, binders);
    }
    if let (Some((ka, _)), Some((kb, _))) = (ae.external_word(), be.external_word())
        && ka & 0xff == super::super::handles::K_EXPR
        && kb & 0xff == super::super::handles::K_EXPR
    {
        let (xa, xb) = (crate::expr::Expr((ka >> 32) as u32), crate::expr::Expr((kb >> 32) as u32));
        if xa == xb {
            return Ok(true);
        }
        if super::super::handles::handle_tag(ka) != super::super::handles::handle_tag(kb) {
            return Ok(false);
        }
        if expr_data(rt, a)? as u32 != expr_data(rt, b)? as u32 {
            return Ok(false);
        }
        if rt.host.hs.fvar_alts().is_empty() {
            return Ok(rt.elab().m.st_ref().expr_equal(xa, xb, binders));
        }
    } else if ae.is_external() != be.is_external() {
        let (h_side, p_side) = if ae.is_external() { (ae, be) } else { (be, ae) };
        if let Some((kh, _)) = h_side.external_word()
            && kh & 0xff == super::super::handles::K_EXPR
            && super::super::handles::handle_tag(kh) != p_side.obj_tag()
        {
            return Ok(false);
        }
    }
    // Lean rejects unequal cached hashes before traversing either expression.
    if expr_data(rt, a)? as u32 != expr_data(rt, b)? as u32 {
        return Ok(false);
    }
    if expr_kind(a.view(rt)?) <= CONST {
        return eq(rt, a, b, binders);
    }
    let x = known_expr(&mut rt.host, a)?;
    let y = match x {
        Some(_) => known_expr(&mut rt.host, b)?,
        None => None,
    };
    match (x, y) {
        (Some(x), Some(y)) => Ok(rt.elab().m.st_ref().expr_equal(x, y, binders)),
        _ => eq(rt, a, b, binders),
    }
}

lean_rt::prim! {
    /// `List.elem` on a grind parent set.
    fn parent_contains[C: Core](rt: H<C>) for lean_rt::overrides::ListElemAtSpec0 => (e, xs) -> bool {
        for x in xs.iter() {
            if expr_eq(rt, e, x, false)? { return Ok(true); }
        }
        Ok(false)
    }
}

/// `AlphaShareCommon.alphaEq`: equality up to physically shared children.
pub(super) fn alpha_eq_of<C: Core>(rt: &mut Rt<H<C>>, x: E, y: E) -> R<bool> {
    if x.same(y) { return Ok(true); }
    let (rx, ry) = (x.erase(), y.erase());
    if !rx.is_external() && !ry.is_external() {
        let tx = rx.obj_tag();
        if tx != ry.obj_tag() { return Ok(false); }
        match tx {
            5 => return Ok(rx.field(0).same(ry.field(0)) && rx.field(1).same(ry.field(1))),
            6 | 7 => return Ok(rx.field(1).same(ry.field(1)) && rx.field(2).same(ry.field(2))),
            8 => return Ok(rx.scalar_field::<u8>(4, 8) == ry.scalar_field::<u8>(4, 8)
                && rx.field(2).same(ry.field(2))
                && rx.field(3).same(ry.field(3))),
            _ => {}
        }
        return match (x.view(rt)?, y.view(rt)?) {
            (ExprView::App(a), ExprView::App(b)) => Ok(a.fn_(rt)?.same(b.fn_(rt)?) && a.arg(rt)?.same(b.arg(rt)?)),
            (ExprView::Lam(a), ExprView::Lam(b)) => Ok(a.binder_type(rt)?.same(b.binder_type(rt)?) && a.body(rt)?.same(b.body(rt)?)),
            (ExprView::ForallE(a), ExprView::ForallE(b)) => Ok(a.binder_type(rt)?.same(b.binder_type(rt)?) && a.body(rt)?.same(b.body(rt)?)),
            (ExprView::LetE(a), ExprView::LetE(b)) => Ok(a.nondep(rt)? == b.nondep(rt)?
                && a.value(rt)?.same(b.value(rt)?)
                && a.body(rt)?.same(b.body(rt)?)),
            (ExprView::Mdata(a), ExprView::Mdata(b)) => {
                if !a.expr(rt)?.same(b.expr(rt)?) { return Ok(false); }
                let (p, q) = (a.data(rt)?, b.data(rt)?);
                lean_rt::calls::kvmap_eqv(rt, p, q)
            }
            (ExprView::Proj(a), ExprView::Proj(b)) => Ok(a.struct_(rt)?.same(b.struct_(rt)?)
                && lean_rt::name::eq(a.type_name(rt)?, b.type_name(rt)?)
                && a.idx(rt)?.eq(b.idx(rt)?)),
            (ExprView::Bvar(a), ExprView::Bvar(b)) => {
                let (ia, ib) = (a.de_bruijn_index(rt)?, b.de_bruijn_index(rt)?);
                Ok(ia.same(ib) || ia.eq(ib))
            }
            (ExprView::Fvar(a), ExprView::Fvar(b)) => Ok(lean_rt::name::eq(a.fvar_id(rt)?, b.fvar_id(rt)?)),
            (ExprView::Mvar(a), ExprView::Mvar(b)) => Ok(lean_rt::name::eq(a.mvar_id(rt)?, b.mvar_id(rt)?)),
            (ExprView::Const(a), ExprView::Const(b)) => {
                if rx.scalar_field::<u64>(2, 0) as u32 != ry.scalar_field::<u64>(2, 0) as u32 {
                    return Ok(false);
                }
                if !lean_rt::name::eq(a.decl_name(rt)?, b.decl_name(rt)?) {
                    return Ok(false);
                }
                let (ua, ub) = (a.us(rt)?, b.us(rt)?);
                if ua.same(ub) { return Ok(true); }
                levels_eq(rt, ua, ub)
            }
            (ExprView::Sort(a), ExprView::Sort(b)) => {
                if rx.scalar_field::<u64>(1, 0) as u32 != ry.scalar_field::<u64>(1, 0) as u32 {
                    return Ok(false);
                }
                let (la, lb) = (a.u(rt)?, b.u(rt)?);
                level_eq(rt, la, lb)
            }
            (ExprView::Lit(_), ExprView::Lit(_)) => {
                if rx.scalar_field::<u64>(1, 0) as u32 != ry.scalar_field::<u64>(1, 0) as u32 {
                    return Ok(false);
                }
                eq(rt, x, y, false)
            }
            _ => Ok(false),
        };
    }
    // Fast pre-check when at least one side is a K_EXPR handle: compare tags and native child IDs
    // without projecting temporary child handles on mismatches.
    let (xe, ye) = (rx.is_external(), ry.is_external());
    if xe != ye {
        let (h_ref, p_ref) = if xe { (rx, ry) } else { (ry, rx) };
        if let Some((kh, dh)) = h_ref.external_word() && kh & 0xff == super::super::handles::K_EXPR {
            let th = super::super::handles::handle_tag(kh);
            let tp = p_ref.obj_tag();
            if th != tp { return Ok(false); }
            let eh = crate::expr::Expr((kh >> 32) as u32);
            if th <= CONST || th == 9 {
                if let Some(hd) = rt.host.hs.slot_data(dh)
                    && hd as u32 != p_ref.scalar_field::<u64>(p_ref.num_objs(), 0) as u32
                {
                    return Ok(false);
                }
                return super::eq_native_lean(rt, eh, if xe { y } else { x }, false);
            }
            // A K_EXPR handle's projected child is always a K_EXPR handle with the native child's store ID.
            // If the plain Lean Expr's corresponding child is not an external K_EXPR handle with that exact ID,
            // pointer equality (`same`) is guaranteed false without ever projecting.
            let same_child_id = |child: crate::expr::Expr, pf: Ref<'_>| -> bool {
                pf.external_word().is_some_and(|(k, _)| k & 0xff == super::super::handles::K_EXPR && (k >> 32) as u32 == child.0)
            };
            let matches_ids = match rt.elab().m.st_ref().get(eh) {
                crate::expr::E::App(f, a) => same_child_id(f, p_ref.field(0)) && same_child_id(a, p_ref.field(1)),
                crate::expr::E::Lam(_, _, t, b) | crate::expr::E::Pi(_, _, t, b) => same_child_id(t, p_ref.field(1)) && same_child_id(b, p_ref.field(2)),
                crate::expr::E::Let(_, _, v, b, nd) => nd == (p_ref.scalar_field::<u8>(4, 8) != 0) && same_child_id(v, p_ref.field(2)) && same_child_id(b, p_ref.field(3)),
                crate::expr::E::MData(_, b) => same_child_id(b, p_ref.field(1)),
                crate::expr::E::Proj(_, _, b) => same_child_id(b, p_ref.field(2)),
                _ => false,
            };
            if !matches_ids { return Ok(false); }
        }
    } else if let (Some((kx, dx)), Some((ky, dy))) = (rx.external_word(), ry.external_word())
        && kx & 0xff == super::super::handles::K_EXPR
        && ky & 0xff == super::super::handles::K_EXPR
    {
        let tx = super::super::handles::handle_tag(kx);
        let ty = super::super::handles::handle_tag(ky);
        if tx != ty { return Ok(false); }
        let (ex, ey) = (crate::expr::Expr((kx >> 32) as u32), crate::expr::Expr((ky >> 32) as u32));
        if tx <= CONST || tx == 9 {
            if ex == ey { return Ok(true); }
            if let (Some(dx_data), Some(dy_data)) = (rt.host.hs.slot_data(dx), rt.host.hs.slot_data(dy))
                && dx_data as u32 != dy_data as u32
            {
                return Ok(false);
            }
            if rt.host.hs.fvar_alts().is_empty() {
                return Ok(rt.elab().m.st_ref().expr_equal(ex, ey, false));
            }
        } else if ex != ey {
            let st = rt.elab().m.st_ref();
            let same_kids = match (st.get(ex), st.get(ey)) {
                (crate::expr::E::App(fx, ax), crate::expr::E::App(fy, ay)) => fx == fy && ax == ay,
                (crate::expr::E::Lam(_, _, tx, bx), crate::expr::E::Lam(_, _, ty, by))
                | (crate::expr::E::Pi(_, _, tx, bx), crate::expr::E::Pi(_, _, ty, by)) => tx == ty && bx == by,
                (crate::expr::E::Let(_, _, vx, bx, ndx), crate::expr::E::Let(_, _, vy, by, ndy)) => ndx == ndy && vx == vy && bx == by,
                (crate::expr::E::MData(_, bx), crate::expr::E::MData(_, by)) => bx == by,
                (crate::expr::E::Proj(sx, ix, bx), crate::expr::E::Proj(sy, iy, by)) => sx == sy && ix == iy && bx == by,
                _ => false,
            };
            if !same_kids { return Ok(false); }
        }
    }
    let (vx, vy) = (x.view(rt)?, y.view(rt)?);
    let t = expr_kind(vx);
    if t <= CONST || t == 9 { return eq(rt, x, y, false); }
    Ok(match (vx, vy) {
        (ExprView::App(a), ExprView::App(b)) => a.fn_(rt)?.same(b.fn_(rt)?) && a.arg(rt)?.same(b.arg(rt)?),
        (ExprView::Lam(a), ExprView::Lam(b)) => a.binder_type(rt)?.same(b.binder_type(rt)?) && a.body(rt)?.same(b.body(rt)?),
        (ExprView::ForallE(a), ExprView::ForallE(b)) => a.binder_type(rt)?.same(b.binder_type(rt)?) && a.body(rt)?.same(b.body(rt)?),
        (ExprView::LetE(a), ExprView::LetE(b)) => a.nondep(rt)? == b.nondep(rt)? && a.value(rt)?.same(b.value(rt)?) && a.body(rt)?.same(b.body(rt)?),
        (ExprView::Proj(a), ExprView::Proj(b)) => a.type_name(rt)?.eq(b.type_name(rt)?)
            && a.idx(rt)?.eq(b.idx(rt)?)
            && a.struct_(rt)?.same(b.struct_(rt)?),
        (ExprView::Mdata(a), ExprView::Mdata(b)) => {
            if !a.expr(rt)?.same(b.expr(rt)?) { return Ok(false); }
            let (p, q) = (a.data(rt)?, b.data(rt)?);
            return lean_rt::calls::kvmap_eqv(rt, p, q);
        }
        _ => false,
    })
}

lean_rt::prim! {
    fn alpha_eq[C: Core](rt: H<C>) for lean_rt::overrides::SymAlphaShareCommonSymAlphaEq => (x, y) -> bool { alpha_eq_of(rt, x, y) }
}

/// The alpha-sharing table: terms to their shared representatives.
type AlphaMap = lean::PhmNode<lean::Expr, Any>;

/// The entry of persistent hash map `node` whose key is alpha-equivalent to `key`, borrowed from the map.
pub(super) fn alpha_find<'a, C: Core>(rt: &mut Rt<H<C>>, node: Ref<'a, AlphaMap>, hash: u64, key: E) -> R<Option<(E<'a>, Ref<'a, Any>)>> {
    super::super::phm::phm_find(node, hash, |other| alpha_eq_of(rt, key, other))
}

lean_rt::prim! {
    fn alpha_find_key[C: Core](rt: H<C>) for lean_rt::overrides::PersistentHashMapFindKeyDAuxAtredArg => (node, hash, key, default) -> Obj<lean::Expr> {
        Ok(alpha_find(rt, node, hash as u64, key)?.map_or(default, |(key, _)| key).to_owned())
    }
}
lean_rt::prim! {
    fn alpha_find_entry[C: Core](rt: H<C>) for lean_rt::overrides::PersistentHashMapFindEntryAuxAtredArg => (node, hash, key) -> Obj<Opt<Prod<lean::Expr, Any>>> {
        Ok(match alpha_find(rt, node, hash as u64, key)? {
            Some((key, value)) => Obj::some(Obj::pair(key.to_owned(), value.to_owned())),
            None => Obj::none(),
        })
    }
}

/// `Core.instantiateTypeLevelParams c us` from the Core state's cache: the cached type when its levels are `us`, else
/// Lean's code, which instantiates the type and caches it.
pub(in super::super) fn core_type_cache<C: Core>(rt: &mut Rt<H<C>>, info: Ref<lean::ConstantVal>, us: Ref<List<lean::Level>>, state: Ref<StRef<lean::CoreState>>) -> R<Option<Obj<IoResult<lean::Expr>>>> {
    let name = info.name();
    let map = state.get(rt).cache().inst_level_type().to_owned();
    let found = super::super::phm::phm_find(map.borrow(), name.hash(), |other| Ok::<_, lean_rt::interp::Trap>(name.eq(other)))?;
    if let Some((_, pair)) = found && levels_eq(rt, us, pair.fst())? {
        return Ok(Some(io_ok(pair.snd().to_owned())));
    }
    Ok(None)
}

lean_rt::prim! {
    fn core_type_cache_reduced[C: Core](rt: H<C>) for lean_rt::overrides::CoreInstantiateTypeLevelParamsredArg => (info, us, state, w) -> Obj<IoResult<lean::Expr>> {
        if let Some(r) = core_type_cache(rt, info.borrow(), us.borrow(), state)? { return Ok(r); }
        // Lean's miss path instantiates the type and inserts its result into this Core.State's cache.
        let f = rt.typed_fn(rt.current());
        rt.call_fn_ir(f, (info, us, state, w))
    }
}
lean_rt::prim! {
    fn core_type_cache_full[C: Core](rt: H<C>) for lean_rt::overrides::CoreInstantiateTypeLevelParams => (info, us, ctx, state, w) -> Obj<IoResult<lean::Expr>> {
        if let Some(r) = core_type_cache(rt, info.borrow(), us.borrow(), state)? { return Ok(r); }
        let f = rt.typed_fn(rt.current());
        rt.call_fn_ir(f, (info, us, ctx, state, w))
    }
}

lean_rt::prim! {
    /// `AssocList.get?` keyed by terms (`Expr` equality).
    fn expr_assoc_find[C: Core](rt: H<C>) for lean_rt::overrides::DHashMapAssocListGetAtredArg => (key, list) -> Obj<Opt<Any>> {
        let mut list = list;
        while let AssocListView::Cons(c) = list.view() {
            if expr_eq(rt, key, c.key(), true)? {
                return Ok(Obj::some(c.value().to_owned()));
            }
            list = c.tail();
        }
        Ok(Obj::none())
    }
}

lean_rt::prim! {
    /// `AssocList.get?` keyed by terms (`Expr` equality).
    fn expr_assoc_find_1[C: Core](rt: H<C>) for lean_rt::overrides::DHashMapAssocListGetAtredArg2 => (key, list) -> Obj<Opt<Any>> {
        let mut list = list;
        while let AssocListView::Cons(c) = list.view() {
            if expr_eq(rt, key, c.key(), true)? {
                return Ok(Obj::some(c.value().to_owned()));
            }
            list = c.tail();
        }
        Ok(Obj::none())
    }
}

lean_rt::prim! {
    /// `Array.binSearchAux` on a module's reducibility entries, by name.
    fn reducibility_search[C: Core](rt: H<C>) for lean_rt::overrides::ArrayBinSearchAuxAtredArg => (entries, key, lo, hi) -> Obj<Opt<Prod<lean::Name, lean::ReducibilityStatus>>> {
        let (Some(l), Some(h)) = (lo.borrow().small(), hi.borrow().small()) else { return rt.fallback_fn((entries, key, lo, hi)) };
        let name = key.fst();
        Ok(entries.bin_search(l, h, |entry| entry.fst().quick_cmp(name)).map_or_else(Obj::none, |entry| Obj::some(entry.to_owned())))
    }
}

lean_rt::prim! {
    /// The constant `name` of the environment, through the environment's own lookup.
    fn grind_const_info[C: Core](rt: H<C>) for lean_rt::overrides::GetConstInfoAtSpec0 => (name, mctx, ms, cctx, cs, w) -> Obj<IoResult<lean::ConstantInfo>> {
        let env = cs.get(rt).env().to_owned();
        let Some(info) = super::super::env::lookup_constant_info(rt, env.borrow(), name.borrow())? else { return rt.fallback_fn((name, mctx, ms, cctx, cs, w)) };
        Ok(io_ok(info))
    }
}

/// `Sym.isUnfoldReducibleCandidate env declName`: reducible, not a grind gadget, and not a projection function.
const REDUCIBLE_CAND_CAP: usize = 16_384;
const REDUCIBLE_EXPR_CAP: usize = 32_768;

/// Per-environment cache for `isUnfoldReducibleCandidate` and negative `Sym.isUnfoldReducibleTarget` subtrees.
/// Validated against both the `Environment` object identity and `BuiltStateStamp` so in-place extension updates
/// (e.g. logged `Record::Reducibility` changes) invalidate it immediately.
/// Holding owned `Obj` keys prevents address reuse while cached.
pub(in crate::elab::lean_meta) struct ReducibleTargetCache {
    env: Obj,
    stamp: Option<super::super::env::BuiltStateStamp>,
    const_cand: FxHashMap<usize, (Obj<lean::Name>, bool)>,
    no_reducible: FxHashMap<usize, Obj<lean::Expr>>,
}

impl ReducibleTargetCache {
    fn ensure<'a, C: Core>(rt: &'a mut Rt<H<C>>, env: Ref<'_>) -> &'a mut Self {
        let valid = rt.host.reducible_target_cache.as_ref().is_some_and(|c| {
            c.env.borrow().same(env) && super::super::env::same_built_state_opt(rt, env, c.stamp.as_ref())
        });
        if !valid {
            let stamp = super::super::env::try_built_state_stamp(rt, env);
            rt.host.reducible_target_cache = Some(Self {
                env: env.to_owned(),
                stamp,
                const_cand: FxHashMap::default(),
                no_reducible: FxHashMap::default(),
            });
        }
        let cache = rt.host.reducible_target_cache.as_mut().expect("reducible target cache");
        if cache.const_cand.len() >= REDUCIBLE_CAND_CAP {
            cache.const_cand.clear();
        }
        if cache.no_reducible.len() >= REDUCIBLE_EXPR_CAP {
            cache.no_reducible.clear();
        }
        cache
    }
}

pub(super) fn is_unfold_reducible_candidate<C: Core>(rt: &mut Rt<H<C>>, env: Ref<'_>, name: Ref<'_, lean::Name>) -> R<bool> {
    if name.is_scalar() {
        return Ok(false);
    }
    let addr = name.addr();
    if let Some(&(_, cand)) = ReducibleTargetCache::ensure(rt, env).const_cand.get(&addr) {
        return Ok(cand);
    }
    let cand = if super::super::boundary::reducibility_status_cached(rt, env, name)? != 0 {
        false
    } else if is_grind_internal(name) {
        false
    } else {
        !super::super::boundary::is_projection_fn_cached(rt, env, name)?
    };
    let cache = ReducibleTargetCache::ensure(rt, env);
    cache.const_cand.insert(addr, (name.to_owned(), cand));
    Ok(cand)
}

/// `Sym.isUnfoldReducibleTarget`: a constant's status is independent of its universe arguments.
/// Iterative post-order DFS caching every shared subtree verified to contain no reducible constant under `env`.
fn unfold_target<C: Core>(rt: &mut Rt<H<C>>, root: E, state: Ref<StRef<lean::CoreState>>) -> R<bool> {
    let env = state.get(rt).env().to_owned();
    let env_ref = env.borrow();
    if ReducibleTargetCache::ensure(rt, env_ref).no_reducible.contains_key(&root.addr()) {
        return Ok(false);
    }
    let mut seen: Option<FxHashSet<usize>> = None;
    let mut todo: smallvec::SmallVec<[(E, bool); 32]> = smallvec::smallvec![(root, false)];
    let mut steps: usize = 0;
    while let Some((e, post)) = todo.pop() {
        if post {
            let cache = ReducibleTargetCache::ensure(rt, env_ref);
            cache.no_reducible.insert(e.addr(), e.to_owned());
            continue;
        }
        let er = e.erase();
        let is_root = e.same(root);
        let shared = e.is_shared();
        if (shared || is_root)
            && ReducibleTargetCache::ensure(rt, env_ref).no_reducible.contains_key(&e.addr())
        {
            continue;
        }
        if !er.is_external() {
            match e.view(rt)? {
                ExprView::Bvar(_) | ExprView::Fvar(_) | ExprView::Mvar(_) | ExprView::Sort(_) | ExprView::Lit(_) => continue,
                ExprView::Const(c) => {
                    if shared {
                        steps += 1;
                        if steps > 8 && !seen.get_or_insert_with(FxHashSet::default).insert(e.addr()) { continue; }
                    }
                    let name = c.decl_name(rt)?;
                    if is_unfold_reducible_candidate(rt, env_ref, name)? {
                        return Ok(true);
                    }
                    if shared || is_root {
                        let cache = ReducibleTargetCache::ensure(rt, env_ref);
                        cache.no_reducible.insert(e.addr(), e.to_owned());
                    }
                }
                ExprView::App(a) => {
                    if shared {
                        steps += 1;
                        if steps > 8 && !seen.get_or_insert_with(FxHashSet::default).insert(e.addr()) { continue; }
                    }
                    if shared || is_root { todo.push((e, true)); }
                    todo.push((a.arg(rt)?, false));
                    todo.push((a.fn_(rt)?, false));
                }
                ExprView::Lam(b) => {
                    if shared {
                        steps += 1;
                        if steps > 8 && !seen.get_or_insert_with(FxHashSet::default).insert(e.addr()) { continue; }
                    }
                    if shared || is_root { todo.push((e, true)); }
                    todo.push((b.body(rt)?, false));
                    todo.push((b.binder_type(rt)?, false));
                }
                ExprView::ForallE(b) => {
                    if shared {
                        steps += 1;
                        if steps > 8 && !seen.get_or_insert_with(FxHashSet::default).insert(e.addr()) { continue; }
                    }
                    if shared || is_root { todo.push((e, true)); }
                    todo.push((b.body(rt)?, false));
                    todo.push((b.binder_type(rt)?, false));
                }
                ExprView::LetE(l) => {
                    if shared {
                        steps += 1;
                        if steps > 8 && !seen.get_or_insert_with(FxHashSet::default).insert(e.addr()) { continue; }
                    }
                    if shared || is_root { todo.push((e, true)); }
                    todo.push((l.body(rt)?, false));
                    todo.push((l.value(rt)?, false));
                    todo.push((l.type_(rt)?, false));
                }
                ExprView::Mdata(m) => {
                    if shared {
                        steps += 1;
                        if steps > 8 && !seen.get_or_insert_with(FxHashSet::default).insert(e.addr()) { continue; }
                    }
                    if shared || is_root { todo.push((e, true)); }
                    todo.push((m.expr(rt)?, false));
                }
                ExprView::Proj(p) => {
                    if shared {
                        steps += 1;
                        if steps > 8 && !seen.get_or_insert_with(FxHashSet::default).insert(e.addr()) { continue; }
                    }
                    if shared || is_root { todo.push((e, true)); }
                    todo.push((p.struct_(rt)?, false));
                }
            }
            continue;
        }
        if shared {
            steps += 1;
            if steps > 8 && !seen.get_or_insert_with(FxHashSet::default).insert(e.addr()) { continue; }
        }
        match e.view(rt)? {
            ExprView::Const(c) => {
                let name = c.decl_name(rt)?;
                if is_unfold_reducible_candidate(rt, env_ref, name)? {
                    return Ok(true);
                }
                if shared || is_root {
                    let cache = ReducibleTargetCache::ensure(rt, env_ref);
                    cache.no_reducible.insert(e.addr(), e.to_owned());
                }
            }
            ExprView::App(v) => {
                if shared || is_root { todo.push((e, true)); }
                let f = v.fn_(rt)?;
                let a = v.arg(rt)?;
                todo.extend([(a, false), (f, false)]);
            }
            ExprView::Lam(v) => {
                if shared || is_root { todo.push((e, true)); }
                let t = v.binder_type(rt)?;
                let b = v.body(rt)?;
                todo.extend([(b, false), (t, false)]);
            }
            ExprView::ForallE(v) => {
                if shared || is_root { todo.push((e, true)); }
                let t = v.binder_type(rt)?;
                let b = v.body(rt)?;
                todo.extend([(b, false), (t, false)]);
            }
            ExprView::LetE(v) => {
                if shared || is_root { todo.push((e, true)); }
                let t = v.type_(rt)?;
                let val = v.value(rt)?;
                let b = v.body(rt)?;
                todo.extend([(b, false), (val, false), (t, false)]);
            }
            ExprView::Mdata(v) => {
                if shared || is_root { todo.push((e, true)); }
                todo.push((v.expr(rt)?, false));
            }
            ExprView::Proj(v) => {
                if shared || is_root { todo.push((e, true)); }
                todo.push((v.struct_(rt)?, false));
            }
            _ => {}
        }
    }
    Ok(false)
}

/// `Lean.Grind.EqMatch`, `Lean.Grind.MatchCond` and `Lean.Grind.nestedDecidable`, which `isUnfoldReducibleTarget`
/// excludes.
fn is_grind_internal(name: Ref<lean::Name>) -> bool {
    use lean_rt::views::NameView;
    let NameView::Str(leaf) = name.view() else { return false };
    let NameView::Str(grind) = leaf.pre().view() else { return false };
    let NameView::Str(lean) = grind.pre().view() else { return false };
    matches!(lean.pre().view(), NameView::Anonymous) && lean.str().bytes() == b"Lean" && grind.str().bytes() == b"Grind"
        && matches!(leaf.str().bytes(), b"EqMatch" | b"MatchCond" | b"nestedDecidable")
}

lean_rt::prim! {
    fn unfold_target_full[C: Core](rt: H<C>) for lean_rt::overrides::SymIsUnfoldReducibleTarget => (e, _ctx, state, _w) -> Obj<IoResult<Any>> {
        Ok(io_ok(Obj::<Bool>::bool_of(unfold_target(rt, e, state)?).erase()))
    }
}
lean_rt::prim! {
    fn unfold_target_reduced[C: Core](rt: H<C>) for lean_rt::overrides::SymIsUnfoldReducibleTargetredArg => (e, state, _w) -> Obj<IoResult<Any>> {
        Ok(io_ok(Obj::<Bool>::bool_of(unfold_target(rt, e, state)?).erase()))
    }
}

/// Scrambled bucket hash for a `Lean.FVarId` in a `Std.DHashMap` (matching `FVarId`'s derived `Hashable` and `mkIdx`).
#[inline(always)]
pub(in crate::elab::lean_meta) fn fvar_hash_index(key: Ref<'_, lean::FVarId>) -> usize {
    let hash = lean_rt::name::mix_hash(0, key.hash());
    let fold = hash ^ (hash >> 32);
    (fold ^ (fold >> 16)) as usize
}

/// Find an `FVarId` key in a Lean hash map with a precomputed `fvar_hash_index`.
#[inline(always)]
pub(in crate::elab::lean_meta) fn fvar_hashmap_find_hashed<'a, V>(
    map: Ref<'a, lean::HashMapRaw<lean::FVarId, V>>,
    key: Ref<'_, lean::FVarId>,
    idx_hash: usize,
) -> Option<Ref<'a, V>> {
    let buckets = map.buckets();
    let len = buckets.len();
    if len == 0 {
        return None;
    }
    let mut list = buckets.get(idx_hash & (len - 1)).expect("a bucket of the hash");
    while let AssocListView::Cons(c) = list.view() {
        if c.key().eq(key) {
            return Some(c.value());
        }
        list = c.tail();
    }
    None
}

/// Find an erased FVarId key in a Lean hash map using its derived hash and scrambled bucket index.
#[inline(always)]
pub(in crate::elab::lean_meta) fn fvar_hashmap_find<'a, V>(
    map: Ref<'a, lean::HashMapRaw<lean::FVarId, V>>,
    key: Ref<'_, lean::FVarId>,
) -> Option<Ref<'a, V>> {
    fvar_hashmap_find_hashed(map, key, fvar_hash_index(key))
}

lean_rt::prim! {
    /// `Raw₀.Const.getD` on the abstract interpreter's variable assignments.
    fn fvar_hashmap_get_default[C: Core](_rt: H<C>) for lean_rt::overrides::DHashMapRawConstGetDAtredArg => (map, key, default) -> Obj {
        Ok(fvar_hashmap_find(map, key).unwrap_or(default).to_owned())
    }
}
struct NameNumber<'a>(Ref<'a, Nat>);

impl std::fmt::Display for NameNumber<'_> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self.0.small() {
            Some(n) => n.fmt(f),
            None => self.0.big().fmt(f),
        }
    }
}

lean_rt::prim! {
    fn name_to_string[C: Core](_rt: H<C>) for lean_rt::overrides::NameToString => (name, escape) -> Obj<Str> {
        use crate::pretty::names::{Component, Components, render};
        use lean::NameView;
        let mut parts = Components::new();
        let mut n = name.borrow();
        loop {
            match n.view() {
                NameView::Anonymous => break,
                NameView::Str(s) => {
                    parts.push(Component::Str(s.str().as_str()));
                    n = s.pre();
                }
                NameView::Num(k) => {
                    parts.push(Component::Num(NameNumber(k.i())));
                    n = k.pre();
                }
            }
        }
        Ok(Obj::string_of(&render(&parts, escape, |_| false)))
    }
}

lean_rt::prim! {
    fn name_quick_lt[C: Core](_rt: H<C>) for lean_rt::overrides::NameQuickLt => (a, b) -> bool { Ok(a.quick_cmp(b).is_lt()) }
}
lean_rt::prim! {
    /// `Name.quickCmp`, as Lean's `Ordering` (`lt`, `eq`, `gt`).
    fn name_quick_cmp[C: Core](_rt: H<C>) for lean_rt::overrides::DataNameNameQuickCmpImpl => (a, b) -> u8 {
        Ok(match a.quick_cmp(b) { std::cmp::Ordering::Less => 0, std::cmp::Ordering::Equal => 1, std::cmp::Ordering::Greater => 2 })
    }
}

pub(super) fn register<C: Core>(rt: &mut Rt<H<C>>) {
    rt.over_sig(fvar_hashmap_get_default::<C>());
    rt.over_sig(name_map_find::<C>());
    rt.over_sig(name_tree_find::<C>());
    rt.over_sig(name_map_contains::<C>());
    rt.over_sig(name_set_contains::<C>());
    rt.over_sig(name_tree_contains::<C>());
    rt.over_sig(name_map_insert::<C>());
    rt.over_sig(name_set_insert::<C>());
    rt.over_sig(name_set_append::<C>());
    rt.over_sig(string_to_name::<C>());
    rt.over_sig(name_tree_insert_prim::<C>());
    rt.over_sig(unfold_target_full::<C>());
    rt.over_sig(unfold_target_reduced::<C>());
    rt.over_sig(collect_deps::<C>());
    rt.over_sig(contains_fvar::<C>());
    rt.over_sig(contains_fvar_visit::<C>());
    rt.over_sig(grind_const_info::<C>());
    rt.over_sig(reducibility_search::<C>());
    rt.over_sig(name_to_string::<C>());
    rt.over_sig(name_quick_lt::<C>());
    rt.over_sig(name_quick_cmp::<C>());
    rt.over_sig(levels_normalized_in::<C>());
    rt.over_sig(level_list_eq::<C>());
    rt.over_sig(parent_contains::<C>());
    rt.over_sig(alpha_eq::<C>());
    rt.over_sig(alpha_find_key::<C>());
    rt.over_sig(alpha_find_entry::<C>());
    rt.over_sig(core_type_cache_reduced::<C>());
    rt.over_sig(core_type_cache_full::<C>());
    rt.over_sig(expr_assoc_find::<C>());
    rt.over_sig(expr_assoc_find_1::<C>());
}

#[cfg(test)]
mod tests {
    use crate::elab::lean_meta::lend::Lend as _;
    use super::*;
    use super::super::super::handles::term as expr;
    use super::super::testing::{lean, lean_and_host};
    use lean_rt::typed::Fun;
    use lean_rt::views::{PhmEntry, PhmNode};

    type Native = crate::meta::Meta;

    fn load() -> Box<super::super::super::Meta<Native>> {
        super::super::super::set_imports(&["Lean".into()]);
        super::super::super::Meta::<Native>::load().expect("meta image")
    }

    fn typed<A: lean_rt::typed::Args, T: lean_rt::typed::Param>(rt: &mut Rt<H<Native>>, name: &str) -> Fun<A, T> {
        let f = super::super::super::fun(rt, name);
        rt.typed_fn(f)
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn name_rendering_matches_lean() {
        type N = Obj<lean::Name>;
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            let mut layer = load();
            let rt = &mut layer.rt;
            let ir = rt.ir_fn::<lean_rt::overrides::NameToString>().unwrap();
            let actual: Fun<(N, bool), Obj<Str>> = typed(rt, "Lean.Name.toString");
            let mut names = vec![N::anonymous_impl(), N::num(N::anonymous_impl(), Obj::small(42))];
            for s in ["", "a.b", "_", "#0", "?u", "A_", "a'!?", "𝒜α₁", "λ", "Σ", "Π", "×", "✝", "0", "🙂", "«", "»", "a\0b", "_@", "_hyg", "_inaccessible"] {
                let root = N::str(N::anonymous_impl(), Obj::string_of(s));
                let tail = N::str(N::of_str("a b"), Obj::string_of(s));
                names.push(root.clone());
                names.push(N::str(root, Obj::string_of("c.d")));
                names.push(tail.clone());
                names.push(N::num(tail, Obj::of_big(num_bigint::BigInt::from(1u8) << 100usize)));
            }
            names.push(N::of_str("x._@.ctx._hyg"));
            names.push(N::of_str("p._@.q"));
            names.push((0..32).fold(N::anonymous_impl(), |p, i| N::str(N::num(p, Obj::small(i)), Obj::string_of("a.b"))));
            for (i, n) in names.into_iter().enumerate() {
                for escape in [false, true] {
                    let want = rt.call_ir_sig(ir, (n.clone(), escape)).unwrap();
                    let got = rt.call_fn(actual, (n.clone(), escape)).unwrap();
                    assert_eq!(got.borrow().as_str(), want.borrow().as_str(), "name {i}, escape {escape}");
                }
            }
        }).unwrap().join().unwrap();
    }

    /// The same `Option`: both `none`, or `some` of the same object.
    fn same_option<T>(a: Ref<Opt<T>>, b: Ref<Opt<T>>) -> bool {
        match (a.get(), b.get()) {
            (None, None) => true,
            (Some(x), Some(y)) => x.same(y),
            _ => false,
        }
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn native_fvar_hashmap_lookup_matches_lean_buckets_and_collisions() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            let mut layer = load();
            let rt = &mut layer.rt;
            let f: Fun<(Ref<lean::HashMapRaw<lean::FVarId, Nat>>, Ref<lean::FVarId>), Obj<Opt<Nat>>> =
                typed(rt, "Std.DHashMap.Internal.Raw₀.Const.get?._at_.Lean.Compiler.LCNF.getType.spec_0._redArg");
            let key = |i: usize| match i {
                0 => Obj::<lean::Name>::anonymous_impl(),
                1 => Obj::<lean::Name>::of_str("hashmap.λ"),
                _ if i % 3 == 0 => Obj::num(Obj::<lean::Name>::of_str("hashmap"), Obj::small(i)),
                _ => Obj::<lean::Name>::of_str(&format!("hashmap.key{i}")),
            };
            let keys: Vec<_> = (0..192).map(key).collect();
            for n in [1, 2, 16, 64, 256] {
                let mut buckets: Vec<Obj<lean::AssocList<lean::FVarId, Nat>>> = (0..n).map(|_| Obj::<lean::AssocList<lean::FVarId, Nat>>::nil()).collect();
                for (i, k) in keys[..128].iter().enumerate() {
                    let hash = lean_rt::name::mix_hash(0, k.borrow().hash());
                    let fold = hash ^ (hash >> 32);
                    let index = ((fold ^ (fold >> 16)) as usize) & (n - 1);
                    let tail = std::mem::replace(&mut buckets[index], Obj::<lean::AssocList<lean::FVarId, Nat>>::nil());
                    buckets[index] = Obj::<lean::AssocList<lean::FVarId, Nat>>::cons(k.clone(), Obj::<Nat>::small(i), tail);
                }
                let map = Obj::<lean::HashMapRaw<lean::FVarId, Nat>>::new(Obj::small(128), Obj::array_of(buckets.into_iter()));
                for i in 0..keys.len() {
                    // A distinct allocation checks structural Name equality.
                    let query = key(i);
                    let expected = rt.call_fn_ir(f, (map.borrow(), query.borrow())).unwrap();
                    let actual = fvar_hashmap_find(map.borrow(), query.borrow());
                    assert_eq!(actual.is_some(), expected.borrow().get().is_some(), "bucket count {n}, key {i}");
                    assert_eq!(actual.is_some(), i < 128);
                    if let Some(value) = actual {
                        assert!(value.same(expected.borrow().get().unwrap()));
                        assert_eq!(value.to_machine(), Some(i));
                    }
                }
            }
        }).unwrap().join().unwrap();
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn name_literals_match_lean() {
        use lean_rt::view::Str;
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            let mut layer = load();
            let rt = &mut layer.rt;
            let convert: Fun<(Obj<Str>,), Obj<lean::Name>> = typed(rt, "String.toName");
            for s in [
                "", "x", "_", "α'.β?.C!", "x₁.Ä.ℕ.𝔸", "λ", "Σ", "𝔸.λ", "x.@y", "A.123abc",
                "33", "X.00.0123.0", "0.9223372036854775807.9223372036854775808", "18446744073709551615", "A.1844674407370955161618446744073709551616.y",
                "A.1_0", "0x12", "§", "«a.b».«42».3", "«».q", "Foo.«λ»", "««x»", "«a\nb»",
                "«»", "A.«.».«».B", "x.«a b».«1».01", "Ä.Π", "x.«\0»", "foo.₁", "x.١",
                ".x", "x..y", "a.", "x.«bad", "«a»b", "«a»..b", "«a»».b", "x.0.1.",
            ] {
                let input = Obj::<Str>::string_of(s);
                let expected = rt.call_fn_ir(convert, (input.clone(),)).unwrap();
                let actual = rt.call_fn(convert, (input,)).unwrap();
                assert!(lean_rt::name::eq(expected.borrow(), actual.borrow()), "{s:?}");
            }
        }).unwrap().join().unwrap();
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn name_set_append_matches_lean_for_overlapping_sets() {
        fn copy_tree(t: Ref<NameTree>) -> Obj<NameTree> {
            match t.view() {
                TreeImplView::Leaf => tree_leaf(),
                TreeImplView::Inner(n) => tree_inner(
                    n.size().to_machine().unwrap(), n.k().to_owned(), n.v().to_owned(), copy_tree(n.l()), copy_tree(n.r()),
                ),
            }
        }
        fn check(a: Ref<NameTree>, b: Ref<NameTree>) {
            match (a.view(), b.view()) {
                (TreeImplView::Leaf, TreeImplView::Leaf) => {}
                (TreeImplView::Inner(x), TreeImplView::Inner(y)) => {
                    assert_eq!(x.size().to_machine::<usize>(), y.size().to_machine::<usize>());
                    assert!(x.k().same(y.k()));
                    check(x.l(), y.l());
                    check(x.r(), y.r());
                }
                _ => panic!("different NameSet tree shapes"),
            }
        }
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            let mut layer = load();
            let rt = &mut layer.rt;
            let append: Fun<(Obj<NameTree>, Obj<NameTree>), Obj<NameTree>> = typed(rt, "Lean.NameSet.append");
            let mut sets = vec![Obj::<NameTree>::leaf()];
            for start in [0, 17] {
                let mut set = Obj::<NameTree>::leaf();
                for i in 0..65 {
                    // The two series share keys by value, each with its own object.
                    let k = Obj::<lean::Name>::num(Obj::<lean::Name>::of_str("k"), Obj::small(start + i));
                    set = name_set_insert_obj(set, k).unwrap();
                    if i % 16 == 0 { sets.push(set.clone()); }
                }
            }
            for left in &sets {
                for right in &sets {
                    let expected = rt.call_fn_ir(append, (left.clone(), right.clone())).unwrap();
                    for tree in [left.clone(), copy_tree(left.borrow())] {
                        let actual = rt.call_fn(append, (tree, right.clone())).unwrap();
                        check(expected.borrow(), actual.borrow());
                    }
                }
            }
        }).unwrap().join().unwrap();
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn name_map_queries_equal_lean_for_persistent_maps_and_sets() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            let mut layer = load();
            let rt = &mut layer.rt;
            type TestTree = TreeImpl<lean::Name, lean::Name>;
            let find: Fun<(Erased, Ref<TestTree>, Ref<lean::Name>), Obj<Opt<lean::Name>>> = typed(rt, "Lean.NameMap.find?");
            let tree_find: Fun<(Ref<TestTree>, Ref<lean::Name>), Obj<Opt<lean::Name>>> = typed(rt, "Std.DTreeMap.Internal.Impl.Const.get?._at_.Lean.NameMap.find?.spec_0._redArg");
            let contains: Fun<(Erased, Ref<TestTree>, Ref<lean::Name>), bool> = typed(rt, "Lean.NameMap.contains");
            let set_contains: Fun<(Ref<TestTree>, Ref<lean::Name>), bool> = typed(rt, "Lean.NameSet.contains");
            let tree_contains: Fun<(Ref<lean::Name>, Ref<TestTree>), bool> = typed(rt, "Std.DTreeMap.Internal.Impl.contains._at_.Lean.NameMap.contains.spec_0._redArg");
            let insert: Fun<(Erased, Obj<TestTree>, Obj<lean::Name>, Obj<lean::Name>), Obj<TestTree>> = typed(rt, "Lean.NameMap.insert");
            let set_insert: Fun<(Obj<TestTree>, Obj<lean::Name>), Obj<TestTree>> = typed(rt, "Lean.NameSet.insert");
            let mut names: Vec<_> = ["", "tree", "tree.child", "tree.λ", "other", "tree.0"].into_iter().map(|s| if s.is_empty() { Obj::<lean::Name>::anonymous_impl() } else { Obj::<lean::Name>::of_str(s) }).collect();
            for i in 0..64 { names.push(Obj::num(Obj::<lean::Name>::of_str("tree"), Obj::small(i))); }
            // Equal keys need not share their objects with the keys stored in a map.
            let queries: Vec<_> = names.iter().cloned().chain([Obj::<lean::Name>::of_str("missing"), Obj::<lean::Name>::of_str("tree.child")]).collect();
            let empty = || Obj::<TestTree>::leaf();
            let mut trees = vec![(empty(), empty())];
            for reverse in [false, true] {
                let (mut map, mut set) = (empty(), empty());
                for j in 0..names.len() {
                    let i = if reverse { names.len() - 1 - j } else { j };
                    let value = Obj::str(names[i].clone(), Obj::<lean_rt::view::Str>::string_of("value"));
                    map = rt.call_fn(insert, (Erased, map, names[i].clone(), value)).unwrap();
                    set = rt.call_fn(set_insert, (set, names[i].clone())).unwrap();
                    if j % 9 == 0 || j + 1 == names.len() { trees.push((map.clone(), set.clone())); }
                }
            }
            for (map, set) in &trees {
                for key in &queries {
                    let (m, s, k) = (map.borrow(), set.borrow(), key.borrow());
                    for (expected, actual) in [lean_and_host(rt, find, &[], (Erased, m, k)).unwrap(), lean_and_host(rt, tree_find, &[], (m, k)).unwrap()] {
                        assert!(same_option(expected.borrow(), actual.borrow()));
                        if let Some(v) = actual.borrow().get() {
                            assert_eq!(v.to_string().rsplit('.').next(), Some("value"));
                        }
                    }
                    for (expected, actual) in [lean_and_host(rt, contains, &[], (Erased, m, k)).unwrap(), lean_and_host(rt, set_contains, &[], (s, k)).unwrap(), lean_and_host(rt, tree_contains, &[], (k, m)).unwrap()] {
                        assert_eq!(expected, actual);
                    }
                }
            }
        }).unwrap().join().unwrap();
    }

    /// An empty `PersistentHashMap` node.
    fn empty_map<K, V>() -> Obj<PhmNode<K, V>> {
        Obj::<PhmNode<K, V>>::entries(Obj::array_of((0..32).map(|_| Obj::<PhmEntry<K, V, PhmNode<K, V>>>::null())))
    }

    /// A Core state of environment `env` and the given type cache, its other fields empty.
    fn core_state(rt: &mut Rt<H<Native>>, env: Obj, cache: Obj<lean::PhmNode<lean::Name, Prod<List<lean::Level>, lean::Expr>>>) -> Obj<StRef<lean::CoreState>> {
        let caches = Obj::<lean::CoreCache>::new(cache, empty_map());
        let z = || Obj::scalar(0);
        let messages = lean_rt::calls::message_log_empty(rt).expect("Lean's empty message log");
        let info = lean_rt::calls::info_state_default(rt).expect("Lean's default info state");
        let empty_opts = Obj::<lean::Options>::new(Obj::<lean::TreeImpl<lean::Name, lean::DataValue>>::leaf(), false).erase();
        let recorded_deps = Obj::ctor(0, [Obj::<Array<Any>>::array_of(std::iter::empty()).erase(), empty_opts, Obj::<Array<Any>>::array_of(std::iter::empty()).erase(), Obj::small(0).erase(), Obj::small(0).erase(), Obj::small(0).erase()], 0);
        rt.new_ref(Obj::<lean::CoreState>::new(env, Obj::small(0), Obj::<lean::NameGenerator>::new(Obj::<lean::Name>::of_str("_uniq"), Obj::small(1)), Obj::<lean::DeclNameGenerator>::new(Obj::<lean::Name>::anonymous_impl(), Obj::small(1), Obj::list_of(std::iter::empty())), z(), caches, recorded_deps, messages, info, Obj::array_of(std::iter::empty())))
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn unfold_targets_equal_lean_across_environment_versions() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            let mut layer = load();
            let mut elab = crate::elab::Elab::new(Native::new(crate::env::Store::empty(), crate::env::Env::new(Vec::new()), crate::info::Info::default()));
            let name = elab.m.st().names.of("UnfoldQuery.target");
            let native = elab.m.st().cnst(name, &[]);
            layer.rt.with_test_elab(&mut elab, |rt| {
                let native = expr(&mut rt.host, native);
                let initial = super::super::super::env::environment(rt, crate::name::Name::ANON).unwrap().into_obj();
                let set: Fun<(Obj, Obj<lean::Name>, u8, u8, Obj), Obj> = typed(rt, "_private.Lean.ReducibilityAttrs.0.Lean.setReducibilityStatusCore");
                let projection: Fun<(Obj, Obj<lean::Name>, Obj<lean::Name>, Obj<Nat>, Obj<Nat>, u8), Obj> = typed(rt, "Lean.addProjectionFnInfo");
                let target: Fun<(Ref<lean::Expr>, Ref<StRef<lean::CoreState>>, Erased), Obj<IoResult<Bool>>> = typed(rt, "Lean.Meta.Sym.isUnfoldReducibleTarget._redArg");
                let full: Fun<(Ref<lean::Expr>, Ref<Any>, Ref<StRef<lean::CoreState>>, Erased), Obj<IoResult<Bool>>> = typed(rt, "Lean.Meta.Sym.isUnfoldReducibleTarget");
                let names: Vec<_> = ["UnfoldQuery.target", "UnfoldQuery.proj", "Lean.Grind.EqMatch", "Lean.Grind.MatchCond", "Lean.Grind.nestedDecidable", "Other.Grind.EqMatch", "Lean.Grind.EqMatch.child"].into_iter().map(Obj::<lean::Name>::of_str).collect();
                let mut env = initial.clone();
                for n in &names {
                    env = rt.call_fn(set, (env, n.clone(), 0, 0, Obj::scalar(0))).unwrap();
                }
                let extended = rt.call_fn(projection, (env.clone(), names[1].clone(), names[0].clone(), Obj::small(0), Obj::small(0), 0)).unwrap();
                let mut pool = vec![native, mk_bvar(rt, 0).unwrap()];
                for n in &names {
                    let u = constructors::mk_level_param(n.clone());
                    for us in [Obj::<List<lean::Level>>::list_of(std::iter::empty()), Obj::<List<lean::Level>>::list_of([u].into_iter())] {
                        pool.push(constructors::mk_const(rt, n.clone(), us).unwrap());
                    }
                }
                let atoms = pool.clone();
                for e in &atoms {
                    pool.push(mk_app(rt, e.clone(), e.clone()).unwrap());
                    for kind in [LAM, FORALL] { pool.push(mk_binding(rt, kind, names[0].clone(), e.clone(), pool[1].clone(), 0).unwrap()); }
                    pool.push(mk_let(rt, names[0].clone(), pool[1].clone(), e.clone(), pool[1].clone(), false).unwrap());
                    pool.push(mk_mdata(rt, Obj::<lean::KVMap>::list_of(std::iter::empty()), e.clone()).unwrap());
                    pool.push(mk_proj(rt, names[0].clone(), Obj::small(0), e.clone()).unwrap());
                }
                for source in [&initial, &env, &extended, &env, &initial] {
                    let state = core_state(rt, source.clone(), empty_map());
                    for e in &pool {
                        let (expected, actual) = lean_and_host(rt, target, &[], (e.borrow(), state.borrow(), Erased)).unwrap();
                        assert_eq!(expected.borrow().ok().map(|b| b.get()), actual.borrow().ok().map(|b| b.get()));
                        let (expected, actual) = lean_and_host(rt, full, &[], (e.borrow(), Ref::scalar(0), state.borrow(), Erased)).unwrap();
                        assert_eq!(expected.borrow().ok().map(|b| b.get()), actual.borrow().ok().map(|b| b.get()));
                    }
                }
                drop(pool);
                rt.host.reducibility.clear();
            });
        }).unwrap().join().unwrap();
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn symbolic_queries_equal_lean_with_shared_and_distinct_children() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            let mut layer = load();
            let mut elab = crate::elab::Elab::new(Native::new(crate::env::Store::empty(), crate::env::Env::new(Vec::new()), crate::info::Info::default()));
            layer.rt.with_test_elab(&mut elab, |rt| {
                type Entry = Prod<lean::Name, lean::ReducibilityStatus>;
                let search: Fun<(Ref<Array<Entry>>, Ref<Entry>, Obj<Nat>, Obj<Nat>), Obj<Opt<Entry>>> = typed(rt, "Array.binSearchAux._at_.Lean.getReducibilityStatusCore.spec_1._redArg");
                let mut names: Vec<_> = (0..20).map(|i| Obj::<lean::Name>::of_str(&format!("Search.n{i}"))).collect();
                names.sort_by(|a, b| a.borrow().quick_cmp(b.borrow()));
                let mut entries = Vec::new();
                for name in &names {
                    entries.push(Obj::<Entry>::pair(name.clone(), Obj::<lean::ReducibilityStatus>::reducible()));
                    entries.push(Obj::<Entry>::pair(name.clone(), Obj::<lean::ReducibilityStatus>::irreducible()));
                }
                let array = Obj::<Array<Entry>>::array_of(entries.iter().cloned());
                for lo in [0, entries.len() / 3, entries.len() - 1] {
                    for hi in [lo, (lo + entries.len() - 1) / 2, entries.len() - 1] {
                        for key in &entries {
                            let (expected, actual) = lean_and_host(rt, search, &[], (array.borrow(), key.borrow(), Obj::small(lo), Obj::small(hi))).unwrap();
                            assert!(same_option(expected.borrow(), actual.borrow()));
                        }
                    }
                }
                let alpha: Fun<(Ref<lean::Expr>, Ref<lean::Expr>), bool> = typed(rt, "_private.Lean.Meta.Sym.AlphaShareCommon.0.Lean.Meta.Sym.alphaEq");
                let member: Fun<(Ref<lean::Expr>, Ref<List<lean::Expr>>), bool> = typed(rt, "List.elem._at_.Lean.Meta.Grind.ParentSet.insert.spec_0");
                let levels: Fun<(Ref<List<lean::Level>>, Ref<List<lean::Level>>), bool> = typed(rt, "List.beq._at_.Lean.Core.instantiateTypeLevelParams.spec_2");
                let normalized: Fun<(Ref<lean::Expr>,), bool> = typed(rt, "_private.Lean.Meta.Sym.Util.0.Lean.Meta.Sym.levelsAlreadyNormalized");
                let dependencies: Fun<(Ref<Array<lean::Expr>>, Ref<lean::Expr>), Obj<Array<Nat>>> = typed(rt, "_private.Lean.Meta.FunInfo.0.Lean.Meta.collectDeps");
                let (x, y) = (Obj::<lean::Name>::of_str("x"), Obj::<lean::Name>::of_str("y"));
                let mut pool = vec![mk_bvar(rt, 0).unwrap(), mk_bvar(rt, 0).unwrap(), mk_bvar(rt, 1).unwrap()];
                pool.push(constructors::mk_sort(rt, Obj::<lean::Level>::zero_impl()).unwrap());
                for name in [&x, &y] {
                    pool.push(constructors::mk_const(rt, name.clone(), Obj::list_of(std::iter::empty())).unwrap());
                    for bi in [0, 1] {
                        for kind in [LAM, FORALL] { pool.push(mk_binding(rt, kind, name.clone(), pool[0].clone(), pool[2].clone(), bi).unwrap()); }
                    }
                    pool.push(constructors::mk_fvar(name.clone()));
                    pool.push(mk_mvar(name.clone()));
                    for i in 0..3 { pool.push(mk_proj(rt, name.clone(), Obj::small(i), pool[0].clone()).unwrap()); }
                }
                for i in 0..3 {
                    pool.push(mk_app(rt, pool[i].clone(), pool[2].clone()).unwrap());
                    for nd in [false, true] { pool.push(mk_let(rt, x.clone(), pool[i].clone(), pool[0].clone(), pool[2].clone(), nd).unwrap()); }
                }
                for i in 0..3 { pool.push(mk_mdata(rt, Obj::<lean::KVMap>::list_of(std::iter::empty()), pool[i].clone()).unwrap()); }
                // Include repeated variables, non-variables and structurally equal but distinct terms.
                let vars = Obj::<Array<lean::Expr>>::array_of(pool.iter().chain(pool.iter().rev()).cloned().collect::<Vec<_>>().into_iter());
                let mut applications = Vec::new();
                for e in &pool {
                    for a in &pool { applications.push(mk_app(rt, e.clone(), a.clone()).unwrap()); }
                }
                for e in pool.iter().chain(&applications) {
                    let (expected, actual) = lean_and_host(rt, dependencies, &[], (vars.borrow(), e.borrow())).unwrap();
                    assert_eq!(expected.borrow().iter().map(|n| n.to_machine::<usize>().unwrap()).collect::<Vec<_>>(), actual.borrow().iter().map(|n| n.to_machine::<usize>().unwrap()).collect::<Vec<_>>());
                }
                for a in &pool {
                    for b in &pool {
                        let (expected, actual) = lean_and_host(rt, alpha, &[], (a.borrow(), b.borrow())).unwrap();
                        assert_eq!(expected, actual, "alpha equality");
                    }
                }
                let find_key: Fun<(Ref<AlphaMap>, usize, Ref<lean::Expr>, Ref<lean::Expr>), Obj<lean::Expr>> = typed(rt, "Lean.PersistentHashMap.findKeyDAux._at_._private.Lean.Meta.Sym.AlphaShareCommon.0.Lean.Meta.Sym.save.spec_0._redArg");
                let find_entry: Fun<(Ref<AlphaMap>, usize, Ref<lean::Expr>), Obj<Opt<Prod<lean::Expr, Any>>>> = typed(rt, "Lean.PersistentHashMap.findEntryAux._at_.Lean.PersistentHashMap.findEntry?._at_._private.Lean.Meta.Sym.AlphaShareCommon.0.Lean.Meta.Sym.go.spec_0.spec_0._redArg");
                // Collision order, empty slots, direct entries, and shared nested references.
                for length in [0, 1, pool.len() / 2, pool.len()] {
                    let keys = Obj::<Array<lean::Expr>>::array_of(pool[..length].iter().cloned());
                    let values = Obj::<Array<Any>>::array_of((0..length).map(Obj::scalar));
                    let collision = Obj::<AlphaMap>::collision(keys, values);
                    let direct = Obj::<PhmEntry<lean::Expr, Any, AlphaMap>>::entry(pool[0].clone(), Obj::scalar(17));
                    let reference = Obj::<PhmEntry<lean::Expr, Any, AlphaMap>>::ref_(collision.clone());
                    let mut slots: Vec<_> = (0..32).map(|_| Obj::<PhmEntry<lean::Expr, Any, AlphaMap>>::null()).collect();
                    slots[3] = direct; slots[7] = reference;
                    let branch = Obj::<AlphaMap>::entries(Obj::array_of(slots.into_iter()));
                    for (root, hash) in [(&collision, 0), (&branch, 3), (&branch, 7), (&branch, 15)] {
                        for key in &pool {
                            let (expected, actual) = lean_and_host(rt, find_key, &[], (root.borrow(), hash, key.borrow(), pool[0].borrow())).unwrap();
                            assert!(expected.borrow().same(actual.borrow()));
                            let (expected, actual) = lean_and_host(rt, find_entry, &[], (root.borrow(), hash, key.borrow())).unwrap();
                            match (expected.borrow().get(), actual.borrow().get()) {
                                (None, None) => {}
                                (Some(e), Some(a)) => assert!(e.fst().same(a.fst()) && e.snd().same(a.snd())),
                                _ => panic!("one lookup found an entry, the other none"),
                            }
                        }
                    }
                }
                let assoc = rt.fns.iter().position(|f| {
                    let n = f.name().to_string();
                    n.starts_with("Std.DHashMap.Internal.AssocList.get?.") && n.contains("normalizeLevels") && n.ends_with("._redArg")
                }).unwrap() as u32;
                let assoc: Fun<(Ref<lean::Expr>, Ref<lean::AssocList<lean::Expr, Any>>), Obj<Opt<Any>>> = rt.typed_fn(assoc);
                let mut associations = Obj::<lean::AssocList<lean::Expr, Any>>::nil();
                for (i, key) in pool.iter().enumerate() {
                    associations = Obj::<lean::AssocList<lean::Expr, Any>>::cons(key.clone(), Obj::scalar(i), associations);
                    for query in &pool {
                        let (expected, actual) = lean_and_host(rt, assoc, &[], (query.borrow(), associations.borrow())).unwrap();
                        assert!(same_option(expected.borrow(), actual.borrow()));
                    }
                }
                let mut xs = Obj::<List<lean::Expr>>::list_of(std::iter::empty());
                for a in &pool {
                    xs = Obj::<List<lean::Expr>>::cons(a.clone(), xs);
                    for b in &pool {
                        let (expected, actual) = lean_and_host(rt, member, &[], (b.borrow(), xs.borrow())).unwrap();
                        assert_eq!(expected, actual);
                    }
                }
                let (u, v) = (constructors::mk_level_param(x.clone()), constructors::mk_level_param(y.clone()));
                let max = constructors::mk_level_max(rt, false, u.clone(), v.clone()).unwrap();
                let mut lists = vec![Obj::<List<lean::Level>>::list_of(std::iter::empty())];
                for a in [Obj::<lean::Level>::zero_impl(), u.clone(), v.clone(), max] { lists.push(Obj::list_of([a].into_iter())); }
                for us in &lists { pool.push(constructors::mk_const(rt, x.clone(), us.clone()).unwrap()); }
                for e in &pool {
                    let (expected, actual) = lean_and_host(rt, normalized, &[], (e.borrow(),)).unwrap();
                    assert_eq!(expected, actual);
                }
                for a in &lists {
                    for b in &lists {
                        let (expected, actual) = lean_and_host(rt, levels, &[], (a.borrow(), b.borrow())).unwrap();
                        assert_eq!(expected, actual);
                    }
                }
                let instantiate: Fun<(Obj<lean::ConstantVal>, Obj<List<lean::Level>>, Ref<StRef<lean::CoreState>>, Erased), Obj<IoResult<lean::Expr>>> = typed(rt, "Lean.Core.instantiateTypeLevelParams._redArg");
                let cache = empty_map::<lean::Name, Prod<List<lean::Level>, lean::Expr>>();
                let (expected_state, actual_state) = (core_state(rt, Obj::scalar(0), cache.clone()), core_state(rt, Obj::scalar(0), cache));
                let ty = constructors::mk_sort(rt, u.clone()).unwrap();
                let cv = Obj::<lean::ConstantVal>::new(x.clone(), Obj::list_of([x.clone()].into_iter()), ty);
                for us in lists.iter().chain(lists.iter().rev()).chain(lists.iter()) {
                    let expected = lean(rt, instantiate, &[], (cv.clone(), us.clone(), expected_state.borrow(), Erased)).unwrap();
                    let actual = rt.call_fn(instantiate, (cv.clone(), us.clone(), actual_state.borrow(), Erased)).unwrap();
                    let (e, a) = (expected.borrow().ok().unwrap(), actual.borrow().ok().unwrap());
                    assert!(eq(rt, a, e, true).unwrap());
                    let cached = |rt: &Rt<H<Native>>, state: &Obj<StRef<lean::CoreState>>| {
                        let mut out = Vec::new();
                        let map = state.borrow().get(rt).cache().inst_level_type();
                        super::super::super::phm::phm_all(map, &mut out);
                        out.len()
                    };
                    let (a, e) = (cached(rt, &actual_state), cached(rt, &expected_state));
                    assert_eq!(a, 1); assert_eq!(e, 1);
                }
            });
        }).unwrap().join().unwrap();
    }

    #[test]
    fn name_tree_value_matches_quick_cmp_including_hash_collisions() {
        let anon = Obj::<lean::Name>::anonymous_impl();
        let base = lean_rt::name::mk_str(lean_rt::name::mk_num(anon.clone(), 5), "x");
        let h = base.borrow().hash();
        let c1 = Obj::<lean::Name>::str_impl(h, lean_rt::name::mk_num(anon.clone(), 6), Obj::<lean_rt::view::Str>::string_of("x"));
        let c2 = Obj::<lean::Name>::str_impl(h, lean_rt::name::mk_num(anon.clone(), 5), Obj::<lean_rt::view::Str>::string_of("y"));
        let c3 = Obj::<lean::Name>::num_impl(h, lean_rt::name::mk_num(anon.clone(), 5), Obj::<Nat>::of_u64(42));
        let c_anon = Obj::<lean::Name>::str_impl(1723, anon.clone(), Obj::<lean_rt::view::Str>::string_of("collide_anon"));
        let missing_collide = Obj::<lean::Name>::str_impl(h, lean_rt::name::mk_num(anon.clone(), 5), Obj::<lean_rt::view::Str>::string_of("z"));
        let keys = [anon.clone(), base.clone(), c1, c2, c3, c_anon, lean_rt::name::mk_str(anon.clone(), "α.β")];
        let mut tree: Obj<TreeImpl<lean::Name, Nat>> = Obj::<TreeImpl<lean::Name, Nat>>::leaf();
        for (i, k) in keys.iter().enumerate() {
            tree = name_tree_insert(tree, k.clone(), Obj::<Nat>::small(i + 10)).expect("insert");
        }
        for (i, k) in keys.iter().enumerate() {
            assert_eq!(name_tree_value(tree.borrow(), k.borrow()).and_then(|v: Ref<'_, Nat>| v.small()), Some(i + 10), "same ptr {i}");
        }
        let base_copy = lean_rt::name::mk_str(lean_rt::name::mk_num(anon.clone(), 5), "x");
        assert_eq!(name_tree_value(tree.borrow(), base_copy.borrow()).and_then(|v: Ref<'_, Nat>| v.small()), Some(11));
        assert!(name_tree_value(tree.borrow(), missing_collide.borrow()).is_none());
    }
}
