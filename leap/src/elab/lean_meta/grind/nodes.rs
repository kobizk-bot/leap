//! The E-graph index is shared with Lean's internalizer, congruence closure and E-matcher.
//! Keys are the addresses of hash-consed expressions. Saved goals retain their own map roots.
#![forbid(unsafe_code)]
use super::*;
use super::super::phm;
use lean_rt::view::{IoResult, Opt};
use lean_rt::views::{Expr, GrindENode, GrindGoal, PhmNode};

pub(super) type NodeMap = PhmNode<Expr, GrindENode>;

fn key_hash(expr: Ref<Expr>) -> u64 {
    (expr.addr() >> 3) as u64
}

pub(super) fn entry<'a, V>(map: Ref<'a, PhmNode<Expr, V>>, expr: Ref<Expr>) -> Option<Ref<'a, V>> {
    phm::phm_find(map, key_hash(expr), |key| Ok::<_, std::convert::Infallible>(key.same(expr)))
        .unwrap().map(|(_, value)| value)
}

fn root<'a>(map: Ref<'a, NodeMap>, expr: Ref<Expr>) -> Option<Ref<'a, Expr>> {
    entry(map, expr).map(|node| node.root())
}

lean_rt::prim! {
    fn find[C: Core](rt: H<C>) for lean_rt::overrides::PersistentHashMapFindAtredArg => (map, expr) -> Obj<Opt<Any>> {
        Ok(match entry(map, expr) { Some(node) => Obj::some(node.to_owned()), None => Obj::none() })
    }
}

lean_rt::prim! {
    fn contains[C: Core](rt: H<C>) for lean_rt::overrides::PersistentHashMapContainsAtredArg => (map, expr) -> bool {
        Ok(entry(map, expr).is_some())
    }
}

lean_rt::prim! {
    fn insert[C: Core](rt: H<C>) for lean_rt::overrides::PersistentHashMapInsertAtredArg2 => (map, key, value) -> Obj<PhmNode<Expr, Any>> {
        Ok(phm::phm_insert(&mut ExprKeys, map, key_hash(key.borrow()), 1, key, value).unwrap())
    }
}

/// Insert an owned key and value into an owned E-graph map.
pub(super) fn insert_entry<V>(map: Obj<PhmNode<Expr, V>>, key: Obj<Expr>, value: Obj<V>) -> Obj<PhmNode<Expr, V>> {
    phm::phm_insert(&mut ExprKeys, map, key_hash(key.borrow()), 1, key, value).unwrap()
}

pub(super) fn root_hash(map: Ref<NodeMap>, expr: Ref<Expr>) -> u64 {
    key_hash(root(map, expr).unwrap_or(expr))
}

pub(super) fn equal_roots(map: Ref<NodeMap>, lhs: Ref<Expr>, rhs: Ref<Expr>) -> bool {
    lhs.same(rhs) || root(map, lhs).is_some_and(|l| root(map, rhs).is_some_and(|r| l.same(r)))
}

lean_rt::prim! {
    fn hash_root[C: Core](rt: H<C>) for lean_rt::overrides::TacticGrindTypesGrindHashRoot => (map, expr) -> u64 {
        Ok(root_hash(map, expr))
    }
}

lean_rt::prim! {
    fn same_root[C: Core](rt: H<C>) for lean_rt::overrides::TacticGrindTypesGrindHasSameRoot => (map, lhs, rhs) -> bool {
        Ok(equal_roots(map, lhs, rhs))
    }
}

lean_rt::prim! {
    /// `Goal.getENode (goal) (e)` in `MetaM`.
    fn get_node[C: Core](rt: H<C>) for lean_rt::overrides::GrindGoalGetENode => (goal, e, ctx, sref, cctx, csref, _w) -> Obj<IoResult<GrindENode>> {
        let map = goal.to_goal_state().enode_map();
        let Some(node) = entry(map, e.borrow()) else {
            // throwNonInternalizedExpr builds the diagnostic in MetaM.
            return rt.fallback_fn((goal, e, ctx, sref, cctx, csref, _w));
        };
        Ok(Obj::<IoResult<GrindENode>>::ok(node.to_owned()))
    }
}

pub(super) fn register<C: Core>(rt: &mut Rt<H<C>>) {
    rt.over_sig(find::<C>());
    rt.over_sig(contains::<C>());
    rt.over_sig(insert::<C>());
    rt.over_sig(hash_root::<C>());
    rt.over_sig(same_root::<C>());
    rt.over_sig(get_node::<C>());
}

#[cfg(test)]
mod tests;
