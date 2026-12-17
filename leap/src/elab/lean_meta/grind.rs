//! Lean core's E-matching argument dispatch, retaining its assignment and equality operations.
#![forbid(unsafe_code)]
use super::{MetaHost, terms};
use crate::core::Core;
use lean_rt::{interp::{R, Rt}, obj::*, typed::Erased, view::{IoResult, List, StRef}, views::{self as lean, ExprView}};

type H<C> = MetaHost<C>;

mod congruence;
mod maps;
mod ematch;
mod simprocs;
pub(super) use simprocs::Simprocs;
mod nodes;
mod timestamps;

struct ExprKeys;

impl<T> super::phm::Keys<T> for ExprKeys {
    type Error = std::convert::Infallible;
    fn hash(&mut self, key: Ref<T>) -> Result<u64, Self::Error> { Ok((key.addr() >> 3) as u64) }
    fn equal(&mut self, key: Ref<T>, other: Ref<T>) -> Result<bool, Self::Error> { Ok(key.same(other)) }
}

/// Lean's `ParentSet.insert`: retain its list order and its expression equality.
fn parent_insert<C: Core>(rt: &mut Rt<H<C>>, parents: Ref<List<lean::Expr>>, parent: Ref<lean::Expr>) -> R<Obj<List<lean::Expr>>> {
    for existing in parents.iter() {
        if terms::eq(rt, parent, existing, false)? { return Ok(parents.to_owned()); }
    }
    Ok(Obj::<List<lean::Expr>>::cons(parent.to_owned(), parents.to_owned()))
}

lean_rt::prim! {
    /// `GoalM`'s reduced argument form: parent, child, goal reference, world.
    fn register_parent[C: Core](rt: H<C>) for lean_rt::overrides::GrindRegisterParentredArg => (parent, child, goal_ref, _w) -> Obj<IoResult<Any>> {
        let goal = goal_ref.get(rt).to_owned();
        let found = lean_rt::calls::grind_root(rt, goal.borrow(), child.borrow())?;
        let root = found.borrow().get().unwrap_or(child.borrow()).to_owned();
        let map = goal.borrow().to_goal_state().parents();
        let hash = (root.borrow().addr() >> 3) as u64;
        let old = super::phm::phm_find(map, hash, |other| Ok::<_, std::convert::Infallible>(root.borrow().same(other)))
            .unwrap().map(|(_, value)| value.to_owned()).unwrap_or_else(|| Obj::<List<lean::Expr>>::list_of(std::iter::empty()));
        let parents = parent_insert(rt, old.borrow(), parent.borrow())?;
        drop(old);
        drop(found);
        drop(goal);
        goal_ref.modify(rt, |goal| {
            let mut goal = goal.into_mut();
            goal.update_to_goal_state(|state| {
                let mut state = state.into_mut();
                state.update_parents(|map| super::phm::phm_insert(&mut ExprKeys, map, hash, 1, root, parents).unwrap());
                state.into_obj()
            });
            (goal.into_obj(), ())
        })?;
        Ok(Obj::<IoResult<Any>>::ok(Obj::scalar(0)))
    }
}

/// The grind annotations tested by its expression traversals are exact application spines; metadata
/// is not transparent to `Expr.isAppOfArity`.
fn annotation_of<C: Core, const KIND: u8>(rt: &mut Rt<H<C>>, mut head: Ref<lean::Expr>) -> R<bool> {
    let (name, arity): (&[u8], _) = match KIND {
        0 => (b"simpMatchDiscrsOnly", 2),
        1 => (b"PreMatchCond", 1),
        2 => (b"MatchCond", 1),
        _ => unreachable!(),
    };
    for _ in 0..arity {
        let ExprView::App(app) = head.view(rt)? else { return Ok(false); };
        head = app.fn_(rt)?;
    }
    let ExprView::Const(constant) = head.view(rt)? else { return Ok(false); };
    Ok(congruence::named(constant.decl_name(rt)?, &[name, b"Grind", b"Lean"]))
}

macro_rules! annotation_prims {
    ($name:ident, $boxed:ident, $kind:literal, $sig:ident, $boxed_sig:ident) => {
        lean_rt::prim! {
            fn $name[C: Core](rt: H<C>) for lean_rt::overrides::$sig => (e) -> bool {
                annotation_of::<C, $kind>(rt, e)
            }
        }

        lean_rt::prim! {
            fn $boxed[C: Core](rt: H<C>) for lean_rt::overrides::$boxed_sig => (e) -> Obj {
                Ok(Obj::scalar(usize::from(annotation_of::<C, $kind>(rt, e.borrow())?)))
            }
        }
    };
}
annotation_prims!(simp_match_discrs_only, simp_match_discrs_only_boxed, 0, GrindIsSimpMatchDiscrsOnly, GrindIsSimpMatchDiscrsOnlyBoxed);
annotation_prims!(pre_match_cond, pre_match_cond_boxed, 1, GrindIsPreMatchCond, GrindIsPreMatchCondBoxed);
annotation_prims!(match_cond, match_cond_boxed, 2, GrindIsMatchCond, GrindIsMatchCondBoxed);

pub(super) fn register<C: Core>(rt: &mut Rt<H<C>>) {
    congruence::register(rt);
    maps::register(rt);
    nodes::register(rt);
    timestamps::register(rt);
    rt.over_sig(simp_match_discrs_only::<C>());
    rt.over_sig(simp_match_discrs_only_boxed::<C>());
    rt.over_sig(pre_match_cond::<C>());
    rt.over_sig(pre_match_cond_boxed::<C>());
    rt.over_sig(match_cond::<C>());
    rt.over_sig(match_cond_boxed::<C>());
    simprocs::register(rt);
    ematch::register(rt);
    rt.over_sig(register_parent::<C>());
}

#[cfg(test)]
mod tests;
