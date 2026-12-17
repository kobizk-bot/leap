//! Propagate the E-matching modification time after merging congruence classes.
#![forbid(unsafe_code)]
use super::*;
use lean_rt::view::{IoResult, StRef};

lean_rt::prim! {
    /// `updateMT (root)` in `GoalM`: the goal reference, the grind contexts and state references, `MetaM`'s.
    /// Parent lists stay immutable for the entire walk. A node receives the current time before
    /// descending to its parents, so cycles and shared ancestors need no separate visited set.
    fn update[C: Core](rt: H<C>) for lean_rt::overrides::TacticGrindCoreGrindUpdateMT => (root, goal_ref, x2, x3, x4, x5, x6, ctx, sref, cctx, csref, _w) -> Obj<IoResult<Any>> {
        let missing = goal_ref.modify(rt, |goal| {
            let parent_map = goal.borrow().to_goal_state().parents().to_owned();
            let time = goal.borrow().to_goal_state().ematch().gmt().to_owned();
            let mut untouched = Some(goal);
            let mut writable: Option<lean::GrindGoalMut> = None;
            let mut list = nodes::entry(parent_map.borrow(), root);
            let mut pending = Vec::new();
            let mut missing = None;
            loop {
                let Some(current) = list else {
                    let Some(next) = pending.pop() else { break; };
                    list = Some(next);
                    continue;
                };
                let Some((parent, tail)) = current.uncons() else {
                    list = None;
                    continue;
                };
                list = Some(tail);
                let node = if let Some(goal) = &writable {
                    nodes::entry(goal.get().to_goal_state().enode_map(), parent)
                } else {
                    nodes::entry(untouched.as_ref().expect("a goal").borrow().to_goal_state().enode_map(), parent)
                };
                let Some(node) = node else {
                    missing = Some(parent.to_owned());
                    break;
                };
                if !node.mt().lt(time.borrow()) { continue; }
                let node = node.copy_ctor();
                let goal = writable.get_or_insert_with(|| untouched.take().expect("a goal").into_mut());
                let mut node = node.into_mut();
                node.set_mt(time.clone());
                let node = node.into_obj();
                goal.update_to_goal_state(|state| {
                    let mut state = state.into_mut();
                    state.update_enode_map(|map| nodes::insert_entry(map, parent.to_owned(), node));
                    state.into_obj()
                });
                if let Some(ancestors) = nodes::entry(parent_map.borrow(), parent) {
                    if tail.uncons().is_some() { pending.push(tail); }
                    list = Some(ancestors);
                }
            }
            let goal = match writable {
                Some(goal) => goal.into_obj(),
                None => untouched.expect("an unchanged goal"),
            };
            (goal, missing)
        })?;
        if let Some(parent) = missing {
            // Keep the updates preceding this parent, then use Goal.getENode's MetaM diagnostic.
            let goal = goal_ref.get(rt).to_owned();
            let result = lean_rt::calls::grind_goal_get_enode(rt, goal.borrow(), parent, ctx, sref, cctx, csref, _w)?;
            return Ok(result.rethrow());
        }
        Ok(Obj::<IoResult<Any>>::ok(Obj::scalar(0)))
    }
}

pub(super) fn register<C: Core>(rt: &mut Rt<H<C>>) {
    rt.over_sig(update::<C>());
}

#[cfg(test)]
mod tests;
