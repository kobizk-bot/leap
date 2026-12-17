#![forbid(unsafe_code)]
use super::*;
use super::super::super as boundary;
use super::super::super::test_util::{call_prim_obj, force_ir};
use lean_rt::typed::Value;
use lean_rt::view::{Nat, StRef};

// Use the missing expression as the exception payload to observe the order of a failed walk.
lean_rt::prim! {
    fn lookup[C: Core](_rt: H<C>, goal: Ref, key: Ref) -> Obj {
        let goal: Ref<'_, lean::GrindGoal> = goal.downcast().unwrap();
        let key_typed: Ref<'_, lean::Expr> = key.downcast().unwrap();
        let entry = nodes::entry(goal.to_goal_state().enode_map(), key_typed);
        let payload = entry.map_or(key, Ref::erase).to_owned();
        Ok(Obj::ctor(u8::from(entry.is_none()), [payload], 0))
    }
}

#[test]
#[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
fn modification_times_match_ir_on_shared_cyclic_parent_lists() {
    std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
        type Native = crate::meta::Meta;
        boundary::set_imports(&["Lean".into()]);
        let mut layer = boundary::Meta::<Native>::load().expect("meta image");
        let rt = &mut layer.rt;
        let visit = boundary::fun(rt, "_private.Lean.Meta.Tactic.Grind.Core.0.Lean.Meta.Grind.updateMT");
        force_ir(rt, visit);

        let get_node = boundary::fun(rt, "Lean.Meta.Grind.Goal.getENode");
        let h = lookup::<Native>();
        rt.fns[get_node as usize].kind = lean_rt::interp::Kind::prim(h.imp, lean_rt::interp::Own::Typed(h.sig));
        rt.fns[get_node as usize].host = true;
        let init_goal = boundary::fun(rt, "Lean.Meta.Grind.instInhabitedGoal");
        let init_node = boundary::fun(rt, "Lean.Meta.Grind.instInhabitedENode");
        let prototype: Obj<lean::GrindENode> = rt.call_objs(init_node, Vec::new()).unwrap().downcast().unwrap();
        let insert = |map: Obj, key: &Obj, value: Obj| -> Obj {
            let map: Obj<lean::PhmNode<lean::Expr, Any>> = map.downcast().unwrap();
            let key: Obj<lean::Expr> = key.clone().downcast().unwrap();
            nodes::insert_entry(map, key, value).erase()
        };
        let keys: Vec<Obj> = (0..30).map(|i| {
            Obj::ctor(1, [Obj::<lean::Name>::of_str(&format!("Timestamps.x{i}")).erase()], 8)
        }).collect();
        for (time, incomplete) in [
            (Obj::<Nat>::small(0), false),
            (Obj::<Nat>::small(3), false),
            (Obj::<Nat>::of_u64(u64::MAX), false),
            (Obj::<Nat>::small(3), true),
        ] {
            let goal: Obj<lean::GrindGoal> = rt.call_objs(init_goal, Vec::new()).unwrap().downcast().unwrap();
            let mut goal = goal.into_mut();
            let mut state = goal.get().to_goal_state().to_owned().into_mut();
            let mut nodes_map = state.get().enode_map().to_owned().erase();
            let mut parents_map = state.get().parents().to_owned().erase();
            for (i, key) in keys.iter().enumerate() {
                let mut node = prototype.clone().into_mut();
                let expr: Obj<lean::Expr> = key.clone().downcast().unwrap();
                node.set_self(expr.clone());
                node.set_next(expr.clone());
                node.set_root(expr.clone());
                node.set_congr(expr);
                node.set_mt(Obj::<Nat>::small(i % 5));
                if !(incomplete && matches!(i, 2 | 7)) {
                    nodes_map = insert(nodes_map, key, node.into_obj().erase());
                }
                let list = Obj::list([i + 1, i + 3, i + 1, 2 * i].into_iter().rev().map(|j| keys[j % keys.len()].clone()));
                parents_map = insert(parents_map, key, list);
            }
            state.set_enode_map(nodes_map.downcast().unwrap());
            state.set_parents(parents_map.downcast().unwrap());
            let mut ematch = state.get().ematch().to_owned().into_mut();
            ematch.set_gmt(time);
            state.set_ematch(ematch.into_obj());
            goal.set_to_goal_state(state.into_obj());
            let original = goal.into_obj().erase();
            let actual: Obj<StRef<Any>> = Obj::unattached(original.clone());
            let expected: Obj<StRef<Any>> = Obj::unattached(original.clone());
            let mut failures = 0;
            for root in &keys {
                let mk_args = |goal_ref: &Obj<StRef<Any>>| -> Vec<Value> {
                    let mut args: Vec<Value> = (0..12).map(|_| Value::Obj(Obj::scalar(0))).collect();
                    args[0] = Value::Obj(root.clone());
                    args[1] = Value::Obj(goal_ref.clone().erase());
                    args[11] = Value::Obj(Obj::scalar(0));
                    args
                };
                let reference = rt.call_values(visit, mk_args(&expected)).unwrap();
                let result = call_prim_obj(rt, visit, update::<Native>().typed(), mk_args(&actual));
                assert_eq!(result.borrow().tag(), reference.borrow().tag());
                assert!(result.borrow().field(0).same(reference.borrow().field(0)));
                failures += usize::from(result.borrow().tag() != 0);
                for (i, key) in keys.iter().enumerate() {
                    let key_typed: Ref<'_, lean::Expr> = key.borrow().downcast().unwrap();
                    let stamp = |goal: Ref<'_>| -> Option<usize> {
                        let goal: Ref<'_, lean::GrindGoal> = goal.downcast().unwrap();
                        nodes::entry(goal.to_goal_state().enode_map(), key_typed).map(|node| node.mt().addr())
                    };
                    let act_goal = actual.borrow().get_owned();
                    let exp_goal = expected.borrow().get_owned();
                    assert_eq!(stamp(act_goal.borrow()), stamp(exp_goal.borrow()));
                    assert_eq!(stamp(original.borrow()), (!(incomplete && matches!(i, 2 | 7))).then(|| Obj::<Nat>::small(i % 5).borrow().addr()));
                }
            }
            assert_eq!(failures > 0, incomplete);
        }
    }).unwrap().join().unwrap();
}
