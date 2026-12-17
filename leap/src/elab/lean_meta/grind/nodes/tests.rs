#![forbid(unsafe_code)]
use super::*;
use super::super::super as boundary;
use super::super::super::test_util::{call_prim_obj, call_prim_scalar, empty_phm, force_ir};
use lean_rt::typed::Value;

#[test]
#[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
fn node_index_matches_ir_across_shared_goals() {
    std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
        type Native = crate::meta::Meta;
        boundary::set_imports(&["Lean".into()]);
        let mut layer = boundary::Meta::<Native>::load().expect("meta image");
        let rt = &mut layer.rt;
        let reference = [
            "Lean.PersistentHashMap.insert._at_.Lean.Meta.Grind.registerParent.spec_0._redArg",
            "Lean.PersistentHashMap.find?._at_._private.Lean.Meta.Tactic.Grind.Types.0.Lean.Meta.Grind.hashRoot.spec_0._redArg",
            "_private.Lean.Meta.Tactic.Grind.Types.0.Lean.Meta.Grind.hashRoot",
            "_private.Lean.Meta.Tactic.Grind.Types.0.Lean.Meta.Grind.hasSameRoot",
        ].map(|name| {
            let f = boundary::fun(rt, name);
            force_ir(rt, f);
            f
        });
        let empty = empty_phm();
        let mut maps = [empty.clone(), empty];
        // Each separately allocated variable has pointer identity even for repeated names.
        let exprs: Vec<Obj> = (0..64).map(|i| {
            Obj::ctor(1, [Obj::<lean_rt::views::Name>::of_str(&format!("x{}", i % 5)).erase()], 8)
        }).collect();
        let mut versions = Vec::new();
        for i in 0..128 {
            let key = &exprs[i % 62];
            let rep = &exprs[(i / 3) % 11];
            let node = Obj::ctor(0, [key.clone(), key.clone(), rep.clone()], 0);
            maps[0] = rt.call_values(reference[0], vec![Value::Obj(maps[0].clone()), Value::Obj(key.clone()), Value::Obj(node.clone())]).unwrap();
            maps[1] = call_prim_obj(rt, reference[0], insert::<Native>().typed(), vec![Value::Obj(maps[1].clone()), Value::Obj(key.clone()), Value::Obj(node)]);
            if i % 9 == 0 {
                versions.push(maps.clone());
            }
        }
        versions.push(maps);
        for [expected, actual] in versions {
            let actual_map: Ref<'_, PhmNode<Expr, GrindENode>> = actual.borrow().downcast().unwrap();
            for (i, e) in exprs.iter().enumerate() {
                let lookup = rt.call_values(reference[1], vec![Value::Obj(expected.clone()), Value::Obj(e.clone())]).unwrap();
                let value = (!lookup.borrow().is_scalar()).then(|| lookup.borrow().field(0).addr());
                let e_typed: Ref<'_, Expr> = e.borrow().downcast().unwrap();
                assert_eq!(entry::<GrindENode>(actual_map, e_typed).map(Ref::addr), value);
                let hash = rt.call_values_scalar(reference[2], vec![Value::Obj(expected.clone()), Value::Obj(e.clone())]).unwrap();
                assert_eq!(call_prim_scalar(rt, reference[2], hash_root::<Native>().typed(), vec![Value::Obj(actual.clone()), Value::Obj(e.clone())]), hash);
                for other in [e, &exprs[(i + 1) % exprs.len()], &exprs[63]] {
                    let same = rt.call_values_scalar(reference[3], vec![Value::Obj(expected.clone()), Value::Obj(e.clone()), Value::Obj(other.clone())]).unwrap();
                    assert_eq!(call_prim_scalar(rt, reference[3], same_root::<Native>().typed(), vec![Value::Obj(actual.clone()), Value::Obj(e.clone()), Value::Obj(other.clone())]), same);
                }
            }
        }
    }).unwrap().join().unwrap();
}
