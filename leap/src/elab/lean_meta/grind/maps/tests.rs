#![forbid(unsafe_code)]
use super::*;
use super::super::super::test_util::{call_prim_obj, call_prim_scalar, empty_phm, force_ir, same_obj};
use lean_rt::typed::Value;

#[test]
#[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
fn imported_theorem_arrays_match_lean_with_shadowing_erasure_and_shared_states() {
    std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
        type Native = crate::meta::Meta;
        super::super::super::set_imports(&["Lean".into()]);
        let mut layer = super::super::super::Meta::<Native>::load().expect("meta image");
        let rt = &mut layer.rt;
        let retrieve_fn = super::super::super::fun(rt, "Lean.Meta.Grind.TheoremsArray.retrieve?");
        let erased_fn = super::super::super::fun(rt, "Lean.Meta.Grind.TheoremsArray.isErased");
        let erased_boxed_fn = super::super::super::fun(rt, "Lean.Meta.Grind.TheoremsArray.isErased._boxed");
        for name in ["retrieve?", "isErased"] {
            for suffix in ["", "._redArg"] {
                let f = super::super::super::fun(rt, &format!("Lean.Meta.Grind.TheoremsArray.{name}{suffix}"));
                force_ir(rt, f);
            }
        }
        let names: Vec<Obj<Name>> = (0..64).map(|i| Obj::<Name>::of_str(&format!("symbols.k{i}"))).collect();
        let origins: Vec<Obj<GrindOrigin>> = names.iter().enumerate().map(|(i, name)| {
            let tag = (i % 4) as u8;
            let o = if tag == 2 {
                Obj::ctor(tag, [name.clone().erase(), Obj::scalar(0)], 0)
            } else {
                Obj::ctor(tag, [name.clone().erase()], 0)
            };
            o.downcast().unwrap()
        }).collect();
        let states: Vec<Obj> = (0..5).map(|branch| {
            let mut smap: Obj<lean_rt::views::PhmNode<Name, Any>> = empty_phm().downcast().unwrap();
            let mut erased: Obj<lean_rt::views::PhmNode<GrindOrigin, Any>> = empty_phm().downcast().unwrap();
            for (i, name) in names.iter().enumerate().take(48) {
                if i % 3 == branch % 3 { continue; }
                let list = Obj::list([i, i + 64 * branch].into_iter().map(Obj::scalar));
                let h = Names.hash(name.borrow()).unwrap();
                smap = phm::phm_insert::<Name, Any, _>(&mut Names, smap, h, 1, name.clone(), list).unwrap();
                if i % 5 == branch {
                    let origin = &origins[i];
                    let oh = Origins.hash(origin.borrow()).unwrap();
                    erased = phm::phm_insert::<GrindOrigin, Any, _>(&mut Origins, erased, oh, 1, origin.clone(), Obj::scalar(0)).unwrap();
                }
            }
            Obj::ctor(0, [smap.erase(), empty_phm(), erased.erase(), empty_phm()], 0)
        }).collect();
        let states = Obj::array(states.into_iter());
        for (i, name) in names.iter().enumerate() {
            let mk_retrieve = |st: Obj| vec![Value::Obj(Obj::scalar(0)), Value::Obj(st), Value::Obj(name.clone().erase())];
            let expected = rt.call_values(retrieve_fn, mk_retrieve(states.clone())).unwrap();
            let actual = call_prim_obj(rt, retrieve_fn, retrieve::<Native>().typed(), mk_retrieve(states.clone()));
            assert!(same_obj(expected.borrow(), actual.borrow()), "retrieval {i}");
            if !actual.borrow().is_scalar() {
                let updated = actual.borrow().field(0).field(1).to_owned();
                let again = call_prim_obj(rt, retrieve_fn, retrieve::<Native>().typed(), mk_retrieve(updated));
                assert!(again.borrow().same(Ref::scalar(0)));
            }
            let mk_erased = || vec![Value::Obj(Obj::scalar(0)), Value::Obj(states.clone()), Value::Obj(origins[i].clone().erase())];
            let expected = rt.call_values_scalar(erased_fn, mk_erased()).unwrap();
            assert_eq!(call_prim_scalar(rt, erased_fn, is_erased::<Native>().typed(), mk_erased()), expected, "erasure {i}");
            let boxed = call_prim_obj(rt, erased_boxed_fn, is_erased_boxed::<Native>().typed(), mk_erased());
            assert!(boxed.borrow().same(Ref::scalar(expected as usize)));
        }
    }).unwrap().join().unwrap();
}

#[test]
#[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
fn origin_maps_preserve_lean_shape_replacement_and_shared_branches() {
    std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
        type Native = crate::meta::Meta;
        super::super::super::set_imports(&["Lean".into()]);
        let mut layer = super::super::super::Meta::<Native>::load().expect("meta image");
        let rt = &mut layer.rt;
        let fs = [
            (<lean_rt::overrides::GrindOriginInsertAddEntry as lean_rt::typed::Signature>::NAME, insert_add_entry::<Native>().typed()),
            (<lean_rt::overrides::GrindOriginInsertActivate as lean_rt::typed::Signature>::NAME, insert_activate::<Native>().typed()),
        ].map(|(name, native)| {
            let f = super::super::super::fun(rt, name);
            force_ir(rt, f);
            (f, native)
        });
        for (f, native) in fs {
            let (mut expected, mut actual) = (empty_phm(), empty_phm());
            let mut saved: Vec<(Obj, Obj)> = Vec::new();
            for i in 0..640 {
                let kind = (i % 4) as u8;
                let name = Obj::<Name>::of_str(&format!("origin.key{}", (i * 23) % 193)).erase();
                let key = if kind == 2 { Obj::ctor(kind, [name, Obj::scalar(0)], 0) } else { Obj::ctor(kind, [name], 0) };
                let key_typed: Ref<'_, GrindOrigin> = key.borrow().downcast().unwrap();
                let hash = Origins.hash(key_typed).unwrap();
                expected = rt.call_ir_values(f, vec![Value::Obj(expected), Value::Scalar(hash), Value::Scalar(1), Value::Obj(key.clone()), Value::Obj(Obj::scalar(i))]).unwrap();
                actual = call_prim_obj(rt, f, native, vec![Value::Obj(actual), Value::Scalar(hash), Value::Scalar(1), Value::Obj(key), Value::Obj(Obj::scalar(i))]);
                assert!(same_obj(expected.borrow(), actual.borrow()), "insertion {i}");
                if i % 19 == 0 { saved.push((expected.clone(), actual.clone())); }
                for (e, a) in &saved { assert!(same_obj(e.borrow(), a.borrow())); }
            }
        }
    }).unwrap().join().unwrap();
}

#[test]
#[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
fn theorem_indexes_match_lean_with_erased_origins_reactivation_and_shared_branches() {
    std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
        type Native = crate::meta::Meta;
        super::super::super::set_imports(&["Lean".into()]);
        let mut layer = super::super::super::Meta::<Native>::load().expect("meta image");
        let rt = &mut layer.rt;
        let origin = |i: usize| -> Obj<GrindOrigin> {
            let kind = (i % 4) as u8;
            let name = Obj::<Name>::of_str(&format!("theorem.key{}", i % 193)).erase();
            let o = if kind == 2 { Obj::ctor(kind, [name, Obj::scalar(0)], 0) } else { Obj::ctor(kind, [name], 0) };
            o.downcast().unwrap()
        };
        for (name, native) in [
            (<lean_rt::overrides::GrindTheoremsInsertAddEntry as lean_rt::typed::Signature>::NAME, theorem_insert_add_entry::<Native>().typed()),
            (<lean_rt::overrides::GrindTheoremsInsertActivate as lean_rt::typed::Signature>::NAME, theorem_insert_activate::<Native>().typed()),
        ] {
            let f = super::super::super::fun(rt, name);
            assert_eq!(rt.arity(f), Some(2));
            force_ir(rt, f);
            let mut erased: Obj<lean_rt::views::PhmNode<GrindOrigin, Any>> = empty_phm().downcast().unwrap();
            for i in 0..193 {
                let k = origin(i);
                let h = Origins.hash(k.borrow()).unwrap();
                erased = phm::phm_insert::<GrindOrigin, Any, _>(&mut Origins, erased, h, 1, k, Obj::scalar(0)).unwrap();
            }
            let initial = Obj::ctor(0, [empty_phm(), empty_phm(), erased.erase(), empty_phm()], 0);
            let (mut expected, mut actual) = (initial.clone(), initial);
            let mut saved: Vec<(Obj, Obj)> = Vec::new();
            for i in 0..386 {
                let head = Obj::ctor(2, [Obj::<Name>::of_str(&format!("symbol.key{}", i % 37)).erase()], 0);
                let symbols = Obj::list(std::iter::once(head));
                let mut thm = Obj::ctor(0, [
                    Obj::array(std::iter::empty()), Obj::scalar(0), Obj::scalar(0), Obj::scalar(0),
                    symbols, origin(i).erase(), Obj::scalar(0), Obj::scalar(0),
                ], 1);
                thm.set_scalar_field::<u8>(8, 0, 0);
                expected = rt.call_values(f, vec![Value::Obj(expected), Value::Obj(thm.clone())]).unwrap();
                actual = call_prim_obj(rt, f, native, vec![Value::Obj(actual), Value::Obj(thm)]);
                assert!(same_obj(expected.borrow(), actual.borrow()), "{name}, insertion {i}");
                if i % 23 == 0 { saved.push((expected.clone(), actual.clone())); }
                for (a, b) in &saved { assert!(same_obj(a.borrow(), b.borrow())); }
            }
        }
    }).unwrap().join().unwrap();
}
