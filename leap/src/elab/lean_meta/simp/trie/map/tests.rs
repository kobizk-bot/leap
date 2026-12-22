#![forbid(unsafe_code)]
use crate::elab::lean_meta::lend::Lend as _;
use super::*;
use super::super::super::super::test_util::{call_prim_obj, empty_phm, force_ir, named_with_hash, same_obj};
use lean_rt::obj::*;
use lean_rt::typed::Value;

fn same(a: Ref<'_>, b: Ref<'_>) {
    assert_eq!(a.tag(), b.tag());
    if a.tag() == 1 {
        let (ak, bk, av, bv) = (a.field(0), b.field(0), a.field(1), b.field(1));
        assert_eq!(ak.array_size(), bk.array_size());
        for j in 0..ak.array_size() {
            assert!(ak.array_get(j).same(bk.array_get(j)));
            super::super::tests::same(av.array_get(j), bv.array_get(j));
        }
    } else {
        let (a, b) = (a.field(0), b.field(0));
        assert_eq!(a.array_size(), b.array_size());
        for j in 0..a.array_size() {
            let (a, b) = (a.array_get(j), b.array_get(j));
            if a.is_scalar() || b.is_scalar() {
                assert!(a.same(b));
                continue;
            }
            assert_eq!(a.tag(), b.tag());
            if a.tag() == 1 {
                same(a.field(0), b.field(0));
            } else {
                assert!(a.field(0).same(b.field(0)));
                super::super::tests::same(a.field(1), b.field(1));
            }
        }
    }
}

#[test]
#[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
fn instance_insertion_matches_lean_with_erasure_collisions_and_saved_versions() {
    std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
        type Native = crate::meta::Meta;
        super::super::super::super::set_imports(&["Lean".into()]);
        let mut layer = super::super::super::super::Meta::<Native>::load().expect("meta image");
        let mut elab = crate::elab::Elab::new(Native::new(crate::env::Store::empty(), crate::env::Env::new(Vec::new()), crate::info::Info::default()));
        layer.rt.with_test_elab(&mut elab, |rt| {
            let f = rt.find_str("Lean.Meta.addInstanceEntry").unwrap();
            force_ir(rt, f);
            let imported = rt.find_str("Lean.Meta.addImportedInstanceEntry").unwrap();
            force_ir(rt, imported);
            let init = rt.find_str("Lean.Meta.instInhabitedInstances").unwrap();
            let erase_fn = rt.find_str("Lean.Meta.Instances.eraseCore").unwrap();

            let mut expected = rt.call_objs(init, Vec::new()).unwrap();
            let mut actual = expected.clone();
            let names: Vec<Obj> = (0..80)
                .map(|j| named_with_hash(&format!("InstanceTest.n{j}"), (j < 30).then_some(42)))
                .collect();
            let keys: Vec<Obj> = (0..35)
                .map(|j| {
                    let class = named_with_hash(&format!("InstanceTest.C{}", j % 9), Some(42));
                    let root = Obj::<lean::DiscrKey>::const_(class.downcast().unwrap(), Obj::small(1));
                    Obj::array([root.erase(), super::super::tests::test_key(j)].into_iter())
                })
                .collect();
            let mut saved = Vec::new();
            for j in 0..500 {
                let name = &names[(j / 2) % names.len()];
                if j % 7 == 0 {
                    expected = rt.call_objs(erase_fn, vec![expected, name.clone()]).unwrap();
                    actual = rt.call_objs(erase_fn, vec![actual, name.clone()]).unwrap();
                }
                let global = if j % 3 == 0 { Obj::scalar(0) } else { Obj::ctor(1, [name.clone()], 0) };
                let value = Obj::ctor(4, [names[j % names.len()].clone(), Obj::scalar(0)], 8);
                // One non-constant root exercises keyClass's panic path and its change log.
                let path = if j == 499 { Obj::array([Obj::scalar(0)].into_iter()) } else { keys[j % keys.len()].clone() };
                let mut entry = Obj::ctor(
                    0,
                    [path, value, Obj::scalar(j), global, Obj::array([Obj::scalar(j % 2)].into_iter())],
                    1,
                );
                entry.set_scalar_field::<u8>(5, 0, (j % 3) as u8);
                expected = rt.call_objs(f, vec![expected, entry.clone()]).unwrap();
                actual = call_prim_obj(rt, f, add_instance::<Native>().typed(), vec![Value::Obj(actual), Value::Obj(entry)]);
                assert!(same_obj(expected.borrow(), actual.borrow()), "insertion {j}");
                if j % 53 == 0 {
                    saved.push((expected.clone(), actual.clone()));
                }
                for (a, b) in &saved {
                    assert!(same_obj(a.borrow(), b.borrow()));
                }
            }
            drop((saved, expected, actual, names, keys));
        });
    }).unwrap().join().unwrap();
}

#[test]
#[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
fn simp_entry_unfold_maps_match_lean_with_collisions_and_saved_versions() {
    std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
        type Native = crate::meta::Meta;
        super::super::super::super::set_imports(&["Lean".into()]);
        let mut layer = super::super::super::super::Meta::<Native>::load().expect("meta image");
        let rt = &mut layer.rt;
        let f = rt.find_str("Lean.Meta.SimpTheorems.addSimpEntry").unwrap();
        force_ir(rt, f);
        let default = rt.find_str("Lean.Meta.instInhabitedSimpTheorems").unwrap();

        let mut expected = rt.call_objs(default, Vec::new()).unwrap();
        let mut actual = expected.clone();
        let names: Vec<Obj> = (0..48)
            .map(|i| named_with_hash(&format!("SimpEntryTest.n{i}"), (i < 16).then_some(42)))
            .collect();
        let mut saved = Vec::new();
        for i in 0..200 {
            if i % 13 == 0 {
                saved.push((expected.clone(), actual.clone()));
            }
            let kind = 1 + (i / 3) % 2;
            let name = names[i % names.len()].clone();
            let entry = if kind == 2 {
                let eqn = names[(i + 7) % names.len()].clone();
                Obj::ctor(2, [name, Obj::array([eqn].into_iter())], 0)
            } else {
                Obj::ctor(1, [name], 0)
            };
            expected = rt.call_objs(f, vec![expected, entry.clone()]).unwrap();
            actual = call_prim_obj(rt, f, add_entry::<Native>().typed(), vec![Value::Obj(actual), Value::Obj(entry)]);
            assert!(same_obj(actual.borrow(), expected.borrow()));
            for (a, e) in &saved {
                assert!(same_obj(a.borrow(), e.borrow()));
            }
        }
        drop((actual, expected, saved, names));
    }).unwrap().join().unwrap();
}

#[test]
#[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
fn simproc_insertion_equals_lean_with_erasure_collisions_and_shared_versions() {
    std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
        type Native = crate::meta::Meta;
        super::super::super::super::set_imports(&["Lean".into()]);
        let mut layer = super::super::super::super::Meta::<Native>::load().expect("meta image");
        let rt = &mut layer.rt;
        let f = rt.find_str("Lean.Meta.Simp.Simprocs.addCore").unwrap();
        force_ir(rt, f);
        let init = rt.find_str("Lean.Meta.Simp.instInhabitedSimprocs").unwrap();
        let erase_fn = rt.find_str("Lean.Meta.Simp.Simprocs.erase").unwrap();

        let mut expected = rt.call_objs(init, Vec::new()).unwrap();
        let mut actual = expected.clone();
        let names: Vec<Obj> = (0..80)
            .map(|j| named_with_hash(&format!("SimprocTest.n{j}"), (j < 30).then_some(42)))
            .collect();
        let keys: Vec<Obj> = (0..35)
            .map(|j| Obj::array([super::super::tests::test_key(j), Obj::scalar(j % 2)].into_iter()))
            .collect();
        let mut versions = Vec::new();
        for j in 0..500 {
            let name = &names[j % names.len()];
            if j % 7 == 0 {
                expected = rt.call_objs(erase_fn, vec![expected, name.clone()]).unwrap();
                actual = rt.call_objs(erase_fn, vec![actual, name.clone()]).unwrap();
            }
            let ks = &keys[j % keys.len()];
            let proc = Obj::ctor((j % 2) as u8, [Obj::closure_of((j % 5) as u32, 2, Vec::new())], 0);
            let mk_args = |s: Obj| {
                vec![
                    Value::Obj(s),
                    Value::Obj(ks.clone()),
                    Value::Obj(name.clone()),
                    Value::Scalar((j % 2) as u64),
                    Value::Obj(proc.clone()),
                ]
            };
            expected = rt.call_values(f, mk_args(expected)).unwrap();
            actual = call_prim_obj(rt, f, add_simproc::<Native>().typed(), mk_args(actual));
            assert!(same_obj(expected.borrow(), actual.borrow()));
            if j % 53 == 0 {
                versions.push((expected.clone(), actual.clone()));
            }
        }
        for (a, b) in &versions {
            assert!(same_obj(a.borrow(), b.borrow()));
        }
        drop((versions, keys, names, expected, actual));
    }).unwrap().join().unwrap();
}

#[test]
#[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
fn simp_theorem_insertion_equals_lean_including_converse_erasure() {
    std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
        type Native = crate::meta::Meta;
        super::super::super::super::set_imports(&["Lean".into()]);
        let mut layer = super::super::super::super::Meta::<Native>::load().expect("meta image");
        let mut elab = crate::elab::Elab::new(Native::new(crate::env::Store::empty(), crate::env::Env::new(Vec::new()), crate::info::Info::default()));
        layer.rt.with_test_elab(&mut elab, |rt| {
            let f = rt.find_str("Lean.Meta.SimpTheorems.addSimpTheorem").unwrap();
            force_ir(rt, f);
            let add_entry_fn = rt.find_str("Lean.Meta.SimpTheorems.addSimpEntry").unwrap();
            let default = rt.find_str("Lean.Meta.instInhabitedSimpTheorems").unwrap();
            let hash = rt.find_str("Lean.Meta.DiscrTree.Key.hash").unwrap();

            let mut a = rt.call_objs(default, Vec::new()).unwrap();
            let mut b = a.clone();
            let mut versions = Vec::new();
            let names: Vec<Obj> = (0..80)
                .map(|j| named_with_hash(&format!("TheoremTest.n{j}"), (j < 15).then_some(42)))
                .collect();
            let keys: Vec<Obj> = (0..35)
                .map(|j| Obj::array([super::super::tests::test_key(j), Obj::scalar(j % 2)].into_iter()))
                .collect();
            for (j, ks) in keys.iter().enumerate() {
                let k = ks.borrow().array_get(0);
                let got = rt.call_values_scalar(hash, vec![Value::Obj(k.to_owned())]).unwrap();
                assert_eq!(DiscrKeyKey::hash_key(k.downcast().unwrap()), got, "key {j}");
            }
            for j in 0..500 {
                let kind = (j / 80) % 4;
                let name = names[(j / 2) % 80].clone();
                let mut origin = if kind == 2 {
                    Obj::ctor(2, [name, Obj::scalar(0)], 0)
                } else {
                    Obj::ctor(kind as u8, [name], if kind == 0 { 2 } else { 0 })
                };
                if kind == 0 {
                    origin.set_scalar_field::<u8>(1, 0, (j / 2 % 2) as u8);
                    origin.set_scalar_field::<u8>(1, 1, (j % 2) as u8);
                }
                let proof = Obj::ctor(4, [Obj::<lean::Name>::of_str(&format!("TheoremTest.proof{}", j % 3)).erase(), Obj::scalar(0)], 8);
                let mut theorem = Obj::ctor(
                    0,
                    [keys[j % keys.len()].clone(), Obj::array(std::iter::empty()), proof, Obj::scalar(j), origin],
                    6,
                );
                theorem.set_scalar_field::<u8>(5, 0, (j % 2) as u8);
                a = rt.call_objs(f, vec![a, theorem.clone()]).unwrap();
                let entry = Obj::ctor(0, [theorem], 0);
                b = call_prim_obj(rt, add_entry_fn, add_entry::<Native>().typed(), vec![Value::Obj(b), Value::Obj(entry)]);
                assert!(same_obj(a.borrow(), b.borrow()));
                let left = a.borrow().downcast::<lean::MetaSimpTheorems>().unwrap();
                let right = b.borrow().downcast::<lean::MetaSimpTheorems>().unwrap();
                for (ma, mb) in [
                    (left.lemma_names().added(), right.lemma_names().added()),
                    (left.lemma_names().removed(), right.lemma_names().removed()),
                    (left.erased(), right.erased()),
                ] {
                    let (mut av, mut bv) = (Vec::new(), Vec::new());
                    phm::phm_all(ma, &mut av);
                    phm::phm_all(mb, &mut bv);
                    assert_eq!(av.len(), bv.len());
                    for ((a, _), (b, _)) in av.into_iter().zip(bv) {
                        assert_eq!(a.tag(), b.tag());
                        if let (SimpOriginView::Decl(a), SimpOriginView::Decl(b)) = (a.view(), b.view()) {
                            assert_eq!((a.post(), a.inv()), (b.post(), b.inv()));
                        }
                    }
                }
                if j % 57 == 0 {
                    versions.push((a.clone(), b.clone()));
                }
            }
            for (a, b) in &versions {
                assert!(same_obj(a.borrow(), b.borrow()));
            }
            drop((versions, keys, names, a, b));
        });
    }).unwrap().join().unwrap();
}

#[test]
#[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
fn trie_root_alter_equals_lean_with_collisions_replacement_and_shared_versions() {
    std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
        type Native = crate::meta::Meta;
        super::super::super::super::set_imports(&["Lean".into()]);
        let mut layer = super::super::super::super::Meta::<Native>::load().expect("meta image");
        let mut e = crate::elab::Elab::new(Native::new(crate::env::Store::empty(), crate::env::Env::new(Vec::new()), crate::info::Info::default()));
        layer.rt.with_test_elab(&mut e, |rt| {
            for (simproc, instance) in [(false, false), (true, false), (false, true)] {
                let alter_name = if instance {
                    <lean_rt::overrides::DiscrTreeAlterInstance as lean_rt::typed::Signature>::NAME
                } else if simproc {
                    <lean_rt::overrides::DiscrTreeAlterSimproc as lean_rt::typed::Signature>::NAME
                } else {
                    <lean_rt::overrides::DiscrTreeAlterSimpTheorem as lean_rt::typed::Signature>::NAME
                };
                let insert_name = if instance {
                    <lean_rt::overrides::DiscrTreeInsertAuxInstance as lean_rt::typed::Signature>::NAME
                } else if simproc {
                    <lean_rt::overrides::DiscrTreeInsertAuxSimproc as lean_rt::typed::Signature>::NAME
                } else {
                    <lean_rt::overrides::DiscrTreeInsertAuxSimpTheorem as lean_rt::typed::Signature>::NAME
                };
                let insert = rt.fns.iter().position(|f| f.name().to_string() == insert_name).unwrap() as u32;
                force_ir(rt, insert);
                let f = rt.fns.iter().position(|f| f.name().to_string() == alter_name).unwrap() as u32;
                force_ir(rt, f);
                let hash = rt.find_str("Lean.Meta.DiscrTree.Key.hash").unwrap();

                let mut keys = Vec::new();
                for j in 0..350 {
                    // Exact full-hash collisions exercise maxDepth, as well as ordinary root collisions.
                    let name = named_with_hash(&format!("MapTest.n{j}"), (j < 30).then_some(42));
                    let key = Obj::ctor(4, [name, Obj::scalar(0)], 0);
                    keys.push(Obj::array([key, Obj::scalar(j % 2)].into_iter()));
                }
                for j in 0..35 {
                    keys.push(Obj::array([super::super::tests::test_key(j), Obj::scalar(0)].into_iter()));
                }
                let mut a = empty_phm();
                let mut b = empty_phm();
                let mut versions = Vec::new();
                for j in 0..1500 {
                    let ks = &keys[j % keys.len()];
                    let k = ks.borrow().array_get(0).to_owned();
                    let h = rt.call_values_scalar(hash, vec![Value::Obj(k.clone())]).unwrap();
                    let v = if instance {
                        let proof = Obj::ctor(4, [Obj::<lean::Name>::of_str(&format!("MapTest.p{}", j % 3)).erase(), Obj::scalar(0)], 8);
                        let mut value = Obj::ctor(0, [ks.clone(), proof, Obj::scalar(j), Obj::scalar(0), Obj::array(std::iter::empty())], 1);
                        value.set_scalar_field::<u8>(5, 0, (j % 3) as u8);
                        value
                    } else if simproc {
                        let mut entry = Obj::ctor(
                            0,
                            [Obj::<lean::Name>::of_str(&format!("MapTest.proc{}", j % 3)).erase(), ks.clone()],
                            1,
                        );
                        entry.set_scalar_field::<u8>(2, 0, (j % 2) as u8);
                        Obj::ctor(0, [entry, Obj::scalar(j)], 0)
                    } else {
                        let proof = Obj::ctor(4, [Obj::<lean::Name>::of_str(&format!("MapTest.p{}", j % 3)).erase(), Obj::scalar(0)], 8);
                        Obj::ctor(0, [Obj::scalar(0), Obj::scalar(0), proof, Obj::scalar(j), Obj::scalar(0)], 6)
                    };
                    let mk_args = |m: Obj, v: Obj| {
                        vec![
                            Value::Obj(ks.clone()),
                            Value::Obj(v),
                            Value::Obj(m),
                            Value::Scalar(h),
                            Value::Scalar(1),
                            Value::Obj(k.clone()),
                        ]
                    };
                    a = rt.call_values(f, mk_args(a, v.clone())).unwrap();
                    let native = if instance {
                        alter_instance::<Native>().typed()
                    } else if simproc {
                        alter_simproc::<Native>().typed()
                    } else {
                        alter_theorem::<Native>().typed()
                    };
                    b = call_prim_obj(rt, f, native, mk_args(b, v));
                    same(a.borrow(), b.borrow());
                    if j % 71 == 0 {
                        versions.push((a.clone(), b.clone()));
                    }
                }
                for (a, b) in &versions {
                    same(a.borrow(), b.borrow());
                }
                drop((versions, a, b, keys));
            }
        });
    }).unwrap().join().unwrap();
}

#[test]
fn name_in_phm_matches_inserted_and_missing_names() {
    let mut map: Obj<lean::PersistentHashMap<lean::Name, Any>> = empty();
    let a = Obj::<lean::Name>::of_str("SimpMembershipTest.a");
    let b = Obj::<lean::Name>::of_str("SimpMembershipTest.b");
    let c = Obj::<lean::Name>::of_str("SimpMembershipTest.c");
    assert!(!name_in_phm(map.borrow(), a.borrow()));
    map = phm::phm_insert(&mut NameKey, map, a.borrow().hash(), 1, a.clone(), Obj::scalar(0))
        .unwrap_or_else(|never| match never {});
    map = phm::phm_insert(&mut NameKey, map, b.borrow().hash(), 1, b.clone(), Obj::scalar(0))
        .unwrap_or_else(|never| match never {});
    assert!(name_in_phm(map.borrow(), a.borrow()));
    assert!(name_in_phm(map.borrow(), b.borrow()));
    assert!(!name_in_phm(map.borrow(), c.borrow()));
}

#[test]
#[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
fn simp_membership_overrides_match_lean_ir() {
    std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
        type Native = crate::meta::Meta;
        super::super::super::super::set_imports(&["Lean".into()]);
        let mut layer = super::super::super::super::Meta::<Native>::load().expect("meta image");
        let mut elab = crate::elab::Elab::new(Native::new(
            crate::env::Store::empty(),
            crate::env::Env::new(Vec::new()),
            crate::info::Info::default(),
        ));
        layer.rt.with_test_elab(&mut elab, |rt| {
            let init = rt.find_str("Lean.Meta.instInhabitedSimpTheorems").unwrap();
            let add_unfold = rt.find_str("Lean.Meta.SimpTheorems.addDeclToUnfoldCore").unwrap();
            let insert_lemma = rt.find_str("Lean.Meta.SimpLemmaNames.insert").unwrap();
            let erase_lemma = rt.find_str("Lean.Meta.SimpLemmaNames.erase").unwrap();
            let is_lemma_fn = rt.typed_fn::<(Ref<'static, lean::MetaSimpTheorems>, Ref<'static, lean::SimpOrigin>), bool>(
                rt.find_str("Lean.Meta.SimpTheorems.isLemma").unwrap(),
            );
            let contains_fn = rt.typed_fn::<(Ref<'static, lean::SimpLemmaNames>, Ref<'static, lean::SimpOrigin>), bool>(
                rt.find_str("Lean.Meta.SimpLemmaNames.contains").unwrap(),
            );
            let is_unfold_fn = rt.typed_fn::<(Ref<'static, lean::MetaSimpTheorems>, Ref<'static, lean::Name>), bool>(
                rt.find_str("Lean.Meta.SimpTheorems.isDeclToUnfold").unwrap(),
            );
            let is_let_unfold_fn = rt.typed_fn::<(Ref<'static, lean::MetaSimpTheorems>, Ref<'static, lean::Name>), bool>(
                rt.find_str("Lean.Meta.SimpTheorems.isLetDeclToUnfold").unwrap(),
            );
            let mut thms = rt.call_objs(init, Vec::new()).unwrap();
            let n1 = Obj::<lean::Name>::of_str("SimpMem.n1");
            let n2 = Obj::<lean::Name>::of_str("SimpMem.n2");
            let n3 = Obj::<lean::Name>::of_str("SimpMem.n3");
            let n4 = Obj::<lean::Name>::of_str("SimpMem.n4");
            thms = rt.call_objs(add_unfold, vec![thms, n1.clone().erase()]).unwrap();
            thms = rt.call_objs(add_unfold, vec![thms, n3.clone().erase()]).unwrap();
            // Build a DeclKeyedMap with entries in `added`, `removed`, and `imported.foreign`.
            let o1_fwd = Obj::<lean::SimpOrigin>::decl(n1.clone(), 1, 0);
            let o1_inv = Obj::<lean::SimpOrigin>::decl(n1.clone(), 1, 1);
            let o2_fwd = Obj::<lean::SimpOrigin>::decl(n2.clone(), 1, 0);
            let o3_fvar = Obj::<lean::SimpOrigin>::fvar(n3.clone());
            let o3_other = Obj::<lean::SimpOrigin>::other(n3.clone());
            let o4_miss = Obj::<lean::SimpOrigin>::decl(n4.clone(), 1, 0);
            let mut ln = thms.borrow().field(2).to_owned();
            // Put o2_fwd and o3_other into imported.foreign directly, then remove o2_fwd via erase.
            let imp = ln.borrow().field(0).to_owned();
            let mut foreign = imp.borrow().field(3).downcast::<lean::PersistentHashMap<lean::SimpOrigin, Any>>().unwrap().to_owned();
            for o in [&o2_fwd, &o3_other] {
                let h = OriginKey::hash_key(o.borrow());
                foreign = phm::phm_insert(&mut OriginKey, foreign, h, 1, o.clone(), Obj::scalar(0))
                    .unwrap_or_else(|never| match never {});
            }
            let imp2 = Obj::ctor(0, [imp.borrow().field(0).to_owned(), imp.borrow().field(1).to_owned(), imp.borrow().field(2).to_owned(), foreign.erase()], 0);
            ln = Obj::ctor(0, [imp2, ln.borrow().field(1).to_owned(), ln.borrow().field(2).to_owned()], 0);
            ln = rt.call_objs(insert_lemma, vec![ln, o1_fwd.clone().erase()]).unwrap();
            ln = rt.call_objs(erase_lemma, vec![ln, o2_fwd.clone().erase()]).unwrap();
            let thms_typed = Obj::ctor(0, [
                thms.borrow().field(0).to_owned(),
                thms.borrow().field(1).to_owned(),
                ln.clone(),
                thms.borrow().field(3).to_owned(),
                thms.borrow().field(4).to_owned(),
                thms.borrow().field(5).to_owned(),
            ], 0).downcast::<lean::MetaSimpTheorems>().unwrap();
            let ln_typed = ln.downcast::<lean::SimpLemmaNames>().unwrap();
            for o in [&o1_fwd, &o1_inv, &o2_fwd, &o3_fvar, &o3_other, &o4_miss] {
                let exp_c = rt.call_fn_ir(contains_fn, (ln_typed.borrow(), o.borrow())).unwrap();
                let act_c = rt.call_fn(contains_fn, (ln_typed.borrow(), o.borrow())).unwrap();
                assert_eq!(act_c, exp_c, "SimpLemmaNames.contains mismatch");
                let exp_l = rt.call_fn_ir(is_lemma_fn, (thms_typed.borrow(), o.borrow())).unwrap();
                let act_l = rt.call_fn(is_lemma_fn, (thms_typed.borrow(), o.borrow())).unwrap();
                assert_eq!(act_l, exp_l, "SimpTheorems.isLemma mismatch");
            }
            for n in [&n1, &n2, &n3, &n4] {
                let exp_u = rt.call_fn_ir(is_unfold_fn, (thms_typed.borrow(), n.borrow())).unwrap();
                let act_u = rt.call_fn(is_unfold_fn, (thms_typed.borrow(), n.borrow())).unwrap();
                assert_eq!(act_u, exp_u, "isDeclToUnfold mismatch");
                let exp_lu = rt.call_fn_ir(is_let_unfold_fn, (thms_typed.borrow(), n.borrow())).unwrap();
                let act_lu = rt.call_fn(is_let_unfold_fn, (thms_typed.borrow(), n.borrow())).unwrap();
                assert_eq!(act_lu, exp_lu, "isLetDeclToUnfold mismatch");
            }
        });
    }).unwrap().join().unwrap();
}
