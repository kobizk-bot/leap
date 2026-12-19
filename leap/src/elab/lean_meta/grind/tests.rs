#![forbid(unsafe_code)]
use super::*;
use super::super::env::State;
use super::super::test_util::{call_prim_obj, call_prim_scalar, force_ir, same_obj};
use crate::elab::lean_meta::lend::Lend as _;
use lean_rt::typed::Value;
use lean_rt::view::StRef;
use lean_rt::views as lean;

#[test]
#[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
fn annotation_predicates_match_lean_on_exact_partial_and_metadata_spines() {
    std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
        type Native = crate::meta::Meta;
        super::super::set_imports(&["Lean".into()]);
        let mut layer = super::super::Meta::<Native>::load().expect("meta image");
        let rt = &mut layer.rt;
        let names = ["isSimpMatchDiscrsOnly", "isPreMatchCond", "isMatchCond"];
        let callbacks: [[lean_rt::typed::Typed<H<Native>>; 2]; 3] = [
            [simp_match_discrs_only::<Native>().typed(), simp_match_discrs_only_boxed::<Native>().typed()],
            [pre_match_cond::<Native>().typed(), pre_match_cond_boxed::<Native>().typed()],
            [match_cond::<Native>().typed(), match_cond_boxed::<Native>().typed()],
        ];
        let functions = names.map(|name| ["", "._boxed"].map(|suffix|
            super::super::fun(rt, &format!("Lean.Meta.Grind.{name}{suffix}"))));
        let argument = rt.call_values(rt.host.hs.expr_ctor[0], vec![Value::Obj(Obj::scalar(0))]).unwrap();
        for name in ["Lean.Grind.simpMatchDiscrsOnly", "Lean.Grind.PreMatchCond", "Lean.Grind.MatchCond",
            "Other.Grind.PreMatchCond", "Lean.Other.MatchCond", "Lean.Grind.PreMatchCond.child"] {
            let name = Obj::<lean::Name>::of_str(name).erase();
            let mut nodes = vec![rt.call_values(rt.host.hs.expr_ctor[4], vec![Value::Obj(name), Value::Obj(Obj::scalar(0))]).unwrap()];
            for _ in 0..5 {
                let head = nodes.last().unwrap().clone();
                nodes.push(rt.call_values(rt.host.hs.expr_ctor[5], vec![Value::Obj(head), Value::Obj(argument.clone())]).unwrap());
            }
            for node in nodes {
                let metadata = rt.call_values(rt.host.hs.expr_ctor[10], vec![Value::Obj(Obj::scalar(0)), Value::Obj(node.clone())]).unwrap();
                for input in [&node, &metadata] {
                    for i in 0..3 {
                        let f = functions[i][0];
                        let expected = rt.call_ir_values_scalar(f, vec![Value::Obj(input.clone())]).unwrap();
                        assert_eq!(call_prim_scalar(rt, f, callbacks[i][0], vec![Value::Obj(input.clone())]), expected, "{}", names[i]);
                        let fb = functions[i][1];
                        let expected_b = rt.call_ir_values(fb, vec![Value::Obj(input.clone())]).unwrap();
                        let actual_b = call_prim_obj(rt, fb, callbacks[i][1], vec![Value::Obj(input.clone())]);
                        assert!(actual_b.borrow().same(expected_b.borrow()), "{}._boxed", names[i]);
                    }
                }
            }
        }
    }).unwrap().join().unwrap();
}

#[test]
#[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
fn argument_spine_matching_preserves_choices_and_reference_counts() {
    std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
        type Native = crate::meta::Meta;
        super::super::set_imports(&["Lean".into()]);
        let mut layer = super::super::Meta::<Native>::load().expect("meta image");
        let mut elab = crate::elab::Elab::new(Native::new(crate::env::Store::empty(), crate::env::Env::new(Vec::new()), crate::info::Info::default()));
        layer.rt.with_test_elab(&mut elab, |rt| {
            let f = super::super::fun(rt, "_private.Lean.Meta.Tactic.Grind.EMatch.0.Lean.Meta.Grind.EMatch.matchArgs?");
            let dontcare = Obj::<lean::Name>::of_str("[grind_dontcare]").erase();
            let dontcare = rt.call_values(rt.host.hs.expr_ctor[4], vec![Value::Obj(dontcare), Value::Obj(Obj::scalar(0))]).unwrap();
            let choice = Obj::ctor(0, [Obj::scalar(0), Obj::scalar(0), Obj::scalar(0), Obj::scalar(0)], 0);
            let mut pattern = dontcare.clone();
            let mut term = rt.call_values(rt.host.hs.expr_ctor[3], vec![Value::Obj(Obj::scalar(0))]).unwrap();
            let arity = rt.arity(f).unwrap();
            for _ in 0..64 {
                let mk_args = || {
                    let mut args: Vec<Value> = (0..arity).map(|_| Value::Obj(Obj::scalar(0))).collect();
                    args[0] = Value::Obj(choice.clone());
                    args[1] = Value::Obj(pattern.clone());
                    args[2] = Value::Obj(term.clone());
                    args
                };
                let actual = rt.call_values(f, mk_args()).unwrap();
                let expected = rt.call_ir_values(f, mk_args()).unwrap();
                assert_eq!(actual.borrow().tag(), 0);
                assert_eq!(expected.borrow().tag(), 0);
                assert!(actual.borrow().field(0).field(0).same(choice.borrow()));
                assert!(expected.borrow().field(0).field(0).same(choice.borrow()));
                drop((actual, expected));
                assert_eq!(choice.borrow().ref_count(), 1);
                pattern = rt.call_values(rt.host.hs.expr_ctor[5], vec![Value::Obj(pattern), Value::Obj(dontcare.clone())]).unwrap();
                term = rt.call_values(rt.host.hs.expr_ctor[5], vec![Value::Obj(term), Value::Obj(dontcare.clone())]).unwrap();
            }
        });
    }).unwrap().join().unwrap();
}

#[test]
#[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
fn completed_simprocs_match_lean_and_follow_environment_inputs() {
    std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
        type Native = crate::meta::Meta;
        super::super::set_imports(&["Lean".into()]);
        let mut layer = super::super::Meta::<Native>::load().expect("meta image");
        let mut elab = crate::elab::Elab::new(Native::new(crate::env::Store::empty(), crate::env::Env::new(Vec::new()), crate::info::Info::default()));
        layer.rt.with_test_elab(&mut elab, |rt| {
            let f = super::super::fun(rt, "Lean.Meta.Grind.getSimprocs._redArg");
            let env_root = super::super::env::environment(rt, crate::name::Name::ANON).unwrap();
            let options = rt.call_objs(rt.host.fns.options_empty, Vec::new()).unwrap();
            let state: Obj<lean::CoreState> = Obj::ctor(0, [
                env_root.ref_handle().to_owned(), Obj::scalar(0), Obj::scalar(0), Obj::scalar(0),
                Obj::scalar(0), Obj::scalar(0), Obj::scalar(0), Obj::scalar(0), Obj::scalar(0),
                Obj::scalar(0),
            ], 0).downcast().unwrap();
            let core_state: Obj<StRef<lean::CoreState>> = Obj::unattached(state);
            let mut cold = Obj::ctor(0, [
                Obj::scalar(0), Obj::scalar(0), options, Obj::scalar(1000),
                Obj::scalar(0), Obj::scalar(0), Obj::scalar(0), Obj::scalar(0),
                Obj::scalar(0), Obj::scalar(0), Obj::scalar(0), Obj::scalar(0),
            ], 0);
            let mut ctx = Obj::ctor(0, [cold.clone(), Obj::scalar(0), Obj::scalar(0)], 4);
            let mk_args = |ctx: &Obj| vec![Value::Obj(ctx.clone()), Value::Obj(core_state.clone().erase()), Value::Obj(Obj::scalar(0))];
            let expected = rt.call_ir_values(f, mk_args(&ctx)).unwrap();
            assert_eq!(expected.borrow().tag(), 0);
            let first = rt.call_values(f, mk_args(&ctx)).unwrap();
            assert!(same_obj(expected.borrow(), first.borrow()));
            let repeated = rt.call_values(f, mk_args(&ctx)).unwrap();
            assert!(first.borrow().field(0).same(repeated.borrow().field(0)));
            drop(repeated);
            rt.host.hs.end_declaration();
            rt.host.exts.end_declaration();
            let repeated = rt.call_values(f, mk_args(&ctx)).unwrap();
            assert!(first.borrow().field(0).same(repeated.borrow().field(0)));
            drop(repeated);
            let mut previous = first;
            for change in 0..4 {
                match change {
                    0 => {
                        let old_opts = cold.borrow().field(2).copy_ctor();
                        cold = cold.borrow().copy_ctor();
                        cold.set(2, old_opts);
                        ctx = Obj::ctor(0, [cold.clone(), Obj::scalar(0), Obj::scalar(0)], 4);
                    }
                    1 => {
                        core_state.borrow().modify(rt, |st| {
                            let mut st = st.erase().unshared();
                            let copy = st.borrow().field(0).copy_ctor();
                            st.set(0, copy);
                            (st.downcast().unwrap(), ())
                        }).unwrap();
                    }
                    2 => {
                        let helper = super::super::fun(rt, "Lean.Meta.Simp.builtinSimprocDeclsRef");
                        let cell = rt.call_objs(helper, Vec::new()).unwrap();
                        let cell_ref = cell.borrow().as_any_ref().unwrap();
                        let copy = cell_ref.get_owned().borrow().copy_ctor();
                        drop(cell_ref.swap(rt, copy).unwrap());
                    }
                    _ => {
                        let old = rt.host.grind_simprocs.last.as_ref().unwrap().declarations.clone();
                        let copy = old.borrow().copy_ctor().persist();
                        let idx = *rt.host.exts.base.iter().find(|(_, value)| value.ref_handle().same(old.borrow())).unwrap().0;
                        rt.host.exts.base.insert(idx, State::of(copy));
                    }
                }
                let next = rt.call_values(f, mk_args(&ctx)).unwrap();
                assert!(same_obj(expected.borrow(), next.borrow()));
                if change == 1 {
                    assert!(previous.borrow().field(0).same(next.borrow().field(0)), "identical constant bindings");
                } else {
                    assert!(!previous.borrow().field(0).same(next.borrow().field(0)), "input {change}");
                }
                let repeated = rt.call_values(f, mk_args(&ctx)).unwrap();
                assert!(next.borrow().field(0).same(repeated.borrow().field(0)));
                previous = next;
            }
            // Simprocs.add takes a builtin from builtinSimprocDeclsRef before consulting the
            // environment. A constant of the same name must not affect the result or invalidate it.
            let builtin = Obj::<lean::Name>::of_str("Lean.Meta.Grind.simpEq");
            let table = rt.host.grind_simprocs.last.as_ref().unwrap();
            assert!(!table.constants.iter().any(|read| read.name.borrow().eq(builtin.borrow())));
            let name = super::super::syntax::native_name_ref(&mut rt.host, builtin.borrow());
            let ty = rt.elab().m.st.prop();
            rt.elab().m.add_const(crate::env::Const { name, lparams: vec![], ty, kind: crate::env::Kind::Axiom, unsafe_: false }, crate::modules::Exported::AsIs);
            super::super::env::added_constants(rt, &[name], core_state.borrow()).unwrap();
            let uncached = rt.call_ir_values(f, mk_args(&ctx)).unwrap();
            assert!(same_obj(expected.borrow(), uncached.borrow()));
            let next = rt.call_values(f, mk_args(&ctx)).unwrap();
            assert!(same_obj(uncached.borrow(), next.borrow()));
            assert!(previous.borrow().field(0).same(next.borrow().field(0)));
            core_state.borrow().modify(rt, |st| {
                let mut st = st.into_mut();
                st.set_env(env_root.ref_handle().to_owned());
                (st.into_obj(), ())
            }).unwrap();
            let next = rt.call_values(f, mk_args(&ctx)).unwrap();
            assert!(same_obj(expected.borrow(), next.borrow()));
            assert!(previous.borrow().field(0).same(next.borrow().field(0)));
            // A recorded miss for a non-builtin must invalidate the same cache on introduction.
            let absent = Obj::<lean::Name>::of_str("TestGrindSimproc.missing");
            rt.host.grind_simprocs.last.as_mut().unwrap().constants.push(super::simprocs::ConstantRead {
                name: absent.clone(), value: None,
            });
            let unchanged = rt.call_values(f, mk_args(&ctx)).unwrap();
            assert!(next.borrow().field(0).same(unchanged.borrow().field(0)));
            let name = super::super::syntax::native_name_ref(&mut rt.host, absent.borrow());
            let ty = rt.elab().m.st.prop();
            rt.elab().m.add_const(crate::env::Const { name, lparams: vec![], ty, kind: crate::env::Kind::Axiom, unsafe_: false }, crate::modules::Exported::AsIs);
            super::super::env::added_constants(rt, &[name], core_state.borrow()).unwrap();
            let rebuilt = rt.call_values(f, mk_args(&ctx)).unwrap();
            assert!(same_obj(expected.borrow(), rebuilt.borrow()));
            assert!(!unchanged.borrow().field(0).same(rebuilt.borrow().field(0)));
            rt.host.grind_simprocs.clear();
        });
    }).unwrap().join().unwrap();
}

#[test]
#[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
fn parent_registration_preserves_lean_maps_lists_and_shared_goals() {
    std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
        type Native = crate::meta::Meta;
        super::super::set_imports(&["Lean".into()]);
        let mut layer = super::super::Meta::<Native>::load().expect("meta image");
        let mut elab = crate::elab::Elab::new(Native::new(crate::env::Store::empty(), crate::env::Env::new(Vec::new()), crate::info::Info::default()));
        layer.rt.with_test_elab(&mut elab, |rt| {
            let f = super::super::fun(rt, "Lean.Meta.Grind.registerParent._redArg");
            force_ir(rt, f);
            let init = super::super::fun(rt, "Lean.Meta.Grind.instInhabitedGoal");
            let goal = rt.call_objs(init, Vec::new()).unwrap();
            let expected: Obj<StRef<Any>> = Obj::unattached(goal.clone());
            let actual: Obj<StRef<Any>> = Obj::unattached(goal);
            let pool: Vec<Obj> = (0..64).map(|i| {
                let name = Obj::<lean::Name>::of_str(&format!("Parents.x{}", i % 17)).erase();
                rt.call_values(rt.host.hs.expr_ctor[1], vec![Value::Obj(name)]).unwrap()
            }).collect();
            let mut versions: Vec<(Obj, Obj)> = Vec::new();
            for i in 0..800 {
                let parent = &pool[(i * 7 + i / 13) % pool.len()];
                let child = &pool[(i * 11 + i / 7) % pool.len()];
                let _ = rt.call_values(f, vec![Value::Obj(parent.clone()), Value::Obj(child.clone()), Value::Obj(expected.clone().erase()), Value::Obj(Obj::scalar(0))]).unwrap();
                let _ = call_prim_obj(rt, f, register_parent::<Native>().typed(), vec![Value::Obj(parent.clone()), Value::Obj(child.clone()), Value::Obj(actual.clone().erase()), Value::Obj(Obj::scalar(0))]);
                let (a, b) = (expected.borrow().get_owned(), actual.borrow().get_owned());
                assert!(same_obj(a.borrow(), b.borrow()));
                if i % 31 == 0 {
                    versions.push((a, b));
                }
            }
            // The same child receives a long list, a distinct expression with the
            // same structure, a hash collision, and an insertion after rollback.
            let fixed_child = &pool[0];
            let add = |rt: &mut Rt<H<Native>>, parent: &Obj| {
                let args = |goal: &Obj<StRef<Any>>| vec![
                    Value::Obj(parent.clone()), Value::Obj(fixed_child.clone()),
                    Value::Obj(goal.clone().erase()), Value::Obj(Obj::scalar(0)),
                ];
                let _ = rt.call_values(f, args(&expected)).unwrap();
                let _ = call_prim_obj(rt, f, register_parent::<Native>().typed(), args(&actual));
                let (a, b) = (expected.borrow().get_owned(), actual.borrow().get_owned());
                assert!(same_obj(a.borrow(), b.borrow()));
                (a, b)
            };
            let parents: Vec<Obj> = (0..100).map(|i| {
                let name = Obj::<lean::Name>::of_str(&format!("Long.x{i}")).erase();
                rt.call_values(rt.host.hs.expr_ctor[1], vec![Value::Obj(name)]).unwrap()
            }).collect();
            for p in &parents[..64] { add(rt, p); }
            let (before, checkpoint) = add(rt, &parents[64]);
            let root = fixed_child.borrow().addr();
            assert!(rt.host.grind_parents.contains_key(&root));
            let name = Obj::<lean::Name>::of_str("Long.x7").erase();
            let duplicate = rt.call_values(rt.host.hs.expr_ctor[1], vec![Value::Obj(name)]).unwrap();
            assert!(!duplicate.borrow().same(parents[7].borrow()));
            add(rt, &duplicate);
            assert!(rt.host.grind_parents.contains_key(&root));
            let colliding = ["Left", "Right"].map(|s| {
                let name = super::super::test_util::named_with_hash(s, Some(77));
                rt.call_values(rt.host.hs.expr_ctor[1], vec![Value::Obj(name)]).unwrap()
            });
            let hash = |p: &Obj| parent_hash(p.borrow().downcast::<lean::Expr>().unwrap()).unwrap();
            assert_eq!(hash(&colliding[0]), hash(&colliding[1]));
            for p in &colliding { add(rt, p); }
            assert!(rt.host.grind_parents.contains_key(&root));
            for p in &parents[65..] { add(rt, p); }
            assert!(same_obj(before.borrow(), checkpoint.borrow()));
            expected.borrow().swap(rt, before).unwrap();
            actual.borrow().swap(rt, checkpoint).unwrap();
            add(rt, &parents[70]);
            let (left, right) = add(rt, &parents[70]);
            assert!(rt.host.grind_parents.contains_key(&root));
            // The cache releases discarded branches without evicting the
            // list still held by the saved goal.
            let prefix = rt.host.grind_parents[&root].list.clone();
            let extra = parents[97].borrow().downcast::<lean::Expr>().unwrap();
            let roots: Vec<_> = (0..MAX_PARENT_LISTS).map(|i| {
                let name = Obj::<lean::Name>::of_str(&format!("Child.x{i}")).erase();
                rt.call_values(rt.host.hs.expr_ctor[1], vec![Value::Obj(name)]).unwrap()
            }).collect();
            for x in &roots {
                drop(parent_insert(rt, x.borrow().addr(), prefix.borrow(), extra).unwrap());
            }
            assert!(rt.host.grind_parents.contains_key(&root));
            assert!(!rt.host.grind_parents.contains_key(&roots[0].borrow().addr()));
            assert!(rt.host.grind_parents.len() <= MAX_PARENT_LISTS);
            // More live roots than the cache can hold. A replacement after
            // rollback must still work without disturbing the other roots.
            let live: Vec<_> = roots.iter().map(|x| {
                parent_insert(rt, x.borrow().addr(), prefix.borrow(), extra).unwrap()
            }).collect();
            assert_eq!(rt.host.grind_parents.len(), MAX_PARENT_LISTS);
            assert!(rt.host.grind_parents[&root].list.borrow().same(prefix.borrow()));
            for _ in 0..2 {
                let updated = parent_insert(rt, root, prefix.borrow(), extra).unwrap();
                assert!(rt.host.grind_parents[&root].list.borrow().same(updated.borrow()));
                assert_eq!(rt.host.grind_parents.len(), MAX_PARENT_LISTS);
            }
            drop(live);
            // A native handle can be equal to a heap expression.
            let prop = rt.elab().m.st.prop();
            let handle = super::super::handles::expr(&mut rt.host, prop);
            let heap = rt.call_values(rt.host.hs.expr_ctor[3], vec![Value::Obj(Obj::scalar(0))]).unwrap();
            let (goal, _) = add(rt, &heap);
            let (_, repeated) = add(rt, &handle);
            assert!(same_obj(goal.borrow(), repeated.borrow()));
            assert!(rt.host.grind_parents.contains_key(&root));
            expected.borrow().swap(rt, left).unwrap();
            actual.borrow().swap(rt, right).unwrap();
            let (goal, _) = add(rt, &handle);
            assert!(!rt.host.grind_parents.contains_key(&root));
            let (_, repeated) = add(rt, &heap);
            assert!(same_obj(goal.borrow(), repeated.borrow()));
            add(rt, &parents[72]);
            assert!(!rt.host.grind_parents.contains_key(&root));
            for (a, b) in versions {
                assert!(same_obj(a.borrow(), b.borrow()));
            }
        });
    }).unwrap().join().unwrap();
}
