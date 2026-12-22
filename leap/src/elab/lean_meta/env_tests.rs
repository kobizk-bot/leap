#![forbid(unsafe_code)]
use crate::elab::lean_meta::lend::Lend as _;
use super::*;
use super::super::test_util::{call_prim_scalar, force_ir};
use crate::elab::Elab;
use crate::env::{Const, Env, Store};
use crate::expr::BI;
use crate::info::Info;
use crate::modules::Exported;
use lean_rt::typed::Value;

#[test]
fn found_allocates_on_insert_and_clones_keep_their_own_names() {
    let a = Obj::<lean_rt::views::Name>::of_str("found");
    let b = Obj::<lean_rt::views::Name>::of_str("found");
    let mut found = Found::default();
    assert!(!found.contains(a.borrow().erase()));
    assert!(found.0.is_none());
    found.insert(a.borrow().erase());
    let saved = found.clone();
    assert!(saved.contains(b.borrow().erase()));
    found.clear();
    assert!(!found.contains(a.borrow().erase()));
    assert!(saved.contains(a.borrow().erase()));
    drop(a);
    assert!(saved.contains(b.borrow().erase()));
}

#[test]
fn sparse_image_entries_preserve_module_order_and_visibility() {
    let array = Some(Persistent::empty_array());
    let entries = [(0, [array, None]), (63, [None, array]), (64, [array; 2]), (202, [array, None])];
    let table = ImageEntryTable::new(entries.into_iter());
    assert_eq!(table.present(), &[0, 63, 64, 202]);
    for module in 0..256 {
        for private in [false, true] {
            let expected = entries.iter().find(|(i, _)| *i == module).and_then(|(_, a)| a[usize::from(private)]);
            assert_eq!(table.get(module, private).is_some(), expected.is_some());
        }
    }
    let empty = ImageEntryTable::new(std::iter::empty());
    assert!(empty.present().is_empty());
    assert!(empty.get(0, false).is_none());
}

#[test]
#[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
fn wide_inductive_parameter_counts_cannot_wrap() {
    std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
        super::super::set_imports(&["Lean".into()]);
        let mut layer = super::super::Meta::<crate::meta::Meta>::load().expect("meta image");
        for (count, small) in [(1u128 << 32, true), (1u128 << 64, false)] {
            let count = Obj::of_big(num_bigint::BigInt::from(count)).erase();
            let declaration = Obj::ctor(6, [Obj::scalar(0), count, Obj::scalar(0)], 1);
            let (_, nparams, _, _) = decode_inductive(&mut layer.rt, declaration.borrow()).unwrap();
            assert!(matches!(nparams, InductParams::Wide { small: s } if s == small));
        }
    }).unwrap().join().unwrap();
}

#[test]
fn persistent_registry_retains_its_source_and_tracks_replacements() {
    let descriptor = |index, value| Obj::ctor(0, [Obj::ctor(0, [Obj::scalar(index)], 0), Obj::string(value)], 0);
    let first = descriptor(4, "first");
    let duplicate = descriptor(4, "duplicate");
    let input: Obj<lean_rt::view::Array<Any>> = Obj::array([first.clone(), duplicate.clone()].into_iter()).downcast().unwrap();
    let mut exts = Exts::default();
    assert!(exts.persistent_descriptor(input.borrow().erase(), 4).is_some_and(|p| p.ref_handle().same(first.borrow())));
    assert!(exts.persistent_descriptor(input.borrow().erase(), 5).is_none());
    assert_eq!(input.borrow().ref_count(), 2);
    // Copy-on-write replacement at the same length must invalidate even a cached absence.
    let replacement = descriptor(5, "replacement");
    let next = input.clone().set(0, replacement.clone());
    assert_ne!(input.borrow().addr(), next.borrow().addr());
    assert!(exts.persistent_descriptor(next.borrow().erase(), 4).is_some_and(|p| p.ref_handle().same(duplicate.borrow())));
    assert!(exts.persistent_descriptor(next.borrow().erase(), 5).is_some_and(|p| p.ref_handle().same(replacement.borrow())));
    let empty = Obj::array(std::iter::empty());
    assert!(exts.persistent_descriptor(empty.borrow(), 4).is_none());
    drop((next, empty, input));
}

#[test]
fn extension_versions_live_with_their_environments_and_release_nested_branches() {
    let mut exts = Exts::default();
    let state = Obj::string("shared extension state");
    let mut states = ExtensionStates::default();
    states.insert(0, State::from(state.clone()));
    let first = exts.push_version(states.clone(), 0);
    let first_index = exts_version(first.borrow()).unwrap();
    let second = exts.push_version(states, 0);
    let second_index = exts_version(second.borrow()).unwrap();
    drop(first.clone());
    exts.end_declaration();
    assert!(exts.versions[first_index - 1][&0].ref_handle().same(state.borrow()));
    drop(first);
    exts.collect_versions();
    assert!(exts.versions[first_index - 1].is_empty());
    assert!(exts.versions[second_index - 1][&0].ref_handle().same(state.borrow()));
    let mut nested = ExtensionStates::default();
    nested.insert(1, State::from(Obj::ctor(0, [second], 0)));
    let outer = exts.push_version(nested, 0);
    let outer_index = exts_version(outer.borrow()).unwrap();
    exts.collect_versions();
    assert!(!exts.versions[second_index - 1].is_empty());
    drop(outer);
    exts.collect_versions();
    assert!(exts.versions[outer_index - 1].is_empty());
    assert!(exts.versions[second_index - 1].is_empty());
    assert!(exts.versions.iter().all(|v| v.ptr_eq(&exts.empty_version)));
    assert_eq!(state.borrow().ref_count(), 1);
    drop(state);
}

#[test]
#[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
fn owned_extension_updates_reuse_unique_versions_and_preserve_shared_branches() {
    std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
        type Native = crate::meta::Meta;
        super::super::set_imports(&["Lean".into()]);
        let mut layer = super::super::Meta::<Native>::load().expect("meta image");
        let rt = &mut layer.rt;
        let set = super::super::fun(rt, "_private.Lean.Environment.0.Lean.EnvExtension.setStateImpl");
        let modify = super::super::fun(rt, "_private.Lean.Environment.0.Lean.EnvExtension.modifyStateImpl");
        for f in [set, modify] {
            let p = &rt.fns[f as usize].head.as_ref().unwrap().params;
            assert!(p[1].borrow);
            assert!(!p[2].borrow && !p[3].borrow);
        }
        let ext = Obj::ctor(0, [Obj::scalar(7), Obj::scalar(0), Obj::scalar(0)], 0);
        let first = Obj::string("first");
        let mut states = ExtensionStates::default();
        states.insert(7, State::from(first.clone()));
        let original = rt.host.exts.push_version(states, 0);
        let original_addr = original.borrow().addr();
        let next = Obj::string("next");
        let unique = rt.call_objs(set, vec![Obj::scalar(0), ext.clone(), original, next.clone()]).unwrap();
        assert_eq!(unique.borrow().addr(), original_addr);
        assert_eq!(first.borrow().ref_count(), 1);
        let branch = rt.call_objs(set, vec![Obj::scalar(0), ext.clone(), unique.clone(), Obj::scalar(19)]).unwrap();
        assert_ne!(branch.borrow().addr(), unique.borrow().addr());
        assert!(state(rt, ext.borrow(), exts_version(unique.borrow()).unwrap()).unwrap().ref_handle().same(next.borrow()));
        assert!(state(rt, ext.borrow(), exts_version(branch.borrow()).unwrap()).unwrap().ref_handle().same(Ref::scalar(19)));
        lean_rt::prim! {
            fn identity(_rt, arg: Obj) -> Obj {
                assert_eq!(arg.borrow().ref_count(), 2);
                Ok(arg)
            }
        }
        let identity_id = rt.fun_id_of(Obj::<lean::Name>::of_str("extensionTestIdentity").borrow());
        let h = identity::<H<Native>>();
        rt.fns[identity_id as usize].kind = lean_rt::interp::Kind::prim(h.imp, Own::Typed(h.sig));
        let closure = Obj::closure_of(identity_id, 1, Vec::new());
        let unique_addr = unique.borrow().addr();
        let modified = rt.call_objs(modify, vec![Obj::scalar(0), ext.clone(), unique, closure]).unwrap();
        assert_eq!(modified.borrow().addr(), unique_addr);
        assert!(state(rt, ext.borrow(), exts_version(modified.borrow()).unwrap()).unwrap().ref_handle().same(next.borrow()));
        drop((modified, branch));
        rt.host.exts.collect_versions();
        assert_eq!(next.borrow().ref_count(), 1);
        drop((next, first, ext));
    }).unwrap().join().unwrap();
}

#[test]
#[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
fn tag_attributes_match_lean_for_present_absent_and_local_names() {
    std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
        type Native = crate::meta::Meta;
        super::super::set_imports(&["Lean".into()]);
        let mut layer = super::super::Meta::<Native>::load().expect("meta image");
        let mut elab = Elab::new(Native::new(Store::empty(), Env::new(Vec::new()), Info::default()));
        layer.rt.with_test_elab(&mut elab, |rt| {
            let env_root = environment(rt, Name::ANON).unwrap();
            let f = super::super::fun(rt, "Lean.TagAttribute.hasTag");
            force_ir(rt, f);
            let srcs = imported(rt, Name::ANON).unwrap().srcs.clone();
            let absent = Obj::<lean::Name>::of_str("TagAttributeTest.absent").erase();
            let local = Obj::<lean::Name>::of_str("TagAttributeTest.local").erase();
            let mut present = 0;
            for attr_name in ["Lean.Compiler.nospecializeAttr", "Lean.Compiler.weakSpecializeAttr", "Lean.matchPatternAttr"] {
                let init = super::super::fun(rt, attr_name);
                let attr = rt.call_objs(init, Vec::new()).unwrap();
                let ext = attr.borrow().field(1).field(0);
                let ver = exts_version(crate::elab::lean_meta::env::Env::of(env_root.ref_handle()).unwrap().exts()).unwrap();
                let s = state(rt, ext, ver).unwrap();
                let entries = s.ref_handle().field(0);
                let mut names = vec![local.clone()];
                for (position, (src, _)) in srcs.iter().enumerate() {
                    let Src::Image(image) = src else { continue };
                    let module = entries.array_get(position);
                    for i in 0..module.array_size().min(2) {
                        let name = module.array_get(i);
                        rt.host.exts.extra_owners.insert(NameKey::from_any(name), *image as usize);
                        names.push(name.to_owned());
                        present += 1;
                    }
                }
                rt.host.exts.extra_owners.insert(NameKey::from_any(absent.borrow()), 0);
                names.push(absent.clone());
                for name in names {
                    let mk_args = || vec![
                        Value::Obj(attr.clone()),
                        Value::Obj(env_root.ref_handle().to_owned()),
                        Value::Obj(name.clone()),
                    ];
                    let expected = rt.call_values_scalar(f, mk_args()).unwrap();
                    let actual = call_prim_scalar(rt, f, attribute_has_tag::<Native>(), mk_args());
                    assert_eq!(actual, expected, "{}", name_text(name.borrow()));
                }
            }
            assert!(present > 0);
            drop((absent, local));
        });
    }).unwrap().join().unwrap();
}

#[test]
#[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
fn grind_attributes_refuse_hidden_realizations() {
    std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(check_attribute_declarations).unwrap().join().unwrap();
}

fn check_attribute_declarations() {
    type Native = crate::meta::Meta;
    super::super::set_imports(&["Lean".into()]);
    let mut layer = super::super::Meta::<Native>::load().expect("LEAP_LEAN_PATH");
    let mut elab = Elab::new(Native::new(Store::empty(), Env::new(Vec::new()), Info::default()));
    elab.in_file = true;
    layer.rt.with_test_elab(&mut elab, |rt| {
        let parent = rt.elab().n("AttributeFixture.identity");
        let theorem = rt.elab().n("AttributeFixture.identity.congr_simp");
        let prop = rt.elab().m.st().prop();
        let p = rt.elab().n("p");
        let h = rt.elab().n("h");
        let zero = rt.elab().m.st().bvar(0);
        let one = rt.elab().m.st().bvar(1);
        let arrow = rt.elab().m.st().pi(h, BI::Default, zero, one);
        let ty = rt.elab().m.st().pi(p, BI::Default, prop, arrow);
        let body = rt.elab().m.st().lam(h, BI::Default, zero, zero);
        let value = rt.elab().m.st().lam(p, BI::Default, prop, body);
        let ty = rt.elab().m.st().persist(ty).unwrap();
        let value = rt.elab().m.st().persist(value).unwrap();
        rt.elab().m.add_const(Const { name: parent, lparams: vec![], ty, kind: Kind::Def { value, hints: Hints::Abbrev, all: crate::env::Block::Alone, partial: false }, unsafe_: false }, Exported::AsIs);
        // Its elaborator gives the definition a realization context, which its attribute's realizations need.
        rt.elab().enable_realizations(parent);
        let cv = Obj::ctor(0, [super::super::syntax::lean_name_owned(&mut rt.host, theorem).erase(), Obj::scalar(0), expr(&mut rt.host, ty)], 0);
        let val = Obj::ctor(0, [cv, expr(&mut rt.host, value), Obj::scalar(0)], 0);
        let decl = Obj::ctor(2, [val], 0);
        // A command's Core context and state, the state in the module's environment.
        let spec = super::super::frame::spec(rt, super::super::frame::FrameIn {
            lctx: crate::meta::Ctx(0), roots: &[], ref_stx: Obj::<lean_rt::views::Syntax>::missing(), command: true,
        }).unwrap();
        let out = lean_rt::calls::frame_spec_core_context(rt, spec.clone(), Erased).unwrap();
        let core_ctx: Obj<lean::CoreContext> = super::super::io_value(rt, out, "core context").unwrap();
        let mut core = lean_rt::calls::frame_spec_core_state(rt, spec.borrow(), Erased).unwrap().erase().unshared();
        let env_root = environment(rt, Name(0)).unwrap();
        core.set(0, env_root.ref_handle().to_owned());
        let state: Obj<lean_rt::view::StRef<lean::CoreState>> = Obj::unattached(core.downcast().unwrap());
        let args = AddDecl { decl: decl.borrow(), force_expose: false, ctx: core_ctx.borrow(), state: state.borrow() };
        rt.host.adds_native = Some("grind".into());
        rt.host.command = true;
        // A realization for a declaration the current command hides is the native elaborator's.
        for context in [vec![None], vec![Some(parent), None]] {
            rt.host.realizing = context;
            let result = add_decl_in(rt, args).unwrap();
            assert_eq!(result.borrow().tag(), 1);
            assert!(rt.elab().m.find(theorem).is_none());
            assert!(rt.elab().effects.consts.is_empty());
            assert_eq!(rt.host.exts.newest_epoch(), 0);
        }
        rt.host.realizing = vec![Some(parent)];
        let result = add_decl_in(rt, args).unwrap();
        assert_eq!(result.borrow().tag(), 0);
        assert!(matches!(rt.elab().m.find(theorem).unwrap().kind, Kind::Thm { value: ref v, .. } if v.get_ready() == Some(value)));
        assert_eq!(rt.elab().effects.consts.len(), 1);
        assert_eq!(rt.elab().effects.consts[0].name, theorem);
        assert_eq!(rt.host.exts.added_at.get(&theorem.0).map(|b| b.epoch), Some(1));
        let current = state.borrow().get_owned().borrow().env().to_owned();
        let name = super::super::syntax::lean_name_ref(&mut rt.host, theorem);
        assert_eq!(environment_contains(rt, crate::elab::lean_meta::env::Env::lean(current.borrow().erase()), name.erase(), false).unwrap(), 1);
        drop((current, state, core_ctx, spec, decl));
        rt.host.hs.end_declaration();
    });
}

#[test]
fn declaration_reset_releases_only_dead_extension_versions() {
    // Keep a reference outside the environment so the last map release is observable.
    let root = Obj::ctor(0, [Obj::array((0..64).map(|_| Obj::scalar(7)))], 0);
    let mut first = ExtensionStates::default();
    first.insert(3, State::from(root.clone()));
    let mut exts = Exts::default();
    let dead = exts.push_version(first.clone(), 0);
    let live = exts.push_version(first, 0);
    drop(dead);
    exts.end_declaration();
    assert!(exts.versions[0].is_empty());
    assert!(exts.versions[1][&3].ref_handle().same(root.borrow()));
    assert!(!root.borrow().is_persistent());
    assert_eq!(root.borrow().ref_count(), 2);
    let next = Obj::ctor(0, [Obj::scalar(8)], 0);
    let mut branch = exts.versions[1].clone();
    branch.insert(3, State::from(next.clone()));
    let dead = exts.push_version(branch, 0);
    let dead_index = exts_version(dead.borrow()).unwrap();
    drop(dead);
    exts.end_declaration();
    assert!(exts.versions[dead_index - 1].is_empty());
    assert_eq!(next.borrow().ref_count(), 1);
    assert_eq!(root.borrow().ref_count(), 2);
    drop(live);
    exts.end_declaration();
    assert_eq!(root.borrow().ref_count(), 1);
    drop((root, next));
}

#[test]
fn extension_version_slots_are_reused_only_after_the_last_reference_dies() {
    let mut exts = Exts::default();
    let live = exts.push_version(ExtensionStates::default(), 0);
    let live_index = exts_version(live.borrow()).unwrap();
    for _ in 0..1000 {
        let version = exts.push_version(ExtensionStates::default(), 0);
        let index = exts_version(version.borrow()).unwrap();
        assert_ne!(index, live_index);
        assert_eq!(exts.version_scopes[index - 1], 0);
        drop(version.clone());
        exts.collect_versions();
        assert!(!exts.free_versions.contains(&index));
        drop(version);
        exts.collect_versions();
        assert!(exts.free_versions.contains(&index));
        assert_eq!(exts.versions.len(), 2);
    }
    drop(live);
    exts.collect_versions();
    assert_eq!(exts.free_versions.len(), 2);
}

#[test]
fn reset_releases_auxiliary_constant_objects_and_keeps_imported_constant_versions() {
    let local = Obj::string("local constant");
    let imported = Obj::string("imported constant");
    let imported_addr = imported.borrow().addr();
    let mut exts = Exts::default();
    exts.consts.insert(1, (ConstVersion { kind: 2, ty: crate::expr::Expr(0), value: None }, State::from(local.clone())));
    exts.imported_consts.insert((2, false), State::from(imported));
    exts.forget_terms();
    assert!(exts.consts.is_empty());
    assert_eq!(local.borrow().ref_count(), 1);
    assert_eq!(exts.imported_consts[&(2, false)].ref_handle().addr(), imported_addr);
    drop(local);
}

#[test]
#[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
fn parametric_attribute_queries_match_lean_for_both_export_orders() {
    std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
        type Native = crate::meta::Meta;
        super::super::set_imports(&["Lean".into()]);
        let mut layer = super::super::Meta::<Native>::load().expect("meta image");
        let mut elab = Elab::new(Native::new(Store::empty(), Env::new(Vec::new()), Info::default()));
        layer.rt.with_test_elab(&mut elab, |rt| {
            let env_root = environment(rt, Name::ANON).unwrap();
            let sources = imported(rt, Name::ANON).unwrap().srcs.clone();
            let full = super::super::fun(rt, "Lean.ParametricAttribute.getParamFromExt?");
            let reduced = super::super::fun(rt, "Lean.ParametricAttribute.getParamFromExt?._redArg");
            let absent = Obj::<lean::Name>::of_str("ParametricAttributeTest.absent").erase();
            let local = Obj::<lean::Name>::of_str("ParametricAttributeTest.local").erase();
            let mut present = 0;
            for attr_name in ["Lean.builtinInitAttr", "Lean.regularInitAttr"] {
                let init = super::super::fun(rt, attr_name);
                let attr = rt.call_objs(init, Vec::new()).unwrap();
                let ext = attr.borrow().field(1).to_owned();
                let ver = exts_version(crate::elab::lean_meta::env::Env::of(env_root.ref_handle()).unwrap().exts()).unwrap();
                let st = state(rt, ext.borrow().field(0), ver).unwrap();
                let modules = st.ref_handle().field(0);
                let mut names = vec![local.clone(), absent.clone()];
                rt.host.exts.extra_owners.insert(NameKey::from_any(absent.borrow()), 0);
                for (position, (source, _)) in sources.iter().enumerate() {
                    let Src::Image(image) = source else { continue };
                    let entries = modules.array_get(position);
                    for i in 0..entries.array_size().min(2) {
                        let name = entries.array_get(i).field(0);
                        rt.host.exts.extra_owners.insert(NameKey::from_any(name), *image as usize);
                        names.push(name.to_owned());
                        present += 1;
                    }
                }
                for f in [full, reduced] {
                    for preserve_order in [0u64, 1u64] {
                        for name in &names {
                            let mk_args = || {
                                let mut args = vec![
                                    Value::Obj(Obj::scalar(0)),
                                    Value::Obj(ext.clone()),
                                    Value::Scalar(preserve_order),
                                    Value::Obj(env_root.ref_handle().to_owned()),
                                    Value::Obj(name.clone()),
                                ];
                                if f == full {
                                    args.insert(0, Value::Scalar(0));
                                }
                                args
                            };
                            for id in [full, reduced] {
                                force_ir(rt, id);
                            }
                            let expected = rt.call_values(f, mk_args()).unwrap();
                            rt.fns[f as usize].kind = lean_rt::interp::Kind::prim(parametric_attribute_get, Own::Borrow);
                            rt.fns[f as usize].host = true;
                            let actual = rt.call_values(f, mk_args()).unwrap();
                            assert_eq!(actual.borrow().is_scalar(), expected.borrow().is_scalar(), "{attr_name}");
                            if !actual.borrow().is_scalar() {
                                assert!(lean_rt::name::eq(actual.borrow().field(0).downcast().unwrap(), expected.borrow().field(0).downcast().unwrap()));
                            }
                        }
                    }
                }
            }
            assert!(present > 0);
            drop((local, absent));
        });
    }).unwrap().join().unwrap();
}

#[test]
fn ordered_entries_release_each_project_field_when_the_last_reader_leaves() {
    for keep_reader in [false, true] {
        let project = Obj::array([Obj::scalar(3)].into_iter());
        let field = project.borrow();
        let fields = [LastingField::Persistent(Persistent::empty_array()), LastingField::Lasting(field), LastingField::Lasting(field)];
        let cached = OrderedEntries::new(fields.to_vec(), false);
        let reader = keep_reader.then(|| cached.array.to_obj());
        assert_eq!(project.borrow().ref_count(), 3);
        drop(cached);
        if let Some(reader) = reader {
            assert_eq!(reader.borrow().array_size(), fields.len());
            for (i, field) in fields.into_iter().enumerate() {
                assert!(reader.borrow().array_get(i).same(field.get()));
            }
            assert_eq!(project.borrow().ref_count(), 3);
            drop(reader);
        }
        assert_eq!(project.borrow().ref_count(), 1);
    }
}

#[test]
fn ordered_entries_share_only_closed_empty_fields_and_preserve_reader_updates() {
    let literal = LastingField::Persistent(Persistent::empty_array());
    let mut cache = None;
    let left = OrderedEntries::in_view(vec![literal; 3], true, &mut cache);
    let right = OrderedEntries::in_view(vec![literal; 3], true, &mut cache);
    assert!(left.array.array().same(right.array.array()));
    let reader: Obj<lean_rt::view::Array<Any>> = left.array.to_obj().downcast().unwrap();
    let changed = reader.set(1, Obj::scalar(3));
    assert!(changed.borrow().erase().array_get(1).same(Ref::scalar(3)));
    assert!(right.array.array().array_get(1).same(literal.get()));

    let short = OrderedEntries::in_view(vec![literal; 2], true, &mut cache);
    assert_eq!(short.array.len(), 2);
    assert_eq!(right.array.len(), 3);
    let local = Obj::array(std::iter::empty());
    let mixed = OrderedEntries::in_view(vec![literal, LastingField::Lasting(local.borrow())], false, &mut cache);
    assert!(!short.array.array().same(mixed.array.array()));
    assert!(mixed.array.array().array_get(1).same(local.borrow()));
    drop(mixed);
    assert_eq!(local.borrow().ref_count(), 1);
}

fn local_constants(exts: &Exts, epoch: usize) -> Obj {
    let imported = imported_consts_handle(exts, Persistent::empty_array().get());
    constants_object_with_extra(exts, epoch, &exts.added_at, imported, None)
}

#[test]
fn forwarding_an_installation_keeps_the_inner_snapshot_and_reuse_gets_a_new_binding() {
    let mut exts = Exts::default();
    let name = Name(42);
    let root = State::from(local_constants(&exts, 0));
    let inner_epoch = exts.enter_constants_epoch(Name(2), 0, &[(name, None)]);
    let inner = State::from(local_constants(&exts, inner_epoch));
    let inner_binding = exts.added_at[&name.0].clone();
    let outer_epoch = exts.enter_constants_epoch(Name(2), 0, &[(name, None)]);
    let outer = State::from(local_constants(&exts, outer_epoch));
    let outer_binding = exts.added_at.remove(name.0).unwrap();
    assert!(std::sync::Arc::ptr_eq(&inner_binding.identity, &outer_binding.identity));
    let reused = exts.enter_constants_epoch(Name(2), 0, &[(name, None)]);
    assert!(exts.hidden_at(root.ref_handle(), name));
    assert!(!exts.hidden_at(inner.ref_handle(), name));
    assert!(!exts.hidden_at(outer.ref_handle(), name));
    assert!(!exts.sees_epoch(reused, outer_epoch));
    assert!(!std::sync::Arc::ptr_eq(&inner_binding.identity, &exts.added_at[&name.0].identity));
}

/// A realization an earlier module of the process bound on a branch its last environment does not see (an asynchronous
/// proof's, an `example`'s) is the next module's import: neither hidden from its environments nor in their branch view.
#[test]
fn an_earlier_modules_branch_binding_is_not_hidden_from_the_next_module() {
    let mut exts = Exts::default();
    let (earlier, next, name) = (Name(2), Name(3), Name(42));
    let main = exts.enter_constants_epoch(earlier, 0, &[]);
    let branch = exts.enter_constants_epoch(earlier, 0, &[(name, Some(7))]);
    let end = exts.enter_constants_epoch(earlier, main, &[]);
    assert!(exts.hidden_at(local_constants(&exts, end).borrow(), name));
    assert!(exts.hidden_from(end).get(&name).is_some());
    exts.epochs.begin_module();
    let start = exts.enter_constants_epoch(next, end, &[]);
    let fork = exts.enter_constants_epoch(next, end, &[]);
    for epoch in [start, fork] {
        assert!(!exts.hidden_at(local_constants(&exts, epoch).borrow(), name));
        assert!(exts.hidden_from(epoch).get(&name).is_none());
    }
    assert!(!exts.sees_epoch(fork, start) && exts.sees_epoch(fork, branch));
}

#[test]
fn discarding_realization_aliases_preserves_live_installations() {
    let mut exts = Exts::default();
    let module = Name(2);
    let (native, earlier, speculative) = (Name(10), Name(11), Name(12));
    let root = State::from(local_constants(&exts, 0));
    let restored = root.ref_handle().external::<Constants>().unwrap().get();
    let prior = exts.enter_constants_epoch(module, 0, &[(earlier, None)]);
    let fork = exts.enter_constants_epoch_with_ownership(
        module, 0, [(native, false, None), (earlier, false, None), (speculative, true, None)],
    );
    let branch = State::from(local_constants(&exts, fork));
    assert!(!exts.hidden_at(branch.ref_handle(), native));
    assert!(exts.hidden_at(root.ref_handle(), native));
    assert!(exts.retract_binding(native.0, prior, restored).is_none());
    assert!(!exts.added_at.contains_key(&native.0));
    assert!(!exts.hidden_at(root.ref_handle(), native));

    assert!(exts.retract_binding(earlier.0, prior, restored).is_none());
    assert_eq!(exts.added_at[&earlier.0].epoch, prior);
    assert!(exts.hidden_at(root.ref_handle(), earlier));
    assert!(exts.retract_binding(speculative.0, prior, restored).is_some());
    assert!(!exts.added_at.contains_key(&speculative.0));
}

/// Retracting what an environment does not see finds every binding a scan of all of them finds, however the
/// environments Lean code returns to branch, and leaves the others as they were.
#[test]
fn retracting_unseen_bindings_matches_a_full_scan() {
    let mut state = 0x243f_6a88_85a3_08d3_u64;
    let mut below = move |n: usize| {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        (state % n as u64) as usize
    };
    let module = Name(2);
    let mut exts = Exts::default();
    // The constants of the environment at each epoch, by epoch.
    let mut envs = vec![State::from(local_constants(&exts, 0))];
    for _ in 0..4000 {
        let last = exts.newest_epoch();
        let recent = |below: &mut dyn FnMut(usize) -> usize| match below(4) {
            0 | 1 => last,
            2 => last - below(last.min(4) + 1),
            _ => below(last + 1),
        };
        if below(3) == 0 {
            // A frame or command ends in an environment Lean code restored.
            let seen = recent(&mut below);
            let epoch0 = if below(2) == 0 { 0 } else { below(last + 1) };
            let restored = envs[seen].ref_handle().external::<Constants>().unwrap().get();
            let unseen: rustc_hash::FxHashSet<u32> = exts.added_at.iter()
                .filter(|(_, b)| b.epoch > epoch0 && !exts.sees_epoch(seen, b.epoch)).map(|(&n, _)| n).collect();
            let before = exts.added_at.map.clone();
            exts.retract_unseen(epoch0, seen, restored, module, &|_| false);
            for (n, b) in before.iter().filter(|(n, _)| !unseen.contains(n)) {
                let now = &exts.added_at[n];
                assert!(now.epoch == b.epoch && std::sync::Arc::ptr_eq(&now.identity, &b.identity));
            }
            assert!(exts.added_at.iter().all(|(_, b)| b.epoch <= epoch0 || exts.sees_epoch(seen, b.epoch)));
        } else {
            let parent = recent(&mut below);
            let names: Vec<Name> = (0..1 + below(3)).map(|_| Name(10 + below(300) as u32)).collect();
            let names: Vec<(Name, Option<u32>)> = names.into_iter().map(|n| (n, None)).collect();
            let epoch = exts.enter_constants_epoch(module, parent, &names);
            envs.push(State::from(local_constants(&exts, epoch)));
        }
    }
}

/// An environment made on a branch that a restored view drops keeps its epoch: Lean code can go on from it (a
/// realization held there, say), and its ancestry stays what it was, beside the epochs made after the restore.
#[test]
fn restoring_a_view_keeps_the_epochs_of_the_branch_it_drops() {
    let mut exts = Exts::default();
    let module = Name(2);
    let base = exts.enter_constants_epoch(module, 0, &[(Name(10), None)]);
    let saved = checkpoint(&mut exts);
    let dropped = exts.enter_constants_epoch(module, base, &[(Name(11), None)]);
    let dropped_tip = exts.enter_constants_epoch(module, dropped, &[(Name(12), None)]);
    restore_checkpoint(&mut exts, Some(&saved));
    assert_eq!(exts.current_epoch, base);
    let after = exts.enter_constants_epoch(module, base, &[(Name(13), None)]);
    assert!(after > dropped_tip);
    let resumed = exts.enter_constants_epoch(module, dropped_tip, &[(Name(14), None)]);
    assert!(exts.sees_epoch(resumed, dropped) && exts.sees_epoch(resumed, base) && !exts.sees_epoch(resumed, after));
    assert!(!exts.sees_epoch(after, dropped) && exts.sees_epoch(after, base));
}

#[test]
#[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
fn a_pinned_diagnostic_environment_takes_the_records_its_states_had_not() {
    std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| check_diagnostic_records(false)).unwrap().join().unwrap();
}

#[test]
#[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
fn a_version_takes_the_records_of_extensions_outside_the_module_states() {
    std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| check_diagnostic_records(true)).unwrap().join().unwrap();
}

/// A record logged after a diagnostic pinned the module's states reads in its environment: logged before the pin, which
/// the pinned state had not taken yet, or, with `outside`, after it while the module has no state of the extension.
fn check_diagnostic_records(outside: bool) {
    type Native = crate::meta::Meta;
    super::super::set_imports(&["Lean".into()]);
    let mut layer = super::super::Meta::<Native>::load().expect("LEAP_LEAN_PATH");
    let mut elab = Elab::new(Native::new(Store::empty(), Env::new(Vec::new()), Info::default()));
    elab.in_file = true;
    layer.rt.with_test_elab(&mut elab, |rt| {
        let module = rt.elab().module;
        let is_aux = super::super::fun(rt, "Lean.isAuxRecursor");
        let recursor = |rt: &mut Rt<H<Native>>, name: &str| {
            let name = rt.elab().m.st().names.of(name);
            crate::record::Record::Tag(crate::record::Tag::AuxRecursor, name)
        };
        let log = |rt: &mut Rt<H<Native>>, r: &crate::record::Record| {
            let name = rt.elab().m.st_ref().names.display(module).to_string();
            super::super::log_record(|| name, r, crate::record::MODULE_LAYER);
        };
        let holds = |rt: &mut Rt<H<Native>>, env: Ref<'_>, name: &str| {
            let name = Obj::<lean::Name>::of_str(name).erase();
            rt.call_values_scalar(is_aux, vec![Value::Obj(env.to_owned()), Value::Obj(name)]).unwrap()
        };
        // The module's state of `auxRecExt`, built.
        let env_root = environment(rt, module).unwrap();
        let absent = holds(rt, env_root.ref_handle(), "DiagnosticRecords.absent");
        let early = recursor(rt, "DiagnosticRecords.early");
        let late = recursor(rt, "DiagnosticRecords.late");
        if !outside { log(rt, &early); }
        let pinned = capture_diagnostic_environment(rt, module).unwrap();
        assert!(pinned.base.is_some());
        let env = own_diagnostic_environment(rt, pinned, module, &[]).unwrap();
        if outside {
            let i = rt.host.exts.applied.keys().copied().find(|&i| {
                name_text(rt.host.exts.applied[&i].0.ref_handle().field(1)) == "Lean.auxRecExt"
            }).expect("the module's state of auxRecExt");
            rt.host.exts.applied.remove(&i).unwrap();
            rt.host.exts.base.remove(&i);
            log(rt, &late);
        }
        let name = if outside { "DiagnosticRecords.late" } else { "DiagnosticRecords.early" };
        let in_diagnostic = holds(rt, env.ref_handle(), name);
        let module_env = environment(rt, module).unwrap();
        let present = holds(rt, module_env.ref_handle(), name);
        assert_ne!(present, absent);
        assert_eq!(in_diagnostic, present, "{name} in the diagnostic's environment");
    });
}

#[test]
#[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
fn a_version_takes_records_after_the_registry_replaces_the_extension_descriptor() {
    std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(check_replaced_descriptor).unwrap().join().unwrap();
}

/// A version's state of an extension takes the module's records with the extension's descriptor after the registry of
/// persistent extensions replaced the descriptor and released the one a version took records with before.
fn check_replaced_descriptor() {
    type Native = crate::meta::Meta;
    super::super::set_imports(&["Lean".into()]);
    let mut layer = super::super::Meta::<Native>::load().expect("LEAP_LEAN_PATH");
    let mut elab = Elab::new(Native::new(Store::empty(), Env::new(Vec::new()), Info::default()));
    elab.in_file = true;
    layer.rt.with_test_elab(&mut elab, |rt| {
        let module = rt.elab().module;
        let is_aux = super::super::fun(rt, "Lean.isAuxRecursor");
        let log = |rt: &mut Rt<H<Native>>, name: &str| {
            let name = rt.elab().m.st().names.of(name);
            let r = crate::record::Record::Tag(crate::record::Tag::AuxRecursor, name);
            let module = rt.elab().m.st_ref().names.display(module).to_string();
            super::super::log_record(|| module, &r, crate::record::MODULE_LAYER);
        };
        let holds = |rt: &mut Rt<H<Native>>, env: Ref<'_>, name: &str| {
            let name = Obj::<lean::Name>::of_str(name).erase();
            rt.call_values_scalar(is_aux, vec![Value::Obj(env.to_owned()), Value::Obj(name)]).unwrap()
        };
        // The registry's descriptor of extension `i` replaced by a copy only the registry holds, and the registry's array
        // before released.
        let replace = |rt: &mut Rt<H<Native>>, i: usize| {
            let r = rt.call_objs(rt.host.fns.pexts_ref, Vec::new()).unwrap();
            let cell = r.borrow().as_any_ref().unwrap();
            let registry: Obj<lean_rt::view::Array<Any>> = cell.get_owned().downcast().unwrap();
            let k = (0..registry.borrow().erase().array_size())
                .find(|&k| ext_idx(registry.borrow().erase().array_get(k).field(0)) == i)
                .expect("the descriptor");
            let copy = registry.borrow().erase().array_get(k).copy_ctor();
            let copy_addr = copy.borrow().addr();
            let next = registry.clone().set(k, copy);
            assert_ne!(next.borrow().addr(), registry.borrow().addr());
            drop(cell.swap(rt, next.erase()).unwrap());
            drop(registry);
            // The registry the extensions' descriptors are read from now, which releases the one before.
            assert_eq!(persistent_ext(rt, i).unwrap().map(|p| p.ref_handle().addr()), Some(copy_addr));
        };
        let env_root = environment(rt, module).unwrap();
        let absent = holds(rt, env_root.ref_handle(), "DescriptorRecords.absent");
        let i = rt.host.exts.applied.keys().copied().find(|&i| {
            name_text(rt.host.exts.applied[&i].0.ref_handle().field(1)) == "Lean.auxRecExt"
        }).expect("the module's state of auxRecExt");
        replace(rt, i);
        let pinned = capture_diagnostic_environment(rt, module).unwrap();
        let env = own_diagnostic_environment(rt, pinned, module, &[]).unwrap();
        // The version's state, not the module's, takes the records.
        rt.host.exts.applied.remove(&i).unwrap();
        rt.host.exts.base.remove(&i);
        log(rt, "DescriptorRecords.first");
        let first = holds(rt, env.ref_handle(), "DescriptorRecords.first");
        assert_ne!(first, absent);
        replace(rt, i);
        log(rt, "DescriptorRecords.second");
        assert_eq!(holds(rt, env.ref_handle(), "DescriptorRecords.second"), first);
    });
}

#[test]
fn scope_catch_up_keeps_delimiter_changes_in_enclosing_scopes() {
    use ScopeOp::{Activate, DelimitsLocal, Pop, Push};

    let ops = [Push, DelimitsLocal(2), Pop, Push, Push, DelimitsLocal(2), Pop, Pop, Push, Activate(Name::ANON)];
    let needed = pending_scope_ops(&ops);
    assert!(matches!(needed.as_slice(), [Push, DelimitsLocal(2), Pop, Push, Activate(Name::ANON)]));

    let needed = pending_scope_ops(&[Push, Push, DelimitsLocal(2), Pop]);
    assert!(matches!(needed.as_slice(), [Push, Push, DelimitsLocal(2), Pop]));
}

#[test]
fn import_chains_index_only_nonconsecutive_edges() {
    let mut layers = ImportLayers::default();
    let mut parent = 0;
    for i in 0..4096 {
        let next = layers.extend(parent, ImportSource::Image(i, false));
        assert_eq!(next, i + 1);
        assert_eq!(layers.node(next).parent(), parent);
        parent = next;
    }
    assert!(layers.planned.branches.is_empty());
    layers.freeze();
    for i in 0..4096 {
        let private = ImportSource::Image(i, true);
        let project = ImportSource::Entries(ModuleId(i as u32), true);
        let branch = layers.extend(i, private);
        let entries = layers.extend(i, project);
        assert_eq!(layers.extend(i, ImportSource::Image(i, false)), i + 1);
        assert_ne!(branch, entries);
        assert_eq!(layers.node(branch).source(), private);
        assert_eq!(layers.node(entries).source(), project);
        assert!(!layers.is_project(branch));
        assert!(layers.is_project(entries));
    }
    for i in (0..4096).rev() {
        assert_eq!(layers.extend(i, ImportSource::Image(i, true)), 4097 + 2 * i);
        assert_eq!(layers.extend(i, ImportSource::Entries(ModuleId(i as u32), true)), 4098 + 2 * i);
    }
}

#[test]
fn lane_import_nodes_follow_the_planned_layers() {
    let mut lane = ImportEdges::default();
    let base = 17;
    let first = ImportNode::new(base, ImportSource::Image(1, true), false);
    let branch = ImportNode::new(1, ImportSource::Image(1, true), false);
    let tail = ImportNode::new(base + 2, ImportSource::Image(2, false), false);
    for _ in 0..2 {
        assert_eq!(lane.intern(base, first), base + 1);
        assert_eq!(lane.intern(base, branch), base + 2);
        assert_eq!(lane.intern(base, tail), base + 3);
    }
    assert_eq!(lane.branches.len(), 1);
    assert_eq!(lane.nodes.len(), 3);
}

#[test]
fn frozen_import_layers_keep_the_planned_graph_while_adding_lane_views() {
    let mut layers = ImportLayers::default();
    let dependency = layers.extend(0, ImportSource::Image(1, false));
    let inherited = layers.extend(dependency, ImportSource::Image(2, true));
    layers.freeze();

    assert_eq!(layers.extend(0, ImportSource::Image(1, false)), dependency);
    assert_eq!(layers.extend(dependency, ImportSource::Image(2, true)), inherited);
    let project = layers.extend(dependency, ImportSource::Entries(ModuleId(3), false));
    let descendant = layers.extend(project, ImportSource::Image(4, false));
    assert_eq!(layers.extend(project, ImportSource::Image(4, false)), descendant);
    assert_eq!(layers.node(project).parent(), dependency);
    assert_eq!(layers.node(project).source(), ImportSource::Entries(ModuleId(3), false));
    assert_eq!(layers.node(descendant).parent(), project);
    assert_eq!(layers.node(descendant).source(), ImportSource::Image(4, false));
    assert!(!layers.is_project(inherited));
    assert!(layers.is_project(project));
    assert!(layers.is_project(descendant));
}

#[test]
fn stage_two_order_is_the_trie_fold() {
    // Root slots by the low 5 bits; keys sharing a slot keep their insertion order until a fourth splits the slot by
    // the next 5 bits.
    assert_eq!(stage_two_order(&[2, 33, 1]), [1, 2, 0]);
    assert_eq!(stage_two_order(&[65, 33, 1]), [0, 1, 2]);
    assert_eq!(stage_two_order(&[97, 65, 33, 1]), [3, 2, 1, 0]);
    assert_eq!(stage_two_order(&[97, 65, 33, 1, 3]), [3, 2, 1, 0, 4]);
}

#[test]
fn constants_extra_overlay_is_persistent_and_retires_on_drop() {
    let exts = Exts::default();
    let base = State::from(local_constants(&exts, 0));
    let v1 = Obj::ctor(0, [], 0);
    let v2 = Obj::ctor(1, [], 0);
    let (a1, a2) = (v1.borrow().addr(), v2.borrow().addr());
    let mut map1 = ExtraConsts::default();
    map1.insert(10, std::rc::Rc::new(ExtraConst(Some(v1), exts.retired_objects.clone())));
    let c1 = State::from(constants_object_with_extra(&exts, 0, &exts.added_at, constants_ref(base.ref_handle()).imported.clone(), Some(map1.clone())));
    let mut map2 = map1;
    map2.insert(20, std::rc::Rc::new(ExtraConst(Some(v2), exts.retired_objects.clone())));
    let c2 = State::from(constants_object_with_extra(&exts, 0, &exts.added_at, constants_ref(base.ref_handle()).imported.clone(), Some(map2)));
    assert_eq!(extra_constant(base.ref_handle(), Name(10)).map(|s| s.ref_handle().addr()), None);
    assert_eq!(extra_constant(c1.ref_handle(), Name(10)).map(|s| s.ref_handle().addr()), Some(a1));
    assert_eq!(extra_constant(c1.ref_handle(), Name(20)).map(|s| s.ref_handle().addr()), None);
    assert_eq!(extra_constant(c2.ref_handle(), Name(10)).map(|s| s.ref_handle().addr()), Some(a1));
    assert_eq!(extra_constant(c2.ref_handle(), Name(20)).map(|s| s.ref_handle().addr()), Some(a2));
    assert!(exts.retired_objects.borrow().is_empty());
    drop(c2);
    assert_eq!(exts.retired_objects.borrow().iter().map(|o| o.ref_handle().addr()).collect::<Vec<_>>(), [a2]);
    drop(c1);
    assert_eq!(exts.retired_objects.borrow().iter().map(|o| o.ref_handle().addr()).collect::<Vec<_>>(), [a2, a1]);
    drop(base);
    drop(exts);
}

#[test]
#[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
fn contains_imported_fast_path_respects_exporting_extra_and_async_realized() {
    std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
        type Native = crate::meta::Meta;
        super::super::set_imports(&["Lean".into()]);
        let mut layer = super::super::Meta::<Native>::load().expect("meta image");
        let mut elab = Elab::new(Native::new(Store::empty(), Env::new(Vec::new()), Info::default()));
        let nat_id = elab.m.st().names.of("Nat");
        let u1 = elab.m.st().lv.succ(crate::level::Level(0));
        let nat_ty = elab.m.st().sort(u1);
        elab.m.env.push(crate::env::Const {
            name: nat_id,
            lparams: Vec::new(),
            ty: nat_ty,
            kind: crate::env::Kind::Axiom,
            unsafe_: false,
        });
        let dir = std::env::temp_dir().join(format!("leap-contains-fast-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        std::fs::write(dir.join("modules.txt"), "ImportedMod\nCurrentMod\n").unwrap();
        std::fs::write(dir.join("imports.txt"), "\n0pa\n").unwrap();
        let records = [1u32, 1u32].map(|n| crate::env::ModuleRec { hash: 0, bounds: [0, 0, 0, 0, 0, 0, 0, n] });
        std::fs::write(dir.join("modules.bin"), bytemuck::cast_slice(&records)).unwrap();
        std::fs::write(dir.join("dups.bin"), []).unwrap();
        std::fs::write(dir.join("visibility.jsonl"), "{\"module\":true}\n{\"module\":true}\n").unwrap();
        elab.m.modules = Some(crate::modules::Modules::load(&dir, &mut elab.m.st.names, &elab.m.env));
        elab.m.modules.as_mut().unwrap().reserve_constants(elab.m.env.len());
        elab.module = elab.m.n("CurrentMod");
        elab.module_file = true;
        elab.m.enter_module(elab.module);
        let local_id = elab.m.st().names.of("ContainsTest.localOnly");
        elab.m.add_const(crate::env::Const {
            name: local_id,
            lparams: Vec::new(),
            ty: nat_ty,
            kind: crate::env::Kind::Axiom,
            unsafe_: false,
        }, crate::modules::Exported::AsIs);
        let _ = std::fs::remove_dir_all(&dir);

        layer.rt.with_test_elab(&mut elab, |rt| {
            let module = rt.elab().module;
            let env_root = environment(rt, module).unwrap();
            let env_priv = env_root.ref_handle().to_owned();
            let mut env_pub = env_priv.borrow().copy_ctor();
            env_pub.set_scalar_field::<u8>(13, 0, 1);

            let contains_id = super::super::fun(rt, "Lean.Environment.contains");
            let contains_fn: lean_rt::typed::Fun<(Obj, Obj, u8), u8> = rt.typed_fn(contains_id);
            let call_contains = |rt: &mut Rt<H<Native>>, env_obj: &Obj, nm: &Obj, skip: u8| -> u8 {
                rt.call_fn(contains_fn, (env_obj.clone(), nm.clone(), skip)).unwrap()
            };

            let nat_name = Obj::<lean::Name>::of_str("Nat").erase();
            let local_name = Obj::<lean::Name>::of_str("ContainsTest.localOnly").erase();
            let missing_name = Obj::<lean::Name>::of_str("ContainsTest.missing").erase();

            // Populate `found_imported` (non-exporting) and `found_imported_public` (exporting).
            assert_eq!(call_contains(rt, &env_priv, &nat_name, 1), 1);
            assert!(rt.host.exts.found_imported.contains(nat_name.borrow()));
            assert_eq!(call_contains(rt, &env_pub, &nat_name, 1), 1);
            assert!(rt.host.exts.found_imported_public.contains(nat_name.borrow()));
            assert_eq!(call_contains(rt, &env_priv, &missing_name, 1), 0);

            // Imported constants stay fast hits even when `async_realized` is non-empty and `skipRealize = true`.
            rt.elab().command.async_realized.insert(local_id);
            assert_eq!(call_contains(rt, &env_priv, &nat_name, 1), 1);
            assert_eq!(call_contains(rt, &env_pub, &nat_name, 1), 1);
            // Non-imported constant in `async_realized` (not in `branch_realized`) must return 0 when `skipRealize = true`.
            assert_eq!(call_contains(rt, &env_priv, &local_name, 1), 0);
            assert_eq!(call_contains(rt, &env_priv, &local_name, 0), 1);

            // An environment with `extra` erasing `Nat` must bypass `found_imported` / `found_imported_public`.
            let mut extra = ExtraConsts::default();
            extra.insert(nat_id.0, std::rc::Rc::new(ExtraConst(None, rt.host.exts.retired_objects.clone())));
            let imported = imported_projection(super::Env::of(env_priv.borrow()).unwrap());
            let erased_consts = constants_object_with_extra(&rt.host.exts, 0, &rt.host.exts.added_at, imported, Some(extra));
            let env_erased_priv = with_env_constants(&mut rt.host.exts, rt.tasks.owner_id(), env_priv.borrow(), erased_consts);
            let mut env_erased_pub = env_erased_priv.borrow().copy_ctor();
            env_erased_pub.set_scalar_field::<u8>(13, 0, 1);
            assert_eq!(call_contains(rt, &env_erased_priv, &nat_name, 1), 0);
            assert_eq!(call_contains(rt, &env_erased_pub, &nat_name, 1), 0);
            // Original environments still hit cleanly.
            assert_eq!(call_contains(rt, &env_priv, &nat_name, 1), 1);
            assert_eq!(call_contains(rt, &env_pub, &nat_name, 1), 1);

            // Real Lean `asyncConstsMap` (`has_lean_async(env) == true` via `Lean.Environment.addConstAsync`):
            // imported hits stay fast, Lean-only async constants are found, misses stay false,
            // repeated lookups against the same environment (hitting `checked_env` with `no_lean_async = false`)
            // remain exact, and an `extra` overlay erasing `Nat` still returns 0 while keeping async hits.
            let lean_async_name = Obj::<lean::Name>::of_str("ContainsTest.leanAsyncOnly").erase();
            let add_async_id = super::super::fun(rt, "Lean.Environment.addConstAsync");
            let add_async_fn: lean_rt::typed::Fun<(Obj, Obj, u8, Obj, u8, u8, lean_rt::typed::Erased), Obj> =
                rt.typed_fn(add_async_id);
            let async_io = rt.call_fn(
                add_async_fn,
                (env_priv.clone(), lean_async_name.clone(), 1, some_obj(Obj::scalar(1)), 1, 0, lean_rt::typed::Erased),
            ).unwrap();
            assert_eq!(async_io.borrow().obj_tag(), 0, "Lean.Environment.addConstAsync must succeed");
            let env_async_priv = async_io.borrow().field(0).field(0).to_owned();
            let mut env_async_pub = env_async_priv.borrow().copy_ctor();
            env_async_pub.set_scalar_field::<u8>(13, 0, 1);
            assert!(has_lean_async(super::Env::of(env_async_priv.borrow()).unwrap()),
                "addConstAsync mainEnv must report has_lean_async == true");
            assert!(has_lean_async(super::Env::of(env_async_pub.borrow()).unwrap()),
                "exporting view of addConstAsync mainEnv must report has_lean_async == true");

            for env_async in [&env_async_priv, &env_async_pub] {
                // Repeat twice on the same environment so the second call uses `checked_env` (`no_lean_async == false`).
                for _ in 0..2 {
                    assert_eq!(call_contains(rt, env_async, &nat_name, 1), 1);
                    assert_eq!(call_contains(rt, env_async, &lean_async_name, 1), 1);
                    assert_eq!(call_contains(rt, env_async, &missing_name, 1), 0);
                }
            }

            // `extra` overlay (from `constants_insert` / `Kernel.Environment.add`) on top of the Lean `asyncConstsMap`
            // environment: `no_extra == false` and `no_lean_async == false`, so repeated lookups exercise both the
            // overlay and Lean's `asyncConstsMap` fallback (Lean 4.37 `ConstMap.map₁` is an immutable `ImportedConsts`
            // radix trie and cannot erase imported constants).
            let extra_only_id = rt.elab().m.n("ContainsTest.extraOnly");
            let extra_only_name = Obj::<lean::Name>::of_str("ContainsTest.extraOnly").erase();
            let nat_ci = constant_info_in::<_, true>(&mut rt.host, nat_id).expect("Nat ConstantInfo").into_obj();
            let mut extra_async = ExtraConsts::default();
            extra_async.insert(extra_only_id.0, std::rc::Rc::new(ExtraConst(Some(nat_ci), rt.host.exts.retired_objects.clone())));
            let imported_async = imported_projection(super::Env::of(env_async_priv.borrow()).unwrap());
            let extra_async_consts = constants_object_with_extra(&rt.host.exts, 0, &rt.host.exts.added_at, imported_async, Some(extra_async));
            let env_async_extra_priv = with_env_constants(
                &mut rt.host.exts, rt.tasks.owner_id(), env_async_priv.borrow(), extra_async_consts,
            );
            let mut env_async_extra_pub = env_async_extra_priv.borrow().copy_ctor();
            env_async_extra_pub.set_scalar_field::<u8>(13, 0, 1);
            assert!(has_lean_async(super::Env::of(env_async_extra_priv.borrow()).unwrap()));
            for env_extra in [&env_async_extra_priv, &env_async_extra_pub] {
                for _ in 0..2 {
                    assert_eq!(call_contains(rt, env_extra, &nat_name, 1), 1);
                    assert_eq!(call_contains(rt, env_extra, &extra_only_name, 1), 1);
                    assert_eq!(call_contains(rt, env_extra, &lean_async_name, 1), 1);
                    assert_eq!(call_contains(rt, env_extra, &missing_name, 1), 0);
                }
            }
        });
    }).unwrap().join().unwrap();
}

#[test]
#[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
fn scoped_evaluation_checks_imported_callees_in_a_lane() {
    std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
        type Native = crate::meta::Meta;
        super::super::set_imports(&["Lean".into()]);
        let mut layer = super::super::Meta::<Native>::load().expect("meta image");
        let mut elab = Elab::new(Native::new(Store::empty(), Env::new(Vec::new()), Info::default()));
        elab.module = elab.m.n("Consumer");
        layer.rt.with_test_elab(&mut elab, |rt| {
            rt.host.exts.layer_for_lane();
            let module = rt.elab().module;
            let env = environment(rt, module).unwrap();
            let env = env.ref_handle();
            let decl = |rt: &mut Rt<H<Native>>, n: Ref<'_, lean::Name>| {
                let d = lean_rt::calls::find_ir_decl(rt, env.to_owned(), n.to_owned()).unwrap();
                d.borrow().get().unwrap().to_owned()
            };
            let root = Obj::<lean::Name>::of_str("Lean.IR.collectUsedDecls").persist();
            let f = rt.fun_id_of(root);
            let caller = decl(rt, root);
            let uses = lean_rt::calls::ir_uses(rt, env, caller.clone()).unwrap();
            let callee = uses.borrow().iter().find(|&m| rt.fun_id_of(m) != f).expect("a direct call");
            assert!(is_imported_for_eval(rt, env, callee).unwrap());
            let body = decl(rt, callee);
            let g = rt.fun_id_of(callee);
            // Model a runtime populated by a different environment. The caller
            // needs a private name, and the callee does only if its IR differs.
            let previous = caller.borrow().copy_ctor();
            rt.host.exts.resolved_ir.insert(f, previous.borrow().addr());
            rt.host.exts.resolved_ir.insert(g, body.borrow().addr());
            let first = load_reachable(rt, env, root).unwrap();
            assert!(!first.same(root));
            assert!(rt.host.exts.eval_scoped.contains_key(&(f, vec![caller.borrow().addr()])));
            let alternate = body.borrow().copy_ctor();
            rt.host.exts.resolved_ir.insert(g, alternate.borrow().addr());
            let second = load_reachable(rt, env, root).unwrap();
            assert!(!second.same(first));
            assert!(rt.host.exts.eval_scoped.contains_key(&(f, vec![caller.borrow().addr(), body.borrow().addr()])));
        });
    }).unwrap().join().unwrap();
}

#[test]
#[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
fn anonymous_async_extension_reads_accept_engine_states_in_lean_environments() {
    std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
        type Native = crate::meta::Meta;
        super::super::set_imports(&["Lean".into()]);
        let mut layer = super::super::Meta::<Native>::load().expect("meta image");
        let mut elab = Elab::new(Native::new(Store::empty(), Env::new(Vec::new()), Info::default()));
        layer.rt.with_test_elab(&mut elab, |rt| {
            let base = environment(rt, Name::ANON).unwrap();
            let kernel = super::Env::of(base.ref_handle()).unwrap().kernel();
            // The collections are Lean's. The extension states in the kernel environment are the engine's.
            let kernel = kernel.downcast::<lean::KernelEnvironment>().unwrap().to_owned();
            let env = lean_rt::calls::environment_of_kernel_env(rt, kernel).unwrap();
            let checked = super::Env::of(env.borrow()).unwrap();
            assert!(has_lean_async(checked));
            assert!(!lean_states(checked.exts()));

            for tag in ["Lean.defeqAttr", "Lean.backwardDefeqAttr"] {
                let init = super::super::fun(rt, tag);
                let attr = rt.call_objs(init, Vec::new()).unwrap();
                let ext = attr.borrow().field(1).field(0);
                let mode = ext.field(2);
                assert!(!mode.is_scalar());
                let expected = state_from_array(rt, ext, checked.exts()).unwrap();
                for suffix in ["", "._redArg"] {
                    let name = format!("_private.Lean.Environment.0.Lean.EnvExtension.getStateUnsafe{suffix}");
                    let f = super::super::fun(rt, &name);
                    let mut args = vec![
                        Value::Obj(Obj::scalar(0)),
                        Value::Obj(ext.to_owned()),
                        Value::Obj(env.clone()),
                        Value::Obj(mode.to_owned()),
                        Value::Obj(Obj::scalar(0)),
                        Value::Scalar(0),
                    ];
                    if suffix.is_empty() { args.insert(0, Value::Scalar(0)); }
                    let actual = rt.call_values(f, args).unwrap();
                    assert!(actual.borrow().same(expected.ref_handle()), "{tag} via {name}");
                }
            }
        });
    }).unwrap().join().unwrap();
}

#[test]
#[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
fn async_extension_reads_use_the_exported_constants_and_selected_task_states() {
    std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
        type Native = crate::meta::Meta;
        super::super::set_imports(&["Lean".into()]);
        let mut layer = super::super::Meta::<Native>::load().expect("meta image");
        let mut elab = Elab::new(Native::new(Store::empty(), Env::new(Vec::new()), Info::default()));
        layer.rt.with_test_elab(&mut elab, |rt| {
            let base = environment(rt, Name::ANON).unwrap();
            let kernel = super::Env::of(base.ref_handle()).unwrap().kernel();
            let env = lean_rt::calls::environment_of_kernel_env(rt, kernel.downcast().unwrap().to_owned()).unwrap();
            let init = super::super::fun(rt, "Lean.defeqAttr");
            let attr = rt.call_objs(init, Vec::new()).unwrap();
            let ext = attr.borrow().field(1).field(0);
            let mode = ext.field(2);
            let idx = ext_idx(ext);
            let reported = state_from_array(rt, ext, kernel.field(3)).unwrap();
            let local = reported.ref_handle().copy_ctor();
            let array = Obj::array((0..idx + 1).map(|_| local.clone()));
            // The private base has the declaration in its extra constants. The public base
            // can only find its extension states via the realization task.
            let name = Obj::<lean::Name>::of_str("Test.privateRealization");
            let ty = rt.elab().m.st().prop();
            let cv = Obj::ctor(0, [name.clone().erase(), Obj::scalar(0), expr(&mut rt.host, ty)], 0);
            let axiom = Obj::ctor(0, [cv], 1);
            let ci = Obj::ctor(0, [axiom], 0);
            let consts = constants_insert(rt, kernel.field(0), name.borrow().erase(), ci.borrow());
            let private = replace_field(kernel, 0, consts);
            let private = replace_field(private.borrow(), 3, array.clone());
            let public = replace_field(kernel, 3, array);
            let visibility = Obj::ctor(0, [private, public], 0);
            let mut env = replace_field(env.borrow().erase(), 0, visibility);
            let owner = rt.tasks.owner_id();
            let task = Obj::completed_task(kernel.field(3).to_owned(), owner);
            let info = async_constant_info(owner, &Constant::from(State::from(ci)));
            let mut entry = Obj::ctor(0, [info, some_obj(task), Obj::completed_task(Obj::scalar(0), owner)], 1);
            entry.set_scalar_field::<u8>(3, 0, 1);
            type Tree = Obj<lean::TreeImpl<lean::Name, Any>>;
            let all = Tree::inner(Obj::<lean_rt::view::Nat>::small(1), name.clone(), entry, Tree::leaf(), Tree::leaf());
            env.set(7, Obj::completed_task(all.erase(), owner));
            for exporting in [false, true] {
                env.set_scalar_field::<u8>(13, 0, exporting.into());
                let got = get_state_unsafe_in(rt, false, Ref::scalar(0), ext, env.clone(), mode, name.clone().erase(), 0).unwrap();
                assert!(got.borrow().same(if exporting { reported.ref_handle() } else { local.borrow() }));
            }
        });
    }).unwrap().join().unwrap();
}

#[test]
#[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
fn anonymous_async_read_checks_generation_before_accessing_external_states() {
    std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
        type Native = crate::meta::Meta;
        super::super::set_imports(&["Lean".into()]);
        let mut layer = super::super::Meta::<Native>::load().expect("meta image");
        let mut elab = Elab::new(Native::new(Store::empty(), Env::new(Vec::new()), Info::default()));
        layer.rt.with_test_elab(&mut elab, |rt| {
            let base = environment(rt, Name::ANON).unwrap();
            let kernel = super::Env::of(base.ref_handle()).unwrap().kernel();
            let env = lean_rt::calls::environment_of_kernel_env(rt, kernel.downcast().unwrap().to_owned()).unwrap();
            let mut env = env.borrow().erase().copy_ctor();
            env.set_scalar_field::<u8>(13, 1, 1);
            let init = super::super::fun(rt, "Lean.backwardDefeqAttr");
            let attr = rt.call_objs(init, Vec::new()).unwrap();
            let ext = replace_field(attr.borrow().field(1).field(0), 5, some_obj(Obj::scalar(0)));
            let mode = ext.borrow().field(2);
            let expected = state_from_array(rt, ext.borrow(), kernel.field(3)).unwrap();
            let default = expected.ref_handle().copy_ctor();
            let f = super::super::fun(rt, "_private.Lean.Environment.0.Lean.EnvExtension.getStateUnsafe._redArg");
            for recorded in [false, true] {
                let actual = rt.call_values(f, vec![
                    Value::Obj(default.clone()), Value::Obj(ext.clone()), Value::Obj(env.clone()),
                    Value::Obj(mode.to_owned()), Value::Obj(Obj::scalar(0)), Value::Scalar(recorded.into()),
                ]).unwrap();
                assert!(actual.borrow().same(if recorded { expected.ref_handle() } else { default.borrow() }));
            }
        });
    }).unwrap().join().unwrap();
}

#[test]
#[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
fn realize_const_replays_and_advances_aux_name_idx_after_core_state_rollback() {
    std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
        super::super::set_imports(&["Init".into()]);
        let mut st = Store::empty();
        let owner = st.names.of("RollbackTest.f");
        let key = st.names.of("RollbackTest.f.splitter");
        let prop = st.prop();
        let mut env = Env::new(vec![]);
        env.push(Const { name: owner, lparams: vec![], ty: prop, kind: Kind::Axiom, unsafe_: false });
        let mut elab = Elab::new(crate::meta::Meta::new(st, env, Info::default()));
        elab.in_file = true;
        elab.enable_realizations(owner);
        elab.aux_name_idx = 1;
        let mut meta = super::super::Meta::enter(&mut elab).expect("meta layer");
        let rt = &mut meta.rt;
        let module = rt.elab().module;
        let env0 = environment(rt, module).unwrap().ref_handle().to_owned();
        let core_ref = super::super::metam::testing::core_state(rt, env0.clone());
        let saved_core = rt.host.replace_core_state(Some(core_ref.clone()));

        // First realization adds `key` at epoch E1 and bumps `aux_name_idx` from 1 -> 2.
        rt.elab().realize_const(owner, key, |me| {
            let ty = me.m.st().prop();
            let c = Const { name: key, lparams: vec![], ty, kind: crate::env::Kind::Thm { value: ty.into(), all: crate::env::Block::Alone }, unsafe_: false };
            me.add_realized_const(owner, c)?;
            me.set_inline(key, 0);
            me.queue_realization_compile(vec![key], crate::elab::CompileErrors::Ignore, owner);
            Ok(())
        }).unwrap();
        assert_eq!(rt.elab().aux_name_idx, 2);
        assert!(!core_ref.borrow().with_value(rt, |st| hidden(rt, super::Env::lean(st.env()), key)));

        // Calling again without rollback does not advance `aux_name_idx` or re-run the closure.
        rt.elab().realize_const(owner, key, |_| panic!("on-branch realization must not re-run closure")).unwrap();
        assert_eq!(rt.elab().aux_name_idx, 2);

        // Roll back `Core.State.env` to `env0` (as `SavedState.restore` does inside `try`), hiding `key`
        // in Lean's environment while `hidden_constants` keeps it visible in `self.m`.
        update_state_environment(rt, core_ref.borrow(), |_, _| env0.clone()).unwrap();
        assert!(core_ref.borrow().with_value(rt, |st| hidden(rt, super::Env::lean(st.env()), key)));
        assert!(!rt.elab().contains_on_branch(key));

        // Second realization after rollback must replay `key` into `core_ref` AND advance `aux_name_idx` (2 -> 3)
        // without re-running the realization closure.
        rt.elab().realize_const(owner, key, |_| panic!("rolled-back realization replay must not re-run closure")).unwrap();
        assert_eq!(rt.elab().aux_name_idx, 3);
        assert!(!core_ref.borrow().with_value(rt, |st| hidden(rt, super::Env::lean(st.env()), key)));
        assert!(rt.elab().contains_on_branch(key));
        assert_eq!(rt.elab().memoized_realization(key).map(|r| r.consts.as_ref()), Some(&[key][..]));

        // A repeat at the new epoch does not advance again or re-run the closure.
        rt.elab().realize_const(owner, key, |_| panic!("post-replay realization must not re-run closure")).unwrap();
        assert_eq!(rt.elab().aux_name_idx, 3);

        rt.host.replace_core_state(saved_core);

        // Now simulate the Lean frame finishing with its environment rolled back to `env0`:
        // `finish_environment` restores `exts.current_epoch` to `epoch0` and holds `key` off the
        // native branch while `CORE_STATE_ACTIVE` is false.
        let env0_state = State::of(env0.borrow());
        let epoch0 = super::Env::of(env0.borrow()).unwrap().epoch();
        super::super::frame::finish_environment(rt, &env0_state, env0.borrow(), epoch0).unwrap();
        assert!(rt.elab().command.held_realizations.contains_key(&key));
        assert!(rt.elab().compile_queue.is_empty());
        assert!(rt.elab().inline_marks.is_empty());
        assert!(!rt.elab().contains_on_branch(key));
        assert!(rt.host.exts.added_at.get(&key.0).is_some_and(|b| !rt.host.exts.sees_epoch(rt.host.exts.current_epoch, b.epoch)));

        // Speculative native replay rolled back by `restore_env` must keep `key` held off-branch.
        let saved_native = rt.elab().save_env();
        rt.elab().realize_const(owner, key, |_| panic!("speculative held replay must not re-run closure")).unwrap();
        assert!(rt.elab().contains_on_branch(key));
        assert_eq!(rt.elab().compile_queue.len(), 1);
        assert_eq!(rt.elab().inline_marks, [(key, 0, false)]);
        rt.elab().restore_env(&saved_native);
        assert!(rt.elab().compile_queue.is_empty());
        assert!(rt.elab().inline_marks.is_empty());
        assert!(rt.elab().command.held_realizations.contains_key(&key));
        assert!(!rt.elab().contains_on_branch(key));
        // Reset `aux_name_idx` back to 3 and roll back `exts.current_epoch` to `epoch0` before the kept replay.
        rt.elab().aux_name_idx = 3;
        super::super::frame::finish_environment(rt, &env0_state, env0.borrow(), epoch0).unwrap();

        // A subsequent native `realize_const` (with `CORE_STATE_ACTIVE == false`) must replay `key`
        // into `exts.current_epoch`, restore it onto `branch_realized`, and advance `aux_name_idx` (3 -> 4)
        // without re-running the realization closure.
        rt.elab().realize_const(owner, key, |_| panic!("held native replay must not re-run closure")).unwrap();
        assert_eq!(rt.elab().aux_name_idx, 4);
        assert!(rt.elab().contains_on_branch(key));
        assert!(rt.host.exts.added_at.get(&key.0).is_some_and(|b| rt.host.exts.sees_epoch(rt.host.exts.current_epoch, b.epoch)));

        // Repeating in native mode does not advance again or re-run the closure.
        rt.elab().realize_const(owner, key, |_| panic!("post-native-replay must not re-run closure")).unwrap();
        assert_eq!(rt.elab().aux_name_idx, 4);
        assert_eq!(rt.elab().compile_queue.len(), 1);
        assert_eq!(rt.elab().compile_queue[0].names, [key]);
        assert_eq!(rt.elab().inline_marks, [(key, 0, false)]);

        // Two-declaration parity check: even when a held entry was empty (no constants re-added to
        // `effects.consts`), `take_effects` drops held entries that were replayed onto `branch_realized`.
        // A second declaration (after `branch_realized` clears) must see `key` on-branch and not bump `aux_name_idx`.
        rt.elab().effects.consts.retain(|c| c.name != key);
        rt.elab().command.held_realizations.insert(key, Default::default());
        let _ = rt.elab().take_effects();
        assert!(!rt.elab().command.held_realizations.contains_key(&key));
        rt.elab().branch_realized.clear();
        assert!(rt.elab().contains_on_branch(key));
        rt.elab().realize_const(owner, key, |_| panic!("second declaration must not re-run or replay")).unwrap();
        assert_eq!(rt.elab().aux_name_idx, 4);

        drop(meta);
    }).unwrap().join().unwrap();
}

#[test]
#[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
fn ignored_and_spec_cache_extension_names_are_registered() {
    std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
        type Native = crate::meta::Meta;
        super::super::set_imports(&["Lean".into()]);
        let mut layer = super::super::Meta::<Native>::load().expect("meta image");
        let mut elab = Elab::new(Native::new(Store::empty(), Env::new(Vec::new()), Info::default()));
        layer.rt.with_test_elab(&mut elab, |rt| {
            let mut len = 0;
            let mut map = rustc_hash::FxHashMap::default();
            sync_pext_names(rt, &mut len, &mut map).unwrap();
            let registered: rustc_hash::FxHashSet<&str> = map.values().map(|(s, _)| s.as_str()).collect();
            assert!(registered.contains(SPEC_CACHE_EXT), "missing registered extension: {SPEC_CACHE_EXT}");
            for &name in super::import_tests::VERIFIED_IGNORED_IMPORT_EXTS {
                assert!(ignores_imported_entries(name), "not ignored: {name}");
                assert!(registered.contains(name), "missing registered extension: {name}");
            }
        });
    }).unwrap().join().unwrap();
}

#[test]
#[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
fn sync_command_roots_and_resolve_preserve_heartbeats_with_prior_workspace_modules() {
    std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
        type Native = crate::meta::Meta;
        super::super::set_imports(&["Lean".into()]);
        let mut layer = super::super::Meta::<Native>::load().expect("meta image");
        let mut meta = Native::new(Store::empty(), Env::new(Vec::new()), Info::default());
        let mod_a = meta.n("ModA");
        let mod_b = meta.n("ModB");
        let c_a = meta.n("ModA.prior");
        let c_b = meta.n("ModB.local");
        let prop = meta.st.prop();
        let mk_const = |name| Const { name, lparams: vec![], ty: prop, kind: crate::env::Kind::Axiom, unsafe_: false };
        let mut modules = crate::modules::Modules::empty();
        let a_id = modules.add_module(mod_a, &[], false);
        modules.add_module(mod_b, &[(a_id, true, false, false)], false);
        meta.modules = Some(modules);
        meta.enter_module(mod_a);
        meta.add_const(mk_const(c_a), Exported::AsIs);
        meta.enter_module(mod_b);
        let mut elab = Elab::new(meta);
        elab.module = mod_b;
        layer.rt.with_test_elab(&mut elab, |rt| {
            let env = environment(rt, mod_b).unwrap();
            let gen0 = env.ref_handle().field(12).downcast::<lean_rt::view::Nat>().unwrap().to_machine::<usize>().unwrap();
            assert_eq!(gen0, 0, "prior workspace module constants must not bump constGen");
            let synced = sync_command_roots(rt, mod_b, env.clone());
            assert!(synced.ref_handle().same(env.ref_handle()), "sync_command_roots must not allocate at local_len == 0");

            let ln_a = super::super::syntax::lean_name_owned(&mut rt.host, c_a);
            assert_eq!(native_const_added_gen(rt, env.ref_handle(), ln_a.borrow().erase()).unwrap(), 0);

            rt.elab().m.add_const(mk_const(c_b), Exported::AsIs);
            let synced1 = sync_command_roots(rt, mod_b, env.clone());
            let gen1 = synced1.ref_handle().field(12).downcast::<lean_rt::view::Nat>().unwrap().to_machine::<usize>().unwrap();
            assert_eq!(gen1, 1);
            let ln_b = super::super::syntax::lean_name_owned(&mut rt.host, c_b);
            assert_eq!(native_const_added_gen(rt, synced1.ref_handle(), ln_b.borrow().erase()).unwrap(), 1);

            // `Host::resolve` on an uncached module must not populate `exts.envs` or leak entries into
            // `async_views`/`versions`/`checked_views`/`realizations`, and must reuse `resolve_env` across calls.
            rt.host.exts.clear_envs();
            let before = (
                rt.host.exts.async_views.len(),
                rt.host.exts.versions.len(),
                rt.host.exts.checked_views.len(),
                rt.host.exts.realizations.retained_contexts(),
            );
            let missing1 = rt.fun_id_of(Obj::<lean::Name>::of_str("NoSuchDeclForResolveTest1").borrow());
            let _ = <H<Native> as lean_rt::interp::Host>::resolve(rt, missing1).unwrap();
            assert!(!rt.host.exts.envs.contains_key(&mod_b.0));
            let first_resolve_addr = rt.host.exts.resolve_env.as_ref().expect("resolve_env cached").1.addr();
            let missing2 = rt.fun_id_of(Obj::<lean::Name>::of_str("NoSuchDeclForResolveTest2").borrow());
            let _ = <H<Native> as lean_rt::interp::Host>::resolve(rt, missing2).unwrap();
            assert!(!rt.host.exts.envs.contains_key(&mod_b.0));
            assert_eq!(rt.host.exts.resolve_env.as_ref().expect("resolve_env reused").1.addr(), first_resolve_addr);
            let after = (
                rt.host.exts.async_views.len(),
                rt.host.exts.versions.len(),
                rt.host.exts.checked_views.len(),
                rt.host.exts.realizations.retained_contexts(),
            );
            assert_eq!(before, after, "resolve_environment must leave no entries behind in exts");
        });
    }).unwrap().join().unwrap();
}
