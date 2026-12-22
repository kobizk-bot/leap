#![forbid(unsafe_code)]
use crate::elab::lean_meta::lend::Lend as _;
use super::*;
use lean_rt::typed::Value;
use crate::elab::Elab;
use crate::env::{Env, Store};
use crate::info::Info;

/// The one declaration of context `m`.
fn declaration(m: Ref<'_, lean::MetavarContext>) -> Ref<'_, lean::MetavarDecl> {
    let mut entries = Vec::new();
    super::super::phm::phm_all(m.decls(), &mut entries);
    assert_eq!(entries.len(), 1);
    entries[0].1
}

/// Synchronize the engine with context `m`.
fn sync_to<C: Core>(rt: &mut Rt<MetaHost<C>>, m: Ref<'_, lean::MetavarContext>) -> R<()> {
    sync(rt, m)
}

/// `m` with declaration `decl` under `name`, inserted by Lean's `PersistentHashMap.insert`.
fn with_decl<C: Core>(rt: &mut Rt<MetaHost<C>>, m: Ref<'_, lean::MetavarContext>, name: Ref<'_, lean::Name>, decl: Obj<lean::MetavarDecl>) -> Obj<lean::MetavarContext> {
    let f = rt.host.sync.f;
    let beq = rt.call_objs(f.beq_mvar, Vec::new()).unwrap();
    let hash = rt.call_objs(f.hash_mvar, Vec::new()).unwrap();
    let map = rt.call_objs(
        f.phm_insert,
        vec![
            Obj::scalar(0),
            Obj::scalar(0),
            beq,
            hash,
            m.decls().to_owned().erase(),
            name.to_owned().erase(),
            decl.erase(),
        ],
    ).unwrap();
    let mut m = m.to_owned().into_mut();
    m.set_decls(map.downcast().unwrap());
    m.into_obj()
}

#[test]
fn context_maps_release_each_owned_reference_at_declaration_end() {
    use lean_rt::view::Opt;
    let mut sync = Sync::<crate::meta::Meta>::new(Fns::default());
    // A `LocalContext` with one declaration slot, in its `decls` array's tail.
    let x = Obj::<lean::Name>::of_str("x");
    let decl = Obj::<lean::LocalDecl>::cdecl(Obj::small(0), x.clone(), x, Obj::<lean::Expr>::bvar_impl(0, Obj::small(0)), 0, 0);
    let slot = Obj::<Opt<lean::LocalDecl>>::some(decl);
    let decls = Obj::<lean::PersistentArray<Opt<lean::LocalDecl>>>::new(
        Obj::<lean::PersistentArrayNode<Opt<lean::LocalDecl>>>::node(Obj::<Array<_>>::empty()),
        Obj::<Array<_>>::array_of(std::iter::once(slot.clone())), Obj::small(1), 5, Obj::small(0));
    let lctx = Obj::<lean::LocalContext>::new(super::super::metam::testing::empty_map(), decls, Obj::<lean::TreeImpl<_, _>>::leaf());
    let (s, none) = (slot.borrow(), Obj::<Opt<lean::LocalDecl>>::none());
    sync.cache_context(lctx.borrow(), Ctx(1));
    assert_eq!(sync.converted_prefix(&[s]), Some((1, Ctx(1))));
    assert_eq!(sync.converted_prefix(&[s, s]), Some((1, Ctx(1))));
    assert_eq!(sync.converted_prefix(&[none.borrow(), s]), None);
    assert!(!lctx.is_exclusive(), "the reverse map holds the context");
    sync.cache_context(lctx.borrow(), Ctx(2));
    assert_eq!(sync.locals.ctx_of[&lctx.borrow().addr()].1, Ctx(2));
    sync.locals.lctx_of.insert(2, lctx.clone());
    let local = |name| Obj::<lean::LocalDecl>::cdecl(Obj::small(1), Obj::of_str(name), Obj::of_str(name),
        Obj::<lean::Expr>::bvar_impl(0, Obj::small(0)), 0, 0);
    let outer_decl = local("y");
    sync.locals.matched.insert(2, outer_decl.clone());
    let caller = sync.suspend_command();
    assert!(sync.locals.matched.is_empty());
    let inner_decl = local("z");
    sync.locals.matched.insert(2, inner_decl.clone());
    assert_eq!(sync.converted_prefix(&[s]), None);
    let nested = lctx.clone().into_mut().into_obj();
    sync.cache_context(nested.borrow(), Ctx(3));
    sync.locals.lctx_of.insert(3, nested.clone());
    assert_eq!(sync.converted_prefix(&[s]), Some((1, Ctx(3))));
    sync.install_command(caller);
    assert!(inner_decl.is_exclusive());
    assert!(sync.locals.matched[&2].borrow().same(outer_decl.borrow()));
    assert!(nested.is_exclusive(), "the nested command releases both context maps");
    assert_eq!(sync.converted_prefix(&[s]), Some((1, Ctx(2))));
    assert!(!lctx.is_exclusive(), "the caller still owns its projections");
    sync.end_declaration();
    assert!(outer_decl.is_exclusive());
    assert!(lctx.is_exclusive(), "ending the declaration releases both maps' references");
    assert!(sync.locals.ctx_of.is_empty());
    assert_eq!(sync.converted_prefix(&[s]), None);
    sync.end_declaration();
    assert!(lctx.is_exclusive());
}

#[test]
fn collect_locals_reclaims_unreferenced_lean_contexts_and_keeps_engine_caches() {
    use lean_rt::view::Opt;
    let mut sync = Sync::<crate::meta::Meta>::new(Fns::default());
    let mk_decl = |name: &str| {
        let n = Obj::<lean::Name>::of_str(name);
        Obj::<lean::LocalDecl>::cdecl(Obj::small(0), n.clone(), n, Obj::<lean::Expr>::bvar_impl(0, Obj::small(0)), 0, 0)
    };
    let mk_lctx = |decl: &Obj<lean::LocalDecl>| {
        let slot = Obj::<Opt<lean::LocalDecl>>::some(decl.clone());
        let decls = Obj::<lean::PersistentArray<Opt<lean::LocalDecl>>>::new(
            Obj::<lean::PersistentArrayNode<Opt<lean::LocalDecl>>>::node(Obj::<Array<_>>::empty()),
            Obj::<Array<_>>::array_of(std::iter::once(slot.clone())), Obj::small(1), 5, Obj::small(0));
        let lctx = Obj::<lean::LocalContext>::new(super::super::metam::testing::empty_map(), decls, Obj::<lean::TreeImpl<_, _>>::leaf());
        (slot, lctx)
    };
    let mk_inst = |name: &str| {
        Obj::<lean::LocalInstance>::new(Obj::<lean::Name>::of_str(name), Obj::<lean::Expr>::bvar_impl(0, Obj::small(0)))
    };

    // 1. Lean-side context held only by `ctx_of`: swept from `ctx_of`, `by_last_slot`, and `matched`.
    let dead_decl = mk_decl("dead");
    let (dead_slot, dead_lctx) = mk_lctx(&dead_decl);
    let dead_addr = dead_lctx.borrow().addr();
    let dead_slot_addr = dead_slot.borrow().addr();
    sync.cache_context(dead_lctx.borrow(), Ctx(1));
    sync.locals.matched.insert(1, dead_decl.clone());
    drop((dead_decl, dead_slot, dead_lctx));

    // 2. Lean-side context still held externally: survives in `ctx_of`, `by_last_slot`, and `matched`.
    let live_decl = mk_decl("live");
    let (live_slot, live_lctx) = mk_lctx(&live_decl);
    let live_addr = live_lctx.borrow().addr();
    sync.cache_context(live_lctx.borrow(), Ctx(2));
    sync.locals.matched.insert(2, live_decl.clone());

    // 3. Engine-side context held by `lctx_of` + `converted` + `insts_of`: kept hot even after external drop.
    let eng_decl = mk_decl("engine");
    let (eng_slot, eng_lctx) = mk_lctx(&eng_decl);
    let eng_addr = eng_lctx.borrow().addr();
    sync.locals.converted.push(Converted { lctx: eng_lctx.clone() });
    sync.locals.converted_step.insert((None, 3, crate::name::Name(3), crate::expr::BI::Default), 0);
    sync.locals.converted_ctx.insert(3, Some(0));
    sync.locals.lctx_of.insert(3, eng_lctx.clone());
    sync.cache_context(eng_lctx.borrow(), Ctx(3));
    sync.locals.matched.insert(3, eng_decl.clone());
    let eng_insts = Obj::<Array<lean::LocalInstance>>::array_of(std::iter::once(mk_inst("EngInst")));
    sync.locals.insts_of.insert(3, eng_insts);
    drop((eng_decl, eng_slot, eng_lctx));

    sync.collect_locals();

    assert!(!sync.locals.ctx_of.contains_key(&dead_addr));
    assert!(!sync.locals.by_last_slot.contains_key(&dead_slot_addr));
    assert!(!sync.locals.matched.contains_key(&1));

    assert!(sync.locals.ctx_of.contains_key(&live_addr));
    assert!(sync.locals.matched.contains_key(&2));
    assert_eq!(sync.converted_prefix(&[live_slot.borrow()]), Some((1, Ctx(2))));

    assert!(sync.locals.ctx_of.contains_key(&eng_addr));
    assert!(sync.locals.lctx_of.contains_key(&3));
    assert_eq!(sync.locals.converted.len(), 1);
    assert!(sync.locals.insts_of.contains_key(&3));
    assert!(sync.locals.matched.contains_key(&3));
    assert_eq!(sync.locals.collected_at, 2);
    assert_eq!(sync.locals.matched_collected_at, 2);

    drop((live_decl, live_slot, live_lctx));
    sync.end_declaration();
    assert_eq!(sync.locals.collected_at, 0);
    assert_eq!(sync.locals.matched_collected_at, 0);
}

#[test]
#[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
fn fresh_and_retyped_goal_tags_survive_round_trip() {
    std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(check_goal_tags).unwrap().join().unwrap();
}

fn check_goal_tags() {
    type Native = crate::meta::Meta;
    super::super::set_imports(&["Lean".into()]);
    let mut layer = super::super::Meta::<Native>::load().expect("LEAP_LEAN_PATH");
    let mut elab = Elab::new(Native::new(Store::empty(), Env::new(Vec::new()), Info::default()));
    layer.rt.with_test_elab(&mut elab, |rt| {
        let ty = rt.elab().m.st.prop();
        let level = rt.elab().m.st.lv.succ(crate::level::Level(0));
        let other_ty = rt.elab().m.st.sort(level);
        let name = Obj::<lean::Name>::of_str("tagTest.goal").persist();
        let tag = Obj::<lean::Name>::of_str("branch.x").persist();
        let base = initial(rt, &[]).unwrap();
        let f = rt.host.sync.f;
        let native_lctx = rt.elab().m.lctx();
        let lctx = lean_lctx(rt, native_lctx).unwrap();
        let native_lctx_i = rt.elab().m.lctx();
        let insts = lean_insts(rt, native_lctx_i).unwrap();
        let ty_obj = expr(&mut rt.host, ty);
        let fresh: Obj<lean::MetavarContext> = rt.call_values(
            f.add_mvar_decl,
            vec![
                Value::Obj(base.clone().erase()),
                Value::Obj(name.to_owned().erase()),
                Value::Obj(tag.to_owned().erase()),
                Value::Obj(lctx.erase()),
                Value::Obj(insts.erase()),
                Value::Obj(ty_obj),
                Value::Scalar(kind_byte(MKind::SyntheticOpaque)),
                Value::Obj(Obj::scalar(0)),
            ],
        ).unwrap().downcast().unwrap();
        sync_to(rt, fresh.borrow()).unwrap();
        let first = rt.host.hs.mvar_bindings()[&NameRef(name)];
        let x = rt.elab().n("branch.x");
        assert_eq!(rt.elab().m.mdecl(first).user_name, x);
        assert_eq!(rt.elab().m.mdecl(first).ty, ty);
        let first_version = rt.host.sync.versions.len() - 1;

        // Changing only the local context leaves both the target object and the goal ID intact.
        let local_name = rt.elab().n("p");
        let _local = rt.elab().m.push_local_raw(local_name, ty, None, crate::expr::BI::Default);
        let extended = rt.elab().m.lctx();
        let mut decl = declaration(fresh.borrow()).to_owned().into_mut();
        decl.set_lctx(lean_lctx(rt, extended).unwrap());
        let context_only = add_decl_of(fresh.clone(), name, decl.into_obj());
        sync_to(rt, context_only.borrow()).unwrap();
        assert_eq!(rt.elab().m.mdecl(first).lctx, extended);
        sync_to(rt, fresh.borrow()).unwrap();
        assert_eq!(rt.elab().m.mdecl(first).lctx, Ctx(0));
        drop(context_only);

        // Replace the type at the same Lean name and declaration index, as a restored context may do.
        let y = rt.elab().n("branch.y");
        let mut decl = declaration(fresh.borrow()).to_owned().into_mut();
        decl.set_user_name(super::super::syntax::lean_name_owned(&mut rt.host, y));
        decl.set_type(super::super::handles::term(&mut rt.host, other_ty));
        let changed = with_decl(rt, fresh.borrow(), name, decl.into_obj());
        // The declaration keeps the index the engine metavariable was made for: the same metavariable, redeclared in place.
        sync_to(rt, changed.borrow()).unwrap();
        let second = rt.host.hs.mvar_bindings()[&NameRef(name)];
        assert_eq!(second, first);
        assert_eq!(rt.elab().m.mdecl(second).user_name, y);
        assert_eq!(rt.elab().m.mdecl(second).ty, other_ty);

        // Re-emit native declarations into a new Lean context, rather than reusing Lean's original records.
        let goal = rt.elab().m.st.mvar(second);
        let round_trip = initial(rt, &[goal]).unwrap();
        assert_eq!(declaration(round_trip.borrow()).user_name().to_string(), "branch.y");
        assert!(declaration(round_trip.borrow()).index_().same(declaration(fresh.borrow()).index_()));
        restore_version(rt, first_version);
        assert_eq!(rt.host.hs.mvar_bindings()[&NameRef(name)], first);
        assert_eq!(rt.elab().m.mdecl(first).user_name, x);
        assert_eq!(rt.elab().m.mdecl(first).ty, ty);

        // Another index at the same name is another metavariable (a restarted name generator's): a new engine one.
        let mut decl = declaration(changed.borrow()).to_owned().into_mut();
        let index = decl.get().index_().small().expect("a small declaration index");
        decl.set_index(Obj::<Nat>::small(index + 1000));
        let other = with_decl(rt, changed.borrow(), name, decl.into_obj());
        sync_to(rt, other.borrow()).unwrap();
        let third = rt.host.hs.mvar_bindings()[&NameRef(name)];
        assert_ne!(third, first);
        assert_eq!(rt.elab().m.mdecl(third).user_name, y);
        drop((other, round_trip, changed, fresh, base));
        rt.host.sync.end_declaration();
        rt.host.hs.end_declaration();
    });
}

#[test]
#[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
fn binding_detects_replaced_local_declarations() {
    std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(check_binding_context).unwrap().join().unwrap();
}

fn check_binding_context() {
    type Native = crate::meta::Meta;
    super::super::set_imports(&["Lean".into()]);
    let mut layer = super::super::Meta::<Native>::load().expect("LEAP_LEAN_PATH");
    let mut elab = Elab::new(Native::new(Store::empty(), Env::new(Vec::new()), Info::default()));
    layer.rt.with_test_elab(&mut elab, |rt| {
        let f = rt.host.sync.f;
        let empty = rt.call_objs(f.lctx_empty, Vec::new()).unwrap();
        let id = Obj::<lean::Name>::of_str("bindingTest.x").persist();
        let user = Obj::<lean::Name>::of_str("x").persist();
        let prop = rt.elab().m.st.prop();
        let one = rt.elab().m.st.lv.succ(crate::level::Level(0));
        let ty0 = rt.elab().m.st.sort(one);
        let two = rt.elab().m.st.lv.succ(one);
        let ty1 = rt.elab().m.st.sort(two);
        let mut contexts = Vec::new();
        for ty in [ty0, ty1] {
            let ty = expr(&mut rt.host, ty);
            contexts.push(rt.call_values(
                f.mk_local_decl,
                vec![
                    Value::Obj(empty.clone()),
                    Value::Obj(id.to_owned().erase()),
                    Value::Obj(user.to_owned().erase()),
                    Value::Obj(ty),
                    Value::Scalar(0),
                    Value::Scalar(0),
                ],
            ).unwrap());
        }
        to_ctx(rt, contexts[0].borrow()).unwrap();
        let x = rt.host.hs.fvar_of[&NameRef(id)];
        // The same ID under another user name (`MVarId.rename`) is the same variable, named so in that context only.
        let ty = expr(&mut rt.host, ty0);
        let w = Obj::<lean::Name>::of_str("w").persist();
        let renamed = rt.call_values(
            f.mk_local_decl,
            vec![
                Value::Obj(empty.clone()),
                Value::Obj(id.to_owned().erase()),
                Value::Obj(w.to_owned().erase()),
                Value::Obj(ty),
                Value::Scalar(0),
                Value::Scalar(0),
            ],
        ).unwrap();
        let c = to_ctx(rt, renamed.borrow()).unwrap();
        let w_native = rt.elab().m.st.names.of("w");
        assert_eq!(rt.elab().m.ctx_named(c), vec![(x, w_native)]);
        assert_eq!(rt.elab().m.ctx_find_name(c, w_native), Some(x));
        let x_native = rt.elab().m.st.names.of("x");
        assert_eq!(rt.elab().m.fdecl(x).name, x_native);
        drop(renamed);
        // The same ID with another type (`replaceLocalDeclDefEq`) is another declaration in the replaced context.
        to_ctx(rt, contexts[1].borrow()).unwrap();
        let y = rt.host.hs.fvar_of[&NameRef(id)];
        assert_ne!(y, x);
        assert_eq!(rt.elab().m.fdecl(y).ty, ty1);
        // Expr.equal and Expr.eqv observe the FVarId of nested occurrences.
        let [left, right] = [x, y].map(|id| {
            let local = rt.elab().m.st.fvar(id);
            let app = rt.elab().m.st.app(local, prop);
            super::super::handles::term(&mut rt.host, app)
        });
        for binders in [true, false] {
            assert!(super::super::terms::expr_eq(rt, left.borrow(), right.borrow(), binders).unwrap());
        }
        let left_ctx = to_ctx(rt, contexts[0].borrow()).unwrap();
        let right_ctx = to_ctx(rt, contexts[1].borrow()).unwrap();
        let moved = FxHashMap::default();
        assert_eq!(to_expr_moved(rt, left_ctx, right.borrow().erase(), &moved).unwrap(), to_expr(&mut rt.host, left.borrow().erase()).unwrap());
        assert_eq!(to_expr_moved(rt, right_ctx, left.borrow().erase(), &moved).unwrap(), to_expr(&mut rt.host, right.borrow().erase()).unwrap());
        // Each context names its own declaration.
        to_ctx(rt, contexts[0].borrow()).unwrap();
        assert_eq!(rt.host.hs.fvar_of[&NameRef(id)], x);
        to_ctx(rt, contexts[1].borrow()).unwrap();
        assert_eq!(rt.host.hs.fvar_of[&NameRef(id)], y);
        // Binding in the replaced context abstracts over its domain.
        let fvar = rt.elab().m.st.fvar(y);
        let fvar = expr(&mut rt.host, fvar);
        let xs = Obj::array([fvar].into_iter());
        let body = expr(&mut rt.host, prop);
        let binding = rt.find_str("Lean.LocalContext.mkBinding").unwrap();
        let result = rt.call_values(
            binding,
            vec![
                Value::Scalar(0),
                Value::Obj(contexts[1].clone()),
                Value::Obj(xs),
                Value::Obj(body),
                Value::Scalar(1),
                Value::Scalar(1),
            ],
        ).unwrap();
        let result_expr = to_expr(&mut rt.host, result.borrow()).unwrap();
        assert!(matches!(rt.elab().m.st_ref().get(result_expr), E::Pi(_, _, domain, _) if domain == ty1));
        drop(result);

        let let_id = Obj::<lean::Name>::of_str("bindingTest.let").persist();
        let other = rt.elab().m.st.pi(crate::name::Name::ANON, crate::expr::BI::Default, prop, prop);
        let mut lets = Vec::new();
        for value in [prop, other] {
            let ty = expr(&mut rt.host, ty0);
            let value = expr(&mut rt.host, value);
            lets.push(rt.call_values(
                f.mk_let_decl,
                vec![
                    Value::Obj(empty.clone()),
                    Value::Obj(let_id.to_owned().erase()),
                    Value::Obj(user.to_owned().erase()),
                    Value::Obj(ty),
                    Value::Obj(value),
                    Value::Scalar(0),
                    Value::Scalar(0),
                ],
            ).unwrap());
        }
        to_ctx(rt, lets[0].borrow()).unwrap();
        to_ctx(rt, lets[1].borrow()).unwrap();
        let v = rt.host.hs.fvar_of[&NameRef(let_id)];
        assert_eq!(rt.elab().m.fdecl(v).val, Some(other));
        to_ctx(rt, lets[0].borrow()).unwrap();
        drop((contexts, lets, empty));
        rt.host.sync.end_declaration();
        rt.host.hs.end_declaration();
    });
}

#[test]
fn id_set_ranges_share_words_and_restore_membership() {
    let mut bitmap = IdSet::default();
    let mut expected = FxHashSet::default();
    for (start, end) in [(0, 0), (0, 63), (63, 64), (64, 65), (127, 257), (1023, 5000)] {
        for i in start..end { bitmap.insert(i); }
        expected.extend(start..end);
        assert_eq!(bitmap.len(), expected.len());
        let saved = bitmap.clone();
        for id in (0..5100).step_by(3) {
            assert_eq!(bitmap.remove(&id), expected.contains(&id));
        }
        for id in 0..5100 {
            assert_eq!(bitmap.contains(&id), expected.contains(&id) && id % 3 != 0);
            assert_eq!(saved.contains(&id), expected.contains(&id));
        }
        assert_eq!(bitmap.len(), expected.iter().filter(|&&id| id % 3 != 0).count());
        bitmap = saved;
    }
    let saved = bitmap.clone();
    for i in 0..65537 { bitmap.insert(i); }
    for id in [0, 63, 64, 4095, 4096, 65535, 65536] {
        assert!(bitmap.contains(&id));
        assert_eq!(saved.contains(&id), expected.contains(&id));
    }
    assert!(!bitmap.contains(&65537));
    assert_eq!(bitmap.len(), 65537);
    assert_eq!(saved.len(), expected.len());
}

/// A set starts at its lowest word: one made with a high ID holds no words below it, and lower IDs, ranges across its
/// start and removals keep membership and order.
#[test]
fn id_set_starts_at_its_lowest_word() {
    let mut set = IdSet::default();
    assert!(set.insert(1_000_000));
    assert_eq!(set.words.len(), 1);
    assert!(set.insert(999_000) && !set.insert(999_000));
    for i in 998_990..999_010 { set.insert(i); }
    assert!(set.insert(1_000_200));
    assert!(set.remove(&999_005) && !set.remove(&5) && !set.contains(&5));
    let mut want: Vec<u32> = (998_990..999_010).filter(|&i| i != 999_005).collect();
    want.extend([1_000_000, 1_000_200]);
    assert_eq!(set.iter().collect::<Vec<_>>(), want);
    assert_eq!(set.len(), want.len());
    assert!(want.iter().all(|i| set.contains(i)) && !set.contains(&999_005) && !set.contains(&1_000_201));
}

#[test]
fn id_set_inserts_and_iterates_in_order() {
    let mut set = IdSet::default();
    let ids = [5000u32, 3, 64, 0, 63, 129, 4999, 3];
    for &id in &ids {
        let fresh = !set.contains(&id);
        assert_eq!(set.insert(id), fresh);
    }
    let saved = set.clone();
    assert_eq!(set.iter().collect::<Vec<_>>(), vec![0, 3, 63, 64, 129, 4999, 5000]);
    assert_eq!(set.len(), 7);
    assert!(set.remove(&64));
    assert!(!set.remove(&64));
    assert!(!set.remove(&70000));
    assert!(set.insert(70000));
    assert_eq!(set.iter().collect::<Vec<_>>(), vec![0, 3, 63, 129, 4999, 5000, 70000]);
    assert_eq!(set.len(), 7);
    assert_eq!(saved.iter().collect::<Vec<_>>(), vec![0, 3, 63, 64, 129, 4999, 5000]);
    assert_eq!(IdSet::default().iter().count(), 0);
}

#[test]
#[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
fn declaration_indices_survive_partial_and_nested_projections() {
    std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
        type Native = crate::meta::Meta;
        super::super::set_imports(&["Lean".into()]);
        let mut layer = super::super::Meta::<Native>::load().expect("LEAP_LEAN_PATH");
        let mut elab = Elab::new(Native::new(Store::empty(), Env::new(Vec::new()), Info::default()));
        layer.rt.with_test_elab(&mut elab, |rt| {
            let hole = |m: &mut Native| {
                let u = m.new_lmvar();
                let ty = m.st.sort(u);
                m.new_mvar(ty, MKind::Natural)
            };
            let outer_hole = hole(&mut rt.elab().m);
            // The outer hole arrives with its index. The next native hole is undone before projection.
            rt.host.sync.expr_indices.set(0, 0);
            rt.host.sync.level_indices.set(0, 0);
            let saved = rt.elab().m.save();
            hole(&mut rt.elab().m);
            rt.elab().m.restore(saved);
            let saved_level_depth = rt.elab().m.enter_depth();
            let holes = [outer_hole, hole(&mut rt.elab().m)];
            let outer = initial(rt, &[holes[1]]).unwrap();
            for (index, native_id) in [(1, 2), (0, 0), (1, 2)] {
                let caller = rt.host.sync.suspend();
                let ctx = initial(rt, &[holes[index]]).unwrap();
                let c = ctx.borrow();
                let expr_decl = declaration(c);
                let key = &rt.host.hs.lmvar_name[&native_id];
                let id: Ref<'_, lean::Name> = key.name();
                let level_decl = super::super::phm::id_value(c.l_decls(), id).unwrap();
                let small = |n: Ref<'_, Nat>| n.small().unwrap();
                assert_eq!(meta_depth(c.depth()).unwrap(), 1);
                assert_eq!(small(expr_decl.depth()), index);
                assert_eq!(small(nat_field(level_decl, 0).unwrap()), index);
                assert_eq!(small(expr_decl.index_()), index);
                assert_eq!(small(nat_field(level_decl, 1).unwrap()), index);
                assert_eq!(small(c.mvar_counter()), 2);
                assert_eq!(small(c.lmvar_counter()), 2);
                drop(ctx);
                resume(rt, caller);
            }
            drop(outer);
            rt.elab().m.exit_depth(saved_level_depth);
        });
    }).unwrap().join().unwrap();
}

#[test]
#[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
fn read_only_writeback_follows_term_delayed_and_level_assignments_and_restores() {
    std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
        type Native = crate::meta::Meta;
        super::super::set_imports(&["Lean".into()]);
        let mut layer = super::super::Meta::<Native>::load().expect("LEAP_LEAN_PATH");
        let mut elab = Elab::new(Native::new(Store::empty(), Env::new(Vec::new()), Info::default()));
        let prop = elab.m.st.prop();
        let one = elab.m.st.lv.succ(crate::level::Level(0));
        let ty = elab.m.st.sort(one);
        let roots: Vec<_> = (0..3).map(|_| elab.m.new_mvar(ty, MKind::Natural)).collect();
        let ids: Vec<_> = roots.iter().map(|&e| match elab.m.st.get(e) { E::MVar(i) => i, _ => unreachable!() }).collect();
        let universe = elab.m.new_lmvar();
        let universe_id = match elab.m.st.lv.get(universe) { crate::level::LNode::MVar(i) => i, _ => unreachable!() };
        let sort = elab.m.st.sort(universe);
        layer.rt.with_test_elab(&mut elab, |rt| {
            let universe_name = super::super::handles::level_name(&mut rt.host, universe_id);
            let mut all = roots.clone(); all.push(sort);
            let base = initial(rt, &all).unwrap();
            let version = rt.host.sync.versions.len() - 1;
            let get_expr = super::super::fun(rt, "Lean.MetavarContext.getExprAssignmentCore?");
            let get_delayed = super::super::fun(rt, "Lean.MetavarContext.getDelayedMVarAssignmentCore?");
            let get_level = super::super::fun(rt, "Lean.getLevelMVarAssignmentExp");
            for kind in [0, 1, 2, 2, 0, 1] {
                restore_version(rt, version);
                for _ in 0..3 {
                    let quiet = write_back(rt, base.clone(), &[]).unwrap();
                    assert!(quiet.borrow().same(base.borrow()));
                }
                match kind {
                    0 => rt.elab().m.assign(ids[0], prop),
                    1 => rt.elab().m.assign_delayed(ids[1], Vec::new(), ids[2]),
                    _ => rt.elab().m.lassign_set(universe_id, crate::level::Level(0)),
                }
                let out = write_back(rt, base.clone(), &[]).unwrap();
                let (query, name) = match kind {
                    0 => (get_expr, mvar_name(&mut rt.host, ids[0]).erase()),
                    1 => (get_delayed, mvar_name(&mut rt.host, ids[1]).erase()),
                    _ => (get_level, universe_name.clone().erase()),
                };
                let value = rt.call_values(query, vec![Value::Obj(out.clone().erase()), Value::Obj(name)]).unwrap();
                let value = value.borrow().downcast::<Opt<Any>>().unwrap().to_owned();
                let value = value.borrow().get().expect("an assignment");
                match kind {
                    0 => assert_eq!(to_expr(&mut rt.host, value).unwrap(), prop),
                    1 => assert!(lean_rt::name::eq(value.field(1).downcast().unwrap(), mvar_name(&mut rt.host, ids[2]).borrow())),
                    _ => assert_eq!(super::super::handles::to_level(&mut rt.host, value).unwrap(), crate::level::Level(0)),
                }
            }
            drop(base);
            rt.host.sync.end_declaration();
            rt.host.hs.end_declaration();
        });
    }).unwrap().join().unwrap();
}

#[test]
#[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
fn lazy_native_terms_declare_reachable_universes_before_returning_to_lean() {
    std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
        type Native = crate::meta::Meta;
        super::super::set_imports(&["Lean".into()]);
        let mut layer = super::super::Meta::<Native>::load().expect("LEAP_LEAN_PATH");
        let mut elab = Elab::new(Native::new(Store::empty(), Env::new(Vec::new()), Info::default()));
        layer.rt.with_test_elab(&mut elab, |rt| {
            let empty = initial(rt, &[]).unwrap();
            let u = rt.elab().m.new_lmvar();
            let sort = rt.elab().m.st.sort(u);
            assert!(rt.host.sync.inputs.ids.is_empty());
            let ctx = hand_over(rt, empty, &[sort]).unwrap();
            assert_eq!(rt.host.sync.versions.last().unwrap().lmvars.len(), 1);
            let returned = expr(&mut rt.host, sort);
            let level = super::super::handles::proj(rt, returned.borrow(), 0).unwrap().to_owned();
            let name = super::super::handles::proj(rt, level.borrow(), 0).unwrap().to_owned();
            let f = rt.find_str("Lean.MetavarContext.getLevelDecl").unwrap();
            let decl = rt.call_objs(f, vec![ctx.clone().erase(), name]).unwrap();
            assert!(!decl.borrow().is_scalar());
            drop((decl, level, returned));
            // A metavariable's type and its assignment can expose universes without projecting their handles.
            let v = rt.elab().m.new_lmvar();
            let ty = rt.elab().m.st.sort(v);
            let term = rt.elab().m.new_mvar(ty, MKind::Natural);
            let ctx = hand_over(rt, ctx, &[term]).unwrap();
            assert_eq!(rt.host.sync.versions.last().unwrap().lmvars.len(), 2);
            let w = rt.elab().m.new_lmvar();
            let crate::level::LNode::MVar(i) = rt.elab().m.st.lv.get(u) else { unreachable!() };
            rt.elab().m.lassign_set(i, w);
            let ctx = hand_over(rt, ctx, &[]).unwrap();
            assert_eq!(rt.host.sync.versions.last().unwrap().lmvars.len(), 3);
            drop(ctx);
        });
    }).unwrap().join().unwrap();
}

#[test]
#[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
fn released_sync_contexts_are_collected_and_pinned_contexts_restore() {
    std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
        type Native = crate::meta::Meta;
        super::super::set_imports(&["Lean".into()]);
        let mut layer = super::super::Meta::<Native>::load().expect("LEAP_LEAN_PATH");
        let mut elab = Elab::new(Native::new(Store::empty(), Env::new(Vec::new()), Info::default()));
        let prop = elab.m.st.prop();
        let one = elab.m.st.lv.succ(crate::level::Level(0));
        let ty = elab.m.st.sort(one);
        let root = elab.m.new_mvar(ty, MKind::Natural);
        let E::MVar(id) = elab.m.st.get(root) else { unreachable!() };
        layer.rt.with_test_elab(&mut elab, |rt| {
            let base = initial(rt, &[root]).unwrap();
            let pinned = rt.host.sync.versions.len() - 1;
            // Retain the base checkpoint just as a callback holding a version index does.
            let pin = base.clone();
            rt.elab().m.assign(id, prop);
            let assigned = write_back(rt, base, &[root]).unwrap();
            let released = rt.host.sync.versions.len() - 1;
            let other = rt.elab().m.new_mvar(ty, MKind::Natural);
            let mut current = hand_over(rt, assigned, &[other]).unwrap();
            // Cross the periodic collection boundary while Lean retains a rollback checkpoint.
            for _ in 0..4096 { current = hand_over(rt, current, &[]).unwrap(); }
            assert!(rt.host.sync.versions[pinned].point.is_some());
            assert!(rt.host.sync.versions[released].point.is_none());
            assert!(rt.host.sync.versions[released].obj.is_none());
            assert!(rt.host.sync.versions.last().unwrap().point.is_some());
            restore_version(rt, pinned);
            assert!(rt.elab().m.assignment(id).is_none());
            drop((current, pin));
            rt.host.sync.end_declaration();
            rt.host.hs.end_declaration();
        });
    }).unwrap().join().unwrap();
}

#[test]
#[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
fn undeclared_variables_translate_and_are_declared_in_place() {
    std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
        type Native = crate::meta::Meta;
        super::super::set_imports(&["Lean".into()]);
        let mut layer = super::super::Meta::<Native>::load().expect("LEAP_LEAN_PATH");
        let mut elab = Elab::new(Native::new(Store::empty(), Env::new(Vec::new()), Info::default()));
        layer.rt.with_test_elab(&mut elab, |rt| {
            let f = rt.host.sync.f;
            // A free variable Lean code made (`withLocalDecl`) that no context the engine was given declares.
            let id = Obj::<lean::Name>::of_str("_uniq.4242").persist();
            let lean_fvar = rt.call_objs(rt.host.hs.expr_ctor[1], vec![id.to_owned().erase()]).unwrap();
            let e = to_expr(&mut rt.host, lean_fvar.borrow()).unwrap();
            let E::FVar(x) = rt.elab().m.st_ref().get(e) else { panic!("a free variable") };
            assert_eq!(rt.elab().m.fdecl(x).home, crate::meta::UNDECLARED);
            // Looking its declaration up is Lean's error, under Lean's display of the variable.
            match rt.elab().m.infer(e) {
                Err(ex) if ex.is_error() => assert_eq!(ex.error_msg().unwrap().native_text(), "unknown free variable `_fvar.4242`"),
                r => panic!("{r:?}"),
            }
            // It is Lean's variable back: its ID names it.
            assert_eq!(rt.host.hs.fvar_name.get(&x).map(|name| name.name().addr()), Some(id.addr()));
            // A context declaring it gives the same engine variable its declaration.
            let empty = rt.call_objs(f.lctx_empty, Vec::new()).unwrap();
            let user = Obj::<lean::Name>::of_str("h").persist();
            let prop = rt.elab().m.st.prop();
            let ty = expr(&mut rt.host, prop);
            let l = rt.call_values(
                f.mk_local_decl,
                vec![
                    Value::Obj(empty),
                    Value::Obj(id.to_owned().erase()),
                    Value::Obj(user.to_owned().erase()),
                    Value::Obj(ty),
                    Value::Scalar(0),
                    Value::Scalar(0),
                ],
            ).unwrap();
            let c = to_ctx(rt, l.borrow()).unwrap();
            assert_eq!(rt.elab().m.ctx_fvars(c), vec![x]);
            assert_eq!(rt.elab().m.fdecl(x).ty, prop);
            let prior = rt.elab().m.lctx;
            rt.elab().m.lctx = c;
            assert_eq!(rt.elab().m.infer(e).ok(), Some(prop));
            rt.elab().m.lctx = prior;
            drop((l, lean_fvar));
            rt.host.sync.end_declaration();
            rt.host.hs.end_declaration();
        });
    }).unwrap().join().unwrap();
}

/// Whether `a` and `b` are the same Lean value: scalars and names equal, strings equal, arrays and constructors
/// field by field (a constructor's first scalar byte too: the metavariable kind).
fn same_value(a: Ref<'_>, b: Ref<'_>) -> bool {
    if a.same(b) { return true; }
    if a.is_scalar() || b.is_scalar() { return false; }
    match (a.object_kind(), b.object_kind()) {
        (ObjKind::String, ObjKind::String) => a.str() == b.str(),
        (ObjKind::Array, ObjKind::Array) => {
            a.array_size() == b.array_size() && (0..a.array_size()).all(|i| same_value(a.array_get(i), b.array_get(i)))
        }
        (ObjKind::Ctor(ta), ObjKind::Ctor(tb)) if ta == tb => {
            let n = a.num_objs();
            n == b.num_objs()
                && a.scalars().len() == b.scalars().len()
                && (0..n).all(|i| same_value(a.field(i), b.field(i)))
                && (a.scalars().is_empty() || a.scalars()[0] == b.scalars()[0])
        }
        _ => false,
    }
}

#[test]
#[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
fn native_metavariable_context_updates_match_lean() {
    std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(check_native_updates).unwrap().join().unwrap();
}

fn check_native_updates() {
    type Native = crate::meta::Meta;
    super::super::set_imports(&["Lean".into()]);
    let mut layer = super::super::Meta::<Native>::load().expect("LEAP_LEAN_PATH");
    let mut elab = Elab::new(Native::new(Store::empty(), Env::new(Vec::new()), Info::default()));
    layer.rt.with_test_elab(&mut elab, |rt| {
        let f = rt.host.sync.f;
        let base = initial(rt, &[]).unwrap();
        let native_lctx = rt.elab().m.lctx();
        let lctx = lean_lctx(rt, native_lctx).unwrap();
        let native_lctx_i = rt.elab().m.lctx();
        let insts = lean_insts(rt, native_lctx_i).unwrap();
        let prop_term = rt.elab().m.st.prop();
        let ty = super::super::handles::term(&mut rt.host, prop_term);
        let level = super::super::handles::level(&mut rt.host, crate::level::Level(0));
        let mut lean = base.clone().erase();
        let mut native = base;
        // Enough keys for the maps' inner nodes and collision-free paths of several levels.
        for i in 0..300usize {
            let id = Obj::<lean::Name>::of_str(&format!("native.mvar{i}")).persist();
            let user: Obj<lean::Name> = if i % 3 == 0 {
                Obj::scalar(0).downcast().unwrap()
            } else {
                Obj::<lean::Name>::of_str(&format!("user{}", i % 7)).persist().to_owned()
            };
            let kind = (i % 3) as u64;
            lean = rt.call_values(
                f.add_mvar_decl,
                vec![
                    Value::Obj(lean),
                    Value::Obj(id.to_owned().erase()),
                    Value::Obj(user.clone().erase()),
                    Value::Obj(lctx.clone().erase()),
                    Value::Obj(insts.clone().erase()),
                    Value::Obj(ty.clone().erase()),
                    Value::Scalar(kind),
                    Value::Obj(Obj::scalar(i % 2)),
                ],
            ).unwrap();
            let decl = expr_decl(user, lctx.clone(), insts.clone(), ty.clone(), kind as u8, i % 2, 0, i);
            native = add_expr_decl(native, id, decl);
            let lid = Obj::<lean::Name>::of_str(&format!("native.lmvar{i}")).persist();
            lean = rt.call_objs(f.add_lmvar_decl, vec![lean, lid.to_owned().erase()]).unwrap();
            native = add_level_decl(native, lid, 0, i);
            native = with_counters(native, i + 1, i + 1);
            if i % 2 == 0 {
                lean = rt.call_objs(f.assign, vec![lean, id.to_owned().erase(), ty.clone().erase()]).unwrap();
                native = assign_expr(native, id, ty.clone());
                lean = rt.call_objs(f.assign_level, vec![lean, lid.to_owned().erase(), level.clone().erase()]).unwrap();
                native = assign_level(native, lid, level.clone());
            }
            assert!(same_value(lean.borrow(), native.borrow().erase()), "contexts differ after update {i}");
        }
        drop((lean, native, lctx, insts, ty, level));
        rt.host.sync.end_declaration();
        rt.host.hs.end_declaration();
    });
}

/// A newer context Lean holds comes back with the engine's state after Lean restored an earlier one, also the
/// assignments of metavariables only the engine has, and back and forth.
#[test]
#[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
fn held_contexts_restore_after_an_earlier_one() {
    std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
        type Native = crate::meta::Meta;
        super::super::set_imports(&["Lean".into()]);
        let mut layer = super::super::Meta::<Native>::load().expect("LEAP_LEAN_PATH");
        let mut elab = Elab::new(Native::new(Store::empty(), Env::new(Vec::new()), Info::default()));
        let prop = elab.m.st.prop();
        let one = elab.m.st.lv.succ(crate::level::Level(0));
        let ty = elab.m.st.sort(one);
        let root = elab.m.new_mvar(ty, MKind::Natural);
        let E::MVar(id) = elab.m.st.get(root) else { unreachable!() };
        layer.rt.with_test_elab(&mut elab, |rt| {
            let base = initial(rt, &[root]).unwrap();
            rt.elab().m.assign(id, prop);
            let assigned = write_back(rt, base.clone(), &[root]).unwrap();
            let hidden = rt.elab().m.new_mvar(ty, MKind::Natural);
            let E::MVar(hidden) = rt.elab().m.st.get(hidden) else { unreachable!() };
            rt.elab().m.assign(hidden, prop);
            let newer = hand_over(rt, assigned, &[]).unwrap();
            for _ in 0..2 {
                sync(rt, base.borrow()).unwrap();
                assert_eq!((rt.elab().m.assignment(id), rt.elab().m.assignment(hidden)), (None, None));
                sync(rt, newer.borrow()).unwrap();
                assert_eq!((rt.elab().m.assignment(id), rt.elab().m.assignment(hidden)), (Some(prop), Some(prop)));
            }
            drop((base, newer));
            rt.host.sync.end_declaration();
        });
    }).unwrap().join().unwrap();
}

#[test]
#[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
fn imported_declarations_start_without_native_assignments() {
    std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
        type Native = crate::meta::Meta;
        super::super::set_imports(&["Lean".into()]);
        let mut layer = super::super::Meta::<Native>::load().expect("LEAP_LEAN_PATH");
        let mut elab = Elab::new(Native::new(Store::empty(), Env::new(Vec::new()), Info::default()));
        let prop = elab.m.st.prop();
        let one = elab.m.st.lv.succ(crate::level::Level(0));
        let ty = elab.m.st.sort(one);
        let mut new_id = || {
            let e = elab.m.new_mvar(ty, MKind::Natural);
            let E::MVar(id) = elab.m.st.get(e) else { unreachable!() };
            id
        };
        let (solved, delayed, pending) = (new_id(), new_id(), new_id());
        elab.m.assign(solved, prop);
        elab.m.assign_delayed(delayed, vec![], pending);
        layer.rt.with_test_elab(&mut elab, |rt| {
            let base = record_base(rt).unwrap();
            let solved_name = mvar_name(&mut rt.host, solved);
            let delayed_name = mvar_name(&mut rt.host, delayed);
            let imported = add_decl(rt, base, solved, 0).unwrap();
            let imported = add_decl(rt, imported, delayed, 1).unwrap();
            sync(rt, imported.borrow()).unwrap();
            let top = rt.host.sync.versions.last().unwrap();
            for (original, name) in [(solved, solved_name), (delayed, delayed_name)] {
                let id = rt.host.hs.mvar_bindings()[&NameRef(name.borrow())];
                assert_ne!(id, original);
                assert!(top.open.contains(&id));
                assert!(rt.host.elab_ref().m.assignment(id).is_none());
                assert!(rt.host.elab_ref().m.delayed(id).is_none());
            }
            assert_eq!(rt.elab().m.assignment(solved), Some(prop));
            assert!(rt.elab().m.delayed(delayed).is_some());
            drop(imported);
            rt.host.sync.end_declaration();
            rt.host.hs.end_declaration();
        });
    }).unwrap().join().unwrap();
}

/// `Version::declared` against the set of skipped metavariables it stands for, through the updates synchronization
/// and write-back make: a base that declares nothing, write-backs that declare what Lean's terms reach, and
/// synchronizations that declare what Lean declared, the metavariables they make included.
#[test]
fn declared_metavariables_stand_for_the_skipped_ones() {
    let mut state: u64 = 0x9E37_79B9_7F4A_7C15;
    let mut next = |n: u64| { state ^= state << 13; state ^= state >> 7; state ^= state << 17; state % n.max(1) };
    let (mut mvars, mut declared, mut skipped_ids) = (0usize, IdSet::default(), FxHashSet::default());
    for step in 0..4000 {
        let n = mvars + next(200) as usize;
        match next(4) {
            // `record_base`.
            0 => { declared = IdSet::default(); skipped_ids = (0..n as u32).collect(); }
            // `record_now`: the metavariables made since are skipped.
            1 => { skipped_ids.extend(mvars as u32..n as u32); }
            // `write_back`: the reached ones declared.
            2 => {
                skipped_ids.extend(mvars as u32..n as u32);
                for _ in 0..next(20) {
                    let j = next(n as u64) as u32;
                    declared.insert(j);
                    skipped_ids.remove(&j);
                }
            }
            // `sync`: imports declarations and may allocate placeholders for names in terms.
            _ => {
                skipped_ids.extend(mvars as u32..n as u32);
                for _ in 0..next(20) {
                    let j = next(n as u64) as u32;
                    declared.insert(j);
                    skipped_ids.remove(&j);
                }
                let made = n + next(30) as usize;
                for j in n as u32..made as u32 {
                    if next(2) == 0 { declared.insert(j); } else { skipped_ids.insert(j); }
                }
                mvars = made;
                assert!((0..mvars as u32 + 64).all(|j| skipped(mvars, &declared, j) == skipped_ids.contains(&j)), "step {step}");
                continue;
            }
        }
        mvars = n;
        assert!((0..mvars as u32 + 64).all(|j| skipped(mvars, &declared, j) == skipped_ids.contains(&j)), "step {step}");
    }
}

/// A native simp callback continues the last one's frame while the engine only grew since: its context has what the
/// engine assigned between the two and the declarations of the last one, the last context is no version of it, and
/// after a restore below the last version the callback has a frame of its own.
#[test]
#[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
fn callback_frames_continue_while_the_engine_grew() {
    std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
        type Native = crate::meta::Meta;
        super::super::set_imports(&["Lean".into()]);
        let mut layer = super::super::Meta::<Native>::load().expect("LEAP_LEAN_PATH");
        let mut elab = Elab::new(Native::new(Store::empty(), Env::new(Vec::new()), Info::default()));
        let prop = elab.m.st.prop();
        let one = elab.m.st.lv.succ(crate::level::Level(0));
        let ty = elab.m.st.sort(one);
        let id_of = |elab: &mut Elab<Native>, e: Expr| { let E::MVar(i) = elab.m.st.get(e) else { unreachable!() }; i };
        let first = elab.m.new_mvar(ty, MKind::Natural);
        let other = elab.m.new_mvar(ty, MKind::Natural);
        let (a, b) = (id_of(&mut elab, first), id_of(&mut elab, other));
        layer.rt.with_test_elab(&mut elab, |rt| {
            let has = |rt: &mut Rt<MetaHost<Native>>, m: Ref<'_, lean::MetavarContext>, field: usize, i: u32| {
                let name = mvar_name(&mut rt.host, i);
                super::super::phm::id_value::<Any>(m.erase().field(field).downcast().unwrap(), name.borrow()).is_some()
            };
            let outer = rt.host.sync.suspend();
            let c1 = callback_context(rt, &[first, other]).unwrap();
            assert!(!has(rt, c1.borrow(), mctx::EASSIGNMENT, a));
            sync(rt, c1.borrow()).unwrap();
            stash_callback(rt, outer);
            rt.elab().m.assign(a, prop);
            let outer = rt.host.sync.suspend();
            let c2 = callback_context(rt, &[first]).unwrap();
            assert!(has(rt, c2.borrow(), mctx::EASSIGNMENT, a), "the assignment the engine made between the callbacks");
            assert!(has(rt, c2.borrow(), mctx::DECLS, b), "the last callback's declaration");
            assert_eq!(rt.host.sync.versions.len(), 2);
            // Lean code that kept the last callback's context gives it as one made from nothing: the engine keeps its state.
            sync(rt, c1.borrow()).unwrap();
            assert_eq!(rt.elab().m.assignment(a), Some(prop));
            stash_callback(rt, outer);
            let saved = rt.elab().m.save();
            let third = rt.elab().m.new_mvar(ty, MKind::Natural);
            let c = id_of(rt.elab(), third);
            rt.elab().m.assign(c, prop);
            let outer = rt.host.sync.suspend();
            let c3 = callback_context(rt, &[third]).unwrap();
            assert!(has(rt, c3.borrow(), mctx::DECLS, b));
            stash_callback(rt, outer);
            rt.elab().m.restore(saved);
            let outer = rt.host.sync.suspend();
            let c4 = callback_context(rt, &[first]).unwrap();
            assert!(!has(rt, c4.borrow(), mctx::DECLS, b), "a frame of its own declares what its roots reach");
            assert!(has(rt, c4.borrow(), mctx::EASSIGNMENT, a));
            stash_callback(rt, outer);
            let scope = rt.elab().m.enter_depth_scope();
            let temporary = rt.elab().m.new_mvar(ty, MKind::Natural);
            let temporary_id = id_of(rt.elab(), temporary);
            let outer = rt.host.sync.suspend();
            let inner = callback_context(rt, &[temporary]).unwrap();
            assert!(has(rt, inner.borrow(), mctx::DECLS, temporary_id));
            stash_callback(rt, outer);
            rt.elab().m.exit_depth_scope(scope);
            let sibling = rt.elab().m.enter_depth_scope();
            let outer = rt.host.sync.suspend();
            let next = callback_context(rt, &[first]).unwrap();
            assert!(!has(rt, next.borrow(), mctx::DECLS, temporary_id), "sibling depth scopes do not share declarations");
            assert!(has(rt, next.borrow(), mctx::EASSIGNMENT, a));
            stash_callback(rt, outer);
            rt.elab().m.exit_depth_scope(sibling);
            drop((c1, c2, c3, c4, inner, next));

            let entry = initial(rt, &[first]).unwrap();
            let entry_addr = entry.borrow().addr();
            run_entered(rt, 0);
            let advanced = hand_over(rt, entry, &[first]).unwrap();
            drop(advanced);
            rt.host.sync.collect_versions();
            let resumed = run_left(rt, 0);
            assert_eq!(resumed.borrow().addr(), entry_addr, "the run keeps its entry context through version collection");
            drop(resumed);

            run_entered(rt, 1);
            let scope = rt.elab().m.enter_depth_scope();
            let (first_context, checkpoint) = run_callback_context(rt, 1, &[first]).unwrap();
            let made = rt.elab().m.new_mvar(ty, MKind::Natural);
            drop(hand_over(rt, first_context, &[made]).unwrap());
            run_callback_left(rt, 1, checkpoint, true);
            assert_eq!(rt.host.sync.depth, 0);
            let (continued, checkpoint) = run_callback_context(rt, 1, &[first]).unwrap();
            let sync_depth = rt.host.sync.depth;
            assert_eq!(sync_depth, rt.elab().m.mctx_depth() as usize,
                "continuing a callback's context at its current depth synchronizes the engine depth");
            drop(continued);
            run_callback_left(rt, 1, checkpoint, true);
            drop(run_left(rt, 1));
            rt.elab().m.exit_depth_scope(scope);

            rt.host.sync.end_declaration();
        });
    }).unwrap().join().unwrap();
}

/// While a `simp` callback runs, its entry version stays pinned across `collect_versions()` even if Lean
/// immediately derives a newer `MetavarContext` (dropping the entry object), saves that derived context,
/// advances further, and later restores it; both non-empty and empty callback entry contexts preserve
/// unprojected native metavariable assignments, and the entry version becomes collectible once the callback ends.
#[test]
#[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
fn callback_checkpoint_pins_unprojected_state_across_version_collection() {
    std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
        type Native = crate::meta::Meta;
        super::super::set_imports(&["Lean".into()]);
        let mut layer = super::super::Meta::<Native>::load().expect("LEAP_LEAN_PATH");
        let mut elab = Elab::new(Native::new(Store::empty(), Env::new(Vec::new()), Info::default()));
        let prop = elab.m.st.prop();
        let one = elab.m.st.lv.succ(crate::level::Level(0));
        let ty = elab.m.st.sort(one);
        let id_of = |el: &Elab<Native>, e: Expr| match el.m.st.get(e) { E::MVar(i) => i, _ => unreachable!() };
        layer.rt.with_test_elab(&mut elab, |rt| {
            let add_lean_mvar = |rt: &mut Rt<MetaHost<Native>>, m: Obj<lean::MetavarContext>, name_str: &str, idx: usize| {
                let lctx = lean_lctx(rt, Ctx(0)).unwrap();
                let insts = lean_insts(rt, Ctx(0)).unwrap();
                let lean_ty = super::super::boundary::lean_expr(&mut rt.host, ty);
                let name = Obj::<lean::Name>::of_str(name_str);
                let anon = super::super::syntax::lean_name_owned(&mut rt.host, crate::name::Name::ANON);
                let decl = expr_decl(anon, lctx, insts, lean_ty, 0, 0, 1, idx);
                let m = add_expr_decl(m, name.borrow(), decl);
                with_counters(m, idx + 1, 0)
            };

            // Case 1: non-empty callback entry context (`projected` written back, `unprojected` purely native).
            let outer_mv = rt.elab().m.new_mvar(ty, MKind::Natural);
            let _entry = initial(rt, &[outer_mv]).unwrap();
            run_entered(rt, 10);
            let scope = rt.elab().m.enter_depth_scope();
            let unprojected = rt.elab().m.new_mvar(ty, MKind::Natural);
            let projected = rt.elab().m.new_mvar(ty, MKind::Natural);
            let unprojected_id = id_of(rt.elab(), unprojected);
            let projected_id = id_of(rt.elab(), projected);
            rt.elab().m.assign(unprojected_id, prop);
            rt.elab().m.assign(projected_id, prop);
            let (cb_ctx, checkpoint) = run_callback_context(rt, 10, &[projected]).unwrap();
            let cb_idx = rt.host.sync.versions.len() - 1;
            // Lean derives `saved` and `later` from `cb_ctx` and drops `cb_ctx`.
            let saved = add_lean_mvar(rt, cb_ctx, "_uniq.9001", 100);
            let later = add_lean_mvar(rt, saved.clone(), "_uniq.9002", 101);
            sync(rt, later.borrow()).unwrap();
            rt.host.sync.collect_versions();
            assert!(rt.host.sync.versions[cb_idx].obj.is_some(), "active callback entry must survive version collection");
            // Lean restores `saved` (e.g., exiting `withoutModifyingElabMetaStateWithInfo`).
            sync(rt, saved.borrow()).unwrap();
            assert_eq!(rt.elab().m.assignment(unprojected_id), Some(prop), "unprojected native assignment must survive callback restore");
            assert_eq!(rt.elab().m.assignment(projected_id), Some(prop));
            run_callback_left(rt, 10, checkpoint, true);
            drop((saved, later));
            // Once the callback ends, its entry version is no longer pinned by the checkpoint.
            let after = rt.elab().m.new_mvar(ty, MKind::Natural);
            let _next = hand_over(rt, rt.host.sync.versions.last().unwrap().context().to_owned(), &[after]).unwrap();
            rt.host.sync.collect_versions();
            assert!(rt.host.sync.versions[cb_idx].obj.is_none(), "callback entry becomes collectible after run_callback_left");
            drop(run_left(rt, 10));
            rt.elab().m.exit_depth_scope(scope);
            rt.host.sync.end_declaration();
            rt.host.hs.end_declaration();

            // Case 2: empty-map callback entry (`initial(rt, &[])`, `roots = &[]`) with unprojected native assignment.
            let _empty_entry = initial(rt, &[]).unwrap();
            run_entered(rt, 11);
            let scope2 = rt.elab().m.enter_depth_scope();
            let unproj2 = rt.elab().m.new_mvar(ty, MKind::Natural);
            let unproj2_id = id_of(rt.elab(), unproj2);
            rt.elab().m.assign(unproj2_id, prop);
            let (cb_empty, checkpoint2) = run_callback_context(rt, 11, &[]).unwrap();
            let cb_empty_idx = rt.host.sync.versions.len() - 1;
            let saved2 = add_lean_mvar(rt, cb_empty, "_uniq.9101", 200);
            let later2 = add_lean_mvar(rt, saved2.clone(), "_uniq.9102", 201);
            sync(rt, later2.borrow()).unwrap();
            rt.host.sync.collect_versions();
            assert!(rt.host.sync.versions[cb_empty_idx].obj.is_some(), "empty-map callback entry must survive version collection");
            sync(rt, saved2.borrow()).unwrap();
            assert_eq!(rt.elab().m.assignment(unproj2_id), Some(prop), "unprojected native assignment must survive empty-map restore");
            run_callback_left(rt, 11, checkpoint2, true);
            drop((saved2, later2, run_left(rt, 11)));
            rt.elab().m.exit_depth_scope(scope2);
            rt.host.sync.end_declaration();
            rt.host.hs.end_declaration();
        });
    }).unwrap().join().unwrap();
}

/// A simp callback can inspect local types and let values even if its argument contains only a free variable.
#[test]
#[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
fn simp_callbacks_project_local_types_and_values() {
    std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
        use super::super::phm::id_value;
        type Native = crate::meta::Meta;
        super::super::set_imports(&["Lean".into()]);
        let mut layer = super::super::Meta::<Native>::load().expect("LEAP_LEAN_PATH");
        let mut elab = Elab::new(Native::new(Store::empty(), Env::new(Vec::new()), Info::default()));
        let prop = elab.m.st.prop();
        let one = elab.m.st.lv.succ(crate::level::Level(0));
        let ty = elab.m.st.sort(one);
        let mut hole = || {
            let e = elab.m.new_mvar(ty, MKind::Natural);
            let E::MVar(i) = elab.m.st.get(e) else { unreachable!() };
            (e, i)
        };
        let (a, i) = hole();
        let (b, j) = hole();
        let (extra, k) = hole();
        let (open, h) = hole();
        elab.m.assign(i, prop);
        layer.rt.with_test_elab(&mut elab, |rt| {
            let state = super::super::metam::testing::meta_state(rt, &[open]);
            let entry = state.borrow().with_value(rt, |st| st.mctx().to_owned());
            let outer = rt.elab().m.lctx();
            run_entered(rt, 1);
            let x = rt.elab().m.n("x");
            let local = rt.elab().m.push_local(x, a, None, crate::expr::BI::Default, false);
            let y = rt.elab().m.n("y");
            let binding = rt.elab().m.push_local(y, ty, Some(b), crate::expr::BI::Default, false);
            let names = [i, j, k].map(|idx| mvar_name(&mut rt.host, idx));
            let saved = rt.elab().m.save();
            rt.elab().m.assign(j, prop);
            let mut projected = None;
            for arg in [extra, local, local] {
                let (context, checkpoint) = run_callback_context(rt, 1, &[arg]).unwrap();
                for name in &names[..2] {
                    assert!(id_value(context.borrow().decls(), name.borrow()).is_some());
                    let value = id_value(context.borrow().e_assignment(), name.borrow()).unwrap();
                    assert_eq!(to_expr(&mut rt.host, value.erase()).unwrap(), prop);
                }
                assert_eq!(id_value(context.borrow().decls(), names[2].borrow()).is_some(), arg == extra);
                if arg == local {
                    let held = projected.get_or_insert_with(|| context.clone());
                    assert!(context.borrow().same(held.borrow()));
                    // Extending a reused projection and restoring it must reach the same native save point.
                    let index = rt.host.sync.versions.len() - 1;
                    let seq = rt.host.sync.versions[index].seq;
                    let child = with_depth(context.clone(), 1, 1);
                    sync(rt, child.borrow()).unwrap();
                    assert_eq!(rt.elab().m.mctx_depth(), 1);
                    assert_eq!(rt.host.sync.versions.len(), index + 2);
                    sync(rt, context.borrow()).unwrap();
                    assert_eq!(rt.host.sync.versions.len(), index + 1);
                    assert_eq!(rt.host.sync.versions[index].seq, seq);
                    assert_eq!(rt.elab().m.mctx_depth(), 0);
                    assert_eq!(rt.elab().m.assignment(j), Some(prop));
                }
                sync(rt, context.borrow()).unwrap();
                run_callback_left(rt, 1, checkpoint, true);
                rt.host.sync.collect_versions();
            }
            let previous = projected.as_ref().unwrap().borrow().addr();
            drop(projected);
            rt.elab().m.restore(saved);
            let (context, checkpoint) = run_callback_context(rt, 1, &[local]).unwrap();
            assert!(!rt.host.sync.held.contains_key(&previous), "a replaced projection retires with its last reader");
            assert!(id_value(context.borrow().decls(), names[1].borrow()).is_some());
            assert!(id_value(context.borrow().e_assignment(), names[1].borrow()).is_none());
            assert!(id_value(context.borrow().e_assignment(), names[0].borrow()).is_some());
            run_callback_left(rt, 1, checkpoint, true);
            let E::FVar(y) = rt.elab().m.st.get(binding) else { unreachable!() };
            rt.elab().m.set_local_type_value(y, ty, Some(extra));
            let (changed, checkpoint) = run_callback_context(rt, 1, &[local]).unwrap();
            assert!(id_value(changed.borrow().decls(), names[2].borrow()).is_some());
            assert!(id_value(changed.borrow().decls(), names[1].borrow()).is_none());
            let retained = context.borrow().addr();
            assert!(rt.host.sync.held.contains_key(&retained), "a caller can still restore the old context");
            drop(context);
            rt.host.sync.release_held(retained);
            assert!(!rt.host.sync.held.contains_key(&retained));
            run_callback_left(rt, 1, checkpoint, true);
            rt.elab().m.assign(h, prop);
            let name = mvar_name(&mut rt.host, h);
            let scope = rt.elab().m.enter_depth_scope();
            let (inner, checkpoint) = run_callback_context(rt, 1, &[local]).unwrap();
            assert_eq!(inner.borrow().depth().small(), Some(1));
            assert_eq!(inner.borrow().level_assign_depth().small(), Some(1));
            assert!(id_value(inner.borrow().decls(), names[2].borrow()).is_some());
            assert!(id_value(inner.borrow().e_assignment(), name.borrow()).is_some(), "an outer assignment reaches the inner callback");
            run_callback_left(rt, 1, checkpoint, true);
            assert_eq!(rt.host.sync.depth, 0);
            let (again, checkpoint) = run_callback_context(rt, 1, &[local]).unwrap();
            assert!(inner.borrow().same(again.borrow()), "callbacks at the same depth reuse the projection");
            assert_eq!(rt.host.sync.depth, 1);
            run_callback_left(rt, 1, checkpoint, true);
            let addr = inner.borrow().addr();
            publish_context(rt, state.borrow(), again).unwrap();
            drop(inner);
            rt.elab().m.exit_depth_scope(scope);
            let resumed = run_left(rt, 1);
            assert!(resumed.borrow().same(entry.borrow()));
            assert!(rt.host.sync.held.contains_key(&addr), "the state cell still holds the last callback context");
            publish_context(rt, state.borrow(), resumed).unwrap();
            assert!(!rt.host.sync.held.contains_key(&addr), "publishing the caller's context releases the projection");
            run_entered(rt, 1);
            rt.elab().m.set_lctx(outer);
            let (context, checkpoint) = run_callback_context(rt, 1, &[prop]).unwrap();
            assert!(names.iter().all(|n| id_value(context.borrow().decls(), n.borrow()).is_none()));
            run_callback_left(rt, 1, checkpoint, true);
            assert!(run_left(rt, 1).borrow().same(entry.borrow()));
            rt.host.sync.end_declaration();
        });
    }).unwrap().join().unwrap();
}

/// An isolated context reads its caller's indices and numbers only the declarations past them, in an overlay of its
/// own: the caller numbers its declarations afterwards as if the isolated context had not run.
#[test]
fn isolated_indices_leave_the_callers_numbering() {
    let mut caller = DeclarationIndices::default();
    assert_eq!(caller.reserve(3, 0, |_| false), 3);
    let mut isolated = caller.isolated(3, &crate::meta::Undone::default());
    assert_eq!(isolated.get(2), Some(2));
    assert_eq!(isolated.reserve(5, isolated.next, |id| id == 3), 4);
    assert_eq!((isolated.get(3), isolated.get(4)), (Some(2), Some(3)));
    isolated.set(1, 7);
    assert_eq!(isolated.get(1), Some(7));
    // The caller has none of the isolated context's indices.
    assert_eq!((caller.get(1), caller.get(3), caller.get(4)), (Some(1), None, None));
    assert_eq!(caller.reserve(5, 10, |_| false), 12);
    assert_eq!((caller.get(3), caller.get(4)), (Some(10), Some(11)));
}

/// Lean's empty context is one shared object that every independent `MetaM` run starts from (a reserved name's
/// realization, run again for a memoized one), so an empty version can be on the path when Lean goes on with a context
/// of an earlier lineage. Every context extends the empty one: the later context continues from the version it extends,
/// which keeps its metavariables as they were there, never from the empty one.
#[test]
#[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
fn the_shared_empty_context_is_a_branch_made_from_nothing() {
    std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
        type Native = crate::meta::Meta;
        super::super::set_imports(&["Lean".into()]);
        let mut layer = super::super::Meta::<Native>::load().expect("LEAP_LEAN_PATH");
        let mut elab = Elab::new(Native::new(Store::empty(), Env::new(Vec::new()), Info::default()));
        let prop = elab.m.st.prop();
        let one = elab.m.st.lv.succ(crate::level::Level(0));
        let ty = elab.m.st.sort(one);
        let id_of = |elab: &mut Elab<Native>, e: Expr| { let E::MVar(i) = elab.m.st.get(e) else { unreachable!() }; i };
        let root = elab.m.new_mvar(ty, MKind::Natural);
        let other = elab.m.new_mvar(ty, MKind::Natural);
        let (id, other) = (id_of(&mut elab, root), id_of(&mut elab, other));
        layer.rt.with_test_elab(&mut elab, |rt| {
            let base = initial(rt, &[root]).unwrap();
            rt.elab().m.assign(id, prop);
            let assigned = write_back(rt, base.clone(), &[root]).unwrap();
            let empty = rt.host.sync.f.empty_mctx();
            sync_to(rt, empty.borrow()).unwrap();
            sync_to(rt, assigned.borrow()).unwrap();
            sync_to(rt, empty.borrow()).unwrap();
            let name = mvar_name(&mut rt.host, id);
            let later = add_decl(rt, base.clone(), other, 1).unwrap();
            sync_to(rt, later.borrow()).unwrap();
            assert_eq!(rt.host.hs.known_mvar(name.borrow(), false), Some(id), "the metavariable keeps its binding");
            assert_eq!(rt.elab().m.assignment(id), None, "the context continues from the version before the assignment");
            drop((base, assigned, empty, later, name));
            rt.host.sync.end_declaration();
            rt.host.hs.end_declaration();
        });
    }).unwrap().join().unwrap();
}

/// A universe metavariable is its name, as an expression metavariable is: Lean declaring a name again after it went
/// back to a context without it (a restore retired the name's binding) gives the name its engine universe
/// metavariable again, which the engine's terms made through the name mention, and Lean's assignment reaches it.
#[test]
#[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
fn a_redeclared_universe_name_keeps_its_engine_metavariable() {
    std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
        type Native = crate::meta::Meta;
        super::super::set_imports(&["Lean".into()]);
        let mut layer = super::super::Meta::<Native>::load().expect("LEAP_LEAN_PATH");
        let mut elab = Elab::new(Native::new(Store::empty(), Env::new(Vec::new()), Info::default()));
        let one = elab.m.st.lv.succ(crate::level::Level(0));
        let ty = elab.m.st.sort(one);
        // A base that declares something: Lean going back to it is a restore, not a branch made from nothing.
        let root = elab.m.new_mvar(ty, MKind::Natural);
        layer.rt.with_test_elab(&mut elab, |rt| {
            let base = initial(rt, &[root]).unwrap();
            let name = Obj::<lean::Name>::of_str("lean.lmvar").persist();
            let declared = add_level_decl(base.clone(), name, 0, 0);
            sync_to(rt, declared.borrow()).unwrap();
            let j = rt.host.hs.lmvar_bindings()[&NameRef(name)];
            sync_to(rt, base.borrow()).unwrap();
            assert_eq!(rt.host.hs.retired_lmvar(name), Some(j), "going back to the base retires the name's binding");
            // The engine goes on making universe metavariables, so a fresh one for the name would not take its index.
            rt.elab().m.new_lmvar();
            let zero = super::super::handles::level(&mut rt.host, crate::level::Level(0));
            let again = assign_level(add_level_decl(base.clone(), name, 0, 0), name, zero);
            sync_to(rt, again.borrow()).unwrap();
            assert_eq!(rt.host.hs.lmvar_bindings()[&NameRef(name)], j, "the name keeps its engine universe metavariable");
            assert_eq!(rt.elab().m.lassignment(j), Some(crate::level::Level(0)), "Lean's assignment reaches it");
            drop((base, declared, again));
            rt.host.sync.end_declaration();
            rt.host.hs.end_declaration();
        });
    }).unwrap().join().unwrap();
}

/// Lean's `MVarId.assign` inserts into `eAssignment` without erasing `dAssignment` (for example in `grind` or error
/// recovery admitting a delayed goal). Synchronizing such a `MetavarContext` (such as from an `InfoTree` during
/// linting) keeps the direct assignment and ignores the shadowed delayed entry instead of trapping.
#[test]
#[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
fn sync_accepts_metavariable_with_both_direct_and_delayed_assignment() {
    std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
        type Native = crate::meta::Meta;
        super::super::set_imports(&["Lean".into()]);
        let mut layer = super::super::Meta::<Native>::load().expect("LEAP_LEAN_PATH");
        let mut elab = Elab::new(Native::new(Store::empty(), Env::new(Vec::new()), Info::default()));
        let prop = elab.m.st.prop();
        let one = elab.m.st.lv.succ(crate::level::Level(0));
        let ty = elab.m.st.sort(one);
        let mut new_id = || {
            let e = elab.m.new_mvar(ty, MKind::Natural);
            let E::MVar(id) = elab.m.st.get(e) else { unreachable!() };
            id
        };
        let (both, pending) = (new_id(), new_id());
        layer.rt.with_test_elab(&mut elab, |rt| {
            let base = record_base(rt).unwrap();
            let both_name = mvar_name(&mut rt.host, both);
            let pending_name = mvar_name(&mut rt.host, pending);
            let mc = add_decl(rt, base, both, 0).unwrap();
            let mc = add_decl(rt, mc, pending, 1).unwrap();
            let prop_lean = super::super::boundary::lean_expr(&mut rt.host, prop);
            let mc = assign_expr(mc, both_name.borrow(), prop_lean);
            let da = Obj::<lean::DelayedMetavarAssignment>::new(Obj::array_of(std::iter::empty()), pending_name.clone());
            let mc = assign_delayed(mc, both_name.borrow(), da);
            sync_to(rt, mc.borrow()).unwrap();
            let id = rt.host.hs.mvar_bindings()[&NameRef(both_name.borrow())];
            assert_eq!(rt.elab().m.assignment(id), Some(prop));
            assert!(rt.elab().m.delayed(id).is_none());
            drop((mc, both_name, pending_name));
            rt.host.sync.end_declaration();
            rt.host.hs.end_declaration();
        });
    }).unwrap().join().unwrap();
}

/// Converting a filtered-instance context extended with a fresh ordinary variable to a bare Lean `LocalContext`
/// and back via `to_ctx_typed` must rebuild with default local instances rather than reusing the filtered `home`.
#[test]
#[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
fn filtered_inst_context_roundtrip_restores_default_local_instances() {
    std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
        type Native = crate::meta::Meta;
        super::super::set_imports(&["Lean".into()]);
        let mut layer = super::super::Meta::<Native>::load().expect("LEAP_LEAN_PATH");
        let mut elab = Elab::new(Native::new(Store::empty(), Env::new(Vec::new()), Info::default()));
        let prop = elab.m.st.prop();
        let cls = elab.m.n("RoundtripCls");
        elab.m.env.push(crate::env::Const {
            name: cls,
            lparams: vec![],
            ty: prop,
            kind: crate::env::Kind::Axiom,
            unsafe_: false,
        });
        elab.m.info.classes.insert(cls, crate::info::ClassInfo::default());
        let cls_e = elab.m.st.cnst(cls, &[]);
        let inst_name = elab.m.n("inst");
        let x_name = elab.m.n("x");
        let fv_i = elab.m.push_local(inst_name, cls_e, None, crate::expr::BI::Inst, false);
        let id_i = elab.m.fvar_id(fv_i);
        let full = elab.m.lctx;
        let filtered = elab.m.ctx_filter_insts(full, &[]);
        elab.m.lctx = filtered;
        let fv_x = elab.m.push_local(x_name, prop, None, crate::expr::BI::Default, false);
        let id_x = elab.m.fvar_id(fv_x);
        let ext_filtered = elab.m.lctx;
        assert!(elab.m.is_custom_inst_ctx(ext_filtered));
        assert!(elab.m.ctx_insts(ext_filtered).is_empty());

        layer.rt.with_test_elab(&mut elab, |rt| {
            let l = lean_lctx(rt, ext_filtered).unwrap();
            let roundtrip = to_ctx_typed(rt, l.borrow()).unwrap();
            assert!(!rt.elab().m.is_custom_inst_ctx(roundtrip));
            assert_eq!(rt.elab().m.ctx_fvars(roundtrip), vec![id_i, id_x]);
            assert_eq!(rt.elab().m.ctx_insts(roundtrip), vec![id_i]);
            drop(l);
            rt.host.sync.end_declaration();
            rt.host.hs.end_declaration();
        });
    }).unwrap().join().unwrap();
}


/// Pre-frame erase and replace outside `simp`: `initial` sets `base_floor`, and erasing or replacing
/// a pre-frame assignment reconciles in place while keeping the original native metavariable ID.
#[test]
#[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
fn pre_frame_erase_and_replace_outside_simp_preserve_native_id() {
    std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
        type Native = crate::meta::Meta;
        super::super::set_imports(&["Lean".into()]);
        let mut layer = super::super::Meta::<Native>::load().expect("LEAP_LEAN_PATH");
        let mut elab = Elab::new(Native::new(Store::empty(), Env::new(Vec::new()), Info::default()));
        let prop = elab.m.st.prop();
        let one = elab.m.st.lv.succ(crate::level::Level(0));
        let type0 = elab.m.st.sort(one);
        let two = elab.m.st.lv.succ(one);
        let type1 = elab.m.st.sort(two);
        let mv = elab.m.new_mvar(type1, MKind::Natural);
        let E::MVar(mv_id) = elab.m.st.get(mv) else { unreachable!() };
        elab.m.assign(mv_id, prop);
        layer.rt.with_test_elab(&mut elab, |rt| {
            let entry = initial(rt, &[mv]).unwrap();
            let mv_name = mvar_name(&mut rt.host, mv_id);
            // Replace pre-frame assignment in Lean context.
            let lean_type0 = super::super::boundary::lean_expr(&mut rt.host, type0);
            let replaced = assign_expr(entry.clone(), mv_name.borrow(), lean_type0);
            sync_to(rt, replaced.borrow()).unwrap();
            assert_eq!(rt.host.hs.mvar_bindings()[&NameRef(mv_name.borrow())], mv_id);
            assert_eq!(rt.elab().m.assignment(mv_id), Some(type0));
            // Erase pre-frame assignment in Lean context.
            let erased = erase_field(replaced, mctx::EASSIGNMENT, mv_name.borrow());
            sync_to(rt, erased.borrow()).unwrap();
            assert_eq!(rt.host.hs.mvar_bindings()[&NameRef(mv_name.borrow())], mv_id);
            assert_eq!(rt.elab().m.assignment(mv_id), None);
            drop((entry, erased, mv_name));
            rt.host.sync.end_declaration();
            rt.host.hs.end_declaration();
        });
    }).unwrap().join().unwrap();
}

/// Equal rebuilt assignment (fresh constructor object) after a newer hidden native write keeps the hidden write
/// AND sets `hs.lean_assigned_values`, while a binder-only change (`fun x => x` -> `fun y => y`) is NOT dropped.
#[test]
#[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
fn equal_rebuilt_assignment_preserves_hidden_write_and_binder_change_is_applied() {
    std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
        type Native = crate::meta::Meta;
        super::super::set_imports(&["Lean".into()]);
        let mut layer = super::super::Meta::<Native>::load().expect("LEAP_LEAN_PATH");
        let mut elab = Elab::new(Native::new(Store::empty(), Env::new(Vec::new()), Info::default()));
        let prop = elab.m.st.prop();
        let one = elab.m.st.lv.succ(crate::level::Level(0));
        let type0 = elab.m.st.sort(one);
        let nx = elab.m.st.names.str(crate::name::Name::ANON, "x");
        let ny = elab.m.st.names.str(crate::name::Name::ANON, "y");
        let b0 = elab.m.st.bvar(0);
        let lam_x = elab.m.st.lam(nx, crate::expr::BI::Default, prop, b0);
        let lam_y = elab.m.st.lam(ny, crate::expr::BI::Default, prop, b0);
        let pi_ty = elab.m.st.pi(nx, crate::expr::BI::Default, prop, prop);
        layer.rt.with_test_elab(&mut elab, |rt| {
            let m1 = rt.elab().m.new_mvar(pi_ty, MKind::Natural);
            let E::MVar(m1_id) = rt.elab().m.st.get(m1) else { unreachable!() };
            rt.elab().m.assign(m1_id, lam_x);
            let entry = initial(rt, &[m1]).unwrap();
            let m1_name = mvar_name(&mut rt.host, m1_id);
            // Make a newer hidden native write not projected into `entry`.
            let hidden = rt.elab().m.new_mvar(type0, MKind::Natural);
            let E::MVar(hidden_id) = rt.elab().m.st.get(hidden) else { unreachable!() };
            rt.elab().m.assign(hidden_id, prop);
            assert!(!rt.host.hs.lean_assigned_values);

            // Rebuild an EQUAL constructor `fun x : Prop => x` (not an external handle).
            let lean_prop = super::super::boundary::lean_expr(&mut rt.host, prop);
            let lean_b0 = super::super::terms::mk_bvar(rt, 0).unwrap();
            let lean_nx = super::super::syntax::lean_name_owned(&mut rt.host, nx);
            let lean_lam_x = super::super::terms::mk_binding(rt, 6, lean_nx, lean_prop.clone(), lean_b0.clone(), 0).unwrap();
            assert!(!lean_lam_x.borrow().is_external());
            let rebuilt = assign_expr(entry.clone(), m1_name.borrow(), lean_lam_x);
            sync_to(rt, rebuilt.borrow()).unwrap();
            // Hidden native write must survive AND `lean_assigned_values` must be flipped on!
            assert_eq!(rt.elab().m.assignment(hidden_id), Some(prop), "equal rebuilt assignment must not roll back hidden native write");
            assert!(rt.host.hs.lean_assigned_values, "equal constructor replacement must set lean_assigned_values");

            // Now replace with binder-only change `fun y : Prop => x` (`lam_y`).
            let lean_ny = super::super::syntax::lean_name_owned(&mut rt.host, ny);
            let lean_lam_y = super::super::terms::mk_binding(rt, 6, lean_ny, lean_prop, lean_b0, 0).unwrap();
            let renamed = assign_expr(rebuilt.clone(), m1_name.borrow(), lean_lam_y);
            sync_to(rt, renamed.borrow()).unwrap();
            assert_eq!(rt.elab().m.assignment(m1_id), Some(lam_y), "binder-only change must NOT be treated as equal");
            drop((entry, rebuilt, renamed, m1_name));
            rt.host.sync.end_declaration();
            rt.host.hs.end_declaration();
        });
    }).unwrap().join().unwrap();
}

/// A held sibling created after a reused floor entry's `seq` (but BEFORE the callback started) must be
/// blocked by the call watermark (`sync.seq` at call start), never restored below the callback's floor.
#[test]
#[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
fn reused_floor_watermark_blocks_earlier_held_sibling() {
    std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
        type Native = crate::meta::Meta;
        super::super::set_imports(&["Lean".into()]);
        let mut layer = super::super::Meta::<Native>::load().expect("LEAP_LEAN_PATH");
        let mut elab = Elab::new(Native::new(Store::empty(), Env::new(Vec::new()), Info::default()));
        let prop = elab.m.st.prop();
        let one = elab.m.st.lv.succ(crate::level::Level(0));
        let type0 = elab.m.st.sort(one);
        let two = elab.m.st.lv.succ(one);
        let type1 = elab.m.st.sort(two);
        layer.rt.with_test_elab(&mut elab, |rt| {
            let m0 = rt.elab().m.new_mvar(type1, MKind::Natural);
            let E::MVar(m0_id) = rt.elab().m.st.get(m0) else { unreachable!() };
            let v0 = initial(rt, &[m0]).unwrap();
            let m0_name = mvar_name(&mut rt.host, m0_id);

            // Create a sibling `sib` extending `v0` (seq > v0.seq), sync it, then roll back to `v0`
            // so `sib` lands in `sync.held` with `sib.seq > v0.seq`.
            let lean_prop = super::super::boundary::lean_expr(&mut rt.host, prop);
            let sib = assign_expr(v0.clone(), m0_name.borrow(), lean_prop);
            sync_to(rt, sib.borrow()).unwrap();
            sync_to(rt, v0.borrow()).unwrap();
            assert!(rt.host.sync.held.contains_key(&sib.borrow().addr()), "sibling must be in held");

            // Now enter a simp run and start a callback that reuses `v0` at top (same point!).
            run_entered(rt, 20);
            let scope = rt.elab().m.enter_depth_scope();
            let hidden = rt.elab().m.new_mvar(type1, MKind::Natural);
            let E::MVar(hidden_id) = rt.elab().m.st.get(hidden) else { unreachable!() };
            rt.elab().m.assign(hidden_id, type0);
            let (cb_ctx, ckpt) = run_callback_context(rt, 20, &[]).unwrap();

            // Inside the callback, Lean passes `sib` (from `held`, `sib.seq > floor.seq` but `< watermark`).
            // It MUST NOT restore `sib` from `held` (which would wipe `hidden_id := type0`)!
            sync_to(rt, sib.borrow()).unwrap();
            assert!(rt.host.sync.versions.last().unwrap().clamped, "pre-call held sibling must be clamped");
            assert_eq!(rt.elab().m.assignment(hidden_id), Some(type0), "watermark must block pre-call held sibling");
            assert_eq!(rt.elab().m.assignment(m0_id), Some(prop), "sib's assignment must still be reconciled");
            // Restoring back to `cb_ctx` releases the clamped sibling without colliding with the original entry in `held`.
            sync_to(rt, cb_ctx.borrow()).unwrap();
            assert!(rt.host.sync.held.contains_key(&sib.borrow().addr()));

            run_callback_left(rt, 20, ckpt, true);
            drop((cb_ctx, sib, v0, m0_name));
            drop(run_left(rt, 20));
            rt.elab().m.exit_depth_scope(scope);
            rt.host.sync.end_declaration();
            rt.host.hs.end_declaration();

            // Floor at index 0 (`initial(rt, &[])`) with an earlier held sibling must also clamp and never collide in `held`.
            let v_zero = initial(rt, &[]).unwrap();
            let sib0 = with_depth(v_zero.clone(), 1, 1);
            sync_to(rt, sib0.borrow()).unwrap();
            sync_to(rt, v_zero.borrow()).unwrap();
            assert!(rt.host.sync.held.contains_key(&sib0.borrow().addr()));
            run_entered(rt, 22);
            let (cb0, ckpt0) = run_callback_context(rt, 22, &[]).unwrap();
            assert_eq!(rt.host.sync.floor().0, 0, "call floor sits at index 0");
            sync_to(rt, sib0.borrow()).unwrap();
            assert!(rt.host.sync.versions.last().unwrap().clamped, "pre-call held sibling over floor 0 must be clamped");
            sync_to(rt, cb0.borrow()).unwrap();
            assert!(rt.host.sync.held.contains_key(&sib0.borrow().addr()));
            run_callback_left(rt, 22, ckpt0, true);
            drop((cb0, sib0, v_zero));
            drop(run_left(rt, 22));
            rt.host.sync.end_declaration();
            rt.host.hs.end_declaration();
        });
    }).unwrap().join().unwrap();
}

/// Detached `MetaM` runs (both completely empty and nonzero-counter) inside a map-empty-floor callback
/// must preserve newer hidden native state, AND both the newer branch and the empty floor must remain restorable.
#[test]
#[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
fn detached_metam_on_empty_floor_preserves_hidden_writes_and_restores_both_branches() {
    std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
        type Native = crate::meta::Meta;
        super::super::set_imports(&["Lean".into()]);
        let mut layer = super::super::Meta::<Native>::load().expect("LEAP_LEAN_PATH");
        let mut elab = Elab::new(Native::new(Store::empty(), Env::new(Vec::new()), Info::default()));
        let prop = elab.m.st.prop();
        let one = elab.m.st.lv.succ(crate::level::Level(0));
        let type0 = elab.m.st.sort(one);
        let two = elab.m.st.lv.succ(one);
        let type1 = elab.m.st.sort(two);
        layer.rt.with_test_elab(&mut elab, |rt| {
            let add_lean_mvar = |rt: &mut Rt<MetaHost<Native>>, m: Obj<lean::MetavarContext>, name_str: &str, idx: usize| {
                let lctx = lean_lctx(rt, Ctx(0)).unwrap();
                let insts = lean_insts(rt, Ctx(0)).unwrap();
                let lean_ty = super::super::boundary::lean_expr(&mut rt.host, type1);
                let name = Obj::<lean::Name>::of_str(name_str);
                let anon = super::super::syntax::lean_name_owned(&mut rt.host, crate::name::Name::ANON);
                let decl = expr_decl(anon, lctx, insts, lean_ty, 0, 0, 1, idx);
                let m = add_expr_decl(m, name.borrow(), decl);
                with_counters(m, idx + 1, 0)
            };

            let _entry = initial(rt, &[]).unwrap();
            run_entered(rt, 21);
            let scope = rt.elab().m.enter_depth_scope();
            let hidden = rt.elab().m.new_mvar(type1, MKind::Natural);
            let E::MVar(hidden_id) = rt.elab().m.st.get(hidden) else { unreachable!() };
            rt.elab().m.assign(hidden_id, prop);
            let (cb_empty, ckpt) = run_callback_context(rt, 21, &[]).unwrap();

            // Build a newer branch `branch` extending `cb_empty` with a new assignment `b_name := type0`.
            let branch0 = add_lean_mvar(rt, cb_empty.clone(), "_uniq.7100", 10);
            let b_name = Obj::<lean::Name>::of_str("_uniq.7100");
            let lean_type0 = super::super::boundary::lean_expr(&mut rt.host, type0);
            let branch = assign_expr(branch0, b_name.borrow(), lean_type0);
            sync_to(rt, branch.borrow()).unwrap();
            let b_id = rt.host.hs.mvar_bindings()[&NameRef(b_name.borrow())];
            assert_eq!(rt.elab().m.assignment(b_id), Some(type0));
            assert_eq!(rt.elab().m.assignment(hidden_id), Some(prop));

            // Case A: detached `MetaM` with empty maps (fresh empty context).
            let detached_empty = rt.host.sync.f.empty_mctx();
            sync_to(rt, detached_empty.borrow()).unwrap();
            assert_eq!(rt.elab().m.assignment(hidden_id), Some(prop), "detached empty MetaM must preserve hidden native write");

            // Case B: detached `MetaM` with nonzero counters (fresh mvar from empty context).
            let detached_nz = add_lean_mvar(rt, detached_empty.clone(), "_uniq.7200", 0);
            sync_to(rt, detached_nz.borrow()).unwrap();
            assert_eq!(rt.elab().m.assignment(hidden_id), Some(prop), "detached nonzero MetaM must preserve hidden native write");

            // Restore the newer branch `branch`: its assignment AND hidden write must both be present!
            sync_to(rt, branch.borrow()).unwrap();
            assert_eq!(rt.elab().m.assignment(b_id), Some(type0), "newer branch must remain restorable after detached MetaM");
            assert_eq!(rt.elab().m.assignment(hidden_id), Some(prop));

            // Restore the empty floor `cb_empty`: `b_id` must be undone while `hidden_id` survives!
            sync_to(rt, cb_empty.borrow()).unwrap();
            assert_eq!(rt.elab().m.assignment(hidden_id), Some(prop), "empty floor restore must preserve hidden write");

            run_callback_left(rt, 21, ckpt, true);
            drop((cb_empty, branch, detached_empty, detached_nz, b_name));
            drop(run_left(rt, 21));
            rt.elab().m.exit_depth_scope(scope);
            rt.host.sync.end_declaration();
            rt.host.hs.end_declaration();
        });
    }).unwrap().join().unwrap();
}

/// Declaration removal (`decls.erase` + `lDecls.erase`) leaves both variables undeclared and unassignable,
/// `write_back` / `add_levels` do not re-export them, and re-declaring restores assignability.
#[test]
#[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
fn decl_removal_blocks_assign_and_writeback_until_redeclared() {
    std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
        type Native = crate::meta::Meta;
        super::super::set_imports(&["Lean".into()]);
        let mut layer = super::super::Meta::<Native>::load().expect("LEAP_LEAN_PATH");
        let mut elab = Elab::new(Native::new(Store::empty(), Env::new(Vec::new()), Info::default()));
        let one = elab.m.st.lv.succ(crate::level::Level(0));
        let u = elab.m.new_lmvar();
        let LNode::MVar(u_id) = elab.m.st.lv.get(u) else { unreachable!() };
        let sort_u = elab.m.st.sort(u);
        let mv = elab.m.new_mvar(sort_u, MKind::Natural);
        let E::MVar(mv_id) = elab.m.st.get(mv) else { unreachable!() };
        layer.rt.with_test_elab(&mut elab, |rt| {
            let entry = initial(rt, &[mv]).unwrap();
            let mv_name = mvar_name(&mut rt.host, mv_id);
            let u_name = super::super::handles::level_name(&mut rt.host, u_id);
            let orig_decl = super::super::phm::id_value(entry.borrow().decls(), mv_name.borrow()).unwrap().to_owned();
            let orig_ldecl = super::super::phm::id_value(entry.borrow().l_decls(), u_name.borrow()).unwrap().to_owned();

            // Erase both declarations from the context.
            let erased = erase_field(entry.clone(), mctx::DECLS, mv_name.borrow());
            let erased = erase_field(erased, mctx::LDECLS, u_name.borrow());
            sync_to(rt, erased.borrow()).unwrap();
            assert!(!rt.elab().m.mdecl(mv_id).declared());
            assert!(!rt.elab().m.is_assignable(mv_id));
            assert!(!rt.elab().m.is_lassignable(u_id));
            assert!(rt.elab().m.is_level_defeq(u, one).is_err());

            // Calling `write_back` after another native allocation must NOT re-export erased `u` or `mv`.
            let prop_ty = rt.elab().m.st.prop();
            let other = rt.elab().m.new_mvar(prop_ty, MKind::Natural);
            let wb = write_back(rt, erased.clone(), &[other]).unwrap();
            assert!(super::super::phm::id_value(wb.borrow().decls(), mv_name.borrow()).is_none(), "write_back must not re-export erased expr mvar");
            assert!(super::super::phm::id_value(wb.borrow().l_decls(), u_name.borrow()).is_none(), "write_back must not re-export erased level mvar");

            // Re-declaring both restores native declaration and assignability.
            let mut redecl = add_expr_decl(wb, mv_name.borrow(), orig_decl).into_mut();
            redecl.update_l_decls(|map| insert_map(map, IdKeys, u_name.clone(), orig_ldecl));
            let redecl = redecl.into_obj();
            sync_to(rt, redecl.borrow()).unwrap();
            assert!(rt.elab().m.mdecl(mv_id).declared());
            assert!(rt.elab().m.is_assignable(mv_id));
            assert!(rt.elab().m.is_lassignable(u_id));
            assert!(rt.elab().m.is_level_defeq(u, one).unwrap());

            drop((entry, erased, redecl, mv_name, u_name));
            rt.host.sync.end_declaration();
            rt.host.hs.end_declaration();
        });
    }).unwrap().join().unwrap();
}

/// When a callback's last synchronized context is a clamped pre-floor context (with no `write_back`),
/// `run_callback_left` restores native depth & level floor AND prevents the clamped pre-floor address
/// from escaping via `run_callback_left -> chain -> continue_version`, `stash_callback`, `Sync::fork`, or `write_back`.
#[test]
#[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
fn clamped_pre_floor_last_state_restores_depth_and_never_escapes() {
    std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
        type Native = crate::meta::Meta;
        super::super::set_imports(&["Lean".into()]);
        let mut layer = super::super::Meta::<Native>::load().expect("LEAP_LEAN_PATH");
        let mut elab = Elab::new(Native::new(Store::empty(), Env::new(Vec::new()), Info::default()));
        let prop = elab.m.st.prop();
        let one = elab.m.st.lv.succ(crate::level::Level(0));
        let type0 = elab.m.st.sort(one);
        layer.rt.with_test_elab(&mut elab, |rt| {
            let m0 = rt.elab().m.new_mvar(type0, MKind::Natural);
            let pre_floor = initial(rt, &[m0]).unwrap();
            let pre_floor_addr = pre_floor.borrow().addr();

            run_entered(rt, 30);
            let scope = rt.elab().m.enter_depth_scope();
            assert_eq!(rt.elab().m.depth, 1);
            let hidden = rt.elab().m.new_mvar(type0, MKind::Natural);
            let E::MVar(hidden_id) = rt.elab().m.st.get(hidden) else { unreachable!() };
            rt.elab().m.assign(hidden_id, prop);
            let (cb_ctx, ckpt) = run_callback_context(rt, 30, &[]).unwrap();

            // Synchronize `pre_floor` (depth 0!) as the callback's LAST state, with no `write_back`.
            sync_to(rt, pre_floor.borrow()).unwrap();
            assert_eq!(rt.elab().m.depth, 0);
            assert!(rt.host.sync.versions.last().unwrap().clamped, "pre-floor sync inside callback must be marked clamped");
            assert_eq!(rt.elab().m.assignment(hidden_id), Some(prop));

            // Check `Sync::fork()` unclamps any cloned top.
            let forked = rt.host.sync.fork();
            let forked_last = forked.versions.last().unwrap();
            assert!(!forked_last.clamped);
            assert_ne!(forked_last.addr(), pre_floor_addr, "fork must not alias pre-floor address");

            // Check `write_back` skips fast path when top is clamped and returns a fresh address.
            let wb = write_back(rt, pre_floor.clone(), &[]).unwrap();
            assert_ne!(wb.borrow().addr(), pre_floor_addr, "write_back must not return clamped pre-floor alias");

            // Re-sync `pre_floor` so the callback exits with `clamped == true` on top.
            sync_to(rt, pre_floor.borrow()).unwrap();
            assert!(rt.host.sync.versions.last().unwrap().clamped);

            // Exit callback with `keep = true`: native depth & level_floor must restore to 1,
            // and the retained chain entry must NOT alias `pre_floor_addr`!
            run_callback_left(rt, 30, ckpt, true);
            assert_eq!(rt.elab().m.depth, 1, "run_callback_left must restore native depth");
            assert!(rt.host.sync.floors.is_empty(), "run_callback_left must pop floor");
            let returned = run_left(rt, 30);
            assert_ne!(returned.borrow().addr(), pre_floor_addr, "clamped pre-floor must not escape from run_left");
            assert!(!rt.host.sync.versions.last().unwrap().clamped, "top after run_left must not be clamped");

            // Error exit (`keep = false`): verify floor truncation and depth restoration too.
            run_entered(rt, 31);
            let (_cb2, ckpt2) = run_callback_context(rt, 31, &[]).unwrap();
            sync_to(rt, pre_floor.borrow()).unwrap();
            assert_eq!(rt.elab().m.depth, 0);
            run_callback_left(rt, 31, ckpt2, false);
            assert_eq!(rt.elab().m.depth, 1, "error exit must restore native depth");
            assert!(rt.host.sync.floors.is_empty(), "error exit must pop floor");
            drop(run_left(rt, 31));

            rt.elab().m.exit_depth_scope(scope);
            assert_eq!(rt.elab().m.depth, 0);
            drop((cb_ctx, wb, pre_floor));
            rt.host.sync.end_declaration();
            rt.host.hs.end_declaration();
        });
    }).unwrap().join().unwrap();
}

#[test]
#[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
fn restored_contexts_declare_only_the_universes_they_expose() {
    std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
        type Native = crate::meta::Meta;
        super::super::set_imports(&["Lean".into()]);
        let mut layer = super::super::Meta::<Native>::load().expect("LEAP_LEAN_PATH");
        let mut elab = Elab::new(Native::new(Store::empty(), Env::new(Vec::new()), Info::default()));
        let prop = elab.m.st.prop();
        let root = elab.m.new_mvar(prop, MKind::Natural);
        layer.rt.with_test_elab(&mut elab, |rt| {
            let base = initial(rt, &[root]).unwrap();
            let u = rt.elab().m.new_lmvar();
            let v = rt.elab().m.new_lmvar();
            let crate::level::LNode::MVar(i) = rt.elab().m.st.lv.get(u) else { unreachable!() };
            let crate::level::LNode::MVar(j) = rt.elab().m.st.lv.get(v) else { unreachable!() };
            let left = rt.elab().m.st.sort(u);
            let right = rt.elab().m.st.sort(v);
            let first = hand_over(rt, base.clone(), &[left, right]).unwrap();
            let top = rt.host.sync.versions.last().unwrap();
            assert!(top.lmvars.contains(&i) && top.lmvars.contains(&j));
            sync(rt, base.borrow()).unwrap();
            let empty = hand_over(rt, base.clone(), &[]).unwrap();
            assert_eq!(rt.host.sync.versions.last().unwrap().lmvars.len(), 0);
            let other = hand_over(rt, empty, &[right]).unwrap();
            let top = rt.host.sync.versions.last().unwrap();
            assert!(top.lmvars.contains(&j) && !top.lmvars.contains(&i));
            // Both retained versions can be revisited independently. A later assignment may
            // expose a level from the other branch even without returning a new expression.
            sync(rt, first.borrow()).unwrap();
            assert_eq!(rt.host.sync.versions.last().unwrap().lmvars.len(), 2);
            sync(rt, other.borrow()).unwrap();
            assert_eq!(rt.host.sync.versions.last().unwrap().lmvars.len(), 1);
            rt.elab().m.lassign_set(j, u);
            let both = hand_over(rt, other, &[]).unwrap();
            let top = rt.host.sync.versions.last().unwrap();
            assert!(top.lmvars.contains(&i) && top.lmvars.contains(&j));
            drop((base, first, both));
            rt.host.sync.end_declaration();
        });
    }).unwrap().join().unwrap();
}

#[test]
#[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
fn restored_universes_follow_handle_projections_and_inputs() {
    std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
        use super::super::{handles, phm};
        type Native = crate::meta::Meta;
        super::super::set_imports(&["Lean".into()]);
        let mut layer = super::super::Meta::<Native>::load().expect("LEAP_LEAN_PATH");
        let mut elab = Elab::new(Native::new(Store::empty(), Env::new(Vec::new()), Info::default()));
        let prop = elab.m.st.prop();
        let root = elab.m.new_mvar(prop, MKind::Natural);
        let u = elab.m.new_lmvar();
        let v = elab.m.new_lmvar();
        let succ = elab.m.st.lv.succ(v);
        let crate::level::LNode::MVar(i) = elab.m.st.lv.get(u) else { unreachable!() };
        let crate::level::LNode::MVar(j) = elab.m.st.lv.get(v) else { unreachable!() };
        layer.rt.with_test_elab(&mut elab, |rt| {
            let base = initial(rt, &[root]).unwrap();
            let cached = handles::level(&mut rt.host, u);
            let input = handles::level(&mut rt.host, succ);
            let hash = handles::level_data(rt, cached.borrow().erase()).unwrap();
            assert!(rt.host.sync.inputs.ids.is_empty());
            let name = handles::proj(rt, cached.borrow().erase(), 0).unwrap().to_owned();
            assert!(cached.borrow().erase().external_field(0).is_none());
            let id = name.borrow().downcast::<lean::Name>().unwrap();
            let plain = lean_rt::calls::level_mvar(rt, id.to_owned()).unwrap();
            assert!(!plain.borrow().erase().is_external());
            let sort = rt.elab().m.st.sort(u);
            let external = handles::term(&mut rt.host, sort);
            let shared = lean_rt::calls::expr_sort(rt, cached.clone()).unwrap();
            let keep = shared.clone();
            assert!(!shared.borrow().erase().is_external());
            assert_eq!(handles::to_expr(&mut rt.host, shared.borrow().erase()).unwrap(), sort);
            let first = hand_over(rt, base.clone(), &[]).unwrap();
            for path in ["project", "plain", "external", "handle", "memo"] {
                sync(rt, base.borrow()).unwrap();
                assert_eq!(hash, handles::level_data(rt, cached.borrow().erase()).unwrap());
                assert_eq!(rt.elab().m.lassignment(i), None);
                match path {
                    "project" => assert!(handles::proj(rt, cached.borrow().erase(), 0).unwrap().same(name.borrow())),
                    "plain" => assert_eq!(handles::to_level(&mut rt.host, plain.borrow().erase()).unwrap(), u),
                    "external" => assert_eq!(handles::to_expr(&mut rt.host, external.borrow().erase()).unwrap(), sort),
                    "handle" => assert_eq!(handles::expr_handle(&mut rt.host, external.borrow().erase()).unwrap(), Some(sort)),
                    "memo" => assert_eq!(handles::to_expr(&mut rt.host, shared.borrow().erase()).unwrap(), sort),
                    _ => unreachable!(),
                }
                rt.elab().m.lassign_set(i, crate::level::Level(0));
                let out = hand_over(rt, base.clone(), &[]).unwrap();
                assert!(phm::id_value(out.borrow().l_decls(), id).is_some(), "{path}");
                assert!(phm::id_value(out.borrow().l_assignment(), id).is_some(), "{path}");
            }
            sync(rt, base.borrow()).unwrap();
            // The input of a level comparison need never have exposed its name through a projection.
            assert_eq!(handles::to_level(&mut rt.host, input.borrow().erase()).unwrap(), succ);
            assert!(rt.elab().m.is_level_def_eq(v, crate::level::Level(0)).unwrap());
            let third = hand_over(rt, base, &[]).unwrap();
            let top = rt.host.sync.versions.last().unwrap();
            assert!(!top.lmvars.contains(&i) && top.lmvars.contains(&j) && !top.lopen.contains(&j));
            drop((first, third, cached, input, keep, shared, plain, external));
            rt.host.sync.end_declaration();
        });
    }).unwrap().join().unwrap();
}

#[test]
#[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
fn restored_writeback_keeps_native_checkpoints_distinct() {
    std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
        type Native = crate::meta::Meta;
        super::super::set_imports(&["Lean".into()]);
        let mut layer = super::super::Meta::<Native>::load().expect("LEAP_LEAN_PATH");
        let mut elab = Elab::new(Native::new(Store::empty(), Env::new(Vec::new()), Info::default()));
        let prop = elab.m.st.prop();
        let hidden = elab.m.new_mvar(prop, MKind::Natural);
        let E::MVar(id) = elab.m.st.get(hidden) else { unreachable!() };
        let u = elab.m.new_lmvar();
        let v = elab.m.new_lmvar();
        let left = elab.m.st.sort(u);
        let right = elab.m.st.sort(v);
        layer.rt.with_test_elab(&mut elab, |rt| {
            let base = initial(rt, &[left]).unwrap();
            for callback in [false, true] {
                let other = hand_over(rt, base.clone(), &[right]).unwrap();
                sync(rt, base.borrow()).unwrap();
                rt.elab().m.assign(id, prop);
                let changed = if callback {
                    hand_over(rt, base.clone(), &[left])
                } else {
                    write_back(rt, base.clone(), &[left])
                }.unwrap();
                assert!(!changed.borrow().same(base.borrow()));
                assert_eq!(rt.elab().m.assignment(id), Some(prop));
                sync(rt, base.borrow()).unwrap();
                assert_eq!(rt.elab().m.assignment(id), None);
                sync(rt, changed.borrow()).unwrap();
                assert_eq!(rt.elab().m.assignment(id), Some(prop));
                sync(rt, base.borrow()).unwrap();
                drop((changed, other));
            }
            rt.host.sync.end_declaration();
        });
    }).unwrap().join().unwrap();
}

#[test]
#[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
fn restored_level_inputs_are_revisited_in_cached_contexts() {
    std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
        use super::super::{handles, postponed, terms};
        type Native = crate::meta::Meta;
        super::super::set_imports(&["Lean".into()]);
        let mut layer = super::super::Meta::<Native>::load().expect("LEAP_LEAN_PATH");
        let mut elab = Elab::new(Native::new(Store::empty(), Env::new(Vec::new()), Info::default()));
        let prop = elab.m.st.prop();
        let root = elab.m.new_mvar(prop, MKind::Natural);
        let u = elab.m.new_lmvar();
        let crate::level::LNode::MVar(i) = elab.m.st.lv.get(u) else { unreachable!() };
        let root_u = elab.m.st.sort(u);
        layer.rt.with_test_elab(&mut elab, |rt| {
            let state = super::super::metam::testing::meta_state(rt, &[root]);
            let base = state.borrow().with_value(rt, |st| st.mctx().to_owned());
            let level = handles::level(&mut rt.host, u);
            let sort = lean_rt::calls::expr_sort(rt, level.clone()).unwrap();
            let entry = Obj::<lean::PostponedEntry>::new(Obj::<lean::Syntax>::missing(), level,
                Obj::<lean::Level>::zero_impl(), Obj::none());
            let arr = Obj::array_of([entry].into_iter());
            let postponed = lean_rt::calls::postponed_from_array(rt, arr.borrow()).unwrap();
            state.borrow().modify(rt, |st| {
                let mut st = st.into_mut();
                st.set_postponed(postponed);
                (st.into_obj(), ())
            }).unwrap();
            let id = Obj::<lean::Name>::of_str("x");
            let ty = lean_rt::calls::expr_sort(rt, Obj::<lean::Level>::zero_impl()).unwrap();
            let local = lctx_mk_let_decl(lctx_empty_obj(), id.clone(), id.clone(), ty.clone(), sort.clone(), false, 0);
            let y = Obj::<lean::Name>::of_str("y");
            let longer = lctx_mk_local_decl(local.clone(), y.clone(), y, ty.clone(), 0, 0);
            let other = lctx_mk_let_decl(lctx_empty_obj(), id.clone(), id, ty, sort.clone(), false, 0);
            // On a revisit, the held branch already declares the level. Warming the
            // conversion there leaves no pending input to warn the restoring caller.
            for revisit in [false, true] {
                for source in ["live", "postponed", "context", "prefix", "declaration"] {
                    let first = if revisit {
                        let first = hand_over(rt, base.clone(), &[root_u]).unwrap();
                        sync(rt, base.borrow()).unwrap();
                        sync(rt, first.borrow()).unwrap();
                        assert!(rt.host.sync.versions.last().unwrap().lmvars.contains(&i));
                        first
                    } else {
                        base.clone()
                    };
                    for warm in [false, true] {
                        let active = if warm { &base } else { &first };
                        match source {
                            "live" => { terms::instantiate_live_mvars_compress(rt, active.borrow(), sort.borrow(), &mut terms::Compressed::default()).unwrap(); }
                            "postponed" => {
                                let (_, entries) = postponed::read_state(rt, state.borrow()).unwrap();
                                assert_eq!(entries[0].lhs, u);
                            }
                            "context" | "prefix" | "declaration" => {
                                let ctx = match (warm, source) {
                                    (true, "prefix") => &longer,
                                    (false, "declaration") => &other,
                                    _ => &local,
                                };
                                to_ctx_typed(rt, ctx.borrow()).unwrap();
                            }
                            _ => unreachable!(),
                        }
                        if revisit && !warm {
                            assert!(rt.host.sync.inputs.ids.is_empty());
                            sync(rt, base.borrow()).unwrap();
                            let top = rt.host.sync.versions.last().unwrap();
                            assert!(rt.host.sync.inputs.ids.is_empty());
                            assert!(!top.lmvars.contains(&i));
                            continue;
                        }
                        if warm { rt.elab().m.lassign_set(i, crate::level::Level(0)); }
                        let out = hand_over(rt, base.clone(), &[]).unwrap();
                        let top = rt.host.sync.versions.last().unwrap();
                        assert!(top.lmvars.contains(&i), "{source} warm={warm} revisit={revisit}");
                        assert_eq!(top.lopen.contains(&i), !warm, "{source}");
                        sync(rt, base.borrow()).unwrap();
                        assert_eq!(rt.elab().m.lassignment(i), None);
                        drop(out);
                    }
                }
            }
            rt.host.sync.end_declaration();
        });
    }).unwrap().join().unwrap();
}

#[test]
#[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
fn level_rebinding_reinterprets_postponed_inputs() {
    std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
        use super::super::postponed;
        type Native = crate::meta::Meta;
        super::super::set_imports(&["Lean".into()]);
        let mut layer = super::super::Meta::<Native>::load().expect("LEAP_LEAN_PATH");
        let mut elab = Elab::new(Native::new(Store::empty(), Env::new(Vec::new()), Info::default()));
        let prop = elab.m.st.prop();
        let root = elab.m.new_mvar(prop, MKind::Natural);
        let u = elab.m.new_lmvar();
        let crate::level::LNode::MVar(i) = elab.m.st.lv.get(u) else { unreachable!() };
        elab.m.lassign_set(i, crate::level::Level(0));
        layer.rt.with_test_elab(&mut elab, |rt| {
            let name = Obj::<lean::Name>::of_str("u");
            let key = NameKey::of(name.borrow());
            rt.host.hs.lmvar_name.insert(i, key.clone());
            rt.host.hs.bind_lean_mvar(key, i, true);
            let state = super::super::metam::testing::meta_state(rt, &[root]);
            let base = state.borrow().with_value(rt, |st| st.mctx().to_owned());
            let level = lean_rt::calls::level_mvar(rt, name.clone()).unwrap();
            let entry = Obj::<lean::PostponedEntry>::new(Obj::<lean::Syntax>::missing(), level,
                Obj::<lean::Level>::zero_impl(), Obj::none());
            let arr = Obj::array_of([entry].into_iter());
            let pending = lean_rt::calls::postponed_from_array(rt, arr.borrow()).unwrap();
            state.borrow().modify(rt, |st| {
                let mut st = st.into_mut();
                st.set_postponed(pending);
                (st.into_obj(), ())
            }).unwrap();
            let (_, before) = postponed::read_state(rt, state.borrow()).unwrap();
            assert_eq!(before[0].lhs, u);
            let branch = add_level_decl(base.clone(), name.borrow(), 1, 0);
            sync(rt, branch.borrow()).unwrap();
            let j = rt.host.hs.lmvar_bindings()[&NameRef(name.borrow())];
            assert_ne!(i, j);
            let (_, current) = postponed::read_state(rt, state.borrow()).unwrap();
            assert_eq!(current[0].lhs, rt.elab().m.st().lv.mvar(j));
            sync(rt, base.borrow()).unwrap();
            let (_, restored) = postponed::read_state(rt, state.borrow()).unwrap();
            assert_eq!(restored[0].lhs, u);
            // An action can read the same persistent postponed array while using
            // an independent set of metavariable bindings.
            isolated(rt, |rt| {
                let (_, inner) = postponed::read_state(rt, state.borrow())?;
                assert_ne!(inner[0].lhs, u);
                Ok(())
            }).unwrap();
            let (_, outer) = postponed::read_state(rt, state.borrow()).unwrap();
            assert_eq!(outer[0].lhs, u, "the isolated reader's binding escaped");
            rt.host.sync.end_declaration();
        });
    }).unwrap().join().unwrap();
}

/// The inner frame may register a level directly from Lean's declaration map.
/// Its caller must still see that input anew.
#[test]
#[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
fn resumed_frames_publish_universes_from_nested_calls() {
    std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
        use super::super::{handles, postponed};
        type Native = crate::meta::Meta;
        super::super::set_imports(&["Lean".into()]);
        let mut layer = super::super::Meta::<Native>::load().expect("LEAP_LEAN_PATH");
        let mut elab = Elab::new(Native::new(Store::empty(), Env::new(Vec::new()), Info::default()));
        let prop = elab.m.st.prop();
        let root = elab.m.new_mvar(prop, MKind::Natural);
        let u = elab.m.new_lmvar();
        let crate::level::LNode::MVar(i) = elab.m.st.lv.get(u) else { unreachable!() };
        layer.rt.with_test_elab(&mut elab, |rt| {
            let state = super::super::metam::testing::meta_state(rt, &[root]);
            let base = state.borrow().with_value(rt, |st| st.mctx().to_owned());
            for route in ["frame", "command", "callback", "truncate"] {
                for cached in [false, true] {
                    // This input still belongs to the caller when it resumes.
                    handles::expose_mvar(&mut rt.host, i);
                    assert_eq!(rt.host.sync.inputs.ids, [i]);
                    let n = rt.host.sync.versions.len();
                    let command = (route == "command").then(|| rt.host.sync.suspend_command());
                    let caller = matches!(route, "frame" | "callback").then(|| rt.host.sync.suspend());
                    let inner = if route == "truncate" { base.clone() } else { initial(rt, &[root]).unwrap() };
                    let name = Obj::<lean::Name>::of_str(&format!("{route}{cached}"));
                    let declared = add_level_decl(inner, name.borrow(), 0, 0);
                    sync(rt, declared.borrow()).unwrap();
                    let j = rt.host.hs.lmvar_bindings()[&NameRef(name.borrow())];
                    let level = rt.elab().m.st.lv.mvar(j);
                    let sort = rt.elab().m.st.sort(level);
                    if cached {
                        let lhs = lean_rt::calls::level_mvar(rt, name).unwrap();
                        let entry = Obj::<lean::PostponedEntry>::new(Obj::<lean::Syntax>::missing(), lhs,
                            Obj::<lean::Level>::zero_impl(), Obj::none());
                        let arr = Obj::array_of([entry].into_iter());
                        let pending = lean_rt::calls::postponed_from_array(rt, arr.borrow()).unwrap();
                        state.borrow().modify(rt, |st| {
                            let mut st = st.into_mut();
                            st.set_postponed(pending);
                            (st.into_obj(), ())
                        }).unwrap();
                        let (_, entries) = postponed::read_state(rt, state.borrow()).unwrap();
                        assert_eq!(entries[0].lhs, level);
                    }
                    if route != "truncate" { assert!(rt.host.sync.inputs.ids.is_empty()); }
                    match route {
                        "frame" => resume(rt, caller.unwrap()),
                        "command" => resume_command(rt, command.unwrap()),
                        "callback" => stash_callback(rt, caller.unwrap()),
                        _ => truncate(rt, n),
                    }
                    let roots = if cached {
                        let (_, entries) = postponed::read_state(rt, state.borrow()).unwrap();
                        assert_eq!(entries[0].lhs, level);
                        &[][..]
                    } else {
                        std::slice::from_ref(&sort)
                    };
                    rt.elab().m.lassign_set(j, crate::level::Level(0));
                    let out = hand_over(rt, base.clone(), roots).unwrap();
                    let top = rt.host.sync.versions.last().unwrap();
                    assert!(top.lmvars.contains(&i), "lost caller input on {route}");
                    assert!(top.lmvars.contains(&j), "lost nested input on {route} (cached={cached})");
                    assert!(!top.lopen.contains(&j));
                    sync(rt, base.borrow()).unwrap();
                    drop(out);
                }
            }
            rt.host.sync.end_declaration();
        });
    }).unwrap().join().unwrap();
}


fn level_input_fixture(test: impl FnOnce(&mut Rt<MetaHost<crate::meta::Meta>>) + Send + 'static) {
    std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
        type Native = crate::meta::Meta;
        super::super::set_imports(&["Lean".into()]);
        let mut layer = super::super::Meta::<Native>::load().expect("LEAP_LEAN_PATH");
        let mut elab = Elab::new(Native::new(Store::empty(), Env::new(Vec::new()), Info::default()));
        layer.rt.with_test_elab(&mut elab, |rt| {
            test(rt);
            rt.host.sync.end_declaration();
        });
    }).unwrap().join().unwrap();
}

#[test]
#[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
fn level_inputs_of_nested_frames_stay_with_their_own_contexts() {
    level_input_fixture(|rt| {
        use super::super::handles;
        let outer = rt.elab().m.new_lmvar();
        let hidden = rt.elab().m.new_lmvar();
        let hidden_sort = rt.elab().m.st.sort(hidden);
        let crate::level::LNode::MVar(i) = rt.elab().m.st.lv.get(outer) else { unreachable!() };
        let crate::level::LNode::MVar(j) = rt.elab().m.st.lv.get(hidden) else { unreachable!() };
        let base = initial(rt, &[]).unwrap();
        for route in ["frame", "command", "callback"] {
            handles::expose_mvar(&mut rt.host, i);
            let caller = (route != "command").then(|| rt.host.sync.suspend());
            let command = (route == "command").then(|| rt.host.sync.suspend_command());
            let _nested = initial(rt, &[hidden_sort]).unwrap();
            assert!(rt.host.sync.versions.last().unwrap().lmvars.contains(&j));
            match route {
                "command" => resume_command(rt, command.unwrap()),
                "callback" => stash_callback(rt, caller.unwrap()),
                _ => resume(rt, caller.unwrap()),
            }
            let _out = hand_over(rt, base.clone(), &[]).unwrap();
            let top = rt.host.sync.versions.last().unwrap();
            assert!(top.lmvars.contains(&i), "{route} lost its caller's input");
            assert!(!top.lmvars.contains(&j), "{route} exposed a private input");
            sync(rt, base.borrow()).unwrap();
        }
    });
}

#[test]
#[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
fn level_inputs_of_a_callback_do_not_extend_its_projection_or_entry() {
    level_input_fixture(|rt| {
        use super::super::handles;
        let prop = rt.elab().m.st.prop();
        let hole = rt.elab().m.new_mvar(prop, MKind::Natural);
        let hidden = rt.elab().m.new_lmvar();
        let sort = rt.elab().m.st.sort(hidden);
        let crate::level::LNode::MVar(i) = rt.elab().m.st.lv.get(hidden) else { unreachable!() };
        let caller = rt.elab().m.new_lmvar();
        let crate::level::LNode::MVar(j) = rt.elab().m.st.lv.get(caller) else { unreachable!() };
        let base = initial(rt, &[]).unwrap();
        for local in [true, false] {
            let outer = rt.elab().m.lctx();
            if local {
                let x = rt.elab().m.n("x");
                rt.elab().m.push_local(x, hole, None, crate::expr::BI::Default, false);
            }
            run_entered(rt, 1);
            handles::expose_mvar(&mut rt.host, j);
            for arg in [true, false, true, false] {
                let (m, ck) = run_callback_context(rt, 1, if arg { std::slice::from_ref(&sort) } else { &[] }).unwrap();
                sync(rt, m.borrow()).unwrap();
                let top = rt.host.sync.versions.last().unwrap();
                assert_eq!(top.lmvars.contains(&i), arg, "callback input escaped, local={local}");
                run_callback_left(rt, 1, ck, true);
            }
            let entry = run_left(rt, 1);
            let _out = hand_over(rt, entry, &[]).unwrap();
            let top = rt.host.sync.versions.last().unwrap();
            assert!(!top.lmvars.contains(&i));
            assert!(top.lmvars.contains(&j));
            rt.elab().m.set_lctx(outer);
            sync(rt, base.borrow()).unwrap();
        }
    });
}

#[test]
#[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
fn level_inputs_of_a_detached_declaration_come_from_its_own_context() {
    level_input_fixture(|rt| {
        use super::super::{boundary, handles, phm};
        let u = rt.elab().m.new_lmvar();
        let crate::level::LNode::MVar(i) = rt.elab().m.st.lv.get(u) else { unreachable!() };
        let sort = rt.elab().m.st.sort(u);
        let root = rt.elab().m.new_mvar(sort, MKind::Natural);
        let _outer = initial(rt, &[root]).unwrap();
        assert!(rt.host.sync.versions.last().unwrap().lmvars.contains(&i));
        let m = rt.host.sync.f.empty_mctx();
        let name = Obj::<lean::Name>::of_str("_uniq.781");
        let anon = super::super::syntax::lean_name_owned(&mut rt.host, crate::name::Name::ANON);
        let lctx = lean_lctx(rt, Ctx(0)).unwrap();
        let insts = lean_insts(rt, Ctx(0)).unwrap();
        let ty = boundary::lean_expr(&mut rt.host, sort);
        let decl = expr_decl(anon, lctx, insts, ty, 0, 0, 1, 0);
        let detached = with_counters(add_expr_decl(m, name.borrow(), decl), 1, 0);
        sync(rt, detached.borrow()).unwrap();
        assert!(!rt.host.sync.versions.last().unwrap().lmvars.contains(&i));
        rt.elab().m.lassign_set(i, crate::level::Level(0));
        let out = hand_over(rt, detached, &[]).unwrap();
        let key = handles::level_name(&mut rt.host, i);
        assert!(phm::id_value(out.borrow().l_decls(), key.borrow()).is_some());
        assert!(phm::id_value(out.borrow().l_assignment(), key.borrow()).is_some());
    });
}

#[test]
#[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
fn level_inputs_rebind_lean_declared_handles_in_a_nested_frame() {
    level_input_fixture(|rt| {
        use super::super::{boundary, handles};
        let base = initial(rt, &[]).unwrap();
        let name = Obj::<lean::Name>::of_str("u");
        let first = add_level_decl(base, name.borrow(), 0, 0);
        sync(rt, first.borrow()).unwrap();
        let i = rt.host.hs.lmvar_bindings()[&NameRef(name.borrow())];
        let u = rt.elab().m.st.lv.mvar(i);
        let sort = rt.elab().m.st.sort(u);
        let handle = handles::level(&mut rt.host, u);
        let expr = boundary::lean_expr(&mut rt.host, sort);
        rt.elab().m.lassign_set(i, crate::level::Level(0));
        let _out = hand_over(rt, first, &[]).unwrap();
        let caller = rt.host.sync.suspend();
        let base = initial(rt, &[]).unwrap();
        // This request predates the new binding. A returned root and an
        // earlier input must both name the level declared by the nested frame.
        handles::expose_mvar(&mut rt.host, i);
        let second = add_level_decl(base, name.borrow(), 1, 0);
        sync(rt, second.borrow()).unwrap();
        let j = rt.host.hs.lmvar_bindings()[&NameRef(name.borrow())];
        assert_ne!(i, j);
        assert_eq!(rt.elab().m.lmvar_depth(i), 0);
        let v = rt.elab().m.st.lv.mvar(j);
        assert_eq!(handles::to_level(&mut rt.host, handle.borrow().erase()).unwrap(), v);
        assert_eq!(handles::to_expr(&mut rt.host, expr.borrow().erase()).unwrap(), rt.elab().m.st.sort(v));
        handles::proj(rt, handle.borrow().erase(), 0).unwrap();
        let out = hand_over(rt, second, &[sort]).unwrap();
        let top = rt.host.sync.versions.last().unwrap();
        assert!(top.lmvars.contains(&j) && !top.lmvars.contains(&i));
        assert!(super::super::phm::id_value(out.borrow().l_assignment(), name.borrow()).is_none());
        assert!(rt.host.sync.inputs.ids.is_empty());
        resume(rt, caller);
    });
}

fn postponed_level_input(rt: &mut Rt<MetaHost<crate::meta::Meta>>) -> (
    crate::level::Level, Obj<lean::Name>, Obj<lean_rt::view::StRef<lean::MetaState>>,
) {
    let u = rt.elab().m.new_lmvar();
    let crate::level::LNode::MVar(i) = rt.elab().m.st.lv.get(u) else { unreachable!() };
    let name = super::super::handles::level_name(&mut rt.host, i);
    let state = super::super::metam::testing::meta_state(rt, &[]);
    let level = lean_rt::calls::level_mvar(rt, name.clone()).unwrap();
    let entry = Obj::<lean::PostponedEntry>::new(Obj::<lean::Syntax>::missing(), level,
        Obj::<lean::Level>::zero_impl(), Obj::none());
    let arr = Obj::array_of([entry].into_iter());
    let pending = lean_rt::calls::postponed_from_array(rt, arr.borrow()).unwrap();
    state.borrow().modify(rt, |st| {
        let mut st = st.into_mut();
        st.set_postponed(pending);
        (st.into_obj(), ())
    }).unwrap();
    (u, name, state)
}

#[test]
#[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
fn level_inputs_of_isolated_realizations_are_private() {
    level_input_fixture(|rt| {
        use super::super::postponed;
        use super::super::handles;
        let (u, _, state) = postponed_level_input(rt);
        assert_eq!(postponed::read_state(rt, state.borrow()).unwrap().1[0].lhs, u);
        let (el, sync) = rt.host.elab_and_sync();
        let fresh = Sync::for_isolated_scope(sync.f, el.m.num_mvars(), el.m.num_lmvars());
        let caller = std::mem::replace(sync, fresh);
        let mut names = handles::Handles::default();
        rt.host.hs.swap_context(&mut names);
        let _inner = initial(rt, &[]).unwrap();
        let isolated = postponed::read_state(rt, state.borrow()).unwrap().1[0].lhs;
        assert_ne!(isolated, u);
        rt.host.sync = caller;
        rt.host.hs.swap_context(&mut names);
        names.end_declaration();
        assert_eq!(postponed::read_state(rt, state.borrow()).unwrap().1[0].lhs, u);
    });
}

#[test]
#[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
fn level_inputs_resume_an_empty_command_with_fresh_conversions() {
    level_input_fixture(|rt| {
        use super::super::postponed;
        let (_, name, state) = postponed_level_input(rt);
        rt.host.sync.clear();
        let ctx = lean_lctx(rt, Ctx(0)).unwrap();
        rt.host.sync.cache_context(ctx.borrow(), Ctx(0));
        assert!(!rt.host.sync.locals.ctx_of.is_empty());
        let caller = rt.host.sync.suspend_command();
        let v = rt.elab().m.new_lmvar();
        let crate::level::LNode::MVar(j) = rt.elab().m.st.lv.get(v) else { unreachable!() };
        bind_level(&mut rt.host, NameKey::of(name.borrow()), j);
        assert_eq!(postponed::read_state(rt, state.borrow()).unwrap().1[0].lhs, v);
        assert!(rt.host.sync.postponed_cache.is_some());
        resume_command(rt, caller);
        assert!(rt.host.sync.versions.is_empty());
        assert!(rt.host.sync.postponed_cache.is_none());
        assert!(rt.host.sync.locals.ctx_of.is_empty());
    });
}

#[test]
#[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
fn level_inspection_compares_handles_without_declaring_them() {
    level_input_fixture(|rt| {
        use super::super::{handles, terms};
        let u = rt.elab().m.new_lmvar();
        let crate::level::LNode::MVar(i) = rt.elab().m.st.lv.get(u) else { unreachable!() };
        let base = initial(rt, &[]).unwrap();
        let handle = handles::level(&mut rt.host, u);
        let zero = handles::level(&mut rt.host, crate::level::Level(0));
        let id = handles::level_name(&mut rt.host, i);
        let plain = lean_rt::calls::level_mvar(rt, id.clone()).unwrap();
        let left = lean_rt::calls::expr_sort(rt, handle.clone()).unwrap();
        let right = lean_rt::calls::expr_sort(rt, plain.clone()).unwrap();
        // Comparing a candidate base's assignment can reject the candidate
        // before synchronization has selected any declarations.
        assert!(!terms::level_eq(rt, handle.borrow(), zero.borrow()).unwrap());
        assert!(terms::level_eq(rt, handle.borrow(), plain.borrow()).unwrap());
        assert!(!terms::lt(rt, left.borrow(), right.borrow(), false).unwrap());
        let out = hand_over(rt, base, &[]).unwrap();
        assert!(!rt.host.sync.versions.last().unwrap().lmvars.contains(&i));
        let id = handles::level_name(&mut rt.host, i);
        assert!(super::super::phm::id_value(out.borrow().l_decls(), id.borrow()).is_none());
        // A later projection by Lean still requests the cached field.
        assert!(handles::proj(rt, handle.borrow().erase(), 0).unwrap().same(id.borrow().erase()));
        assert_eq!(rt.host.sync.inputs.ids, [i]);
    });
}

#[test]
#[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
fn level_inspection_of_a_snapshot_leaves_live_inputs_alone() {
    level_input_fixture(|rt| {
        use super::super::{handles, terms};
        let u = rt.elab().m.new_lmvar();
        let crate::level::LNode::MVar(i) = rt.elab().m.st.lv.get(u) else { unreachable!() };
        let base = initial(rt, &[]).unwrap();
        let handle = handles::level(&mut rt.host, u);
        let sort = lean_rt::calls::expr_sort(rt, handle.clone()).unwrap();
        handles::expose_mvar(&mut rt.host, i);
        rt.elab().m.lassign_set(i, crate::level::Level(0));
        let frozen = hand_over(rt, base.clone(), &[]).unwrap();
        sync(rt, base.borrow()).unwrap();
        assert_eq!(rt.elab().m.lassignment(i), None);
        let _snapshot = super::super::env::retain_value(rt, handle.borrow()).unwrap();
        assert!(rt.host.sync.inputs.ids.is_empty());
        with_diagnostic_context(rt, base.borrow(), |rt| {
            handles::proj(rt, handle.borrow().erase(), 0)?;
            assert_eq!(rt.host.sync.inputs.ids, [i]);
            Ok(())
        }).unwrap();
        assert!(rt.host.sync.inputs.ids.is_empty());
        let value = terms::levels::instantiate_frozen_level(rt, frozen.borrow(), handle.borrow()).unwrap();
        assert!(matches!(value.borrow().view(rt).unwrap(), lean::LevelView::Zero));
        assert!(rt.host.sync.inputs.ids.is_empty());
        let text = terms::debug::to_string(rt, sort.borrow()).unwrap();
        assert!(text.borrow().as_str().contains('?'));
        let out = hand_over(rt, base, &[]).unwrap();
        assert!(!rt.host.sync.versions.last().unwrap().lmvars.contains(&i));
        let id = handles::level_name(&mut rt.host, i);
        assert!(super::super::phm::id_value(out.borrow().l_decls(), id.borrow()).is_none());
    });
}

#[test]
#[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
fn trace_projections_share_only_the_same_universe_assignment() {
    level_input_fixture(|rt| {
        use super::super::{handles, phm};
        let u = rt.elab().m.new_lmvar();
        let crate::level::LNode::MVar(i) = rt.elab().m.st.lv.get(u) else { unreachable!() };
        let id = handles::level_name(&mut rt.host, i);
        let mut projection = TraceProjection::default();
        let variables = |assignment| crate::meta::projection::Metavariables {
            depth: 0,
            level_assign_depth: 0,
            exprs: vec![],
            levels: vec![(i, 0, assignment)],
            fvar_assignments: Default::default(),
        };
        let first = projection.capture(rt, variables(None)).unwrap();
        let second = projection.capture(rt, variables(None)).unwrap();
        assert!(first.borrow().same(second.borrow()));
        let assigned = projection.capture(rt, variables(Some(crate::level::Level(0)))).unwrap();
        assert!(phm::id_value(assigned.borrow().l_assignment(), id.borrow()).is_some());
        assert!(phm::id_value(first.borrow().l_assignment(), id.borrow()).is_none());
        let restored = projection.capture(rt, variables(None)).unwrap();
        assert!(phm::id_value(restored.borrow().l_assignment(), id.borrow()).is_none());
    });
}

#[test]
fn cheap_instantiate_sync_classifies_same_small_and_large_disjoint() {
    let mut sync = Sync::<crate::meta::Meta>::new(Fns::default());
    let empty_mctx = |counter: usize, decls: Obj<lean::PersistentHashMap<lean::Name, lean::MetavarDecl>>| {
        Obj::<lean::MetavarContext>::new(
            Obj::small(0),
            Obj::small(0),
            Obj::small(0),
            Obj::small(counter),
            super::super::metam::testing::empty_map(),
            decls,
            super::super::metam::testing::empty_map(),
            super::super::metam::testing::empty_map(),
            super::super::metam::testing::empty_map(),
            super::super::metam::testing::empty_map(),
            super::super::metam::testing::empty_map(),
        )
    };
    let d1 = super::super::metam::testing::empty_map::<lean::Name, lean::MetavarDecl>();
    let base = empty_mctx(100, d1.clone());
    assert!(!sync.cheap_instantiate_sync(base.borrow()), "empty versions is not cheaply synced");

    sync.versions.push(Version {
        obj: Some(base.clone()),
        point: None,
        seq: 1,
        mvars: 100,
        open: IdSet::default(),
        lmvars: IdSet::default(),
        lopen: IdSet::default(),
        depth: 0,
        declared: IdSet::default(),
        renamed: super::super::handles::Renames::default(),
        clamped: false,
        scan_open: false,
    });
    assert!(sync.cheap_instantiate_sync(base.borrow()), "identical address is cheap");

    let same_decls = empty_mctx(200, d1);
    assert!(sync.cheap_instantiate_sync(same_decls.borrow()), "identical decls map is cheap");

    let d_small = super::super::metam::testing::empty_map::<lean::Name, lean::MetavarDecl>().borrow().copy_ctor();
    let small_ctx = empty_mctx(10, d_small);
    assert!(sync.cheap_instantiate_sync(small_ctx.borrow()), "small mvar_counter (<64) is cheap");

    let d_far = super::super::metam::testing::empty_map::<lean::Name, lean::MetavarDecl>().borrow().copy_ctor();
    let far_ctx = empty_mctx(200, d_far);
    assert!(!sync.cheap_instantiate_sync(far_ctx.borrow()), "large counter jump with distinct decls is not cheap");
}

#[test]
#[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
fn unsynced_instantiate_mvars_avoids_sync_and_falls_back_on_undeclared() {
    level_input_fixture(|rt| {
        use super::super::{boundary, handles, phm};
        let prop = rt.elab().m.st.prop();
        let zero_l = crate::level::Level(0);
        let one_l = rt.elab().m.st.lv.succ(zero_l);
        let ty = rt.elab().m.st.sort(one_l);

        // Unexported outer native expr & level mvars assigned in the engine before entering Lean.
        let outer_e = rt.elab().m.new_mvar(ty, MKind::Natural);
        let E::MVar(outer_id) = rt.elab().m.st.get(outer_e) else { unreachable!() };
        rt.elab().m.assign(outer_id, prop);
        let outer_name = handles::mvar_name(&mut rt.host, outer_id);
        let outer_lean = lean_rt::calls::expr_mvar(rt, outer_name).unwrap();

        let outer_u = rt.elab().m.new_lmvar();
        let crate::level::LNode::MVar(outer_lid) = rt.elab().m.st.lv.get(outer_u) else { unreachable!() };
        rt.elab().m.lassign_set(outer_lid, one_l);
        let outer_lname = handles::level_name(&mut rt.host, outer_lid);
        let outer_llean = lean_rt::calls::level_mvar(rt, outer_lname).unwrap();

        // Build two large (>64 decls) disjoint MetavarContexts `ctx_a` and `ctx_b` from `base`.
        let base = initial(rt, &[]).unwrap();

        // Branch B: 70 expr mvars (one direct-assigned, one delayed-assigned, one chained) + 1 level mvar
        // + 1 branch-B-only unexported native mvar (rolled back on Branch A).
        let b_hidden = rt.elab().m.new_mvar(ty, MKind::Natural);
        let E::MVar(b_hidden_id) = rt.elab().m.st.get(b_hidden) else { unreachable!() };
        rt.elab().m.assign(b_hidden_id, prop);
        let mut b_mvars = Vec::new();
        for _ in 0..70 {
            b_mvars.push(rt.elab().m.new_mvar(ty, MKind::Natural));
        }
        let E::MVar(b_assn_id) = rt.elab().m.st.get(b_mvars[0]) else { unreachable!() };
        let E::MVar(b_del_id) = rt.elab().m.st.get(b_mvars[1]) else { unreachable!() };
        let E::MVar(b_pend_id) = rt.elab().m.st.get(b_mvars[2]) else { unreachable!() };
        let E::MVar(b_chain_id) = rt.elab().m.st.get(b_mvars[3]) else { unreachable!() };
        let E::MVar(b_chain2_id) = rt.elab().m.st.get(b_mvars[4]) else { unreachable!() };
        let fv = rt.elab().m.st.fvar(42);
        let fv_name = handles::fvar_name(&mut rt.host, 42);
        let fv_lean = lean_rt::calls::expr_fvar(rt, fv_name).unwrap();
        rt.elab().m.assign(b_assn_id, prop);
        rt.elab().m.assign(b_chain_id, b_mvars[0]);
        rt.elab().m.assign(b_chain2_id, b_mvars[0]);
        rt.elab().m.assign_delayed(b_del_id, vec![42], b_pend_id);
        rt.elab().m.assign(b_pend_id, fv);
        let b_lu = rt.elab().m.new_lmvar();
        let crate::level::LNode::MVar(b_lid) = rt.elab().m.st.lv.get(b_lu) else { unreachable!() };
        handles::expose_mvar(&mut rt.host, b_lid);
        rt.elab().m.lassign_set(b_lid, one_l);
        let b_assn_name = handles::mvar_name(&mut rt.host, b_assn_id);
        let b_del_name = handles::mvar_name(&mut rt.host, b_del_id);
        let b_lname = handles::level_name(&mut rt.host, b_lid);
        let ctx_b = hand_over(rt, base.clone(), &b_mvars).unwrap();
        assert!(phm::id_value(ctx_b.borrow().e_assignment(), b_assn_name.borrow()).is_some());
        assert!(phm::id_value(ctx_b.borrow().d_assignment(), b_del_name.borrow()).is_some());
        assert!(phm::id_value(ctx_b.borrow().l_assignment(), b_lname.borrow()).is_some());

        // Branch A: roll back to `base` and declare 70 fresh distinct mvars, leaving `ctx_a` on top.
        sync(rt, base.borrow()).unwrap();
        let mut a_mvars = Vec::new();
        for _ in 0..70 {
            a_mvars.push(rt.elab().m.new_mvar(ty, MKind::Natural));
        }
        let ctx_a = hand_over(rt, base.clone(), &a_mvars).unwrap();
        let top_addr_before = rt.host.sync.versions.last().unwrap().addr();
        assert_eq!(top_addr_before, ctx_a.borrow().addr());
        assert!(!rt.host.sync.cheap_instantiate_sync(ctx_b.borrow()));

        // 1. Direct expr + level mvar instantiation against disjoint `ctx_b` avoids `state::sync`.
        let b_mvar_e = lean_rt::calls::expr_mvar(rt, b_assn_name).unwrap();
        let b_l_e = lean_rt::calls::level_mvar(rt, b_lname).unwrap();
        let b_sort_e = lean_rt::calls::expr_sort(rt, b_l_e.clone()).unwrap();
        let pair_e = lean_rt::calls::expr_app(rt, b_mvar_e, b_sort_e).unwrap();
        let (out1_mctx, out1_expr) = boundary::instantiate_mvars_of(rt, ctx_b.borrow(), pair_e.borrow()).unwrap();
        assert!(out1_mctx.borrow().same(ctx_b.borrow()), "unsynced path preserves mctx identity");
        assert_eq!(rt.host.sync.versions.last().unwrap().addr(), top_addr_before, "must not sync versions");
        let out1_snd = out1_expr.borrow();
        let lean::ExprView::App(app) = out1_snd.view(rt).unwrap() else { panic!("expected App") };
        let lean::ExprView::Sort(s0) = app.fn_(rt).unwrap().view(rt).unwrap() else { panic!("expected Prop") };
        assert!(matches!(s0.u(rt).unwrap().view(rt).unwrap(), lean::LevelView::Zero));
        let lean::ExprView::Sort(s1) = app.arg(rt).unwrap().view(rt).unwrap() else { panic!("expected Type 0") };
        assert!(matches!(s1.u(rt).unwrap().view(rt).unwrap(), lean::LevelView::Succ(_)));

        // Repeat query hits `DirectInstCache` and returns pointer-identical result without syncing.
        let (_, out1_repeat_expr) = boundary::instantiate_mvars_of(rt, ctx_b.borrow(), pair_e.borrow()).unwrap();
        assert!(out1_repeat_expr.borrow().same(out1_snd));
        assert_eq!(rt.host.sync.versions.last().unwrap().addr(), top_addr_before);

        // 2. Delayed assignment in disjoint `ctx_b` resolves without syncing.
        let b_del_e = lean_rt::calls::expr_mvar(rt, b_del_name).unwrap();
        let prop_lean = lean_rt::calls::expr_sort(rt, Obj::<lean::Level>::zero_impl()).unwrap();
        let del_app = lean_rt::calls::expr_app(rt, b_del_e, prop_lean.clone()).unwrap();
        let (_, out_del_expr) = boundary::instantiate_mvars_of(rt, ctx_b.borrow(), del_app.borrow()).unwrap();
        assert_eq!(rt.host.sync.versions.last().unwrap().addr(), top_addr_before);
        assert!(out_del_expr.borrow().same(prop_lean.borrow()));
        let _ = fv_lean;

        // 3. Level mvar instantiation against disjoint `ctx_b` avoids `state::sync`.
        let out_l = boundary::instantiate_lmvars_of(rt, ctx_b.borrow(), b_l_e.borrow()).unwrap();
        assert_eq!(rt.host.sync.versions.last().unwrap().addr(), top_addr_before);
        assert!(matches!(out_l.borrow().snd().view(rt).unwrap(), lean::LevelView::Succ(_)));

        // 3b. Chained assignment on tracked held `ctx_b` compresses `e_assignment` without syncing,
        // leaves original `ctx_b` untouched, and restores `ctx_b`'s version (with unexported native
        // state) plus the compressed assignment when later synced.
        let b_chain_name = handles::mvar_name(&mut rt.host, b_chain_id);
        assert!(rt.host.sync.tracks_or_aliased(ctx_b.borrow().addr()));
        let b_chain_e = lean_rt::calls::expr_mvar(rt, b_chain_name.clone()).unwrap();
        let (out_comp_mctx, out_comp_expr) = boundary::instantiate_mvars_of(rt, ctx_b.borrow(), b_chain_e.borrow()).unwrap();
        assert_eq!(rt.host.sync.versions.last().unwrap().addr(), top_addr_before, "tracked compression must not sync");
        assert!(!out_comp_mctx.borrow().same(ctx_b.borrow()), "compression returns a fresh mctx");
        let lean::ExprView::Sort(sce) = out_comp_expr.borrow().view(rt).unwrap() else { panic!("expected Prop") };
        assert!(matches!(sce.u(rt).unwrap().view(rt).unwrap(), lean::LevelView::Zero));
        let comp_val = phm::id_value(out_comp_mctx.borrow().e_assignment(), b_chain_name.borrow()).unwrap();
        let lean::ExprView::Sort(sc) = comp_val.view(rt).unwrap() else { panic!("expected compressed Prop in e_assignment") };
        assert!(matches!(sc.u(rt).unwrap().view(rt).unwrap(), lean::LevelView::Zero));
        let orig_val = phm::id_value(ctx_b.borrow().e_assignment(), b_chain_name.borrow()).unwrap();
        assert!(matches!(orig_val.view(rt).unwrap(), lean::ExprView::Mvar(_)), "original tracked ctx_b must not be mutated");

        // 3c. Lean-side edit extending a compressed alias (`out_comp_mctx -> out_comp_edited`)
        // resolves via `base_of` alias matching (no Reconcile) and preserves branch-B unexported state.
        let E::MVar(b_extra_id) = rt.elab().m.st.get(b_mvars[5]) else { unreachable!() };
        let b_extra_name = handles::mvar_name(&mut rt.host, b_extra_id);
        let out_comp_edited = assign_expr(out_comp_mctx.clone(), b_extra_name.borrow(), prop_lean.clone());
        sync(rt, out_comp_edited.borrow()).unwrap();
        assert_eq!(rt.host.sync.versions.last().unwrap().addr(), out_comp_edited.borrow().addr());
        assert_eq!(rt.elab().m.assignment(b_chain_id), Some(prop), "extended alias must replay compression");
        assert_eq!(rt.elab().m.assignment(b_extra_id), Some(prop), "extended alias must apply Lean-side edit");
        assert_eq!(rt.elab().m.assignment(b_hidden_id), Some(prop), "extended alias must preserve branch-B unexported state");
        // Move back to `ctx_a` on top and verify direct alias sync (`sync_go`) on a second chained mvar.
        sync(rt, ctx_a.borrow()).unwrap();
        assert_eq!(rt.elab().m.assignment(b_hidden_id), None, "branch A must not see branch-B unexported state");
        assert_eq!(rt.host.sync.versions.last().unwrap().addr(), top_addr_before);
        let b_chain2_name = handles::mvar_name(&mut rt.host, b_chain2_id);
        let b_chain2_e = lean_rt::calls::expr_mvar(rt, b_chain2_name).unwrap();
        let (out_comp_mctx2, _) = boundary::instantiate_mvars_of(rt, ctx_b.borrow(), b_chain2_e.borrow()).unwrap();
        assert_eq!(rt.host.sync.versions.last().unwrap().addr(), top_addr_before);
        sync(rt, out_comp_mctx2.borrow()).unwrap();
        assert_eq!(rt.host.sync.versions.last().unwrap().addr(), out_comp_mctx2.borrow().addr());
        assert_eq!(rt.elab().m.assignment(b_chain2_id), Some(prop), "direct alias sync must update engine assignment");
        assert_eq!(rt.elab().m.assignment(b_hidden_id), Some(prop), "direct alias sync must restore branch-B unexported state");
        assert_eq!(rt.elab().m.assignment(outer_id), Some(prop), "direct alias sync must preserve outer unexported state");
        // Move back to `ctx_a` on top before testing `needs_sync` fallback on `ctx_b`.
        sync(rt, ctx_a.borrow()).unwrap();
        assert_eq!(rt.elab().m.assignment(b_hidden_id), None, "branch A must not see branch-B unexported state");
        assert_eq!(rt.host.sync.versions.last().unwrap().addr(), top_addr_before);

        // 4. Unexported outer native expr mvar triggers `needs_sync` fallback and resolves to `Prop`.
        let (_, out_outer_expr) = boundary::instantiate_mvars_of(rt, ctx_b.borrow(), outer_lean.borrow()).unwrap();
        let lean::ExprView::Sort(so) = out_outer_expr.borrow().view(rt).unwrap() else { panic!("expected Prop for outer mvar") };
        assert!(matches!(so.u(rt).unwrap().view(rt).unwrap(), lean::LevelView::Zero));
        assert_eq!(rt.host.sync.versions.last().unwrap().addr(), ctx_b.borrow().addr(), "outer mvar must fall back to sync");

        // 5. Re-sync `ctx_a` on top and verify unexported outer native level mvar falls back too.
        sync(rt, ctx_a.borrow()).unwrap();
        assert_eq!(rt.host.sync.versions.last().unwrap().addr(), ctx_a.borrow().addr());
        let out_l_outer = boundary::instantiate_lmvars_of(rt, ctx_b.borrow(), outer_llean.borrow()).unwrap();
        assert!(matches!(out_l_outer.borrow().snd().view(rt).unwrap(), lean::LevelView::Succ(_)));
        assert_eq!(rt.host.sync.versions.last().unwrap().addr(), ctx_b.borrow().addr(), "outer lmvar must fall back to sync");

        // 6. Pass-1 vs pass-2 compression ordering on an unresolvable delayed mvar whose pending
        // assignment has BOTH a pass-1 direct mvar (`?q := Prop`) and a pass-2 inner delayed mvar
        // (`?d2 Prop -> Prop`) plus an unassigned mvar `?u`. Matches stock `instantiate_mvars.cpp`
        // (`get_assignment` in outer mode overwrites pass-1's value with pass-2's result) on both
        // the unsynced and synced paths.
        sync(rt, base.borrow()).unwrap();
        let mut p2_mvars = Vec::new();
        for _ in 0..70 {
            p2_mvars.push(rt.elab().m.new_mvar(ty, MKind::Natural));
        }
        let id_of = |e: Expr, rt: &Rt<MetaHost<crate::meta::Meta>>| {
            let E::MVar(id) = rt.host.elab_ref().m.st.get(e) else { unreachable!() };
            id
        };
        let d1_id = id_of(p2_mvars[0], rt);
        let p_id = id_of(p2_mvars[1], rt);
        let d2_id = id_of(p2_mvars[2], rt);
        let p2_id = id_of(p2_mvars[3], rt);
        let q_id = id_of(p2_mvars[4], rt);
        let u_e = p2_mvars[5];
        let fv_x = rt.elab().m.st.fvar(101);
        let fv_y = rt.elab().m.st.fvar(102);
        let _ = fv_x;
        rt.elab().m.assign(q_id, prop);
        rt.elab().m.assign(p2_id, fv_y);
        rt.elab().m.assign_delayed(d2_id, vec![102], p2_id);
        // ?p := App (App ?d2 Prop) (App ?q ?u)
        let d2_prop = rt.elab().m.st.app(p2_mvars[2], prop);
        let q_u = rt.elab().m.st.app(p2_mvars[4], u_e);
        let p_val = rt.elab().m.st.app(d2_prop, q_u);
        rt.elab().m.assign(p_id, p_val);
        rt.elab().m.assign_delayed(d1_id, vec![101], p_id);
        let d1_name = handles::mvar_name(&mut rt.host, d1_id);
        let p_name = handles::mvar_name(&mut rt.host, p_id);
        let ctx_p2 = hand_over(rt, base.clone(), &p2_mvars).unwrap();
        let d1_e = lean_rt::calls::expr_mvar(rt, d1_name).unwrap();
        let d1_app = lean_rt::calls::expr_app(rt, d1_e, prop_lean.clone()).unwrap();
        let expected_p_val = {
            let prop_u = rt.elab().m.st.app(prop, u_e);
            let e = rt.elab().m.st.app(prop, prop_u);
            boundary::lean_expr(&mut rt.host, e)
        };
        // 6a. Unsynced path: move `ctx_a` back on top so `ctx_p2` takes `instantiate_unsynced_mvars`.
        sync(rt, ctx_a.borrow()).unwrap();
        assert!(!rt.host.sync.cheap_instantiate_sync(ctx_p2.borrow()));
        let (unsynced_mctx, _) = boundary::instantiate_mvars_of(rt, ctx_p2.borrow(), d1_app.borrow()).unwrap();
        let unsynced_p = phm::id_value(unsynced_mctx.borrow().e_assignment(), p_name.borrow()).unwrap();
        assert!(
            super::super::terms::eq(rt, unsynced_p, expected_p_val.borrow(), true).unwrap(),
            "unsynced pass-2 normalization must supersede pass-1 compression in e_assignment"
        );
        // 6b. Synced path: put `ctx_p2` on top and verify `record_compression` matches.
        sync(rt, ctx_p2.borrow()).unwrap();
        let (synced_mctx, _) = boundary::instantiate_mvars_of(rt, ctx_p2.borrow(), d1_app.borrow()).unwrap();
        let synced_p = phm::id_value(synced_mctx.borrow().e_assignment(), p_name.borrow()).unwrap();
        assert!(
            super::super::terms::eq(rt, synced_p, expected_p_val.borrow(), true).unwrap(),
            "synced pass-2 normalization must supersede pass-1 compression in e_assignment"
        );
    });
}

#[test]
#[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
fn unassigned_leaves_do_not_switch_to_the_saved_context() {
    level_input_fixture(|rt| {
        use super::super::{boundary, handles, phm};
        let u = rt.elab().m.new_lmvar();
        let crate::level::LNode::MVar(i) = rt.elab().m.st.lv.get(u) else { unreachable!() };
        let ty = rt.elab().m.st.sort(u);
        let e = rt.elab().m.new_mvar(ty, MKind::Natural);
        let E::MVar(j) = rt.elab().m.st.get(e) else { unreachable!() };
        let saved = initial(rt, &[e]).unwrap();
        let name = handles::mvar_name(&mut rt.host, j);
        let id = handles::level_name(&mut rt.host, i);
        assert!(phm::id_value(saved.borrow().decls(), name.borrow()).is_some());
        assert!(phm::id_value(saved.borrow().l_decls(), id.borrow()).is_some());
        let plain = lean_rt::calls::expr_mvar(rt, name).unwrap();
        let level = lean_rt::calls::level_mvar(rt, id).unwrap();
        let prop = rt.elab().m.st.prop();
        let one = rt.elab().m.st.lv.one();
        rt.elab().m.lassign_set(i, one);
        rt.elab().m.assign(j, prop);
        let assigned = hand_over(rt, saved.clone(), &[e]).unwrap();
        assert!(rt.host.sync.cheap_instantiate_sync(saved.borrow()));
        assert_ne!(saved.borrow().addr(), assigned.borrow().addr());
        for leaf in [plain, boundary::lean_expr(&mut rt.host, e)] {
            let (out, result) = boundary::instantiate_mvars_of(rt, saved.borrow(), leaf.borrow()).unwrap();
            assert!(out.borrow().same(saved.borrow()) && result.borrow().same(leaf.borrow()));
            assert_eq!(rt.host.sync.versions.last().unwrap().addr(), assigned.borrow().addr());
        }
        for leaf in [level, handles::level(&mut rt.host, u)] {
            let pair = boundary::instantiate_lmvars_of(rt, saved.borrow(), leaf.borrow()).unwrap();
            assert!(pair.borrow().fst().same(saved.borrow()) && pair.borrow().snd().same(leaf.borrow()));
            assert_eq!(rt.host.sync.versions.last().unwrap().addr(), assigned.borrow().addr());
        }
        assert_eq!(rt.elab().m.assignment(j), Some(prop));
        assert_eq!(rt.elab().m.lassignment(i), Some(one));
    });
}

/// `instantiateExprMVarsImp` and `instantiateLevelMVarsImp` write path-compressed assignments back
/// into the returned `MetavarContext` (matching stock Lean's `instantiate_mvars.cpp`) and record
/// the compressed context as the new top version so subsequent syncs do not roll back.
#[test]
#[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
fn instantiate_mvars_writes_compressed_assignments_back_to_mctx() {
    std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
        type Native = crate::meta::Meta;
        super::super::set_imports(&["Lean".into()]);
        let mut layer = super::super::Meta::<Native>::load().expect("LEAP_LEAN_PATH");
        let mut elab = Elab::new(Native::new(Store::empty(), Env::new(Vec::new()), Info::default()));
        let prop = elab.m.st.prop();
        let one = elab.m.st.lv.succ(crate::level::Level(0));
        let ty = elab.m.st.sort(one);
        let id_of = |elab: &mut Elab<Native>, e: Expr| {
            let E::MVar(i) = elab.m.st.get(e) else { unreachable!() };
            i
        };
        let a_expr = elab.m.new_mvar(ty, MKind::Natural);
        let b_expr = elab.m.new_mvar(ty, MKind::Natural);
        let (a_id, b_id) = (id_of(&mut elab, a_expr), id_of(&mut elab, b_expr));
        let u_lv = elab.m.new_lmvar();
        let v_lv = elab.m.new_lmvar();
        let (u_id, v_id) = match (elab.m.st.lv.get(u_lv), elab.m.st.lv.get(v_lv)) {
            (crate::level::LNode::MVar(u), crate::level::LNode::MVar(v)) => (u, v),
            _ => unreachable!(),
        };
        // Native chains: `?a := ?b`, `?b := Prop`, and `?u := ?v`, `?v := 0`.
        elab.m.assign(a_id, b_expr);
        elab.m.assign(b_id, prop);
        elab.m.lassign_set(u_id, v_lv);
        elab.m.lassign_set(v_id, crate::level::Level(0));
        layer.rt.with_test_elab(&mut elab, |rt| {
            let mctx = initial(rt, &[a_expr, b_expr]).unwrap();
            let a_name = mvar_name(&mut rt.host, a_id);
            let b_name = mvar_name(&mut rt.host, b_id);
            let u_name = super::super::handles::level_name(&mut rt.host, u_id);
            let v_name = super::super::handles::level_name(&mut rt.host, v_id);
            let zero_l = super::super::handles::level(&mut rt.host, crate::level::Level(0));
            let v_l = super::super::handles::level(&mut rt.host, v_lv);
            let u_l = super::super::handles::level(&mut rt.host, u_lv);
            // Export `?u := ?v`, `?v := 0` into `mctx` as well, and sync it.
            let mctx = add_level_decl(mctx, u_name.borrow(), 0, 0);
            let mctx = add_level_decl(mctx, v_name.borrow(), 0, 1);
            let mctx = assign_level(mctx, u_name.borrow(), v_l);
            let mctx = assign_level(mctx, v_name.borrow(), zero_l.clone());
            sync(rt, mctx.borrow()).unwrap();

            // Expression compression: instantiating `?a` rewrites `?a := Prop` in the returned mctx.
            let a_lean = super::super::terms::constructors::mk_mvar(a_name.clone());
            let (out_mctx, out_expr) = super::super::boundary::instantiate_mvars_of(rt, mctx.borrow(), a_lean.borrow()).unwrap();
            let prop_lean = super::super::boundary::lean_expr(&mut rt.host, prop);
            assert!(super::super::terms::eq(rt, out_expr.borrow(), prop_lean.borrow(), false).unwrap());
            let a_val = super::super::phm::id_value(out_mctx.borrow().e_assignment(), a_name.borrow())
                .expect("compressed ?a entry in eAssignment");
            assert!(
                super::super::terms::eq(rt, a_val, prop_lean.borrow(), false).unwrap(),
                "?a assignment must be compressed to Prop in returned MetavarContext",
            );
            // Syncing `out_mctx` hits the top version directly (no rollback of undo_epoch).
            let undo_before = rt.elab().m.undo_epoch();
            sync(rt, out_mctx.borrow()).unwrap();
            assert_eq!(rt.elab().m.undo_epoch(), undo_before);

            // Level compression: instantiating `?u` rewrites `?u := 0` in the returned mctx.
            let lpair = super::super::boundary::instantiate_lmvars_of(rt, out_mctx.borrow(), u_l.borrow()).unwrap();
            let out_mctx2: Obj<lean::MetavarContext> = lpair.borrow().fst().to_owned();
            let u_val = super::super::phm::id_value(out_mctx2.borrow().l_assignment(), u_name.borrow())
                .expect("compressed ?u entry in lAssignment");
            assert_eq!(
                super::super::handles::to_level(&mut rt.host, u_val.erase()).unwrap(),
                crate::level::Level(0),
                "?u assignment must be compressed to 0 in returned MetavarContext",
            );
            let undo_before2 = rt.elab().m.undo_epoch();
            sync(rt, out_mctx2.borrow()).unwrap();
            assert_eq!(rt.elab().m.undo_epoch(), undo_before2);

            // Prior-compression parity: when the engine compresses `?c1 := ?c2 := ?c3 := Prop` and
            // `?l1 := ?l2 := ?l3 := 0` before `instantiateMVars` runs (leaving no new trail entry
            // during the call), `instantiate_mvars_of` and `instantiate_lmvars_of` still write the
            // compressed assignments back into the returned `MetavarContext` along the whole chain.
            let c1 = rt.elab().m.new_mvar(ty, MKind::Natural);
            let c2 = rt.elab().m.new_mvar(ty, MKind::Natural);
            let c3 = rt.elab().m.new_mvar(ty, MKind::Natural);
            let (c1_id, c2_id, c3_id) = (id_of(rt.elab(), c1), id_of(rt.elab(), c2), id_of(rt.elab(), c3));
            rt.elab().m.assign(c1_id, c2);
            rt.elab().m.assign(c2_id, c3);
            rt.elab().m.assign(c3_id, prop);
            let l1 = rt.elab().m.new_lmvar();
            let l2 = rt.elab().m.new_lmvar();
            let l3 = rt.elab().m.new_lmvar();
            let (l1_id, l2_id, l3_id) = match (
                rt.elab().m.st.lv.get(l1),
                rt.elab().m.st.lv.get(l2),
                rt.elab().m.st.lv.get(l3),
            ) {
                (crate::level::LNode::MVar(a), crate::level::LNode::MVar(b), crate::level::LNode::MVar(c)) => (a, b, c),
                _ => unreachable!(),
            };
            rt.elab().m.lassign_set(l1_id, l2);
            rt.elab().m.lassign_set(l2_id, l3);
            rt.elab().m.lassign_set(l3_id, crate::level::Level(0));
            let c1_name = mvar_name(&mut rt.host, c1_id);
            let c2_name = mvar_name(&mut rt.host, c2_id);
            let l1_name = super::super::handles::level_name(&mut rt.host, l1_id);
            let l2_name = super::super::handles::level_name(&mut rt.host, l2_id);
            let l3_name = super::super::handles::level_name(&mut rt.host, l3_id);
            let l1_l = super::super::handles::level(&mut rt.host, l1);
            let l2_l = super::super::handles::level(&mut rt.host, l2);
            let l3_l = super::super::handles::level(&mut rt.host, l3);
            let prior_mc = write_back(rt, out_mctx2.clone(), &[c1, c2, c3]).unwrap();
            let prior_mc = add_level_decl(prior_mc, l1_name.borrow(), 0, 2);
            let prior_mc = add_level_decl(prior_mc, l2_name.borrow(), 0, 3);
            let prior_mc = add_level_decl(prior_mc, l3_name.borrow(), 0, 4);
            let prior_mc = assign_level(prior_mc, l1_name.borrow(), l2_l);
            let prior_mc = assign_level(prior_mc, l2_name.borrow(), l3_l);
            let prior_mc = assign_level(prior_mc, l3_name.borrow(), zero_l.clone());
            sync(rt, prior_mc.borrow()).unwrap();
            // Pre-compress both chains natively before Lean calls `instantiateMVars`.
            assert_eq!(rt.elab().m.instantiate_mvars(c1), prop);
            assert_eq!(rt.elab().m.instantiate_level(l1), crate::level::Level(0));
            let trail_after_precomp = rt.elab().m.trail_len();
            let c1_handle = super::super::boundary::lean_expr(&mut rt.host, c1);
            let (out_p, _) = super::super::boundary::instantiate_mvars_of(rt, prior_mc.borrow(), c1_handle.borrow()).unwrap();
            assert_eq!(rt.elab().m.trail_len(), trail_after_precomp, "no new native trail entry during call");
            for (label, nm) in [("?c1", &c1_name), ("?c2", &c2_name)] {
                let val = super::super::phm::id_value(out_p.borrow().e_assignment(), nm.borrow())
                    .expect("pre-compressed expression entry in eAssignment");
                assert!(
                    super::super::terms::eq(rt, val, prop_lean.borrow(), false).unwrap(),
                    "{label} must be compressed to Prop even when engine compressed it earlier",
                );
            }
            let lpair_p = super::super::boundary::instantiate_lmvars_of(rt, out_p.borrow(), l1_l.borrow()).unwrap();
            let out_p2: Obj<lean::MetavarContext> = lpair_p.borrow().fst().to_owned();
            for (label, nm) in [("?l1", &l1_name), ("?l2", &l2_name)] {
                let val = super::super::phm::id_value(out_p2.borrow().l_assignment(), nm.borrow())
                    .expect("pre-compressed level entry in lAssignment");
                assert_eq!(
                    super::super::handles::to_level(&mut rt.host, val.erase()).unwrap(),
                    crate::level::Level(0),
                    "{label} must be compressed to 0 even when engine compressed it earlier",
                );
            }

            // Two-stage compression: a pre-compressed metavariable is compressed FURTHER in the
            // same call, and its stale chain member must also compress (never rolling the engine
            // back to the older pre-compressed value).
            // ?d1 := ?d2, ?d2 := (?d3 -> Prop) written back; engine pre-compresses ?d1 -> (?d3 -> Prop);
            // then ?d3 := Prop is assigned and exported. Calling instantiateMVars(?d1) must end with
            // BOTH ?d1 and ?d2 equal to (Prop -> Prop) in mctx AND in the engine.
            let d1 = rt.elab().m.new_mvar(ty, MKind::Natural);
            let d2 = rt.elab().m.new_mvar(ty, MKind::Natural);
            let d3 = rt.elab().m.new_mvar(ty, MKind::Natural);
            let (d1_id, d2_id, d3_id) = (id_of(rt.elab(), d1), id_of(rt.elab(), d2), id_of(rt.elab(), d3));
            let anon = crate::name::Name::ANON;
            let d3_to_prop = rt.elab().m.st().pi(anon, crate::expr::BI::Default, d3, prop);
            let prop_to_prop = rt.elab().m.st().pi(anon, crate::expr::BI::Default, prop, prop);
            rt.elab().m.assign(d1_id, d2);
            rt.elab().m.assign(d2_id, d3_to_prop);
            let d1_name = mvar_name(&mut rt.host, d1_id);
            let d2_name = mvar_name(&mut rt.host, d2_id);
            let stage1_mc = write_back(rt, out_p2.clone(), &[d1, d2, d3]).unwrap();
            sync(rt, stage1_mc.borrow()).unwrap();
            assert_eq!(rt.elab().m.instantiate_mvars(d1), d3_to_prop);
            rt.elab().m.assign(d3_id, prop);
            let stage2_mc = write_back(rt, stage1_mc.clone(), &[d3]).unwrap();
            let d1_handle = super::super::boundary::lean_expr(&mut rt.host, d1);
            let (out_d, _) = super::super::boundary::instantiate_mvars_of(rt, stage2_mc.borrow(), d1_handle.borrow()).unwrap();
            let prop_to_prop_lean = super::super::boundary::lean_expr(&mut rt.host, prop_to_prop);
            for (label, mid, nm) in [("?d1", d1_id, &d1_name), ("?d2", d2_id, &d2_name)] {
                assert_eq!(
                    rt.elab().m.assignment(mid),
                    Some(prop_to_prop),
                    "{label} engine assignment must advance to (Prop -> Prop) and not roll back",
                );
                let val = super::super::phm::id_value(out_d.borrow().e_assignment(), nm.borrow())
                    .expect("two-stage compressed expression entry in eAssignment");
                assert!(
                    super::super::terms::eq(rt, val, prop_to_prop_lean.borrow(), false).unwrap(),
                    "{label} mctx assignment must advance to (Prop -> Prop)",
                );
            }

            // Same two-stage compression for universe levels: ?ul1 := ?ul2, ?ul2 := succ ?ul3;
            // pre-compress ?ul1 -> succ ?ul3; assign ?ul3 := 0; instantiateLevelMVars(?ul1) must
            // end with BOTH ?ul1 and ?ul2 equal to succ 0 in mctx AND in the engine.
            let ul1 = rt.elab().m.new_lmvar();
            let ul2 = rt.elab().m.new_lmvar();
            let ul3 = rt.elab().m.new_lmvar();
            let (ul1_id, ul2_id, ul3_id) = match (
                rt.elab().m.st.lv.get(ul1),
                rt.elab().m.st.lv.get(ul2),
                rt.elab().m.st.lv.get(ul3),
            ) {
                (crate::level::LNode::MVar(a), crate::level::LNode::MVar(b), crate::level::LNode::MVar(c)) => (a, b, c),
                _ => unreachable!(),
            };
            let succ_ul3 = rt.elab().m.st().lv.succ(ul3);
            let succ_zero = rt.elab().m.st().lv.succ(crate::level::Level(0));
            rt.elab().m.lassign_set(ul1_id, ul2);
            rt.elab().m.lassign_set(ul2_id, succ_ul3);
            let ul1_name = super::super::handles::level_name(&mut rt.host, ul1_id);
            let ul2_name = super::super::handles::level_name(&mut rt.host, ul2_id);
            let ul3_name = super::super::handles::level_name(&mut rt.host, ul3_id);
            let ul1_l = super::super::handles::level(&mut rt.host, ul1);
            let ul2_l = super::super::handles::level(&mut rt.host, ul2);
            let succ_ul3_l = super::super::handles::level(&mut rt.host, succ_ul3);
            let lstage1_mc = add_level_decl(out_d.clone(), ul1_name.borrow(), 0, 5);
            let lstage1_mc = add_level_decl(lstage1_mc, ul2_name.borrow(), 0, 6);
            let lstage1_mc = add_level_decl(lstage1_mc, ul3_name.borrow(), 0, 7);
            let lstage1_mc = assign_level(lstage1_mc, ul1_name.borrow(), ul2_l);
            let lstage1_mc = assign_level(lstage1_mc, ul2_name.borrow(), succ_ul3_l);
            sync(rt, lstage1_mc.borrow()).unwrap();
            assert_eq!(rt.elab().m.instantiate_level(ul1), succ_ul3);
            let lstage2_mc = assign_level(lstage1_mc.clone(), ul3_name.borrow(), zero_l.clone());
            let lpair_d = super::super::boundary::instantiate_lmvars_of(rt, lstage2_mc.borrow(), ul1_l.borrow()).unwrap();
            let out_d2: Obj<lean::MetavarContext> = lpair_d.borrow().fst().to_owned();
            for (label, mid, nm) in [("?ul1", ul1_id, &ul1_name), ("?ul2", ul2_id, &ul2_name)] {
                assert_eq!(
                    rt.elab().m.lassignment(mid),
                    Some(succ_zero),
                    "{label} engine lassignment must advance to succ 0 and not roll back",
                );
                let val = super::super::phm::id_value(out_d2.borrow().l_assignment(), nm.borrow())
                    .expect("two-stage compressed level entry in lAssignment");
                assert_eq!(
                    super::super::handles::to_level(&mut rt.host, val.erase()).unwrap(),
                    succ_zero,
                    "{label} mctx lassignment must advance to succ 0",
                );
            }

            drop((
                mctx, a_name, b_name, u_name, v_name, zero_l, u_l, a_lean, out_mctx, out_expr,
                prop_lean, lpair, out_mctx2, c1_name, c2_name, l1_name, l2_name, l3_name, l1_l,
                prior_mc, c1_handle, out_p, lpair_p, out_p2,
                d1_name, d2_name, stage1_mc, stage2_mc, d1_handle, out_d, prop_to_prop_lean,
                ul1_name, ul2_name, ul3_name, ul1_l, lstage1_mc, lstage2_mc, lpair_d, out_d2,
            ));
            rt.host.sync.end_declaration();
            rt.host.hs.end_declaration();
        });
    }).unwrap().join().unwrap();
}


/// A retained value is still an assignment when its declaration is absent. Reinstalling the
/// declaration must keep both the value and the native ID used by terms already in the store.
#[test]
#[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
fn declarations_can_be_reinserted_with_direct_delayed_and_level_assignments() {
    level_input_fixture(|rt| {
        use super::super::{handles, phm};
        let m = &mut rt.elab().m;
        let prop = m.st.prop();
        let one = m.st.lv.succ(crate::level::Level(0));
        let ty = m.st.sort(one);
        let x = m.new_mvar(ty, MKind::Natural);
        let y = m.new_mvar(ty, MKind::Natural);
        let E::MVar(a) = m.st.get(x) else { unreachable!() };
        let E::MVar(b) = m.st.get(y) else { unreachable!() };
        let u = m.new_lmvar();
        let crate::level::LNode::MVar(i) = m.st.lv.get(u) else { unreachable!() };
        let sort = m.st.sort(u);
        m.assign(a, prop);
        m.assign_delayed(b, vec![], a);
        m.lassign_set(i, one);
        let base = initial(rt, &[x, y, sort]).unwrap();
        let ax = mvar_name(&mut rt.host, a);
        let by = mvar_name(&mut rt.host, b);
        let ui = handles::level_name(&mut rt.host, i);
        let dx = phm::id_value(base.borrow().decls(), ax.borrow()).unwrap().to_owned();
        let dy = phm::id_value(base.borrow().decls(), by.borrow()).unwrap().to_owned();
        let du = phm::id_value(base.borrow().l_decls(), ui.borrow()).unwrap().to_owned();
        let erased = erase_field(base.clone(), mctx::DECLS, ax.borrow());
        let erased = erase_field(erased, mctx::DECLS, by.borrow());
        let erased = erase_field(erased, mctx::LDECLS, ui.borrow());
        sync(rt, erased.borrow()).unwrap();
        assert!(!rt.elab().m.mdecl(a).declared());
        assert!(!rt.elab().m.mdecl(b).declared());
        assert_eq!(rt.elab().m.lmvar_depth(i), u32::MAX);
        let reader = crate::meta::projection::DiagnosticReader::capture(&mut rt.elab().m);
        let snapshot = reader.project(&mut rt.elab().m, &[y, sort]);
        let projected = extend_captured_context(rt, base.clone(), &snapshot.variables).unwrap();
        assert!(phm::id_value(projected.borrow().decls(), ax.borrow()).is_none());
        assert!(phm::id_value(projected.borrow().decls(), by.borrow()).is_none());
        let empty = rt.host.sync.f.empty_mctx();
        let projected = extend_captured_context(rt, empty, &snapshot.variables).unwrap();
        assert_eq!(projected.borrow().mvar_counter().small(), Some(0));
        assert_eq!(projected.borrow().lmvar_counter().small(), Some(0));
        assert!(phm::id_value(projected.borrow().e_assignment(), ax.borrow()).is_some());
        let delay = phm::id_value(projected.borrow().d_assignment(), by.borrow()).unwrap();
        assert!(delay.mvar_id_pending().eq(ax.borrow()));
        assert!(phm::id_value(projected.borrow().l_decls(), ui.borrow()).is_none());
        assert!(phm::id_value(projected.borrow().l_assignment(), ui.borrow()).is_some());
        let restored = add_expr_decl(erased.clone(), ax.borrow(), dx);
        let mut restored = add_expr_decl(restored, by.borrow(), dy).into_mut();
        restored.update_l_decls(|map| insert_map(map, IdKeys, ui.clone(), du));
        let restored = restored.into_obj();
        sync(rt, restored.borrow()).unwrap();
        assert_eq!(rt.host.hs.known_mvar(ax.borrow(), false), Some(a));
        assert_eq!(rt.host.hs.known_mvar(by.borrow(), false), Some(b));
        assert_eq!(rt.host.hs.known_mvar(ui.borrow(), true), Some(i));
        assert_eq!(rt.elab().m.assignment(a), Some(prop));
        assert_eq!(rt.elab().m.delayed(b).unwrap().pending, a);
        assert_eq!(rt.elab().m.lassignment(i), Some(one));
        assert!(rt.elab().m.mdecl(a).declared());
        assert!(rt.elab().m.mdecl(b).declared());
        assert_eq!(rt.elab().m.lmvar_depth(i), 0);
        sync(rt, erased.borrow()).unwrap();
        assert!(!rt.elab().m.mdecl(a).declared());
        assert_eq!(rt.elab().m.lmvar_depth(i), u32::MAX);
        sync(rt, base.borrow()).unwrap();
        assert!(rt.elab().m.mdecl(a).declared());
        assert_eq!(rt.elab().m.lassignment(i), Some(one));
    });
}

/// A detached run can allocate only expressions when its caller has only levels, or vice versa.
#[test]
#[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
fn disjoint_contexts_reset_both_counters() {
    level_input_fixture(|rt| {
        let base = rt.host.sync.f.empty_mctx();
        let exprs = with_counters(base.clone(), 1, 0);
        let levels = with_counters(base.clone(), 0, 1);
        assert!(starts_before(exprs.borrow(), levels.borrow()));
        assert!(starts_before(levels.borrow(), exprs.borrow()));
        assert!(!starts_before(exprs.borrow(), base.borrow()));
        assert!(!starts_before(levels.borrow(), base.borrow()));
    });
}

#[test]
#[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
fn assignments_and_delayed_dependencies_do_not_declare_their_names() {
    level_input_fixture(|rt| {
        let base = initial(rt, &[]).unwrap();
        let prop = rt.elab().m.st.prop();
        let d = Obj::<lean::Name>::of_str("delayed");
        let p = Obj::<lean::Name>::of_str("pending");
        let x = Obj::<lean::Name>::of_str("direct");
        let delay = Obj::<lean::DelayedMetavarAssignment>::new(Obj::array_of(std::iter::empty()), p.clone());
        let next = assign_delayed(base.clone(), d.borrow(), delay);
        let next = assign_expr(next, x.borrow(), super::super::boundary::lean_expr(&mut rt.host, prop));
        sync(rt, next.borrow()).unwrap();
        let [delayed, pending, direct] = [&d, &p, &x].map(|id| rt.host.hs.known_mvar(id.borrow(), false).unwrap());
        assert_eq!(rt.elab().m.delayed(delayed).unwrap().pending, pending);
        assert_eq!(rt.elab().m.assignment(direct), Some(prop));
        for i in [delayed, pending, direct] {
            assert!(!rt.elab().m.mdecl(i).declared());
            let version = rt.host.sync.versions.last().unwrap();
            assert!(version.skipped(i));
            assert!(!version.open.contains(&i));
        }
        let root = rt.elab().m.st.mvar(delayed);
        let out = write_back(rt, next, &[root]).unwrap();
        for name in [&d, &p, &x] {
            assert!(super::super::phm::id_value(out.borrow().decls(), name.borrow()).is_none());
        }
    });
}

#[test]
#[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
fn changing_a_level_index_preserves_a_hidden_native_assignment() {
    level_input_fixture(|rt| {
        let u = rt.elab().m.new_lmvar();
        let crate::level::LNode::MVar(i) = rt.elab().m.st.lv.get(u) else { unreachable!() };
        let sort = rt.elab().m.st.sort(u);
        let entry = initial(rt, &[sort]).unwrap();
        let name = super::super::handles::level_name(&mut rt.host, i);
        let changed = with_counters(add_level_decl(entry, name.borrow(), 0, 3), 0, 4);
        rt.elab().m.lassign_set(i, crate::level::Level(0));
        sync(rt, changed.borrow()).unwrap();
        assert_eq!(rt.elab().m.lassignment(i), Some(crate::level::Level(0)));
        let written = write_back(rt, changed, &[sort]).unwrap();
        assert!(super::super::phm::id_value(written.borrow().l_assignment(), name.borrow()).is_some());
    });
}

#[test]
#[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
fn hidden_assignments_survive_derived_and_restored_contexts() {
    level_input_fixture(|rt| {
        let u = rt.elab().m.new_lmvar();
        let LNode::MVar(i) = rt.elab().m.st.lv.get(u) else { unreachable!() };
        let sort = rt.elab().m.st.sort(u);
        let one = rt.elab().m.st.lv.succ(crate::level::Level(0));
        let ty = rt.elab().m.st.sort(one);
        let x = rt.elab().m.new_mvar(ty, MKind::Natural);
        let E::MVar(j) = rt.elab().m.st.get(x) else { unreachable!() };
        let entry = initial(rt, &[sort, x]).unwrap();
        let level = super::super::handles::level_name(&mut rt.host, i);
        let name = mvar_name(&mut rt.host, j);
        let prop = rt.elab().m.st.prop();
        rt.elab().m.assign(j, prop);
        rt.elab().m.lassign_set(i, one);
        let first = with_counters(entry.clone(), 2, 1);
        sync(rt, first.borrow()).unwrap();
        let second = with_counters(first, 3, 1);
        sync(rt, second.borrow()).unwrap();
        sync(rt, entry.borrow()).unwrap();
        assert_eq!(rt.elab().m.assignment(j), None);
        assert_eq!(rt.elab().m.lassignment(i), None);
        sync(rt, second.borrow()).unwrap();
        let out = write_back(rt, second, &[]).unwrap();
        assert!(super::super::phm::id_value(out.borrow().e_assignment(), name.borrow()).is_some());
        assert!(super::super::phm::id_value(out.borrow().l_assignment(), level.borrow()).is_some());
        let again = write_back(rt, out.clone(), &[]).unwrap();
        assert!(again.borrow().same(out.borrow()));
    });
}

#[test]
#[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
fn compression_distinguishes_open_variables_from_unpublished_assignments() {
    for pending in [false, true] {
        level_input_fixture(move |rt| {
            let m = &mut rt.elab().m;
            let u = m.new_lmvar();
            let v = m.new_lmvar();
            let LNode::MVar(i) = m.st.lv.get(u) else { unreachable!() };
            let LNode::MVar(j) = m.st.lv.get(v) else { unreachable!() };
            let sort = m.st.sort(u);
            let one = m.st.lv.succ(crate::level::Level(0));
            let ty = m.st.sort(one);
            let x = m.new_mvar(ty, MKind::Natural);
            let E::MVar(k) = m.st.get(x) else { unreachable!() };
            m.lassign_set(i, v);
            m.lassign_set(j, one);
            let entry = initial(rt, &[sort, x]).unwrap();
            let name = mvar_name(&mut rt.host, k);
            if pending {
                let prop = rt.elab().m.st.prop();
                rt.elab().m.assign(k, prop);
            }
            let before = rt.elab().m.trail_len();
            assert_eq!(rt.elab().m.instantiate_level(u), one);
            assert!(rt.elab().m.trail_len() > before);
            let out = record_compression(rt, entry.clone(), before, super::super::terms::Compressed::default()).unwrap();
            assert!(!entry.borrow().same(out.borrow()));
            let version = rt.host.sync.versions.last().unwrap();
            assert!(version.open.contains(&k));
            assert_eq!(version.scan_open, pending);
            let written = write_back(rt, out, &[]).unwrap();
            assert_eq!(super::super::phm::id_value(written.borrow().e_assignment(), name.borrow()).is_some(), pending);
        });
    }
}
