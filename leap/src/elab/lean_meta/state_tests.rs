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
    sync.resume_command(caller);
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
        bitmap.insert_range(start, end);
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
    bitmap.insert_range(0, 65537);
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
    set.insert_range(998_990, 999_010);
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
                rt.host.sync.resume(caller);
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
            let universe_name = super::super::handles::lmvar_name(&mut rt.host, universe_id);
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
            assert!(rt.host.hs.named_levels.log.is_empty());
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
            // `sync`: Lean's declarations below the count, and the metavariables it makes.
            _ => {
                skipped_ids.extend(mvars as u32..n as u32);
                for _ in 0..next(20) {
                    let j = next(n as u64) as u32;
                    declared.insert(j);
                    skipped_ids.remove(&j);
                }
                let made = n + next(30) as usize;
                declared.insert_range(n as u32, made as u32);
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
            let u_name = super::super::handles::lmvar_name(&mut rt.host, u_id);
            let v_name = super::super::handles::lmvar_name(&mut rt.host, v_id);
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
            let pair = super::super::boundary::instantiate_mvars_of(rt, mctx.borrow(), a_lean.borrow()).unwrap();
            let out_mctx: Obj<lean::MetavarContext> = pair.borrow().fst().to_owned();
            let out_expr: Obj<lean::Expr> = pair.borrow().snd().to_owned();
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
            let l1_name = super::super::handles::lmvar_name(&mut rt.host, l1_id);
            let l2_name = super::super::handles::lmvar_name(&mut rt.host, l2_id);
            let l3_name = super::super::handles::lmvar_name(&mut rt.host, l3_id);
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
            let pair_p = super::super::boundary::instantiate_mvars_of(rt, prior_mc.borrow(), c1_handle.borrow()).unwrap();
            assert_eq!(rt.elab().m.trail_len(), trail_after_precomp, "no new native trail entry during call");
            let out_p: Obj<lean::MetavarContext> = pair_p.borrow().fst().to_owned();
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
            let pair_d = super::super::boundary::instantiate_mvars_of(rt, stage2_mc.borrow(), d1_handle.borrow()).unwrap();
            let out_d: Obj<lean::MetavarContext> = pair_d.borrow().fst().to_owned();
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
            let ul1_name = super::super::handles::lmvar_name(&mut rt.host, ul1_id);
            let ul2_name = super::super::handles::lmvar_name(&mut rt.host, ul2_id);
            let ul3_name = super::super::handles::lmvar_name(&mut rt.host, ul3_id);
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
                mctx, a_name, b_name, u_name, v_name, zero_l, u_l, a_lean, pair, out_mctx, out_expr,
                prop_lean, lpair, out_mctx2, c1_name, c2_name, l1_name, l2_name, l3_name, l1_l,
                prior_mc, c1_handle, pair_p, out_p, lpair_p, out_p2,
                d1_name, d2_name, stage1_mc, stage2_mc, d1_handle, pair_d, out_d, prop_to_prop_lean,
                ul1_name, ul2_name, ul3_name, ul1_l, lstage1_mc, lstage2_mc, lpair_d, out_d2,
            ));
            rt.host.sync.end_declaration();
            rt.host.hs.end_declaration();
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
fn trace_projections_share_only_the_same_universe_assignment() {
    level_input_fixture(|rt| {
        use super::super::{handles, phm};
        let u = rt.elab().m.new_lmvar();
        let crate::level::LNode::MVar(i) = rt.elab().m.st.lv.get(u) else { unreachable!() };
        let id = handles::lmvar_name(&mut rt.host, i);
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
