//! Discrimination-tree root reduction, with Lean's normalization and unfolding callbacks.
#![forbid(unsafe_code)]
use super::MetaHost;
use super::metam::{MetaArgs, meta_call};
use lean_rt::calls;
use crate::core::Core;
use lean_rt::interp::{R, Rt};
use lean_rt::obj::{Any, Obj, Ref};
use lean_rt::typed::Erased;
use lean_rt::view::{Array, IoResult, Prod, StRef};
use lean_rt::views::{self as lean, DiscrKeyView, ExprView};

type H<C> = MetaHost<C>;
type KeyResult = Prod<lean::DiscrKey, Array<lean::Expr>>;
type MatchResult = Prod<lean::DiscrKey, Array<Any>>;
type Trie = lean::DiscrTrie<Any>;

mod keys;

fn key_lt(a: Ref<lean::DiscrKey>, b: Ref<lean::DiscrKey>) -> bool {
    super::simp::trie::key_lt_typed(a, b)
}

fn root_find<'a>(
    root: Ref<'a, lean::DiscrTree<Any>>,
    key: Ref<lean::DiscrKey>,
) -> Option<Ref<'a, Trie>> {
    super::simp::trie::map::find_typed(root, key)
}

fn match_loop_in<'a, C: Core>(
    rt: &mut Rt<H<C>>,
    todo: Obj<Array<lean::Expr>>,
    node: Ref<'a, Trie>,
    mut result: Obj<Array<Any>>,
    m: MetaArgs<'_>,
) -> R<Obj<IoResult<Array<Any>>>> {
    let node = super::simp::trie::lazy::resolved_any(rt, node)?.to_owned();
    let mut work = vec![(
        todo.borrow().iter().map(Ref::to_owned).collect::<Vec<_>>(),
        node,
    )];
    while let Some((mut todo, node)) = work.pop() {
        let resolved = super::simp::trie::lazy::resolved_any(rt, node.borrow())?;
        match resolved.try_concrete().expect("resolved trie node") {
            lean_rt::containers::ConcreteDiscrTrie::Lazy { t } => {
                let forced = lean_rt::prims::sys::thunk_force(rt, t)?
                    .downcast::<Trie>()
                    .map_err(lean_rt::interp::Trap)?;
                work.push((todo, forced));
            }
            lean_rt::containers::ConcreteDiscrTrie::Suffix { keys, i, v } => {
                let mut idx = i.to_machine::<usize>().unwrap_or(usize::MAX);
                let mut matched = true;
                while idx < keys.len() {
                    if todo.is_empty() {
                        matched = false;
                        break;
                    }
                    let e = todo.pop().unwrap();
                    let reduced = meta_call!(rt, calls::get_key_args, m, e, true, false)?;
                    let Some(pair) = reduced.borrow().ok() else {
                        return Ok(reduced.rethrow());
                    };
                    let (k, extra) = (pair.fst(), pair.snd());
                    let chain_key = keys.get(idx).unwrap();
                    if matches!(chain_key.view(), DiscrKeyView::Star) {
                        idx += 1;
                    } else if !key_lt(chain_key, k) && !key_lt(k, chain_key) {
                        todo.extend(extra.iter().map(Ref::to_owned));
                        idx += 1;
                    } else {
                        matched = false;
                        break;
                    }
                }
                if matched && todo.is_empty() {
                    result = result.push(v.to_owned());
                }
            }
            lean_rt::containers::ConcreteDiscrTrie::Chain { key: chain_key, child } => {
                if todo.is_empty() {
                    continue;
                }
                let e = todo.pop().unwrap();
                let reduced = meta_call!(rt, calls::get_key_args, m, e, true, false)?;
                let Some(pair) = reduced.borrow().ok() else {
                    return Ok(reduced.rethrow());
                };
                let (k, extra) = (pair.fst(), pair.snd());
                if matches!(chain_key.view(), DiscrKeyView::Star) {
                    work.push((todo, child.to_owned()));
                } else if !key_lt(chain_key, k) && !key_lt(k, chain_key) {
                    todo.extend(extra.iter().map(Ref::to_owned));
                    work.push((todo, child.to_owned()));
                }
            }
            lean_rt::containers::ConcreteDiscrTrie::Node { vs, children } => {
                if todo.is_empty() {
                    result = result.extend_from(vs);
                    continue;
                }
                if children.is_empty() {
                    continue;
                }
                let e = todo.pop().unwrap();
                let reduced = meta_call!(rt, calls::get_key_args, m, e, true, false)?;
                let Some(pair) = reduced.borrow().ok() else {
                    return Ok(reduced.rethrow());
                };
                let (key, extra) = (pair.fst(), pair.snd());
                if !matches!(key.view(), DiscrKeyView::Star) {
                    let n = children.len();
                    let found = children.bin_search(0, n - 1, |entry| {
                        let other = entry.fst();
                        if key_lt(other, key) {
                            std::cmp::Ordering::Less
                        } else if key_lt(key, other) {
                            std::cmp::Ordering::Greater
                        } else {
                            std::cmp::Ordering::Equal
                        }
                    });
                    if let Some(entry) = found {
                        let mut next = todo.clone();
                        next.extend(extra.iter().map(Ref::to_owned));
                        // The exact edge goes on the stack first so the wildcard edge runs first.
                        work.push((next, entry.snd().to_owned()));
                    }
                }
                let first = children.get(0).unwrap();
                if matches!(first.fst().view(), DiscrKeyView::Star) {
                    work.push((todo, first.snd().to_owned()));
                }
            }
        }
    }
    Ok(Obj::<IoResult<Array<Any>>>::ok(result))
}

lean_rt::prim! {
    /// `getMatchLoop (todo) (c) (result)` in `MetaM`.
    fn match_loop[C: Core](rt: H<C>) for lean_rt::overrides::DiscrTreeGetMatchLoop => (_a, todo, node, result, ctx, state, core_ctx, core_state, _w) -> Obj<IoResult<Array<Any>>> {
        match_loop_in(rt, todo, node.borrow(), result, MetaArgs { ctx, state, core_ctx, core_state })
    }
}

fn match_core_in<C: Core>(
    rt: &mut Rt<H<C>>,
    root: Ref<lean::DiscrTree<Any>>,
    e: Obj<lean::Expr>,
    m: MetaArgs<'_>,
) -> R<Obj<IoResult<MatchResult>>> {
    let ctx = if m.ctx.keyed_config().config().transparency() == 2 {
        m.ctx.to_owned()
    } else {
        let keyed = calls::config_set_transparency(rt, 2, m.ctx.keyed_config().to_owned())?;
        let mut ctx = m.ctx.to_owned().into_mut();
        ctx.set_keyed_config(keyed);
        ctx.into_obj()
    };
    let m = MetaArgs {
        ctx: ctx.borrow(),
        ..m
    };
    let mut result = Obj::<Array<Any>>::empty_with_capacity(8);
    let star = Obj::<lean::DiscrKey>::star();
    if let Some(node) = root_find(root, star.borrow()) {
        let mut node = super::simp::trie::lazy::resolved_any(rt, node)?.to_owned();
        loop {
            let resolved = super::simp::trie::lazy::resolved_any(rt, node.borrow())?;
            match resolved.try_concrete().expect("resolved trie node") {
                lean_rt::containers::ConcreteDiscrTrie::Lazy { t } => {
                    node = lean_rt::prims::sys::thunk_force(rt, t)?
                        .downcast::<Trie>()
                        .map_err(lean_rt::interp::Trap)?;
                }
                lean_rt::containers::ConcreteDiscrTrie::Node { vs, .. } => {
                    result = result.extend_from(vs);
                    break;
                }
                lean_rt::containers::ConcreteDiscrTrie::Suffix { keys, i, v } => {
                    if i.to_machine::<usize>().unwrap_or(usize::MAX) >= keys.len() {
                        result = result.push(v.to_owned());
                    }
                    break;
                }
                lean_rt::containers::ConcreteDiscrTrie::Chain { .. } => break,
            }
        }
    }
    let reduced = meta_call!(rt, calls::get_key_args, m, e, true, true)?;
    let Some(pair) = reduced.borrow().ok() else {
        return Ok(reduced.rethrow());
    };
    let (key, extra) = (pair.fst(), pair.snd());
    if !matches!(key.view(), DiscrKeyView::Star) {
        if let Some(node) = root_find(root, key) {
            let node = super::simp::trie::lazy::resolved_any(rt, node)?;
            let matched = match_loop_in(rt, extra.to_owned(), node, result, m)?;
            let Some(values) = matched.borrow().ok() else {
                return Ok(matched.rethrow());
            };
            result = values.to_owned();
        }
    }
    Ok(Obj::<IoResult<MatchResult>>::ok(Obj::pair(
        key.to_owned(),
        result,
    )))
}

lean_rt::prim! {
    /// `getMatchCore (d) (e)` in `MetaM`.
    fn match_core[C: Core](rt: H<C>) for lean_rt::overrides::DiscrTreeGetMatchCore => (_a, root, e, ctx, state, core_ctx, core_state, _w) -> Obj<IoResult<MatchResult>> {
        match_core_in(rt, root, e, MetaArgs { ctx, state, core_ctx, core_state })
    }
}

fn reduce_step_in<C: Core>(
    rt: &mut Rt<H<C>>,
    mut e: Obj<lean::Expr>,
    m: MetaArgs<'_>,
) -> R<Obj<IoResult<lean::Expr>>> {
    loop {
        if super::boundary::discr_step_unchanged(rt, e.borrow(), m)? {
            return Ok(Obj::<IoResult<lean::Expr>>::ok(e));
        }
        let normalized = meta_call!(rt, calls::whnf_core, m, e)?;
        let Some(value) = normalized.borrow().ok() else {
            return Ok(normalized.rethrow());
        };
        e = value.to_owned();
        drop(normalized);
        let unfolded = meta_call!(rt, calls::unfold_definition, m, e.clone(), false)?;
        let Some(option) = unfolded.borrow().ok() else {
            return Ok(unfolded.rethrow());
        };
        let Some(next) = option.get() else {
            return Ok(Obj::<IoResult<lean::Expr>>::ok(e));
        };
        let mut head = next;
        while let ExprView::App(app) = head.view(rt)? {
            head = app.fn_(rt)?;
        }
        if !matches!(
            head.view(rt)?,
            ExprView::Fvar(_)
                | ExprView::Const(_)
                | ExprView::ForallE(_)
                | ExprView::Lit(_)
                | ExprView::Proj(_)
        ) {
            return Ok(Obj::<IoResult<lean::Expr>>::ok(e));
        }
        e = next.to_owned();
    }
}

fn reduce_root_in<C: Core>(
    rt: &mut Rt<H<C>>,
    mut e: Obj<lean::Expr>,
    m: MetaArgs<'_>,
) -> R<Obj<IoResult<lean::Expr>>> {
    loop {
        let reduced = reduce_step_in(rt, e, m)?;
        let Some(value) = reduced.borrow().ok() else {
            return Ok(reduced);
        };
        if !matches!(value.view(rt)?, ExprView::Lam(_)) {
            return Ok(reduced);
        }
        let expanded = calls::eta_expanded_strict(rt, value.to_owned())?;
        let Some(next) = expanded.borrow().get() else {
            return Ok(reduced);
        };
        e = next.to_owned();
    }
}

fn reduce_nested_in<C: Core>(
    rt: &mut Rt<H<C>>,
    mut e: Obj<lean::Expr>,
    m: MetaArgs<'_>,
) -> R<Obj<IoResult<lean::Expr>>> {
    loop {
        if !super::boundary::discr_step_unchanged(rt, e.borrow(), m)? {
            let normalized = meta_call!(rt, calls::whnf_core, m, e)?;
            let Some(value) = normalized.borrow().ok() else {
                return Ok(normalized.rethrow());
            };
            e = value.to_owned();
            drop(normalized);
            let unfolded = meta_call!(rt, calls::unfold_definition, m, e.clone(), false)?;
            let Some(option) = unfolded.borrow().ok() else {
                return Ok(unfolded.rethrow());
            };
            if let Some(next) = option.get() {
                e = next.to_owned();
                continue;
            }
        }
        if !matches!(e.borrow().view(rt)?, ExprView::Lam(_)) {
            return Ok(Obj::<IoResult<lean::Expr>>::ok(e));
        }
        let expanded = calls::eta_expanded_strict(rt, e.clone())?;
        let Some(next) = expanded.borrow().get() else {
            return Ok(Obj::<IoResult<lean::Expr>>::ok(e));
        };
        e = next.to_owned();
    }
}

macro_rules! reduce_prim {
    ($name:ident, $body:ident, $sig:ident) => {
        lean_rt::prim! {
            fn $name[C: Core](rt: H<C>) for lean_rt::overrides::$sig => (e, ctx, state, core_ctx, core_state, _w) -> Obj<IoResult<lean::Expr>> {
                $body(rt, e, MetaArgs { ctx, state, core_ctx, core_state })
            }
        }
    };
}
reduce_prim!(reduce_step, reduce_step_in, DiscrTreeReduceUntilBadKeyStep);
reduce_prim!(reduce_root, reduce_root_in, DiscrTreeReduceUntilBadKey);
reduce_prim!(reduce_nested, reduce_nested_in, DiscrTreeReduce);

pub(super) fn register<C: Core>(rt: &mut Rt<H<C>>) {
    rt.over_sig(match_core::<C>());
    rt.over_sig(reduce_nested::<C>());
    rt.over_sig(keys::key_args::<C>());
    rt.over_sig(reduce_root::<C>());
    rt.over_sig(reduce_step::<C>());
    rt.over_sig(match_loop::<C>());
}

#[cfg(test)]
mod tests {
    use crate::elab::lean_meta::lend::Lend as _;
    use super::super::metam::testing::{core_context, core_state, meta_state};
    use super::super::metam::{MetaFn, With};
    use lean_rt::typed::Fun;
    use super::super::terms::testing::lean_and_host;
    use super::*;

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn root_reduction_matches_lean_at_good_and_bad_keys() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            super::super::set_imports(&["Lean".into()]);
            let mut layer = super::super::Meta::<Native>::load().expect("meta image");
            let mut elab = crate::elab::Elab::new(Native::new(crate::env::Store::empty(),
                crate::env::Env::new(Vec::new()), crate::info::Info::default()));
            use crate::env::{Block, Const, Hints, Kind};
            let prop = elab.m.st.prop();
            let name = elab.m.st.names.of("RootReduction.atom");
            elab.m.env.push(Const { name, lparams: vec![], ty: prop, kind: Kind::Axiom, unsafe_: false });
            let atom = elab.m.st.cnst(name, &[]);
            let alias_name = elab.m.st.names.of("RootReduction.alias");
            let value = elab.m.st.persist(atom).unwrap();
            elab.m.env.push(Const { name: alias_name, lparams: vec![], ty: prop,
                kind: Kind::Def { value, hints: Hints::Abbrev, all: Block::Alone, partial: false }, unsafe_: false });
            let alias = elab.m.st.cnst(alias_name, &[]);
            let sort = elab.m.st.sort(crate::level::LevelStore::ZERO);
            let literal = elab.m.st.nat_lit(7);
            let natural = elab.m.new_mvar(prop, crate::meta::MKind::Natural);
            let synthetic = elab.m.new_mvar(prop, crate::meta::MKind::SyntheticOpaque);
            layer.rt.with_test_elab(&mut elab, |rt| {
                let env = super::super::env::environment(rt, crate::name::Name::ANON).unwrap().into_obj();
                let f = super::super::fun(rt, "Lean.Meta.instInhabitedContext");
                let f: Fun<(), Obj<lean::MetaContext>> = rt.typed_fn(f);
                let ctx = rt.call_fn(f, ()).unwrap();
                let state = meta_state(rt, &[atom, alias, sort, literal, natural, synthetic]);
                assert!(!state.borrow().get(rt).postponed().is_scalar());
                let core_ctx = core_context(rt, 1000);
                let core_state = core_state(rt, env);
                let m = MetaArgs { ctx: ctx.borrow(), state: state.borrow(), core_ctx: core_ctx.borrow(), core_state: core_state.borrow() };
                let terms = [super::super::handles::term(&mut rt.host, atom),
                    super::super::handles::term(&mut rt.host, alias),
                    super::super::handles::term(&mut rt.host, sort),
                    super::super::handles::term(&mut rt.host, literal),
                    super::super::handles::term(&mut rt.host, natural),
                    super::super::handles::term(&mut rt.host, synthetic)];
                for e in &terms {
                    for name in ["Lean.Meta.DiscrTree.reduce",
                        "_private.Lean.Meta.DiscrTree.Main.0.Lean.Meta.DiscrTree.reduceUntilBadKey.step",
                        "_private.Lean.Meta.DiscrTree.Main.0.Lean.Meta.DiscrTree.reduceUntilBadKey"] {
                        let id = super::super::fun(rt, name);
                        let f: MetaFn<(Obj<lean::Expr>,), lean::Expr> = rt.typed_fn(id);
                        let (stock, native) = lean_and_host(rt, f, &[id], ((*e).clone(),).meta(m)).unwrap();
                        let stock = stock.borrow().ok().expect("Lean reduces the term").to_owned();
                        let native = native.borrow().ok().expect("native reduction of the term").to_owned();
                        assert!(super::super::terms::eq(rt, stock.borrow(), native.borrow(), false).unwrap());
                    }
                    let id = super::super::fun(rt, "_private.Lean.Meta.DiscrTree.Main.0.Lean.Meta.DiscrTree.getKeyArgs");
                    let f: MetaFn<(Obj<lean::Expr>, u8, u8), KeyResult> = rt.typed_fn(id);
                    for is_match in [0, 1] { for root in [0, 1] {
                        let (stock, native) = lean_and_host(rt, f, &[id], ((*e).clone(), is_match, root).meta(m)).unwrap();
                        let (stock, native) = (stock.borrow().ok().expect("Lean constructs a key"),
                            native.borrow().ok().expect("native key construction"));
                        assert!(!key_lt(stock.fst(), native.fst()) && !key_lt(native.fst(), stock.fst()));
                        let (expected, actual) = (stock.snd(), native.snd());
                        assert_eq!(expected.len(), actual.len());
                        for (x, y) in expected.iter().zip(actual.iter()) {
                            assert!(super::super::terms::eq(rt, x, y, false).unwrap());
                        }
                    } }
                }
                let values = Obj::<Array<Any>>::array_of(std::iter::once(Obj::scalar(7)));
                let trie = Obj::<Trie>::node(values.clone(), Obj::array_of(std::iter::empty()));
                let todo = Obj::<Array<lean::Expr>>::array_of(std::iter::empty());
                let initial = Obj::<Array<Any>>::array_of(std::iter::once(Obj::scalar(3)));
                let matched = match_loop_in(rt, todo, trie.borrow(), initial, m).unwrap();
                let values = matched.borrow().ok().expect("matching an empty todo");
                assert_eq!(values.len(), 2);
                assert_eq!(values.get(0).unwrap().unbox(), 3);
                assert_eq!(values.get(1).unwrap().unbox(), 7);
            });
        }).unwrap().join().unwrap();
    }
}
