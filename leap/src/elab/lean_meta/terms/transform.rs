//! Memoized Meta.transform on the expression cache shared with Lean's binder visitors.
#![forbid(unsafe_code)]
use super::*;
use super::super::fun;
use lean_rt::typed::Erased;
use lean_rt::view::{IoResult, Str, StRef};
use lean_rt::views::AssocListView;

const VISIT: &str = "_private.Lean.Meta.Transform.0.Lean.Meta.transformWithCache.visit._at_.Lean.Meta.transform._at_.Lean.Meta.Sym.unfoldReducible.spec_0.spec_0";

/// The cache `Meta.transform` threads through its visitor: `ExprStructEq` keys (terms, by structural equality and
/// `Expr.data`'s hash) and their results, in a cell.
type Cache = StRef<lean::HashMapRaw<lean::Expr, lean::Expr>>;

/// The visitor's arguments, as Lean's code passes them: the pre- and post-steps, its three flags, the term, the cache,
/// and the Meta and Core contexts and states.
type VisitArgs<'a> = (Obj, Obj, bool, bool, bool, Obj<lean::Expr>, Ref<'a, Cache>, Ref<'a, lean::MetaContext>, Ref<'a, StRef<lean::MetaState>>, Ref<'a, lean::CoreContext>, Ref<'a, StRef<lean::CoreState>>, Erased);

/// The visitor's Lean helpers: its component name, its body (the cache miss: the steps, binders and children) and
/// its cache insertion.
pub(super) struct Visit {
    component: Fun<(), Obj<Str>>,
    body: Fun<(Obj<Str>, Obj, Obj<lean::Expr>, Obj, bool, bool, bool, Ref<'static, Cache>, Ref<'static, lean::MetaContext>, Ref<'static, StRef<lean::MetaState>>, Ref<'static, lean::CoreContext>, Ref<'static, StRef<lean::CoreState>>, Erased), Obj<IoResult<lean::Expr>>>,
    save: Fun<(Ref<'static, Cache>, Obj<lean::Expr>, Obj<lean::Expr>, Erased), Obj>,
}

impl Visit {
    pub(super) fn resolve<C: Core>(rt: &mut Rt<H<C>>) -> Visit {
        let [component, body, save] = ["_closed_0", "_lam_1", "_lam_2"].map(|suffix| fun(rt, &format!("{VISIT}.{suffix}")));
        Visit { component: rt.typed_fn(component), body: rt.typed_fn(body), save: rt.typed_fn(save) }
    }
}

/// The value `cache` (a `Raw₀` keyed by `ExprStructEq`) has for `e`, borrowed from the cache.
fn cached<'a, C: Core>(rt: &mut Rt<H<C>>, cache: Ref<'a, lean::HashMapRaw<lean::Expr, lean::Expr>>, e: E) -> R<Option<E<'a>>> {
    let hash = expr_data(rt, e)? as u32;
    let buckets = cache.buckets();
    // ExprStructEq uses Expr.data.hash; Raw₀ folds its upper sixteen bits into the bucket index.
    let i = ((hash ^ (hash >> 16)) as usize) & (buckets.len() - 1);
    let mut bucket = buckets.get(i).expect("a bucket of the hash");
    while let AssocListView::Cons(c) = bucket.view() {
        let key = c.key();
        if e.same(key) || super::queries::expr_eq(rt, e, key, true)? {
            return Ok(Some(c.value()));
        }
        bucket = c.tail();
    }
    Ok(None)
}

lean_rt::prim! {
    fn visit[C: Core](rt: H<C>) for lean_rt::overrides::TransformTransformWithCacheVisitAtSpec0 => (pre, post, f1, f2, f3, e, cache, mctx, ms, cctx, cs, w) -> Obj<IoResult<lean::Expr>> {
        let table = cache.get(rt).to_owned();
        if let Some(value) = cached(rt, table.borrow(), e.borrow())? {
            return Ok(io_ok(value.to_owned()));
        }
        drop(table);
        let (depth, max_depth) = (cctx.curr_rec_depth(), cctx.to_cold().max_rec_depth());
        let args: VisitArgs = (pre, post, f1, f2, f3, e, cache, mctx, ms, cctx, cs, w);
        let (Some(d), Some(max)) = (depth.small(), max_depth.small()) else { return rt.fallback_fn(args) };
        if d == usize::MAX / 2 || (max != 0 && d == max) { return rt.fallback_fn(args) }
        let (pre, post, f1, f2, f3, e, cache, mctx, ms, cctx, cs, w) = args;
        // The context one level deeper.
        let next = Obj::<lean::CoreContext>::new(cctx.to_cold().to_owned(), Obj::small(d + 1), cctx.ref_().to_owned(), cctx.option_flags(), cctx.suppress_elab_errors(), cctx.check_deprecated(), cctx.is_recording_deps());
        let v = &fns(rt).transform_visit;
        let (component, body, save) = (v.component, v.body, v.save);
        let component = rt.call_fn(component, ())?;
        // The body checks cancellation and heartbeats, calls the supplied pre- and post-steps,
        // opens binders in MetaM, and reenters this visitor with the same cache reference.
        let io = rt.call_fn(body, (component, pre, e.clone(), post, f1, f2, f3, cache, mctx, ms, next.borrow(), cs, w))?;
        if let Some(value) = io.borrow().ok() {
            rt.call_fn(save, (cache, e, value.to_owned(), Erased))?;
        }
        Ok(io)
    }
}

pub(super) fn register<C: Core>(rt: &mut Rt<H<C>>) {
    rt.over_sig(visit::<C>());
}

#[cfg(test)]
mod tests {
    use super::*;
    use super::super::super as layer;
    use super::super::super::metam::testing::{core_context, core_state};
    use super::super::testing::lean;
    use lean_rt::interp::{Kind, Own};

    thread_local! {
        /// Pre-step calls, with the recursion depth Lean supplied.
        static STEPS: std::cell::RefCell<Vec<(usize, usize)>> = Default::default();
    }

    lean_rt::prim! {
        fn pre[C: Core](rt: H<C>, e: Obj, _mctx: Obj, _ms: Obj, cctx: Obj, _cs: Obj, _w: Erased) -> Obj<IoResult<lean::TransformStep>> {
            let e = e.borrow().downcast::<lean::Expr>().map_err(lean_rt::interp::Trap)?.to_owned();
            let cctx = cctx.borrow().downcast::<lean::CoreContext>().map_err(lean_rt::interp::Trap)?.to_owned();
            let ExprView::Bvar(bvar) = e.borrow().view(rt)? else { unreachable!("the fixture visits bound variables") };
            let index = bvar.de_bruijn_index(rt)?.to_machine().expect("fixture bound variable index");
            STEPS.with_borrow_mut(|log| log.push((index, cctx.borrow().curr_rec_depth().to_machine().expect("fixture recursion depth"))));
            if index % 5 == 0 {
                return Ok(Obj::<IoResult<_>>::error(lean_rt::calls::mk_abort_tactic_exception(rt, Obj::scalar(0))?));
            }
            Ok(Obj::<IoResult<_>>::ok(Obj::<lean::TransformStep>::done(e)))
        }
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn meta_transform_cache_matches_ir_on_shared_terms_and_exceptions() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            layer::set_imports(&["Lean".into()]);
            let mut m = layer::Meta::<Native>::load().expect("meta image");
            let mut elab = crate::elab::Elab::new(Native::new(crate::env::Store::empty(), crate::env::Env::new(Vec::new()), crate::info::Info::default()));
            use crate::elab::lean_meta::lend::Lend as _;
            m.rt.with_test_elab(&mut elab, |rt| {
                let visitor: Fun<VisitArgs<'static>, Obj<IoResult<lean::Expr>>> = { let f = fun(rt, VISIT); rt.typed_fn(f) };
                let callback = rt.fun_id_of(Obj::<lean::Name>::of_str("transformFixturePre").borrow());
                let primitive = pre::<Native>();
                rt.fns[callback as usize].kind = Kind::prim(primitive.imp, Own::Typed(primitive.sig));
                rt.fns[callback as usize].host = true;
                let pre = Obj::closure(callback, 6);
                let initial = Obj::<lean::HashMapRaw<lean::Expr, lean::Expr>>::new(Obj::small(0), Obj::array_of((0..16).map(|_| Obj::<lean::AssocList<lean::Expr, lean::Expr>>::nil())));
                let ctx = core_context(rt, 64);
                let env = layer::env::environment(rt, crate::name::Name::ANON).unwrap().into_obj();
                let cs = core_state(rt, env);
                let mctx = {
                    let f = fun(rt, "Lean.Meta.instInhabitedContext");
                    let f: Fun<(), Obj<lean::MetaContext>> = rt.typed_fn(f);
                    rt.call_fn(f, ()).unwrap()
                };
                let ms = {
                    let f = fun(rt, "Lean.Meta.instInhabitedState");
                    let f: Fun<(), Obj<lean::MetaState>> = rt.typed_fn(f);
                    let state = rt.call_fn(f, ()).unwrap();
                    rt.new_ref(state)
                };
                let terms: Vec<_> = (0..256).map(|i| mk_bvar(rt, (i * 23) % 79).unwrap()).collect();
                let mut results = Vec::new();
                for native in [false, true] {
                    let cache = rt.new_ref(initial.clone());
                    let mut answers = Vec::new();
                    for term in &terms {
                        let args: VisitArgs = (pre.clone(), pre.clone(), false, false, false, term.clone(), cache.borrow(),
                            mctx.borrow(), ms.borrow(), ctx.borrow(), cs.borrow(), Erased);
                        let out = if native { rt.call_fn(visitor, args) } else { lean(rt, visitor, &[], args) }.unwrap();
                        answers.push(out.borrow().ok().map(Ref::addr));
                    }
                    let steps = STEPS.with_borrow_mut(std::mem::take);
                    assert!(steps.iter().all(|&(_, depth)| depth == 1));
                    assert!(steps.len() < terms.len());
                    assert!(answers.iter().any(Option::is_none));
                    assert!(answers.iter().any(Option::is_some));
                    results.push((answers, steps));
                }
                assert_eq!(results[0], results[1]);
            });
        }).unwrap().join().unwrap();
    }
}
