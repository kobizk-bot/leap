//! Memoized Meta.transform on the expression cache shared with Lean's binder visitors.
#![forbid(unsafe_code)]
use super::*;
use super::super::fun;
use lean_rt::typed::Erased;
use lean_rt::view::{IoResult, Str, StRef};
use lean_rt::views::{AssocListView, TransformStepView};

const VISIT: &str = "_private.Lean.Meta.Transform.0.Lean.Meta.transformWithCache.visit._at_.Lean.Meta.transform._at_.Lean.Meta.Sym.unfoldReducible.spec_0.spec_0";

/// The cache `Meta.transform` threads through its visitor: `ExprStructEq` keys (terms, by structural equality and
/// `Expr.data`'s hash) and their results, in a cell.
type Cache = StRef<lean::HashMapRaw<lean::Expr, lean::Expr>>;

/// The visitor's arguments, as Lean's code passes them: the pre- and post-steps, its three flags, the term, the cache,
/// and the Meta and Core contexts and states.
type VisitArgs<'a> = (Obj, Obj, bool, bool, bool, Obj<lean::Expr>, Ref<'a, Cache>, Ref<'a, lean::MetaContext>, Ref<'a, StRef<lean::MetaState>>, Ref<'a, lean::CoreContext>, Ref<'a, StRef<lean::CoreState>>, Erased);

type UnfoldStepFn = Fun<(Obj<lean::Expr>, Ref<'static, lean::MetaContext>, Ref<'static, StRef<lean::MetaState>>, Ref<'static, lean::CoreContext>, Ref<'static, StRef<lean::CoreState>>, Erased), Obj<IoResult<lean::TransformStep>>>;

/// The visitor's Lean helpers: its component name, its body (the cache miss: the steps, binders and children) and
/// its cache insertion.
pub(super) struct Visit {
    component: Fun<(), Obj<Str>>,
    body: Fun<(Obj<Str>, Obj, Obj<lean::Expr>, Obj, bool, bool, bool, Ref<'static, Cache>, Ref<'static, lean::MetaContext>, Ref<'static, StRef<lean::MetaState>>, Ref<'static, lean::CoreContext>, Ref<'static, StRef<lean::CoreState>>, Erased), Obj<IoResult<lean::Expr>>>,
    save: Fun<(Ref<'static, Cache>, Obj<lean::Expr>, Obj<lean::Expr>, Erased), Obj>,
    unfold_step_ids: smallvec::SmallVec<[u32; 2]>,
    unfold_step: Option<UnfoldStepFn>,
    identity_post_ids: smallvec::SmallVec<[u32; 8]>,
}

impl Visit {
    pub(super) fn resolve<C: Core>(rt: &mut Rt<H<C>>) -> Visit {
        let [component, body, save] = ["_closed_0", "_lam_1", "_lam_2"].map(|suffix| fun(rt, &format!("{VISIT}.{suffix}")));
        let mut unfold_step_ids = smallvec::SmallVec::new();
        let mut unfold_step = None;
        for name in [
            "Lean.Meta.Sym.unfoldReducibleStep",
            "Lean.Meta.Sym.unfoldReducibleStep._boxed",
        ] {
            if let Some(id) = rt.find_str(name) {
                unfold_step_ids.push(id);
                if unfold_step.is_none() {
                    unfold_step = Some(rt.typed_fn(id));
                }
            }
        }
        let mut identity_post_ids = smallvec::SmallVec::new();
        for name in [
            "Lean.Meta.Sym.unfoldReducible._lam_0",
            "Lean.Meta.Sym.unfoldReducible._lam_0._boxed",
            "Lean.Meta.transform._at_.Lean.Meta.Sym.unfoldReducible.spec_0._lam_0",
            "Lean.Meta.transform._at_.Lean.Meta.Sym.unfoldReducible.spec_0._lam_0._boxed",
            "Lean.Meta.transform._lam_0",
            "Lean.Meta.transform._lam_0._boxed",
            "Lean.Meta.transform._lam_1",
            "Lean.Meta.transform._lam_1._boxed",
            "Lean.Meta.transformWithCache._lam_1",
            "Lean.Meta.transformWithCache._lam_1._boxed",
        ] {
            if let Some(id) = rt.find_str(name) {
                identity_post_ids.push(id);
            }
        }
        Visit {
            component: rt.typed_fn(component),
            body: rt.typed_fn(body),
            save: rt.typed_fn(save),
            unfold_step_ids,
            unfold_step,
            identity_post_ids,
        }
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

enum UnfoldStep {
    Expr(Obj<lean::Expr>),
    Error(Obj<IoResult<lean::Expr>>),
}

/// Shared cache for a single `Lean.Meta.Sym.unfoldReducible` (`transformWithCache`) call,
/// kept on `MetaHost` keyed by `lean_cache.addr()` so binder reentries through Lean's `body`
/// share all cached results (including shallow closed subterms) with the native traversal.
#[derive(Default)]
pub(in crate::elab::lean_meta) struct UnfoldCache {
    ptr_cache: FxHashMap<usize, Obj<lean::Expr>>,
    hash_cache: FxHashMap<u32, smallvec::SmallVec<[(Obj<lean::Expr>, Obj<lean::Expr>); 1]>>,
}

#[cfg(test)]
thread_local! {
    static UNFOLD_NATIVE_VISITS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

impl UnfoldCache {
    fn lookup<C: Core>(rt: &mut Rt<H<C>>, slot: usize, e: E, hash: u32) -> R<Option<Obj<lean::Expr>>> {
        let cache = &rt.host.unfold_reducible_caches[slot].1;
        if let Some(value) = cache.ptr_cache.get(&e.addr()) {
            return Ok(Some(value.clone()));
        }
        let len = match cache.hash_cache.get(&hash) {
            Some(entries) => entries.len(),
            None => return Ok(None),
        };
        for i in 0..len {
            let (key, val) = {
                let (k, v) = &rt.host.unfold_reducible_caches[slot].1.hash_cache[&hash][i];
                (k.clone(), v.clone())
            };
            if super::queries::expr_eq(rt, key.borrow(), e, true)? {
                // Do not insert `e.addr()` into `ptr_cache` without retaining `e`: transient unfolding
                // results can be freed and their addresses reused while this cache stays live.
                return Ok(Some(val));
            }
        }
        Ok(None)
    }

    fn insert<C: Core>(rt: &mut Rt<H<C>>, slot: usize, e: E, hash: u32, out: Obj<lean::Expr>) {
        let cache = &mut rt.host.unfold_reducible_caches[slot].1;
        cache.ptr_cache.insert(e.addr(), out.clone());
        // Retaining `e.to_owned()` in `hash_cache` pins `e.addr()` for the lifetime of this cache.
        cache.hash_cache.entry(hash).or_default().push((e.to_owned(), out));
    }
}

struct UnfoldReducible<'a> {
    pre: Ref<'a>,
    post: Ref<'a>,
    lean_cache: Ref<'a, Cache>,
    lean_cache_nonempty: bool,
    mctx: Ref<'a, lean::MetaContext>,
    ms: Ref<'a, StRef<lean::MetaState>>,
    cctx: Ref<'a, lean::CoreContext>,
    cs: Ref<'a, StRef<lean::CoreState>>,
    component: Obj<Str>,
    unfold_step: UnfoldStepFn,
    env: Obj,
    cache_slot: usize,
}

impl UnfoldReducible<'_> {
    fn next_cctx(&self, next_depth: usize) -> Obj<lean::CoreContext> {
        Obj::<lean::CoreContext>::new(
            self.cctx.to_cold().to_owned(),
            Obj::small(next_depth),
            self.cctx.ref_().to_owned(),
            self.cctx.option_flags(),
            self.cctx.suppress_elab_errors(),
            self.cctx.check_deprecated(),
            self.cctx.is_recording_deps(),
        )
    }

    fn visit<C: Core>(&mut self, rt: &mut Rt<H<C>>, e: E, depth: usize, max_depth: usize) -> R<UnfoldStep> {
        #[cfg(test)]
        UNFOLD_NATIVE_VISITS.with(|c| c.set(c.get() + 1));
        let hash = expr_data(rt, e)? as u32;
        if let Some(value) = UnfoldCache::lookup(rt, self.cache_slot, e, hash)? {
            return Ok(UnfoldStep::Expr(value));
        }
        if self.lean_cache_nonempty {
            let table = self.lean_cache.get(rt).to_owned();
            if let Some(value) = cached(rt, table.borrow(), e)? {
                let out = value.to_owned();
                drop(table);
                UnfoldCache::insert(rt, self.cache_slot, e, hash, out.clone());
                return Ok(UnfoldStep::Expr(out));
            }
        }
        if depth == usize::MAX / 2 || (max_depth != 0 && depth == max_depth) {
            let at_depth = self.next_cctx(depth);
            let err = rt.fallback_fn((
                self.pre.to_owned(),
                self.post.to_owned(),
                false,
                false,
                false,
                e.to_owned(),
                self.lean_cache,
                self.mctx,
                self.ms,
                at_depth.borrow(),
                self.cs,
                Erased,
            ))?;
            return Ok(UnfoldStep::Error(err));
        }
        let view = e.view(rt)?;
        if matches!(view, ExprView::Lam(_) | ExprView::ForallE(_) | ExprView::LetE(_)) {
            let next = self.next_cctx(depth + 1);
            let body = fns(rt).transform_visit.body;
            let io = rt.call_fn(
                body,
                (
                    self.component.clone(),
                    self.pre.to_owned(),
                    e.to_owned(),
                    self.post.to_owned(),
                    false,
                    false,
                    false,
                    self.lean_cache,
                    self.mctx,
                    self.ms,
                    next.borrow(),
                    self.cs,
                    Erased,
                ),
            )?;
            self.env = self.cs.get(rt).env().to_owned();
            let Some(val) = io.borrow().ok() else {
                return Ok(UnfoldStep::Error(io));
            };
            let out = val.to_owned();
            UnfoldCache::insert(rt, self.cache_slot, e, hash, out.clone());
            return Ok(UnfoldStep::Expr(out));
        }
        if let Some(err) = super::super::boundary::check_system_of(rt, Ok(self.component.borrow()), self.cctx, self.cs)? {
            return Ok(UnfoldStep::Error(err.rethrow()));
        }
        // `pre := unfoldReducibleStep`: only fires when `e.getAppFn` is a reducible non-projection non-gadget const.
        let mut head = e;
        while let ExprView::App(a) = head.view(rt)? {
            head = a.fn_(rt)?;
        }
        let mut cur_owned: Option<Obj<lean::Expr>> = None;
        let is_candidate = if let ExprView::Const(c) = head.view(rt)? {
            let cname = c.decl_name(rt)?;
            super::queries::is_unfold_reducible_candidate(rt, self.env.borrow(), cname)?
        } else {
            false
        };
        if is_candidate {
            let next = self.next_cctx(depth + 1);
            let io = rt.call_fn(
                self.unfold_step,
                (e.to_owned(), self.mctx, self.ms, next.borrow(), self.cs, Erased),
            )?;
            self.env = self.cs.get(rt).env().to_owned();
            let Some(step) = io.borrow().ok() else {
                return Ok(UnfoldStep::Error(io.rethrow()));
            };
            match step.view() {
                TransformStepView::Done(d) => {
                    let out = d.e().to_owned();
                    UnfoldCache::insert(rt, self.cache_slot, e, hash, out.clone());
                    return Ok(UnfoldStep::Expr(out));
                }
                TransformStepView::Visit(v) => {
                    let next_e = v.e().to_owned();
                    let res = self.visit(rt, next_e.borrow(), depth + 1, max_depth)?;
                    return match res {
                        UnfoldStep::Expr(out) => {
                            UnfoldCache::insert(rt, self.cache_slot, e, hash, out.clone());
                            Ok(UnfoldStep::Expr(out))
                        }
                        other => Ok(other),
                    };
                }
                TransformStepView::Continue(c) => {
                    if let Some(replaced) = c.e().get() {
                        cur_owned = Some(replaced.to_owned());
                    }
                }
            }
        }
        let cur = cur_owned.as_ref().map_or(e, |o| o.borrow());
        let out = match cur.view(rt)? {
            ExprView::App(_) => {
                let (f, args) = spine(rt, cur)?;
                let nf = match self.visit(rt, f, depth + 1, max_depth)? {
                    UnfoldStep::Expr(r) => r,
                    other => return Ok(other),
                };
                let mut changed = !nf.borrow().same(f);
                let mut nargs: smallvec::SmallVec<[Obj<lean::Expr>; 8]> = smallvec::SmallVec::with_capacity(args.len());
                for arg in args {
                    let na = match self.visit(rt, arg, depth + 1, max_depth)? {
                        UnfoldStep::Expr(r) => r,
                        other => return Ok(other),
                    };
                    changed |= !na.borrow().same(arg);
                    nargs.push(na);
                }
                if changed {
                    let mut acc = nf;
                    for na in nargs {
                        acc = mk_app(rt, acc, na)?;
                    }
                    acc
                } else {
                    cur.to_owned()
                }
            }
            ExprView::Mdata(v) => {
                let child = v.expr(rt)?;
                let nc = match self.visit(rt, child, depth + 1, max_depth)? {
                    UnfoldStep::Expr(r) => r,
                    other => return Ok(other),
                };
                if nc.borrow().same(child) {
                    cur.to_owned()
                } else {
                    let data = v.data(rt)?.to_owned();
                    mk_mdata(rt, data, nc)?
                }
            }
            ExprView::Proj(v) => {
                let child = v.struct_(rt)?;
                let nc = match self.visit(rt, child, depth + 1, max_depth)? {
                    UnfoldStep::Expr(r) => r,
                    other => return Ok(other),
                };
                if nc.borrow().same(child) {
                    cur.to_owned()
                } else {
                    let name = v.type_name(rt)?.to_owned();
                    let idx = v.idx(rt)?.to_owned();
                    mk_proj(rt, name, idx, nc)?
                }
            }
            ExprView::Lam(_) | ExprView::ForallE(_) | ExprView::LetE(_) => {
                let next = self.next_cctx(depth + 1);
                let body = fns(rt).transform_visit.body;
                let io = rt.call_fn(
                    body,
                    (
                        self.component.clone(),
                        self.pre.to_owned(),
                        cur.to_owned(),
                        self.post.to_owned(),
                        false,
                        false,
                        false,
                        self.lean_cache,
                        self.mctx,
                        self.ms,
                        next.borrow(),
                        self.cs,
                        Erased,
                    ),
                )?;
                self.env = self.cs.get(rt).env().to_owned();
                let Some(val) = io.borrow().ok() else {
                    return Ok(UnfoldStep::Error(io));
                };
                val.to_owned()
            }
            _ => cur.to_owned(),
        };
        UnfoldCache::insert(rt, self.cache_slot, e, hash, out.clone());
        Ok(UnfoldStep::Expr(out))
    }
}

fn is_unfold_reducible_call<C: Core>(rt: &Rt<H<C>>, pre: Ref<'_>, post: Ref<'_>, f1: bool, f2: bool, f3: bool) -> Option<UnfoldStepFn> {
    if f1 || f2 || f3 {
        return None;
    }
    let v = &fns(rt).transform_visit;
    let step_fn = v.unfold_step?;
    let pc = pre.closure()?;
    if pc.fixed() != 0 || !v.unfold_step_ids.contains(&pc.fun_id()) {
        return None;
    }
    let qc = post.closure()?;
    if qc.fixed() != 0 || !v.identity_post_ids.contains(&qc.fun_id()) {
        return None;
    }
    Some(step_fn)
}

lean_rt::prim! {
    fn visit[C: Core](rt: H<C>) for lean_rt::overrides::TransformTransformWithCacheVisitAtSpec0 => (pre, post, f1, f2, f3, e, cache, mctx, ms, cctx, cs, w) -> Obj<IoResult<lean::Expr>> {
        let table = cache.get(rt).to_owned();
        let lean_cache_nonempty = table.borrow().size().small() != Some(0);
        if lean_cache_nonempty && let Some(value) = cached(rt, table.borrow(), e.borrow())? {
            return Ok(io_ok(value.to_owned()));
        }
        drop(table);
        let (depth, max_depth) = (cctx.curr_rec_depth(), cctx.to_cold().max_rec_depth());
        if let Some(unfold_step) = is_unfold_reducible_call(rt, pre.borrow(), post.borrow(), f1, f2, f3)
            && let (Some(d), Some(max)) = (depth.small(), max_depth.small())
        {
            let cache_addr = cache.addr();
            let existing_slot = rt.host.unfold_reducible_caches.iter().rposition(|(a, _)| *a == cache_addr);
            // Check the shared active cache BEFORE the recursion-depth check, matching Lean's `transformWithCache.visit`.
            if let Some(slot) = existing_slot {
                let hash = expr_data(rt, e.borrow())? as u32;
                if let Some(value) = UnfoldCache::lookup(rt, slot, e.borrow(), hash)? {
                    return Ok(io_ok(value));
                }
            }
            if d == usize::MAX / 2 || (max != 0 && d == max) {
                return rt.fallback_fn((pre, post, f1, f2, f3, e, cache, mctx, ms, cctx, cs, w));
            }
            let component_fn = fns(rt).transform_visit.component;
            let component = rt.call_fn(component_fn, ())?;
            let env = cs.get(rt).env().to_owned();
            let (cache_slot, owns_cache) = match existing_slot {
                Some(slot) => (slot, false),
                None => {
                    rt.host.unfold_reducible_caches.push((cache_addr, UnfoldCache::default()));
                    (rt.host.unfold_reducible_caches.len() - 1, true)
                }
            };
            let mut u = UnfoldReducible {
                pre: pre.borrow(),
                post: post.borrow(),
                lean_cache: cache,
                lean_cache_nonempty,
                mctx,
                ms,
                cctx,
                cs,
                component,
                unfold_step,
                env,
                cache_slot,
            };
            let res = u.visit(rt, e.borrow(), d, max);
            drop(u);
            if owns_cache {
                rt.host.unfold_reducible_caches.truncate(cache_slot);
            }
            return match res? {
                UnfoldStep::Expr(out) => Ok(io_ok(out)),
                UnfoldStep::Error(err) => Ok(err),
            };
        }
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

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn unfold_reducible_native_matches_lean_ir() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            layer::set_imports(&["Lean".into()]);
            let mut m = layer::Meta::<Native>::load().expect("meta image");
            let mut elab = crate::elab::Elab::new(Native::new(
                crate::env::Store::empty(),
                crate::env::Env::new(Vec::new()),
                crate::info::Info::default(),
            ));
            let f_name = elab.m.st().names.of("UnfoldNativeTest.idNat");
            let nat_name = elab.m.st().names.of("Nat");
            let nat_ty = elab.m.st().cnst(nat_name, &[]);
            let x_name = elab.m.st().names.of("x");
            let f_ty = elab.m.st().pi(x_name, crate::expr::BI::Default, nat_ty, nat_ty);
            let b0 = elab.m.st().bvar(0);
            let f_val = elab.m.st().lam(x_name, crate::expr::BI::Default, nat_ty, b0);
            let u1 = elab.m.st().lv.succ(crate::level::Level(0));
            let type0 = elab.m.st().sort(u1);
            elab.m.env.push(crate::env::Const {
                name: nat_name,
                lparams: Vec::new(),
                ty: type0,
                kind: crate::env::Kind::Axiom,
                unsafe_: false,
            });
            elab.m.env.push(crate::env::Const {
                name: f_name,
                lparams: Vec::new(),
                ty: f_ty,
                kind: crate::env::Kind::Def { value: f_val, hints: crate::env::Hints::Abbrev, all: crate::env::Block::Alone, partial: false },
                unsafe_: false,
            });
            elab.m.info_mut().red.insert(f_name, crate::info::Red::Reducible);

            m.rt.with_test_elab(&mut elab, |rt| {
                let v = &fns(rt).transform_visit;
                assert!(!v.unfold_step_ids.is_empty(), "unfoldReducibleStep must resolve");
                assert!(!v.identity_post_ids.is_empty(), "identity post closure must resolve");
                type UnfoldFn = Fun<(Obj<lean::Expr>, Ref<'static, lean::MetaContext>, Ref<'static, StRef<lean::MetaState>>, Ref<'static, lean::CoreContext>, Ref<'static, StRef<lean::CoreState>>, Erased), Obj<IoResult<lean::Expr>>>;
                let unfold_fn: UnfoldFn = {
                    let f = fun(rt, "Lean.Meta.Sym.unfoldReducible");
                    rt.typed_fn(f)
                };
                let ctx = core_context(rt, 64);
                let env = layer::env::environment(rt, crate::name::Name::ANON).unwrap().into_obj();
                let cs = core_state(rt, env);
                let mctx = {
                    let f = fun(rt, "Lean.Meta.instInhabitedContext");
                    let f: Fun<(), Obj<lean::MetaContext>> = rt.typed_fn(f);
                    rt.call_fn(f, ()).unwrap()
                };
                let base = layer::state::record_base(rt).unwrap();
                let ms = {
                    let f = fun(rt, "Lean.Meta.instInhabitedState");
                    let f: Fun<(), Obj<lean::MetaState>> = rt.typed_fn(f);
                    let default = rt.call_fn(f, ()).unwrap();
                    let d = default.borrow();
                    let state = Obj::<lean::MetaState>::new(
                        base,
                        d.cache().to_owned(),
                        d.zeta_delta_f_var_ids().to_owned(),
                        d.postponed().to_owned(),
                        d.diag().to_owned(),
                    );
                    rt.new_ref(state)
                };
                let module = rt.elab().module;
                let mod_str = rt.elab().m.st_ref().names.display(module).to_string();
                layer::log_record(|| mod_str.clone(), &crate::record::Record::Reducibility {
                    name: f_name,
                    status: "reducible".to_string(),
                    scope: None,
                }, 0);
                let c_id = constructors::mk_const(rt, Obj::<lean::Name>::of_str("UnfoldNativeTest.idNat"), Obj::list_of(std::iter::empty())).unwrap();
                let c_nat = constructors::mk_const(rt, Obj::<lean::Name>::of_str("Nat"), Obj::list_of(std::iter::empty())).unwrap();
                let app1 = mk_app(rt, c_id.clone(), c_nat.clone()).unwrap();
                let app2 = mk_app(rt, app1.clone(), app1.clone()).unwrap();
                let lam = mk_binding(rt, LAM, Obj::<lean::Name>::of_str("y"), c_nat.clone(), app2.clone(), 0).unwrap();
                // Term with a shared closed subterm (`app2`) visited shallowly and again beneath nested binders.
                let lam2 = mk_binding(rt, LAM, Obj::<lean::Name>::of_str("z"), c_nat.clone(), lam.clone(), 0).unwrap();
                let shared_under_binder = mk_app(rt, app2.clone(), lam2).unwrap();
                let disabled = [
                    fun(rt, "Lean.Meta.Sym.isUnfoldReducibleTarget"),
                    fun(rt, "Lean.Meta.Sym.isUnfoldReducibleTarget._redArg"),
                    fun(rt, VISIT),
                ];
                for (idx, term) in [c_nat.clone(), app1.clone(), app2.clone(), lam.clone(), shared_under_binder.clone()].into_iter().enumerate() {
                    let ref_before = UNFOLD_NATIVE_VISITS.with(|c| c.get());
                    let args = (term.clone(), mctx.borrow(), ms.borrow(), ctx.borrow(), cs.borrow(), Erased);
                    let expected = lean(rt, unfold_fn, &disabled, args).unwrap();
                    assert_eq!(
                        UNFOLD_NATIVE_VISITS.with(|c| c.get()),
                        ref_before,
                        "reference run must not execute native UnfoldReducible"
                    );
                    let args2 = (term.clone(), mctx.borrow(), ms.borrow(), ctx.borrow(), cs.borrow(), Erased);
                    let actual = rt.call_fn(unfold_fn, args2).unwrap();
                    if idx > 0 {
                        assert!(
                            UNFOLD_NATIVE_VISITS.with(|c| c.get()) > ref_before,
                            "specialized UnfoldReducible path must execute for reducible term #{idx}"
                        );
                    }
                    let e_ok = expected.borrow().ok().expect("lean unfold ok");
                    let a_ok = actual.borrow().ok().expect("native unfold ok");
                    assert!(super::queries::expr_eq(rt, e_ok, a_ok, true).unwrap(), "unfoldReducible mismatch");
                }
                assert!(rt.host.unfold_reducible_caches.is_empty(), "active unfold cache stack must drain");

                // Tight maxRecDepth parity: Lean and native must agree on ok/error across every small depth
                // (specifically where `app2` is cached shallowly and reused under nested binders).
                for max_d in 1usize..=8 {
                    let tight = core_context(rt, max_d);
                    let ref_before = UNFOLD_NATIVE_VISITS.with(|c| c.get());
                    let args = (shared_under_binder.clone(), mctx.borrow(), ms.borrow(), tight.borrow(), cs.borrow(), Erased);
                    let expected = lean(rt, unfold_fn, &disabled, args).unwrap();
                    assert_eq!(
                        UNFOLD_NATIVE_VISITS.with(|c| c.get()),
                        ref_before,
                        "tight depth {max_d} reference run must not execute native UnfoldReducible"
                    );
                    let args2 = (shared_under_binder.clone(), mctx.borrow(), ms.borrow(), tight.borrow(), cs.borrow(), Erased);
                    let actual = rt.call_fn(unfold_fn, args2).unwrap();
                    assert!(
                        UNFOLD_NATIVE_VISITS.with(|c| c.get()) > ref_before,
                        "tight depth {max_d} native run must execute specialized UnfoldReducible"
                    );
                    match (expected.borrow().ok(), actual.borrow().ok()) {
                        (Some(e_ok), Some(a_ok)) => {
                            assert!(super::queries::expr_eq(rt, e_ok, a_ok, true).unwrap(), "tight depth {max_d} mismatch");
                        }
                        (None, None) => {}
                        (e, a) => panic!("tight depth {max_d} ok/err divergence: lean={} native={}", e.is_some(), a.is_some()),
                    }
                    assert!(rt.host.unfold_reducible_caches.is_empty());
                }

                // In-place logged reducibility record on the same `env` pointer must invalidate `ReducibleTargetCache`.
                let f_lean_name = Obj::<lean::Name>::of_str("UnfoldNativeTest.idNat");
                let env_ref_now = cs.borrow().get(rt).env().to_owned();
                assert!(super::queries::is_unfold_reducible_candidate(rt, env_ref_now.borrow(), f_lean_name.borrow()).unwrap());
                let target_fn: Fun<(Ref<'static, lean::Expr>, Ref<'static, lean::CoreContext>, Ref<'static, StRef<lean::CoreState>>, Erased), Obj<IoResult<Any>>> = {
                    let f = fun(rt, "Lean.Meta.Sym.isUnfoldReducibleTarget");
                    rt.typed_fn(f)
                };
                let t1 = rt.call_fn(target_fn, (app1.borrow(), ctx.borrow(), cs.borrow(), Erased)).unwrap();
                assert_eq!(t1.borrow().ok().map(|v| v.unbox() != 0), Some(true));
                layer::log_record(|| mod_str.clone(), &crate::record::Record::Reducibility {
                    name: f_name,
                    status: "semireducible".to_string(),
                    scope: None,
                }, 0);
                assert!(!super::queries::is_unfold_reducible_candidate(rt, env_ref_now.borrow(), f_lean_name.borrow()).unwrap());
                let t2 = rt.call_fn(target_fn, (app1.borrow(), ctx.borrow(), cs.borrow(), Erased)).unwrap();
                assert_eq!(t2.borrow().ok().map(|v| v.unbox() != 0), Some(false));
                // Logging reducibility back to reducible on the same `env` pointer must also invalidate `no_reducible`.
                layer::log_record(|| mod_str.clone(), &crate::record::Record::Reducibility {
                    name: f_name,
                    status: "reducible".to_string(),
                    scope: None,
                }, 0);
                assert!(super::queries::is_unfold_reducible_candidate(rt, env_ref_now.borrow(), f_lean_name.borrow()).unwrap());
                let t3 = rt.call_fn(target_fn, (app1.borrow(), ctx.borrow(), cs.borrow(), Erased)).unwrap();
                assert_eq!(t3.borrow().ok().map(|v| v.unbox() != 0), Some(true));
            });
        }).unwrap().join().unwrap();
    }
}
