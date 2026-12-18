//! Core expression transformations, using Lean's level normalizer, head beta reduction and system checks.
#![forbid(unsafe_code)]
use super::*;
use super::super::metam::{CoreArgs, With};
use lean_rt::typed::Erased;
use lean_rt::view::{IoResult, Str, StRef};

enum Step {
    Expr(Obj<lean::Expr>),
    /// Lean's exception, as the action's result.
    Error(Obj<IoResult<lean::Expr>>),
    Depth,
}

struct Normalize<'a> {
    core: CoreArgs<'a>,
    component: Obj<Str>,
    beta: bool,
    ptr_cache: FxHashMap<usize, Obj<lean::Expr>>,
    cache: FxHashMap<u32, smallvec::SmallVec<[(Obj<lean::Expr>, Obj<lean::Expr>); 1]>>,
}

impl Normalize<'_> {
    fn visit<C: Core>(&mut self, rt: &mut Rt<H<C>>, e: E, budget: usize) -> R<Step> {
        let addr = e.addr();
        if let Some(value) = self.ptr_cache.get(&addr) {
            return Ok(Step::Expr(value.clone()));
        }
        let hash = expr_data(rt, e)? as u32;
        if let Some(entries) = self.cache.get(&hash) {
            for (key, value) in entries {
                let same = if self.beta { super::queries::expr_eq(rt, key.borrow(), e, true)? } else { eq(rt, key.borrow(), e, true)? };
                if same { return Ok(Step::Expr(value.clone())); }
            }
        }
        // Core.transform increments the depth on each cache miss, including leaves. Its error path
        // runs from Lean's IR, with the original context and reference syntax.
        if budget == 0 { return Ok(Step::Depth); }
        if let Some(err) = super::super::boundary::check_system_of(rt, Ok(self.component.borrow()), self.core.ctx, self.core.state)? {
            return Ok(Step::Error(err.rethrow()));
        }
        macro_rules! visit {
            ($child:expr) => {
                match self.visit(rt, $child, budget - 1)? { Step::Expr(e) => e, out => return Ok(out) }
            };
        }
        let view = e.view(rt)?;
        let beta_head = self.beta && matches!(view, ExprView::App(_)) && {
            let (mut head, _) = spine(rt, e)?;
            while let ExprView::Mdata(m) = head.view(rt)? { head = m.expr(rt)?; }
            matches!(head.view(rt)?, ExprView::Lam(_))
        };
        let out = if beta_head {
            let reduced = lean_rt::calls::head_beta(rt, e.to_owned())?;
            let out = self.visit(rt, reduced.borrow(), budget - 1);
            drop(reduced);
            match out? { Step::Expr(e) => e, out => return Ok(out) }
        } else { match view {
            ExprView::Sort(s) if !self.beta => {
                let old = s.u(rt)?;
                if super::queries::level_normalized(rt, old)? {
                    e.to_owned()
                } else {
                    let new = lean_rt::calls::normalize_level(rt, old)?;
                    if new.borrow().same(old) { drop(new); e.to_owned() }
                    else { constructors::mk_sort(rt, new)? }
                }
            }
            ExprView::Const(c) if !self.beta => {
                let mut changed = false;
                let mut levels = Vec::new();
                for old in c.us(rt)?.iter() {
                    let new = if super::queries::level_normalized(rt, old)? {
                        old.to_owned()
                    } else {
                        lean_rt::calls::normalize_level(rt, old)?
                    };
                    changed |= !old.same(new.borrow());
                    levels.push(new);
                }
                if changed {
                    let us = Obj::<List<lean::Level>>::list_of(levels.into_iter());
                    let name = c.decl_name(rt)?.to_owned();
                    constructors::mk_const(rt, name, us)?
                } else {
                    drop(levels);
                    e.to_owned()
                }
            }
            ExprView::App(_) => {
                // Core.transform visits an application spine's head and arguments, then uses mkAppN;
                // it does not visit or cache the intermediate application nodes.
                let (head, args) = spine(rt, e)?;
                let new_head = visit!(head);
                let mut changed = !new_head.borrow().same(head);
                let mut new_args: smallvec::SmallVec<[Obj<lean::Expr>; 8]> = smallvec::SmallVec::with_capacity(args.len());
                for arg in args {
                    let a = visit!(arg);
                    changed |= !a.borrow().same(arg);
                    new_args.push(a);
                }
                if !changed {
                    drop((new_head, new_args));
                    e.to_owned()
                } else {
                    let mut r = new_head;
                    for a in new_args { r = mk_app(rt, r, a)?; }
                    r
                }
            }
            ExprView::Lam(b) => {
                let n = b.binder_name(rt)?.to_owned();
                let (oty, obody) = (b.binder_type(rt)?, b.body(rt)?);
                let (ty, body) = (visit!(oty), visit!(obody));
                if ty.borrow().same(oty) && body.borrow().same(obody) { drop((n, ty, body)); e.to_owned() }
                else { let bi = b.binder_info(rt)?; mk_binding(rt, LAM, n, ty, body, bi)? }
            }
            ExprView::ForallE(b) => {
                let n = b.binder_name(rt)?.to_owned();
                let (oty, obody) = (b.binder_type(rt)?, b.body(rt)?);
                let (ty, body) = (visit!(oty), visit!(obody));
                if ty.borrow().same(oty) && body.borrow().same(obody) { drop((n, ty, body)); e.to_owned() }
                else { let bi = b.binder_info(rt)?; mk_binding(rt, FORALL, n, ty, body, bi)? }
            }
            ExprView::LetE(l) => {
                let n = l.decl_name(rt)?.to_owned();
                let (oty, ov, ob) = (l.type_(rt)?, l.value(rt)?, l.body(rt)?);
                let (ty, v, b) = (visit!(oty), visit!(ov), visit!(ob));
                if ty.borrow().same(oty) && v.borrow().same(ov) && b.borrow().same(ob) { drop((n, ty, v, b)); e.to_owned() }
                else { let nd = l.nondep(rt)?; mk_let(rt, n, ty, v, b, nd)? }
            }
            ExprView::Mdata(m) => {
                let d = m.data(rt)?.to_owned();
                let old = m.expr(rt)?;
                let x = visit!(old);
                if x.borrow().same(old) { drop((d, x)); e.to_owned() } else { mk_mdata(rt, d, x)? }
            }
            ExprView::Proj(p) => {
                let (s, i) = (p.type_name(rt)?.to_owned(), p.idx(rt)?.to_owned());
                let old = p.struct_(rt)?;
                let x = visit!(old);
                if x.borrow().same(old) { drop((s, i, x)); e.to_owned() } else { mk_proj(rt, s, i, x)? }
            }
            _ => e.to_owned(),
        }};
        self.ptr_cache.insert(addr, out.clone());
        self.cache.entry(hash).or_default().push((e.to_owned(), out.clone()));
        Ok(Step::Expr(out))
    }
}

/// `Sym.normalizeLevels` (without `BETA`) and `Core.betaReduce` (with it): `Core.transform` of `e` in `CoreM`.
fn transform<C: Core, const BETA: bool>(rt: &mut Rt<H<C>>, e: Obj<lean::Expr>, core: CoreArgs) -> R<Obj<IoResult<lean::Expr>>> {
    if !BETA && super::queries::levels_normalized(rt, e.borrow())? {
        return Ok(io_ok(e));
    }
    let cold = core.ctx.to_cold();
    let (max, depth) = (cold.max_rec_depth(), core.ctx.curr_rec_depth());
    let budget = match (max.small(), depth.small()) {
        (Some(max), Some(depth)) => if max != 0 && depth <= max { max - depth } else { usize::MAX },
        _ => 0,
    };
    let mut n = Normalize {
        core,
        component: Obj::<Str>::string_of("transform"),
        beta: BETA,
        ptr_cache: FxHashMap::default(),
        cache: FxHashMap::default(),
    };
    let out = n.visit(rt, e.borrow(), budget);
    drop(n);
    match out? {
        Step::Expr(r) => Ok(io_ok(r)),
        Step::Error(r) => Ok(r),
        Step::Depth => {
            let f = rt.typed_fn(rt.current());
            rt.call_fn_ir(f, (e,).core(core))
        }
    }
}

lean_rt::prim! {
    fn normalize[C: Core](rt: H<C>) for lean_rt::overrides::SymNormalizeLevels => (e, ctx, state, _w) -> Obj<IoResult<lean::Expr>> {
        transform::<C, false>(rt, e, CoreArgs { ctx, state })
    }
}
lean_rt::prim! {
    fn beta_reduce[C: Core](rt: H<C>) for lean_rt::overrides::CoreBetaReduce => (e, ctx, state, _w) -> Obj<IoResult<lean::Expr>> {
        transform::<C, true>(rt, e, CoreArgs { ctx, state })
    }
}

pub(super) fn register<C: Core>(rt: &mut Rt<H<C>>) {
    rt.over_sig(normalize::<C>());
    rt.over_sig(beta_reduce::<C>());
}

#[cfg(test)]
mod tests {
    use crate::elab::lean_meta::lend::Lend as _;
    use super::*;
    use super::super::testing::lean_and_host;
    use lean_rt::typed::Fun;
    use lean_rt::view::{Array, Opt};

    /// A Core context whose recursion limit is `limit`, its other fields empty.
    fn core_context(limit: usize) -> Obj<lean::CoreContext> {
        let anonymous = Obj::<lean::Name>::anonymous_impl;
        let traces = Obj::<lean::HashMapRaw<lean::Name, Any>>::new(Obj::small(0), Obj::array_of(std::iter::once(Obj::<lean::AssocList<lean::Name, Any>>::nil())));
        let options = Obj::<lean::Options>::new(Obj::<lean::TreeImpl<lean::Name, lean::DataValue>>::leaf(), false);
        let cold = Obj::<lean::CoreColdContext>::new(Obj::<Str>::string_of(""), Obj::<lean::FileMap>::new(Obj::<Str>::string_of(""), Obj::array_of(std::iter::once(Obj::small(0)))), options, Obj::small(limit), anonymous(), Obj::list_of(std::iter::empty()),
            Obj::small(0), Obj::small(0), anonymous(), Obj::small(0), Obj::none(), traces);
        Obj::<lean::CoreContext>::new(cold, Obj::small(0), Obj::<lean::Syntax>::missing(), super::super::super::options::OPT_FLAGS_DEFAULT, false, 0, false)
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn normalization_matches_lean_with_structural_cache_and_recursion_limits() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            super::super::super::set_imports(&["Lean".into()]);
            let mut layer = super::super::super::Meta::<Native>::load().expect("meta image");
            let mut elab = crate::elab::Elab::new(Native::new(crate::env::Store::empty(), crate::env::Env::new(Vec::new()), crate::info::Info::default()));
            layer.rt.with_test_elab(&mut elab, |rt| {
                type Transform = Fun<(Obj<lean::Expr>, Ref<'static, lean::CoreContext>, Ref<'static, StRef<lean::CoreState>>, Erased), Obj<IoResult<lean::Expr>>>;
                let functions: [Transform; 2] = ["Lean.Meta.Sym.normalizeLevels", "Lean.Core.betaReduce"].map(|n| { let f = super::super::super::fun(rt, n); rt.typed_fn(f) });
                let z = || Obj::scalar(0);
                fn empty<V>() -> Obj<lean::PhmNode<lean::Name, V>> {
                    Obj::<lean::PhmNode<lean::Name, V>>::entries(Obj::array_of((0..32).map(|_| Obj::<lean::PhmEntry<lean::Name, V, lean::PhmNode<lean::Name, V>>>::null())))
                }
                let caches = Obj::<lean::CoreCache>::new(empty(), empty());
                let messages = lean_rt::calls::message_log_empty(rt).expect("Lean's empty message log");
                let info = lean_rt::calls::info_state_default(rt).expect("Lean's default info state");
                let empty_opts = Obj::<lean::Options>::new(Obj::<lean::TreeImpl<lean::Name, lean::DataValue>>::leaf(), false).erase();
                let recorded_deps = Obj::ctor(0, [Obj::<Array<Any>>::array_of(std::iter::empty()).erase(), empty_opts, Obj::<Array<Any>>::array_of(std::iter::empty()).erase(), Obj::small(0).erase(), Obj::small(0).erase(), Obj::small(0).erase()], 0);
                let state = rt.new_ref(Obj::<lean::CoreState>::new(z(), Obj::small(0), Obj::<lean::NameGenerator>::new(Obj::<lean::Name>::of_str("_uniq"), Obj::small(1)), Obj::<lean::DeclNameGenerator>::new(Obj::<lean::Name>::anonymous_impl(), Obj::small(1), Obj::list_of(std::iter::empty())), z(), caches, recorded_deps, messages, info, Obj::<Array<Any>>::array_of(std::iter::empty())));
                let name = Obj::<lean::Name>::of_str("u");
                let param = constructors::mk_level_param(name.clone());
                let succ = constructors::mk_level_succ(rt, param.clone()).unwrap();
                let max = constructors::mk_level_max(rt, false, param.clone(), succ.clone()).unwrap();
                let mut pool = Vec::new();
                for u in [Obj::<lean::Level>::zero_impl(), param, succ, max] {
                    pool.push(constructors::mk_sort(rt, u.clone()).unwrap());
                    pool.push(constructors::mk_const(rt, name.clone(), Obj::list_of([u].into_iter())).unwrap());
                }
                let ty = pool[0].clone();
                let var = mk_bvar(rt, 0).unwrap();
                let lambda = mk_binding(rt, LAM, name.clone(), ty.clone(), var, 0).unwrap();
                let annotated = mk_mdata(rt, Obj::<lean::KVMap>::list_of(std::iter::empty()), lambda.clone()).unwrap();
                for head in [lambda, annotated] { pool.push(mk_app(rt, head, pool[1].clone()).unwrap()); }
                for _ in 0..2 {
                    for e in pool.clone() {
                        pool.push(mk_app(rt, e.clone(), e.clone()).unwrap());
                        for kind in [LAM, FORALL] { pool.push(mk_binding(rt, kind, name.clone(), ty.clone(), e.clone(), 0).unwrap()); }
                        pool.push(mk_let(rt, name.clone(), ty.clone(), e.clone(), e.clone(), false).unwrap());
                        pool.push(mk_mdata(rt, Obj::<lean::KVMap>::list_of(std::iter::empty()), e.clone()).unwrap());
                        pool.push(mk_proj(rt, name.clone(), Obj::small(0), e.clone()).unwrap());
                    }
                }
                for limit in [0, 1, 2, 3, 1000] {
                    let ctx = core_context(limit);
                    for e in &pool {
                        for f in functions {
                            let (expected, actual) = lean_and_host(rt, f, &[], (e.clone(), ctx.borrow(), state.borrow(), Erased)).unwrap();
                            match (expected.borrow().ok(), actual.borrow().ok()) {
                                (Some(x), Some(y)) => assert!(eq(rt, y, x, true).unwrap(), "limit {limit}"),
                                (None, None) => assert_eq!(expected.borrow().error().map(Ref::obj_tag), actual.borrow().error().map(Ref::obj_tag), "limit {limit}"),
                                _ => panic!("one side failed, limit {limit}"),
                            }
                        }
                    }
                }
            });
        }).unwrap().join().unwrap();
    }
}
