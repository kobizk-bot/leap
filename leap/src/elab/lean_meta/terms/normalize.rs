//! Core expression transformations, using Lean's level normalizer, head beta reduction and system checks.
#![forbid(unsafe_code)]
use super::*;
use super::super::metam::{CoreArgs, With};
use lean_rt::typed::Erased;
use lean_rt::view::{Array, IoResult, Str, StRef};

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
        // Leaves without constants cannot delta-expand; when above the depth limit, skip cache traffic.
        // If `budget == 0`, fall through to `Step::Depth` so Lean's exact `Core.transform` cache decides.
        if budget > 0
            && matches!(
                e.view(rt)?,
                ExprView::Bvar(_) | ExprView::Fvar(_) | ExprView::Mvar(_) | ExprView::Sort(_) | ExprView::Lit(_)
            )
        {
            if let Some(err) = super::super::boundary::check_system_of(rt, Ok(self.component.borrow()), self.core.ctx, self.core.state)? {
                return Ok(Step::Error(err.rethrow()));
            }
            return Ok(Step::Expr(e.to_owned()));
        }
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

enum ConstDelta {
    Skip,
    Expand { info: Obj<lean::ConstantInfo>, num_lparams: usize },
}

enum DeltaStep {
    None,
    Expanded(Obj<lean::Expr>),
    Error(Obj<IoResult<lean::Expr>>),
}

fn constant_info_val(info: Ref<'_, lean::ConstantInfo>) -> Ref<'_, lean::ConstantVal> {
    use lean::ConstantInfoView as C;
    match info.view() {
        C::AxiomInfo(v) => v.val().to_constant_val(),
        C::DefnInfo(v) => v.val().to_constant_val(),
        C::ThmInfo(v) => v.val().to_constant_val(),
        C::OpaqueInfo(v) => v.val().to_constant_val(),
        C::QuotInfo(v) => v.val().to_constant_val(),
        C::InductInfo(v) => v.val().to_constant_val(),
        C::CtorInfo(v) => v.val().to_constant_val(),
        C::RecInfo(v) => v.val().to_constant_val(),
    }
}

fn constant_info_has_value(info: Ref<'_, lean::ConstantInfo>, allow_opaque: bool) -> bool {
    use lean::ConstantInfoView as C;
    match info.view() {
        C::DefnInfo(_) => true,
        C::ThmInfo(_) | C::OpaqueInfo(_) => allow_opaque,
        _ => false,
    }
}

struct DeltaExpand<'a> {
    core: CoreArgs<'a>,
    env: Obj<Any>,
    pred: Ref<'a>,
    allow_opaque: bool,
    component: Obj<Str>,
    ptr_cache: FxHashMap<usize, Obj<lean::Expr>>,
    cache: FxHashMap<u32, smallvec::SmallVec<[(Obj<lean::Expr>, Obj<lean::Expr>); 1]>>,
    consts: lean_rt::name::NameMap<ConstDelta>,
}

impl DeltaExpand<'_> {
    fn const_delta<C: Core>(
        &mut self,
        rt: &mut Rt<H<C>>,
        decl_name: Ref<'_, lean::Name>,
    ) -> R<Option<(Obj<lean::ConstantInfo>, usize)>> {
        if let Some(entry) = self.consts.get(&lean_rt::name::NameRef(decl_name)) {
            return Ok(match entry {
                ConstDelta::Skip => None,
                ConstDelta::Expand { info, num_lparams } => Some((info.clone(), *num_lparams)),
            });
        }
        let Some(info) = super::super::env::find_constant_info(rt, self.env.borrow(), decl_name)? else {
            self.consts.insert(lean_rt::name::NameKey::of(decl_name), ConstDelta::Skip);
            return Ok(None);
        };
        let info_name = constant_info_val(info.borrow()).name().to_owned().erase();
        let matched = rt.apply_obj::<Obj>(self.pred.to_owned(), [info_name])?.borrow().unbox() != 0;
        if !matched || !constant_info_has_value(info.borrow(), self.allow_opaque) {
            self.consts.insert(lean_rt::name::NameKey::of(decl_name), ConstDelta::Skip);
            return Ok(None);
        }
        let num_lparams = constant_info_val(info.borrow()).level_params().iter().count();
        self.consts.insert(
            lean_rt::name::NameKey::of(decl_name),
            ConstDelta::Expand { info: info.clone(), num_lparams },
        );
        Ok(Some((info, num_lparams)))
    }

    fn try_delta<C: Core>(&mut self, rt: &mut Rt<H<C>>, head: E, args: &[E]) -> R<DeltaStep> {
        let ExprView::Const(c) = head.view(rt)? else {
            return Ok(DeltaStep::None);
        };
        let decl_name = c.decl_name(rt)?;
        let Some((info, num_lparams)) = self.const_delta(rt, decl_name)? else {
            return Ok(DeltaStep::None);
        };
        let lvls = c.us(rt)?;
        if lvls.iter().count() != num_lparams {
            return Ok(DeltaStep::None);
        }
        let res = lean_rt::calls::core_instantiate_value_level_params(
            rt,
            info.borrow(),
            lvls.to_owned(),
            self.allow_opaque,
            self.core.ctx,
            self.core.state,
            Erased,
        )?;
        if res.borrow().error().is_some() {
            return Ok(DeltaStep::Error(res));
        }
        let Ok(f) = res.into_result() else { unreachable!("checked error above") };
        let reduced = if args.is_empty() {
            f
        } else {
            let rev_args = Obj::<Array<lean::Expr>>::array_of(args.iter().rev().map(|&a| a.to_owned()));
            lean_rt::calls::expr_beta_rev(rt, f, rev_args.borrow(), true, false)?
        };
        Ok(DeltaStep::Expanded(reduced))
    }

    fn visit<C: Core>(&mut self, rt: &mut Rt<H<C>>, e: E, budget: usize) -> R<Step> {
        // Leaves without constants cannot delta-expand; when above the depth limit, skip cache traffic.
        // If `budget == 0`, fall through to `Step::Depth` so Lean's exact `Core.transform` cache decides.
        if budget > 0
            && matches!(
                e.view(rt)?,
                ExprView::Bvar(_) | ExprView::Fvar(_) | ExprView::Mvar(_) | ExprView::Sort(_) | ExprView::Lit(_)
            )
        {
            if let Some(err) = super::super::boundary::check_system_of(rt, Ok(self.component.borrow()), self.core.ctx, self.core.state)? {
                return Ok(Step::Error(err.rethrow()));
            }
            return Ok(Step::Expr(e.to_owned()));
        }
        let addr = e.addr();
        if let Some(value) = self.ptr_cache.get(&addr) {
            return Ok(Step::Expr(value.clone()));
        }
        let hash = expr_data(rt, e)? as u32;
        if let Some(entries) = self.cache.get(&hash) {
            for (key, value) in entries {
                if super::queries::expr_eq(rt, key.borrow(), e, true)? {
                    return Ok(Step::Expr(value.clone()));
                }
            }
        }
        if budget == 0 {
            return Ok(Step::Depth);
        }
        if let Some(err) = super::super::boundary::check_system_of(rt, Ok(self.component.borrow()), self.core.ctx, self.core.state)? {
            return Ok(Step::Error(err.rethrow()));
        }
        macro_rules! visit {
            ($child:expr) => {
                match self.visit(rt, $child, budget - 1)? {
                    Step::Expr(e) => e,
                    out => return Ok(out),
                }
            };
        }
        let out = match e.view(rt)? {
            ExprView::Const(_) => match self.try_delta(rt, e, &[])? {
                DeltaStep::Expanded(reduced) => {
                    let out = self.visit(rt, reduced.borrow(), budget - 1);
                    drop(reduced);
                    match out? {
                        Step::Expr(r) => r,
                        other => return Ok(other),
                    }
                }
                DeltaStep::Error(err) => return Ok(Step::Error(err)),
                DeltaStep::None => e.to_owned(),
            },
            ExprView::App(_) => {
                let (head, args) = spine(rt, e)?;
                match self.try_delta(rt, head, &args)? {
                    DeltaStep::Expanded(reduced) => {
                        let out = self.visit(rt, reduced.borrow(), budget - 1);
                        drop(reduced);
                        match out? {
                            Step::Expr(r) => r,
                            other => return Ok(other),
                        }
                    }
                    DeltaStep::Error(err) => return Ok(Step::Error(err)),
                    DeltaStep::None => {
                        let new_head = visit!(head);
                        let mut changed = !new_head.borrow().same(head);
                        let mut new_args: smallvec::SmallVec<[Obj<lean::Expr>; 8]> =
                            smallvec::SmallVec::with_capacity(args.len());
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
                            for a in new_args {
                                r = mk_app(rt, r, a)?;
                            }
                            r
                        }
                    }
                }
            }
            ExprView::Lam(b) => {
                let n = b.binder_name(rt)?.to_owned();
                let (oty, obody) = (b.binder_type(rt)?, b.body(rt)?);
                let (ty, body) = (visit!(oty), visit!(obody));
                if ty.borrow().same(oty) && body.borrow().same(obody) {
                    drop((n, ty, body));
                    e.to_owned()
                } else {
                    let bi = b.binder_info(rt)?;
                    mk_binding(rt, LAM, n, ty, body, bi)?
                }
            }
            ExprView::ForallE(b) => {
                let n = b.binder_name(rt)?.to_owned();
                let (oty, obody) = (b.binder_type(rt)?, b.body(rt)?);
                let (ty, body) = (visit!(oty), visit!(obody));
                if ty.borrow().same(oty) && body.borrow().same(obody) {
                    drop((n, ty, body));
                    e.to_owned()
                } else {
                    let bi = b.binder_info(rt)?;
                    mk_binding(rt, FORALL, n, ty, body, bi)?
                }
            }
            ExprView::LetE(l) => {
                let n = l.decl_name(rt)?.to_owned();
                let (oty, ov, ob) = (l.type_(rt)?, l.value(rt)?, l.body(rt)?);
                let (ty, v, b) = (visit!(oty), visit!(ov), visit!(ob));
                if ty.borrow().same(oty) && v.borrow().same(ov) && b.borrow().same(ob) {
                    drop((n, ty, v, b));
                    e.to_owned()
                } else {
                    let nd = l.nondep(rt)?;
                    mk_let(rt, n, ty, v, b, nd)?
                }
            }
            ExprView::Mdata(m) => {
                let d = m.data(rt)?.to_owned();
                let old = m.expr(rt)?;
                let x = visit!(old);
                if x.borrow().same(old) {
                    drop((d, x));
                    e.to_owned()
                } else {
                    mk_mdata(rt, d, x)?
                }
            }
            ExprView::Proj(p) => {
                let (s, i) = (p.type_name(rt)?.to_owned(), p.idx(rt)?.to_owned());
                let old = p.struct_(rt)?;
                let x = visit!(old);
                if x.borrow().same(old) {
                    drop((s, i, x));
                    e.to_owned()
                } else {
                    mk_proj(rt, s, i, x)?
                }
            }
            _ => e.to_owned(),
        };
        self.ptr_cache.insert(addr, out.clone());
        self.cache.entry(hash).or_default().push((e.to_owned(), out.clone()));
        Ok(Step::Expr(out))
    }
}

/// `Lean.Meta.deltaExpand`: `Core.transform` unfolding constants satisfying `pred` with `betaRev (useZeta := true)`.
fn delta_expand_of<C: Core>(
    rt: &mut Rt<H<C>>,
    e: Obj<lean::Expr>,
    pred: Obj<Any>,
    allow_opaque: bool,
    core: CoreArgs,
) -> R<Obj<IoResult<lean::Expr>>> {
    let cold = core.ctx.to_cold();
    let (max, depth) = (cold.max_rec_depth(), core.ctx.curr_rec_depth());
    let budget = match (max.small(), depth.small()) {
        (Some(max), Some(depth)) => if max != 0 && depth <= max { max - depth } else { usize::MAX },
        _ => 0,
    };
    let env = core.state.with_value(rt, |st| st.env().to_owned());
    let mut d = DeltaExpand {
        core,
        env,
        pred: pred.borrow(),
        allow_opaque,
        component: Obj::<Str>::string_of("transform"),
        ptr_cache: FxHashMap::default(),
        cache: FxHashMap::default(),
        consts: lean_rt::name::NameMap::default(),
    };
    let out = d.visit(rt, e.borrow(), budget);
    drop(d);
    match out? {
        Step::Expr(r) => Ok(io_ok(r)),
        Step::Error(r) => Ok(r),
        Step::Depth => {
            let f: lean_rt::typed::Fun<
                (Obj<lean::Expr>, Obj<Any>, bool, Ref<'static, lean::CoreContext>, Ref<'static, StRef<lean::CoreState>>, Erased),
                Obj<IoResult<lean::Expr>>,
            > = rt.typed_fn(rt.current());
            rt.call_fn_ir(f, (e, pred, allow_opaque, core.ctx, core.state, Erased))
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
lean_rt::prim! {
    fn delta_expand[C: Core](rt: H<C>) for lean_rt::overrides::MetaDeltaExpand => (e, pred, allow_opaque, ctx, state, _w) -> Obj<IoResult<lean::Expr>> {
        delta_expand_of(rt, e, pred, allow_opaque, CoreArgs { ctx, state })
    }
}

pub(super) fn register<C: Core>(rt: &mut Rt<H<C>>) {
    rt.over_sig(normalize::<C>());
    rt.over_sig(beta_reduce::<C>());
    rt.over_sig(delta_expand::<C>());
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

    #[test]
    fn constant_info_has_value_matches_allow_opaque() {
        let cval = || {
            let name = Obj::<lean::Name>::of_str("DeltaTest.c");
            let ty = Obj::<lean::Expr>::sort_impl(0, Obj::<lean::Level>::zero_impl());
            Obj::<lean::ConstantVal>::new(name, Obj::list_of(std::iter::empty()), ty)
        };
        let body = || Obj::<lean::Expr>::sort_impl(0, Obj::<lean::Level>::zero_impl());
        let ax = Obj::<lean::ConstantInfo>::axiom_info(Obj::<lean::AxiomVal>::new(cval(), false));
        let defn = Obj::<lean::ConstantInfo>::defn_info(Obj::<lean::DefinitionVal>::new(
            cval(),
            body(),
            Obj::<lean::ReducibilityHints>::opaque(),
            0,
            Obj::list_of(std::iter::empty()),
        ));
        let thm = Obj::<lean::ConstantInfo>::thm_info(Obj::<lean::TheoremVal>::new(
            cval(),
            body(),
            Obj::list_of(std::iter::empty()),
        ));
        let opq = Obj::<lean::ConstantInfo>::opaque_info(Obj::<lean::OpaqueVal>::new(
            cval(),
            body(),
            false,
            Obj::list_of(std::iter::empty()),
        ));
        assert!(!constant_info_has_value(ax.borrow(), false));
        assert!(!constant_info_has_value(ax.borrow(), true));
        assert!(constant_info_has_value(defn.borrow(), false));
        assert!(constant_info_has_value(defn.borrow(), true));
        assert!(!constant_info_has_value(thm.borrow(), false));
        assert!(constant_info_has_value(thm.borrow(), true));
        assert!(!constant_info_has_value(opq.borrow(), false));
        assert!(constant_info_has_value(opq.borrow(), true));
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn delta_expand_matches_lean_across_definitions_theorems_zeta_and_limits() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            super::super::super::set_imports(&["Lean".into()]);
            let mut layer = super::super::super::Meta::<Native>::load().expect("meta image");
            let mut elab = crate::elab::Elab::new(Native::new(
                crate::env::Store::empty(),
                crate::env::Env::new(Vec::new()),
                crate::info::Info::default(),
            ));
            layer.rt.with_test_elab(&mut elab, |rt| {
                type DeltaExpandFn = Fun<
                    (Obj<lean::Expr>, Obj<Any>, bool, Ref<'static, lean::CoreContext>, Ref<'static, StRef<lean::CoreState>>, Erased),
                    Obj<IoResult<lean::Expr>>,
                >;
                let f: DeltaExpandFn = {
                    let id = super::super::super::fun(rt, "Lean.Meta.deltaExpand");
                    rt.typed_fn(id)
                };
                // Build a real Lean environment containing a definition, a theorem, an opaque decl, and a zeta-let def.
                let mut e_nat = crate::elab::Elab::new(Native::new(
                    crate::env::Store::empty(),
                    crate::env::Env::new(Vec::new()),
                    crate::info::Info::default(),
                ));
                let env_obj = {
                    let mod_name = crate::name::Name(1);
                    e_nat.module = mod_name;
                    let mk_empty_id = super::super::super::fun(rt, "Lean.mkEmptyEnvironment");
                    let mk_empty: lean_rt::typed::Fun<(u32, Erased), Obj<IoResult<Any>>> = rt.typed_fn(mk_empty_id);
                    let empty_out = rt.call_fn_ir(mk_empty, (0u32, Erased)).unwrap();
                    let empty_env = empty_out.borrow().ok().expect("mkEmptyEnvironment ok").to_owned();
                    let add_decl_id = super::super::super::fun(rt, "Lean.Environment.addDeclCore");
                    let add_decl: lean_rt::typed::Fun<(Obj<Any>, usize, usize, Ref<'static>, Ref<'static>, bool), Obj<Any>> =
                        rt.typed_fn(add_decl_id);
                    let u_name = Obj::<lean::Name>::of_str("u");
                    let u_lvl = constructors::mk_level_param(u_name.clone());
                    let sort_u = constructors::mk_sort(rt, u_lvl.clone()).unwrap();
                    let sort_0 = constructors::mk_sort(rt, Obj::<lean::Level>::zero_impl()).unwrap();
                    let prop = sort_0.clone();
                    let ty_u = mk_binding(rt, FORALL, Obj::<lean::Name>::of_str("x"), sort_u.clone(), sort_u.clone(), 0).unwrap();
                    // def DeltaTest.id.{u} (x : Sort u) := x
                    let id_name = Obj::<lean::Name>::of_str("DeltaTest.id");
                    let bv0 = mk_bvar(rt, 0).unwrap();
                    let id_val = mk_binding(rt, LAM, Obj::<lean::Name>::of_str("x"), sort_u.clone(), bv0, 0).unwrap();
                    let id_cval = Obj::<lean::ConstantVal>::new(id_name.clone(), Obj::list_of([u_name.clone()].into_iter()), ty_u.clone());
                    let id_decl = Obj::ctor(1, [Obj::<lean::DefinitionVal>::new(
                        id_cval,
                        id_val,
                        Obj::<lean::ReducibilityHints>::abbrev(),
                        0,
                        Obj::list_of([id_name.clone()].into_iter()),
                    ).erase()], 0);
                    // def DeltaTest.zeta (x : Prop) := let y := x; (fun z => z) y
                    let zeta_name = Obj::<lean::Name>::of_str("DeltaTest.zeta");
                    let zeta_ty = mk_binding(rt, FORALL, Obj::<lean::Name>::of_str("x"), prop.clone(), prop.clone(), 0).unwrap();
                    let bv0_inner = mk_bvar(rt, 0).unwrap();
                    let inner_lam = mk_binding(rt, LAM, Obj::<lean::Name>::of_str("z"), prop.clone(), bv0_inner, 0).unwrap();
                    let bv0_y = mk_bvar(rt, 0).unwrap();
                    let inner_app = mk_app(rt, inner_lam, bv0_y).unwrap();
                    let bv0_let = mk_bvar(rt, 0).unwrap();
                    let zeta_body = mk_let(rt, Obj::<lean::Name>::of_str("y"), prop.clone(), bv0_let, inner_app, false).unwrap();
                    let zeta_val = mk_binding(rt, LAM, Obj::<lean::Name>::of_str("x"), prop.clone(), zeta_body, 0).unwrap();
                    let zeta_cval = Obj::<lean::ConstantVal>::new(zeta_name.clone(), Obj::list_of(std::iter::empty()), zeta_ty.clone());
                    let zeta_decl = Obj::ctor(1, [Obj::<lean::DefinitionVal>::new(
                        zeta_cval,
                        zeta_val,
                        Obj::<lean::ReducibilityHints>::abbrev(),
                        0,
                        Obj::list_of([zeta_name.clone()].into_iter()),
                    ).erase()], 0);
                    // theorem DeltaTest.thm : Prop → Prop := DeltaTest.id.{0}
                    let thm_name = Obj::<lean::Name>::of_str("DeltaTest.thm");
                    let id_zero = constructors::mk_const(rt, id_name.clone(), Obj::list_of([Obj::<lean::Level>::zero_impl()].into_iter())).unwrap();
                    let thm_cval = Obj::<lean::ConstantVal>::new(thm_name.clone(), Obj::list_of(std::iter::empty()), zeta_ty.clone());
                    let thm_decl = Obj::ctor(2, [Obj::<lean::TheoremVal>::new(
                        thm_cval,
                        id_zero.clone(),
                        Obj::list_of([thm_name.clone()].into_iter()),
                    ).erase()], 0);
                    let mut env = empty_env;
                    let no_tk = Obj::<Opt<Any>>::none().erase();
                    for decl in [id_decl, zeta_decl, thm_decl] {
                        let out = rt.call_fn_ir(add_decl, (env, 0usize, 1000usize, decl.borrow(), no_tk.borrow(), false)).unwrap();
                        assert_eq!(out.borrow().obj_tag(), 1, "addDeclCore ok");
                        env = out.borrow().field(0).to_owned();
                    }
                    env
                };
                fn empty<V>() -> Obj<lean::PhmNode<lean::Name, V>> {
                    Obj::<lean::PhmNode<lean::Name, V>>::entries(Obj::array_of((0..32).map(|_| Obj::<lean::PhmEntry<lean::Name, V, lean::PhmNode<lean::Name, V>>>::null())))
                }
                let mk_state = |rt: &mut Rt<H<Native>>| {
                    let z = || Obj::scalar(0);
                    let caches = Obj::<lean::CoreCache>::new(empty(), empty());
                    let messages = lean_rt::calls::message_log_empty(rt).expect("empty messages");
                    let info = lean_rt::calls::info_state_default(rt).expect("default info");
                    let empty_opts = Obj::<lean::Options>::new(Obj::<lean::TreeImpl<lean::Name, lean::DataValue>>::leaf(), false).erase();
                    let recorded_deps = Obj::ctor(0, [Obj::<Array<Any>>::array_of(std::iter::empty()).erase(), empty_opts, Obj::<Array<Any>>::array_of(std::iter::empty()).erase(), Obj::small(0).erase(), Obj::small(0).erase(), Obj::small(0).erase()], 0);
                    rt.new_ref(Obj::<lean::CoreState>::new(
                        env_obj.clone(),
                        Obj::small(0),
                        Obj::<lean::NameGenerator>::new(Obj::<lean::Name>::of_str("_uniq"), Obj::small(1)),
                        Obj::<lean::DeclNameGenerator>::new(Obj::<lean::Name>::anonymous_impl(), Obj::small(1), Obj::list_of(std::iter::empty())),
                        z(),
                        caches,
                        recorded_deps,
                        messages,
                        info,
                        Obj::<Array<Any>>::array_of(std::iter::empty()),
                    ))
                };
                // Use Lean's `Lean.Name.isAtomic` as a pure Name -> Bool predicate (true for all single-part names,
                // or `Lean.Name.hasMacroScopes` / `Lean.Name.isInternal` — pick `Lean.Name.isAtomic` and also
                // `Lean.Name.isStr` which is true for all our `DeltaTest.*` constants!).
                let pred_true = Obj::closure(super::super::super::fun(rt, "Lean.Name.isStr"), 1);
                let pred_false = Obj::closure(super::super::super::fun(rt, "Lean.Name.isNum"), 1);
                let zero = Obj::<lean::Level>::zero_impl();
                let one = constructors::mk_level_succ(rt, zero.clone()).unwrap();
                let prop = constructors::mk_sort(rt, zero.clone()).unwrap();
                let id_c = constructors::mk_const(rt, Obj::<lean::Name>::of_str("DeltaTest.id"), Obj::list_of([one.clone()].into_iter())).unwrap();
                let id_bad_lvls = constructors::mk_const(rt, Obj::<lean::Name>::of_str("DeltaTest.id"), Obj::list_of(std::iter::empty())).unwrap();
                let zeta_c = constructors::mk_const(rt, Obj::<lean::Name>::of_str("DeltaTest.zeta"), Obj::list_of(std::iter::empty())).unwrap();
                let thm_c = constructors::mk_const(rt, Obj::<lean::Name>::of_str("DeltaTest.thm"), Obj::list_of(std::iter::empty())).unwrap();
                let missing_c = constructors::mk_const(rt, Obj::<lean::Name>::of_str("DeltaTest.missing"), Obj::list_of(std::iter::empty())).unwrap();
                let mdata_id = mk_mdata(rt, Obj::<lean::KVMap>::list_of(std::iter::empty()), id_c.clone()).unwrap();
                let nested_thm = mk_app(rt, thm_c.clone(), prop.clone()).unwrap();
                let nested_id = mk_app(rt, id_c.clone(), nested_thm).unwrap();
                let nested_app = mk_app(rt, nested_id, prop.clone()).unwrap();
                let exprs = vec![
                    id_c.clone(),
                    mk_app(rt, id_c.clone(), prop.clone()).unwrap(),
                    mk_app(rt, id_bad_lvls, prop.clone()).unwrap(),
                    zeta_c.clone(),
                    mk_app(rt, zeta_c.clone(), prop.clone()).unwrap(),
                    mk_app(rt, thm_c.clone(), prop.clone()).unwrap(),
                    mk_app(rt, missing_c.clone(), prop.clone()).unwrap(),
                    mk_app(rt, mdata_id, prop.clone()).unwrap(),
                    nested_app,
                ];
                for pred in [pred_true, pred_false] {
                    for allow_opaque in [false, true] {
                        for limit in [0, 1, 2, 3, 1000] {
                            let ctx = core_context(limit);
                            for e in &exprs {
                                let st_lean = mk_state(rt);
                                let st_host = mk_state(rt);
                                let expected = rt.call_fn_ir(f, (e.clone(), pred.clone(), allow_opaque, ctx.borrow(), st_lean.borrow(), Erased)).unwrap();
                                let actual = rt.call_fn(f, (e.clone(), pred.clone(), allow_opaque, ctx.borrow(), st_host.borrow(), Erased)).unwrap();
                                match (expected.borrow().ok(), actual.borrow().ok()) {
                                    (Some(x), Some(y)) => assert!(super::queries::expr_eq(rt, y, x, true).unwrap(), "allow_opaque={allow_opaque} limit={limit}"),
                                    (None, None) => assert_eq!(expected.borrow().error().map(Ref::obj_tag), actual.borrow().error().map(Ref::obj_tag), "allow_opaque={allow_opaque} limit={limit}"),
                                    _ => panic!("one side failed: allow_opaque={allow_opaque} limit={limit}"),
                                }
                            }
                        }
                    }
                }
            });
        }).unwrap().join().unwrap();
    }
}
