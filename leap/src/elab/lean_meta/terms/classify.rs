//! Lean's approximate proposition and proof classifiers, on immutable expression spines.
#![forbid(unsafe_code)]
use super::*;
use super::super::metam::{MetaArgs, MetaFn, With, meta_call};
use lean_rt::calls;
use lean_rt::typed::Erased;
use lean_rt::view::{Array, Bool, IoResult, Prod, StRef};
use lean_rt::views::{ConstantInfoView, LBoolView, NameView, QuickResultView};

type ExprArg = (Obj<lean::Expr>,);
type Arrow = MetaFn<(Obj<lean::Expr>, Obj<Nat>), lean::LBool>;
type Offset = Opt<Prod<lean::Expr, Nat>>;
type CtorApp = Prod<lean::ConstructorVal, Array<lean::Expr>>;
type Io<T> = Obj<IoResult<T>>;

const GRIND: &str = "_private.Lean.Meta.Tactic.Grind.MarkNestedSubsingletons.0.Lean.Meta.Grind";
const INFER: &str = "_private.Lean.Meta.InferType.0.Lean.Meta";

/// `getConstInfo` as `classifyResultType` specializes it, which exists only in its IR.
pub(super) struct Functions {
    const_info: MetaFn<(Obj<lean::Name>,), lean::ConstantInfo>,
}

impl Functions {
    pub(super) fn resolve<C: Core>(rt: &mut Rt<H<C>>) -> Self {
        let id = super::super::fun(rt, &format!("Lean.getConstInfo._at_.{GRIND}.classifyResultType.spec_0"));
        Self { const_info: rt.typed_fn(id) }
    }
}

fn name_parts(name: Ref<lean::Name>) -> Option<(Option<&[u8]>, &[u8])> {
    let NameView::Str(leaf) = name.view() else { return None };
    let parent = match leaf.pre().view() {
        NameView::Anonymous => None,
        NameView::Str(parent) if matches!(parent.pre().view(), NameView::Anonymous) => Some(parent.str().bytes()),
        _ => return None,
    };
    Some((parent, leaf.str().bytes()))
}

fn root_name(name: Ref<lean::Name>, text: &[u8]) -> bool {
    matches!(name_parts(name), Some((None, s)) if s == text)
}

/// The application head and arity, stripping metadata on the spine when the caller uses `match_expr`.
fn head_arity<'a, C: Core, const ANNOTATED: bool>(rt: &mut Rt<H<C>>, mut e: E<'a>) -> R<(ExprView<'a>, usize)> {
    let mut arity = 0;
    loop {
        match e.view(rt)? {
            ExprView::App(a) => { e = a.fn_(rt)?; arity += 1; }
            ExprView::Mdata(m) if ANNOTATED => e = m.expr(rt)?,
            v => return Ok((v, arity)),
        }
    }
}

fn literal_head<C: Core>(rt: &mut Rt<H<C>>, e: E) -> R<bool> {
    Ok(match head_arity::<C, true>(rt, e)?.0 {
        ExprView::Lit(_) => true,
        ExprView::Const(v) => matches!(name_parts(v.decl_name(rt)?),
            Some((Some(b"OfNat"), b"ofNat") | (Some(b"Neg"), b"neg"))),
        _ => false,
    })
}

fn offset_head<C: Core>(rt: &mut Rt<H<C>>, e: E) -> R<bool> {
    let (head, arity) = head_arity::<C, true>(rt, e)?;
    let ExprView::Const(head) = head else { return Ok(false) };
    Ok(match name_parts(head.decl_name(rt)?) {
        Some((None, b"outParam" | b"semiOutParam" | b"optParam" | b"autoParam")) => true,
        Some((Some(parent), leaf)) => matches!((parent, leaf, arity),
            (b"Nat", b"succ", 1) | (b"Nat", b"add", 2) | (b"Add", b"add", 4) | (b"HAdd", b"hAdd", 6)),
        _ => false,
    })
}

/// `Match.Extension.getMatcherInfo?` first erases macro scopes and requires a final `match_` string.
fn matcher_name(mut name: Ref<lean::Name>) -> bool {
    let mut last = name;
    while let NameView::Num(n) = last.view() { last = n.pre(); }
    if matches!(last.view(), NameView::Str(n) if n.str().bytes() == b"_hyg") {
        loop {
            match name.view() {
                NameView::Anonymous => break,
                NameView::Num(n) => name = n.pre(),
                NameView::Str(n) => {
                    name = n.pre();
                    if n.str().bytes() == b"_@" { break; }
                }
            }
        }
    }
    matches!(name.view(), NameView::Str(n) if n.str().bytes().starts_with(b"match_"))
}

fn matcher<C: Core>(rt: &mut Rt<H<C>>, env: Obj, e: E) -> R<Option<Obj<Opt<lean::MatcherInfo>>>> {
    let (ExprView::Const(head), count) = head_arity::<C, false>(rt, e)? else { return Ok(None) };
    let name = head.decl_name(rt)?;
    if !matcher_name(name) { return Ok(None); }
    let result = calls::get_matcher_info_core(rt, env, name.to_owned())?;
    let Some(info) = result.borrow().get() else { return Ok(None) };
    let enough = info.num_params().small().zip(info.num_discrs().small()).is_some_and(|(params, discrs)| {
        count.checked_sub(params).and_then(|n| n.checked_sub(1))
            .and_then(|n| n.checked_sub(discrs)).is_some_and(|n| n >= info.alt_infos().len())
    });
    Ok(enough.then_some(result))
}

fn constructor<C: Core>(rt: &mut Rt<H<C>>, e: E, state: Ref<StRef<lean::CoreState>>) -> R<Option<(Obj<lean::ConstructorVal>, usize)>> {
    let (ExprView::Const(head), n) = head_arity::<C, false>(rt, e)? else { return Ok(None) };
    let name = head.decl_name(rt)?;
    let env = state.get(rt).env().to_owned();
    let Some(info) = super::super::env::lookup_constant_info(rt, env.borrow(), name)? else { return Ok(None) };
    let ConstantInfoView::CtorInfo(info) = info.borrow().view() else { return Ok(None) };
    let ctor = info.val();
    let arity = ctor.num_params().small().zip(ctor.num_fields().small()).and_then(|(p, f)| p.checked_add(f));
    Ok((arity == Some(n)).then(|| (ctor.to_owned(), n)))
}

trait CtorResult: Sized {
    fn applied<C: Core>(rt: &mut Rt<H<C>>, e: E, ctor: Obj<lean::ConstructorVal>, n: usize) -> R<Obj<Self>>;
    fn successor<C: Core>(rt: &mut Rt<H<C>>, base: E, k: Ref<Nat>, ctor: Obj<lean::ConstructorVal>) -> R<Obj<Self>>;
}

impl CtorResult for lean::ConstructorVal {
    fn applied<C: Core>(_: &mut Rt<H<C>>, _: E, ctor: Obj<Self>, _: usize) -> R<Obj<Self>> { Ok(ctor) }
    fn successor<C: Core>(_: &mut Rt<H<C>>, _: E, _: Ref<Nat>, ctor: Obj<Self>) -> R<Obj<Self>> { Ok(ctor) }
}

impl CtorResult for CtorApp {
    fn applied<C: Core>(rt: &mut Rt<H<C>>, mut e: E, ctor: Obj<lean::ConstructorVal>, n: usize) -> R<Obj<Self>> {
        let mut args = Vec::with_capacity(n);
        while let ExprView::App(a) = e.view(rt)? {
            args.push(a.arg(rt)?.to_owned());
            e = a.fn_(rt)?;
        }
        Ok(Obj::pair(ctor, Obj::array_of(args.into_iter().rev())))
    }
    fn successor<C: Core>(rt: &mut Rt<H<C>>, base: E, k: Ref<Nat>, ctor: Obj<lean::ConstructorVal>) -> R<Obj<Self>> {
        let arg = if k.small() == Some(1) { base.to_owned() } else {
            let prev = match k.small() { Some(k) => Obj::small(k - 1), None => Obj::of_big(k.big() - 1) };
            let prev = calls::mk_nat_lit(rt, prev)?;
            calls::mk_nat_add(rt, base.to_owned(), prev)?
        };
        Ok(Obj::pair(ctor, Obj::array_of(std::iter::once(arg))))
    }
}

fn constructor_result<C: Core, T: CtorResult>(rt: &mut Rt<H<C>>, e: E, state: Ref<StRef<lean::CoreState>>) -> R<Io<Opt<T>>> {
    let Some((ctor, n)) = constructor(rt, e, state)? else { return Ok(io_ok(Obj::none())) };
    Ok(io_ok(Obj::some(T::applied(rt, e, ctor, n)?)))
}

fn constructor_prime<C: Core, T: CtorResult>(rt: &mut Rt<H<C>>, e: Obj<lean::Expr>, ctx: MetaArgs<'_>) -> R<Io<Opt<T>>> {
    let offset = meta_call!(rt, calls::is_offset, ctx, e.clone())?;
    let Some(offset_value) = offset.borrow().ok() else { return Ok(offset.rethrow()); };
    if let Some(offset) = offset_value.get() {
        let k = offset.snd();
        if k.small() != Some(0) {
            let f = fns(rt).classify.const_info;
            let info = rt.call_fn(f, (Obj::<lean::Name>::of_str("Nat.succ"),).meta(ctx))?;
            let Some(info_value) = info.borrow().ok() else { return Ok(info.rethrow()); };
            let ConstantInfoView::CtorInfo(info) = info_value.view() else { return Ok(io_ok(Obj::none())); };
            return Ok(io_ok(Obj::some(T::successor(rt, offset.fst(), k, info.val().to_owned())?)));
        }
    }
    drop(offset);
    let converted = meta_call!(rt, calls::lit_to_ctor, ctx, e.clone())?;
    let Some(value) = converted.borrow().ok() else { return Ok(converted.rethrow()); };
    if let Some((ctor, n)) = constructor(rt, value, ctx.core_state)? {
        return Ok(io_ok(Obj::some(T::applied(rt, value, ctor, n)?)));
    }
    drop(converted);
    let normalized = meta_call!(owned rt, calls::whnf, ctx, e)?;
    // Lean's `try whnf e catch _ => return none`, whose `catch` (`Core.tryCatch`) lets a runtime exception
    // (`maxRecDepth`, heartbeats, an interrupt) through.
    let value = match super::super::frame::ok_or_runtime(rt, normalized.borrow())? {
        Ok(Some(value)) => value,
        Ok(None) => return Ok(io_ok(Obj::none())),
        Err(runtime) => return super::super::boundary::ex_result(rt, runtime.raise()),
    };
    let converted = meta_call!(rt, calls::lit_to_ctor, ctx, value.to_owned())?;
    let Some(value) = converted.borrow().ok() else { return Ok(converted.rethrow()); };
    constructor_result(rt, value, ctx.core_state)
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum ZeroCheck {
    True,
    False,
    HasMVar,
}

fn always_zero_lean<C: Core>(rt: &mut Rt<H<C>>, level: Ref<lean::Level>) -> R<ZeroCheck> {
    if matches!(level.view(rt)?, LevelView::Zero) {
        return Ok(ZeroCheck::True);
    }
    if level_data_of(rt, level)? & (1 << 32) != 0 {
        return Ok(ZeroCheck::HasMVar);
    }
    Ok(if always_zero(rt, level)? { ZeroCheck::True } else { ZeroCheck::False })
}

/// Evaluate `always_zero` on native store `level` under parameter substitution `ps -> us`, without allocating.
fn always_zero_native_subst<C: Core>(
    rt: &mut Rt<H<C>>,
    level: crate::level::Level,
    ps: &[crate::name::Name],
    us: &[Ref<'_, lean::Level>],
) -> R<ZeroCheck> {
    use crate::level::LNode;
    let node = rt.elab().m.st_ref().lv.get(level);
    match node {
        LNode::Zero => Ok(ZeroCheck::True),
        LNode::Succ(_) => Ok(ZeroCheck::False),
        LNode::MVar(_) => Ok(ZeroCheck::HasMVar),
        LNode::Param(n) => {
            if let Some(idx) = ps.iter().position(|&p| p == n) {
                always_zero_lean(rt, us[idx])
            } else {
                Ok(ZeroCheck::False)
            }
        }
        LNode::IMax(_, b) => always_zero_native_subst(rt, b, ps, us),
        LNode::Max(a, b) => {
            let ca = always_zero_native_subst(rt, a, ps, us)?;
            if ca == ZeroCheck::False { return Ok(ZeroCheck::False); }
            let cb = always_zero_native_subst(rt, b, ps, us)?;
            if cb == ZeroCheck::False { return Ok(ZeroCheck::False); }
            if ca == ZeroCheck::HasMVar || cb == ZeroCheck::HasMVar { Ok(ZeroCheck::HasMVar) } else { Ok(ZeroCheck::True) }
        }
    }
}

/// Evaluate `never_zero` on native store `level` under parameter substitution `ps -> us`, without allocating.
fn never_zero_native_subst<C: Core>(
    rt: &mut Rt<H<C>>,
    level: crate::level::Level,
    ps: &[crate::name::Name],
    us: &[Ref<'_, lean::Level>],
) -> R<bool> {
    use crate::level::LNode;
    match rt.elab().m.st_ref().lv.get(level) {
        LNode::Succ(_) => Ok(true),
        LNode::Max(a, b) => Ok(never_zero_native_subst(rt, a, ps, us)? || never_zero_native_subst(rt, b, ps, us)?),
        LNode::IMax(_, b) => never_zero_native_subst(rt, b, ps, us),
        LNode::Param(n) => {
            if let Some(idx) = ps.iter().position(|&p| p == n) {
                never_zero(rt, us[idx])
            } else {
                Ok(false)
            }
        }
        LNode::Zero | LNode::MVar(_) => Ok(false),
    }
}

/// Native store expression of a constant's raw type whether already materialized (`K_EXPR`) or lazy (`TYPE`),
/// so fast-path peeling does not depend on whether an earlier module or parser warmup materialized the constant.
fn native_const_type<C: Core>(rt: &mut Rt<H<C>>, ty: E) -> Option<crate::expr::Expr> {
    let raw = ty.erase();
    if let Some((k, _)) = raw.external_word() && k & 0xff == super::super::handles::K_EXPR {
        Some(crate::expr::Expr((k >> 32) as u32))
    } else {
        super::super::lazy_value::type_term(&mut rt.host, raw)
    }
}

/// Fast path for `isArrowProp` on a constant's raw type `ty` (before level instantiation) with `lparams` and `us`.
/// Returns `Ok(Some(res))` when decided without allocating an instantiated type, or `Ok(None)` to fall back.
fn arrow_prop_const_fast<C: Core>(
    rt: &mut Rt<H<C>>,
    ty: E,
    lparams: Ref<List<lean::Name>>,
    us: Ref<List<lean::Level>>,
    mut arity: usize,
) -> R<Option<Obj<lean::LBool>>> {
    use lean::LBool;
    if let Some(mut cur) = native_const_type(rt, ty) {
        let st = rt.elab().m.st_ref();
        loop {
            match st.get(cur) {
                crate::expr::E::Pi(_, _, _, b) if arity != 0 => { cur = b; arity -= 1; }
                crate::expr::E::Pi(..) => return Ok(Some(Obj::<LBool>::false_())),
                crate::expr::E::Let(_, _, _, b, _) | crate::expr::E::MData(_, b) => cur = b,
                crate::expr::E::Sort(u) if arity == 0 => {
                    if !st.lv.has_param(u) && !st.lv.has_mvar(u) {
                        return Ok(Some(if st.lv.get(u) == crate::level::LNode::Zero {
                            Obj::<LBool>::true_()
                        } else {
                            let is_z = always_zero_native_subst(rt, u, &[], &[])?;
                            if is_z == ZeroCheck::True { Obj::<LBool>::true_() } else { Obj::<LBool>::false_() }
                        }));
                    }
                    let ps: smallvec::SmallVec<[crate::name::Name; 4]> = lparams.iter()
                        .map(|n| super::super::syntax::native_name_ref(&mut rt.host, n)).collect();
                    let us_vec: smallvec::SmallVec<[Ref<lean::Level>; 4]> = us.iter().collect();
                    return Ok(match always_zero_native_subst(rt, u, &ps, &us_vec)? {
                        ZeroCheck::True => Some(Obj::<LBool>::true_()),
                        ZeroCheck::False => Some(Obj::<LBool>::false_()),
                        ZeroCheck::HasMVar => None,
                    });
                }
                _ => return Ok(Some(Obj::<LBool>::undef())),
            }
        }
    }
    Ok(None)
}

/// Reusable native `Meta` entry across a `markNestedSubsingletons` traversal.
/// Enters lazily on first native classification and exits before any Lean IR call or return.
pub(super) struct MetaSession<'a> {
    mrefs: super::super::boundary::MetaRefs<'a>,
    entered: Option<super::super::boundary::EnteredMeta<'a>>,
    overlay: Option<super::super::overlay::Entered>,
}

impl<'a> MetaSession<'a> {
    pub(super) fn new(ctx: MetaArgs<'a>) -> Self {
        Self {
            mrefs: super::super::boundary::MetaRefs {
                ctx: ctx.ctx, sref: ctx.state, cctx: ctx.core_ctx, csref: ctx.core_state,
            },
            entered: None,
            overlay: None,
        }
    }

    fn enter<C: Core>(&mut self, rt: &mut Rt<H<C>>, e: E) -> R<bool> {
        // The traversal can mix terms that use different inference caches.
        if super::super::boundary::native_infer_view(rt, e, self.mrefs)?.is_none() {
            return Ok(false);
        }
        if self.entered.is_none() {
            let old = self.mrefs.enter(rt)?;
            match super::super::overlay::enter_defeq_core(rt, self.mrefs.csref) {
                Ok(ov) => {
                    self.entered = Some(old);
                    self.overlay = Some(ov);
                }
                Err(err) => return super::super::boundary::abort(rt, old, err),
            }
        }
        Ok(true)
    }

    pub(super) fn exit<C: Core>(&mut self, rt: &mut Rt<H<C>>, roots: &[crate::expr::Expr]) -> R<()> {
        if let Some(ov) = self.overlay.take() {
            super::super::overlay::leave(rt, ov);
        }
        if let Some(old) = self.entered.take() {
            super::super::boundary::leave(rt, old, roots)?;
        }
        Ok(())
    }

    fn leave_error<C: Core>(&mut self, rt: &mut Rt<H<C>>, ex: crate::meta::Ex) -> R<Obj<IoResult<lean::Expr>>> {
        if let Some(ov) = self.overlay.take() {
            super::super::overlay::leave(rt, ov);
        }
        let old = self.entered.take().expect("native classification entered Meta");
        old.leave_error(rt, ex)
    }
}

#[inline]
fn exit_session<C: Core>(rt: &mut Rt<H<C>>, session: &mut Option<&mut MetaSession<'_>>) -> R<()> {
    if let Some(s) = session.as_deref_mut() {
        s.exit(rt, &[])?;
    }
    Ok(())
}

/// Result of `grind_proof_in_session` without allocating a Lean `ProofOrDecidableResult`.
pub(super) enum MarkClassification {
    No,
    Proof(Obj<lean::Expr>),
    Decidable(Obj<lean::Expr>),
    Err(Obj<IoResult<lean::Expr>>),
}

/// Fast path for `isArrowProposition` on a constant's raw type `ty` (before level instantiation) with `lparams` and `us`.
fn arrow_proposition_const_fast<C: Core>(
    rt: &mut Rt<H<C>>,
    ty: E,
    lparams: Ref<List<lean::Name>>,
    us: Ref<List<lean::Level>>,
    mut arity: usize,
    ctx: MetaArgs<'_>,
    session: &mut Option<&mut MetaSession<'_>>,
) -> R<Option<Io<lean::LBool>>> {
    use lean::LBool;
    if let Some(mut cur) = native_const_type(rt, ty) {
        let mut binders: smallvec::SmallVec<[crate::expr::Expr; 16]> = smallvec::SmallVec::new();
        {
            let st = rt.elab().m.st_ref();
            loop {
                match st.get(cur) {
                    crate::expr::E::Pi(_, _, d, b) if arity != 0 => { binders.push(d); cur = b; arity -= 1; }
                    crate::expr::E::Let(_, d, _, b, _) => { binders.push(d); cur = b; }
                    crate::expr::E::MData(_, b) => cur = b,
                    _ if arity == 0 => {
                        let mut f = cur;
                        let mut num_args = 0usize;
                        while let crate::expr::E::App(fun, _) = st.get(f) {
                            f = fun;
                            num_args += 1;
                        }
                        if let crate::expr::E::BVar(idx) = st.get(f) {
                            let Some(bi) = binders.len().checked_sub(idx as usize + 1) else {
                                return Ok(Some(io_ok(Obj::<LBool>::undef())));
                            };
                            let mut bt = binders[bi];
                            loop {
                                match st.get(bt) {
                                    crate::expr::E::Sort(u) if num_args == 0 => {
                                        let ps: smallvec::SmallVec<[crate::name::Name; 4]> = if st.lv.has_param(u) {
                                            lparams.iter().map(|n| super::super::syntax::native_name_ref(&mut rt.host, n)).collect()
                                        } else {
                                            smallvec::SmallVec::new()
                                        };
                                        let us_vec: smallvec::SmallVec<[Ref<lean::Level>; 4]> = if ps.is_empty() {
                                            smallvec::SmallVec::new()
                                        } else {
                                            us.iter().collect()
                                        };
                                        if never_zero_native_subst(rt, u, &ps, &us_vec)? {
                                            return Ok(Some(io_ok(Obj::<LBool>::false_())));
                                        }
                                        if always_zero_native_subst(rt, u, &ps, &us_vec)? == ZeroCheck::True {
                                            return Ok(Some(io_ok(Obj::<LBool>::true_())));
                                        }
                                        return Ok(Some(io_ok(Obj::<LBool>::undef())));
                                    }
                                    crate::expr::E::Pi(_, _, _, b) if num_args > 0 => {
                                        bt = b;
                                        num_args -= 1;
                                    }
                                    crate::expr::E::MData(_, x) => {
                                        bt = x;
                                    }
                                    crate::expr::E::App(f, a) => {
                                        let crate::expr::E::Const(cn, _) = st.get(f) else {
                                            return Ok(Some(io_ok(Obj::<LBool>::undef())));
                                        };
                                        if !st.names.prefix(cn).is_anon() || st.names.part(cn) != crate::name::Part::Str(st.names.find_sym("outParam").unwrap_or(u32::MAX)) {
                                            return Ok(Some(io_ok(Obj::<LBool>::undef())));
                                        }
                                        bt = a;
                                    }
                                    _ => return Ok(Some(io_ok(Obj::<LBool>::undef()))),
                                }
                            }
                        }
                        break;
                    }
                    _ => return Ok(Some(io_ok(Obj::<LBool>::undef()))),
                }
            }
        }
        // `cur` is the peeled return type with `arity == 0`: check if it needs level instantiation.
        let has_lp = rt.elab().m.st_ref().ex.properties(cur).flags() & (1 << 3) != 0;
        if !has_lp || lparams.is_scalar() || us.is_scalar() {
            let body = super::super::handles::term(&mut rt.host, cur);
            return Ok(Some(quick_ref_in::<C, false>(rt, body.borrow(), ctx, session)?));
        }
        let body = super::super::handles::term(&mut rt.host, cur);
        let inst = super::levels::instantiate_list::<C, true>(rt, body.borrow(), lparams, us)?;
        return Ok(Some(quick_ref_in::<C, false>(rt, inst.borrow(), ctx, session)?));
    }
    Ok(None)
}

fn atom_in<C: Core, const PROOF: bool>(
    rt: &mut Rt<H<C>>,
    atom: ExprView,
    n: usize,
    ctx: MetaArgs<'_>,
    session: &mut Option<&mut MetaSession<'_>>,
) -> R<Io<lean::LBool>> {
    if let ExprView::Const(v) = atom {
        let name = v.decl_name(rt)?;
        let levels = v.us(rt)?;
        let env = ctx.core_state.get(rt).env().to_owned();
        if let Some(info) = super::super::env::lookup_constant_info(rt, env.borrow(), name)? {
            let cv = super::levels::constant_val(info.borrow());
            let lparams = cv.level_params();
            if lparams.iter().count() == levels.iter().count() {
                let raw_ty = cv.type_();
                if !PROOF {
                    if let Some(ans) = arrow_prop_const_fast(rt, raw_ty, lparams, levels, n)? {
                        return Ok(io_ok(ans));
                    }
                } else if let Some(ans) = arrow_proposition_const_fast(rt, raw_ty, lparams, levels, n, ctx, session)? {
                    return Ok(ans);
                }
                exit_session(rt, session)?;
                let ty = calls::core_type_inst(rt, cv.to_owned(), levels.to_owned(), ctx.core_state, Erased)?;
                let Some(ty_value) = ty.borrow().ok() else { return Ok(ty.rethrow()); };
                return if PROOF {
                    arrow_proposition_ref_in(rt, ty_value, n, ctx, session)
                } else {
                    arrow_prop_ref_in(rt, ty_value, n, ctx, false, session)
                };
            }
        }
        let name = name.to_owned();
        let levels = levels.to_owned();
        exit_session(rt, session)?;
        let ty = meta_call!(rt, calls::infer_const_type, ctx, name, levels)?;
        let Some(ty_value) = ty.borrow().ok() else { return Ok(ty.rethrow()); };
        return if PROOF {
            arrow_proposition_ref_in(rt, ty_value, n, ctx, session)
        } else {
            arrow_prop_ref_in(rt, ty_value, n, ctx, false, session)
        };
    }
    let direct_ty = match atom {
        ExprView::Fvar(v) => {
            let id = v.fvar_id(rt)?;
            super::super::phm::id_value(ctx.ctx.lctx().fvar_id_to_decl(), id).map(|d| match d.view() {
                lean::LocalDeclView::Cdecl(c) => c.type_().to_owned(),
                lean::LocalDeclView::Ldecl(l) => l.type_().to_owned(),
            })
        }
        ExprView::Mvar(v) => {
            let id = v.mvar_id(rt)?;
            let st = ctx.state.get_owned();
            super::super::phm::id_value(st.borrow().mctx().decls(), id).map(|d| d.type_().to_owned())
        }
        _ => unreachable!("an atomic expression"),
    };
    if let Some(ty_obj) = direct_ty {
        return if PROOF {
            arrow_proposition_ref_in(rt, ty_obj.borrow(), n, ctx, session)
        } else {
            arrow_prop_ref_in(rt, ty_obj.borrow(), n, ctx, false, session)
        };
    }
    exit_session(rt, session)?;
    let ty = match atom {
        ExprView::Fvar(v) => {
            let id = v.fvar_id(rt)?.to_owned();
            meta_call!(rt, calls::infer_fvar_type, ctx, id)?
        }
        ExprView::Mvar(v) => {
            let id = v.mvar_id(rt)?.to_owned();
            meta_call!(rt, calls::infer_mvar_type, ctx, id)?
        }
        _ => unreachable!("an atomic expression"),
    };
    let Some(ty_value) = ty.borrow().ok() else { return Ok(ty.rethrow()); };
    if PROOF {
        arrow_proposition_ref_in(rt, ty_value, n, ctx, session)
    } else {
        arrow_prop_ref_in(rt, ty_value, n, ctx, false, session)
    }
}

fn quick_ref_in<C: Core, const PROOF: bool>(
    rt: &mut Rt<H<C>>,
    mut cursor: E,
    ctx: MetaArgs<'_>,
    session: &mut Option<&mut MetaSession<'_>>,
) -> R<Io<lean::LBool>> {
    use lean::LBool;
    loop {
        match cursor.view(rt)? {
            ExprView::Bvar(_) | ExprView::Proj(_) => return Ok(io_ok(Obj::<LBool>::undef())),
            ExprView::Sort(_) | ExprView::Lit(_) => return Ok(io_ok(Obj::<LBool>::false_())),
            ExprView::Lam(v) if PROOF => cursor = v.body(rt)?,
            ExprView::ForallE(v) if !PROOF => cursor = v.body(rt)?,
            ExprView::Lam(_) | ExprView::ForallE(_) => return Ok(io_ok(Obj::<LBool>::false_())),
            ExprView::LetE(v) => cursor = v.body(rt)?,
            ExprView::Mdata(v) => cursor = v.expr(rt)?,
            v @ (ExprView::Const(_) | ExprView::Fvar(_) | ExprView::Mvar(_)) => return atom_in::<C, PROOF>(rt, v, 0, ctx, session),
            ExprView::App(v) => { let f = v.fn_(rt)?; return quick_app_ref_in::<C, PROOF>(rt, f, 1, ctx, session); }
        }
    }
}

fn quick_ref<C: Core, const PROOF: bool>(rt: &mut Rt<H<C>>, cursor: E, ctx: MetaArgs<'_>) -> R<Io<lean::LBool>> {
    quick_ref_in::<C, PROOF>(rt, cursor, ctx, &mut None)
}

fn quick<C: Core, const PROOF: bool>(rt: &mut Rt<H<C>>, e: Obj<lean::Expr>, ctx: MetaArgs<'_>) -> R<Io<lean::LBool>> {
    quick_ref::<C, PROOF>(rt, e.borrow(), ctx)
}

fn quick_app_ref_in<C: Core, const PROOF: bool>(
    rt: &mut Rt<H<C>>,
    mut cursor: E,
    mut arity: usize,
    ctx: MetaArgs<'_>,
    session: &mut Option<&mut MetaSession<'_>>,
) -> R<Io<lean::LBool>> {
    use lean::LBool;
    loop {
        match cursor.view(rt)? {
            ExprView::App(v) => { cursor = v.fn_(rt)?; arity += 1; }
            ExprView::Mdata(v) => cursor = v.expr(rt)?,
            ExprView::LetE(v) => cursor = v.body(rt)?,
            ExprView::Lam(v) if arity != 0 => { cursor = v.body(rt)?; arity -= 1; }
            ExprView::Lam(_) if !PROOF => return Ok(io_ok(Obj::<LBool>::false_())),
            ExprView::Lam(v) => { let b = v.body(rt)?; return quick_ref_in::<C, true>(rt, b, ctx, session); }
            v @ (ExprView::Const(_) | ExprView::Fvar(_) | ExprView::Mvar(_)) => return atom_in::<C, PROOF>(rt, v, arity, ctx, session),
            _ => return Ok(io_ok(Obj::<LBool>::undef())),
        }
    }
}

fn quick_app_ref<C: Core, const PROOF: bool>(rt: &mut Rt<H<C>>, cursor: E, arity: usize, ctx: MetaArgs<'_>) -> R<Io<lean::LBool>> {
    quick_app_ref_in::<C, PROOF>(rt, cursor, arity, ctx, &mut None)
}

fn always_zero<C: Core>(rt: &mut Rt<H<C>>, level: Ref<lean::Level>) -> R<bool> {
    Ok(match level.view(rt)? {
        LevelView::Zero => true,
        LevelView::Max(v) => {
            let a = v.field0(rt)?;
            let b = v.field1(rt)?;
            always_zero(rt, a)? && always_zero(rt, b)?
        }
        LevelView::Imax(v) => { let b = v.field1(rt)?; always_zero(rt, b)? }
        _ => false,
    })
}

fn arrow_prop_ref_in<C: Core>(
    rt: &mut Rt<H<C>>,
    mut cursor: E,
    mut arity: usize,
    ctx: MetaArgs<'_>,
    in_entry: bool,
    session: &mut Option<&mut MetaSession<'_>>,
) -> R<Io<lean::LBool>> {
    use lean::LBool;
    loop {
        match cursor.view(rt)? {
            ExprView::Sort(v) if arity == 0 => {
                let level = v.u(rt)?;
                if matches!(level.view(rt)?, LevelView::Zero) { return Ok(io_ok(Obj::<LBool>::true_())); }
                if level_data_of(rt, level)? & (1 << 32) == 0 {
                    return Ok(io_ok(if always_zero(rt, level)? { Obj::<LBool>::true_() } else { Obj::<LBool>::false_() }));
                }
                exit_session(rt, session)?;
                let empty_subst = Obj::ctor(0, [Obj::scalar(0), Obj::scalar(0)], 0);
                if in_entry {
                    return rt.fallback_fn((empty_subst, cursor.to_owned(), Obj::small(0)).meta(ctx));
                }
                return meta_call!(rt, calls::is_arrow_prop, ctx, empty_subst, cursor.to_owned(), Obj::small(0));
            }
            ExprView::ForallE(_) if arity == 0 => return Ok(io_ok(Obj::<LBool>::false_())),
            ExprView::ForallE(v) => { cursor = v.body(rt)?; arity -= 1; }
            ExprView::LetE(v) => cursor = v.body(rt)?,
            ExprView::Mdata(v) => cursor = v.expr(rt)?,
            _ => return Ok(io_ok(Obj::<LBool>::undef())),
        }
    }
}

fn arrow_prop_ref<C: Core>(rt: &mut Rt<H<C>>, cursor: E, arity: usize, ctx: MetaArgs<'_>, in_entry: bool) -> R<Io<lean::LBool>> {
    arrow_prop_ref_in(rt, cursor, arity, ctx, in_entry, &mut None)
}

fn never_zero<C: Core>(rt: &mut Rt<H<C>>, level: Ref<lean::Level>) -> R<bool> {
    Ok(match level.view(rt)? {
        LevelView::Succ(_) => true,
        LevelView::Max(v) => {
            let a = v.field0(rt)?;
            let b = v.field1(rt)?;
            never_zero(rt, a)? || never_zero(rt, b)?
        }
        LevelView::Imax(v) => { let b = v.field1(rt)?; never_zero(rt, b)? }
        _ => false,
    })
}

fn check_prop<C: Core>(rt: &mut Rt<H<C>>, mut e: E, mut num_args: usize) -> R<Obj<lean::LBool>> {
    use lean::LBool;
    loop {
        match e.view(rt)? {
            ExprView::Sort(v) if num_args == 0 => {
                let level = v.u(rt)?;
                return Ok(if never_zero(rt, level)? { Obj::<LBool>::false_() }
                    else if matches!(level.view(rt)?, LevelView::Zero) { Obj::<LBool>::true_() }
                    else { Obj::<LBool>::undef() });
            }
            ExprView::ForallE(v) if num_args > 0 => {
                e = v.body(rt)?;
                num_args -= 1;
            }
            ExprView::Mdata(v) => {
                e = v.expr(rt)?;
            }
            ExprView::App(a) => {
                let head = a.fn_(rt)?;
                let ExprView::Const(head) = head.view(rt)? else { return Ok(Obj::<LBool>::undef()) };
                if !root_name(head.decl_name(rt)?, b"outParam") { return Ok(Obj::<LBool>::undef()); }
                e = a.arg(rt)?;
            }
            _ => return Ok(Obj::<LBool>::undef()),
        }
    }
}

fn arrow_proposition_ref_in<C: Core>(
    rt: &mut Rt<H<C>>,
    mut cursor: E,
    mut arity: usize,
    ctx: MetaArgs<'_>,
    session: &mut Option<&mut MetaSession<'_>>,
) -> R<Io<lean::LBool>> {
    use lean::LBool;
    let mut binders: smallvec::SmallVec<[E; 16]> = smallvec::SmallVec::new();
    loop {
        match cursor.view(rt)? {
            ExprView::ForallE(v) if arity != 0 => { binders.push(v.binder_type(rt)?); cursor = v.body(rt)?; arity -= 1; }
            ExprView::LetE(v) => { binders.push(v.type_(rt)?); cursor = v.body(rt)?; }
            ExprView::Mdata(v) => cursor = v.expr(rt)?,
            _ if arity == 0 => {
                let mut f = cursor;
                let mut num_args = 0usize;
                while let ExprView::App(a) = f.view(rt)? {
                    f = a.fn_(rt)?;
                    num_args += 1;
                }
                if let ExprView::Bvar(v) = f.view(rt)? {
                    let i = v.de_bruijn_index(rt)?.small().and_then(|i| binders.len().checked_sub(i + 1));
                    let Some(i) = i else { return Ok(io_ok(Obj::<LBool>::undef())) };
                    return Ok(io_ok(check_prop(rt, binders[i], num_args)?));
                }
                return quick_ref_in::<C, false>(rt, cursor, ctx, session);
            }
            _ => return Ok(io_ok(Obj::<LBool>::undef())),
        }
    }
}

fn arrow_proposition_ref<C: Core>(rt: &mut Rt<H<C>>, cursor: E, arity: usize, ctx: MetaArgs<'_>) -> R<Io<lean::LBool>> {
    arrow_proposition_ref_in(rt, cursor, arity, ctx, &mut None)
}

fn is_prop<C: Core>(rt: &mut Rt<H<C>>, e: Obj<lean::Expr>, ctx: MetaArgs<'_>) -> R<Io<Any>> {
    let quick = quick_ref::<C, false>(rt, e.borrow(), ctx)?;
    let Some(answer) = quick.borrow().ok() else { return Ok(quick.rethrow()); };
    match answer.view() {
        LBoolView::False => return Ok(io_ok(Obj::bool_of(false).erase())),
        LBoolView::True => return Ok(io_ok(Obj::bool_of(true).erase())),
        LBoolView::Undef => {}
    }
    let mrefs = super::super::boundary::MetaRefs {
        ctx: ctx.ctx, sref: ctx.state, cctx: ctx.core_ctx, csref: ctx.core_state,
    };
    if let Some(res) = super::super::boundary::is_prop_slow_native(rt, e.borrow(), mrefs)? {
        return Ok(res);
    }
    let ty = meta_call!(owned rt, calls::infer_type, ctx, e)?;
    let Some(value) = ty.borrow().ok() else { return Ok(ty.rethrow()); };
    let normalized = meta_call!(rt, calls::whnf_d, ctx, value.to_owned())?;
    let Some(value) = normalized.borrow().ok() else { return Ok(normalized.rethrow()); };
    if !matches!(value.view(rt)?, ExprView::Sort(_)) { return Ok(io_ok(Obj::bool_of(false).erase())); }
    let answer = arrow_prop_ref(rt, value, 0, ctx, false)?;
    let Some(value) = answer.borrow().ok() else { return Ok(answer.rethrow()); };
    Ok(io_ok(Obj::bool_of(matches!(value.view(), LBoolView::True)).erase()))
}

fn is_proof<C: Core>(rt: &mut Rt<H<C>>, e: Obj<lean::Expr>, ctx: MetaArgs<'_>) -> R<Io<Any>> {
    let quick = quick_ref::<C, true>(rt, e.borrow(), ctx)?;
    let Some(answer) = quick.borrow().ok() else { return Ok(quick.rethrow()); };
    match answer.view() {
        LBoolView::False => return Ok(io_ok(Obj::bool_of(false).erase())),
        LBoolView::True => return Ok(io_ok(Obj::bool_of(true).erase())),
        LBoolView::Undef => {}
    }
    let mrefs = super::super::boundary::MetaRefs {
        ctx: ctx.ctx, sref: ctx.state, cctx: ctx.core_ctx, csref: ctx.core_state,
    };
    if let Some(res) = super::super::boundary::is_proof_slow_native(rt, e.borrow(), mrefs)? {
        return Ok(res);
    }
    let ty = meta_call!(owned rt, calls::infer_type, ctx, e)?;
    let Some(value) = ty.borrow().ok() else { return Ok(ty.rethrow()); };
    let prop = is_prop(rt, value.to_owned(), ctx)?;
    let Some(answer) = prop.borrow().ok() else { return Ok(prop.rethrow()); };
    Ok(io_ok(Obj::bool_of(answer.obj_tag() != 0).erase()))
}

fn result_type_in<C: Core>(
    rt: &mut Rt<H<C>>,
    ty: E,
    ctx: MetaArgs<'_>,
    session: &mut Option<&mut MetaSession<'_>>,
) -> R<Io<lean::QuickResult>> {
    use lean::QuickResult;
    let (head, _) = head_arity::<C, false>(rt, ty)?;
    if let ExprView::Const(head) = head && root_name(head.decl_name(rt)?, b"Decidable") {
        return Ok(io_ok(Obj::<QuickResult>::decidable()));
    }
    let prop = quick_ref_in::<C, false>(rt, ty, ctx, session)?;
    let Some(value) = prop.borrow().ok() else { return Ok(prop.rethrow()); };
    match value.view() {
        LBoolView::True => return Ok(io_ok(Obj::<QuickResult>::proof())),
        LBoolView::Undef => return Ok(io_ok(Obj::<QuickResult>::undef())),
        LBoolView::False => {}
    }
    if matches!(ty.view(rt)?, ExprView::Sort(_) | ExprView::ForallE(_)) { return Ok(io_ok(Obj::<QuickResult>::no())); }
    let ExprView::Const(head) = head else { return Ok(io_ok(Obj::<QuickResult>::undef())); };
    let name = head.decl_name(rt)?;
    let env = ctx.core_state.get(rt).env().to_owned();
    if let Some(info) = super::super::env::lookup_constant_info(rt, env.borrow(), name)? {
        return Ok(io_ok(if matches!(info.borrow().view(), ConstantInfoView::InductInfo(_)) {
            Obj::<QuickResult>::no()
        } else {
            Obj::<QuickResult>::undef()
        }));
    }
    exit_session(rt, session)?;
    let f = fns(rt).classify.const_info;
    let info = rt.call_fn(f, (name.to_owned(),).meta(ctx))?;
    let Some(value) = info.borrow().ok() else { return Ok(info.rethrow()); };
    Ok(io_ok(if matches!(value.view(), ConstantInfoView::InductInfo(_)) { Obj::<QuickResult>::no() } else { Obj::<QuickResult>::undef() }))
}

fn grind_quick_in<C: Core>(
    rt: &mut Rt<H<C>>,
    mut e: E,
    ctx: MetaArgs<'_>,
    session: &mut Option<&mut MetaSession<'_>>,
) -> R<Io<lean::QuickResult>> {
    use lean::QuickResult;
    let mut lambda = false;
    let result = loop {
        match e.view(rt)? {
            ExprView::Sort(_) | ExprView::ForallE(_) | ExprView::Lit(_) => return Ok(io_ok(Obj::<QuickResult>::no())),
            ExprView::Bvar(_) | ExprView::Mvar(_) | ExprView::Proj(_) => return Ok(io_ok(Obj::<QuickResult>::undef())),
            ExprView::Mdata(v) => e = v.expr(rt)?,
            ExprView::LetE(v) => e = v.body(rt)?,
            ExprView::Lam(v) => { lambda = true; e = v.body(rt)?; }
            _ => {
                let (head, args) = spine(rt, e)?;
                match head.view(rt)? {
                    ExprView::Const(v) => {
                        let name = v.decl_name(rt)?;
                        let levels = v.us(rt)?;
                        let env = ctx.core_state.get(rt).env().to_owned();
                        let info = match super::super::env::lookup_constant_info(rt, env.borrow(), name)? {
                            Some(info) => info,
                            None => {
                                exit_session(rt, session)?;
                                let f = fns(rt).classify.const_info;
                                let out = rt.call_fn(f, (name.to_owned(),).meta(ctx))?;
                                let Some(value) = out.borrow().ok() else { return Ok(out.rethrow()); };
                                value.to_owned()
                            }
                        };
                        let cv = super::levels::constant_val(info.borrow());
                        let raw_ty = cv.type_();
                        let lparams = cv.level_params();
                        // Fast native peel on raw K_EXPR or lazy TYPE constant type before any level instantiation.
                        if let Some(mut cur) = native_const_type(rt, raw_ty) {
                            let mut i = 0usize;
                            let mut peeled = true;
                            {
                                let st = rt.elab().m.st_ref();
                                while i < args.len() {
                                    match st.get(cur) {
                                        crate::expr::E::Pi(_, _, _, b) => { cur = b; i += 1; }
                                        crate::expr::E::MData(_, b) => cur = b,
                                        _ => { peeled = false; break; }
                                    }
                                }
                            }
                            if !peeled {
                                return Ok(io_ok(Obj::<QuickResult>::undef()));
                            }
                            if i != 0 && let crate::expr::E::BVar(bv) = rt.elab().m.st_ref().get(cur) {
                                let Some(index) = i.checked_sub(bv as usize + 1) else {
                                    return Ok(io_ok(Obj::<QuickResult>::undef()));
                                };
                                break result_type_in(rt, args[index], ctx, session)?;
                            }
                            let has_lp = rt.elab().m.st_ref().ex.properties(cur).flags() & (1 << 3) != 0;
                            let body = super::super::handles::term(&mut rt.host, cur);
                            if !has_lp || lparams.is_scalar() || levels.is_scalar() {
                                break result_type_in(rt, body.borrow(), ctx, session)?;
                            }
                            let inst = super::levels::instantiate_list::<C, true>(rt, body.borrow(), lparams, levels)?;
                            break result_type_in(rt, inst.borrow(), ctx, session)?;
                        }
                        exit_session(rt, session)?;
                        let inst = calls::instantiate_type_level_params(rt, info.borrow(), levels)?;
                        let mut ty = inst.borrow();
                        let mut i = 0;
                        while i < args.len() {
                            match ty.view(rt)? {
                                ExprView::ForallE(v) => { ty = v.body(rt)?; i += 1; }
                                ExprView::Mdata(v) => ty = v.expr(rt)?,
                                _ => return Ok(io_ok(Obj::<QuickResult>::undef())),
                            }
                        }
                        if i != 0 && let ExprView::Bvar(v) = ty.view(rt)? {
                            let Some(index) = v.de_bruijn_index(rt)?.small().and_then(|k| i.checked_sub(k + 1))
                                else { return Ok(io_ok(Obj::<QuickResult>::undef())) };
                            ty = args[index];
                        }
                        break result_type_in(rt, ty, ctx, session)?;
                    }
                    ExprView::Fvar(v) => {
                        let id = v.fvar_id(rt)?;
                        let direct_ty = super::super::phm::id_value(ctx.ctx.lctx().fvar_id_to_decl(), id).map(|d| match d.view() {
                            lean::LocalDeclView::Cdecl(c) => c.type_().to_owned(),
                            lean::LocalDeclView::Ldecl(l) => l.type_().to_owned(),
                        });
                        let typed_holder;
                        let mut ty = match direct_ty {
                            Some(ref t) => t.borrow(),
                            None => {
                                exit_session(rt, session)?;
                                typed_holder = meta_call!(rt, calls::fvar_get_type, ctx, id.to_owned())?;
                                let Some(t) = typed_holder.borrow().ok() else { return Ok(typed_holder.rethrow()); };
                                t
                            }
                        };
                        let mut i = 0;
                        while i < args.len() {
                            match ty.view(rt)? {
                                ExprView::ForallE(v) => { ty = v.body(rt)?; i += 1; }
                                ExprView::Mdata(v) => ty = v.expr(rt)?,
                                _ => return Ok(io_ok(Obj::<QuickResult>::undef())),
                            }
                        }
                        if i != 0 && let ExprView::Bvar(v) = ty.view(rt)? {
                            let Some(index) = v.de_bruijn_index(rt)?.small().and_then(|k| i.checked_sub(k + 1))
                                else { return Ok(io_ok(Obj::<QuickResult>::undef())) };
                            ty = args[index];
                        }
                        break result_type_in(rt, ty, ctx, session)?;
                    }
                    _ => return Ok(io_ok(Obj::<QuickResult>::undef())),
                }
            }
        }
    };
    if lambda && let Some(value) = result.borrow().ok() && matches!(value.view(), QuickResultView::Decidable) {
        return Ok(io_ok(Obj::<QuickResult>::no()));
    }
    Ok(result)
}

fn grind_proof_fallback<C: Core>(
    rt: &mut Rt<H<C>>,
    e: E,
    proof_known: bool,
    ctx: MetaArgs<'_>,
) -> R<Io<lean::ProofOrDecidableResult>> {
    use lean::ProofOrDecidableResult as Result;
    let mrefs = super::super::boundary::MetaRefs {
        ctx: ctx.ctx, sref: ctx.state, cctx: ctx.core_ctx, csref: ctx.core_state,
    };
    let typed = meta_call!(owned rt, calls::infer_type, ctx, e.to_owned())?;
    let Some(ty) = typed.borrow().ok() else { return Ok(typed.rethrow()); };
    if proof_known { return Ok(io_ok(Obj::<Result>::proof(ty.to_owned()))); }
    // Fast syntactic checks on `ty` before entering Meta.
    match ty.view(rt)? {
        ExprView::Sort(_) | ExprView::ForallE(_) | ExprView::Lam(_) | ExprView::Lit(_) => {
            let prop = is_prop(rt, ty.to_owned(), ctx)?;
            let Some(value) = prop.borrow().ok() else { return Ok(prop.rethrow()); };
            return Ok(io_ok(if value.obj_tag() != 0 { Obj::<Result>::proof(ty.to_owned()) } else { Obj::<Result>::no() }));
        }
        ExprView::App(a) => {
            let f = a.fn_(rt)?;
            if let ExprView::Const(c) = f.view(rt)? && name_parts(c.decl_name(rt)?) == Some((None, b"Decidable")) && c.us(rt)?.is_scalar() {
                let arg = a.arg(rt)?;
                return Ok(io_ok(Obj::<Result>::decidable(arg.to_owned())));
            }
        }
        _ => {}
    }
    if let Some(res) = super::super::boundary::grind_classify_type_native(rt, ty, mrefs)? {
        return Ok(res);
    }
    let prop = is_prop(rt, ty.to_owned(), ctx)?;
    let Some(value) = prop.borrow().ok() else { return Ok(prop.rethrow()); };
    if value.obj_tag() != 0 { return Ok(io_ok(Obj::<Result>::proof(ty.to_owned()))); }
    let decidable = meta_call!(rt, calls::grind_is_decidable, ctx, ty.to_owned())?;
    let Some(value) = decidable.borrow().ok() else { return Ok(decidable.rethrow()); };
    Ok(io_ok(value.get().map_or_else(Obj::<Result>::no, |p| Obj::<Result>::decidable(p.to_owned()))))
}

pub(super) fn grind_proof_in_session<C: Core>(
    rt: &mut Rt<H<C>>,
    e: E,
    ctx: MetaArgs<'_>,
    session: &mut MetaSession<'_>,
) -> R<MarkClassification> {
    use super::super::boundary::{GrindEnteredOut, grind_classify_type_entered, grind_proof_entered, lean_expr};
    let quick = grind_quick_in(rt, e, ctx, &mut Some(session))?;
    let Some(value) = quick.borrow().ok() else {
        session.exit(rt, &[])?;
        return Ok(MarkClassification::Err(quick.rethrow()));
    };
    let kind = value.view();
    if matches!(kind, QuickResultView::No) {
        return Ok(MarkClassification::No);
    }
    let proof_known = matches!(kind, QuickResultView::Proof);
    let er = e.erase();
    let tag = if !er.is_external() {
        er.obj_tag()
    } else if let Some((k, _)) = er.external_word() && k & 0xff == super::super::handles::K_EXPR {
        super::super::handles::handle_tag(k)
    } else {
        usize::MAX
    };
    if matches!(tag, APP | LAM | FORALL | LET | MDATA | PROJ) && session.enter(rt, e)? {
        return match grind_proof_entered(rt, e, proof_known)? {
            GrindEnteredOut::No => Ok(MarkClassification::No),
            GrindEnteredOut::Proof(ty) => {
                session.exit(rt, &[ty])?;
                Ok(MarkClassification::Proof(lean_expr(&mut rt.host, ty)))
            }
            GrindEnteredOut::Decidable(p) => {
                session.exit(rt, &[p])?;
                Ok(MarkClassification::Decidable(lean_expr(&mut rt.host, p)))
            }
            GrindEnteredOut::Err(ex) => {
                Ok(MarkClassification::Err(session.leave_error(rt, ex)?))
            }
        };
    }
    // Direct declared type for FVar/MVar (preserving E-graph pointer sharing on Proof) inside the active Meta session.
    let direct_ty = match e.view(rt)? {
        ExprView::Fvar(v) => {
            let id = v.fvar_id(rt)?;
            super::super::phm::id_value(ctx.ctx.lctx().fvar_id_to_decl(), id).map(|d| match d.view() {
                lean::LocalDeclView::Cdecl(c) => c.type_().to_owned(),
                lean::LocalDeclView::Ldecl(l) => l.type_().to_owned(),
            })
        }
        ExprView::Mvar(v) => {
            let id = v.mvar_id(rt)?;
            let st = ctx.state.get_owned();
            super::super::phm::id_value(st.borrow().mctx().decls(), id).map(|d| d.type_().to_owned())
        }
        _ => None,
    };
    if let Some(ty) = direct_ty && session.mrefs.native_with_rec_depth(rt) {
        if proof_known {
            session.exit(rt, &[])?;
            return Ok(MarkClassification::Proof(ty));
        }
        if let ExprView::App(a) = ty.borrow().view(rt)? {
            let f = a.fn_(rt)?;
            if let ExprView::Const(c) = f.view(rt)? && name_parts(c.decl_name(rt)?) == Some((None, b"Decidable")) && c.us(rt)?.is_scalar() {
                let p = a.arg(rt)?.to_owned();
                session.exit(rt, &[])?;
                return Ok(MarkClassification::Decidable(p));
            }
        }
        if session.enter(rt, ty.borrow())? {
            return match grind_classify_type_entered(rt, ty.borrow())? {
                GrindEnteredOut::No => Ok(MarkClassification::No),
                GrindEnteredOut::Proof(_) => {
                    session.exit(rt, &[])?;
                    Ok(MarkClassification::Proof(ty))
                }
                GrindEnteredOut::Decidable(p) => {
                    session.exit(rt, &[p])?;
                    Ok(MarkClassification::Decidable(lean_expr(&mut rt.host, p)))
                }
                GrindEnteredOut::Err(ex) => {
                    let old = session.entered.take().expect("native classification entered Meta");
                    Ok(MarkClassification::Err(old.leave_error(rt, ex)?))
                }
            };
        }
    }
    session.exit(rt, &[])?;
    let res = grind_proof_fallback(rt, e, proof_known, ctx)?;
    let Some(classified) = res.borrow().ok() else {
        return Ok(MarkClassification::Err(res.rethrow()));
    };
    Ok(match classified.view() {
        lean::ProofOrDecidableResultView::No => MarkClassification::No,
        lean::ProofOrDecidableResultView::Proof(p) => MarkClassification::Proof(p.type_().to_owned()),
        lean::ProofOrDecidableResultView::Decidable(p) => MarkClassification::Decidable(p.p().to_owned()),
    })
}

pub(super) fn grind_proof_in<C: Core>(rt: &mut Rt<H<C>>, e: E, ctx: MetaArgs<'_>) -> R<Io<lean::ProofOrDecidableResult>> {
    use lean::ProofOrDecidableResult as Result;
    let quick = grind_quick_in(rt, e, ctx, &mut None)?;
    let Some(value) = quick.borrow().ok() else { return Ok(quick.rethrow()); };
    let kind = value.view();
    if matches!(kind, QuickResultView::No) { return Ok(io_ok(Obj::<Result>::no())); }
    let mrefs = super::super::boundary::MetaRefs {
        ctx: ctx.ctx, sref: ctx.state, cctx: ctx.core_ctx, csref: ctx.core_state,
    };
    let er = e.erase();
    let tag = if !er.is_external() {
        er.obj_tag()
    } else if let Some((k, _)) = er.external_word() && k & 0xff == super::super::handles::K_EXPR {
        super::super::handles::handle_tag(k)
    } else {
        usize::MAX
    };
    if matches!(tag, APP | LAM | FORALL | LET | MDATA | PROJ) {
        if let Some(res) = super::super::boundary::grind_proof_native(rt, e, matches!(kind, QuickResultView::Proof), mrefs)? {
            return Ok(res);
        }
    }
    grind_proof_fallback(rt, e, matches!(kind, QuickResultView::Proof), ctx)
}

fn grind_proof<C: Core>(rt: &mut Rt<H<C>>, e: Obj<lean::Expr>, ctx: MetaArgs<'_>) -> R<Io<lean::ProofOrDecidableResult>> {
    grind_proof_in(rt, e.borrow(), ctx)
}

lean_rt::prim! {
    fn matcher_app[C: Core](rt: H<C>) for lean_rt::overrides::IsMatcherAppCoreOpt => (env, e) -> Obj<Opt<lean::MatcherInfo>> {
        Ok(matcher(rt, env, e)?.unwrap_or_else(Obj::none))
    }
}

lean_rt::prim! {
    fn is_matcher_app[C: Core](rt: H<C>) for lean_rt::overrides::IsMatcherAppCore => (env, e) -> bool {
        Ok(matcher(rt, env, e)?.is_some())
    }
}

lean_rt::prim! {
    fn lit_to_ctor[C: Core](rt: H<C>) for lean_rt::overrides::LitToCtor => (e, mctx, ms, cctx, cs, w) -> Io<lean::Expr> {
        if expr_flags(rt, e.borrow())? & (3 << 41) == 0 && !literal_head(rt, e.borrow())? { return Ok(io_ok(e)); }
        rt.fallback_fn((e, mctx, ms, cctx, cs, w))
    }
}

lean_rt::prim! {
    fn constructor_app[C: Core](rt: H<C>) for lean_rt::overrides::ConstructorAppOpt => (e, mctx, ms, cctx, cs, w) -> Io<Opt<CtorApp>> {
        let converted = calls::lit_to_ctor(rt, e, mctx, ms, cctx, cs, w)?;
        let Some(value) = converted.borrow().ok() else { return Ok(converted.rethrow()); };
        constructor_result(rt, value, cs)
    }
}

lean_rt::prim! {
    fn offset[C: Core](rt: H<C>) for lean_rt::overrides::IsOffsetOpt => (e, mctx, ms, cctx, cs, w) -> Io<Offset> {
        if offset_head(rt, e.borrow())? { rt.fallback_fn((e, mctx, ms, cctx, cs, w)) }
        else { Ok(io_ok(Obj::none())) }
    }
}

lean_rt::prim! {
    fn constructor_args_prime[C: Core](rt: H<C>) for lean_rt::overrides::ConstructorAppPrimeOpt => (e, mctx, ms, cctx, cs, w) -> Io<Opt<CtorApp>> {
        constructor_prime(rt, e, MetaArgs { ctx: mctx, state: ms, core_ctx: cctx, core_state: cs })
    }
}

lean_rt::prim! {
    fn constructor_info_prime[C: Core](rt: H<C>) for lean_rt::overrides::IsConstructorAppPrimeOpt => (e, mctx, ms, cctx, cs, w) -> Io<Opt<lean::ConstructorVal>> {
        constructor_prime(rt, e, MetaArgs { ctx: mctx, state: ms, core_ctx: cctx, core_state: cs })
    }
}

lean_rt::prim! {
    fn constructor_core[C: Core](rt: H<C>) for lean_rt::overrides::IsConstructorAppCoreOpt => (e, mctx, ms, cctx, cs, w) -> Io<Opt<lean::ConstructorVal>> {
        constructor_result(rt, e, cs)
    }
}

lean_rt::prim! {
    fn constructor_reduced[C: Core](rt: H<C>) for lean_rt::overrides::IsConstructorAppCoreOptRedArg => (e, cs, w) -> Io<Opt<lean::ConstructorVal>> {
        constructor_result(rt, e, cs)
    }
}

lean_rt::prim! {
    fn is_prop_entry[C: Core](rt: H<C>) for lean_rt::overrides::MetaIsProp => (e, mctx, ms, cctx, cs, w) -> Io<Any> {
        is_prop(rt, e, MetaArgs { ctx: mctx, state: ms, core_ctx: cctx, core_state: cs })
    }
}

lean_rt::prim! {
    fn is_proof_entry[C: Core](rt: H<C>) for lean_rt::overrides::MetaIsProof => (e, mctx, ms, cctx, cs, w) -> Io<Any> {
        is_proof(rt, e, MetaArgs { ctx: mctx, state: ms, core_ctx: cctx, core_state: cs })
    }
}

lean_rt::prim! {
    fn prop_quick[C: Core](rt: H<C>) for lean_rt::overrides::MetaIsPropQuick => (e, mctx, ms, cctx, cs, w) -> Io<lean::LBool> {
        quick::<C, false>(rt, e, MetaArgs { ctx: mctx, state: ms, core_ctx: cctx, core_state: cs })
    }
}

lean_rt::prim! {
    fn proof_quick[C: Core](rt: H<C>) for lean_rt::overrides::MetaIsProofQuick => (e, mctx, ms, cctx, cs, w) -> Io<lean::LBool> {
        quick::<C, true>(rt, e, MetaArgs { ctx: mctx, state: ms, core_ctx: cctx, core_state: cs })
    }
}

lean_rt::prim! {
    fn prop_quick_app[C: Core](rt: H<C>) for lean_rt::overrides::MetaIsPropQuickApp => (sigma, e, n, mctx, ms, cctx, cs, w) -> Io<lean::LBool> {
        if !sigma.borrow().field(0).is_scalar() {
            return rt.fallback_fn((sigma, e, n, mctx, ms, cctx, cs, w));
        }
        let Some(arity) = n.borrow().small() else {
            return rt.fallback_fn((sigma, e, n, mctx, ms, cctx, cs, w));
        };
        quick_app_ref::<C, false>(rt, e.borrow(), arity, MetaArgs { ctx: mctx, state: ms, core_ctx: cctx, core_state: cs })
    }
}

lean_rt::prim! {
    fn proof_quick_app[C: Core](rt: H<C>) for lean_rt::overrides::MetaIsProofQuickApp => (e, n, mctx, ms, cctx, cs, w) -> Io<lean::LBool> {
        let Some(arity) = n.borrow().small() else {
            return rt.fallback_fn((e, n, mctx, ms, cctx, cs, w));
        };
        quick_app_ref::<C, true>(rt, e.borrow(), arity, MetaArgs { ctx: mctx, state: ms, core_ctx: cctx, core_state: cs })
    }
}

lean_rt::prim! {
    fn arrow_prop_entry[C: Core](rt: H<C>) for lean_rt::overrides::MetaIsArrowProp => (sigma, e, n, mctx, ms, cctx, cs, w) -> Io<lean::LBool> {
        if !sigma.borrow().field(0).is_scalar() {
            return rt.fallback_fn((sigma, e, n, mctx, ms, cctx, cs, w));
        }
        let Some(arity) = n.borrow().small() else {
            return rt.fallback_fn((sigma, e, n, mctx, ms, cctx, cs, w));
        };
        arrow_prop_ref(rt, e.borrow(), arity, MetaArgs { ctx: mctx, state: ms, core_ctx: cctx, core_state: cs }, true)
    }
}

lean_rt::prim! {
    fn arrow_proposition_entry[C: Core](rt: H<C>) for lean_rt::overrides::MetaIsArrowProposition => (sigma, e, n, mctx, ms, cctx, cs, w) -> Io<lean::LBool> {
        if !sigma.borrow().field(0).is_scalar() {
            return rt.fallback_fn((sigma, e, n, mctx, ms, cctx, cs, w));
        }
        let Some(arity) = n.small() else {
            return rt.fallback_fn((sigma, e, n, mctx, ms, cctx, cs, w));
        };
        arrow_proposition_ref(rt, e.borrow(), arity, MetaArgs { ctx: mctx, state: ms, core_ctx: cctx, core_state: cs })
    }
}

lean_rt::prim! {
    fn grind_quick_entry[C: Core](rt: H<C>) for lean_rt::overrides::GrindIsProofOrDecidableQuick => (e, mctx, ms, cctx, cs, w) -> Io<lean::QuickResult> {
        grind_quick_in(rt, e.borrow(), MetaArgs { ctx: mctx, state: ms, core_ctx: cctx, core_state: cs }, &mut None)
    }
}

lean_rt::prim! {
    fn grind_proof_entry[C: Core](rt: H<C>) for lean_rt::overrides::GrindIsProofOrDecidable => (e, mctx, ms, cctx, cs, w) -> Io<lean::ProofOrDecidableResult> {
        grind_proof(rt, e, MetaArgs { ctx: mctx, state: ms, core_ctx: cctx, core_state: cs })
    }
}

pub(super) fn register<C: Core>(rt: &mut Rt<H<C>>) {
    rt.over_sig(matcher_app::<C>());
    rt.over_sig(is_matcher_app::<C>());
    rt.over_sig(lit_to_ctor::<C>());
    rt.over_sig(constructor_app::<C>());
    rt.over_sig(offset::<C>());
    rt.over_sig(constructor_args_prime::<C>());
    rt.over_sig(constructor_info_prime::<C>());
    rt.over_sig(constructor_core::<C>());
    rt.over_sig(constructor_reduced::<C>());
    rt.over_sig(is_prop_entry::<C>());
    rt.over_sig(is_proof_entry::<C>());
    rt.over_sig(prop_quick::<C>());
    rt.over_sig(proof_quick::<C>());
    rt.over_sig(prop_quick_app::<C>());
    rt.over_sig(proof_quick_app::<C>());
    rt.over_sig(arrow_prop_entry::<C>());
    rt.over_sig(arrow_proposition_entry::<C>());
    rt.over_sig(grind_quick_entry::<C>());
    rt.over_sig(grind_proof_entry::<C>());
}


#[cfg(test)]
mod tests {
    use crate::elab::lean_meta::lend::Lend as _;
    use super::*;
    use super::super::super as layer;
    use layer::metam::testing::{core_context, core_state, meta_state};
    use lean_rt::typed::{Args, Param};
    use lean_rt::views::ProofOrDecidableResultView;

    fn f<C: Core, A: Args, T: Param>(rt: &mut Rt<H<C>>, name: &str) -> Fun<A, T> {
        let id = layer::fun(rt, name);
        rt.typed_fn(id)
    }

    fn compare<C: Core, A: Args + Clone, T>(
        rt: &mut Rt<H<C>>, f: Fun<A, Io<T>>, ir: &[u32], args: A,
        equal: impl FnOnce(&mut Rt<H<C>>, Ref<T>, Ref<T>) -> bool,
    ) {
        let expected = super::super::testing::lean(rt, f, ir, args.clone());
        let actual = rt.call_fn(f, args);
        match (expected, actual) {
            (Ok(x), Ok(y)) => match (x.borrow().ok(), y.borrow().ok()) {
                (Some(x), Some(y)) => assert!(equal(rt, x, y), "{}", rt.name_of(f.id())),
                (None, None) => {}
                _ => panic!("different results of {}", rt.name_of(f.id())),
            },
            (Err(x), Err(y)) => assert_eq!(x.0, y.0, "{}", rt.name_of(f.id())),
            _ => panic!("different interpreter outcomes for {}", rt.name_of(f.id())),
        }
    }

    fn compare_success<C: Core, A: Args + Clone, T>(
        rt: &mut Rt<H<C>>, f: Fun<A, Io<T>>, ir: &[u32], args: A,
        equal: impl FnOnce(&mut Rt<H<C>>, Ref<T>, Ref<T>) -> bool,
    ) {
        let (x, y) = super::super::testing::lean_and_host(rt, f, ir, args).unwrap();
        let x = x.borrow().ok().unwrap_or_else(|| panic!("Lean threw in {}", rt.name_of(f.id())));
        let y = y.borrow().ok().unwrap_or_else(|| panic!("the host threw in {}", rt.name_of(f.id())));
        assert!(equal(rt, x, y), "{}", rt.name_of(f.id()));
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn matcher_queries_follow_environment_versions_and_exact_arity() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            layer::set_imports(&["Lean".into()]);
            let mut layer = layer::Meta::<Native>::load().expect("meta image");
            let mut elab = crate::elab::Elab::new(Native::new(crate::env::Store::empty(), crate::env::Env::new(Vec::new()), crate::info::Info::default()));
            layer.rt.with_test_elab(&mut elab, |rt| {
                let env = layer::env::environment(rt, crate::name::Name::ANON).unwrap().into_obj();
                let add: Fun<(Obj, Obj<lean::Name>, Obj<lean::MatcherInfo>), Obj> = f(rt, "Lean.Meta.Match.Extension.addMatcherInfo");
                let default: Fun<(), Obj<lean::MatcherInfo>> = f(rt, "Lean.Meta.Match.instInhabitedMatcherInfo");
                let info = rt.call_fn(default, ()).unwrap();
                let query: Fun<(Obj, E<'static>), Obj<Opt<lean::MatcherInfo>>> = f(rt, "Lean.Meta.isMatcherAppCore?");
                let yes: Fun<(Obj, E<'static>), bool> = f(rt, "Lean.Meta.isMatcherAppCore");
                let arg = mk_bvar(rt, 0).unwrap();
                for text in ["MatcherTest.match_1", "MatcherTest.regular", "MatcherTest.match_1._@.Scopes._hyg.1", "MatcherTest.match_1.1", "MatcherTest.match_1._@.Scopes._hyg.1.2", "MatcherTest.match_1._hyg.1", "MatcherTest.match_"] {
                    let name = Obj::<lean::Name>::of_str(text);
                    let updated = rt.call_fn(add, (env.clone(), name.clone(), info.clone())).unwrap();
                    let mut e = constructors::mk_const(rt, name, Obj::list_of(std::iter::empty())).unwrap();
                    for _ in 0..4 {
                        for version in [&env, &updated] {
                            let (x, y) = super::super::testing::lean_and_host(rt, query, &[], (version.clone(), e.borrow())).unwrap();
                            assert_eq!(x.borrow().get().map(Ref::addr), y.borrow().get().map(Ref::addr));
                            let (x, y) = super::super::testing::lean_and_host(rt, yes, &[], (version.clone(), e.borrow())).unwrap();
                            assert_eq!(x, y);
                        }
                        e = mk_app(rt, e, arg.clone()).unwrap();
                    }
                }
            });
        }).unwrap().join().unwrap();
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn is_prop_uses_variable_types_in_the_callers_context() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            layer::set_imports(&["Lean".into()]);
            let mut layer = layer::Meta::<Native>::load().expect("meta image");
            let mut elab = crate::elab::Elab::new(Native::new(crate::env::Store::empty(), crate::env::Env::new(Vec::new()), crate::info::Info::default()));
            let prop = elab.m.st.prop();
            let one = elab.m.st.lv.succ(crate::level::Level(0));
            let ty = elab.m.st.sort(one);
            let bvar = elab.m.st.bvar(0);
            let id = elab.m.st.lam(crate::name::Name::ANON, crate::expr::BI::Default, ty, bvar);
            let beta = elab.m.st.app(id, prop);
            let hole = elab.m.new_mvar(beta, crate::meta::MKind::Natural);
            layer.rt.with_test_elab(&mut elab, |rt| {
                let env = layer::env::environment(rt, crate::name::Name::ANON).unwrap().into_obj();
                let cs = core_state(rt, env);
                let cctx = core_context(rt, 1000);
                let ms = meta_state(rt, &[hole]);
                let base = calls::meta_context_default(rt).unwrap();
                let is_prop: MetaFn<ExprArg, Bool> = f(rt, "Lean.Meta.isProp");
                let quick: MetaFn<ExprArg, lean::LBool> = f(rt, "Lean.Meta.isPropQuick");
                let prop = layer::handles::term(&mut rt.host, prop);
                let ty = layer::handles::term(&mut rt.host, ty);
                for (i, nondep) in [None, Some(true), Some(false)].into_iter().enumerate() {
                    let a = Obj::<lean::Name>::of_str(&format!("a{i}"));
                    let x = Obj::<lean::Name>::of_str(&format!("x{i}"));
                    let l = base.borrow().lctx().to_owned();
                    let l = match nondep {
                        None => layer::state::lctx_mk_local_decl(l, a.clone(), a.clone(), ty.clone(), 0, 0),
                        Some(nd) => layer::state::lctx_mk_let_decl(l, a.clone(), a.clone(), ty.clone(), prop.clone(), nd, 0),
                    };
                    let l = layer::state::lctx_mk_local_decl(l, x.clone(), x.clone(), constructors::mk_fvar(a), 0, 0);
                    let mut context = base.clone().into_mut();
                    context.set_lctx(l);
                    let context = context.into_obj();
                    let ctx = MetaArgs { ctx: context.borrow(), state: ms.borrow(), core_ctx: cctx.borrow(), core_state: cs.borrow() };
                    let args = (constructors::mk_fvar(x),).meta(ctx);
                    let n = rt.host.hs.fvar_of.len();
                    let result = rt.call_fn(quick, args.clone()).unwrap();
                    assert!(matches!(result.borrow().ok().unwrap().view(), LBoolView::Undef));
                    let answer = rt.call_fn(is_prop, args.clone()).unwrap();
                    assert_eq!(answer.borrow().ok().unwrap().get(), nondep == Some(false));
                    if nondep != Some(false) {
                        assert_eq!(rt.host.hs.fvar_of.len(), n, "a neutral type needs no local declarations imported");
                    }
                    let expected = super::super::testing::lean(rt, is_prop, &[quick.id()], args.clone()).unwrap();
                    assert_eq!(answer.borrow().ok().unwrap().get(), expected.borrow().ok().unwrap().get());

                    let at_limit = layer::boundary::core_at_depth(cctx.borrow(), 1000);
                    let limited = MetaArgs { core_ctx: at_limit.borrow(), ..ctx };
                    let answer = rt.call_fn(is_prop, (args.0,).meta(limited)).unwrap();
                    let Err(error) = layer::frame::ok_or_runtime(rt, answer.borrow()).unwrap() else { panic!("expected maxRecDepth") };
                    assert!(matches!(error.into_parts(), crate::meta::RuntimeParts::Limit(crate::meta::RuntimeLimit::RecDepth, _)));
                }
                let ctx = MetaArgs { ctx: base.borrow(), state: ms.borrow(), core_ctx: cctx.borrow(), core_state: cs.borrow() };
                let hole = layer::handles::term(&mut rt.host, hole);
                compare_success(rt, is_prop, &[quick.id()], (hole,).meta(ctx), |_, x, y| x.get() && y.get());
            });
        }).unwrap().join().unwrap();
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn classifiers_use_the_callers_reference_and_full_depth() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            layer::set_imports(&["Lean".into()]);
            let mut layer = layer::Meta::<Native>::load().expect("meta image");
            let mut elab = crate::elab::Elab::new(Native::new(crate::env::Store::empty(), crate::env::Env::new(Vec::new()), crate::info::Info::default()));
            let prop = elab.m.st.prop();
            let one = elab.m.st.lv.succ(crate::level::Level(0));
            let ty = elab.m.st.sort(one);
            layer.rt.with_test_elab(&mut elab, |rt| {
                let env = layer::env::environment(rt, crate::name::Name::ANON).unwrap().into_obj();
                let cs = core_state(rt, env);
                let cctx = core_context(rt, 1000);
                let ms = meta_state(rt, &[]);
                let base = calls::meta_context_default(rt).unwrap();
                // let A : Type := Prop, p : A, h : p. Both quick classifiers are undecided.
                let a = Obj::<lean::Name>::of_str("A");
                let p = Obj::<lean::Name>::of_str("p");
                let h = Obj::<lean::Name>::of_str("h");
                let prop = layer::handles::term(&mut rt.host, prop);
                let ty = layer::handles::term(&mut rt.host, ty);
                let l = layer::state::lctx_mk_let_decl(base.borrow().lctx().to_owned(), a.clone(), a.clone(), ty, prop, false, 0);
                let l = layer::state::lctx_mk_local_decl(l, p.clone(), p.clone(), constructors::mk_fvar(a), 0, 0);
                let p = constructors::mk_fvar(p);
                let l = layer::state::lctx_mk_local_decl(l, h.clone(), h.clone(), p.clone(), 0, 0);
                let mut context = base.into_mut();
                context.set_lctx(l);
                let context = context.into_obj();
                let h = constructors::mk_fvar(h);
                let p = mk_mdata(rt, Obj::list_of(std::iter::empty()), p).unwrap();
                let is_prop: MetaFn<ExprArg, Bool> = f(rt, "Lean.Meta.isProp");
                let is_proof: MetaFn<ExprArg, Bool> = f(rt, "Lean.Meta.isProof");
                let grind: MetaFn<ExprArg, lean::ProofOrDecidableResult> = f(rt, &format!("{GRIND}.isProofOrDecidable"));
                for (depth, limit) in [(1000, 1000), (u32::MAX as u64, 0), (1 << 40, 1 << 42), (u64::MAX - 1, u64::MAX)] {
                    let mut core = cctx.clone().into_mut();
                    core.set_ref(Obj::<lean::Syntax>::atom(Obj::<lean::SourceInfo>::none_(), Obj::string_of("call-site")));
                    core.set_curr_rec_depth(Obj::<Nat>::of_u64(depth));
                    let mut cold = cctx.borrow().to_cold().to_owned().into_mut();
                    cold.set_max_rec_depth(Obj::<Nat>::of_u64(limit));
                    core.set_to_cold(cold.into_obj());
                    let core = core.into_obj();
                    let ctx = MetaArgs { ctx: context.borrow(), state: ms.borrow(), core_ctx: core.borrow(), core_state: cs.borrow() };
                    for (classifier, e) in [(is_prop, &p), (is_proof, &h)] {
                        let args = (e.clone(),).meta(ctx);
                        let expected = super::super::testing::lean(rt, classifier, &[], args.clone()).unwrap();
                        let result = rt.call_fn(classifier, args).unwrap();
                        for value in [expected, result] {
                            if depth == limit {
                                let Err(error) = layer::frame::ok_or_runtime(rt, value.borrow()).unwrap() else { panic!("expected maxRecDepth") };
                                let crate::meta::RuntimeParts::Limit(crate::meta::RuntimeLimit::RecDepth, msg) = error.into_parts() else { panic!("expected maxRecDepth") };
                                assert_eq!(msg.reference().and_then(|r| r.atom_val()), Some("call-site"));
                            } else {
                                assert!(value.borrow().ok().expect("depth below limit").get());
                            }
                        }
                    }
                    if depth != limit {
                        let result = rt.call_fn(grind, (h.clone(),).meta(ctx)).unwrap();
                        assert!(matches!(result.borrow().ok().expect("depth below limit").view(), ProofOrDecidableResultView::Proof(_)));
                    }
                }
            });
        }).unwrap().join().unwrap();
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn grind_declaration_shortcuts_respect_infer_type_depth() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            layer::set_imports(&["Lean".into()]);
            let mut layer = layer::Meta::<Native>::load().expect("meta image");
            let mut elab = crate::elab::Elab::new(Native::new(crate::env::Store::empty(), crate::env::Env::new(Vec::new()), crate::info::Info::default()));
            let prop = elab.m.st.prop();
            let one = elab.m.st.lv.mk(crate::level::LNode::Succ(crate::level::LevelStore::ZERO));
            let type_ = elab.m.st.sort(one);
            let name = elab.m.st.names.of("Decidable");
            let ty = elab.m.st.pi(crate::name::Name::ANON, crate::expr::BI::Default, prop, type_);
            elab.m.add_const(crate::env::Const { name, lparams: vec![], ty, kind: crate::env::Kind::Axiom, unsafe_: false }, crate::modules::Exported::AsIs);
            layer.rt.with_test_elab(&mut elab, |rt| {
                let env = layer::env::environment(rt, crate::name::Name::ANON).unwrap().into_obj();
                let cs = core_state(rt, env);
                let cctx = core_context(rt, 1000);
                let ms = meta_state(rt, &[]);
                let base = calls::meta_context_default(rt).unwrap();
                let prop = layer::handles::term(&mut rt.host, prop);
                let p = Obj::<lean::Name>::of_str("p");
                let h = Obj::<lean::Name>::of_str("h");
                let d = Obj::<lean::Name>::of_str("d");
                let l = layer::state::lctx_mk_local_decl(base.borrow().lctx().to_owned(), p.clone(), p.clone(), prop.clone(), 0, 0);
                let p = constructors::mk_fvar(p);
                let l = layer::state::lctx_mk_local_decl(l, h.clone(), h.clone(), p.clone(), 0, 0);
                let decidable = constructors::mk_const(rt, Obj::<lean::Name>::of_str("Decidable"), Obj::list_of(std::iter::empty())).unwrap();
                let ty = mk_app(rt, decidable, p.clone()).unwrap();
                let l = layer::state::lctx_mk_local_decl(l, d.clone(), d.clone(), ty, 0, 0);
                let mut context = base.into_mut();
                context.set_lctx(l);
                let context = context.into_obj();
                let proof: MetaFn<ExprArg, lean::ProofOrDecidableResult> = f(rt, &format!("{GRIND}.isProofOrDecidable"));
                let h = constructors::mk_fvar(h);
                let tagged = mk_mdata(rt, Obj::list_of(std::iter::empty()), h.clone()).unwrap();
                let cases = [prop, h, constructors::mk_fvar(d), tagged];
                let infer: layer::metam::MetaOwnedFn<ExprArg, lean::Expr> = f(rt, "Lean.Meta.inferTypeImp");
                for depth in [1000, 999, 1001] {
                    let core = layer::boundary::core_at_depth(cctx.borrow(), depth);
                    let ctx = MetaArgs { ctx: context.borrow(), state: ms.borrow(), core_ctx: core.borrow(), core_state: cs.borrow() };
                    for (i, e) in cases.iter().enumerate() {
                        let expect_limit = i != 0 && depth == 1000;
                        let inferred = super::super::testing::lean(rt, infer, &[], (e.clone(),).meta_owned(ctx)).unwrap();
                        assert_eq!(inferred.borrow().ok().is_none(), depth == 1000, "inferTypeImp {i}, depth {depth}");
                        let args = (e.clone(),).meta(ctx);
                        let expected = super::super::testing::lean(rt, proof, &[], args.clone()).unwrap();
                        let result = rt.call_fn(proof, args).unwrap();
                        assert_eq!(expected.borrow().ok().is_none(), expect_limit, "Lean grind classifier {i}, depth {depth}");
                        assert_eq!(result.borrow().ok().is_none(), expect_limit, "grind classifier {i}, depth {depth}");
                        let mut session = MetaSession::new(ctx);
                        let result = grind_proof_in_session(rt, e.borrow(), ctx, &mut session).unwrap();
                        session.exit(rt, &[]).unwrap();
                        match (i, result) {
                            (0, MarkClassification::No) => {}
                            (1, MarkClassification::Proof(ty)) if !expect_limit => assert!(ty.borrow().same(p.borrow())),
                            (2, MarkClassification::Decidable(arg)) if !expect_limit => assert!(arg.borrow().same(p.borrow())),
                            (3, MarkClassification::Proof(ty)) if !expect_limit => assert!(eq(rt, ty.borrow(), p.borrow(), true).unwrap()),
                            (_, MarkClassification::Err(err)) if expect_limit => {
                                let Err(error) = layer::frame::ok_or_runtime(rt, err.borrow()).unwrap() else { panic!("expected maxRecDepth") };
                                assert!(matches!(error.into_parts(), crate::meta::RuntimeParts::Limit(crate::meta::RuntimeLimit::RecDepth, _)));
                            }
                            _ => panic!("grind session {i}, depth {depth}"),
                        }
                    }
                }
            });
        }).unwrap().join().unwrap();
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn classifiers_match_lean_on_binder_spines_and_universe_shapes() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            layer::set_imports(&["Lean".into()]);
            let mut layer = layer::Meta::<Native>::load().expect("meta image");
            let mut elab = crate::elab::Elab::new(Native::new(crate::env::Store::empty(), crate::env::Env::new(Vec::new()), crate::info::Info::default()));
            let prop = elab.m.st.prop();
            let one = elab.m.st.lv.mk(crate::level::LNode::Succ(crate::level::LevelStore::ZERO));
            let type_ = elab.m.st.sort(one);
            let arrow = elab.m.st.pi(crate::name::Name::ANON, crate::expr::BI::Default, prop, prop);
            let bvar = elab.m.st.bvar(0);
            let identity = elab.m.st.lam(crate::name::Name::ANON, crate::expr::BI::Default, prop, bvar);
            let atom_names: Vec<_> = [prop, type_, arrow, prop, prop, prop, prop].into_iter().enumerate().map(|(i, ty)| {
                let text = format!("ClassifierTest.c{i}");
                let name = elab.m.st.names.of(&text);
                let kind = match i {
                    0 | 1 => crate::env::Kind::Axiom,
                    2 => crate::env::Kind::Def { value: identity, hints: crate::env::Hints::Abbrev, all: crate::env::Block::Alone, partial: false },
                    _ => crate::env::Kind::Ctor { induct: crate::name::Name::ANON, cidx: 0, nparams: (i as u32 - 3) / 2, nfields: (i as u32 - 3) % 2 },
                };
                elab.m.add_const(crate::env::Const { name, lparams: vec![], ty, kind, unsafe_: false }, crate::modules::Exported::AsIs);
                text
            }).collect();
            let proposition_name = elab.m.st.names.of("ClassifierTest.c0");
            let proposition = elab.m.st.cnst(proposition_name, &[]);
            let decidable_name = elab.m.st.names.of("Decidable");
            let decidable_type = elab.m.st.pi(crate::name::Name::ANON, crate::expr::BI::Default, prop, type_);
            let decidable = elab.m.st.cnst(decidable_name, &[]);
            let decision_type = elab.m.st.app(decidable, proposition);
            let mut proof_terms = vec![prop, identity];
            for (text, ty) in [("Decidable", decidable_type), ("ClassifierTest.proof", proposition), ("ClassifierTest.decision", decision_type)] {
                let name = elab.m.st.names.of(text);
                elab.m.add_const(crate::env::Const { name, lparams: vec![], ty, kind: crate::env::Kind::Axiom, unsafe_: false }, crate::modules::Exported::AsIs);
                proof_terms.push(elab.m.st.cnst(name, &[]));
            }
            for (suffix, value) in [("Prop", prop), ("Type", type_)] {
                let alias = elab.m.st.names.of(&format!("ClassifierTest.alias{suffix}"));
                let two = elab.m.st.lv.mk(crate::level::LNode::Succ(one));
                let sort_two = elab.m.st.sort(two);
                let alias_type = if suffix == "Prop" { type_ } else { sort_two };
                elab.m.add_const(crate::env::Const { name: alias, lparams: vec![], ty: alias_type,
                    kind: crate::env::Kind::Def { value, hints: crate::env::Hints::Abbrev, all: crate::env::Block::Alone, partial: false }, unsafe_: false }, crate::modules::Exported::AsIs);
                let ty = elab.m.st.cnst(alias, &[]);
                let name = elab.m.st.names.of(&format!("ClassifierTest.typedBy{suffix}"));
                elab.m.add_const(crate::env::Const { name, lparams: vec![], ty,
                    kind: crate::env::Kind::Axiom, unsafe_: false }, crate::modules::Exported::AsIs);
                proof_terms.push(elab.m.st.cnst(name, &[]));
            }
            let consume_type = elab.m.st.pi(crate::name::Name::ANON, crate::expr::BI::Default, proposition, type_);
            let consume_type = elab.m.st.pi(crate::name::Name::ANON, crate::expr::BI::Default, proposition, consume_type);
            let consume = elab.m.st.names.of("ClassifierTest.consume");
            elab.m.add_const(crate::env::Const { name: consume, lparams: vec![], ty: consume_type, kind: crate::env::Kind::Axiom, unsafe_: false }, crate::modules::Exported::AsIs);
            let consume = elab.m.st.cnst(consume, &[]);
            let repeated_proof = *proof_terms.iter().nth(3).unwrap();
            let repeated_proof = elab.m.st.apps(consume, &[repeated_proof, repeated_proof]);
            let nat = elab.m.st.names.of("Nat");
            let zero = elab.m.st.names.of("Nat.zero");
            let succ = elab.m.st.names.of("Nat.succ");
            elab.m.add_const(crate::env::Const { name: nat, lparams: vec![], ty: type_, unsafe_: false,
                kind: crate::env::Kind::Induct { nparams: 0, nindices: 0, all: vec![nat], ctors: vec![zero, succ],
                    is_rec: true, reflexive: false, nnested: 0 } }, crate::modules::Exported::AsIs);
            let nat_type = elab.m.st.cnst(nat, &[]);
            elab.m.add_const(crate::env::Const { name: zero, lparams: vec![], ty: nat_type, unsafe_: false,
                kind: crate::env::Kind::Ctor { induct: nat, cidx: 0, nparams: 0, nfields: 0 } }, crate::modules::Exported::AsIs);
            let succ_type = elab.m.st.pi(crate::name::Name::ANON, crate::expr::BI::Default, nat_type, nat_type);
            elab.m.add_const(crate::env::Const { name: succ, lparams: vec![], ty: succ_type, unsafe_: false,
                kind: crate::env::Kind::Ctor { induct: nat, cidx: 1, nparams: 0, nfields: 1 } }, crate::modules::Exported::AsIs);
            layer.rt.with_test_elab(&mut elab, |rt| {

                let env = layer::env::environment(rt, crate::name::Name::ANON).unwrap().into_obj();
                let default_ctx: Fun<(), Obj<lean::MetaContext>> = f(rt, "Lean.Meta.instInhabitedContext");
                let mctx = rt.call_fn(default_ctx, ()).unwrap();
                let ms = meta_state(rt, &[]);
                let cctx = core_context(rt, 1000);
                let cs = core_state(rt, env);
                let ctx = MetaArgs { ctx: mctx.borrow(), state: ms.borrow(), core_ctx: cctx.borrow(), core_state: cs.borrow() };
                let name = Obj::<lean::Name>::of_str("a");
                let zero = Obj::<lean::Level>::zero_impl();
                let one = constructors::mk_level_succ(rt, zero.clone()).unwrap();
                let param = constructors::mk_level_param(name.clone());
                let mut levels = vec![zero, param, one];
                let atoms = levels.clone();
                for imax in [false, true] {
                    for a in &atoms {
                        for b in &atoms {
                            levels.push(constructors::mk_level_max(rt, imax, a.clone(), b.clone()).unwrap());
                        }
                    }
                }
                let handle = layer::handles::term(&mut rt.host, type_);
                let ExprView::Sort(sort) = handle.borrow().view(rt).unwrap() else { unreachable!("the hosted sort") };
                levels.push(sort.u(rt).unwrap().to_owned());
                let mut pool = vec![mk_bvar(rt, 0).unwrap(), mk_bvar(rt, 1).unwrap()];
                for u in levels { pool.push(constructors::mk_sort(rt, u).unwrap()); }
                for text in atom_names {
                    pool.push(constructors::mk_const(rt, Obj::<lean::Name>::of_str(&text), Obj::list_of(std::iter::empty())).unwrap());
                }
                let ty = pool[2].clone();
                for _ in 0..2 {
                    for e in pool.clone() {
                        let terms = [
                            mk_app(rt, e.clone(), ty.clone()).unwrap(),
                            mk_binding(rt, LAM, name.clone(), ty.clone(), e.clone(), 0).unwrap(),
                            mk_binding(rt, FORALL, name.clone(), ty.clone(), e.clone(), 0).unwrap(),
                            mk_let(rt, name.clone(), ty.clone(), ty.clone(), e.clone(), false).unwrap(),
                            mk_mdata(rt, Obj::list_of(std::iter::empty()), e.clone()).unwrap(),
                            mk_proj(rt, name.clone(), Obj::small(0), e).unwrap(),
                        ];
                        pool.extend(terms);
                    }
                }
                let equal_expr = |rt: &mut Rt<H<Native>>, x: E, y: E| eq(rt, x, y, false).unwrap();
                let equal_ctor = |_: &mut Rt<H<Native>>, x: Ref<Opt<lean::ConstructorVal>>, y: Ref<Opt<lean::ConstructorVal>>| {
                    x.get().map(Ref::addr) == y.get().map(Ref::addr)
                };
                let equal_app = |rt: &mut Rt<H<Native>>, x: Ref<Opt<CtorApp>>, y: Ref<Opt<CtorApp>>| {
                    match (x.get(), y.get()) {
                        (Some(x), Some(y)) => x.fst().same(y.fst()) && x.snd().len() == y.snd().len()
                            && x.snd().iter().zip(y.snd().iter()).all(|(a, b)| equal_expr(rt, a, b)),
                        (None, None) => true,
                        _ => false,
                    }
                };

                let is_prop: MetaFn<ExprArg, Bool> = f(rt, "Lean.Meta.isProp");
                let is_proof: MetaFn<ExprArg, Bool> = f(rt, "Lean.Meta.isProof");
                let proof: MetaFn<ExprArg, lean::ProofOrDecidableResult> = f(rt, &format!("{GRIND}.isProofOrDecidable"));
                let mut mark_terms = Vec::new();
                for e in proof_terms {
                    let e = layer::handles::term(&mut rt.host, e);
                    for pred in [is_prop, is_proof] {
                        compare_success(rt, pred, &[], (e.clone(),).meta(ctx), |_, x, y| x.get() == y.get());
                    }
                    compare_success(rt, proof, &[], (e.clone(),).meta(ctx), |rt, x, y| {
                        match (x.view(), y.view()) {
                            (ProofOrDecidableResultView::No, ProofOrDecidableResultView::No) => true,
                            (ProofOrDecidableResultView::Proof(x), ProofOrDecidableResultView::Proof(y)) => eq(rt, x.type_(), y.type_(), true).unwrap(),
                            (ProofOrDecidableResultView::Decidable(x), ProofOrDecidableResultView::Decidable(y)) => eq(rt, x.p(), y.p(), true).unwrap(),
                            _ => false,
                        }
                    });
                    mark_terms.push(e);
                }
                mark_terms.push(layer::handles::term(&mut rt.host, repeated_proof));
                for term in mark_terms.clone() {
                    mark_terms.push(mk_mdata(rt, Obj::list_of(std::iter::empty()), term).unwrap());
                }
                let mark: Fun<super::super::mark::MarkArgs<'static>, Io<lean::Expr>> = f(rt, &format!("{}.visit", super::super::mark::VISIT));
                for e in mark_terms {
                    let left = rt.new_ref(super::super::sharing::pointer_empty());
                    let right = rt.new_ref(super::super::sharing::pointer_empty());
                    let z = || Ref::scalar(0);
                    let (grind_state, sym_state) = (rt.new_ref(Obj::scalar(0)), rt.new_ref(Obj::scalar(0)));
                    let args = |cache| (e.clone(), cache, z(), z(), grind_state.borrow(), z(), sym_state.borrow(), ctx.ctx, ctx.state, ctx.core_ctx, ctx.core_state, Erased);
                    let expected = super::super::testing::lean(rt, mark, &[], args(left.borrow())).unwrap();
                    let actual = rt.call_fn(mark, args(right.borrow())).unwrap();
                    assert!(eq(rt, expected.borrow().ok().unwrap(), actual.borrow().ok().unwrap(), true).unwrap());
                    let (x, y) = (left.borrow().get(rt), right.borrow().get(rt));
                    assert!(x.size().eq(y.size()));
                    let cached = |map| super::super::sharing::pointer_find(map, e.borrow()).map(Ref::to_owned);
                    match (cached(x), cached(y)) {
                        (Some(x), Some(y)) => assert!(eq(rt, x.borrow(), y.borrow(), true).unwrap()),
                        (None, None) => {}
                        _ => panic!("different mark caches"),
                    }
                    let again = rt.call_fn(mark, args(right.borrow())).unwrap();
                    assert!(actual.borrow().ok().unwrap().same(again.borrow().ok().unwrap()));
                }

                let prop_quick: MetaFn<ExprArg, lean::LBool> = f(rt, "Lean.Meta.isPropQuick");
                let proof_quick: MetaFn<ExprArg, lean::LBool> = f(rt, "Lean.Meta.isProofQuick");
                let prop_app: MetaFn<(Obj, Obj<lean::Expr>, Obj<Nat>), lean::LBool> = f(rt, &format!("{INFER}.isPropQuickApp"));
                let proof_app: Arrow = f(rt, &format!("{INFER}.isProofQuickApp"));
                let arrow_prop: MetaFn<(Obj, Obj<lean::Expr>, Obj<Nat>), lean::LBool> = f(rt, &format!("{INFER}.isArrowProp"));
                let arrow_proof: MetaFn<(Obj, Obj<lean::Expr>, Ref<'static, Nat>), lean::LBool> = f(rt, &format!("{INFER}.isArrowProposition"));
                let grind_quick: MetaFn<ExprArg, lean::QuickResult> = f(rt, &format!("{GRIND}.isProofOrDecidableQuick"));
                let ids = [prop_quick.id(), proof_quick.id(), prop_app.id(), proof_app.id(), arrow_prop.id(), arrow_proof.id(), grind_quick.id()];
                let empty_subst = || Obj::ctor(0, [Obj::scalar(0), Obj::scalar(0)], 0);
                let arities = [Obj::small(0), Obj::small(1), Obj::small(2), Obj::small(3), Obj::small(usize::MAX >> 1), Obj::of_big(u64::MAX.into())];
                for e in &pool {
                    let lbool_eq = |_: &mut Rt<H<Native>>, x: Ref<lean::LBool>, y: Ref<lean::LBool>| x.same(y);
                    let deps = |id| ids.into_iter().filter(|g| *g != id).collect::<Vec<_>>();
                    for f in [prop_quick, proof_quick] {
                        compare_success(rt, f, &deps(f.id()), (e.clone(),).meta(ctx), lbool_eq);
                    }
                    compare_success(rt, grind_quick, &deps(grind_quick.id()), (e.clone(),).meta(ctx), |_, x, y| x.same(y));
                    for n in &arities {
                        for f in [prop_app, arrow_prop] {
                            compare_success(rt, f, &deps(f.id()), (empty_subst(), e.clone(), n.clone()).meta(ctx), lbool_eq);
                        }
                        compare_success(rt, proof_app, &deps(proof_app.id()), (e.clone(), n.clone()).meta(ctx), lbool_eq);
                        compare_success(rt, arrow_proof, &deps(arrow_proof.id()), (empty_subst(), e.clone(), n.borrow()).meta(ctx), lbool_eq);
                    }
                }

                let whnf: MetaFn<ExprArg, lean::Expr> = f(rt, "_private.Lean.Meta.WHNF.0.Lean.Meta.whnfCore.go");
                for e in &pool {
                    if !matches!(e.borrow().view(rt).unwrap(), ExprView::Const(_)) { continue; }
                    let app = mk_app(rt, e.clone(), ty.clone()).unwrap();
                    compare_success(rt, whnf, &[], (app,).meta(ctx), equal_expr);
                }
                let mut literals = Vec::new();
                let nat_lit: Fun<(Obj<Nat>,), Obj<lean::Expr>> = f(rt, "Lean.mkNatLit");
                for value in [Obj::small(0), Obj::small(1), Obj::small(19), Obj::of_big(u64::MAX.into())] {
                    literals.push(rt.call_fn(nat_lit, (value,)).unwrap());
                }
                let n = literals[0].clone();
                for text in ["Nat", "Nat.zero", "Nat.succ", "Nat.add", "outParam", "optParam", "semiOutParam", "autoParam", "OfNat.ofNat", "Neg.neg", "Other.OfNat.ofNat", "OfNat.other", "Int.ofNat", "ClassifierTest.c3", "ClassifierTest.c4", "ClassifierTest.c5", "ClassifierTest.c6"] {
                    let mut e = constructors::mk_const(rt, Obj::<lean::Name>::of_str(text), Obj::list_of(std::iter::empty())).unwrap();
                    literals.push(e.clone());
                    for arg in [&ty, &n, &ty] {
                        e = mk_app(rt, e, arg.clone()).unwrap();
                        literals.push(e.clone());
                    }
                }
                literals.push(constructors::mk_fvar(name.clone()));
                literals.push(constructors::mk_mvar(name));
                for e in literals.clone() {
                    literals.push(mk_mdata(rt, Obj::list_of(std::iter::empty()), e).unwrap());
                }
                let lit: MetaFn<ExprArg, lean::Expr> = f(rt, "Lean.Meta.litToCtor");
                let offset: MetaFn<ExprArg, Offset> = f(rt, "Lean.Meta.isOffset?");
                let core: MetaFn<(E<'static>,), Opt<lean::ConstructorVal>> = f(rt, "Lean.Meta.isConstructorAppCore?");
                let reduced: Fun<(E<'static>, Ref<'static, StRef<lean::CoreState>>, Erased), Io<Opt<lean::ConstructorVal>>> = f(rt, "Lean.Meta.isConstructorAppCore?._redArg");
                let app: MetaFn<ExprArg, Opt<CtorApp>> = f(rt, "Lean.Meta.constructorApp?");
                let app_prime: MetaFn<ExprArg, Opt<CtorApp>> = f(rt, "Lean.Meta.constructorApp'?");
                let ctor_prime: MetaFn<ExprArg, Opt<lean::ConstructorVal>> = f(rt, "Lean.Meta.isConstructorApp'?");
                for e in pool.iter().chain(&literals) {
                    compare_success(rt, lit, &[], (e.clone(),).meta(ctx), equal_expr);
                    compare(rt, offset, &[], (e.clone(),).meta(ctx), |rt, x, y| {
                        match (x.get(), y.get()) {
                            (Some(x), Some(y)) => x.snd().eq(y.snd()) && equal_expr(rt, x.fst(), y.fst()),
                            (None, None) => true,
                            _ => false,
                        }
                    });
                    compare(rt, core, &[], (e.borrow(),).meta(ctx), equal_ctor);
                    compare(rt, reduced, &[], (e.borrow(), ctx.core_state, Erased), equal_ctor);
                    compare(rt, app, &[], (e.clone(),).meta(ctx), equal_app);
                    compare(rt, app_prime, &[], (e.clone(),).meta(ctx), equal_app);
                    compare(rt, ctor_prime, &[], (e.clone(),).meta(ctx), equal_ctor);
                }
            });
        }).unwrap().join().unwrap();
    }
}
