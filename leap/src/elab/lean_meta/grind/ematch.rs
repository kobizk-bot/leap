//! Lean core E-matching argument dispatch.
#![forbid(unsafe_code)]
use super::*;
use super::super::metam::MetaArgs;
use lean_rt::calls;
use lean_rt::typed::Args;
use lean_rt::view::StRef;
use lean_rt::view::{Nat, Opt};

/// The borrowed `GoalM` contexts and states after an E-matching function's own arguments: the goal's state, Grind's
/// methods, context and state, `Sym`'s context and state, and the Meta and Core contexts and states.
#[derive(Clone, Copy)]
struct GoalArgs<'a> {
    goal: Ref<'a, StRef<lean::GrindGoal>>,
    methods: Ref<'a>,
    grind_ctx: Ref<'a>,
    grind_state: Ref<'a, StRef<Any>>,
    sym_ctx: Ref<'a>,
    sym_state: Ref<'a, StRef<Any>>,
    meta: MetaArgs<'a>,
}

/// The call stub `f` of a `GoalM` function on its own arguments, then the contexts and states of `c` and the world.
macro_rules! goal_call {
    ($rt:expr, $f:path, $c:expr $(, $a:expr)*) => {{
        let c: GoalArgs<'_> = $c;
        $f($rt, $($a,)* c.goal, c.methods, c.grind_ctx, c.grind_state, c.sym_ctx, c.sym_state,
            c.meta.ctx, c.meta.state, c.meta.core_ctx, c.meta.core_state, Erased)
    }};
}

/// The arguments `(a, b, c)` of the E-matching function a primitive replaces, with the contexts and states of `c`,
/// as Lean's code passes them.
fn goal_args<'a>(a: Obj<Choice>, b: Obj<lean::Expr>, e: Obj<lean::Expr>, c: GoalArgs<'a>) -> impl Args + 'a {
    (a, b, e, c.goal, c.methods, c.grind_ctx, c.grind_state, c.sym_ctx, c.sym_state,
        c.meta.ctx, c.meta.state, c.meta.core_ctx, c.meta.core_state, Erased)
}

type Choice = lean::GrindEMatchChoice;
type ResultChoice = IoResult<Opt<Choice>>;

fn some_choice(c: Obj<Choice>) -> Obj<ResultChoice> {
    Obj::<IoResult<Opt<Choice>>>::ok(Obj::<Opt<Choice>>::some(c))
}

fn constraint(
    c: Ref<Choice>,
    gen_info: Option<Ref<Any>>,
    p: Ref<lean::Expr>,
    k: Option<Ref<Nat>>,
    e: Ref<lean::Expr>,
) -> Obj<ResultChoice> {
    let gen_info = match gen_info {
        Some(info) => Obj::<Opt<Any>>::some(info.to_owned()),
        None => Obj::none(),
    };
    let cnstr = match k {
        Some(k) => Obj::<lean::GrindEMatchCnstr>::offset(
            gen_info,
            p.to_owned(),
            k.to_owned(),
            e.to_owned(),
        ),
        None => Obj::<lean::GrindEMatchCnstr>::match_(gen_info, p.to_owned(), e.to_owned()),
    };
    let mut choice = c.copy_ctor().into_mut();
    let prior = choice.get().cnstrs().to_owned();
    choice.set_cnstrs(Obj::<List<lean::GrindEMatchCnstr>>::cons(cnstr, prior));
    some_choice(choice.into_obj())
}

fn match_ground<C: Core>(
    rt: &mut Rt<H<C>>,
    c: Ref<Choice>,
    p: Ref<lean::Expr>,
    e: Ref<lean::Expr>,
    gen_info: Option<Ref<Any>>,
    context: GoalArgs<'_>,
) -> R<Obj<ResultChoice>> {
    let out = goal_call!(rt, calls::ematch_match_ground_pattern, context, p.to_owned(), e.to_owned())?;
    let Some(matched) = out.borrow().ok() else {
        return Ok(out.rethrow());
    };
    if matched.obj_tag() == 0 {
        return Ok(Obj::<IoResult<Opt<Choice>>>::ok(Obj::none()));
    }
    match gen_info {
        None => Ok(some_choice(c.to_owned())),
        Some(info) => goal_call!(rt, calls::gen_pattern_assign, context, info, c.to_owned(), e.to_owned()),
    }
}

/// `isPatternDontCare e`: `e == Expr.const (Name.mkSimple "[grind_dontcare]") []`.
fn is_pattern_dont_care_native<C: Core>(rt: &mut Rt<H<C>>, p: Ref<'_, lean::Expr>) -> R<bool> {
    let ExprView::Const(v) = p.view(rt)? else { return Ok(false) };
    if !v.us(rt)?.is_scalar() {
        return Ok(false);
    }
    let lean_rt::views::NameView::Str(s) = v.decl_name(rt)?.view() else { return Ok(false) };
    Ok(s.pre().is_scalar() && s.str().bytes() == b"[grind_dontcare]")
}

/// Whether `name` is `Lean.Grind.<leaf>`.
fn is_lean_grind_name(name: Ref<'_, lean::Name>, leaf: &[u8]) -> bool {
    use lean_rt::views::NameView;
    let NameView::Str(l) = name.view() else { return false };
    if l.str().bytes() != leaf { return false; }
    let NameView::Str(g) = l.pre().view() else { return false };
    if g.str().bytes() != b"Grind" { return false };
    let NameView::Str(ln) = g.pre().view() else { return false };
    ln.pre().is_scalar() && ln.str().bytes() == b"Lean"
}

enum AppPattern {
    None,
    Offset,
    Gen,
}

/// Classify whether an `Expr.app` pattern can be `Lean.Grind.offset` (arity 2) or `Lean.Grind.gen[HEq]Pattern` (arity 4/5)
/// without calling into Lean IR on ordinary application patterns.
fn classify_app_pattern<C: Core>(rt: &mut Rt<H<C>>, mut p: Ref<'_, lean::Expr>) -> R<AppPattern> {
    let mut arity = 0usize;
    while let ExprView::App(a) = p.view(rt)? {
        p = a.fn_(rt)?;
        arity += 1;
        if arity > 5 {
            return Ok(AppPattern::None);
        }
    }
    let ExprView::Const(c) = p.view(rt)? else { return Ok(AppPattern::None) };
    let name = c.decl_name(rt)?;
    if arity == 2 && is_lean_grind_name(name, b"offset") {
        return Ok(AppPattern::Offset);
    }
    if (arity == 4 && is_lean_grind_name(name, b"genPattern"))
        || (arity == 5 && is_lean_grind_name(name, b"genHEqPattern"))
    {
        return Ok(AppPattern::Gen);
    }
    Ok(AppPattern::None)
}

/// `Grind.Context.ematchDiag`: 12 object fields followed by 5 Bool scalar fields (`anchors`, `cheapCases`,
/// `reportMVarIssue`, `debug`, `ematchDiag`). Falls back to `true` if layout ever differs.
#[inline(always)]
fn ematch_diag_enabled(grind_ctx: Ref<'_>) -> bool {
    grind_ctx.num_objs() != 12 || grind_ctx.scalar_field::<u8>(12, 4) != 0
}

fn after_source<C: Core>(
    rt: &mut Rt<H<C>>,
    c: Ref<Choice>,
    original: (&Obj<Choice>, &Obj<lean::Expr>, &Obj<lean::Expr>),
    p: Ref<lean::Expr>,
    e: Ref<lean::Expr>,
    context: GoalArgs<'_>,
) -> R<Obj<ResultChoice>> {
    match p.view(rt)? {
        ExprView::Bvar(v) => {
            let idx = v.de_bruijn_index(rt)?;
            return goal_call!(rt, calls::ematch_assign, context, c.to_owned(), idx, e.to_owned());
        }
        ExprView::Mdata(_) => {
            let ground = calls::ground_pattern(rt, p)?;
            if let Some(inner) = ground.borrow().get() {
                return match_ground(rt, c, inner, e, None, context);
            }
            return Ok(constraint(c, None, p, None, e));
        }
        ExprView::App(_) => match classify_app_pattern(rt, p)? {
            AppPattern::None => return Ok(constraint(c, None, p, None, e)),
            AppPattern::Offset => {
                let offset = calls::is_offset_pattern(rt, p)?;
                if let Some(pair) = offset.borrow().get() {
                    let (inner, k) = (pair.fst(), pair.snd());
                    let invalid = matches!(classify_app_pattern(rt, inner)?, AppPattern::Offset)
                        && calls::is_offset_pattern(rt, inner)?.borrow().get().is_some();
                    if invalid || is_pattern_dont_care_native(rt, inner)? {
                        return rt.fallback_fn(goal_args(original.0.clone(), original.1.clone(), original.2.clone(), context));
                    }
                    return Ok(constraint(c, None, inner, Some(k), e));
                }
                return Ok(constraint(c, None, p, None, e));
            }
            AppPattern::Gen => {
                let generated = calls::is_gen_pattern(rt, p)?;
                if let Some(pair) = generated.borrow().get() {
                    let (info, p) = (pair.fst(), pair.snd());
                    match p.view(rt)? {
                        ExprView::Bvar(v) => {
                            let idx = v.de_bruijn_index(rt)?;
                            let assigned = goal_call!(rt, calls::ematch_assign, context, c.to_owned(), idx, e.to_owned())?;
                            let Some(choice) = assigned.borrow().ok().and_then(|opt| opt.get()) else {
                                return Ok(assigned);
                            };
                            return goal_call!(rt, calls::gen_pattern_assign, context, info, choice.to_owned(), e.to_owned());
                        }
                        ExprView::Mdata(_) => {
                            let ground = calls::ground_pattern(rt, p)?;
                            if let Some(inner) = ground.borrow().get() {
                                return match_ground(rt, c, inner, e, Some(info), context);
                            }
                            return Ok(constraint(c, Some(info), p, None, e));
                        }
                        ExprView::App(_) if matches!(classify_app_pattern(rt, p)?, AppPattern::Offset) => {
                            let offset = calls::is_offset_pattern(rt, p)?;
                            if let Some(pair) = offset.borrow().get() {
                                return Ok(constraint(c, Some(info), pair.fst(), Some(pair.snd()), e));
                            }
                            return Ok(constraint(c, Some(info), p, None, e));
                        }
                        _ => return Ok(constraint(c, Some(info), p, None, e)),
                    }
                }
                return Ok(constraint(c, None, p, None, e));
            }
        },
        _ => return Ok(constraint(c, None, p, None, e)),
    }
}

lean_rt::prim! {
    fn match_arg[C: Core](rt: H<C>) for lean_rt::overrides::TacticGrindEMatchGrindEMatchMatchArg => (c, p, e, goal, methods, grind_ctx, grind_state, sym_ctx, sym_state, ctx, state, core_ctx, core_state, _w) -> Obj<ResultChoice> {
        match_arg_in(rt, c, p, e, GoalArgs { goal, methods, grind_ctx, grind_state, sym_ctx, sym_state, meta: MetaArgs { ctx, state, core_ctx, core_state } })
    }
}

fn match_arg_in<C: Core>(
    rt: &mut Rt<H<C>>,
    c: Obj<Choice>,
    p: Obj<lean::Expr>,
    e: Obj<lean::Expr>,
    context: GoalArgs<'_>,
) -> R<Obj<ResultChoice>> {
    if is_pattern_dont_care_native(rt, p.borrow())? {
        return Ok(some_choice(c));
    }
    if ematch_diag_enabled(context.grind_ctx) {
        let saved = goal_call!(rt, calls::ematch_save_source, context, c.clone(), e.borrow())?;
        let Some(choice) = saved.borrow().ok() else {
            return Ok(saved.rethrow());
        };
        return after_source(rt, choice, (&c, &p, &e), p.borrow(), e.borrow(), context);
    }
    after_source(rt, c.borrow(), (&c, &p, &e), p.borrow(), e.borrow(), context)
}

lean_rt::prim! {
    fn match_args[C: Core](rt: H<C>) for lean_rt::overrides::TacticGrindEMatchGrindEMatchMatchArgs => (c, p, e, goal, methods, grind_ctx, grind_state, sym_ctx, sym_state, ctx, state, core_ctx, core_state, _w) -> Obj<ResultChoice> {
        match_args_in(rt, c, p, e, GoalArgs { goal, methods, grind_ctx, grind_state, sym_ctx, sym_state, meta: MetaArgs { ctx, state, core_ctx, core_state } })
    }
}

/// Lean matches the last argument first, carrying each choice to the next argument.
fn match_args_in<C: Core>(
    rt: &mut Rt<H<C>>,
    mut choice: Obj<Choice>,
    p: Obj<lean::Expr>,
    e: Obj<lean::Expr>,
    context: GoalArgs<'_>,
) -> R<Obj<ResultChoice>> {
    let (mut pattern, mut term) = (p.borrow(), e.borrow());
    while let ExprView::App(pa) = pattern.view(rt)? {
        let ExprView::App(ea) = term.view(rt)? else {
            // Lean's app projections supply the diagnostic for a malformed application spine.
            return rt.fallback_fn(goal_args(choice, pattern.to_owned(), term.to_owned(), context));
        };
        let pattern_arg = pa.arg(rt)?.to_owned();
        let term_arg = ea.arg(rt)?.to_owned();
        let out = match_arg_in(rt, choice, pattern_arg, term_arg, context)?;
        let Some(next) = out.borrow().ok().and_then(|opt| opt.get()) else {
            return Ok(out);
        };
        choice = next.to_owned();
        pattern = pa.fn_(rt)?;
        term = ea.fn_(rt)?;
    }
    Ok(some_choice(choice))
}

pub(super) fn register<C: Core>(rt: &mut Rt<H<C>>) {
    rt.over_sig(match_arg::<C>());
    rt.over_sig(match_args::<C>());
}
