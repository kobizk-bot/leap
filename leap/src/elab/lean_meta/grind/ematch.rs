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

/// Result of matching a single argument: either a direct `Option<Obj<Choice>>` without allocating an `IoResult`,
/// or a Lean-returned `Obj<ResultChoice>` (e.g. an error or fallback result).
enum MatchOut {
    Ok(Option<Obj<Choice>>),
    Raw(Obj<ResultChoice>),
}

fn some_choice(c: Obj<Choice>) -> Obj<ResultChoice> {
    Obj::<IoResult<Opt<Choice>>>::ok(Obj::<Opt<Choice>>::some(c))
}

fn into_result(out: MatchOut) -> Obj<ResultChoice> {
    match out {
        MatchOut::Ok(Some(c)) => some_choice(c),
        MatchOut::Ok(None) => Obj::<IoResult<Opt<Choice>>>::ok(Obj::none()),
        MatchOut::Raw(raw) => raw,
    }
}

fn constraint_in_place(
    c: Obj<Choice>,
    gen_info: Option<Ref<Any>>,
    p: Ref<lean::Expr>,
    k: Option<Ref<Nat>>,
    e: Ref<lean::Expr>,
) -> Obj<Choice> {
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
    let mut choice = c.into_mut();
    choice.update_cnstrs(|prior| Obj::<List<lean::GrindEMatchCnstr>>::cons(cnstr, prior));
    choice.into_obj()
}

/// Resolve and cache the closed `EMatch.unassigned` marker expression so `assign?` can test pointer equality
/// (`isSameExpr v unassigned`) directly in Rust without invoking Lean IR.
fn ematch_unassigned<C: Core>(rt: &mut Rt<H<C>>) -> R<Option<Obj<lean::Expr>>> {
    if let Some(u) = &rt.host.ematch_unassigned {
        return Ok(Some(u.clone()));
    }
    let Some(id) = rt.find_str("_private.Lean.Meta.Tactic.Grind.EMatch.0.Lean.Meta.Grind.EMatch.unassigned") else {
        return Ok(None);
    };
    if matches!(rt.fns[id as usize].kind, lean_rt::interp::Kind::Missing) {
        return Ok(None);
    }
    let u: Obj<lean::Expr> = rt.call_objs(id, Vec::new())?.downcast().map_err(lean_rt::interp::Trap)?;
    rt.host.ematch_unassigned = Some(u.clone());
    Ok(Some(u))
}

/// Native `Lean.Meta.Grind.EMatch.assign?`: updates `c.assignment[bidx]` in-place when unassigned, or checks
/// `Grind.isEqv` via `nodes::equal_roots` directly on `goal.to_goal_state().enode_map()`.
fn assign_native<C: Core>(
    rt: &mut Rt<H<C>>,
    c: Obj<Choice>,
    idx: Ref<Nat>,
    e: Ref<lean::Expr>,
    context: GoalArgs<'_>,
) -> R<MatchOut> {
    let Some(bidx) = idx.to_machine::<usize>() else {
        return Ok(MatchOut::Raw(goal_call!(rt, calls::ematch_assign, context, c, idx, e.to_owned())?));
    };
    let Some(unassigned) = ematch_unassigned(rt)? else {
        return Ok(MatchOut::Raw(goal_call!(rt, calls::ematch_assign, context, c, idx, e.to_owned())?));
    };
    let action = {
        let assign = c.borrow().assignment();
        let Some(v) = assign.get(bidx) else {
            return Ok(MatchOut::Raw(goal_call!(rt, calls::ematch_assign, context, c, idx, e.to_owned())?));
        };
        if v.same(unassigned.borrow()) {
            0u8
        } else if v.same(e) {
            1u8
        } else {
            let map = context.goal.get(rt).to_goal_state().enode_map();
            if nodes::equal_roots(map, v, e) { 1u8 } else { 2u8 }
        }
    };
    match action {
        0 => {
            let mut cm = c.into_mut();
            cm.update_assignment(|mut arr| {
                arr.put(bidx, e.to_owned());
                arr
            });
            Ok(MatchOut::Ok(Some(cm.into_obj())))
        }
        1 => Ok(MatchOut::Ok(Some(c))),
        _ => Ok(MatchOut::Ok(None)),
    }
}

/// Native `Lean.Meta.Grind.groundPattern?`: `Expr.annotation? `grind.ground_pat e`.
fn ground_pattern_native<'a, C: Core>(rt: &mut Rt<H<C>>, p: Ref<'a, lean::Expr>) -> R<Option<Ref<'a, lean::Expr>>> {
    let ExprView::Mdata(v) = p.view(rt)? else { return Ok(None) };
    let data = v.data(rt)?;
    let Some((pair, tail)) = data.uncons() else { return Ok(None) };
    if !tail.is_scalar() {
        return Ok(None);
    }
    let lean_rt::views::NameView::Str(leaf) = pair.fst().view() else { return Ok(None) };
    if leaf.str().bytes() != b"ground_pat" {
        return Ok(None);
    }
    let lean_rt::views::NameView::Str(pre) = leaf.pre().view() else { return Ok(None) };
    if !pre.pre().is_scalar() || pre.str().bytes() != b"grind" {
        return Ok(None);
    }
    let lean_rt::views::DataValueView::OfBool(b) = pair.snd().view() else { return Ok(None) };
    if !b.v() {
        return Ok(None);
    }
    Ok(Some(v.expr(rt)?))
}

fn match_ground<C: Core>(
    rt: &mut Rt<H<C>>,
    c: Obj<Choice>,
    p: Ref<lean::Expr>,
    e: Ref<lean::Expr>,
    gen_info: Option<Ref<Any>>,
    context: GoalArgs<'_>,
) -> R<MatchOut> {
    // `matchGroundPattern`: when `!p.hasLevelMVar`, `isEqv p e` short-circuits `<||> isDefEq`.
    let has_lmvar = (super::super::handles::expr_flags(rt, p.erase())? >> 42) & 1 != 0;
    let matched_fast = !has_lmvar && {
        let map = context.goal.get(rt).to_goal_state().enode_map();
        nodes::equal_roots(map, p, e)
    };
    if !matched_fast {
        let out = goal_call!(rt, calls::ematch_match_ground_pattern, context, p.to_owned(), e.to_owned())?;
        let Some(matched) = out.borrow().ok() else {
            return Ok(MatchOut::Raw(out.rethrow()));
        };
        if matched.obj_tag() == 0 {
            return Ok(MatchOut::Ok(None));
        }
    }
    match gen_info {
        None => Ok(MatchOut::Ok(Some(c))),
        Some(info) => Ok(MatchOut::Raw(goal_call!(rt, calls::gen_pattern_assign, context, info, c, e.to_owned())?)),
    }
}

/// `isPatternDontCare e`: `e == Expr.const (Name.mkSimple "[grind_dontcare]") []`.
fn is_pattern_dont_care_native<C: Core>(rt: &mut Rt<H<C>>, p: Ref<'_, lean::Expr>) -> R<bool> {
    let er = p.erase();
    if !er.is_external() && er.obj_tag() != 4 {
        return Ok(false);
    }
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

/// Extract `(inner, k)` from a confirmed `AppPattern::Offset` (`Lean.Grind.offset inner (.lit (.natVal k))`).
fn offset_pattern_parts<'a, C: Core>(rt: &mut Rt<H<C>>, p: Ref<'a, lean::Expr>) -> R<Option<(Ref<'a, lean::Expr>, Ref<'a, Nat>)>> {
    let ExprView::App(a2) = p.view(rt)? else { return Ok(None) };
    let k_expr = a2.arg(rt)?;
    let ExprView::Lit(lit) = k_expr.view(rt)? else { return Ok(None) };
    let lean_rt::views::LiteralView::NatVal(k) = lit.field0(rt)?.view() else { return Ok(None) };
    let ExprView::App(a1) = a2.fn_(rt)?.view(rt)? else { return Ok(None) };
    Ok(Some((a1.arg(rt)?, k.val())))
}

/// `Grind.Context.ematchDiag`: 12 object fields followed by 5 Bool scalar fields (`anchors`, `cheapCases`,
/// `reportMVarIssue`, `debug`, `ematchDiag`). Falls back to `true` if layout ever differs.
#[inline(always)]
fn ematch_diag_enabled(grind_ctx: Ref<'_>) -> bool {
    grind_ctx.num_objs() != 12 || grind_ctx.scalar_field::<u8>(12, 4) != 0
}

fn after_source<C: Core>(
    rt: &mut Rt<H<C>>,
    c: Obj<Choice>,
    fallback_choice: Option<&Obj<Choice>>,
    p: Ref<lean::Expr>,
    e: Ref<lean::Expr>,
    context: GoalArgs<'_>,
) -> R<MatchOut> {
    match p.view(rt)? {
        ExprView::Bvar(v) => {
            let idx = v.de_bruijn_index(rt)?;
            assign_native(rt, c, idx, e, context)
        }
        ExprView::Mdata(_) => {
            if let Some(inner) = ground_pattern_native(rt, p)? {
                return match_ground(rt, c, inner, e, None, context);
            }
            Ok(MatchOut::Ok(Some(constraint_in_place(c, None, p, None, e))))
        }
        ExprView::App(_) => match classify_app_pattern(rt, p)? {
            AppPattern::None => Ok(MatchOut::Ok(Some(constraint_in_place(c, None, p, None, e)))),
            AppPattern::Offset => {
                if let Some((inner, k)) = offset_pattern_parts(rt, p)? {
                    let invalid = matches!(classify_app_pattern(rt, inner)?, AppPattern::Offset)
                        && offset_pattern_parts(rt, inner)?.is_some();
                    if invalid || is_pattern_dont_care_native(rt, inner)? {
                        let orig_c = fallback_choice.cloned().unwrap_or(c);
                        return Ok(MatchOut::Raw(rt.fallback_fn(goal_args(orig_c, p.to_owned(), e.to_owned(), context))?));
                    }
                    return Ok(MatchOut::Ok(Some(constraint_in_place(c, None, inner, Some(k), e))));
                }
                Ok(MatchOut::Ok(Some(constraint_in_place(c, None, p, None, e))))
            }
            AppPattern::Gen => {
                let generated = calls::is_gen_pattern(rt, p)?;
                if let Some(pair) = generated.borrow().get() {
                    let (info, inner_p) = (pair.fst(), pair.snd());
                    match inner_p.view(rt)? {
                        ExprView::Bvar(v) => {
                            let idx = v.de_bruijn_index(rt)?;
                            let choice = match assign_native(rt, c, idx, e, context)? {
                                MatchOut::Ok(Some(ch)) => ch,
                                MatchOut::Ok(None) => return Ok(MatchOut::Ok(None)),
                                MatchOut::Raw(raw) => match raw.borrow().ok() {
                                    Some(opt) => match opt.get() {
                                        Some(ch) => ch.to_owned(),
                                        None => return Ok(MatchOut::Ok(None)),
                                    },
                                    None => return Ok(MatchOut::Raw(raw)),
                                },
                            };
                            return Ok(MatchOut::Raw(goal_call!(rt, calls::gen_pattern_assign, context, info, choice, e.to_owned())?));
                        }
                        ExprView::Mdata(_) => {
                            if let Some(inner) = ground_pattern_native(rt, inner_p)? {
                                return match_ground(rt, c, inner, e, Some(info), context);
                            }
                            return Ok(MatchOut::Ok(Some(constraint_in_place(c, Some(info), inner_p, None, e))));
                        }
                        ExprView::App(_) if matches!(classify_app_pattern(rt, inner_p)?, AppPattern::Offset) => {
                            if let Some((off_inner, k)) = offset_pattern_parts(rt, inner_p)? {
                                return Ok(MatchOut::Ok(Some(constraint_in_place(c, Some(info), off_inner, Some(k), e))));
                            }
                            return Ok(MatchOut::Ok(Some(constraint_in_place(c, Some(info), inner_p, None, e))));
                        }
                        _ => return Ok(MatchOut::Ok(Some(constraint_in_place(c, Some(info), inner_p, None, e)))),
                    }
                }
                Ok(MatchOut::Ok(Some(constraint_in_place(c, None, p, None, e))))
            }
        },
        _ => Ok(MatchOut::Ok(Some(constraint_in_place(c, None, p, None, e)))),
    }
}

lean_rt::prim! {
    fn match_arg[C: Core](rt: H<C>) for lean_rt::overrides::TacticGrindEMatchGrindEMatchMatchArg => (c, p, e, goal, methods, grind_ctx, grind_state, sym_ctx, sym_state, ctx, state, core_ctx, core_state, _w) -> Obj<ResultChoice> {
        let out = match_arg_opt(rt, c, p.borrow(), e.borrow(), GoalArgs { goal, methods, grind_ctx, grind_state, sym_ctx, sym_state, meta: MetaArgs { ctx, state, core_ctx, core_state } })?;
        Ok(into_result(out))
    }
}

fn match_arg_opt<C: Core>(
    rt: &mut Rt<H<C>>,
    c: Obj<Choice>,
    p: Ref<lean::Expr>,
    e: Ref<lean::Expr>,
    context: GoalArgs<'_>,
) -> R<MatchOut> {
    if is_pattern_dont_care_native(rt, p)? {
        return Ok(MatchOut::Ok(Some(c)));
    }
    if ematch_diag_enabled(context.grind_ctx) {
        let saved = goal_call!(rt, calls::ematch_save_source, context, c.clone(), e)?;
        let Some(choice) = saved.borrow().ok() else {
            return Ok(MatchOut::Raw(saved.rethrow()));
        };
        let choice_owned = choice.to_owned();
        drop(saved);
        return after_source(rt, choice_owned, Some(&c), p, e, context);
    }
    after_source(rt, c, None, p, e, context)
}

lean_rt::prim! {
    fn match_args[C: Core](rt: H<C>) for lean_rt::overrides::TacticGrindEMatchGrindEMatchMatchArgs => (c, p, e, goal, methods, grind_ctx, grind_state, sym_ctx, sym_state, ctx, state, core_ctx, core_state, _w) -> Obj<ResultChoice> {
        match_args_in(rt, c, p, e, GoalArgs { goal, methods, grind_ctx, grind_state, sym_ctx, sym_state, meta: MetaArgs { ctx, state, core_ctx, core_state } })
    }
}

/// Lean matches the last argument first, carrying each choice to the next argument in place without
/// allocating intermediate `IoResult`/`Option` wrappers.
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
        let pattern_arg = pa.arg(rt)?;
        let term_arg = ea.arg(rt)?;
        choice = match match_arg_opt(rt, choice, pattern_arg, term_arg, context)? {
            MatchOut::Ok(Some(next)) => next,
            MatchOut::Ok(None) => return Ok(Obj::<IoResult<Opt<Choice>>>::ok(Obj::none())),
            MatchOut::Raw(out) => {
                let Some(next) = out.borrow().ok().and_then(|opt| opt.get()) else {
                    return Ok(out);
                };
                next.to_owned()
            }
        };
        pattern = pa.fn_(rt)?;
        term = ea.fn_(rt)?;
    }
    Ok(some_choice(choice))
}

pub(super) fn register<C: Core>(rt: &mut Rt<H<C>>) {
    rt.over_sig(match_arg::<C>());
    rt.over_sig(match_args::<C>());
}
