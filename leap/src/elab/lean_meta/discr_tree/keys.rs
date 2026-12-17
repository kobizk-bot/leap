//! Discrimination-tree key construction after Lean's root-sensitive reduction.
#![forbid(unsafe_code)]
use super::super::metam::{MetaArgs, meta_call};
use lean_rt::calls;
use super::*;
use lean_rt::view::{Array, IoResult};

type KeyResult = Prod<lean::DiscrKey, Array<lean::Expr>>;

fn result(key: Obj<lean::DiscrKey>, args: Vec<Ref<'_, lean::Expr>>) -> Obj<IoResult<KeyResult>> {
    Obj::<IoResult<KeyResult>>::ok(Obj::pair(key, Obj::array_of(args.into_iter().map(Ref::to_owned))))
}

fn stuck<C: Core>(rt: &mut Rt<H<C>>) -> R<Obj<IoResult<KeyResult>>> {
    Ok(Obj::<IoResult<KeyResult>>::error(calls::mk_stuck_exception(rt, Obj::scalar(0))?))
}

lean_rt::prim! {
    /// `getKeyArgs (e) (isMatch) (root)` in `MetaM`.
    pub(super) fn key_args[C: Core](rt: H<C>) for lean_rt::overrides::DiscrTreeGetKeyArgs => (e, is_match, root, ctx, state, core_ctx, core_state, _w) -> Obj<IoResult<KeyResult>> {
        key_args_in(rt, e, is_match, root, MetaArgs { ctx, state, core_ctx, core_state })
    }
}

pub(super) fn key_args_in<C: Core>(
    rt: &mut Rt<H<C>>,
    e: Obj<lean::Expr>,
    is_match: bool,
    root: bool,
    m: MetaArgs<'_>,
) -> R<Obj<IoResult<KeyResult>>> {
    let reduced = meta_call!(rt, calls::reduce_dt, m, e, root)?;
    let Some(e) = reduced.borrow().ok() else {
        return Ok(reduced.rethrow());
    };
    if !root {
        let literal = calls::discr_to_nat_lit(rt, e.to_owned())?;
        if let Some(lit) = literal.borrow().get() {
            return Ok(result(Obj::<lean::DiscrKey>::lit(lit.to_owned()), Vec::new()));
        }
    }
    let mut head = e;
    let mut args = Vec::new();
    while let ExprView::App(app) = head.view(rt)? {
        args.push(app.arg(rt)?);
        head = app.fn_(rt)?;
    }
    let key = match head.view(rt)? {
        ExprView::Lit(lit) => Obj::<lean::DiscrKey>::lit(lit.field0(rt)?.to_owned()),
        ExprView::Const(constant) => {
            let name = constant.decl_name(rt)?;
            if m.ctx.keyed_config().config().is_def_eq_stuck_ex()
                && (super::super::handles::expr_flags(rt, e.erase())? >> 41) & 1 != 0
            {
                let env = m.core_state.get(rt).env().to_owned();
                if calls::get_reducibility_status_core(rt, env.clone(), name.to_owned())? == 0 {
                    return stuck(rt);
                }
                let info = calls::is_matcher_app_core(rt, env.clone(), e)?;
                if let Some(info) = info.borrow().get() {
                    let start = info
                        .num_params()
                        .small()
                        .and_then(|n| n.checked_add(1))
                        .unwrap_or(usize::MAX);
                    let end = info
                        .num_discrs()
                        .small()
                        .and_then(|n| start.checked_add(n))
                        .unwrap_or(usize::MAX);
                    let len = args.len();
                    for i in start.min(len)..end.min(len) {
                        let arg = args[len - 1 - i];
                        if (super::super::handles::expr_flags(rt, arg.erase())? >> 41) & 1
                            != 0
                        {
                            return stuck(rt);
                        }
                    }
                } else {
                    if calls::is_rec_core(rt, env.clone(), name.to_owned())? {
                        return stuck(rt);
                    }
                }
            }
            Obj::<lean::DiscrKey>::const_(name.to_owned(), Obj::small(args.len()))
        }
        ExprView::Fvar(v) => Obj::<lean::DiscrKey>::fvar(v.fvar_id(rt)?.to_owned(), Obj::small(args.len())),
        ExprView::Mvar(v) => {
            if is_match {
                return Ok(result(Obj::<lean::DiscrKey>::other(), Vec::new()));
            }
            if m.ctx.keyed_config().config().is_def_eq_stuck_ex() {
                return Ok(result(Obj::<lean::DiscrKey>::star(), Vec::new()));
            }
            let mvar_id = v.mvar_id(rt)?.to_owned();
            let answer = meta_call!(rt, calls::is_read_only_or_synthetic_opaque, m, mvar_id)?;
            let Some(value) = answer.borrow().ok() else {
                return Ok(answer.rethrow());
            };
            return Ok(result(
                if value.obj_tag() != 0 {
                    Obj::<lean::DiscrKey>::other()
                } else {
                    Obj::<lean::DiscrKey>::star()
                },
                Vec::new(),
            ));
        }
        ExprView::Proj(proj) => {
            args.insert(0, proj.struct_(rt)?);
            Obj::<lean::DiscrKey>::proj(
                proj.type_name(rt)?.to_owned(),
                proj.idx(rt)?.to_owned(),
                Obj::small(args.len() - 1),
            )
        }
        ExprView::ForallE(binder) => {
            return Ok(result(
                Obj::<lean::DiscrKey>::arrow(),
                vec![binder.binder_type(rt)?],
            ));
        }
        _ => return Ok(result(Obj::<lean::DiscrKey>::other(), Vec::new())),
    };
    Ok(result(key, args))
}
