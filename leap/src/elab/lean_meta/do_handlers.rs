//! Run source-defined do element handlers with the enclosing term elaborator's state.
#![forbid(unsafe_code)]
use crate::elab::lean_meta::lend::Lend as _;
use super::{Elab, InternalException, Meta, MetaHost, StructuredMessage, boundary, env, frame, handles, register_pending, syntax};
use crate::core::Core;
use crate::elab::do_elab::{CodeLiveness, ContInfo, ControlInfo, DoAction, DoCont, DoCtx, DoK, MonadInfo, MutVar, ReturnCont};
use crate::level::Level;
use crate::name::Name;
use std::rc::Rc;
use crate::expr::Expr;
use crate::meta::{Ex, R};
use crate::syntax::Syntax;
use lean_rt::interp::{R as RuntimeResult, Rt, Trap};
use lean_rt::obj::*;
use lean_rt::calls;
use lean_rt::typed::Erased;
use lean_rt::view::{IoResult, Nat, Opt};
use lean_rt::views::{FrameOut, FrameSpec};

/// What a Lean frame entry gives: its `Out` of a value of `T`, or the `IO` error building the frame threw.
type FrameResult<T> = RuntimeResult<Obj<IoResult<FrameOut<T>>>>;

impl<C: Core> Elab<C> {
    pub(in crate::elab) fn lean_legacy_do(&mut self, stx: &Syntax, expected: Option<Expr>) -> R<Expr> {
        self.run_lean_frame(stx, expected.as_slice(), |rt, spec| {
            let expected = expected.map_or_else(Obj::none, |e| Obj::some(handles::term(&mut rt.host, e)));
            calls::run_legacy_do(rt, spec, expected, Erased)
        }, decode_expr)
    }

    pub(in crate::elab) fn registered_do_control_info(&mut self, stx: &Syntax) -> R<ControlInfo> {
        self.run_lean_frame(stx, &[], |rt, spec| calls::run_do_control_info(rt, spec, Erased), |rt, value| {
            let reassigns = value.reassigns().iter().map(|n| syntax::native_name_ref(&mut rt.host, n)).collect();
            Ok(ControlInfo {
                num_regular_exits: value.num_regular_exits().small().map_or(2, |n| n.min(2) as u8),
                reassigns,
                breaks: value.breaks(),
                continues: value.continues(),
                returns_early: value.returns_early(),
                no_fallthrough: value.no_fallthrough(),
            })
        })
    }

    /// Run the Lean entry `run` (given the frame spec) in a frame over the elaborator's local context with `roots`, at
    /// `reference`: its value decoded by `decode`, its exception as the native one.
    pub(in crate::elab) fn run_lean_frame<T, U>(&mut self, reference: &Syntax, roots: &[Expr],
        run: impl FnOnce(&mut Rt<MetaHost<C>>, Obj<FrameSpec>) -> FrameResult<U>,
        decode: impl FnOnce(&mut Rt<MetaHost<C>>, Ref<'_, U>) -> RuntimeResult<T>,
    ) -> R<T> {
        let ctx = self.m.lctx();
        let transparency = self.m.transparency();
        let floor = self.m.level_floor();
        let depth = self.m.mctx_depth();
        let mut meta = Meta::enter(self).ok_or_else(|| Ex::error("do element handler requires the Lean runtime"))?;
        let rt = &mut meta.rt;
        let core_state = rt.host.core_state();
        if let Some(cell) = &core_state { frame::take_macro_scope(cell.borrow()).map_err(|Trap(s)| Ex::error(s))?; }
        let versions = rt.host.sync.suspend();
        let trap = |Trap(s)| Ex::error(s);
        let result = (|| {
            let stx = syntax::to_lean_owned(&mut rt.host, reference);
            let epoch0 = rt.host.exts.newest_epoch();
            let spec = frame::spec(rt, frame::FrameIn { lctx: ctx, roots, ref_stx: stx, command: false }).map_err(trap)?;
            let mark = rt.host.term_states.roots();
            let out = super::layers::in_lean_frame(rt, |rt| run(rt, spec.clone()));
            boundary::end_term_state_roots(rt, mark);
            let env0 = env::State::of(spec.borrow().env().erase());
            let out = out.map_err(trap)?;
            let mut ran = frame::finish(rt, &env0, out, epoch0).map_err(trap)?;
            let levels = frame::decode_levels(rt, ran.out.borrow().level_names());
            rt.elab().level_names = levels;
            register_pending(rt, ran.out.borrow().pending()).map_err(trap)?;
            match ran.check() {
                Ok(()) => decode(rt, ran.value()).map_err(trap),
                Err(ex) => Err(ex),
            }
        })();
        let el = rt.elab();
        el.m.set_mctx_depth(depth);
        el.m.set_level_floor(floor);
        el.m.set_lctx(ctx);
        el.m.set_transparency(transparency);
        let scope = core_state.as_ref().map_or(Ok(()), |cell| frame::give_macro_scope(rt, cell.borrow()));
        super::state::resume(rt, versions);
        scope.map_err(trap)?;
        result
    }
}


enum DoElemResult {
    Declined,
    Builtin,
    Value(Expr),
    Postponed(Obj<lean_rt::views::KeyedAttributeEntry<lean_rt::obj::Any>>),
}

enum Selection<'a> {
    Registered { index: usize, native_builtin: bool, catch_postpone: bool },
    Selected(&'a Obj<lean_rt::views::KeyedAttributeEntry<lean_rt::obj::Any>>),
}

impl<C: Core> Elab<C> {
    pub(in crate::elab) fn do_elem_overrides_builtin(&mut self, kind: Name) -> R<bool> {
        let Some(mut meta) = Meta::enter(self) else { return Ok(false) };
        let rt = &mut meta.rt;
        let result = do_elem_overrides_builtin(rt, kind);
        drop(meta);
        result.map_err(|Trap(s)| Ex::error(s))
    }

    pub(in crate::elab) fn registered_do_elem(&mut self, ctx: &DoCtx<C>, stx: &Syntax, cont: DoCont<C>,
        mut index: usize, native_builtin: bool, catch_postpone: bool,
    ) -> R<Expr> {
        loop {
            let saved = self.save_elab();
            match self.run_do_elem_at(ctx, stx, &cont, Selection::Registered {
                index, native_builtin, catch_postpone,
            })? {
                DoElemResult::Value(value) => return Ok(value),
                DoElemResult::Builtin => return self.elab_native_do_elem(ctx, stx, cont, index, catch_postpone),
                DoElemResult::Declined => {
                    self.restore_elab(&saved);
                    index += 1;
                }
                DoElemResult::Postponed(handler) => {
                    self.restore_elab(&saved);
                    let stx = stx.clone();
                    return self.postpone_do(ctx, move |e, ctx| {
                        let result = e.run_do_elem_at(ctx, &stx, &cont, Selection::Selected(&handler))?;
                        let DoElemResult::Value(value) = result else {
                            unreachable!("a resumed do elaborator returns an expression or propagates its exception");
                        };
                        Ok(value)
                    });
                }
            }
        }
    }

    fn run_do_elem_at(&mut self, ctx: &DoCtx<C>, stx: &Syntax, cont: &DoCont<C>, selection: Selection<'_>) -> R<DoElemResult> {
        self.run_do_frame(ctx, stx, &[cont.ty], |rt, spec, reader| {
            let k = cont.k.clone();
            let action = register_action(&mut rt.host, Rc::new(move |e, ctx, _| k(e, ctx)));
            let name = syntax::lean_name_owned(&mut rt.host, cont.name);
            let ty = handles::term(&mut rt.host, cont.ty);
            let (index, selected, native_builtin, catch_postpone) = match selection {
                Selection::Registered { index, native_builtin, catch_postpone } => (index, Obj::none(), native_builtin, catch_postpone),
                Selection::Selected(handler) => (0, Obj::some(handler.clone()), false, false),
            };
            let builtins = rt.host.do_builtins.clone().expect("builtin do elaborators");
            calls::run_do_elem(rt, spec, reader, builtins, name, ty, action, Obj::<lean_rt::view::Nat>::small(index), selected,
                cont.dup, native_builtin, catch_postpone, Erased)
        }, |rt, value| Ok(match value.view() {
            lean_rt::views::LeapDoElemResultView::Declined => DoElemResult::Declined,
            lean_rt::views::LeapDoElemResultView::Builtin => DoElemResult::Builtin,
            lean_rt::views::LeapDoElemResultView::Value(v) => DoElemResult::Value(decode_expr(rt, v.expr())?),
            lean_rt::views::LeapDoElemResultView::Postponed(p) => DoElemResult::Postponed(env::retain_value(rt, p.entry())?),
        }))
    }

    pub(in crate::elab) fn lean_do_op(&mut self, ctx: &DoCtx<C>, op: DoOp) -> R<Expr> {
        let reference = self.get_ref().clone();
        let args = match op {
            DoOp::MonadApp(a) => vec![a],
            DoOp::Pure(a, e) => vec![a, e],
            DoOp::Bind(a, b, e, k) => vec![a, b, e, k],
        };
        self.run_do_frame(ctx, &reference, &args, |rt, spec, reader| {
            let mut terms = args.iter().map(|&e| handles::term(&mut rt.host, e)).collect::<Vec<_>>().into_iter();
            let mut next = || terms.next().expect("the operation's terms");
            match op {
                DoOp::MonadApp(_) => calls::run_do_monad_app(rt, spec, reader, next(), Erased),
                DoOp::Pure(..) => { let (a, e) = (next(), next()); calls::run_do_pure(rt, spec, reader, a, e, Erased) }
                DoOp::Bind(..) => {
                    let (a, b, e, k) = (next(), next(), next(), next());
                    calls::run_do_bind(rt, spec, reader, a, b, e, k, Erased)
                }
            }
        }, decode_expr)
    }

    pub(in crate::elab) fn lean_do_is_pure(&mut self, ops: &Obj, e: Expr) -> R<Option<Expr>> {
        let mut meta = Meta::enter(self).ok_or_else(|| Ex::error("do operations require the Lean runtime"))?;
        let rt = &mut meta.rt;
        let e = handles::term(&mut rt.host, e);
        let result = calls::do_is_pure(rt, ops.borrow(), e).map_err(|Trap(s)| Ex::error(s))?;
        let Some(value) = result.borrow().get() else { return Ok(None) };
        handles::to_expr(&mut rt.host, value.erase()).map(Some).map_err(|Trap(s)| Ex::error(s))
    }

    fn run_do_frame<T, U>(&mut self, ctx: &DoCtx<C>, reference: &Syntax, roots: &[Expr],
        run: impl FnOnce(&mut Rt<MetaHost<C>>, Obj<FrameSpec>, Obj) -> FrameResult<U>,
        decode: impl FnOnce(&mut Rt<MetaHost<C>>, Ref<'_, U>) -> RuntimeResult<T>,
    ) -> R<T> {
        let u = self.m.st().sort(ctx.mi.u);
        let v = self.m.st().sort(ctx.mi.v);
        let roots: Vec<_> = roots.iter().copied().chain([ctx.mi.m, u, v, ctx.block_ty, ctx.ci.ret.ty]).collect();
        self.run_lean_frame(reference, &roots, |rt, spec| {
            let reader = encode_reader(rt, ctx)?;
            run(rt, spec, reader)
        }, decode)
    }
}

fn do_elem_overrides_builtin<C: Core>(rt: &mut Rt<MetaHost<C>>, kind: Name) -> RuntimeResult<bool> {
    let module = rt.elab().module;
    let env = env::active_environment(rt, module)?;
    let name = syntax::lean_name_owned(&mut rt.host, kind);
    let builtins = rt.host.do_builtins.clone().expect("builtin do elaborators");
    calls::do_elem_overrides_builtin(rt, builtins.borrow(), env.into_obj(), name.borrow())
}

fn decode_expr<C: Core>(rt: &mut Rt<MetaHost<C>>, value: Ref<'_, lean_rt::views::Expr>) -> RuntimeResult<Expr> {
    handles::to_expr(&mut rt.host, value.erase())
}

/// A monad operation of a Lean-defined `do` monad, on the terms it takes.
pub(in crate::elab) enum DoOp {
    /// `mkMonadApp` of the type.
    MonadApp(Expr),
    /// `mkPureApp` of the type and value.
    Pure(Expr, Expr),
    /// `mkBindApp` of the two types, the value and the continuation.
    Bind(Expr, Expr, Expr, Expr),
}

fn register_action<C: Core>(host: &mut MetaHost<C>, action: DoAction<C>) -> Obj<Nat> {
    let e = host.elab_held();
    let id = e.do_action_base + e.do_actions.len();
    e.do_actions.push(action);
    Obj::<lean_rt::view::Nat>::small(id)
}

fn register_jump<C: Core>(host: &mut MetaHost<C>, jump: Option<&DoK<C>>) -> Obj<Opt<Nat>> {
    let Some(jump) = jump.cloned() else { return Obj::none() };
    Obj::some(register_action(host, Rc::new(move |e, ctx, _| jump(e, ctx))))
}

fn encode_reader<C: Core>(rt: &mut Rt<MetaHost<C>>, ctx: &DoCtx<C>) -> RuntimeResult<Obj> {
    let h = &mut rt.host;
    let ret = ctx.ci.ret.k.clone();
    let return_id = register_action(h, Rc::new(move |e, ctx, x| {
        let x = x.ok_or_else(|| Ex::error("missing do return value"))?;
        ret(e, ctx, x)
    }));
    let break_id = register_jump(h, ctx.ci.brk.as_ref());
    let continue_id = register_jump(h, ctx.ci.cont.as_ref());
    // `Do.MutVar`: its identifier, its base variable and whether it is erased.
    let muts: Vec<Obj> = ctx.muts.iter().map(|m| {
        let mut value = Obj::ctor(0, [syntax::to_lean_owned(h, &m.ident).erase(), handles::fvar_name(h, m.base).erase()], 1);
        value.set_scalar_field::<u8>(2, 0, m.erased as u8);
        value
    }).collect();
    let liveness = match ctx.liveness {
        CodeLiveness::DeadSyntactically => 0,
        CodeLiveness::DeadSemantically => 1,
        CodeLiveness::Alive => 2,
    };
    let ops = ctx.ops.clone().map_or_else(Obj::none, Obj::some);
    let (m, u, v) = (handles::term(h, ctx.mi.m), handles::level(h, ctx.mi.u), handles::level(h, ctx.mi.v));
    let (result, ret) = (handles::term(h, ctx.block_ty), handles::term(h, ctx.ci.ret.ty));
    calls::native_do_reader(rt, m, u, v, Obj::array_of(muts.into_iter()), result, ret, return_id, break_id, continue_id, liveness, ops.borrow())
}

/// Decode the reader after entering the caller's Meta and Term contexts, so local declarations
/// and universe assignments are already synchronized with the native elaborator.
fn decode_reader<C: Core>(rt: &mut Rt<MetaHost<C>>, reader: Ref) -> RuntimeResult<DoCtx<C>> {
    let mi = reader.field(0);
    let m = reader_expr(rt, mi.field(0))?;
    let u: Level = handles::to_level(&mut rt.host, mi.field(1))?;
    let v: Level = handles::to_level(&mut rt.host, mi.field(2))?;
    let muts = reader.field(1).downcast::<lean_rt::view::Array<lean_rt::obj::Any>>().map_err(Trap)?.iter().map(|mv| {
        let ident = syntax::of_lean(&mut rt.host, mv.field(0))?;
        let name = ident.ident_name().ok_or_else(|| Trap("do mutable binding is missing its identifier".into()))?;
        let base_id = mv.field(1).downcast::<lean_rt::views::Name>().map_err(Trap)?;
        let base = match rt.host.hs.fvar_of.get(&super::NameRef(base_id)) {
            Some(&id) => id,
            None => {
                let e = handles::undeclared_fvar(&mut rt.host, base_id);
                rt.elab().m.fvar_id(e)
            }
        };
        Ok(MutVar { name, ident, base, erased: mv.scalar_field::<u8>(2, 0) != 0 })
    }).collect::<RuntimeResult<Vec<_>>>()?;
    let block_ty = reader_expr(rt, reader.field(3))?;
    let ci = reader.field(4);
    let ret = ci.field(0);
    let ty = reader_expr(rt, ret.field(0))?;
    let k = ret.field(1).to_owned();
    let ret = ReturnCont { ty, k: Rc::new(move |e, ctx, value| {
        e.lean_do_op_with_action(ctx, &k, Some(value))
    }) };
    let ci = ContInfo { ret, brk: decode_jump(ci.field(1)), cont: decode_jump(ci.field(2)) };
    let liveness = match reader.scalar_field::<u8>(6, 0) {
        0 => CodeLiveness::DeadSyntactically,
        1 => CodeLiveness::DeadSemantically,
        _ => CodeLiveness::Alive,
    };
    Ok(DoCtx { mi: MonadInfo { m, u, v }, liveness, muts: Rc::new(muts), block_ty, ci: Rc::new(ci), ops: Some(reader.field(5).to_owned()) })
}

fn reader_expr<C: Core>(rt: &mut Rt<MetaHost<C>>, value: Ref) -> RuntimeResult<Expr> {
    let value = handles::to_expr(&mut rt.host, value)?;
    Ok(boundary::in_context(rt, value))
}

fn decode_jump<C: Core>(jump: Ref) -> Option<DoK<C>> {
    if jump.is_scalar() {
        return None;
    }
    let action = jump.field(0).to_owned();
    Some(Rc::new(move |e, ctx| e.lean_do_op_with_action(ctx, &action, None)))
}

impl<C: Core> Elab<C> {
    /// The `DoElabM` action `action` of the reader of `ctx` (`Leap.runDoAction`), or the return continuation
    /// `action` on `value` (`Leap.runDoReturn`).
    fn lean_do_op_with_action(&mut self, ctx: &DoCtx<C>, action: &Obj, value: Option<Expr>) -> R<Expr> {
        let reference = self.get_ref().clone();
        self.run_do_frame(ctx, &reference, value.as_slice(), |rt, spec, reader| match value {
            None => calls::run_do_action(rt, spec, reader, action.clone(), Erased),
            Some(v) => {
                let v = handles::term(&mut rt.host, v);
                calls::run_do_return(rt, spec, reader, action.clone(), v, Erased)
            }
        }, decode_expr)
    }
}

pub(super) fn run_native_action<C: Core>(rt: &mut Rt<MetaHost<C>>, id: usize, reader: Ref, arg: Option<Expr>) -> RuntimeResult<R<Expr>> {
    let ctx = decode_reader(rt, reader)?;
    let arg = arg.map(|arg| boundary::in_context(rt, arg));
    let e = rt.elab();
    let action = id.checked_sub(e.do_action_base).and_then(|i| e.do_actions.get(i)).cloned();
    let Some(action) = action else { return Ok(Err(Ex::error("do continuation belongs to a finished declaration"))) };
    Ok(action(e, &ctx, arg))
}
