//! Registrations Lean code makes in a term state's error registries (`Term.registerMVarErrorInfo`,
//! `registerMVarArgName`, `registerLevelMVarErrorInfo`). Their variants receive only the term state, without the
//! metavariable context their metavariables and local contexts belong to, so a registration is kept as Lean's value,
//! in order among the native ones, and read when the registry is: then the caller's metavariable context is the
//! engine's.
#![forbid(unsafe_code)]
use super::{MetaHost, env, state, syntax};
use crate::core::Core;
use crate::elab::Elab;
use crate::meta::msg_data::MsgData;
use lean_rt::interp::{R, Rt, trap};
use lean_rt::obj::{Obj, Ref};
use lean_rt::views::{self as lean, TermLevelMVarErrorInfo, TermMVarErrorInfo, TermMVarErrorKindView};

/// A Lean error registration kept in its typed form until the native registry reads it.
#[derive(Clone)]
pub(crate) enum LeanRegistration {
    MVarError(Obj<TermMVarErrorInfo>),
    ArgName(Obj<lean::MVarId>, Obj<lean::Name>),
    Level(Obj<TermLevelMVarErrorInfo>),
}

impl LeanRegistration {
    pub(super) fn mvar_error<C: Core>(rt: &mut Rt<MetaHost<C>>, info: Ref<'_, TermMVarErrorInfo>) -> R<Self> {
        Ok(Self::MVarError(env::retain_value(rt, info)?))
    }
    pub(super) fn arg_name<C: Core>(rt: &mut Rt<MetaHost<C>>, id: Ref<'_, lean::MVarId>, name: Ref<'_, lean::Name>) -> R<Self> {
        Ok(Self::ArgName(env::retain_value(rt, id)?, env::retain_value(rt, name)?))
    }
    pub(super) fn level<C: Core>(rt: &mut Rt<MetaHost<C>>, info: Ref<'_, TermLevelMVarErrorInfo>) -> R<Self> {
        Ok(Self::Level(env::retain_value(rt, info)?))
    }
}

/// The engine's metavariable of a Lean `MVarId`, or an `LMVarId` when `level`.
pub(super) fn mvar_of<C: Core>(rt: &mut Rt<MetaHost<C>>, n: Ref<'_, lean::Name>, level: bool) -> R<u32> {
    match rt.host.hs.known_mvar(n, level) {
        Some(m) => Ok(m),
        None => trap(format!("unknown metavariable {}", n.to_string())),
    }
}

/// A Lean `MessageData` as the engine's message data.
pub(super) fn lean_message<C: Core>(rt: &mut Rt<MetaHost<C>>, data: Ref<'_, lean_rt::views::MessageData>) -> R<MsgData> {
    let data = super::StructuredMessage::retained(rt, data)?;
    Ok(MsgData::Captured(crate::meta::ErrMsg::from(String::new()).with_structure(data)))
}

/// A registration as the engine's registries hold it.
enum Taken {
    MVarError(u32, crate::syntax::Syntax, crate::elab::mvar_errors::Kind),
    ArgName(u32, crate::name::Name),
    Level(crate::meta::Ctx, crate::expr::Expr, crate::syntax::Syntax, Option<std::rc::Rc<MsgData>>),
}

/// The registration as the engine's, or none for a metavariable of a metavariable context Lean code went back from:
/// no expression of the caller's mentions it, so Lean's reader never matches it.
fn take<C: Core>(rt: &mut Rt<MetaHost<C>>, registration: &LeanRegistration) -> R<Option<Taken>> {
    use crate::elab::mvar_errors::Kind;
    Ok(Some(match registration {
        LeanRegistration::MVarError(info) => {
            let info = info.borrow();
            let Some(id) = rt.host.hs.known_mvar(info.mvar_id(), false) else { return Ok(None) };
            let reference = syntax::of_lean(&mut rt.host, info.ref_().erase())?;
            let kind = match info.kind().view() {
                TermMVarErrorKindView::ImplicitArg(value) => {
                    let ctx = state::to_ctx_typed(rt, value.lctx())?;
                    Kind::ImplicitArg(ctx, super::boundary::to_expr_here(rt, value.ctx())?)
                }
                TermMVarErrorKindView::Hole => Kind::Hole,
                TermMVarErrorKindView::Custom(value) => Kind::Custom(std::rc::Rc::new(lean_message(rt, value.msg_data())?)),
            };
            Taken::MVarError(id, reference, kind)
        }
        LeanRegistration::ArgName(id, name) => {
            let Some(id) = rt.host.hs.known_mvar(id.borrow(), false) else { return Ok(None) };
            Taken::ArgName(id, syntax::native_name_ref(&mut rt.host, name.borrow()))
        }
        LeanRegistration::Level(info) => {
            let info = info.borrow();
            let ctx = state::to_ctx_typed(rt, info.lctx())?;
            let e = super::boundary::to_expr_here(rt, info.expr())?;
            let reference = syntax::of_lean(&mut rt.host, info.ref_().erase())?;
            let data = info.msg_data().get().map(|value| lean_message(rt, value).map(std::rc::Rc::new)).transpose()?;
            Taken::Level(ctx, e, reference, data)
        }
    }))
}

impl<C: Core> Elab<C> {
    /// A registration Lean code makes in this term state, after the native ones made so far.
    pub(super) fn push_lean_registration(&mut self, registration: LeanRegistration) {
        let at = match registration {
            LeanRegistration::MVarError(..) => self.mvar_errors.len(),
            LeanRegistration::ArgName(..) => 0,
            LeanRegistration::Level(..) => self.level_errors.len(),
        };
        self.mvar_errors.push_lean(at, registration);
    }

    /// The registrations Lean code made in this term state, read into its registries where they were made among the
    /// native ones.
    pub(crate) fn take_lean_registrations(&mut self) -> crate::meta::R<()> {
        let pending = self.mvar_errors.take_lean();
        if pending.is_empty() {
            return Ok(());
        }
        let mut meta = super::Meta::enter(self).ok_or_else(|| crate::meta::Ex::error("Lean registrations without the meta layer"))?;
        let rt = &mut meta.rt;
        let taken = pending.iter().filter_map(|(at, registration)| take(rt, registration).map(|t| t.map(|t| (*at, t))).transpose()).collect::<R<Vec<_>>>();
        drop(meta);
        let taken = taken.map_err(|lean_rt::interp::Trap(msg)| crate::meta::Ex::error(msg))?;
        // Each is inserted after the native registrations made before it and the Lean ones inserted before it.
        let (mut errors, mut levels) = (0, 0);
        for (at, t) in taken {
            match t {
                Taken::MVarError(id, reference, kind) => {
                    self.insert_mvar_error(at + errors, id, &reference, kind);
                    errors += 1;
                }
                Taken::ArgName(id, name) => self.register_mvar_arg_name(id, name),
                Taken::Level(ctx, e, reference, data) => {
                    if self.insert_level_message(at + levels, ctx, e, &reference, crate::elab::level_errors::LevelMessage::Lean(data)) {
                        levels += 1;
                    }
                }
            }
        }
        Ok(())
    }
}
