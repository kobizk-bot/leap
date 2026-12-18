//! Transfer native inference events into Lean's Meta.Diagnostics at the end of a Meta call or scope.
#![forbid(unsafe_code)]
use crate::elab::lean_meta::lend::Lend as _;
use super::*;
use crate::elab::app::IdentComponent;
use crate::expr::Expr;
use crate::meta::diagnostics::{PendingFailure, Reduction};

type Counts = lean_rt::view::Array<lean_rt::view::Prod<lean_rt::views::Name, lean_rt::view::Nat>>;

fn counters<C: Core>(rt: &mut Rt<MetaHost<C>>, counts: rustc_hash::FxHashMap<Name, u64>) -> Obj<Counts> {
    let pairs: Vec<_> = counts.into_iter()
        .map(|(name, count)| Obj::pair(syntax::lean_name_owned(&mut rt.host, name), Obj::<lean_rt::view::Nat>::of_u64(count))).collect();
    Obj::array_of(pairs.into_iter())
}

fn encode<C: Core>(rt: &mut Rt<MetaHost<C>>, events: Reduction) -> lean_rt::interp::R<Obj<lean_rt::views::LeapNativeDiagnostics>> {
    let mut pending = Vec::with_capacity(events.pending.len());
    for failure in events.pending {
        pending.push(match failure {
            PendingFailure::Native(ty, msg) => {
                let ty = handles::term(&mut rt.host, ty);
                let msg = msg.structure().expect("synthesis diagnostic has a reader").data(rt)?;
                Obj::pair(ty, msg)
            }
            PendingFailure::Lean(ty, msg) => Obj::pair(ty, msg),
        });
    }
    let (unfolded, axioms) = (counters(rt, events.unfolded), counters(rt, events.axioms));
    let (heuristics, instances) = (counters(rt, events.heuristics), counters(rt, events.instances));
    Ok(Obj::<lean_rt::views::LeapNativeDiagnostics>::new(unfolded, axioms, heuristics, instances, Obj::array_of(pending.into_iter())))
}

pub(super) fn publish<C: Core>(rt: &mut Rt<MetaHost<C>>, cell: Ref<'_, lean_rt::view::StRef<lean_rt::views::MetaState>>, reduction: Reduction) -> lean_rt::interp::R<()> {
    if reduction.is_empty() { return Ok(()); }
    let events = encode(rt, reduction)?;
    cell.take_with(rt, |rt, st| Ok((lean_rt::calls::add_native_diagnostics(rt, st, events.borrow())?, ())))
}

/// A fresh interpreted frame carries its unreported events back to the enclosing native state.
pub(super) fn collect<C: Core>(rt: &mut Rt<MetaHost<C>>, reduction: Ref<'_, lean_rt::view::Opt<lean_rt::views::LeapNativeDiagnostics>>) -> lean_rt::interp::R<()> {
    let Some(events) = reduction.get() else { return Ok(()) };
    let decode = |rt: &mut Rt<MetaHost<C>>, counts: Ref<'_, Counts>| counts.iter().map(|p| {
        let count = p.snd().to_machine::<u64>().ok_or_else(|| Trap("diagnostic count out of range".into()))?;
        Ok((syntax::native_name_ref(&mut rt.host, p.fst()), count))
    }).collect::<lean_rt::interp::R<Vec<_>>>();
    let unfolded = decode(rt, events.unfolded())?;
    let axioms = decode(rt, events.axioms())?;
    let heuristics = decode(rt, events.heuristics())?;
    let instances = decode(rt, events.instances())?;
    let mut pending = Vec::with_capacity(events.pending().len());
    for pair in events.pending().iter() {
        let ty = env::retain_value(rt, pair.fst())?;
        let message = env::retain_value(rt, pair.snd())?;
        pending.push(PendingFailure::Lean(ty, message));
    }
    let native = rt.elab().m.reduction_diagnostics();
    for (counts, incoming) in [
        (&mut native.unfolded, unfolded), (&mut native.axioms, axioms),
        (&mut native.heuristics, heuristics), (&mut native.instances, instances),
    ] {
        for (name, count) in incoming {
            *counts.entry(name).or_default() += count;
        }
    }
    native.pending.extend(pending);
    Ok(())
}

/// How the deprecation warning of a use offers its replacement (Lean's `Linter.DeprecationHint` at each use).
#[derive(Clone, Copy)]
pub(in crate::elab) enum DeprecationHint {
    /// No suggestion.
    None,
    /// The identifier's: its shortest name for the replacement (`.ident`).
    Ident,
    /// A field's, the replacement's last component when it is in the same namespace (`checkDeprecatedField`).
    Field,
    /// A leading-dot identifier's (`checkDeprecatedDotIdent`).
    DotIdent,
}

impl<C: Core> Elab<C> {
    /// Whether `name` is marked deprecated in Lean's `deprecatedAttr` extension (`Lean.Linter.isDeprecated`).
    pub(in crate::elab) fn is_deprecated_decl(&mut self, name: Name) -> R<bool> {
        let module = self.module;
        let Some(mut meta) = Meta::enter(self) else { return Ok(false); };
        let rt = &mut meta.rt;
        let result = (|| -> R<bool> {
            let env = env::environment(rt, module).map_err(crate::meta::Ex::trap)?;
            let name = syntax::lean_name_owned(&mut rt.host, name);
            let lookup = fun(rt, "Leap.isDeprecatedDecl");
            Ok(rt.call_values_scalar(lookup, vec![lean_rt::typed::Value::Obj(env.into_obj()), lean_rt::typed::Value::Obj(name.erase())]).map_err(crate::meta::Ex::trap)? != 0)
        })();
        drop(meta);
        result
    }

    /// Check only the resolution being elaborated, so speculative application branches own their messages.
    pub(in crate::elab) fn check_term_deprecation(&mut self, reference: &Stx, e: Expr, component: Option<IdentComponent>, hint: DeprecationHint) -> R<()> {
        let Some(name) = self.m.st_ref().head_const(e) else { return Ok(()); };
        let (module, lctx) = (self.module, self.m.lctx());
        let reference = if reference.is_missing() { self.get_ref().clone() } else { reference.clone() };
        // `Core.shouldCheckDeprecated`, which Lean's check asks again at the use's component.
        if !self.check_deprecated.at(&reference) { return Ok(()); }
        let Some(mut meta) = Meta::enter(self) else { return Ok(()); };
        let rt = &mut meta.rt;
        let result = (|| -> R<()> {
            let env = env::environment(rt, module).map_err(crate::meta::Ex::trap)?;
            let native_name = name;
            let name = syntax::lean_name_owned(&mut rt.host, name);
            let lookup = fun(rt, "Leap.isDeprecatedDecl");
            if rt.call_values_scalar(lookup, vec![lean_rt::typed::Value::Obj(env.clone().into_obj()), lean_rt::typed::Value::Obj(name.erase())]).map_err(crate::meta::Ex::trap)? == 0 { return Ok(()); }
            let component = match component {
                None => Obj::none(),
                Some(component) => {
                    let fields = component.fields.map_or_else(Obj::none, |n| Obj::some(Obj::<lean_rt::view::Nat>::small(n)));
                    Obj::some(Obj::pair(Obj::<lean_rt::view::Nat>::small(component.index), fields))
                }
            };
            messages::run_frame(rt, &reference, lctx, &[], |rt, spec| {
                let name = syntax::lean_name_owned(&mut rt.host, native_name);
                let hint = Obj::<lean_rt::view::Nat>::small(hint as usize);
                lean_rt::calls::check_term_deprecation(rt, spec, name, component, hint.borrow(), lean_rt::typed::Erased)
            }).map(drop)
        })();
        drop(meta);
        result
    }

    /// Lean's `checkDeprecatedSyntax stx macroStack` in a frame at `stx`, under the current macro stack.
    pub(in crate::elab) fn lean_check_deprecated_syntax(&mut self, stx: &crate::syntax::Syntax) -> R<()> {
        let lctx = self.m.lctx();
        let Some(mut meta) = Meta::enter(self) else { return Ok(()) };
        let rt = &mut meta.rt;
        let result = messages::run_frame(rt, stx, lctx, &[], |rt, spec| {
            lean_rt::calls::check_deprecated_syntax_at(rt, spec, lean_rt::typed::Erased)
        }).map(drop);
        drop(meta);
        result
    }

    /// Lean's `checkDeprecatedOpenedName idStx declName` in a frame at `id_stx`: `declName` named relative to an opened
    /// namespace (an `open`'s explicit or renamed declaration).
    pub(in crate::elab) fn lean_check_deprecated_opened_name(&mut self, id_stx: &crate::syntax::Syntax, decl: Name) -> R<()> {
        if !self.is_deprecated_decl(decl)? { return Ok(()); }
        let lctx = self.m.lctx();
        let Some(mut meta) = Meta::enter(self) else { return Ok(()) };
        let rt = &mut meta.rt;
        let result = messages::run_frame(rt, id_stx, lctx, &[], |rt, spec| {
            let name = syntax::lean_name_owned(&mut rt.host, decl);
            lean_rt::calls::check_deprecated_opened_name_at(rt, spec, name, lean_rt::typed::Erased)
        }).map(drop);
        drop(meta);
        result
    }

    /// `applyAttributesCore`'s report of the attribute `attr` (its syntax `attr_stx`, from the declaration attributes
    /// `attrs_stx`) on the deprecated `decl` when it is an automation attribute.
    pub(in crate::elab) fn lean_check_decl_automation_attr(&mut self, decl: Name, attr: Name, attr_stx: &crate::syntax::Syntax, attrs_stx: &crate::syntax::Syntax) -> R<()> {
        if !self.is_deprecated_decl(decl)? { return Ok(()); }
        let lctx = self.m.lctx();
        let Some(mut meta) = Meta::enter(self) else { return Ok(()) };
        let rt = &mut meta.rt;
        let result = messages::run_frame(rt, attr_stx, lctx, &[], |rt, spec| {
            let decl = syntax::lean_name_owned(&mut rt.host, decl);
            let attr = syntax::lean_name_owned(&mut rt.host, attr);
            let attr_stx = syntax::to_lean_owned(&mut rt.host, attr_stx);
            let attrs_stx = syntax::to_lean_owned(&mut rt.host, attrs_stx);
            lean_rt::calls::check_decl_automation_attr(rt, spec, decl, attr, attr_stx, attrs_stx, lean_rt::typed::Erased)
        }).map(drop);
        drop(meta);
        result
    }

    /// `elabAttr`'s deprecation check of its target `decl` at `ident`, the command adding the attributes `attrs`.
    pub(in crate::elab) fn lean_check_attribute_target_deprecated(&mut self, ident: &crate::syntax::Syntax, decl: Name, attrs: &[Name]) -> R<()> {
        if attrs.is_empty() || !self.check_deprecated.at(ident) || !self.is_deprecated_decl(decl)? { return Ok(()); }
        let lctx = self.m.lctx();
        let Some(mut meta) = Meta::enter(self) else { return Ok(()) };
        let rt = &mut meta.rt;
        let result = messages::run_frame(rt, ident, lctx, &[], |rt, spec| {
            let decl = syntax::lean_name_owned(&mut rt.host, decl);
            let names: Vec<_> = attrs.iter().map(|&a| syntax::lean_name_owned(&mut rt.host, a)).collect();
            lean_rt::calls::check_attribute_target_deprecated(rt, spec, decl, Obj::array_of(names.into_iter()), lean_rt::typed::Erased)
        }).map(drop);
        drop(meta);
        result
    }

    /// `elabAttr`'s report of the attribute `attr` (its syntax `attr_stx`) the `attribute` command `cmd` adds to its
    /// `k`-th target, the deprecated `decl`, when it is an automation attribute.
    pub(in crate::elab) fn lean_check_attribute_command_automation_attr(&mut self, cmd: &crate::syntax::Syntax, k: usize, decl: Name, attr: Name, attr_stx: &crate::syntax::Syntax, ident: &crate::syntax::Syntax) -> R<()> {
        if !self.is_deprecated_decl(decl)? { return Ok(()); }
        let lctx = self.m.lctx();
        let Some(mut meta) = Meta::enter(self) else { return Ok(()) };
        let rt = &mut meta.rt;
        let result = messages::run_frame(rt, ident, lctx, &[], |rt, spec| {
            let cmd = syntax::to_lean_owned(&mut rt.host, cmd);
            let decl = syntax::lean_name_owned(&mut rt.host, decl);
            let attr = syntax::lean_name_owned(&mut rt.host, attr);
            let attr_stx = syntax::to_lean_owned(&mut rt.host, attr_stx);
            lean_rt::calls::check_attribute_command_automation_attr(rt, spec, cmd, Obj::<lean_rt::view::Nat>::small(k), decl, attr, attr_stx, lean_rt::typed::Erased)
        }).map(drop);
        drop(meta);
        result
    }

    pub(in crate::elab) fn report_reduction_diagnostics(&mut self) -> R<()> {
        if !self.m.opts().diagnostics || self.m.reduction_diagnostics().is_empty() { return Ok(()); }
        let reduction = std::mem::take(self.m.reduction_diagnostics());
        let reference = self.get_ref().clone();
        let lctx = self.m.lctx();
        let mut meta = Meta::enter(self).ok_or_else(|| crate::meta::Ex::error("reduction diagnostics require the Lean meta layer"))?;
        let rt = &mut meta.rt;
        let result = messages::run_frame(rt, &reference, lctx, &[], |rt, spec| {
            let events = encode(rt, reduction)?;
            lean_rt::calls::report_native_diagnostics(rt, spec, events, lean_rt::typed::Erased)
        });
        drop(meta);
        result.map(drop)
    }
}
