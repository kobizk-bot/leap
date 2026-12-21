//! Postponed universe constraints shared by the native solver and Lean's `Meta.State`.
#![forbid(unsafe_code)]
use super::{handles, state, syntax, Meta, MetaHost};
use crate::core::Core;
use crate::expr::Expr;
use crate::meta::{Postponed, PostponedOrigin};
use lean_rt::interp::{R, Rt};
use lean_rt::obj::{Obj, Ref};
use lean_rt::view::{Array, Opt, StRef};
use lean_rt::views as lean;
use std::borrow::Cow;
use std::rc::Rc;


pub(super) fn extend_roots(m: &mut impl Core, roots: &mut Cow<'_, [Expr]>) {
    if m.postponed_levels().is_empty() {
        return;
    }
    for entry in m.postponed_levels().to_vec() {
        entry.extend_roots(m, roots);
    }
}

pub(super) fn decode<C: Core>(rt: &mut Rt<MetaHost<C>>, entries: Ref<'_, Array<lean::PostponedEntry>>) -> R<Vec<Postponed>> {
    entries.iter().map(|entry| {
        Ok(Postponed {
            lhs: handles::to_level(&mut rt.host, entry.lhs().erase())?,
            rhs: handles::to_level(&mut rt.host, entry.rhs().erase())?,
            origin: Rc::new(PostponedOrigin::Lean { reference: entry.ref_().to_owned(), context: entry.ctx().to_owned() }),
        })
    }).collect()
}

pub(super) fn encode<C: Core>(
    rt: &mut Rt<MetaHost<C>>, entries: &[Postponed], caller: Option<(Ref<'_, lean::Syntax>, Ref<'_, Opt<lean::DefEqContext>>)>,
) -> R<Obj<Array<lean::PostponedEntry>>> {
    let entries = entries.iter().map(|entry| encode_entry(rt, entry, caller)).collect::<R<Vec<_>>>()?;
    Ok(Obj::<Array<lean::PostponedEntry>>::array_of(entries.into_iter()))
}

pub(super) fn encode_entry<C: Core>(
    rt: &mut Rt<MetaHost<C>>, entry: &Postponed, caller: Option<(Ref<'_, lean::Syntax>, Ref<'_, Opt<lean::DefEqContext>>)>,
) -> R<Obj<lean::PostponedEntry>> {
    let (reference, context) = match entry.origin.as_ref() {
        PostponedOrigin::Lean { reference, context } => (reference.clone(), context.clone()),
        PostponedOrigin::Native { reference, context } => {
            let reference = caller.map_or_else(
                || syntax::to_lean_owned(&mut rt.host, reference),
                |(reference, _)| reference.to_owned(),
            );
            let context = match context {
                Some(ctx) => {
                    let lctx = state::lean_lctx(rt, ctx.local)?;
                    let insts = state::lean_insts(rt, ctx.local)?;
                    let lhs = super::boundary::lean_expr(&mut rt.host, ctx.lhs);
                    let rhs = super::boundary::lean_expr(&mut rt.host, ctx.rhs);
                    Obj::<Opt<lean::DefEqContext>>::some(Obj::<lean::DefEqContext>::new(lhs, rhs, lctx, insts))
                }
                None => caller.map_or_else(Obj::<Opt<lean::DefEqContext>>::none, |(_, context)| context.to_owned()),
            };
            (reference, context)
        }
    };
    let lhs = handles::level(&mut rt.host, entry.lhs);
    let rhs = handles::level(&mut rt.host, entry.rhs);
    Ok(Obj::<lean::PostponedEntry>::new(reference, lhs, rhs, context))
}

impl<C: Core> super::super::Elab<C> {
    pub(in crate::elab) fn universe_constraint_reference(&mut self, entry: &Postponed) -> crate::meta::R<crate::syntax::Syntax> {
        match entry.origin.as_ref() {
            PostponedOrigin::Native { reference, .. } => Ok(reference.clone()),
            PostponedOrigin::Lean { reference, .. } => {
                let mut meta = Meta::enter(self).expect("a Lean universe constraint has a runtime");
                syntax::of_lean(&mut meta.rt.host, reference.borrow().erase()).map_err(|e| crate::meta::Ex::error(e.0))
            }
        }
    }
}

pub(super) fn read_state<C: Core>(rt: &mut Rt<MetaHost<C>>, state: Ref<'_, StRef<lean::MetaState>>) -> R<(Option<(Obj, Vec<Postponed>)>, Vec<Postponed>)> {
    let Some(entries) = state.with_value(rt, |saved| {
        let entries = saved.postponed();
        (entries.size().small() != Some(0)).then(|| entries.to_owned())
    }) else { return Ok((None, Vec::new())) };
    if let Some((cached_obj, cached_vec)) = &rt.host.sync.postponed_cache && cached_obj.borrow().same(entries.borrow().erase()) {
        return Ok((Some((cached_obj.clone(), cached_vec.clone())), cached_vec.clone()));
    }
    let arr = lean_rt::calls::postponed_to_array(rt, entries.borrow())?;
    let decoded = decode(rt, arr.borrow())?;
    let raw = entries.erase();
    rt.host.sync.postponed_cache = Some((raw.clone(), decoded.clone()));
    Ok((Some((raw, decoded.clone())), decoded))
}

pub(super) fn write_state<C: Core>(
    rt: &mut Rt<MetaHost<C>>, state: Ref<'_, StRef<lean::MetaState>>, entries: &[Postponed],
    entry_postponed: Option<&(Obj, Vec<Postponed>)>,
    core_ctx: Ref<'_, lean::CoreContext>, meta_ctx: Ref<'_, lean::MetaContext>,
) -> R<()> {
    if entries.is_empty() && state.with_value(rt, |saved| saved.postponed().size().small() == Some(0)) {
        return Ok(());
    }
    if let Some((orig_obj, orig_vec)) = entry_postponed
        && entries.len() == orig_vec.len()
        && entries.iter().zip(orig_vec).all(|(a, b)| a.lhs == b.lhs && a.rhs == b.rhs && Rc::ptr_eq(&a.origin, &b.origin))
        && state.with_value(rt, |saved| saved.postponed().erase().same(orig_obj.borrow()))
    {
        return Ok(());
    }
    let reference = if entries.iter().any(|entry| matches!(entry.origin.as_ref(), PostponedOrigin::Native { .. })) {
        Some(lean_rt::calls::core_reference(rt, core_ctx)?)
    } else {
        None
    };
    let encoded = encode(rt, entries, reference.as_ref().map(|reference| (reference.borrow(), meta_ctx.def_eq_ctx())))?;
    let value = lean_rt::calls::postponed_from_array(rt, encoded.borrow())?;
    rt.host.sync.postponed_cache = if entries.is_empty() { None } else { Some((value.clone().erase(), entries.to_vec())) };
    state.modify(rt, |old| {
        let mut updated = old.into_mut();
        updated.set_postponed(value);
        (updated.into_obj(), ())
    })?;
    Ok(())
}
