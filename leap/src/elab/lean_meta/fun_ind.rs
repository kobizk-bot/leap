//! Re-entry for source-defined functional principles. Imported recursion metadata stays in Lean's extension states.
#![forbid(unsafe_code)]
use crate::elab::lean_meta::lend::Lend as _;
use super::{MetaHost, env};
use super::syntax::{lean_name_owned, native_name_ref};
use crate::core::Core;
use crate::env::Kind;
use crate::meta::{Ctx, Transparency};
use lean_rt::interp::{R, Rt};
use lean_rt::obj::{Obj, Ref};
use lean_rt::typed::Erased;
use lean_rt::view::{IoResult, Opt, StRef};
use lean_rt::views as lean;

// `getFunInduct? (unfolding) (cases) (declName)` and the Core context, state reference and world.
fn get_fun_induct_in<C: Core>(
    rt: &mut Rt<MetaHost<C>>, unfolding: bool, cases: bool, name: Obj<lean::Name>,
    cctx: Ref<lean::CoreContext>, csref: Ref<StRef<lean::CoreState>>, world: Erased,
) -> R<Obj<IoResult<Opt<lean::Name>>>> {
    let native_name = native_name_ref(&mut rt.host, name.borrow());
    let state = csref.get_owned();
    let hidden = env::hidden(rt, super::env::Env::of(state.borrow().env())?, native_name);
    drop(state);
    if hidden {
        return Ok(Obj::<IoResult<Opt<lean::Name>>>::ok(Obj::none()));
    }
    let cases_enabled = cases;
    let native = {
        let e = rt.elab();
        e.m.find(native_name).is_some_and(|c| !c.unsafe_ && matches!(c.kind, Kind::Def { .. }))
            && (cases_enabled || e.command.definitions.rec_eqn_infos.contains_key(&native_name))
    };
    if !native {
        // Lean's imported extension lookup also performs reserved-name actions.
        return rt.fallback_fn((unfolding, cases, name, cctx, csref, world));
    }
    let suffix = match (cases_enabled, unfolding) {
        (false, false) => "induct",
        (false, true) => "induct_unfolding",
        (true, false) => "fun_cases",
        (true, true) => "fun_cases_unfolding",
    };
    super::boundary::decl_ngen_from_core(&mut rt.host, csref)?;
    let (principle, added, replays, success) = super::boundary::for_core_state(rt, csref, |rt| {
        let e = rt.elab();
        let principle = e.m.st().names.str(native_name, suffix);
        let consts = e.effects.consts.len();
        let aux = e.aux_decls.len();
        let replayed = e.replayed.len();
        let saved_ctx = e.m.lctx();
        let saved_transparency = e.m.transparency();
        e.m.set_lctx(Ctx(0));
        e.m.set_transparency(Transparency::Default);
        let saved_level_depth = e.m.enter_depth();
        let result = e.realize_reserved(principle);
        e.m.exit_depth(saved_level_depth);
        e.m.set_lctx(saved_ctx);
        e.m.set_transparency(saved_transparency);
        let mut added: Vec<_> = e.effects.consts[consts..].iter().map(|c| c.name).collect();
        added.extend(e.aux_decls[aux..].iter().map(|c| c.name));
        let replays: Vec<_> = { let at = replayed.min(e.replayed.len()); e.replayed.drain(at..).collect() };
        (principle, added, replays, result.is_ok() && e.m.find(principle).is_some())
    })?;
    super::boundary::decl_ngen_to_core(rt, csref)?;
    env::added_constants(rt, &added, csref)?;
    env::replayed_constants(rt, &replays, csref)?;
    let result = if success { Obj::some(lean_name_owned(&mut rt.host, principle)) } else { Obj::none() };
    Ok(Obj::<IoResult<Opt<lean::Name>>>::ok(result))
}

lean_rt::prim! {
    /// `getFunInduct? (unfolding) (cases) (declName)` in `CoreM`.
    fn get_fun_induct[C: Core](rt: MetaHost<C>) for lean_rt::overrides::GetFunInduct => (unfolding, cases, name, cctx, csref, world) -> Obj<IoResult<Opt<lean::Name>>> {
        get_fun_induct_in(rt, unfolding, cases, name, cctx, csref, world)
    }
}

pub(super) fn register<C: Core>(rt: &mut Rt<MetaHost<C>>) {
    rt.over_sig(get_fun_induct::<C>());
}
