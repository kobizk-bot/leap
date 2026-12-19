//! Re-entry for the declarations Lean realizes on demand (reserved names and unfolding equations): the native
//! elaborator holds the recursion metadata of the build's own modules, which Lean's extension states lack.
#![forbid(unsafe_code)]
use crate::elab::lean_meta::lend::Lend as _;
use super::MetaHost;
use super::syntax::{lean_name_owned, native_name_ref};
use crate::core::Core;
use crate::name::Name;
use lean_rt::interp::{R, Rt};
use lean_rt::obj::*;
use lean_rt::view::{Array, IoResult, Opt, StRef};

impl<C: Core> crate::elab::Elab<C> {
    /// Pass a live module's equation query to the same registry Lean code uses.
    pub(in crate::elab) fn registered_eqns(&mut self, name: Name) -> Option<crate::meta::R<Option<Vec<Name>>>> {
        let reference = self.get_ref().clone();
        let mut meta = super::Meta::enter(self).filter(|_| super::file_build())?;
        let rt = &mut meta.rt;
        let result = super::messages::run_frame(rt, &reference, crate::meta::Ctx(0), &[], |rt, spec| {
            let name = super::syntax::lean_name_owned(&mut rt.host, name);
            lean_rt::calls::query_eqns(rt, spec, name, lean_rt::typed::Erased)
        }).map(|out| out.borrow().get().map(|names| names.iter().map(|n| super::syntax::native_name_ref(&mut rt.host, n)).collect()));
        drop(meta);
        Some(result)
    }
}

/// `f` in the caller's Core context and state, the constants it adds published to Lean's environment.
pub(super) fn realize<C: Core, T>(rt: &mut Rt<MetaHost<C>>, ctx: Ref<'_, lean_rt::views::CoreContext>, csref: Ref<'_, lean_rt::view::StRef<lean_rt::views::CoreState>>, f: impl FnOnce(&mut crate::elab::Elab<C>) -> crate::meta::R<T>) -> R<crate::meta::R<T>> {
    // `realizeConst` reports the realization's messages at the caller's reference (`setAllDiagRanges` at `getRef`).
    let reference = lean_rt::calls::core_reference(rt, ctx)?;
    let reference = super::syntax::of_lean(&mut rt.host, reference.borrow().erase())?;
    // Marked in the caller's environment, after what it went back from left (`with_core`).
    let mut marks = (0, 0, 0);
    let r = super::options::with_core(rt, ctx, csref, |e| {
        marks = (e.effects.consts.len(), e.aux_decls.len(), e.replayed.len());
        let saved_ctx = e.m.lctx();
        let saved_transparency = e.m.transparency();
        let saved_reference = reference.head_pos().map(|_| e.replace_ref(reference.clone()));
        e.m.set_lctx(crate::meta::Ctx(0));
        e.m.set_transparency(crate::meta::Transparency::Default);
        let saved_level_depth = e.m.enter_depth();
        let r = f(e);
        e.m.exit_depth(saved_level_depth);
        e.m.set_lctx(saved_ctx);
        e.m.set_transparency(saved_transparency);
        if let Some(outer) = saved_reference { e.replace_ref(outer); }
        r
    })?;
    let (consts, aux, replayed) = marks;
    let added: Vec<Name> = {
        let e = rt.elab();
        let mut added: Vec<Name> = e.effects.consts[consts..].iter().map(|c| c.name).collect();
        added.extend(e.aux_decls[aux..].iter().map(|c| c.name));
        added
    };
    super::env::added_constants(rt, &added, csref)?;
    // What the realizations found made already, in the caller's environment too (`realizeConst`'s replay).
    let replays: Vec<Name> = { let e = rt.elab(); let at = replayed.min(e.replayed.len()); e.replayed.drain(at..).collect() };
    super::env::replayed_constants(rt, &replays, csref)?;
    Ok(r)
}

type CoreRef<'a> = Ref<'a, StRef<lean_rt::views::CoreState>>;
type LName = lean_rt::views::Name;

/// The `IO` result of an engine query that gives a name or none.
fn name_result<C: Core>(rt: &mut Rt<MetaHost<C>>, r: crate::meta::R<Option<Name>>) -> R<Obj<IoResult<Opt<LName>>>> {
    match r {
        Ok(n) => Ok(Obj::<IoResult<_>>::ok(match n {
            Some(n) => Obj::some(lean_name_owned(&mut rt.host, n)),
            None => Obj::none(),
        })),
        Err(x) => super::boundary::ex_result(rt, x),
    }
}

/// The `IO` result of an engine query that gives names or none.
fn names_result<C: Core>(rt: &mut Rt<MetaHost<C>>, r: crate::meta::R<Option<Vec<Name>>>) -> R<Obj<IoResult<Opt<Array<LName>>>>> {
    match r {
        Ok(Some(names)) => {
            let names: Vec<_> = names.into_iter().map(|name| lean_name_owned(&mut rt.host, name)).collect();
            Ok(Obj::<IoResult<_>>::ok(Obj::some(Obj::array_of(names.into_iter()))))
        }
        Ok(None) => Ok(Obj::<IoResult<_>>::ok(Obj::none())),
        Err(x) => super::boundary::ex_result(rt, x),
    }
}

lean_rt::prim! {
    /// `executeReservedNameAction (name)` in `CoreM`: the native realization of a name the native elaborator reserves,
    /// Lean's registered actions for any other. A realization a branch the caller's environment left made is replayed
    /// into it, as `realizeConst` replays its memo.
    fn execute_reserved_name_action[C: Core](rt: MetaHost<C>) for lean_rt::overrides::ExecuteReservedNameAction => (lname, cctx, csref, w) -> Obj<IoResult<Any>> {
        let name = native_name_ref(&mut rt.host, lname.borrow());
        let core_env = super::boundary::state_env(csref);
        let checked_env = super::env::Env::of(core_env.borrow())?;
        if !super::env::elaborates_natively(rt, checked_env) {
            drop(core_env);
            return rt.fallback_fn((lname, cctx, csref, w));
        }
        if let Some(made) = rt.elab().realization_of(name) && super::env::hidden(rt, checked_env, name) {
            drop(core_env);
            super::layers::prepare_caller(rt, csref)?;
            super::env::replayed_constants(rt, &made, csref)?;
            publish_congr_kinds(rt, csref, name)?;
            {
                let e = rt.elab();
                e.note_realized(name);
                for &c in made.iter() { e.note_realized(c); }
            }
            super::env::advance_decl_ngen(rt, csref)?;
            return Ok(Obj::<IoResult<_>>::ok(Obj::scalar(0)));
        }
        let native = {
            let e = rt.elab();
            e.m.find(name).is_none() && e.reserved_name(name).is_some()
        };
        let parent = rt.elab().m.st_ref().names.prefix(name);
        if !native || super::env::hidden(rt, checked_env, parent) {
            drop(core_env);
            return rt.fallback_fn((lname, cctx, csref, w));
        }
        drop(core_env);
        match realize(rt, cctx, csref, |e| e.realize_reserved(name))? {
            Ok(()) => {
                publish_congr_kinds(rt, csref, name)?;
                Ok(Obj::<IoResult<_>>::ok(Obj::scalar(0)))
            }
            Err(x) => super::boundary::ex_result(rt, x),
        }
    }
}

/// Lean code that asks for a congruence theorem (`mkCongrSimpForConst?`, `mkHCongrWithArityForConst?`) reads its
/// argument kinds from `congrKindsExt` next: the reserved-name action's `modifyEnv` in the caller's environment, for a
/// theorem realized now or replayed.
fn publish_congr_kinds<C: Core>(rt: &mut Rt<MetaHost<C>>, csref: CoreRef<'_>, name: Name) -> R<()> {
    // `congrKindsExt` holds exactly the congruence theorems' kinds: a name it has no entry for needs none published.
    let Some(kinds) = rt.elab().m.info().congr_kinds.get(&name) else { return Ok(()) };
    super::env::publish_congr_kinds(rt, csref, name, &kinds)
}

/// Whether a native unfolding query of `name` runs natively in the calling environment, including the declarations
/// that the pointwise and constant equations realize on this branch.
fn unfolds_natively<C: Core>(rt: &mut Rt<MetaHost<C>>, name: Name, csref: CoreRef<'_>) -> bool {
    csref.with_value(rt, |st| {
        let env = super::env::Env::lean(st.env());
        super::env::elaborates_natively(rt, env) && !super::env::hidden(rt, env, name)
    }) && rt.elab().m.find(name).is_some()
}

/// Whether the engine answers an equation query of `name` in the caller's environment.
fn eqns_natively<C: Core>(rt: &mut Rt<MetaHost<C>>, name: Name, csref: CoreRef<'_>) -> bool {
    super::file_build() && csref.with_value(rt, |st| {
        let env = super::env::Env::lean(st.env());
        super::env::elaborates_natively(rt, env) && !super::env::hidden(rt, env, name)
    })
}

lean_rt::prim! {
    /// `getUnfoldEqnFor? (declName) (nonRec)` in `MetaM`.
    fn get_unfold_eqn_for[C: Core](rt: MetaHost<C>) for lean_rt::overrides::MetaGetUnfoldEqnFor => (lname, non_rec, ctx, sref, cctx, csref, w) -> Obj<IoResult<Opt<LName>>> {
        let name = native_name_ref(&mut rt.host, lname.borrow());
        if !unfolds_natively(rt, name, csref) {
            return rt.fallback_fn((lname, non_rec, ctx, sref, cctx, csref, w));
        }
        let r = realize(rt, cctx, csref, |e| e.unfold_eqn_for(name, non_rec))?;
        name_result(rt, r)
    }
}

lean_rt::prim! {
    /// `getConstUnfoldEqnFor? (declName)` in `MetaM`.
    fn get_const_unfold_eqn_for[C: Core](rt: MetaHost<C>) for lean_rt::overrides::MetaGetConstUnfoldEqnFor => (lname, ctx, sref, cctx, csref, w) -> Obj<IoResult<Opt<LName>>> {
        let name = native_name_ref(&mut rt.host, lname.borrow());
        if !unfolds_natively(rt, name, csref) {
            return rt.fallback_fn((lname, ctx, sref, cctx, csref, w));
        }
        let r = realize(rt, cctx, csref, |e| e.const_unfold_eqn_for(name))?;
        name_result(rt, r)
    }
}

lean_rt::prim! {
    /// The default `GetEqnsFn`, reached after more recently registered getters.
    fn generate_eqns[C: Core](rt: MetaHost<C>) for lean_rt::overrides::EqnsGetEqnsFor => (lname, ctx, sref, cctx, csref, w) -> Obj<IoResult<Opt<Array<LName>>>> {
        let name = native_name_ref(&mut rt.host, lname.borrow());
        if !eqns_natively(rt, name, csref) {
            return rt.fallback_fn((lname, ctx, sref, cctx, csref, w));
        }
        let r = realize(rt, cctx, csref, |e| e.generate_eqns(name))?;
        names_result(rt, r)
    }
}

lean_rt::prim! {
    /// `getEqnsFor? (declName)` in `MetaM`: the engine's `eqns_for`, which registers what it finds as the equation
    /// theorems `isEqnThm?` reads, for Lean callers as for native ones.
    fn get_eqns_for[C: Core](rt: MetaHost<C>) for lean_rt::overrides::MetaGetEqnsFor => (lname, ctx, sref, cctx, csref, w) -> Obj<IoResult<Opt<Array<LName>>>> {
        let name = native_name_ref(&mut rt.host, lname.borrow());
        if !eqns_natively(rt, name, csref) {
            return rt.fallback_fn((lname, ctx, sref, cctx, csref, w));
        }
        let r = realize(rt, cctx, csref, |e| e.eqns_for(name))?;
        names_result(rt, r)
    }
}

/// `isEqnThm? thm` with the Core state reference `csref`: the definition whose registered equation theorem `thm` is
/// (`eqnsExt`'s `mapInv`, the engine's registry), in an environment the engine's `getEqnsFor?` serves; `None` there
/// for Lean's own reading.
fn eqn_thm_owner<C: Core>(rt: &mut Rt<MetaHost<C>>, thm: Ref<'_, LName>, csref: CoreRef<'_>) -> Option<Option<Name>> {
    if !super::file_build() || !csref.with_value(rt, |st| super::env::elaborates_natively(rt, super::env::Env::lean(st.env()))) {
        return None;
    }
    let thm = native_name_ref(&mut rt.host, thm);
    Some(rt.elab().is_eqn_thm(thm))
}

fn eqn_thm_opt<C: Core>(rt: &mut Rt<MetaHost<C>>, owner: Option<Name>) -> Obj<IoResult<Opt<LName>>> {
    Obj::<IoResult<_>>::ok(match owner {
        Some(n) => Obj::some(lean_name_owned(&mut rt.host, n)),
        None => Obj::none(),
    })
}

lean_rt::prim! {
    /// `isEqnThm? (thmName : @&)` in `CoreM`.
    fn is_eqn_thm_opt[C: Core](rt: MetaHost<C>) for lean_rt::overrides::MetaIsEqnThmOpt => (thm, cctx, csref, w) -> Obj<IoResult<Opt<LName>>> {
        match eqn_thm_owner(rt, thm, csref) {
            Some(owner) => Ok(eqn_thm_opt(rt, owner)),
            None => rt.fallback_fn((thm, cctx, csref, w)),
        }
    }
}

lean_rt::prim! {
    /// `isEqnThm?._redArg (thmName : @&) (csref : @&)`.
    fn is_eqn_thm_opt_red[C: Core](rt: MetaHost<C>) for lean_rt::overrides::MetaIsEqnThmOptRedArg => (thm, csref, w) -> Obj<IoResult<Opt<LName>>> {
        match eqn_thm_owner(rt, thm, csref) {
            Some(owner) => Ok(eqn_thm_opt(rt, owner)),
            None => rt.fallback_fn((thm, csref, w)),
        }
    }
}

lean_rt::prim! {
    /// `isEqnThm (thmName : @&)` in `CoreM`.
    fn is_eqn_thm_bool[C: Core](rt: MetaHost<C>) for lean_rt::overrides::MetaIsEqnThm => (thm, cctx, csref, w) -> Obj<IoResult<Any>> {
        match eqn_thm_owner(rt, thm, csref) {
            Some(owner) => Ok(Obj::<IoResult<_>>::ok(Obj::bool_of(owner.is_some()).erase())),
            None => rt.fallback_fn((thm, cctx, csref, w)),
        }
    }
}

lean_rt::prim! {
    /// `isEqnThm._redArg (thmName : @&) (csref : @&)`.
    fn is_eqn_thm_bool_red[C: Core](rt: MetaHost<C>) for lean_rt::overrides::MetaIsEqnThmRedArg => (thm, csref, w) -> Obj<IoResult<Any>> {
        match eqn_thm_owner(rt, thm, csref) {
            Some(owner) => Ok(Obj::<IoResult<_>>::ok(Obj::bool_of(owner.is_some()).erase())),
            None => rt.fallback_fn((thm, csref, w)),
        }
    }
}

lean_rt::prim! {
    /// `isReservedName (env) (name)`: a name the native elaborator reserves, or one Lean's registered predicates
    /// reserve.
    fn is_reserved_name[C: Core](rt: MetaHost<C>) for lean_rt::overrides::IsReservedName => (env, lname) -> bool {
        if !rt.host.formatting_message {
            return reserved_in(rt, env, lname);
        }
        let key = (env.borrow().addr(), state_of(rt.elab()), lean_rt::name::NameKey::of(lname.borrow()));
        if let Some(&r) = rt.host.reserved_in_format.answers.get(&key) {
            return Ok(r);
        }
        let held = env.clone().erase();
        let r = reserved_in(rt, env, lname)?;
        let memo = &mut rt.host.reserved_in_format;
        memo.envs.entry(key.0).or_insert(held);
        memo.answers.insert(key, r);
        Ok(r)
    }
}

/// `isReservedName`'s answers while a message is formatted, by environment (held, so that its address stays its own),
/// the elaboration state they read ([`state_of`]) and name. A message's pretty-printing asks about the same names many
/// times (`unresolveNameGlobal`'s candidates). Each task has its own, emptied when its message is formatted.
#[derive(Default)]
pub(super) struct ReservedInFormat {
    answers: rustc_hash::FxHashMap<(usize, ReservedState, lean_rt::name::NameKey), bool>,
    envs: rustc_hash::FxHashMap<usize, Obj>,
}

/// What of the elaboration state an `isReservedName` answer reads besides its environment and name: the running
/// realization's owner (1 + its name, 0 for none) and visibility cutoff, and sizes that change with the rest: the
/// realizations running and the constants and realizations made so far.
type ReservedState = [usize; 7];

fn state_of<C: Core>(e: &crate::elab::Elab<C>) -> ReservedState {
    [e.realizing.last().map_or(0, |n| n.0 as usize + 1), e.realizing_env_len.last().copied().unwrap_or(0), e.realizing.len(),
        e.m.env().len(), e.realized_consts.len(), e.branch_realized.len(), e.async_realized.len()]
}

/// `isReservedName env name`: a name the native elaborator reserves, or one Lean's registered predicates reserve.
fn reserved_in<C: Core>(rt: &mut Rt<MetaHost<C>>, env: Obj<Any>, lname: Obj<lean_rt::views::Name>) -> R<bool> {
    let name = native_name_ref(&mut rt.host, lname.borrow());
    let parent = rt.elab().m.st_ref().names.prefix(name);
    if rt.elab().reserved_name(name).is_some() && !super::env::hidden(rt, super::env::Env::of(env.borrow())?, parent) {
        return Ok(true);
    }
    rt.fallback_fn((env, lname))
}

pub(super) fn register<C: Core>(rt: &mut Rt<MetaHost<C>>) {
    rt.over_sig(is_reserved_name::<C>());
    rt.over_sig(execute_reserved_name_action::<C>());
    rt.over_sig(get_const_unfold_eqn_for::<C>());
    rt.over_sig(get_unfold_eqn_for::<C>());
    rt.over_sig(generate_eqns::<C>());
    rt.over_sig(get_eqns_for::<C>());
    rt.over_sig(is_eqn_thm_opt::<C>());
    rt.over_sig(is_eqn_thm_opt_red::<C>());
    rt.over_sig(is_eqn_thm_bool::<C>());
    rt.over_sig(is_eqn_thm_bool_red::<C>());
}
