//! What the environment of Lean code has beyond the module's, in force for a native run the Lean code calls
//! (`evalTactic`, `elabTerm`, `synthInstance`, …): the entries Lean code added to the extensions, global, scoped or
//! local, and the instance view (`Leap.envOverlay`, `instances::view_change`). The native elaborator's
//! records and scope come back when the run returns, whatever it returns.
#![forbid(unsafe_code)]
use crate::elab::lean_meta::lend::Lend as _;
use super::{env::State, MetaHost};
use crate::core::{Core, EntriesSaved};
use crate::info::Red;
use crate::name::Name;
use lean_rt::{calls, interp::{R, Rt, Trap}, obj::*, typed::Erased, view::{Array, Nat, Prod, StRef, Str}};
use lean_rt::views as lean;
use rustc_hash::{FxHashMap, FxHashSet};
use std::rc::Rc;

type H<C> = MetaHost<C>;

pub(super) const UNIFICATION_HINT_EXTENSION: &str = "Lean.Meta.unificationHintExtension";
const REDUCIBILITY_SCOPE_EXTENSION: &str = "reducibilityExtra";

/// The calling environments whose additions the cache holds, at most.
const CACHED: usize = 16;

/// Environment records and scoped extension views in force for a callback.
pub(super) struct Additions {
    /// Highest mode whose relevant extensions were inspected to produce this entry.
    computed: Mode,
    /// `None` when computed for a mode (`Synth` / `DefEq`) that does not use simp sets.
    simp_records: Option<Rc<[crate::record::Record]>>,
    /// Newly erased declaration origins `(set, decl, inv)` in simp sets (`None` for `Synth` / `DefEq`).
    simp_erased: Option<Rc<[(Name, Name, bool)]>>,
    defeq_tags: Rc<[(bool, Name)]>,
    defeq_records: Vec<crate::record::Record>,
    synth_records: Vec<crate::record::Record>,
    other_records: Vec<crate::record::Record>,
    instances: Option<std::sync::Arc<crate::info::InstanceViewChange>>,
    hints: Option<crate::info::UnificationHintView>,
    reducibility: Vec<(Name, Red)>,
}

impl Additions {
    #[inline]
    fn is_empty_for(&self, mode: Mode) -> bool {
        let simp_empty = mode != Mode::All || (
            self.simp_records.as_deref().is_none_or(<[_]>::is_empty)
            && self.simp_erased.as_deref().is_none_or(<[_]>::is_empty)
            && self.defeq_tags.is_empty()
        );
        let other_empty = match mode {
            Mode::DefEq => self.defeq_records.is_empty(),
            Mode::Synth => self.synth_records.is_empty(),
            Mode::All => self.other_records.is_empty(),
        };
        let inst_empty = mode == Mode::DefEq || self.instances.is_none();
        simp_empty && other_empty && inst_empty && self.hints.is_none() && self.reducibility.is_empty()
    }
}

type StateKey = (Vec<(usize, Option<State>)>, Vec<(usize, Option<State>)>, usize, usize, Mode);

#[derive(Clone, Copy)]
struct ActiveOverlay {
    env0_addr: usize,
    exts_addr: usize,
    epoch: usize,
    mode: Mode,
    stamp: (u64, u64, u64, usize, usize),
}

/// The additions of the latest calling environments (each retained), all of the same module environment.
#[derive(Default)]
pub(super) struct Cache {
    module_env: Option<State>,
    entries: Vec<(State, usize, Rc<Additions>)>,
    active_stack: Vec<ActiveOverlay>,
    /// Cached `persistentEnvExtensionsRef` length and `ext_idx -> (name_text, name_obj)`.
    pext_len: usize,
    pext_names: FxHashMap<usize, (String, State)>,
    /// `pext_len` at which `simp_set_*` and `simproc_idx_set` were last refreshed.
    simp_catalog_len: usize,
    /// Cached simp-set extension indices, `attr_name -> ext_idx`, and `ext_idx -> (attr_name, PersistentEnvExtension)`,
    /// refreshed lazily on `Mode::All` whenever `pext_len` has grown since `simp_catalog_len`.
    simp_set_indices: Vec<usize>,
    simp_set_idx_set: FxHashSet<usize>,
    simp_set_by_name: FxHashMap<Name, usize>,
    simp_set_exts: FxHashMap<usize, (Name, State)>,
    /// Cached simproc extension indices from `Simp.simprocExtensionMapRef`, refreshed whenever `pext_len` grows.
    simproc_idx_set: FxHashSet<usize>,
    /// Cached simp-set diffs `(records, erased)` against `module_env`, keyed by `(ext_idx, caller_state)`.
    simp_diffs: FxHashMap<(usize, Option<State>), (Rc<[crate::record::Record]>, Rc<[(Name, Name, bool)]>)>,
    /// Cached overlay additions against `module_env` keyed by relevant extension states (ordinary versions, no new logs).
    by_states: FxHashMap<StateKey, Rc<Additions>>,
}

/// The native elaborator's state an `enter` replaced, and how many auxiliary registrations it had, for `leave`.
pub(super) struct Entered(Option<(EntriesSaved, usize)>);

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub(super) enum Mode {
    All,
    /// Instance synthesis and application building: needs instances/defeq/hints/reducibility/other, never simp sets.
    Synth,
    /// Definitional equality: needs defeq/hints/reducibility/other, never simp sets or instances.
    DefEq,
}

impl Mode {
    #[inline(always)]
    fn covers(self, needed: Mode) -> bool {
        match (self, needed) {
            (Mode::All, _) => true,
            (Mode::Synth, Mode::Synth | Mode::DefEq) => true,
            (Mode::DefEq, Mode::DefEq) => true,
            _ => false,
        }
    }
}

/// Bring what `env` (borrowed) has beyond the module environment into force for a native run.
pub(super) fn enter<C: Core>(rt: &mut Rt<H<C>>, env: Ref<'_>) -> R<Entered> {
    enter_mode(rt, env, Mode::All)
}

fn enter_mode<C: Core>(rt: &mut Rt<H<C>>, env: Ref<'_>, mode: Mode) -> R<Entered> {
    let _meter = super::meters::enter(super::meters::Kind::Overlay);
    let module = rt.elab().module;
    if !rt.host.exts.envs.contains_key(&module.0) {
        let checked = super::env::Env::of(env)?;
        if rt.host.exts.matches_module_base(checked) {
            return Ok(Entered(None));
        }
    }
    let env0 = super::env::environment(rt, module)?;
    if env.same(env0.ref_handle()) {
        return Ok(Entered(None));
    }
    let checked0 = super::env::Env::of(env0.ref_handle())?;
    let checked = super::env::Env::of(env)?;
    let has_retired = rt.host.exts.has_retired();
    if checked.exts().same(checked0.exts()) && (!has_retired || checked.epoch() == checked0.epoch()) {
        return Ok(Entered(None));
    }
    let env0_addr = env0.ref_handle().addr();
    let exts_addr = checked.exts().addr();
    let epoch = if has_retired { checked.epoch() } else { 0 };
    if let Some(top) = rt.host.overlays.active_stack.last().copied()
        && top.env0_addr == env0_addr
        && top.exts_addr == exts_addr
        && top.epoch == epoch
        && top.mode.covers(mode)
        && rt.elab().m.overlay_stamp() == top.stamp
    {
        return Ok(Entered(None));
    }
    let need_simp = mode == Mode::All;
    let additions = additions(rt, env0, env, checked, has_retired, mode)?;
    if additions.is_empty_for(mode) {
        return Ok(Entered(None));
    }
    let empty_simp: Rc<[crate::record::Record]> = Rc::from([]);
    let empty_defeq_tags: Rc<[(bool, Name)]> = Rc::from([]);
    let simp = if need_simp { additions.simp_records.as_ref().unwrap_or(&empty_simp) } else { &empty_simp };
    let simp_erased: &[(Name, Name, bool)] = if need_simp {
        additions.simp_erased.as_deref().unwrap_or(&[])
    } else {
        &[]
    };
    let defeq_tags = if mode == Mode::All { &additions.defeq_tags } else { &empty_defeq_tags };
    let other = match mode {
        Mode::DefEq => &additions.defeq_records,
        Mode::Synth => &additions.synth_records,
        Mode::All => &additions.other_records,
    };
    let instances = if mode == Mode::DefEq { None } else { additions.instances.as_ref() };
    let e = rt.elab();
    let aux = e.aux_restore.len();
    let saved = e.m.enter_entries(simp, defeq_tags, simp_erased, other,
        instances, additions.hints.as_ref(), &additions.reducibility);
    let stamp = e.m.overlay_stamp();
    rt.host.overlays.active_stack.push(ActiveOverlay { env0_addr, exts_addr, epoch, mode, stamp });
    Ok(Entered(Some((saved, aux))))
}

/// Fast check before cloning `env` or calling `env::environment`: when `csref`'s environment has no extension
/// changes relative to the module's environment (whether `exts.envs` is populated or not), or is already covered by
/// the active overlay, returns `true` with zero reference-count operations and without constructing `env0`.
#[inline]
fn unchanged_or_covered<C: Core>(rt: &Rt<H<C>>, csref: Ref<'_, StRef<lean::CoreState>>, mode: Mode) -> bool {
    if rt.host.exts.has_forwarded() {
        return false;
    }
    let module = rt.host.elab_ref().module;
    let has_retired = rt.host.exts.has_retired();
    let Some(env0) = rt.host.exts.envs.get(&module.0) else {
        return csref.with_value(rt, |st| {
            super::env::Env::of(st.env()).is_ok_and(|checked| rt.host.exts.matches_module_base(checked))
        });
    };
    let env0_ref = env0.ref_handle();
    csref.with_value(rt, |st| {
        let env = st.env();
        if env.same(env0_ref) {
            return true;
        }
        let Ok(checked0) = super::env::Env::of(env0_ref) else { return false };
        let Ok(checked) = super::env::Env::of(env) else { return false };
        if checked.exts().same(checked0.exts()) && (!has_retired || checked.epoch() == checked0.epoch()) {
            return true;
        }
        let epoch = if has_retired { checked.epoch() } else { 0 };
        if rt.host.overlays.active_stack.last().is_some_and(|top| {
            top.env0_addr == env0_ref.addr()
                && top.exts_addr == checked.exts().addr()
                && top.epoch == epoch
                && top.mode.covers(mode)
                && rt.host.elab_ref().m.overlay_stamp() == top.stamp
        }) {
            return true;
        }
        rt.host.overlays.module_env.as_ref().is_some_and(|m| m.ref_handle().same(env0_ref))
            && rt.host.overlays.entries.iter().any(|(ex, ep, a)| {
                *ep == epoch && ex.ref_handle().same(checked.exts())
                    && a.computed.covers(mode) && a.is_empty_for(mode)
            })
    })
}

pub(super) fn enter_defeq_core<C: Core>(rt: &mut Rt<H<C>>, csref: Ref<'_, StRef<lean::CoreState>>) -> R<Entered> {
    if unchanged_or_covered(rt, csref, Mode::DefEq) {
        return Ok(Entered(None));
    }
    let env = super::boundary::state_env(csref);
    enter_mode(rt, env.borrow(), Mode::DefEq)
}

/// Bring back the native elaborator's state `enter` replaced.
pub(super) fn leave<C: Core>(rt: &mut Rt<H<C>>, entered: Entered) {
    if entered.0.is_none() {
        return;
    }
    let _meter = super::meters::enter(super::meters::Kind::Overlay);
    if let Some((saved, aux)) = entered.0 {
        rt.host.overlays.active_stack.pop();
        // The auxiliary declarations' registrations the native run made (a matcher's, sparse cases', reducibility)
        // stay with them.
        let e = rt.elab();
        let made = e.aux_registrations(aux);
        e.m.exit_entries(saved);
        e.restore_aux_registrations(made);
    }
}

/// Run `f` with what `env` has beyond the module environment in force, on every way out of `f`.
/// Drops `env` before `f` runs so `f` does not see an extra reference on the caller's environment.
pub(super) fn with<C: Core, T>(rt: &mut Rt<H<C>>, env: Obj, f: impl FnOnce(&mut Rt<H<C>>) -> R<T>) -> R<T> {
    with_mode(rt, env, Mode::All, f)
}

pub(super) fn with_core<C: Core, T>(rt: &mut Rt<H<C>>, csref: Ref<'_, StRef<lean::CoreState>>, f: impl FnOnce(&mut Rt<H<C>>) -> R<T>) -> R<T> {
    with_mode_core(rt, csref, Mode::All, f)
}

pub(super) fn with_synth_core<C: Core, T>(rt: &mut Rt<H<C>>, csref: Ref<'_, StRef<lean::CoreState>>, f: impl FnOnce(&mut Rt<H<C>>) -> R<T>) -> R<T> {
    with_mode_core(rt, csref, Mode::Synth, f)
}

pub(super) fn with_defeq_core<C: Core, T>(rt: &mut Rt<H<C>>, csref: Ref<'_, StRef<lean::CoreState>>, f: impl FnOnce(&mut Rt<H<C>>) -> R<T>) -> R<T> {
    with_mode_core(rt, csref, Mode::DefEq, f)
}

#[inline]
fn with_mode_core<C: Core, T>(rt: &mut Rt<H<C>>, csref: Ref<'_, StRef<lean::CoreState>>, mode: Mode, f: impl FnOnce(&mut Rt<H<C>>) -> R<T>) -> R<T> {
    if unchanged_or_covered(rt, csref, mode) {
        return f(rt);
    }
    let env = super::boundary::state_env(csref);
    with_mode(rt, env, mode, f)
}

fn with_mode<C: Core, T>(rt: &mut Rt<H<C>>, env: Obj, mode: Mode, f: impl FnOnce(&mut Rt<H<C>>) -> R<T>) -> R<T> {
    let entered = enter_mode(rt, env.borrow(), mode)?;
    drop(env);
    let r = f(rt);
    leave(rt, entered);
    r
}

/// Extensions that `Mode::DefEq` (`whnf`, `inferType`, `isDefEq`, `isProp`, `isProof`) can observe.
fn is_defeq_overlay_ext(name: &str) -> bool {
    matches!(name,
        "Lean.classExtension"
        | "Lean.Elab.Structural.eqnInfoExt"
        | "Lean.Elab.WF.eqnInfoExt"
        | "Lean.Elab.PartialFixpoint.eqnInfoExt"
        | "Lean.Meta.unificationHintExtension"
        | "reducibilityExtra"
        | "reducibilityCore"
        | "Lean.matchPatternAttr"
        | "Lean.Meta.Match.Extension.extension"
        | "_private.Lean.Meta.Constructions.SparseCasesOn.0.Lean.Meta.sparseCasesOnInfoExt"
        | "recExt"
        | "Lean.auxRecExt"
    )
}

/// Extensions that `Mode::Synth` (`synthInstance`, `synthPending`, `mkAppM`) can observe.
fn is_synth_overlay_ext(name: &str, file_build: bool) -> bool {
    if is_defeq_overlay_ext(name) {
        return true;
    }
    if file_build && name == "_private.Lean.ExtraModUses.0.Lean.extraModUses" {
        return false;
    }
    matches!(name,
        "Lean.Meta.instanceExtension"
        | "Lean.Meta.defaultInstanceExtension"
        | "_private.Lean.ExtraModUses.0.Lean.extraModUses"
        | "Lean.indirectModUseExt"
        | "Lean.Meta.coeExt"
        | "Lean.Meta.coeDeclAttr"
    )
}

/// Extensions that `Leap.envOverlay` / `overlay::additions` read and that have an effect in `Meta::apply_entry` or
/// scoped views (excluding simp sets, which `compare` handles, and dynamic simproc sets, which `simproc_idx_set` tracks).
fn is_overlay_relevant_ext(name: &str, file_build: bool) -> bool {
    if is_synth_overlay_ext(name, file_build) {
        return true;
    }
    matches!(name,
        "Lean.Meta.Rfl.reflExt"
        | "Lean.Meta.Monotonicity.monotoneExt"
        | "Lean.Meta.congrExtension"
        | "Lean.aliasExtension"
        | "Lean.Meta.customEliminatorExt"
        | "Lean.Meta.Ext.extExtension"
        | "Lean.Elab.Term.termElabAttribute"
        | "_private.Lean.Namespace.0.Lean.namespacesExt"
        | "Lean.protectedExt"
        | "Lean.Meta.congrKindsExt"
        | "_private.Lean.Meta.MethodSpecs.0.Lean.methodSpecsAttr"
        | "Lean.defeqAttr"
        | "Lean.backwardDefeqAttr"
        | "Lean.Elab.Term.elabAsElim"
        | "Lean.Elab.Term.elabWithoutExpectedTypeAttr"
    )
}

#[inline]
fn is_mode_relevant_ext(mode: Mode, name: &str, file_build: bool) -> bool {
    match mode {
        Mode::DefEq => is_defeq_overlay_ext(name),
        Mode::Synth => is_synth_overlay_ext(name, file_build),
        Mode::All => is_overlay_relevant_ext(name, file_build),
    }
}

/// Whether `r` can be observed by `Mode::DefEq` (`is_def_eq`, `whnf`, `infer_type`).
fn is_defeq_overlay_record(r: &crate::record::Record) -> bool {
    use crate::record::{Record, Tag};
    matches!(r,
        Record::Reducibility { .. }
        | Record::Class { .. }
        | Record::Structure { .. }
        | Record::AuxParentProjection { .. }
        | Record::Projection { .. }
        | Record::NoConfusion { .. }
        | Record::SparseCasesOn { .. }
        | Record::Matcher { .. }
        | Record::StructuralRec { .. }
        | Record::UnificationHint { .. }
        | Record::Tag(Tag::AuxRecursor | Tag::MatchPattern | Tag::Recursive | Tag::WfRec | Tag::PartialFixpoint, _)
    )
}

/// Whether `r` can additionally be observed by `Mode::Synth` (`synthInstance`, `synthPending`, `mkAppM`).
fn is_synth_overlay_record(r: &crate::record::Record) -> bool {
    use crate::record::{Record, Tag};
    is_defeq_overlay_record(r) || matches!(r,
        Record::Instance { .. }
        | Record::DefaultInstance { .. }
        | Record::ExtraModUse { .. }
        | Record::NoIndex { .. }
        | Record::Coe { .. }
        | Record::Tag(Tag::CoeDecl, _)
    )
}

/// Whether `r` has no effect in `Meta::apply_entry`.
fn is_noop_overlay_record(r: &crate::record::Record) -> bool {
    use crate::record::{Record, Tag};
    match r {
        Record::FunIndInfo { .. } | Record::Macro { .. } | Record::DeprecatedArg { .. }
        | Record::GrindSymbolPrio { .. } | Record::GrindEmatch { .. } | Record::GrindExt { .. }
        | Record::GrindCases { .. } | Record::GrindInj { .. } | Record::GrindFunCC { .. }
        | Record::DeclRanges { .. } => true,
        Record::Tag(Tag::Meta | Tag::Noncomputable | Tag::CtorElim | Tag::MatcherLike | Tag::CompletionBlackList, _) => true,
        _ => false,
    }
}

fn sync_catalog<C: Core>(rt: &mut Rt<H<C>>, need_simp: bool) -> R<()> {
    let mut len = rt.host.overlays.pext_len;
    let mut map = std::mem::take(&mut rt.host.overlays.pext_names);
    let _grew = super::env::sync_pext_names(rt, &mut len, &mut map)?;
    rt.host.overlays.pext_len = len;
    rt.host.overlays.pext_names = map;
    if need_simp && (rt.host.overlays.simp_catalog_len != len || rt.host.overlays.simp_set_indices.is_empty()) {
        let sets = calls::simp_sets(rt, Erased)?;
        let sets = super::io_value(rt, sets, "Leap.simpSets")?;
        let mut indices = Vec::with_capacity(sets.borrow().len());
        let mut idx_set = FxHashSet::default();
        let mut by_name = FxHashMap::default();
        let mut exts = FxHashMap::default();
        for set in sets.borrow().iter() {
            let pext = set.snd().ext();
            let idx = pext.to_env_extension().idx().to_machine()
                .ok_or_else(|| Trap("extension index out of range".into()))?;
            let attr = super::syntax::native_name_ref(&mut rt.host, set.fst());
            indices.push(idx);
            idx_set.insert(idx);
            by_name.insert(attr, idx);
            exts.insert(idx, (attr, State::of(pext.erase())));
        }
        let sp_map = calls::simproc_extension_map_ref(rt)?.borrow().get_owned();
        let mut simproc_idx_set = FxHashSet::default();
        for (_, sext) in super::simp::hashmap_entries(sp_map.borrow()) {
            let idx = sext.ext().to_env_extension().idx().to_machine()
                .ok_or_else(|| Trap("extension index out of range".into()))?;
            simproc_idx_set.insert(idx);
        }
        let cache = &mut rt.host.overlays;
        cache.simp_catalog_len = len;
        cache.simp_set_indices = indices;
        cache.simp_set_idx_set = idx_set;
        cache.simp_set_by_name = by_name;
        cache.simp_set_exts = exts;
        cache.simproc_idx_set = simproc_idx_set;
    }
    Ok(())
}

/// Newly erased declaration origins `(set, decl, inv)` in simp set `set_name` between `env0` and `env`.
/// Native `SimpSet` only stores declaration origins (non-declaration erasures are handled per call in `simp::map`).
/// An origin removed from `erased` (re-added via `addSimpEntry`) is restored by the `SimpThm`/`SimpUnfold` record
/// emitted by `Leap.envOverlay`, which appends a new non-erased event after the earlier erasure.
fn simp_set_erased_diff<C: Core>(
    rt: &mut Rt<H<C>>,
    set_name: Name,
    pext: Ref<'_>,
    env0: Ref<'_>,
    env: Ref<'_>,
) -> R<Vec<(Name, Name, bool)>> {
    type SimpStack = lean::ScopedStateStack<Any, Any, lean::MetaSimpTheorems>;
    let s0 = super::env::persistent_state_default_in(rt, pext, super::env::Env::of(env0)?)?;
    let s1 = super::env::persistent_state_default_in(rt, pext, super::env::Env::of(env)?)?;
    let s0 = s0.downcast::<SimpStack>().map_err(Trap)?;
    let s1 = s1.downcast::<SimpStack>().map_err(Trap)?;
    let Some((top1, _)) = s1.borrow().state_stack().uncons() else { return Ok(Vec::new()) };
    let t1 = top1.state();
    let t0 = s0.borrow().state_stack().uncons().map(|(top0, _)| top0.state());
    if let Some(t0) = t0 && (t0.same(t1) || t0.erased().same(t1.erased())) {
        return Ok(Vec::new());
    }
    let mut diff = Vec::new();
    let mut removed = false;
    super::phm::phm_diff(t0.map(|t| t.erased()), t1.erased(), &super::simp::origin_eq, &mut diff, &mut removed);
    let mut out = Vec::new();
    for (o, _, _) in diff {
        if let lean::SimpOriginView::Decl(d) = o.view() {
            let decl = super::syntax::native_name_ref(&mut rt.host, d.decl_name());
            out.push((set_name, decl, d.inv() != 0));
        }
    }
    Ok(out)
}

fn merge_rc_slices<T: Clone>(mut parts: Vec<Rc<[T]>>) -> Rc<[T]> {
    match parts.len() {
        0 => Rc::from([]),
        1 => parts.pop().unwrap(),
        _ => {
            let mut all = Vec::with_capacity(parts.iter().map(|s| s.len()).sum());
            for s in parts { all.extend_from_slice(&s); }
            Rc::from(all)
        }
    }
}

fn simp_record_set(r: &crate::record::Record) -> Option<Name> {
    use crate::record::Record;
    match *r {
        Record::SimpThm { set, .. } | Record::SimpUnfold { set, .. } | Record::SimpUnfoldThms { set, .. } => Some(set),
        _ => None,
    }
}

/// The additions of `env` (borrowed) to `env0`, the module environment: cached while the module environment stays.
/// Inspects only extensions observable under `mode`, skipping `Leap.simpSets` and `Leap.envOverlay` when none changed.
fn additions<C: Core>(rt: &mut Rt<H<C>>, env0: State, env: Ref<'_>, checked: super::env::Env<'_>, has_retired: bool, mode: Mode) -> R<Rc<Additions>> {
    let need_simp = mode == Mode::All;
    let exts_ref = checked.exts();
    let epoch = if has_retired { checked.epoch() } else { 0 };
    let cache = &mut rt.host.overlays;
    if cache.module_env.as_ref().is_none_or(|m| m != &env0) {
        cache.entries.clear();
        cache.simp_diffs.clear();
        cache.by_states.clear();
        cache.module_env = Some(env0.clone());
    }
    if let Some((_, _, a)) = cache.entries.iter().find(|(ex, ep, a)| {
        *ep == epoch && ex.ref_handle().same(exts_ref) && a.computed.covers(mode)
    }) {
        return Ok(a.clone());
    }
    sync_catalog(rt, need_simp)?;
    let diff = if need_simp {
        let simp_indices = std::mem::take(&mut rt.host.overlays.simp_set_indices);
        let diff = super::env::overlay_diff(rt, env0.ref_handle(), checked, &simp_indices);
        rt.host.overlays.simp_set_indices = simp_indices;
        diff?
    } else {
        super::env::overlay_diff(rt, env0.ref_handle(), checked, &[])?
    };
    let is_file_build = super::file_build();
    let mut changed_non_simp = Vec::new();
    let mut changed_states: Vec<(usize, Option<State>)> = Vec::new();
    let mut has_instances = false;
    let mut has_hints = false;
    let mut has_reducibility = false;
    let mut has_simproc = false;
    {
        let cache = &rt.host.overlays;
        for (idx, state) in diff.changed {
            if need_simp && cache.simp_set_idx_set.contains(&idx) {
                continue;
            }
            let is_sp = need_simp && cache.simproc_idx_set.contains(&idx);
            if let Some((name, name_obj)) = cache.pext_names.get(&idx) {
                if !is_sp && !is_mode_relevant_ext(mode, name, is_file_build) {
                    continue;
                }
                if is_sp { has_simproc = true; }
                if name == super::instances::EXTENSION { has_instances = true; }
                if name == UNIFICATION_HINT_EXTENSION { has_hints = true; }
                if name == REDUCIBILITY_SCOPE_EXTENSION { has_reducibility = true; }
                changed_non_simp.push(name_obj.clone());
                changed_states.push((idx, state));
            }
        }
    }
    let since = rt.elab().command_records;
    let rec_rev = if changed_states.is_empty() { 0 } else { super::record_revision() };
    let since_key = if changed_states.is_empty() { 0 } else { since };
    let _ = has_simproc;
    let can_cache_by_states = diff.ordinary && (changed_states.is_empty() || !diff.has_retired);
    let state_key = if can_cache_by_states {
        changed_states.sort_unstable_by_key(|&(idx, _)| idx);
        let key = (changed_states, diff.compare.clone(), since_key, rec_rev, mode);
        if let Some(cached) = rt.host.overlays.by_states.get(&key) {
            let a = cached.clone();
            let exts_state = State::of(exts_ref);
            let cache = &mut rt.host.overlays;
            if let Some(slot) = cache.entries.iter_mut().find(|(ex, ep, _)| *ep == epoch && ex.ref_handle().same(exts_ref)) {
                slot.2 = a.clone();
            } else {
                if cache.entries.len() == CACHED {
                    cache.entries.remove(0);
                }
                cache.entries.push((exts_state, epoch, a.clone()));
            }
            return Ok(a);
        }
        Some(key)
    } else {
        None
    };
    let mut cached_simp: Vec<Rc<[crate::record::Record]>> = Vec::new();
    let mut cached_erased: Vec<Rc<[(Name, Name, bool)]>> = Vec::new();
    let mut uncached_compare: Vec<(usize, Option<State>)> = Vec::new();
    if need_simp {
        if diff.ordinary {
            let cache = &rt.host.overlays;
            for (idx, state) in diff.compare {
                if let Some((recs, erased)) = cache.simp_diffs.get(&(idx, state.clone())) {
                    if !recs.is_empty() {
                        cached_simp.push(recs.clone());
                    }
                    if !erased.is_empty() {
                        cached_erased.push(erased.clone());
                    }
                } else {
                    uncached_compare.push((idx, state));
                }
            }
        } else {
            uncached_compare = diff.compare;
        }
    }
    let env = State::of(env);
    let (simp_records, simp_erased, defeq_tags, other_records) = if changed_non_simp.is_empty() && uncached_compare.is_empty() {
        let simp_records = need_simp.then(|| merge_rc_slices(cached_simp));
        let simp_erased = need_simp.then(|| merge_rc_slices(cached_erased));
        (simp_records, simp_erased, Rc::from([]), Vec::new())
    } else {
        let names = changed_non_simp.iter()
            .map(|n| n.ref_handle().downcast::<lean::Name>().map(|n| n.to_owned()).map_err(Trap))
            .collect::<R<Vec<_>>>()?;
        let names = Obj::array_of(names.into_iter());
        let (recent, held) = if changed_non_simp.is_empty() {
            (Obj::array_of(std::iter::empty::<Obj>()), Obj::array_of(std::iter::empty::<Obj>()))
        } else {
            let (r, h) = super::env::recent_entries(rt, since, &env0, super::env::Env::of(env.ref_handle())?)?;
            (record_entries(r)?, record_entries(h)?)
        };
        let compare = Obj::array_of(uncached_compare.iter().map(|&(i, _)| Obj::<Nat>::small(i)));
        let out = calls::env_overlay(rt, env0.ref_handle().to_owned(), env.ref_handle().to_owned(), names.borrow(),
            recent, held, is_file_build, compare.borrow(), Erased)?;
        let out = super::io_value(rt, out, "Leap.envOverlay")?;
        let records = decode_records(rt, out.borrow(), "Leap.envOverlay")?;
        let mut new_simp: Vec<crate::record::Record> = Vec::new();
        let mut defeq_tags: Vec<(bool, Name)> = Vec::new();
        let mut other_records: Vec<crate::record::Record> = Vec::new();
        for r in records {
            if simp_record_set(&r).is_some() {
                new_simp.push(r);
            } else if let crate::record::Record::Tag(crate::record::Tag::Defeq, name) = r {
                defeq_tags.push((false, name));
            } else if let crate::record::Record::Tag(crate::record::Tag::BackwardDefeq, name) = r {
                defeq_tags.push((true, name));
            } else if !is_noop_overlay_record(&r) {
                other_records.push(r);
            }
        }
        let mut erased_by_idx: Vec<(usize, Rc<[(Name, Name, bool)]>)> = Vec::with_capacity(uncached_compare.len());
        for &(idx, _) in &uncached_compare {
            let info = rt.host.overlays.simp_set_exts.get(&idx).cloned();
            let erased = if let Some((set_name, pext)) = info {
                simp_set_erased_diff(rt, set_name, pext.ref_handle(), env0.ref_handle(), env.ref_handle())?
            } else {
                Vec::new()
            };
            erased_by_idx.push((idx, Rc::from(erased)));
        }
        if diff.ordinary && !uncached_compare.is_empty() {
            if uncached_compare.len() == 1 {
                let (idx, state) = uncached_compare.pop().unwrap();
                let rc: Rc<[crate::record::Record]> = Rc::from(new_simp);
                let erased = erased_by_idx.pop().unwrap().1;
                rt.host.overlays.simp_diffs.insert((idx, state), (rc.clone(), erased.clone()));
                if !rc.is_empty() {
                    cached_simp.push(rc);
                }
                if !erased.is_empty() {
                    cached_erased.push(erased);
                }
            } else {
                let mut grouped: FxHashMap<usize, Vec<crate::record::Record>> = FxHashMap::default();
                let mut ungrouped: Vec<crate::record::Record> = Vec::new();
                for r in new_simp {
                    let set = simp_record_set(&r).unwrap();
                    if let Some(&idx) = rt.host.overlays.simp_set_by_name.get(&set) {
                        grouped.entry(idx).or_default().push(r);
                    } else {
                        ungrouped.push(r);
                    }
                }
                for ((idx, state), (_, erased)) in uncached_compare.into_iter().zip(erased_by_idx) {
                    let rc: Rc<[crate::record::Record]> = Rc::from(grouped.remove(&idx).unwrap_or_default());
                    rt.host.overlays.simp_diffs.insert((idx, state), (rc.clone(), erased.clone()));
                    if !rc.is_empty() {
                        cached_simp.push(rc);
                    }
                    if !erased.is_empty() {
                        cached_erased.push(erased);
                    }
                }
                for (_, mut leftover) in grouped {
                    ungrouped.append(&mut leftover);
                }
                if !ungrouped.is_empty() {
                    cached_simp.push(Rc::from(ungrouped));
                }
            }
        } else {
            if !new_simp.is_empty() {
                cached_simp.push(Rc::from(new_simp));
            }
            for (_, erased) in erased_by_idx {
                if !erased.is_empty() {
                    cached_erased.push(erased);
                }
            }
        }
        let simp_records = need_simp.then(|| merge_rc_slices(cached_simp));
        let simp_erased = need_simp.then(|| merge_rc_slices(cached_erased));
        (simp_records, simp_erased, Rc::from(defeq_tags), other_records)
    };
    let instances = if has_instances {
        super::instances::view_change(rt, env0.ref_handle(), env.ref_handle())?.map(std::sync::Arc::new)
    } else {
        None
    };
    let hints = if has_hints {
        hint_overlay(rt, env0.ref_handle(), env.ref_handle())?
    } else {
        None
    };
    let reducibility = if has_reducibility {
        reducibility_changes(rt, env0.ref_handle(), env.ref_handle())?
    } else {
        Vec::new()
    };
    let defeq_records: Vec<_> = other_records.iter().filter(|r| is_defeq_overlay_record(r)).cloned().collect();
    let synth_records: Vec<_> = other_records.iter().filter(|r| is_synth_overlay_record(r)).cloned().collect();
    let a = Rc::new(Additions { computed: mode, simp_records, simp_erased, defeq_tags, defeq_records, synth_records, other_records, instances, hints, reducibility });
    let cache = &mut rt.host.overlays;
    if let Some(key) = state_key {
        if cache.by_states.len() >= 16 {
            cache.by_states.clear();
        }
        cache.by_states.insert(key, a.clone());
    }
    let exts_state = State::of(exts_ref);
    if let Some(slot) = cache.entries.iter_mut().find(|(ex, ep, _)| *ep == epoch && ex.ref_handle().same(exts_ref)) {
        slot.2 = a.clone();
    } else {
        if cache.entries.len() == CACHED {
            cache.entries.remove(0);
        }
        cache.entries.push((exts_state, epoch, a.clone()));
    }
    Ok(a)
}

/// An array of `RecordEntry`s, held.
fn record_entries(entries: State) -> R<Obj<Array<Any>>> {
    entries.ref_handle().downcast::<Array<Any>>().map(|a| a.to_owned()).map_err(Trap)
}

fn reducibility_changes<C: Core>(rt: &mut Rt<H<C>>, base: Ref<'_>, caller: Ref<'_>) -> R<Vec<(Name, Red)>> {
    let changes = calls::reducibility_scope_changes(rt, base.to_owned(), caller.to_owned())?;
    changes.borrow().iter().map(|pair| {
        let name = super::syntax::native_name_ref(&mut rt.host, pair.fst());
        let status = match pair.snd().erase().unbox() {
            0 => Red::Reducible,
            1 => Red::Semireducible,
            2 => Red::Irreducible,
            3 => Red::ImplicitReducible,
            4 => Red::InstanceReducible,
            _ => return Err(lean_rt::interp::Trap("invalid reducibility status".into())),
        };
        Ok((name, status))
    }).collect()
}

fn decode_records<C: Core>(rt: &mut Rt<H<C>>, records: Ref<'_, Array<Str>>, f: &str) -> R<Vec<crate::record::Record>> {
    records.iter().map(|record| {
        let names = &mut rt.elab().m.st().names;
        crate::record::Record::from_json(names, &crate::json::J::parse(record.as_str()))
            .map_err(|e| lean_rt::interp::Trap(format!("{f}: {e}")))
    }).collect()
}

/// The extension indices of the simp sets (`Leap.simpSets`' pairs (name, `SimpExtension`): a `ScopedEnvExtension`'s
/// `ext`, its `toEnvExtension`, its `idx`).
fn simp_set_indices<C: Core>(rt: &mut Rt<H<C>>) -> R<Vec<usize>> {
    let sets = calls::simp_sets(rt, Erased)?;
    let sets = super::io_value(rt, sets, "Leap.simpSets")?;
    sets.borrow().iter().map(|set| set.snd().ext().to_env_extension().idx().to_machine().ok_or_else(|| Trap("extension index out of range".into()))).collect()
}

/// Take up the local simp entries Lean code added in `env` beyond `env0` (both borrowed; `Leap.localSimpRecords`): the
/// native elaborator's local simp entries of the scope the command leaves, those it already holds (its own, which it
/// gave Lean's state too) aside.
pub(super) fn take_up_local_simp<C: Core>(rt: &mut Rt<H<C>>, env0: Ref<'_>, env: Ref<'_>) -> R<()> {
    // Comparing a simp set's states would build them, from all the imports, in every module: only the sets the two
    // environments may read differently are compared.
    let sets = simp_set_indices(rt)?;
    let compare = super::env::differing_extension_states(rt, env0, super::env::Env::of(env)?, &sets)?;
    if compare.is_empty() { return Ok(()); }
    let compare = Obj::array_of(compare.iter().map(|&i| Obj::<Nat>::small(i)));
    let out = calls::local_simp_records(rt, env0.to_owned(), env.to_owned(), compare.borrow(), Erased)?;
    let out = super::io_value(rt, out, "Leap.localSimpRecords")?;
    let records = decode_records(rt, out.borrow(), "Leap.localSimpRecords")?;
    let e = rt.elab();
    let depth = e.command.scope.simp_depth;
    for r in records {
        use crate::record::Record;
        let held = match r {
            Record::SimpThm { set, thm: Some(origin), inv, .. } => e.with_simp_scope(|scope| e.m.simp_set(set).is_some_and(|v| v.has_lemma(origin, inv, scope))),
            Record::SimpUnfold { set, unfold, .. } => e.with_simp_scope(|scope| e.m.simp_set(set).is_some_and(|v| v.unfolds(unfold, scope))),
            Record::SimpUnfoldThms { set, unfold, .. } => e.with_simp_scope(|scope| e.m.simp_set(set).is_some_and(|v| v.unfold_thms(unfold, scope).is_some())),
            _ => false,
        };
        if !held {
            e.m.add_local_simp_entry(&r, depth);
        }
    }
    Ok(())
}

/// `Leap.UnificationHintView`: the hints by name with their keys, and the active scopes.
type HintView = Prod<Array<Prod<lean::Name, Array<Str>>>, Array<lean::Name>>;

fn hint_overlay<C: Core>(rt: &mut Rt<H<C>>, base: Ref<'_>, env: Ref<'_>) -> R<Option<crate::info::UnificationHintView>> {
    let view = calls::unification_hint_overlay(rt, base.to_owned(), env.to_owned())?;
    Ok(view.borrow().get().map(|v| decode_hint_view(rt, v)))
}

pub(super) fn hint_scope_views<C: Core>(
    rt: &mut Rt<H<C>>, base: Ref<'_>, env: Ref<'_>,
) -> R<Vec<(usize, crate::info::UnificationHintView)>> {
    let views = calls::unification_hint_scope_views(rt, base.to_owned(), env.to_owned())?;
    views.borrow().iter().map(|pair| {
        let depth = pair.fst().to_machine().ok_or_else(|| Trap("unification hint scope depth out of range".into()))?;
        Ok((depth, decode_hint_view(rt, pair.snd())))
    }).collect()
}

fn decode_hint_view<C: Core>(rt: &mut Rt<H<C>>, view: Ref<'_, HintView>) -> crate::info::UnificationHintView {
    let active = view.snd().iter().map(|n| super::syntax::native_name_ref(&mut rt.host, n)).collect();
    let entries = view.fst().iter().map(|pair| {
        let name = super::syntax::native_name_ref(&mut rt.host, pair.fst());
        let keys = pair.snd().iter().map(|k| k.as_str().to_string()).collect();
        (name, keys)
    }).collect();
    crate::info::UnificationHintView { entries, active }
}
