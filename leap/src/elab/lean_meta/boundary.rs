//! The functions of Lean's meta code that run on the engine instead of from their IR: `MetaM`'s core queries,
//! the term primitives Lean implements in C++, and re-entry into the elaborator.
//!
//! A `MetaM` function takes its arguments, then `Meta.Context`, the `Meta.State` reference, `Core.Context`,
//! the `Core.State` reference and the world, and returns `EST.Out`. Before an engine call the engine takes the
//! local context and transparency of `Meta.Context` and the metavariable context of `Meta.State`
//! ([`state::sync`]); after it, what the engine added is written back into `Meta.State`.
#![forbid(unsafe_code)]
use crate::elab::Elab;
use crate::elab::lean_meta::lend::Lend as _;
use super::handles::{self, expr, level, to_expr, to_level};
use super::{MetaHost, state, terms};
use crate::core::Core;
use crate::expr::{E, Expr};
use lean_rt::interp::{R, Rt, Trap, trap};
#[cfg(test)]
use lean_rt::interp::Prim;
use lean_rt::typed::{Erased, Typed};
use lean_rt::obj::*;
use lean_rt::view::{Array, IoResult, List, Nat, Opt, Prod, StRef};
use lean_rt::views::{self as lean, ExprView};

type H<C> = MetaHost<C>;

/// Reducibility queries of one Lean environment at a fixed extension-state stamp.
#[derive(Default)]
pub(super) struct Reducibility {
    env: Option<Obj>,
    stamp: Option<super::env::BuiltStateStamp>,
    values: lean_rt::name::NameMap<u64>,
    projections: lean_rt::name::NameMap<Obj<Opt<Any>>>,
}

impl Reducibility {
    pub fn clear(&mut self) {
        self.env = None;
        self.stamp = None;
        self.values.clear();
        self.projections.clear();
    }
}

fn reducibility_at<C: Core>(rt: &mut Rt<H<C>>, env: Ref<'_>) {
    let valid = rt.host.reducibility.env.as_ref().is_some_and(|e| e.borrow().same(env))
        && super::env::same_built_state_opt(rt, env, rt.host.reducibility.stamp.as_ref());
    if !valid {
        let stamp = super::env::try_built_state_stamp(rt, env);
        rt.host.reducibility.clear();
        rt.host.reducibility.env = Some(env.to_owned());
        rt.host.reducibility.stamp = stamp;
    }
}

/// Native fields paired with a Lean Term.State reference during callbacks and restores.
#[derive(Clone, Default)]
pub(super) struct NativeTermState {
    pending: crate::elab::Pending,
    synth: crate::elab::Synth,
    synth_refs: crate::elab::SynthRefs,
    level_errors: crate::elab::level_errors::LevelErrors,
    mvar_errors: crate::elab::mvar_errors::MVarErrors,
}

impl NativeTermState {
    pub(super) fn capture<C: Core>(el: &crate::elab::Elab<C>) -> Self {
        Self {
            pending: el.pending.clone(),
            synth: el.synth.clone(),
            synth_refs: el.synth_refs.clone(),
            level_errors: el.level_errors.clone(),
            mvar_errors: el.mvar_errors.clone(),
        }
    }

    /// Whether the elaborator's term state is still this one: the same pending list, and maps and error registries it
    /// shares (one it changed shares none).
    pub(super) fn holds<C: Core>(&self, el: &crate::elab::Elab<C>) -> bool {
        self.synth.ptr_eq(&el.synth)
            && self.synth_refs.ptr_eq(&el.synth_refs)
            && (self.level_errors.is_empty() && el.level_errors.is_empty() || self.level_errors.ptr_eq(&el.level_errors))
            && self.mvar_errors.ptr_eq(&el.mvar_errors)
            && self.pending.len() == el.pending.len()
            && (self.pending.ptr_eq(&el.pending) || (0..self.pending.len()).all(|i| self.pending[i] == el.pending[i]))
    }

    pub(super) fn swap<C: Core>(mut self, el: &mut crate::elab::Elab<C>) -> Self {
        std::mem::swap(&mut self.pending, &mut el.pending);
        std::mem::swap(&mut self.synth, &mut el.synth);
        std::mem::swap(&mut self.synth_refs, &mut el.synth_refs);
        std::mem::swap(&mut self.level_errors, &mut el.level_errors);
        std::mem::swap(&mut self.mvar_errors, &mut el.mvar_errors);
        self
    }
}

#[derive(Default)]
struct TermStateSlot {
    // A saved term state can restore this slot after the Lean call has left it.
    _reference: Option<Obj>,
    suspended: NativeTermState,
    /// The last Lean `Term.State` pointer synchronized for this owner.
    last: Option<usize>,
    /// Native term-state snapshots keyed by the Lean `Term.State` object pointer they belong to.
    versions: rustc_hash::FxHashMap<usize, (Obj, NativeTermState)>,
    until_collection: usize,
}

impl TermStateSlot {
    fn record_version(&mut self, key: usize, obj: Obj, saved: NativeTermState) {
        self.versions.insert(key, (obj, saved));
        self.last = Some(key);
        if self.until_collection == 0 {
            self.versions.retain(|&k, (o, _)| k == key || super::state::held(o.borrow().erase()));
            self.until_collection = self.versions.len().max(64);
        } else {
            self.until_collection -= 1;
        }
    }

    fn fork(&self) -> Self {
        TermStateSlot {
            _reference: self._reference.clone(),
            suspended: self.suspended.clone(),
            last: self.last,
            versions: self.versions.clone(),
            until_collection: self.until_collection,
        }
    }
}

/// Pending work outside a `withSynthesize` body is hidden while the body runs, including across state restores.
#[derive(Clone)]
struct SynthesisScope {
    owner: usize,
    saved: rustc_hash::FxHashSet<u32>,
}

/// A root `runTerm` or `runTactic` shares its native caller's term state. A nested
/// `TermElabM.run'` gets its own state for the lifetime of its reference.
#[derive(Default)]
pub(super) struct TermStates {
    /// Active root references `(r, owner, last_state_ptr)`. Tracking `last_state_ptr` per root ref
    /// prevents an untouched outer root from appearing restored after a nested root advances `owner`.
    roots: Vec<(Obj<StRef<lean::TermState>>, usize, usize)>,
    own: rustc_hash::FxHashMap<usize, TermStateSlot>,
    /// The term state whose list the engine's is: a reference of Lean code's own, 0 for the native caller's.
    pub current: usize,
    synthesis_scopes: Vec<SynthesisScope>,
}

impl TermStates {
    /// The roots' mark before a `runTerm` or `runTactic`, for `end_term_state_roots` after it.
    pub fn roots(&self) -> usize {
        self.roots.len()
    }
    fn is_root(&self, r: Ref<'_, StRef<lean::TermState>>) -> bool {
        self.roots.iter().any(|(root, _, _)| root.borrow().addr() == r.addr())
    }
    /// The owner of the term state reference `r`: the root's it was pushed with, else its own.
    fn owner_of(&self, r: Ref<'_, StRef<lean::TermState>>) -> usize {
        self.roots.iter().rev().find_map(|(root, owner, _)| (root.borrow().addr() == r.addr()).then_some(*owner)).unwrap_or(r.addr())
    }
    fn last_of(&self, r: Ref<'_, StRef<lean::TermState>>, owner: usize) -> Option<usize> {
        self.roots.iter().rev().find_map(|(root, _, last)| (root.borrow().addr() == r.addr()).then_some(*last))
            .or_else(|| self.own.get(&owner).and_then(|slot| slot.last))
    }
    fn set_last_of(&mut self, r: Ref<'_, StRef<lean::TermState>>, owner: usize, key: usize) {
        if let Some(entry) = self.roots.iter_mut().rev().find(|entry| entry.0.borrow().addr() == r.addr()) {
            entry.2 = key;
        }
        if let Some(slot) = self.own.get_mut(&owner) {
            slot.last = Some(key);
        }
    }
    pub fn clear(&mut self) {
        self.own.clear();
        self.synthesis_scopes.clear();
    }
    fn scope_pending(&self, owner: usize, pending: &mut crate::elab::Pending) {
        for scope in &self.synthesis_scopes {
            if scope.owner == owner {
                pending.retain(|id| !scope.saved.contains(id));
            }
        }
    }
    /// The term states of a task that starts now in Lean code of the running one: the running one's, without the
    /// roots of its native calls.
    pub fn fork(&self) -> Self {
        let own = self.own.iter().map(|(&k, slot)| (k, slot.fork())).collect();
        TermStates { roots: Vec::new(), own, current: self.current, synthesis_scopes: self.synthesis_scopes.clone() }
    }
}

/// `Leap.termStateRoot r`: `r` is the term state of the `runTerm` or `runTactic` running.
fn term_state_root_of<C: Core>(rt: &mut Rt<H<C>>, r: Ref<'_, StRef<lean::TermState>>) -> R<Obj<Any>> {
    let owner = rt.host.term_states.current;
    let (persistent, key) = r.with_value(rt, |st| (!st.is_scalar() && st.is_persistent(), st.addr()));
    // A state that cannot be written in place, or one already recorded as a version of the owner's, is replaced by a
    // fresh copy, whose identity keys this root.
    if persistent || rt.host.term_states.own.get(&owner).is_some_and(|slot| slot.versions.contains_key(&key)) {
        let fresh = r.with_value(rt, |st| st.copy_ctor());
        drop(r.swap(rt, fresh)?);
    }
    let st = r.get_owned();
    let key = st.borrow().addr();
    let captured = NativeTermState::capture(rt.elab());
    rt.host.term_states.own.entry(owner).or_default().record_version(key, st.erase(), captured);
    rt.host.term_states.roots.push((r.to_owned(), owner, key));
    Ok(Obj::scalar(0))
}

/// Release the root term states pushed since `mark`, syncing any direct `Term.State` restore they left behind.
pub(super) fn end_term_state_roots<C: Core>(rt: &mut Rt<H<C>>, mark: usize) {
    let popped: Vec<_> = rt.host.term_states.roots.drain(mark..).collect();
    for (r, owner, last) in popped.into_iter().rev() {
        let key = r.borrow().with_value(rt, |st| st.addr());
        if key != last {
            sync_restored_term_state_from(rt, r.borrow(), owner, key);
        }
    }
}

/// Install an owner's pending work and keep the outgoing state available to term-state restores.
fn switch_term_state<C: Core>(rt: &mut Rt<H<C>>, owner: usize) -> usize {
    let outgoing = std::mem::replace(&mut rt.host.term_states.current, owner);
    let mut next = std::mem::take(&mut rt.host.term_states.own.get_mut(&owner).expect("term state slot").suspended);
    rt.host.term_states.scope_pending(owner, &mut next.pending);
    let saved = next.swap(rt.elab());
    rt.host.term_states.own.entry(outgoing).or_default().suspended = saved;
    outgoing
}

fn restore_term_state<C: Core>(rt: &mut Rt<H<C>>, owner: usize, saved: NativeTermState) {
    let mut saved = saved;
    rt.host.term_states.scope_pending(owner, &mut saved.pending);
    if owner == rt.host.term_states.current {
        saved.swap(rt.elab());
    } else {
        rt.host.term_states.own.entry(owner).or_default().suspended = saved;
    }
}

/// If Lean restored `*r` (or a `Term.SavedState`'s `s.elab`) to an earlier recorded `Term.State` for `owner`,
/// restore its native term state and bind the post-restore `*r` pointer (which `setInfoState` may have copied) to it.
fn sync_restored_term_state_from<C: Core>(rt: &mut Rt<H<C>>, r: Ref<'_, StRef<lean::TermState>>, owner: usize, saved_key: usize) {
    let cell = r;
    let after_key = cell.with_value(rt, |st| st.addr());
    let restored = {
        let Some(slot) = rt.host.term_states.own.get(&owner) else { return };
        slot.versions.get(&saved_key)
            .or_else(|| slot.versions.get(&after_key))
            .map(|(_, saved)| saved.clone())
    };
    if let Some(saved) = restored {
        restore_term_state(rt, owner, saved);
        let current = if owner == rt.host.term_states.current {
            NativeTermState::capture(rt.elab())
        } else {
            rt.host.term_states.own.get(&owner).map(|s| s.suspended.clone()).unwrap_or_default()
        };
        if let Some(slot) = rt.host.term_states.own.get_mut(&owner) {
            if after_key != saved_key && !slot.versions.contains_key(&after_key) {
                slot.record_version(after_key, cell.get_owned().erase(), current);
            }
        }
        rt.host.term_states.set_last_of(r, owner, after_key);
    }
}

/// Sync the currently installed owner's native term state with `*r` on entry to a native `TermElabM` call.
fn sync_in_term_state<C: Core>(rt: &mut Rt<H<C>>, r: Ref<'_, StRef<lean::TermState>>) {
    let cell = r;
    let owner = rt.host.term_states.current;
    let key = cell.with_value(rt, |st| st.addr());
    if rt.host.term_states.last_of(r, owner) == Some(key) {
        return;
    }
    let restored = rt.host.term_states.own.get(&owner)
        .and_then(|slot| slot.versions.get(&key).map(|(_, saved)| saved.clone()));
    if let Some(saved) = restored {
        restore_term_state(rt, owner, saved);
        rt.host.term_states.set_last_of(r, owner, key);
    } else {
        let captured = NativeTermState::capture(rt.elab());
        let st = cell.get_owned();
        rt.host.term_states.own.entry(owner).or_default().record_version(key, st.erase(), captured);
        rt.host.term_states.set_last_of(r, owner, key);
    }
}

/// Publish native term-state changes on `*r` so an earlier `Term.SavedState` keeps its own `Term.State` pointer.
fn sync_out_term_state<C: Core>(rt: &mut Rt<H<C>>, r: Ref<'_, StRef<lean::TermState>>) {
    let cell = r;
    let owner = rt.host.term_states.current;
    let key = cell.with_value(rt, |st| st.addr());
    let existing_holds = {
        let el = rt.host.elab_ref();
        rt.host.term_states.own.get(&owner).and_then(|slot| slot.versions.get(&key).map(|(_, saved)| saved.holds(el)))
    };
    let final_key = match existing_holds {
        Some(true) => key,
        Some(false) => {
            let fresh = cell.with_value(rt, |st| st.copy_ctor());
            let fresh_key = fresh.borrow().addr();
            drop(cell.swap(rt, fresh.clone()).expect("the term state reference takes its fresh copy"));
            let captured = NativeTermState::capture(rt.elab());
            rt.host.term_states.own.entry(owner).or_default().record_version(fresh_key, fresh.erase(), captured);
            fresh_key
        }
        None => {
            let captured = NativeTermState::capture(rt.elab());
            let st = cell.get_owned();
            rt.host.term_states.own.entry(owner).or_default().record_version(key, st.erase(), captured);
            key
        }
    };
    rt.host.term_states.set_last_of(r, owner, final_key);
}

/// Keep the term state installed and synchronized with Lean's `Term.State` reference across a native call.
fn with_term_state<C: Core, T>(rt: &mut Rt<H<C>>, r: Ref<'_, StRef<lean::TermState>>, f: impl FnOnce(&mut Rt<H<C>>) -> R<T>) -> R<T> {
    let owner = rt.host.term_states.owner_of(r);
    let switched = if rt.host.term_states.current != owner {
        if owner != 0 {
            rt.host.term_states.own.entry(owner).or_insert_with(|| TermStateSlot { _reference: Some(r.erase().to_owned()), ..Default::default() });
        } else {
            rt.host.term_states.own.entry(0).or_default();
        }
        Some(switch_term_state(rt, owner))
    } else {
        None
    };
    sync_in_term_state(rt, r);
    let result = f(rt);
    sync_out_term_state(rt, r);
    if let Some(outer) = switched {
        switch_term_state(rt, outer);
    }
    result
}

/// For the Lean code of a running command (not a native declaration's), the auxiliary declarations the native
/// elaborator made for it so far: constants of the module and of the environment in the `Core.State` reference
/// `core_ref`, with their records, as Lean's `addDecl` of an auxiliary lemma or matcher has them there at once (the
/// compiler finds a matcher it inlines through them).
fn extract_indexed<T>(vec: &mut Vec<T>, mut pred: impl FnMut(&T) -> bool) -> Vec<(usize, T)> {
    let mut removed = Vec::new();
    let mut index = 0usize;
    let mut write = 0usize;
    let len = vec.len();
    let items = std::mem::take(vec);
    vec.reserve(len);
    for item in items {
        if pred(&item) {
            removed.push((index, item));
        } else {
            vec.push(item);
            write += 1;
        }
        index += 1;
    }
    debug_assert_eq!(write, vec.len());
    removed
}

pub(super) fn commit_command_aux<C: Core>(rt: &mut Rt<H<C>>, core_ctx: Ref<'_, lean::CoreContext>, core_ref: Ref<'_, StRef<lean::CoreState>>) -> R<crate::meta::R<()>> {
    if !rt.host.command || !rt.host.realizing.is_empty() {
        return Ok(Ok(()));
    }
    let mark = rt.host.command_aux;
    let e = rt.elab();
    let made: Vec<crate::elab::decl::AuxDecl> = e.aux_decls.get(mark..).unwrap_or_default().to_vec();
    if made.is_empty() {
        return Ok(Ok(()));
    }
    let names: Vec<crate::name::Name> = made.iter().map(|d| d.name).collect();
    let queued = e.new_entries.len();
    let aux_registrations = e.committable_aux_registrations();
    let committed = e.commit_aux_since(mark);
    e.command_aux_commits.push(crate::elab::CommandAuxCommit {
        mark,
        aux_decls: made,
        aux_registrations,
        compile_queue: Vec::new(),
        inline_marks: Vec::new(),
        implemented_by: Vec::new(),
    });
    if let Err(x) = committed {
        return Ok(Err(x));
    }
    // Their records are in force at once, in the layers that logged them.
    let recs = e.new_entries.split_off(queued);
    e.publish_entries(recs);
    super::env::added_constants(rt, &names, core_ref)?;
    if !super::file_build() { return Ok(Ok(())); }
    // A Lean caller can compile code using these constants before the command ends.
    let e = rt.elab();
    let groups_idx = extract_indexed(&mut e.compile_queue, |group| group.names.iter().all(|n| names.contains(n)));
    let inlines_idx = extract_indexed(&mut e.inline_marks, |(n, _, _)| names.contains(n));
    let impls_idx = extract_indexed(&mut e.implemented_by, |(n, _)| names.contains(n));
    if let Some(entry) = e.command_aux_commits.last_mut() {
        entry.compile_queue = groups_idx.clone();
        entry.inline_marks = inlines_idx.clone();
        entry.implemented_by = impls_idx.clone();
    }
    if groups_idx.is_empty() && inlines_idx.is_empty() && impls_idx.is_empty() { return Ok(Ok(())); }
    let groups: Vec<_> = groups_idx.into_iter().map(|(_, g)| g).collect();
    let inlines: Vec<_> = inlines_idx.into_iter().map(|(_, x)| x).collect();
    let impls: Vec<_> = impls_idx.into_iter().map(|(_, x)| x).collect();
    let (inlines, impls, groups) = super::compile_arguments(rt, &groups, &inlines, &impls);
    // The compiler opens its own MetaM while the command may still be elaborating a term.
    // `fork_on_add` already advanced `auxDeclNGen` for compiling these auxiliary declarations.
    let saved_ngen = core_ref.with_value(rt, |st| st.aux_decl_n_gen().to_owned());
    let result = state::isolated(rt, |rt| lean_rt::calls::compile_declarations(rt, inlines.borrow(), impls.borrow(), groups.borrow(), core_ctx, core_ref, Erased));
    set_core_decl_ngen(rt, core_ref, saved_ngen)?;
    let result = result?;
    match result.into_result() {
        Ok(_) => Ok(Ok(())),
        Err(ex) => Ok(Err(super::frame::exception(rt, ex.borrow())?)),
    }
}

/// [`commit_command_aux`] for a Lean call's Core context and state reference as the interpreter passes them.

/// `Meta.Context`'s fields, which the tests build by hand.
#[cfg(test)]
const MCTX_CONFIG: usize = 0;
#[cfg(test)]
const MCTX_LCTX: usize = 2;

/// Set the engine up for a `MetaM` operation called from Lean code (Meta context, Meta state, Core context and Core
/// state references, all borrowed): `enter_elaborator`'s setup, in the view of the constants of the caller's
/// environment (the exported one when it `isExporting`, as Lean's `Environment.find?` reads it).
pub(super) fn enter<'a, C: Core>(rt: &mut Rt<H<C>>, m: MetaRefs<'a>) -> R<EnteredMeta<'a>> {
    let exported = m.csref.with_value(rt, |st| super::env::Env::lean(st.env()).exporting());
    enter_in_view(rt, m, exported, None)
}


/// Set the engine up for a call of the native elaborator from Lean code (Meta context, Meta state, Core context and
/// Core state references, all borrowed): metavariable context, local context, and every Meta setting of the caller's
/// (`Core::enter_meta_config`), in the declaration's view of the constants. The elaborator takes the caller's public
/// scope (`options::with_core_rt`) and decides from it where it reads the exported view, as it does for the
/// module's own commands.
pub(super) fn enter_elaborator<'a, C: Core>(rt: &mut Rt<H<C>>, m: MetaRefs<'a>) -> R<EnteredMeta<'a>> {
    enter_in_view(rt, m, false, None)
}

/// Settings needed even during synchronization, which can reduce local types.
#[derive(Clone, Copy)]
struct CallerSettings {
    budget: (u64, u64),
    cache_infer_type: bool,
}

impl CallerSettings {
    fn enter<C: Core>(core: &mut C, m: MetaRefs<'_>) -> Self {
        Self {
            budget: core.replace_core_budget(core_heartbeat_budget(m.cctx)),
            cache_infer_type: std::mem::replace(&mut core.engine().cache_infer_type, m.ctx.cache_infer_type()),
        }
    }

    fn restore<C: Core>(self, core: &mut C) {
        core.replace_core_budget(self.budget);
        core.engine().cache_infer_type = self.cache_infer_type;
    }
}

fn enter_in_view<'a, C: Core>(rt: &mut Rt<H<C>>, m: MetaRefs<'a>, exported: bool, reduction: Option<Ref<'_, lean::Expr>>) -> R<EnteredMeta<'a>> {
    let engine = super::layers::prepare_caller(rt, m.csref)?;
    let outer = super::enter_caller(rt, m.csref);
    // Synchronizing locals can itself reduce their types to recognize class instances.
    let settings = CallerSettings::enter(&mut rt.elab().m, m);
    match enter_caller_view(rt, m, exported, outer.clone(), settings, reduction) {
        Ok(mut entered) => {
            entered.records = engine.then(|| super::layers::enter(rt));
            Ok(entered)
        }
        Err(error) => {
            settings.restore(&mut rt.elab().m);
            super::leave_caller(rt, outer);
            Err(error)
        }
    }
}

fn enter_caller_view<'a, C: Core>(rt: &mut Rt<H<C>>, m: MetaRefs<'a>, exported: bool, branch: crate::meta::BranchState, settings: CallerSettings, reduction: Option<Ref<'_, lean::Expr>>) -> R<EnteredMeta<'a>> {
    let entry = sync_context(rt, m, reduction)?;
    let (entry_postponed, pending) = super::postponed::read_state(rt, m.sref)?;
    let mctx = m.ctx;
    let mut zeta_set = rustc_hash::FxHashSet::default();
    if !mctx.zeta_delta_set().is_scalar() {
        let ids = lean_rt::calls::zeta_delta_fvars(rt, mctx.to_owned())?;
        let here: rustc_hash::FxHashSet<u32> = {
            let m = &rt.elab().m;
            m.ctx_fvars(m.lctx()).into_iter().collect()
        };
        for id in ids.borrow().iter() {
            // An `FVarId` is its unboxed name.
            let key = lean_rt::name::NameRef(id);
            // The ID's variable in the caller's context, of the declarations Lean code made under it (`in_context`).
            let alt = rt.host.hs.fvar_alts().get(&key).and_then(|xs| xs.iter().copied().find(|x| here.contains(x)));
            match alt.or_else(|| rt.host.hs.fvar_of.get(&key).copied()) {
                Some(x) => { zeta_set.insert(x); }
                None => return trap("a zetaDeltaSet variable the engine does not know"),
            }
        }
    }
    let (track, univ_approx, in_tc) = (mctx.track_zeta_delta(), mctx.univ_approx(), mctx.in_type_class_resolution());
    let can_unfold: Option<(crate::meta::CanUnfold, u64)> = mctx.custom_can_unfold_predicate().get().map(|custom| {
        let id = custom.addr() as u64;
        // The predicate and configuration, and the caller's Core context and state, held by the closure.
        let (p, cfg) = (custom.to_owned(), mctx.keyed_config().config().to_owned());
        let (core_ctx, csref) = (m.cctx.to_owned(), m.csref.to_owned());
        let el = rt.elab();
        let (module, module_file, kinds) = (el.module, el.module_file, el.k.clone());
        // The elaborators the predicate's calls hold the lending engine's data in, pooled on `MetaHost` across calls.
        let held = std::rc::Rc::clone(&rt.host.can_unfold_elabs);
        let f = std::rc::Rc::new(move |engine: &mut crate::meta::Meta, n: crate::name::Name| {
            // The engine lends itself to the predicate, whose Lean code runs on an elaborator of its own holding the
            // engine's data for the call.
            let mut el = match held.borrow_mut().pop() {
                Some(mut el) => {
                    el.module = module;
                    el.module_file = module_file;
                    el
                }
                None => {
                    let mut el = Box::new(crate::elab::Elab::with_kinds(C::vacant(engine), kinds.clone()));
                    el.module = module;
                    el.module_file = module_file;
                    el
                }
            };
            // Lean passes the predicate the configuration in force, whose transparency the engine changes as Lean's
            // `withTransparency` does (an instance projection reduced at `.instances` under `.reducible`).
            let transparency = crate::core::Core::transparency(&*engine).lean_code();
            std::mem::swap(el.m.engine(), engine);
            let cfg = if cfg.borrow().transparency() == transparency { cfg.clone() } else {
                let mut c = cfg.clone().into_mut();
                c.set_transparency(transparency);
                c.into_obj()
            };
            let r = {
                let mut meta = super::Meta::enter(&mut el).expect("a loaded meta layer");
                let rt = &mut meta.rt;
                match custom_can_unfold(rt, p.borrow().erase(), cfg.borrow().erase(), core_ctx.borrow(), csref.borrow(), n) {
                    Ok(Ok(b)) => b,
                    Ok(Err(msg)) | Err(lean_rt::interp::Trap(msg)) => {
                        rt.host.unfold_failure.get_or_insert(msg);
                        false
                    }
                }
            };
            std::mem::swap(el.m.engine(), engine);
            held.borrow_mut().push(el);
            r
        }) as crate::meta::CanUnfold;
        (f, id)
    });
    let key = mctx.keyed_config().key();
    let mark = rt.elab().m.lean_fresh();
    let scope = super::messages::enter(rt, super::messages::Caller::Core(m.csref.to_owned()));
    let outer_depth = rt.elab().m.replace_recursion_depth(core_recursion_depth(m.cctx));
    rt.host.fresh_marks.push((mark, m.csref.to_owned(), scope, outer_depth));
    let engine = &mut rt.elab().m;
    let view = engine.enter_view(exported);
    let config = engine.enter_meta_config(key, zeta_set, univ_approx, in_tc, track, can_unfold);
    let pending = engine.replace_postponed_levels(pending);
    let diagnostics = super::options::core_diag(m.cctx);
    let outer_diagnostics = std::mem::replace(&mut engine.opts_mut().diagnostics, diagnostics);
    let reduction = diagnostics.then(|| std::mem::take(engine.reduction_diagnostics()));
    let su = super::options::smart_unfolding_cached(rt, m.cctx);
    let smart_unfolding = rt.elab().m.enter_smart_unfolding(su);
    let outer_refused = rt.elab().m.take_refused_exponents();
    Ok(EnteredMeta { m, entry, settings, config: Some(config), pending, entry_postponed, reduction,
        outer_diagnostics, smart_unfolding, view, branch: Some(branch), records: None, outer_refused })
}

/// The recursion reader of a Lean call, including changes made directly to `Core.Context`.
pub(super) fn core_recursion_depth(ctx: Ref<'_, lean::CoreContext>) -> crate::core::RecursionDepth {
    let nat = |n: Ref<'_, Nat>| n.to_machine().unwrap_or(u64::MAX);
    crate::core::RecursionDepth { current: nat(ctx.curr_rec_depth()), limit: Some(nat(ctx.to_cold().max_rec_depth())) }
}

/// The heartbeat budget of a Lean call (`Core.Context.Cold.initHeartbeats` and `maxHeartbeats`), which
/// `withCurrHeartbeats` restarts, as [`crate::core::Core::replace_core_budget`] takes it.
pub(super) fn core_heartbeat_budget(ctx: Ref<'_, lean::CoreContext>) -> (u64, u64) {
    let cold = ctx.to_cold();
    let nat = |n: Ref<'_, Nat>| n.to_machine().unwrap_or(u64::MAX);
    (nat(cold.init_heartbeats()), nat(cold.max_heartbeats()))
}

/// Continue in an existing Core reader at the native caller's current recursion depth.
pub(super) fn core_at_depth(ctx: Ref<'_, lean::CoreContext>, depth: u64) -> Obj<lean::CoreContext> {
    if ctx.curr_rec_depth().small() == Some(depth as usize) {
        return ctx.to_owned();
    }
    let mut ctx = ctx.to_owned().into_mut();
    ctx.set_curr_rec_depth(Obj::<Nat>::of_u64(depth));
    ctx.into_obj()
}

/// Lean code's unfolding predicate `p` (`Config → ConstantInfo → CoreM Bool`) on the definition `n` with `cfg`, in
/// the caller's Core context and state (all borrowed); `Err` with an exception's message.
fn custom_can_unfold<C: Core>(
    rt: &mut Rt<H<C>>, p: Ref<'_>, cfg: Ref<'_>, core_ctx: Ref<'_, lean::CoreContext>, csref: Ref<'_, StRef<lean::CoreState>>, n: crate::name::Name,
) -> R<Result<bool, String>> {
    let env = csref.with_value(rt, |st| st.env().to_owned());
    let name = super::syntax::lean_name_owned(&mut rt.host, n);
    let Some(info) = super::env::lookup_constant_info(rt, env.borrow(), name.borrow())? else { return Ok(Ok(false)) };
    let core_ctx = core_at_depth(core_ctx, rt.elab().m.recursion_depth().current);
    let r: Obj<IoResult<Any>> = rt.apply_obj(p.to_owned(), [cfg.to_owned(), info.erase(), core_ctx.erase(), csref.erase().to_owned(), Obj::scalar(0)])?;
    Ok(match r.into_result() {
        Ok(b) => Ok(b.borrow().unbox() != 0),
        Err(_) => Err("a custom unfolding predicate threw an exception".to_string()),
    })
}

macro_rules! entered_try {
    ($rt:expr, $entered:expr, $result:expr) => {
        match $result {
            Ok(value) => value,
            Err(err) => return abort($rt, $entered, err),
        }
    };
}

fn sync_context<C: Core>(rt: &mut Rt<H<C>>, m: MetaRefs<'_>, reduction: Option<Ref<'_, lean::Expr>>) -> R<crate::meta::Ctx> {
    // The metavariable context first: the local context's types mention its metavariables.
    let st = m.sref.get_owned();
    state::sync(rt, st.borrow().mctx())?;
    drop(st);
    let c = match reduction {
        Some(e) => state::whnf_ctx(rt, m.ctx, e)?,
        None => state::to_ctx_typed(rt, m.ctx.lctx())?,
    };
    rt.elab().m.set_lctx(c);
    Ok(c)
}

pub(super) struct EnteredMeta<'a> {
    /// The call's contexts and state references, borrowed from its caller.
    m: MetaRefs<'a>,
    /// The synchronized prefix can be a slice of the caller's locals.
    entry: crate::meta::Ctx,
    /// The enclosing call's budget and inference policy, restored on every exit.
    settings: CallerSettings,
    config: Option<crate::core::MetaConfigSaved>,
    pending: Vec<crate::meta::Postponed>,
    entry_postponed: Option<(Obj, Vec<crate::meta::Postponed>)>,
    reduction: Option<crate::meta::diagnostics::Reduction>,
    outer_diagnostics: bool,
    smart_unfolding: Option<Box<crate::meta::SmartUnfoldingSaved>>,
    view: Option<crate::meta::ViewSaved>,
    /// The engine's view of the module's constants before the call (`enter_caller`), for one that takes the caller's.
    branch: Option<crate::meta::BranchState>,
    /// Native records that the callback adds to the caller's Core environment.
    records: Option<super::layers::Entered>,
    /// Any `refused_exponents` queued by an enclosing native call, restored on exit so nested calls cannot steal them.
    outer_refused: Vec<crate::meta::SafeOpWarning>,
}

/// Enter a `MetaM` operation that only needs the caller's context and settings.
fn enter_independent<'a, C: Core>(rt: &mut Rt<H<C>>, m: MetaRefs<'a>) -> R<EnteredMeta<'a>> {
    let settings = CallerSettings::enter(&mut rt.elab().m, m);
    let (entry, (entry_postponed, pending)) = match sync_context(rt, m, None).and_then(|entry| {
        super::postponed::read_state(rt, m.sref).map(|state| (entry, state))
    }) {
        Ok(state) => state,
        Err(error) => {
            settings.restore(&mut rt.elab().m);
            return Err(error);
        }
    };
    let pending = rt.elab().m.replace_postponed_levels(pending);
    Ok(EnteredMeta { m, entry, settings, config: None, pending, entry_postponed, reduction: None,
        outer_diagnostics: rt.elab().m.opts().diagnostics, smart_unfolding: None, view: None, branch: None, records: None,
        outer_refused: Vec::new() })
}

/// After the call: write what the engine added that Lean reaches from `roots` (the call's results) into
/// `Meta.State`.
pub(super) fn leave<'a, C: Core>(rt: &mut Rt<H<C>>, old: EnteredMeta<'a>, roots: &[Expr]) -> R<ExitedMeta<'a>> {
    let m = old.m.sref.with_value(rt, |st| st.mctx().to_owned());
    leave_from(rt, old, roots, m)
}

/// Publish against the supplied (owned) entry context, even if a callback changed Lean's current context.
pub(super) fn leave_from<'a, C: Core>(rt: &mut Rt<H<C>>, old: EnteredMeta<'a>, roots: &[Expr], m: Obj<lean_rt::views::MetavarContext>) -> R<ExitedMeta<'a>> {
    let caller = ExitedMeta { m: old.m, entry: old.entry };
    // The call's Meta traces join the caller's at its end, before the caller's next own trace node.
    emit_meta_traces(rt, old.m.cctx)?;
    let mut roots = std::borrow::Cow::Borrowed(roots);
    super::postponed::extend_roots(&mut rt.elab().m, &mut roots);
    exit_config(rt, old)?;
    let m2 = state::write_back(rt, m, &roots)?;
    state::publish_context(rt, caller.m.sref, m2)?;
    Ok(caller)
}

/// Advance the name generator of the Core state `cs_ref` (borrowed) by `drawn` names (`Leap.advanceNGen`).
pub(super) fn advance_ngen<C: Core>(rt: &mut Rt<H<C>>, csref: Ref<'_, StRef<lean::CoreState>>, drawn: u64) -> R<()> {
    if drawn == 0 {
        return Ok(());
    }
    let n = Obj::<Nat>::of_u64(drawn);
    csref.take_with(rt, |rt, st| Ok((lean_rt::calls::advance_ngen(rt, st, n.borrow())?, ())))
}

/// Bring back the engine's Meta settings `enter` replaced: the let variables `whnf` unfolded under
/// `trackZetaDelta` go to `Meta.State.zetaDeltaFVarIds`, and an exception of Lean code's unfolding predicate stops
/// the call.
pub(super) fn exit_config<C: Core>(rt: &mut Rt<H<C>>, old: EnteredMeta<'_>) -> R<()> {
    exit_meta(rt, old, true)
}

pub(super) fn abort<C: Core, T>(rt: &mut Rt<H<C>>, old: EnteredMeta<'_>, err: lean_rt::interp::Trap) -> R<T> {
    let _ = exit_meta(rt, old, false);
    Err(err)
}

fn exit_meta<C: Core>(rt: &mut Rt<H<C>>, old: EnteredMeta<'_>, publish: bool) -> R<()> {
    let m = old.m;
    if let Some(outer) = old.branch { super::leave_caller(rt, outer); }
    let pending = rt.elab().m.replace_postponed_levels(old.pending);
    let written = if publish { super::postponed::write_state(rt, m.sref, &pending, old.entry_postponed.as_ref(), m.cctx, m.ctx) } else { Ok(()) };
    old.settings.restore(&mut rt.elab().m);
    let Some(config) = old.config else { return written };
    let engine = &mut rt.elab().m;
    engine.exit_smart_unfolding(old.smart_unfolding);
    engine.opts_mut().diagnostics = old.outer_diagnostics;
    let reduction = old.reduction.map(|outer| std::mem::replace(engine.reduction_diagnostics(), outer));
    let tracked = engine.exit_meta_config(config);
    engine.leave_view(old.view);
    // The names Lean's implementation would have drawn during the call.
    let (mark, cs_ref, scope, outer_depth) = rt.host.fresh_marks.pop().expect("an engine call's entry mark");
    if let Some(records) = old.records {
        super::layers::leave_into(rt, records, cs_ref.borrow())?;
    }
    rt.elab().m.replace_recursion_depth(outer_depth);
    super::messages::leave(rt, scope)?;
    written?;
    let refused = rt.elab().m.take_refused_exponents();
    rt.elab().m.restore_refused_exponents(old.outer_refused);
    // A call that reached `maxRecDepth` returned Lean's runtime exception; the limit is the caller's again.
    rt.elab().m.take_rec_depth_exceeded();
    if publish {
        log_refused_exponents(rt, m, refused)?;
    }
    if publish && let Some(reduction) = reduction {
        super::diagnostics::publish(rt, m.sref, reduction)?;
    }
    let drawn = rt.elab().m.lean_fresh() - mark;
    advance_ngen(rt, m.csref, drawn)?;
    if let Some(msg) = rt.host.unfold_failure.take() {
        return trap(msg);
    }
    if tracked.is_empty() {
        return Ok(());
    }
    let mut ids: Vec<_> = tracked.into_iter().map(|x| handles::fvar_name(&mut rt.host, x)).collect();
    ids.sort_by_key(|o| o.borrow().addr());
    add_zeta_delta_fvar_ids(rt, m.sref, Obj::array_of(ids.into_iter()))
}

/// Flush any queued exponent/shift warnings into `cctx`/`csref` before invoking a Lean callback
/// (so a callback's own `Core.saveState`/`restore` does not roll back warnings logged earlier).
pub(super) fn flush_refused_exponents<C: Core>(
    rt: &mut Rt<H<C>>,
    cctx: Ref<'_, lean::CoreContext>,
    csref: Ref<'_, StRef<lean::CoreState>>,
) -> R<()> {
    let refused = rt.elab().m.take_refused_exponents();
    if refused.is_empty() {
        return Ok(());
    }
    log_refused_exponents_to(rt, cctx, csref, refused)
}

/// The warnings of Lean's `checkExponent`/`checkShiftLeft` for operations a call refused, in the caller's Core
/// context and state (borrowed): its reference, and its message log's kinds logged once.
fn log_refused_exponents<C: Core>(rt: &mut Rt<H<C>>, m: MetaRefs<'_>, refused: Vec<crate::meta::SafeOpWarning>) -> R<()> {
    log_refused_exponents_to(rt, m.cctx, m.csref, refused)
}

fn log_refused_exponents_to<C: Core>(
    rt: &mut Rt<H<C>>,
    cctx: Ref<'_, lean::CoreContext>,
    csref: Ref<'_, StRef<lean::CoreState>>,
    refused: Vec<crate::meta::SafeOpWarning>,
) -> R<()> {
    for w in refused {
        let r = match w {
            crate::meta::SafeOpWarning::Exponent(n) => {
                let n = Obj::<Nat>::of_big(num_bigint::BigInt::from(n));
                lean_rt::calls::warn_exponent(rt, n, cctx, csref, Erased)?
            }
            crate::meta::SafeOpWarning::ShiftLeft(a, n) => {
                let a = Obj::<Nat>::of_big(num_bigint::BigInt::from(a));
                let n = Obj::<Nat>::of_big(num_bigint::BigInt::from(n));
                lean_rt::calls::warn_shift_left(rt, a.borrow(), n, cctx, csref, Erased)?
            }
        };
        if r.borrow().tag() != 0 { return trap("logging an exponent/shift warning threw an exception"); }
    }
    Ok(())
}

/// Interpret the free variable names of a Lean expression in the caller's local context.
pub(super) fn in_context<C: Core>(rt: &mut Rt<H<C>>, e: Expr) -> Expr {
    let m = &mut rt.elab().m;
    m.fvars_in_context(m.lctx(), e)
}

/// Add the caller's auxiliary declarations (`LocalContext.auxDeclToFullName` of `mctx`'s local context) to the native
/// elaborator's for a term elaboration, as name resolution reads them; returns how many it had.
fn enter_aux_decls<C: Core>(rt: &mut Rt<H<C>>, mctx: Ref<'_, lean::MetaContext>) -> R<usize> {
    let before = rt.elab().aux_rec_decls.len();
    let ds = lean_rt::calls::aux_decls(rt, mctx.lctx())?;
    let here: rustc_hash::FxHashSet<u32> = {
        let m = &rt.elab().m;
        m.ctx_fvars(m.lctx()).into_iter().collect()
    };
    for d in ds.borrow().iter() {
        // `FVarId`, a structure of one field, is its `Name`.
        let key = lean_rt::name::NameRef(d.fst());
        let alt = rt.host.hs.fvar_alts().get(&key).and_then(|xs| xs.iter().copied().find(|x| here.contains(x)));
        let Some(x) = alt.or_else(|| rt.host.hs.fvar_of.get(&key).copied()) else {
            std::rc::Rc::make_mut(&mut rt.elab().aux_rec_decls).truncate(before);
            return trap("an auxiliary declaration the engine does not know");
        };
        let n = super::syntax::native_name_ref(&mut rt.host, d.snd());
        let e = rt.elab();
        if e.aux_rec_name(x).is_none() {
            std::rc::Rc::make_mut(&mut e.aux_rec_decls).push((x, n));
        }
    }
    Ok(before)
}

/// The engine term of Lean code's `o` (borrowed) in the current context (`in_context`).
pub(super) fn to_expr_here<C: Core>(rt: &mut Rt<H<C>>, o: Ref<'_, lean::Expr>) -> R<Expr> {
    let e = to_expr(&mut rt.host, o.erase())?;
    Ok(in_context(rt, e))
}


/// The error `throwError msg` raises: `Exception.error ref (MessageData.ofFormat (format msg))`.
pub(super) fn meta_error<C: Core>(rt: &mut Rt<H<C>>, msg: &str) -> R<Obj> {
    meta_result::<C, Any>(rt, msg).map(Obj::erase)
}

/// The `IO` error result of Lean's `throwError msg`.
pub(super) fn meta_result<C: Core, T>(rt: &mut Rt<H<C>>, msg: &str) -> R<Obj<IoResult<T>>> {
    Ok(Obj::<IoResult<T>>::error(error_exception(rt, msg)?))
}

/// Lean's error `Exception` with text `msg`.
fn error_exception<C: Core>(rt: &mut Rt<H<C>>, msg: &str) -> R<Obj> {
    if rt.trace_frames {
        eprintln!("[meta] error {msg} (in {})", rt.current_frames());
    }
    lean_rt::calls::mk_error(rt, Obj::string_of(msg))
}

impl EnteredMeta<'_> {
    /// Write back and number the call's variables before projecting a captured error.
    /// The throwing action runs in Lean and can itself call back into native Meta.
    pub(super) fn leave_error<C: Core, T: lean_rt::verified::Shape>(self, rt: &mut Rt<H<C>>, err: crate::meta::Ex) -> R<Obj<IoResult<T>>> {
        leave(rt, self, &[])?.ex_result(rt, err)
    }
}

/// Native whnf can stop at the limit with a partially reduced term. Report
/// the limit before a caller can mistake that term for a normal form or an
/// ordinary type error. An exception already raised by Lean keeps its data.
fn reduction_result<C: Core, T>(rt: &mut Rt<H<C>>, r: crate::meta::R<T>) -> crate::meta::R<T> {
    if !rt.elab().m.take_rec_depth_exceeded() {
        return r;
    }
    match r {
        Err(e) if e.is_runtime() => Err(e),
        _ => Err(crate::meta::Runtime::limit(crate::meta::RuntimeLimit::RecDepth, crate::meta::MAX_REC_DEPTH_MESSAGE).raise()),
    }
}

#[inline]
fn is_unreducible_fvar(lctx: Ref<'_, lean::LocalContext>, id: Ref<'_, lean::Name>) -> bool {
    super::phm::id_value(lctx.fvar_id_to_decl(), id).is_some_and(|d| match d.view() {
        lean::LocalDeclView::Cdecl(_) => true,
        lean::LocalDeclView::Ldecl(l) => l.nondep(),
    })
}

#[inline]
fn is_nat_const(name: Ref<'_, lean::Name>) -> bool {
    match name.view() {
        lean_rt::views::NameView::Str(s) => match s.pre().view() {
            lean_rt::views::NameView::Str(p) => p.pre().is_scalar() && p.str().bytes() == b"Nat",
            _ => false,
        },
        _ => false,
    }
}

enum WhnfCase {
    Value,
    Reduce,
    Lean,
}

/// Follow the easy cases in the caller's state. The remaining term goes to
/// the continuation, or to Lean for a loose bvar or an unknown free variable.
fn whnf_easy_cases_of<C: Core>(rt: &mut Rt<H<C>>, e: &mut Obj<lean::Expr>, m: MetaRefs<'_>) -> R<WhnfCase> {
    loop {
        *e = match e.borrow().view(rt)? {
            ExprView::Sort(_) | ExprView::Lam(_) | ExprView::ForallE(_) | ExprView::Lit(_) => return Ok(WhnfCase::Value),
            ExprView::Mdata(v) => v.expr(rt)?.to_owned(),
            ExprView::Fvar(v) => {
                let id = v.fvar_id(rt)?;
                let Some(decl) = super::phm::id_value(m.ctx.lctx().fvar_id_to_decl(), id) else {
                    return Ok(WhnfCase::Lean);
                };
                let lean::LocalDeclView::Ldecl(decl) = decl.view() else { return Ok(WhnfCase::Value) };
                // Any kind but default is an implementation detail.
                if decl.nondep() || (decl.kind() == 0 && !m.ctx.keyed_config().config().zeta_delta()
                    && terms::name_tree_value(m.ctx.zeta_delta_set(), id).is_none())
                {
                    return Ok(WhnfCase::Value);
                }
                if m.ctx.track_zeta_delta() {
                    add_zeta_delta_fvar_ids(rt, m.sref, Obj::array_of(std::iter::once(id.to_owned())))?;
                }
                decl.value().to_owned()
            }
            ExprView::Mvar(v) => {
                let id = v.mvar_id(rt)?;
                let value = m.sref.with_value(rt, |st| super::phm::id_value(st.mctx().e_assignment(), id).map(|v| v.to_owned()));
                let Some(value) = value else { return Ok(WhnfCase::Value) };
                value
            }
            ExprView::Bvar(_) => return Ok(WhnfCase::Lean),
            ExprView::App(_) | ExprView::Const(_) | ExprView::LetE(_) | ExprView::Proj(_) => return Ok(WhnfCase::Reduce),
        };
    }
}

/// Head of `term` along `Expr.app` chains, walking `K_EXPR` handles directly in the native store without projecting.
enum WhnfHead<'a> {
    Fvar(Ref<'a, lean::Name>),
    FvarOwned(Obj<lean::Name>),
    Const(Ref<'a, lean::Name>),
    ConstNative(crate::name::Name, Obj<lean::Name>),
    Other,
}

fn whnf_head<'a, C: Core>(rt: &mut Rt<H<C>>, term: Ref<'a, lean::Expr>) -> R<(bool, WhnfHead<'a>)> {
    let mut is_app = false;
    let mut head = term;
    loop {
        if head.is_external() && let Some(native) = handles::expr_handle(&mut rt.host, head.erase())? {
            let (h, nargs) = rt.elab().m.st_ref().app_head(native);
            is_app |= nargs > 0;
            return Ok((is_app, match rt.elab().m.st_ref().get(h) {
                E::FVar(x) => WhnfHead::FvarOwned(handles::fvar_name(&mut rt.host, x)),
                E::Const(c, _) => WhnfHead::ConstNative(c, super::syntax::lean_name_owned(&mut rt.host, c)),
                _ => WhnfHead::Other,
            }));
        }
        match head.view(rt)? {
            ExprView::App(app) => {
                is_app = true;
                head = app.fn_(rt)?;
            }
            ExprView::Fvar(v) => return Ok((is_app, WhnfHead::Fvar(v.fvar_id(rt)?))),
            ExprView::Const(c) => return Ok((is_app, WhnfHead::Const(c.decl_name(rt)?))),
            _ => return Ok((is_app, WhnfHead::Other)),
        }
    }
}

/// Fast path for `whnf` when the head is guaranteed not to reduce at transparency `mode`, avoiding
/// `m.enter` / `sync_context` / `to_expr` / `leave` while still enforcing recursion depth and heartbeats.
fn whnf_unchanged<C: Core>(rt: &mut Rt<H<C>>, term: Ref<'_, lean::Expr>, m: MetaRefs<'_>, mode: u8) -> R<Option<Obj<IoResult<lean::Expr>>>> {
    if super::options::core_diag(m.cctx) {
        return Ok(None);
    }
    let custom_unfold = m.ctx.custom_can_unfold_predicate().get().is_some()
        || m.ctx.keyed_config().config().can_unfold_predicate_config() != 0;
    let (is_app, head) = whnf_head(rt, term)?;
    let (native_hint, name_owned, name_ref);
    let unchanged = match head {
        WhnfHead::Fvar(id) => is_unreducible_fvar(m.ctx.lctx(), id),
        WhnfHead::FvarOwned(id) => is_unreducible_fvar(m.ctx.lctx(), id.borrow()),
        WhnfHead::Other => false,
        WhnfHead::Const(_) | WhnfHead::ConstNative(_, _) => {
            match head {
                WhnfHead::Const(n) => { native_hint = None; name_owned = None; name_ref = Some(n); }
                WhnfHead::ConstNative(c, o) => { native_hint = Some(c); name_owned = Some(o); name_ref = None; }
                _ => unreachable!(),
            }
            let name = match (&name_owned, name_ref) {
                (Some(o), _) => o.borrow(),
                (_, Some(r)) => r,
                _ => unreachable!(),
            };
            // The state is read, not held: a write to it while a copy is alive would copy it whole.
            let (env_opt, info) = {
                let core = m.csref.get_owned();
                let env = core.borrow().env();
                let info = super::env::lookup_constant_info(rt, env, name)?;
                let need_env = mode != 0 && mode != 4 && info.as_ref().is_some_and(|ci| matches!(ci.borrow().view(), lean::ConstantInfoView::DefnInfo(_)));
                (need_env.then(|| env.to_owned()), info)
            };
            let Some(info) = info else { return Ok(None) };
            use lean::ConstantInfoView as V;
            match info.borrow().view() {
                V::InductInfo(_) | V::ThmInfo(_) | V::OpaqueInfo(_) | V::AxiomInfo(_) => true,
                V::CtorInfo(_) => !is_app || !is_nat_const(name),
                V::RecInfo(_) | V::QuotInfo(_) => !is_app,
                V::DefnInfo(_) => {
                    if custom_unfold || mode == 0 || (is_app && is_nat_const(name)) {
                        false
                    } else {
                        let native = native_hint.unwrap_or_else(|| super::syntax::native_name_ref(&mut rt.host, name));
                        let meta = &rt.elab().m;
                        let imported = meta.env().index_of(native).is_some_and(|i| i < meta.env().imported_len());
                        if !imported || meta.is_hidden(native) || meta.info().matchers.contains_key(&native) || meta.info().aux_recursors.contains(&native) {
                            false
                        } else if mode == 4 {
                            true
                        } else if matches!(mode, 3 | 5) && is_app && meta.info().projections.get(&native).is_some_and(|p| p.from_class) {
                            false
                        } else {
                            use crate::info::Red;
                            let red = meta.info().red(native);
                            let native_unfolds = match mode {
                                1 => red != Red::Irreducible,
                                2 => red == Red::Reducible,
                                3 => matches!(red, Red::Reducible | Red::InstanceReducible),
                                5 => matches!(red, Red::Reducible | Red::InstanceReducible | Red::ImplicitReducible),
                                _ => true,
                            };
                            if native_unfolds {
                                false
                            } else {
                                let env = env_opt.expect("env cloned for DefnInfo");
                                let status = reducibility_status_cached(rt, env.borrow(), name)?;
                                match mode {
                                    1 => status == 2,
                                    2 => status != 0,
                                    3 => status != 0 && status != 4,
                                    5 => !matches!(status, 0 | 3 | 4),
                                    _ => false,
                                }
                            }
                        }
                    }
                }
            }
        }
    };
    if !unchanged {
        return Ok(None);
    }
    let mut depth = core_recursion_depth(m.cctx);
    if let Err(error) = depth.enter(0) {
        let ex = exception_with_ref(rt, error, |_| m.cctx.ref_().to_owned())?;
        return Ok(Some(Obj::<IoResult<lean::Expr>>::error(ex)));
    }
    if let Some(err) = check_system_of(rt, Err("whnf"), m.cctx, m.csref)? {
        return Ok(Some(err.rethrow()));
    }
    Ok(Some(Obj::<IoResult<lean::Expr>>::ok(term.to_owned())))
}

// `whnf (e) (ctx) (sref) (cctx) (csref) (world)`.
fn whnf_enter<C: Core>(rt: &mut Rt<H<C>>, e: Ref<'_, lean::Expr>, m: MetaRefs<'_>) -> R<Obj<IoResult<lean::Expr>>> {
    let cfg = m.ctx.keyed_config().config();
    let old = if cfg.transparency() == 2 && !m.ctx.track_zeta_delta() && m.ctx.zeta_delta_set().is_scalar()
        && m.ctx.custom_can_unfold_predicate().get().is_none() && cfg.can_unfold_predicate_config() == 0
        && !super::options::core_diag(m.cctx)
    {
        let exported = m.csref.with_value(rt, |st| super::env::Env::lean(st.env()).exporting());
        enter_in_view(rt, m, exported, Some(e))?
    } else { m.enter(rt)? };
    let x = entered_try!(rt, old, to_expr_here(rt, e));
    let r = rt.elab().m.whnf(x);
    let r = match reduction_result(rt, r) {
        Ok(r) => r,
        Err(e) => return old.leave_error(rt, e),
    };
    leave(rt, old, &[r])?;
    Ok(Obj::<IoResult<lean::Expr>>::ok(lean_expr(&mut rt.host, r)))
}

/// Reduce at the requested transparency. On `Err`, Lean takes the remaining
/// term in the caller's state, including any zeta-delta tracking so far.
fn whnf_of<C: Core>(rt: &mut Rt<H<C>>, mut e: Obj<lean::Expr>, m: MetaRefs<'_>, mode: u8) -> R<Result<Obj<IoResult<lean::Expr>>, Obj<lean::Expr>>> {
    if !m.native_with_rec_depth(rt) { return Ok(Err(e)); }
    match whnf_easy_cases_of(rt, &mut e, m)? {
        WhnfCase::Value => return Ok(Ok(Obj::<IoResult<lean::Expr>>::ok(e))),
        WhnfCase::Lean => return Ok(Err(e)),
        WhnfCase::Reduce => {}
    }
    if let Some(value) = whnf_unchanged(rt, e.borrow(), m, mode)? { return Ok(Ok(value)); }
    if !m.cheap_whnf_sync(rt) || keep_lean_expr(rt, e.borrow())? { return Ok(Err(e)); }
    let keyed = m.ctx.keyed_config();
    if keyed.config().transparency() == mode {
        return whnf_enter(rt, e.borrow(), m).map(Ok);
    }
    let keyed = lean_rt::calls::config_set_transparency(rt, mode, keyed.to_owned())?;
    let mut ctx = m.ctx.to_owned().into_mut();
    ctx.set_keyed_config(keyed);
    let ctx = ctx.into_obj();
    whnf_enter(rt, e.borrow(), MetaRefs { ctx: ctx.borrow(), ..m }).map(Ok)
}

/// `Core.checkInterrupted` in the caller's `CoreM` (`cctx`, `csref`); Lean constructs the interrupt exception.
pub(super) fn check_interrupted_of<C: Core>(
    rt: &mut Rt<H<C>>,
    cctx: Ref<'_, lean::CoreContext>,
    csref: Ref<'_, StRef<lean::CoreState>>,
) -> R<Option<Obj<IoResult<Any>>>> {
    let cold = cctx.to_cold();
    if let Some(token) = cold.cancel_tk().get() && token.set_ref().with_value(rt, |set| set.obj_tag() != 0) {
        return lean_rt::calls::throw_interrupt(rt, cctx, csref, Erased).map(Some);
    }
    Ok(None)
}

/// `Core.checkSystem moduleName`'s common case in the caller's `CoreM` (`cctx`, `csref`); Lean constructs cancellation
/// and timeout exceptions.
pub(super) fn check_system_of<C: Core>(
    rt: &mut Rt<H<C>>, module: Result<Ref<'_, lean_rt::view::Str>, &str>,
    cctx: Ref<'_, lean::CoreContext>, csref: Ref<'_, StRef<lean::CoreState>>,
) -> R<Option<Obj<IoResult<Any>>>> {
    if let Some(err) = check_interrupted_of(rt, cctx, csref)? {
        return Ok(Some(err));
    }
    let cold = cctx.to_cold();
    // `checkMaxHeartbeats`.
    let (limit, init) = (cold.max_heartbeats(), cold.init_heartbeats());
    let max = match limit.small() {
        Some(v) => v as u64,
        None => limit.to_machine::<u64>().unwrap_or(0),
    };
    if max != 0 {
        let now = if rt.host.has_elab() { rt.elab().m.heartbeats() } else { lean_rt::obj::heartbeats() };
        let init_val = match init.small() {
            Some(v) => v as u64,
            None => init.to_machine::<u64>().unwrap_or(u64::MAX),
        };
        if now.saturating_sub(init_val) > max {
            let label = match module {
                Ok(s) => s.to_owned(),
                Err(s) => Obj::<lean_rt::view::Str>::string_of(s),
            };
            return lean_rt::calls::throw_heartbeats(rt, label, limit, cctx, csref, Erased).map(Some);
        }
    }
    Ok(None)
}


/// `withSynthesizeImp k postpone` and `withSynthesizeLightImp k` with the term state reference `tsref`: Lean's body
/// (`lean`), whose `pendingMVars := []` and `pendingMVars ++ pendingMVarsSaved` scope the engine's pending list too,
/// so that its synthesis sees only what `k` registered.
fn with_synthesis_scope<C: Core, T>(rt: &mut Rt<H<C>>, tsref: Ref<'_, StRef<lean::TermState>>, lean: impl FnOnce(&mut Rt<H<C>>) -> R<T>) -> R<T> {
    with_term_state(rt, tsref, |rt| {
        let saved = std::mem::take(&mut rt.elab().pending);
        let owner = rt.host.term_states.current;
        rt.host.term_states.synthesis_scopes.push(SynthesisScope {
            owner,
            saved: saved.iter().copied().collect(),
        });
        // Give the inner scope its own `Term.State` pointer so a `Term.saveState` inside `k` restores the empty
        // inner pending list rather than the outer scope's.
        sync_out_term_state(rt, tsref);
        let r = lean(rt);
        sync_in_term_state(rt, tsref);
        let scope = rt.host.term_states.synthesis_scopes.pop().expect("synthesis scope");
        assert_eq!(scope.owner, owner);
        let e = rt.elab();
        let mut new = std::mem::replace(&mut e.pending, saved);
        new.retain(|id| !scope.saved.contains(id));
        rt.host.term_states.scope_pending(owner, &mut new);
        let e = rt.elab();
        e.pending.extend(new);
        r
    })
}

/// `Lean.Elab.Term.saveState` (and `._redArg`), Lean's result `r` for the term state reference `tsref`: record the
/// saved `Term.State` pointer with the owner's current native term state so a later `SavedState.restore` always finds
/// it, even if Lean mutated `Term.State` between native calls before calling `saveState`.
fn term_save_state_of<C: Core>(rt: &mut Rt<H<C>>, tsref: Ref<'_, StRef<lean::TermState>>, r: Obj<IoResult<lean::TermSavedState>>) -> R<Obj<IoResult<lean::TermSavedState>>> {
    let (saved, key) = match r.borrow().view() {
        lean::EstOutView::Ok(v) => (v.field0().to_owned(), v.field0().elab().addr()),
        lean::EstOutView::Error(_) => return Ok(r),
    };
    let owner = rt.host.term_states.owner_of(tsref);
    let is_current = owner == rt.host.term_states.current;
    // If Lean restored `*tsref` to an earlier recorded `Term.State` (e.g. `set s` in
    // `withoutModifyingElabMetaStateWithInfo`) before calling `saveState`, restore that snapshot
    // instead of overwriting it with the discarded native state.
    let action = {
        let is_last = rt.host.term_states.last_of(tsref, owner) == Some(key);
        let slot = rt.host.term_states.own.get(&owner);
        match slot.and_then(|s| s.versions.get(&key).map(|(_, v)| (is_last, v))) {
            Some((false, v)) => Some(Ok(v.clone())),
            Some((true, v)) => {
                if is_current && !v.holds(rt.host.elab_ref()) {
                    Some(Err(()))
                } else {
                    None
                }
            }
            None => None,
        }
    };
    match action {
        Some(Ok(restored)) => {
            restore_term_state(rt, owner, restored);
            rt.host.term_states.set_last_of(tsref, owner, key);
        }
        Some(Err(())) => {
            // The saved state and the reference (when it still holds it) take a fresh copy, the native state's version.
            drop(r);
            let fresh = saved.borrow().elab().copy_ctor();
            let fresh_key = fresh.borrow().addr();
            let cell = tsref;
            if cell.with_value(rt, |st| st.addr()) == key {
                drop(cell.swap(rt, fresh.clone())?);
            }
            let mut saved = saved.into_mut();
            saved.set_elab(fresh.clone());
            let captured = NativeTermState::capture(rt.elab());
            rt.host.term_states.own.entry(owner).or_default().record_version(fresh_key, fresh.erase(), captured);
            rt.host.term_states.set_last_of(tsref, owner, fresh_key);
            return Ok(Obj::<IoResult<lean::TermSavedState>>::ok(saved.into_obj()));
        }
        None => {
            if !rt.host.term_states.own.get(&owner).is_some_and(|s| s.versions.contains_key(&key)) {
                let captured = if is_current {
                    NativeTermState::capture(rt.elab())
                } else {
                    rt.host.term_states.own.get(&owner).map(|s| s.suspended.clone()).unwrap_or_default()
                };
                if !is_current && owner != 0 {
                    rt.host.term_states.own.entry(owner).or_insert_with(|| {
                        TermStateSlot { _reference: Some(tsref.erase().to_owned()), ..Default::default() }
                    });
                }
                let elab = saved.borrow().elab().to_owned();
                rt.host.term_states.own.entry(owner).or_default().record_version(key, elab.erase(), captured);
            }
            rt.host.term_states.set_last_of(tsref, owner, key);
        }
    }
    Ok(r)
}

/// `Lean.Elab.Term.SavedState.restore s` with the term state reference `tsref`, after Lean's (`lean`), which restores
/// `s.meta`, writes `s.elab` into `tsref`, and (when `restoreInfo == false`) calls `setInfoState`, which allocates a
/// fresh `Term.State` copy in `tsref`: look up `s.elab` to restore the native term state and record the post-restore
/// `*tsref` pointer.
fn term_saved_state_restore_of<C: Core>(rt: &mut Rt<H<C>>, s: Ref<'_, lean::TermSavedState>, tsref: Ref<'_, StRef<lean::TermState>>, lean: impl FnOnce(&mut Rt<H<C>>) -> R<Obj<IoResult<Any>>>) -> R<Obj<IoResult<Any>>> {
    let saved_key = s.elab().addr();
    let r = lean(rt)?;
    if r.borrow().tag() == 0 {
        let owner = rt.host.term_states.owner_of(tsref);
        sync_restored_term_state_from(rt, tsref, owner, saved_key);
    }
    Ok(r)
}

/// `FVarId.getType id` in the caller's `MetaM` (`mctx`): the declared type, else `throwUnknownFVarId` in the Core
/// context and state reference `core`.
fn fvar_type_of<C: Core>(rt: &mut Rt<H<C>>, id: Ref<'_, lean::Name>, mctx: Ref<'_, lean::MetaContext>, cctx: Ref<'_, lean::CoreContext>, csref: Ref<'_, StRef<lean::CoreState>>) -> R<Obj<IoResult<lean::Expr>>> {
    if let Some(decl) = super::phm::id_value(mctx.lctx().fvar_id_to_decl(), id) {
        let ty = match decl.view() {
            lean::LocalDeclView::Cdecl(c) => c.type_(),
            lean::LocalDeclView::Ldecl(l) => l.type_(),
        };
        return Ok(Obj::<IoResult<lean::Expr>>::ok(ty.to_owned()));
    }
    lean_rt::calls::throw_unknown_fvar_id(rt, id.to_owned(), cctx, csref, Erased).map(Obj::rethrow)
}

/// Head constant name of `e` when `e` is a `Const` or an `App` spine headed by a `Const` (with no `MData` along the
/// spine). Walks `K_EXPR` handles directly in the native store without projecting intermediate handles.
fn head_const_name<C: Core>(rt: &mut Rt<H<C>>, e: Ref<'_, lean::Expr>) -> R<Option<Obj<lean::Name>>> {
    if let Some(native) = handles::expr_handle(&mut rt.host, e.erase())? {
        let head = {
            let st = rt.elab().m.st_ref();
            st.get(st.app_fn(native))
        };
        return Ok(match head {
            E::Const(c, _) => Some(super::syntax::lean_name_owned(&mut rt.host, c)),
            _ => None,
        });
    }
    let mut head = e;
    while let ExprView::App(app) = head.view(rt)? {
        head = app.fn_(rt)?;
    }
    Ok(match head.view(rt)? {
        ExprView::Const(c) => Some(c.decl_name(rt)?.to_owned()),
        _ => None,
    })
}

/// Whether `whnfCore e` is guaranteed to return `e` unchanged without side effects or importing the caller's context.
fn whnf_core_unchanged<C: Core>(rt: &mut Rt<H<C>>, e: Ref<'_, lean::Expr>, m: MetaRefs<'_>) -> R<bool> {
    match e.view(rt)? {
        ExprView::Const(_) => Ok(true),
        ExprView::App(_) if !super::options::core_diag(m.cctx) => {
            let Some(name) = head_const_name(rt, e)? else { return Ok(false) };
            let info = { let core = m.csref.get_owned(); super::env::lookup_constant_info(rt, core.borrow().env(), name.borrow())? };
            let Some(info) = info else { return Ok(false) };
            use lean::ConstantInfoView as V;
            match info.borrow().view() {
                V::InductInfo(_) | V::CtorInfo(_) | V::ThmInfo(_) | V::OpaqueInfo(_) | V::AxiomInfo(_) => Ok(true),
                V::DefnInfo(_) => {
                    let native = super::syntax::native_name_ref(&mut rt.host, name.borrow());
                    let meta = &rt.elab().m;
                    let imported = meta.env().index_of(native).is_some_and(|i| i < meta.env().imported_len());
                    Ok(imported && !meta.info().matchers.contains_key(&native) && !meta.info().aux_recursors.contains(&native))
                }
                V::RecInfo(_) | V::QuotInfo(_) => Ok(false),
            }
        }
        _ => Ok(false),
    }
}

/// Whether `whnfCore e` returns `e` unchanged and `unfoldDefinition? e (ignoreTransparency := false)` returns `none`,
/// without importing the caller's local context.
pub(super) fn discr_step_unchanged<C: Core>(rt: &mut Rt<H<C>>, e: Ref<'_, lean::Expr>, m: super::metam::MetaArgs<'_>) -> R<bool> {
    match e.view(rt)? {
        ExprView::Sort(_) | ExprView::Lam(_) | ExprView::ForallE(_) | ExprView::Lit(_) => Ok(true),
        ExprView::Const(_) | ExprView::App(_) if !super::options::core_diag(m.core_ctx) => {
            let custom_unfold = m.ctx.custom_can_unfold_predicate().get().is_some()
                || m.ctx.keyed_config().config().can_unfold_predicate_config() != 0;
            let mode = m.ctx.keyed_config().config().transparency();
            if !matches!(mode, 1 | 2 | 4) {
                return Ok(false);
            }
            let Some(name) = head_const_name(rt, e)? else { return Ok(false) };
            let (env, info) = {
                let core = m.core_state.get_owned();
                let env = core.borrow().env().to_owned();
                let info = super::env::lookup_constant_info(rt, env.borrow(), name.borrow())?;
                (env, info)
            };
            let Some(info) = info else { return Ok(false) };
            use lean::ConstantInfoView as V;
            match info.borrow().view() {
                V::InductInfo(_) | V::CtorInfo(_) | V::ThmInfo(_) | V::OpaqueInfo(_) | V::AxiomInfo(_) => Ok(true),
                V::DefnInfo(_) => {
                    if custom_unfold {
                        return Ok(false);
                    }
                    let native = super::syntax::native_name_ref(&mut rt.host, name.borrow());
                    let meta = &rt.elab().m;
                    let imported = meta.env().index_of(native).is_some_and(|i| i < meta.env().imported_len());
                    if !imported || meta.is_hidden(native) || meta.info().matchers.contains_key(&native) || meta.info().aux_recursors.contains(&native) {
                        return Ok(false);
                    }
                    if mode == 4 {
                        return Ok(true);
                    }
                    use crate::info::Red;
                    let red = meta.info().red(native);
                    if (mode == 2 && red == Red::Reducible) || (mode == 1 && red != Red::Irreducible) {
                        return Ok(false);
                    }
                    let status = reducibility_status_cached(rt, env.borrow(), name.borrow())?;
                    Ok(match mode {
                        2 => status != 0,
                        1 => status == 2,
                        _ => false,
                    })
                }
                V::RecInfo(_) | V::QuotInfo(_) => Ok(false),
            }
        }
        _ => Ok(false),
    }
}

/// Reduce with `whnfCore`, choosing the engine as for `whnf`.
fn whnf_core_of<C: Core>(
    rt: &mut Rt<H<C>>, mut e: Obj<lean::Expr>, m: MetaRefs<'_>,
) -> R<Result<Obj<IoResult<lean::Expr>>, Obj<lean::Expr>>> {
    // whnfCore itself does not enter a level. Its nested reductions use the
    // unmodified depth and limit, including when both are equal.
    if m.scalar_depth().is_none() || !m.native(rt) { return Ok(Err(e)); }
    match whnf_easy_cases_of(rt, &mut e, m)? {
        WhnfCase::Value => return Ok(Ok(Obj::<IoResult<lean::Expr>>::ok(e))),
        WhnfCase::Lean => return Ok(Err(e)),
        WhnfCase::Reduce => {}
    }
    if whnf_core_unchanged(rt, e.borrow(), m)? {
        return Ok(Ok(Obj::<IoResult<lean::Expr>>::ok(e)));
    }
    if !m.cheap_whnf_sync(rt) || keep_lean_expr(rt, e.borrow())? { return Ok(Err(e)); }
    whnf_core_enter(rt, e.borrow(), m).map(Ok)
}

fn whnf_core_enter<C: Core>(rt: &mut Rt<H<C>>, e: Ref<'_, lean::Expr>, m: MetaRefs<'_>) -> R<Obj<IoResult<lean::Expr>>> {
    let old = m.enter(rt)?;
    let x = entered_try!(rt, old, to_expr_here(rt, e));
    let r = rt.elab().m.whnf_core(x);
    let r = match reduction_result(rt, r) {
        Ok(r) => r,
        Err(e) => return old.leave_error(rt, e),
    };
    leave(rt, old, &[r])?;
    Ok(Obj::<IoResult<lean::Expr>>::ok(lean_expr(&mut rt.host, r)))
}

/// `Meta.State.zetaDeltaFVarIds` of the state `sref` extended by `ids` (`Leap.addZetaDeltaFVarIds`).
fn add_zeta_delta_fvar_ids<C: Core>(rt: &mut Rt<H<C>>, sref: Ref<'_, StRef<lean::MetaState>>, ids: Obj<Array<lean::Name>>) -> R<()> {
    sref.take_with(rt, |rt, st| Ok((lean_rt::calls::add_zeta_delta_fvar_ids(rt, st, ids.borrow())?, ())))
}

/// Only definitions need the unfolding predicate; avoid building completed async tasks for the query.
fn get_unfoldable<C: Core>(rt: &mut Rt<H<C>>, name: Ref<'_, lean::Name>, m: MetaRefs<'_>, no_exception: bool) -> R<Obj<IoResult<Opt<lean::ConstantInfo>>>> {
    let none = || Ok(Obj::<IoResult<Opt<lean::ConstantInfo>>>::ok(Obj::none()));
    // The state is read, not held: `canUnfold` may write it, which would copy it whole while a copy is alive.
    let info = { let core = m.csref.get_owned(); super::env::lookup_constant_info(rt, core.borrow().env(), name)? };
    let Some(info) = info else {
        if no_exception { return none(); }
        return lean_rt::calls::throw_unknown_const(rt, name.to_owned(), m.cctx, m.csref, Erased).map(Obj::rethrow);
    };
    match info.borrow().view() {
        lean::ConstantInfoView::DefnInfo(_) => {
            let allowed = lean_rt::calls::can_unfold(rt, info.clone(), m.ctx, m.sref, m.cctx, m.csref, Erased)?;
            match allowed.into_result() {
                Err(e) => Ok(Obj::<IoResult<Opt<lean::ConstantInfo>>>::error(e)),
                Ok(yes) if yes.borrow().unbox() != 0 => Ok(Obj::<IoResult<Opt<lean::ConstantInfo>>>::ok(Obj::some(info))),
                Ok(_) => none(),
            }
        }
        // The NoEx query records the axiom it would unfold (`recordUnfoldAxiom`).
        lean::ConstantInfoView::AxiomInfo(_) if no_exception => {
            let r = lean_rt::calls::record_unfold_axiom_of(rt, name.to_owned(), m.ctx, m.sref, m.cctx, m.csref, Erased)?;
            if r.borrow().tag() != 0 { return Ok(r.rethrow()); }
            none()
        }
        _ => none(),
    }
}

/// The depth in Lean's `Expr.Data`, saturated at 255.
#[inline]
fn approx_depth<C: Core>(rt: &mut Rt<H<C>>, e: Ref<'_, lean::Expr>) -> R<u8> {
    Ok((handles::expr_data(rt, e.erase())? >> 32) as u8)
}

/// A spine at least as deep as `BudgetedCache.find?`'s comparison budget
/// cannot be compared to a fresh copy within that budget. Unfolding can
/// produce a deeper term, so retain shared arguments before substitution.
/// Native operands already have a shared identity in the store.
#[inline]
fn keep_lean_expr<C: Core>(rt: &mut Rt<H<C>>, e: Ref<'_, lean::Expr>) -> R<bool> {
    const COMPARISON_BUDGET: u8 = 64;
    Ok(!e.is_external() && approx_depth(rt, e)? >= COMPARISON_BUDGET)
}

/// Strip metadata as in `inferTypeImp` and choose one cache for inference
/// and the slow paths of `isProp` and `isProof`. The caller can bypass the
/// inference cache, including on an expression already inferred.
pub(super) fn native_infer_view<'a, C: Core>(rt: &mut Rt<H<C>>, mut e: Ref<'a, lean::Expr>, m: MetaRefs<'_>) -> R<Option<ExprView<'a>>> {
    if !m.native_with_rec_depth(rt) || !m.ctx.cache_infer_type() {
        return Ok(None);
    }
    loop {
        match e.view(rt)? {
            ExprView::Mdata(v) => e = v.expr(rt)?,
            // At saturated depth, importing every operand into the store can
            // traverse an unbounded spine. Lean's inferAppType only substitutes
            // the arguments needed by the result. The choice of cache must be
            // the same for a native handle and the corresponding Lean object.
            ExprView::App(_) | ExprView::Lam(_) | ExprView::ForallE(_) | ExprView::LetE(_) | ExprView::Proj(_)
                if approx_depth(rt, e)? == u8::MAX => return Ok(None),
            view => return Ok(Some(view)),
        }
    }
}

/// `inferType e` in the caller's `MetaM` (`m`).
fn infer_type_of<C: Core>(rt: &mut Rt<H<C>>, e: Ref<'_, lean::Expr>, view: ExprView<'_>, m: MetaRefs<'_>) -> R<Obj<IoResult<lean::Expr>>> {
    // inferFVarType and inferMVarType return the actual declaration type. Its subterms may
    // be hash-consed in the caller's state (for example, in grind's E-graph).
    let declared = match view {
        ExprView::Const(v) => {
            let name = v.decl_name(rt)?;
            let levels = v.us(rt)?;
            return infer_const_type_of(rt, name, levels, m);
        }
        ExprView::Fvar(v) => {
            let id = v.fvar_id(rt)?;
            super::phm::id_value(m.ctx.lctx().fvar_id_to_decl(), id).map(|d| match d.view() {
                lean::LocalDeclView::Cdecl(c) => c.type_().to_owned(),
                lean::LocalDeclView::Ldecl(l) => l.type_().to_owned(),
            })
        }
        ExprView::Mvar(v) => {
            let id = v.mvar_id(rt)?;
            let st = m.sref.get_owned();
            super::phm::id_value(st.borrow().mctx().decls(), id).map(|d| d.type_().to_owned())
        }
        ExprView::Sort(v) => {
            let u = v.u(rt)?.to_owned();
            let succ = super::terms::constructors::mk_level_succ(rt, u)?;
            Some(super::terms::constructors::mk_sort(rt, succ)?)
        }
        ExprView::Lit(v) => {
            let name = match v.field0(rt)?.view() {
                lean::LiteralView::NatVal(_) => Obj::<lean::Name>::of_str("Nat"),
                lean::LiteralView::StrVal(_) => Obj::<lean::Name>::of_str("String"),
            };
            Some(super::terms::constructors::mk_const(rt, name, Obj::list_of(std::iter::empty()))?)
        }
        _ => None,
    };
    if let Some(ty) = declared {
        return Ok(Obj::<IoResult<lean::Expr>>::ok(ty));
    }
    let old = m.enter(rt)?;
    // A variable no context declares (grind's `introNext` takes the level of a type that mentions the hypothesis
    // it is about to add) is looked up only where its type is needed, as Lean's `inferType` does.
    let x = entered_try!(rt, old, to_expr_here(rt, e));
    let r = rt.elab().m.infer(x);
    let r = match reduction_result(rt, r) {
        Ok(r) => r,
        Err(e) => return old.leave_error(rt, e),
    };
    leave(rt, old, &[r])?;
    Ok(Obj::<IoResult<lean::Expr>>::ok(lean_expr(&mut rt.host, r)))
}

/// Single-entry native `isProp` after `isPropQuick` returned `undef`: `infer` + `whnfD` + `Sort(0)` in one `Meta` entry.
pub(super) fn is_prop_slow_native<C: Core>(rt: &mut Rt<H<C>>, e: Ref<'_, lean::Expr>, m: MetaRefs<'_>) -> R<Option<Obj<IoResult<Any>>>> {
    // Variables already have a declared type. Let inferType read it in the caller's
    // state, so only a type that needs reduction can import the local context.
    if matches!(native_infer_view(rt, e, m)?, None | Some(ExprView::Fvar(_) | ExprView::Mvar(_))) {
        return Ok(None);
    }
    let old = m.enter(rt)?;
    let x = entered_try!(rt, old, to_expr_here(rt, e));
    let r = rt.elab().m.is_prop(x);
    let ans = match reduction_result(rt, r) {
        Ok(ans) => ans,
        Err(e) => return old.leave_error(rt, e).map(Some),
    };
    leave(rt, old, &[])?;
    Ok(Some(Obj::<IoResult<Any>>::ok(Obj::bool_of(ans).erase())))
}

/// Single-entry native `isProof` after `isProofQuick` returned `undef`: `infer` + `isProp` in one `Meta` entry.
pub(super) fn is_proof_slow_native<C: Core>(rt: &mut Rt<H<C>>, e: Ref<'_, lean::Expr>, m: MetaRefs<'_>) -> R<Option<Obj<IoResult<Any>>>> {
    if matches!(native_infer_view(rt, e, m)?, None | Some(ExprView::Fvar(_) | ExprView::Mvar(_))) {
        return Ok(None);
    }
    let old = m.enter(rt)?;
    let x = entered_try!(rt, old, to_expr_here(rt, e));
    let r = (|| {
        let t = rt.elab().m.infer(x)?;
        rt.elab().m.is_prop(t)
    })();
    let ans = match reduction_result(rt, r) {
        Ok(ans) => ans,
        Err(e) => return old.leave_error(rt, e).map(Some),
    };
    leave(rt, old, &[])?;
    Ok(Some(Obj::<IoResult<Any>>::ok(Obj::bool_of(ans).erase())))
}

/// Check whether `ty` reduces under `whnfCore` to `Decidable p` (Lean's `Grind.isDecidable`).
fn native_grind_decidable<C: Core>(m: &mut C, ty: Expr) -> crate::meta::R<Option<Expr>> {
    let Some(decidable) = m.st_ref().names.find_str(crate::name::Name::ANON, "Decidable") else {
        return Ok(None);
    };
    match m.st_ref().get(ty) {
        E::Sort(_) | E::Pi(..) | E::Lam(..) | E::Nat(_) | E::BigNat(_) | E::Str(_) => return Ok(None),
        E::App(f, p) => {
            if let E::Const(c, us) = m.st_ref().get(f)
                && c == decidable
                && m.st_ref().lv.list_get(us).is_empty()
            {
                return Ok(Some(p));
            }
        }
        _ => {}
    }
    let tw = m.whnf_core(ty)?;
    if let E::App(f, p) = m.st_ref().get(tw)
        && let E::Const(c, us) = m.st_ref().get(f)
        && c == decidable
        && m.st_ref().lv.list_get(us).is_empty()
    {
        return Ok(Some(p));
    }
    Ok(None)
}

/// Single-entry native `Grind.isProofOrDecidable` for compound `e`: `infer` + `isProp` + `isDecidable` in one `Meta` entry.
pub(super) fn grind_proof_native<C: Core>(
    rt: &mut Rt<H<C>>,
    e: Ref<'_, lean::Expr>,
    proof_known: bool,
    m: MetaRefs<'_>,
) -> R<Option<Obj<IoResult<lean::ProofOrDecidableResult>>>> {
    if native_infer_view(rt, e, m)?.is_none() {
        return Ok(None);
    }
    let old = m.enter(rt)?;
    let x = entered_try!(rt, old, to_expr_here(rt, e));
    enum Out { No, Proof(Expr), Decidable(Expr) }
    let r: crate::meta::R<Out> = (|| {
        let ty = rt.elab().m.infer(x)?;
        if proof_known || rt.elab().m.is_prop(ty)? {
            return Ok(Out::Proof(ty));
        }
        if let Some(p) = native_grind_decidable(&mut rt.elab().m, ty)? {
            return Ok(Out::Decidable(p));
        }
        Ok(Out::No)
    })();
    let out = match reduction_result(rt, r) {
        Ok(out) => out,
        Err(e) => return old.leave_error(rt, e).map(Some),
    };
    let res = match out {
        Out::No => {
            leave(rt, old, &[])?;
            Obj::<lean::ProofOrDecidableResult>::no()
        }
        Out::Proof(ty) => {
            leave(rt, old, &[ty])?;
            Obj::<lean::ProofOrDecidableResult>::proof(lean_expr(&mut rt.host, ty))
        }
        Out::Decidable(p) => {
            leave(rt, old, &[p])?;
            Obj::<lean::ProofOrDecidableResult>::decidable(lean_expr(&mut rt.host, p))
        }
    };
    Ok(Some(Obj::<IoResult<lean::ProofOrDecidableResult>>::ok(res)))
}

/// Result of native `isProofOrDecidable` inside an already-entered `Meta` session.
pub(super) enum GrindEnteredOut {
    No,
    Proof(Expr),
    Decidable(Expr),
    Err(crate::meta::Ex),
}

/// Classify `e` (`infer` + `is_prop` + `native_grind_decidable`) inside an already-entered `Meta` session
/// (no `enter`/`leave` round-trip and no Lean `ProofOrDecidableResult` allocation).
pub(super) fn grind_proof_entered<C: Core>(
    rt: &mut Rt<H<C>>,
    e: Ref<'_, lean::Expr>,
    proof_known: bool,
) -> R<GrindEnteredOut> {
    let x = to_expr_here(rt, e)?;
    let r: crate::meta::R<GrindEnteredOut> = (|| {
        let ty = rt.elab().m.infer(x)?;
        if proof_known || rt.elab().m.is_prop(ty)? {
            return Ok(GrindEnteredOut::Proof(ty));
        }
        if let Some(p) = native_grind_decidable(&mut rt.elab().m, ty)? {
            return Ok(GrindEnteredOut::Decidable(p));
        }
        Ok(GrindEnteredOut::No)
    })();
    Ok(match reduction_result(rt, r) {
        Ok(out) => out,
        Err(ex) => GrindEnteredOut::Err(ex),
    })
}

/// Classify an already-declared type `ty` inside an already-entered `Meta` session.
pub(super) fn grind_classify_type_entered<C: Core>(
    rt: &mut Rt<H<C>>,
    ty: Ref<'_, lean::Expr>,
) -> R<GrindEnteredOut> {
    let x = to_expr_here(rt, ty)?;
    let r: crate::meta::R<GrindEnteredOut> = (|| {
        if rt.elab().m.is_prop(x)? {
            return Ok(GrindEnteredOut::Proof(x));
        }
        if let Some(p) = native_grind_decidable(&mut rt.elab().m, x)? {
            return Ok(GrindEnteredOut::Decidable(p));
        }
        Ok(GrindEnteredOut::No)
    })();
    Ok(match reduction_result(rt, r) {
        Ok(out) => out,
        Err(ex) => GrindEnteredOut::Err(ex),
    })
}

/// Single-entry native classification of an already-declared type `ty` (preserving `ty`'s pointer on `Proof`).
pub(super) fn grind_classify_type_native<C: Core>(
    rt: &mut Rt<H<C>>,
    ty: Ref<'_, lean::Expr>,
    m: MetaRefs<'_>,
) -> R<Option<Obj<IoResult<lean::ProofOrDecidableResult>>>> {
    if native_infer_view(rt, ty, m)?.is_none() {
        return Ok(None);
    }
    let old = m.enter(rt)?;
    let x = entered_try!(rt, old, to_expr_here(rt, ty));
    enum Out { No, Proof, Decidable(Expr) }
    let r: crate::meta::R<Out> = (|| {
        if rt.elab().m.is_prop(x)? {
            return Ok(Out::Proof);
        }
        if let Some(p) = native_grind_decidable(&mut rt.elab().m, x)? {
            return Ok(Out::Decidable(p));
        }
        Ok(Out::No)
    })();
    let out = match reduction_result(rt, r) {
        Ok(out) => out,
        Err(e) => return old.leave_error(rt, e).map(Some),
    };
    let res = match out {
        Out::No => {
            leave(rt, old, &[])?;
            Obj::<lean::ProofOrDecidableResult>::no()
        }
        Out::Proof => {
            leave(rt, old, &[])?;
            Obj::<lean::ProofOrDecidableResult>::proof(ty.to_owned())
        }
        Out::Decidable(p) => {
            leave(rt, old, &[p])?;
            Obj::<lean::ProofOrDecidableResult>::decidable(lean_expr(&mut rt.host, p))
        }
    };
    Ok(Some(Obj::<IoResult<lean::ProofOrDecidableResult>>::ok(res)))
}

/// `inferConstType name us` in the caller's `MetaM` (`m`): the constant's type at the levels `us`, which must be as
/// many as its parameters (`getConstVal`, `throwIncorrectNumberOfLevels`).
fn infer_const_type_of<C: Core>(rt: &mut Rt<H<C>>, name: Ref<'_, lean::Name>, us: Ref<'_, List<lean::Level>>, m: MetaRefs<'_>) -> R<Obj<IoResult<lean::Expr>>> {
    // The state is read, not held: `coreTypeInst` writes its cache, which would copy it whole while a copy is alive.
    let found = { let core = m.csref.get_owned(); let env = super::env::Env::resolve(rt, core.borrow().env())?; super::env::find_const_val_in(rt, env, name.erase())? };
    infer_const_val_of(rt, name, us, found, m)
}

fn infer_const_val_of<C: Core>(rt: &mut Rt<H<C>>, name: Ref<'_, lean::Name>, us: Ref<'_, List<lean::Level>>, found: Obj, m: MetaRefs<'_>) -> R<Obj<IoResult<lean::Expr>>> {
    let found: Obj<Opt<lean::ConstantVal>> = found.downcast().map_err(Trap)?;
    let Some(cv) = found.borrow().get() else {
        return lean_rt::calls::throw_unknown_const(rt, name.to_owned(), m.cctx, m.csref, Erased).map(Obj::rethrow);
    };
    if cv.level_params().is_scalar() && us.is_scalar() {
        return Ok(Obj::<IoResult<lean::Expr>>::ok(cv.type_().to_owned()));
    }
    if cv.level_params().iter().count() == us.iter().count() {
        if let Some(hit) = super::terms::core_type_cache(rt, cv, us, m.csref)? {
            return Ok(hit);
        }
        return lean_rt::calls::core_type_inst(rt, cv.to_owned(), us.to_owned(), m.csref, Erased);
    }
    lean_rt::calls::throw_incorrect_levels(rt, name.to_owned(), us.to_owned(), m.ctx, m.sref, m.cctx, m.csref, Erased).map(Obj::rethrow)
}
/// `isExprDefEqAux t s` in the caller's `MetaM` (`m`), in the caller's environment: what its Lean code added
/// (reducibility, instances, …) is in force.
fn is_def_eq_of<C: Core>(rt: &mut Rt<H<C>>, t: Ref<'_, lean::Expr>, s: Ref<'_, lean::Expr>, m: MetaRefs<'_>) -> R<Obj<IoResult<Any>>> {
    let old = m.enter(rt)?;
    let x = entered_try!(rt, old, to_expr_here(rt, t));
    let y = entered_try!(rt, old, to_expr_here(rt, s));
    let env = state_env(m.csref);
    let r = match traced_meta(rt, m.cctx, |rt| super::overlay::with_defeq(rt, env, |rt| Ok(rt.elab().m.is_def_eq(x, y)))) {
        Ok(r) => r,
        Err(t) => {
            leave(rt, old, &[])?;
            return Err(t);
        }
    };
    let r = match r {
        Ok(r) => r,
        Err(e) => return old.leave_error(rt, e),
    };
    leave(rt, old, &[])?;
    Ok(Obj::<IoResult<Any>>::ok(Obj::scalar(r as usize)))
}
/// `isLevelDefEqAux u v` in the caller's `MetaM` (`m`).
fn is_level_def_eq_of<C: Core>(rt: &mut Rt<H<C>>, u: Ref<'_, lean::Level>, v: Ref<'_, lean::Level>, m: MetaRefs<'_>) -> R<Obj<IoResult<Any>>> {
    let old = m.enter(rt)?;
    let x = entered_try!(rt, old, to_level(&mut rt.host, u.erase()));
    let y = entered_try!(rt, old, to_level(&mut rt.host, v.erase()));
    let r = rt.elab().m.is_level_def_eq(x, y);
    let caller = leave(rt, old, &[])?;
    match r {
        Ok(equal) => Ok(Obj::<IoResult<Any>>::ok(Obj::scalar(equal as usize))),
        Err(e) => caller.ex_result(rt, e),
    }
}
/// Direct Meta callbacks see their Core reader's trace options and append their events to its trace state.
fn traced_meta<C: Core, T>(rt: &mut Rt<H<C>>, core: Ref<'_, lean::CoreContext>, action: impl FnOnce(&mut Rt<H<C>>) -> R<T>) -> R<T> {
    let opts = core.to_cold().options().to_owned();
    super::options::with_native(rt, opts, |rt| {
        let result = action(rt);
        emit_meta_traces(rt, core)?;
        result
    })?
}

/// The engine's Meta trace events so far, in the trace state of the caller with Core context `core` at its reference.
fn emit_meta_traces<C: Core>(rt: &mut Rt<H<C>>, core: Ref<'_, lean::CoreContext>) -> R<()> {
    let events = rt.elab().m.take_meta_traces();
    if events.is_empty() {
        return Ok(());
    }
    let reference = lean_rt::calls::core_reference(rt, core)?;
    super::traces::emit_meta(rt, reference.borrow(), events)?;
    Ok(())
}

/// `synthPending (mvarId)` and the Meta and Core contexts and state references (borrowed): Lean's `synthPendingImp`,
/// the engine's on the metavariable at the caller's `synthPendingDepth`, in the caller's environment.
/// `synthPending mvar` in the caller's `MetaM` (`m`), in the caller's environment.
fn synth_pending_of<C: Core>(rt: &mut Rt<H<C>>, mvar: Ref<'_, lean_rt::views::Name>, m: MetaRefs<'_>) -> R<Obj<IoResult<Any>>> {
    let old = m.enter(rt)?;
    let Some(&mv) = rt.host.hs.mvar_bindings().get(&lean_rt::name::NameRef(mvar)) else {
        return abort(rt, old, Trap(format!("synthPending of a metavariable the engine does not know: {}", lean_rt::name::to_string(mvar))));
    };
    let Some(depth) = m.ctx.synth_pending_depth().small().and_then(|d| u32::try_from(d).ok()) else {
        leave(rt, old, &[])?;
        return trap("index out of range");
    };
    let env = state_env(m.csref);
    let r = entered_try!(rt, old, traced_meta(rt, m.cctx, |rt| {
        super::overlay::with_synth(rt, env, |rt| Ok(rt.elab().m.synth_pending(mv, depth)))
    }));
    let e = rt.elab().m.st().mvar(mv);
    let r = match r {
        Ok(r) => r,
        Err(e) => return old.leave_error(rt, e),
    };
    leave(rt, old, &[e])?;
    Ok(Obj::<IoResult<Any>>::ok(Obj::scalar(r as usize)))
}
// `synthInstance? (type) (maxResultSize?) (ctx) (sref) (cctx) (csref) (world)`, the contexts borrowed.
/// `synthInstance? ty` in the caller's `MetaM` (`m`). Returns `Ok(None)` when `m.ctx.local_instances()`
/// cannot be represented as a filtered subset of `lctx`'s local instances (reordered, added non-instance fvar,
/// duplicate, or overridden `className`), after cleanly leaving the engine so the caller can fall back to Lean.
fn synth_instance_of<C: Core>(rt: &mut Rt<H<C>>, ty: Ref<'_, lean::Expr>, max: Ref<'_, Opt<Nat>>, m: MetaRefs<'_>) -> R<Option<Obj<IoResult<Opt<lean::Expr>>>>> {
    let old = m.enter(rt)?;
    let ty = entered_try!(rt, old, to_expr_here(rt, ty));
    let max_override = max.get().map(|n| n.to_machine().unwrap_or(u64::MAX));
    // `Meta.Context.localInstances` is independent of `Meta.Context.lctx`: a caller such as `fun_prop`
    // (`withLCtx lctx #[]`) or Qq's `isRedundantLocalInst?` (`withLCtx lctx rest`) may omit local instances
    // while keeping their fvars in `lctx` (where `ty` and metavariables may still reference them).
    let mut lean_insts: Vec<(crate::name::Name, u32)> = Vec::new();
    for inst in m.ctx.local_instances().iter() {
        let fv = entered_try!(rt, old, to_expr(&mut rt.host, inst.fvar().erase()));
        let cls = super::syntax::native_name_ref(&mut rt.host, inst.class_name());
        let st = rt.elab().m.st_ref();
        let E::FVar(x) = st.get(fv) else {
            leave(rt, old, &[])?;
            return Ok(None);
        };
        lean_insts.push((cls, st.fvar_root(x)));
    }
    let c = rt.elab().m.lctx();
    let mut ctx_insts = rt.elab().m.ctx_insts(c);
    ctx_insts.reverse(); // oldest-first, matching Lean's `LocalInstances` array order
    let mut matched: Vec<(u32, crate::name::Name, u32)> = Vec::with_capacity(lean_insts.len());
    let mut j = 0usize;
    for &(cls, fv_root) in &lean_insts {
        let st = rt.elab().m.st_ref();
        let mut found = None;
        while j < ctx_insts.len() {
            let x = ctx_insts[j];
            j += 1;
            if st.fvar_root(x) == fv_root {
                found = Some(x);
                break;
            }
        }
        let Some(x) = found else {
            leave(rt, old, &[])?;
            return Ok(None);
        };
        matched.push((x, cls, fv_root));
    }
    // What Lean code brought into force in its environment (`classical`, `open … in`, its instances).
    let env = state_env(m.csref);
    let exporting = entered_try!(rt, old, super::env::Env::of(env.borrow())).exporting();
    let r = super::overlay::with_synth(rt, env, |rt| {
        if !matched.is_empty() {
            let class_ok: Result<bool, crate::meta::Ex> = rt.elab().with_exporting(exporting, |elab| {
                for &(x, cls, _) in &matched {
                    let xty = elab.m.fdecl(x).ty;
                    if elab.m.is_class(xty)? != Some(cls) {
                        return Ok(false);
                    }
                }
                Ok(true)
            });
            match class_ok {
                Ok(false) => return Ok(Ok(None)),
                Err(e) => return Ok(Err(e)),
                Ok(true) => {}
            }
        }
        if matched.len() != ctx_insts.len() {
            let allowed_roots: Vec<u32> = matched.iter().map(|&(_, _, r)| r).collect();
            let c2 = rt.elab().m.ctx_filter_insts(c, &allowed_roots);
            rt.elab().m.set_lctx(c2);
        }
        let saved_max = max_override.map(|limit| std::mem::replace(&mut rt.elab().m.opts_mut().synth_max_size, limit));
        let res = traced_meta(rt, m.cctx, |rt| {
            Ok(rt.elab().with_exporting(exporting, |elab| elab.m.synth_instance(ty)))
        });
        if let Some(prev) = saved_max {
            rt.elab().m.opts_mut().synth_max_size = prev;
        }
        res.map(|r| r.map(Some))
    });
    rt.elab().m.set_lctx(c);
    let r = entered_try!(rt, old, r);
    let r = match r {
        Ok(Some(r)) => r,
        Ok(None) => {
            leave(rt, old, &[])?;
            return Ok(None);
        }
        Err(e) => return old.leave_error(rt, e).map(Some),
    };
    leave(rt, old, r.as_slice())?;
    let v = match r {
        None => Obj::none(),
        Some(e) => Obj::some(lean_expr(&mut rt.host, e)),
    };
    Ok(Some(Obj::<IoResult<Opt<lean::Expr>>>::ok(v)))
}
/// `instantiateExprMVarsImp mctx e`: `(mctx, e')`.
pub(super) fn instantiate_mvars_of<C: Core>(rt: &mut Rt<H<C>>, mctx: Ref<'_, lean::MetavarContext>, e: Ref<'_, lean::Expr>) -> R<(Obj<lean::MetavarContext>, Obj<lean::Expr>)> {
    // Metavariable-free terms leave both the term and Lean's metavariable context unchanged.
    if (handles::expr_flags(rt, e.erase())? >> 41) & 3 == 0 {
        return Ok((mctx.to_owned(), e.to_owned()));
    }
    // A declared leaf with neither assignment is already in normal form.
    // Avoid importing an evolving telescope just to observe that fact. An
    // undeclared metavariable may have an assignment in the outer engine.
    if let ExprView::Mvar(v) = e.view(rt)? {
        let id = v.mvar_id(rt)?;
        if super::phm::id_value(mctx.e_assignment(), id).is_none()
            && super::phm::id_value(mctx.d_assignment(), id).is_none()
            && super::phm::id_value(mctx.decls(), id).is_some()
        {
            return Ok((mctx.to_owned(), e.to_owned()));
        }
    }
    let (out_mctx, h) = if rt.host.frozen_mctxs.is_frozen(mctx) {
        (mctx.to_owned(), terms::instantiate_frozen_mvars(rt, mctx, e)?)
    } else if !rt.host.sync.cheap_instantiate_sync(mctx)
        && let Some(pair) = terms::instantiate_unsynced_mvars(rt, mctx, e)?
    {
        pair
    } else {
        state::sync(rt, mctx)?;
        let trail_before = rt.elab().m.trail_len();
        let had_prior_e = rt.elab().m.has_reassigned_mvars();
        let had_prior_l = rt.elab().m.has_reassigned_lmvars();
        let mut comp = terms::Compressed::default();
        let h = if e.is_external() {
            match handles::known_expr(&mut rt.host, e.erase())? {
                Some(x) => {
                    let r = rt.elab().m.instantiate_mvars(x);
                    if r == x { e.to_owned() } else { terms::lean_term(rt, r)? }
                }
                None => terms::instantiate_live_mvars_compress(rt, mctx, e, &mut comp)?,
            }
        } else {
            terms::instantiate_live_mvars_compress(rt, mctx, e, &mut comp)?
        };
        if had_prior_e || had_prior_l {
            terms::collect_prior_expr_compressions(rt, mctx, e, had_prior_e, had_prior_l, &mut comp)?;
        }
        let out_mctx = if !comp.is_empty() || rt.elab().m.trail_len() > trail_before {
            state::record_compression(rt, mctx.to_owned(), trail_before, comp)?
        } else {
            mctx.to_owned()
        };
        (out_mctx, h)
    };
    Ok((out_mctx, h))
}

/// `instantiateLevelMVarsImp mctx l`: `(mctx, l')`.
pub(super) fn instantiate_lmvars_of<C: Core>(rt: &mut Rt<H<C>>, mctx: Ref<'_, lean::MetavarContext>, l: Ref<'_, lean::Level>) -> R<Obj<Prod<lean::MetavarContext, lean::Level>>> {
    let u = l.erase();
    let data = if u.is_scalar() { 0 } else if u.is_external() { handles::level_data(rt, u)? } else { u.scalar_field::<u64>(u.num_objs(), 0) };
    // Metavariable-free levels leave both the level and Lean's metavariable context unchanged.
    if data & (1 << 32) == 0 {
        return Ok(Obj::pair(mctx.to_owned(), l.to_owned()));
    }
    if let lean::LevelView::Mvar(v) = l.view(rt)? {
        let id = handles::inspect_level_id(rt, v)?;
        if super::phm::id_value(mctx.l_assignment(), id).is_none()
            && super::phm::id_value(mctx.l_decls(), id).is_some()
        {
            return Ok(Obj::pair(mctx.to_owned(), l.to_owned()));
        }
    }
    let (out_mctx, h) = if rt.host.frozen_mctxs.is_frozen(mctx) {
        (mctx.to_owned(), terms::instantiate_frozen_level(rt, mctx, l)?)
    } else {
        let direct = if !rt.host.sync.cheap_instantiate_sync(mctx) {
            let mut needs_sync = false;
            let mut comp = terms::Compressed::default();
            let h = terms::levels::instantiate_unsynced_level_compress(rt, mctx, l, Some(&mut comp.levels), &mut needs_sync)?;
            if needs_sync {
                None
            } else {
                let out_mctx = if comp.is_empty() {
                    mctx.to_owned()
                } else {
                    state::compress_unsynced(rt, mctx, comp)
                };
                Some((out_mctx, h))
            }
        } else {
            None
        };
        if let Some(pair) = direct {
            pair
        } else {
            state::sync(rt, mctx)?;
            let trail_before = rt.elab().m.trail_len();
            let had_prior_l = rt.elab().m.has_reassigned_lmvars();
            let mut comp = terms::Compressed::default();
            let x = to_level(&mut rt.host, u)?;
            let r = rt.elab().m.instantiate_level(x);
            let h = level(&mut rt.host, r);
            if had_prior_l {
                terms::collect_prior_level_compressions(rt, mctx, l, &mut comp.prior_level_mvars)?;
            }
            let out_mctx = if !comp.is_empty() || rt.elab().m.trail_len() > trail_before {
                state::record_compression(rt, mctx.to_owned(), trail_before, comp)?
            } else {
                mctx.to_owned()
            };
            (out_mctx, h)
        }
    };
    Ok(Obj::pair(out_mctx, h))
}

// Term primitives (all arguments borrowed).

/// The scopes' option objects kept by `frame_options` at most.
const FRAME_OPTIONS_KEPT: usize = 64;

/// `Leap.keptFrameOptions opts traces`: `Leap.frameOptionsOf`, kept for each options object while no trace class is
/// enabled (the scopes' options objects are the host's, memoized).
fn frame_options_of<C: Core>(rt: &mut Rt<H<C>>, opts: Ref<'_, lean::Options>, traces: Ref<'_, List<lean::Name>>) -> R<Obj<Any>> {
    let keep = traces.is_scalar();
    if keep && let Some((_, v)) = rt.host.frame_options.iter().find(|(o, _)| o.borrow().same(opts)) {
        return Ok(v.clone());
    }
    let v = lean_rt::calls::frame_options_of(rt, opts.to_owned(), traces.to_owned())?;
    if keep {
        if rt.host.frame_options.len() == FRAME_OPTIONS_KEPT {
            rt.host.frame_options.clear();
        }
        rt.host.frame_options.push((opts.to_owned(), v.clone()));
    }
    Ok(v)
}

/// Lean's addDecl reads the options, independently of Core's running heartbeat
/// counter. In particular withOptions does not reset Core.Context.maxHeartbeats.
pub(super) fn declaration_limit<C: Core>(rt: &mut Rt<H<C>>, opts: Ref<'_, lean::Options>) -> R<crate::kernel::worker::CheckLimit> {
    let traces = Obj::<List<lean::Name>>::list_of(std::iter::empty());
    let frame = frame_options_of(rt, opts, traces.borrow())?;
    let max_rec_depth = frame.borrow().field(1).downcast::<Nat>().map_err(Trap)?.to_machine().unwrap_or(u32::MAX);
    let heartbeats = frame.borrow().field(2).downcast::<Nat>().map_err(Trap)?.to_machine().unwrap_or(u64::MAX);
    Ok(crate::kernel::worker::CheckLimit { heartbeats, max_rec_depth })
}

/// `Leap.keptKeyedConfig key`: `Leap.keyedConfigOf`, kept for each key.
pub(super) fn keyed_config_of<C: Core>(rt: &mut Rt<H<C>>, key: u64) -> R<Obj<lean::MetaConfigWithKey>> {
    if let Some(v) = rt.host.keyed_configs.get(&key) {
        return Ok(v.clone());
    }
    let v = lean_rt::calls::keyed_config_of(rt, key)?;
    rt.host.keyed_configs.insert(key, v.clone());
    Ok(v)
}

lean_rt::prim! {
    /// `Leap.suppressElabErrors : BaseIO Bool`: the running command's `suppressElabErrors`.
    fn suppress_elab_errors[C: Core](rt: H<C>) for lean_rt::overrides::LeapSuppressElabErrors => (_w) -> u8 {
        Ok(rt.elab().suppress_elab_errors as u8)
    }
}

/// The native elaborator's declaration name generator as Lean's `DeclNameGenerator` (`namePrefix`, `idx`,
/// `parentIdxs` innermost first).
pub(super) fn decl_ngen<C: Core>(h: &mut MetaHost<C>) -> Obj<lean::DeclNameGenerator> {
    let (base, idx, parents) = { let e = h.elab_held(); (e.aux_name_base, e.aux_name_idx, e.aux_name_parents.clone()) };
    let parents = Obj::list_of(parents.iter().rev().map(|&i| Obj::<Nat>::small(i)));
    Obj::<lean::DeclNameGenerator>::new(super::syntax::lean_name_owned(h, base), Obj::<Nat>::small(idx), parents)
}
/// Make Lean's `DeclNameGenerator` `g` the native elaborator's.
pub(super) fn set_decl_ngen<C: Core>(h: &mut MetaHost<C>, g: Ref<'_, lean::DeclNameGenerator>) -> R<()> {
    let small = |n: Ref<'_, Nat>| n.small().map_or_else(|| trap("index out of range"), Ok);
    let base = super::syntax::native_name_ref(h, g.name_prefix());
    let idx = small(g.idx())?;
    let mut parents = g.parent_idxs().iter().map(small).collect::<R<Vec<usize>>>()?;
    parents.reverse();
    let e = h.elab_held();
    e.aux_name_base = base;
    e.aux_name_idx = idx;
    e.aux_name_parents = parents;
    Ok(())
}
/// The generator of the Core state `state` (an `ST.Ref`, borrowed) becomes the native elaborator's.
pub(super) fn decl_ngen_from_core<C: Core>(h: &mut MetaHost<C>, state: Ref<'_, StRef<lean::CoreState>>) -> R<()> {
    set_decl_ngen(h, state.get_owned().borrow().aux_decl_n_gen())
}
/// The native elaborator's generator becomes that of the Core state `state` (an `ST.Ref`, borrowed).
pub(super) fn decl_ngen_to_core<C: Core>(rt: &mut Rt<H<C>>, state: Ref<'_, StRef<lean::CoreState>>) -> R<()> {
    let g = decl_ngen(&mut rt.host);
    state.modify(rt, |st| {
        let mut st = st.into_mut();
        st.set_aux_decl_n_gen(g);
        (st.into_obj(), ())
    })
}
/// The environment of the Core state `csref` holds, owned.
pub(super) fn state_env(csref: Ref<'_, StRef<lean::CoreState>>) -> Obj {
    csref.get_owned().borrow().env().to_owned()
}
/// The `MetaM` reader and state references a call from Lean code passes (`Meta.Context`, its `Meta.State` reference,
/// `Core.Context`, its `Core.State` reference), borrowed for the call.
#[derive(Clone, Copy)]
pub(super) struct MetaRefs<'a> {
    pub(super) ctx: Ref<'a, lean::MetaContext>,
    pub(super) sref: Ref<'a, lean_rt::view::StRef<lean::MetaState>>,
    pub(super) cctx: Ref<'a, lean::CoreContext>,
    pub(super) csref: Ref<'a, lean_rt::view::StRef<lean::CoreState>>,
}

impl<'a> MetaRefs<'a> {
    /// The references a `MetaM` primitive's signature gives it.
    pub(super) fn of(ctx: &'a Obj<lean::MetaContext>, sref: &'a Obj<lean_rt::view::StRef<lean::MetaState>>,
        cctx: &'a Obj<lean::CoreContext>, csref: &'a Obj<lean_rt::view::StRef<lean::CoreState>>) -> Self {
        MetaRefs { ctx: ctx.borrow(), sref: sref.borrow(), cctx: cctx.borrow(), csref: csref.borrow() }
    }
    /// Whether the caller's environment is one the engine elaborates in; Lean's code runs for the others.
    pub(super) fn native<C: Core>(self, rt: &Rt<H<C>>) -> bool {
        elaborates_in(rt, self.csref)
    }
    fn scalar_depth(self) -> Option<(usize, usize)> {
        Some((self.cctx.curr_rec_depth().small()?, self.cctx.to_cold().max_rec_depth().small()?))
    }
    /// `inferTypeImp` and `whnfImp` enter one level even for immediate results.
    /// Let Lean report the limit at the caller's reference.
    pub(super) fn native_with_rec_depth<C: Core>(self, rt: &Rt<H<C>>) -> bool {
        let Some((depth, limit)) = self.scalar_depth() else { return false };
        (limit == 0 || depth != limit) && self.native(rt)
    }
    fn cheap_whnf_sync<C: Core>(self, rt: &Rt<H<C>>) -> bool {
        self.sref.with_value(rt, |st| rt.host.sync.cheap_whnf_sync(st.mctx()))
    }
    /// Set the engine up for the call (`enter`).
    pub(super) fn enter<C: Core>(self, rt: &mut Rt<H<C>>) -> R<EnteredMeta<'a>> {
        enter(rt, self)
    }
}

/// An exception can enter Lean again. Its reader is available once the call
/// has exited and write-back has numbered the variables in its diagnostic.
pub(super) struct ExitedMeta<'a> {
    m: MetaRefs<'a>,
    entry: crate::meta::Ctx,
}

impl ExitedMeta<'_> {
    fn throw<C: Core, T: lean_rt::verified::Shape>(
        self, rt: &mut Rt<H<C>>, msg: &crate::meta::Msg,
        ctx: Obj<lean::MetaContext>, local: Obj<lean::MetavarContext>, reference: Option<&crate::syntax::Syntax>,
    ) -> R<Obj<IoResult<T>>> {
        let action = throw_action(rt, "", msg)?;
        // MessageData.formatAux has independent metavariable bindings. Freeze
        // both the action's arguments and the context that throwError attaches.
        let action = super::env::retain_value(rt, action.ref_handle())?;
        let mut ctx = ctx.into_mut();
        ctx.set_lctx(super::env::retain_value(rt, ctx.get().lctx())?);
        ctx.set_local_instances(super::env::retain_value(rt, ctx.get().local_instances())?);
        let mut cctx = self.m.cctx.to_owned();
        if let Some(reference) = reference {
            let mut at = cctx.into_mut();
            at.set_ref(super::syntax::to_lean_owned(&mut rt.host, reference));
            cctx = at.into_obj();
        }
        let mut st = self.m.sref.get_owned().into_mut();
        let base = st.get().mctx().to_owned();
        st.set_mctx(super::env::retain_value(rt, local.borrow())?);
        let temporary = rt.new_ref(st.into_obj());
        // Constructing the message can infer types in the temporary state.
        // Freeze the result with those bindings, then restore the caller on
        // every exit, including a trap during evaluation or retention.
        let lctx = rt.elab().m.lctx();
        let result: R<Obj<IoResult<T>>> = rt.apply_obj(action, [
            ctx.into_obj().erase(), temporary.erase(), cctx.erase(), self.m.csref.to_owned().erase(), Obj::scalar(0),
        ]);
        let result = result.and_then(|out| super::env::retain_value(rt, out.borrow()));
        let restored = state::sync(rt, base.borrow());
        rt.elab().m.set_lctx(lctx);
        restored?;
        result
    }

    /// Keep the calling MetaM's reference, environment and options. A captured
    /// error can also depend on a telescope and assignments that have unwound.
    pub(super) fn ex_result<C: Core, T: lean_rt::verified::Shape>(self, rt: &mut Rt<H<C>>, e: crate::meta::Ex) -> R<Obj<IoResult<T>>> {
        let caller = self.m;
        if let Some(error) = e.error_msg() {
            if let Some(msg) = error.deferred() {
                let local = caller.sref.with_value(rt, |st| st.mctx().to_owned());
                return self.throw(rt, msg, caller.ctx.to_owned(), local, error.reference());
            }
            if let Some((reader, msg)) = error.structure().and_then(|data| data.native_throw()) {
                let m = &mut rt.elab().m;
                let roots = msg.roots(m.st());
                let diagnostic = m.project_diagnostic(&reader, &roots);
                let base = caller.sref.with_value(rt, |st| st.mctx().to_owned());
                let local = state::extend_captured_context(rt, base, &diagnostic.variables)?;
                let ctx = state::diagnostic_reader(rt, caller.ctx, self.entry, diagnostic.local)?;
                return self.throw(rt, &msg, ctx, local, error.reference());
            }
        }
        let ex = exception_with_ref(rt, e, |_| caller.cctx.ref_().to_owned())?;
        Ok(Obj::<IoResult<T>>::error(ex))
    }
}

/// A `TermElabM` caller's Term context and state reference with its `MetaM` contexts and state references, borrowed
/// for the call.
#[derive(Clone, Copy)]
pub(super) struct TermRefs<'a> {
    tctx: Ref<'a, lean::TermContext>,
    tsref: Ref<'a, StRef<lean::TermState>>,
    m: MetaRefs<'a>,
}

impl<'a> TermRefs<'a> {
    /// Set the native elaborator up for the call (`enter_elaborator`).
    fn enter<C: Core>(self, rt: &mut Rt<H<C>>) -> R<EnteredMeta<'a>> {
        enter_elaborator(rt, self.m)
    }
}

/// Whether the environment of the Core state `csref` holds is one the engine elaborates in.
pub(super) fn elaborates_in<C: Core>(rt: &Rt<H<C>>, csref: Ref<'_, lean_rt::view::StRef<lean::CoreState>>) -> bool {
    csref.with_value(rt, |st| super::env::elaborates_natively(rt, super::env::Env::lean(st.env())))
}
/// Whether the environment of the Command state `csref` elaborates natively.
fn elaborates_command_in<C: Core>(rt: &Rt<H<C>>, csref: Ref<'_, StRef<lean::CommandState>>) -> bool {
    csref.with_value(rt, |st| super::env::elaborates_natively(rt, super::env::Env::lean(st.env())))
}
/// `Leap.commandOptions`: the options of the innermost scope of the Command state `csref`.
fn command_options<C: Core>(rt: &Rt<H<C>>, csref: Ref<'_, StRef<lean::CommandState>>) -> R<Obj<lean::Options>> {
    csref.with_value(rt, |st| match st.scopes().uncons() {
        Some((scope, _)) => Ok(scope.opts().to_owned()),
        None => trap("a command state without scopes"),
    })
}

/// Set the declaration name generator of the Core state `state` (borrowed) to `g`.
pub(super) fn set_core_decl_ngen<C: Core>(rt: &mut Rt<H<C>>, state: Ref<'_, lean_rt::view::StRef<lean::CoreState>>, g: Obj<lean::DeclNameGenerator>) -> R<()> {
    state.modify(rt, |st| {
        let mut st = st.into_mut();
        st.set_aux_decl_n_gen(g);
        (st.into_obj(), ())
    })
}
/// `mkAppN f args`: a left fold of Lean's application constructor over borrowed arguments.
fn mk_app_n_of<C: Core>(rt: &mut Rt<H<C>>, f: Obj<lean::Expr>, args: Ref<'_, Array<lean::Expr>>) -> R<Obj<lean::Expr>> {
    if args.is_empty() {
        return Ok(f);
    }
    let mut data = handles::expr_data(rt, f.borrow().erase())?;
    let mut f = f;
    for arg in args.iter() {
        data = lean_rt::prog::expr_app_data(data, handles::expr_data(rt, arg.erase())?);
        f = Obj::<lean::Expr>::app_impl(data, f, arg.to_owned());
    }
    Ok(f)
}

pub(super) const MAX_BVAR_RANGE: u32 = (1 << 20) - 1;

/// The Lean value of store term `e`.
pub(super) fn lean_expr<C: Core>(h: &mut H<C>, e: Expr) -> Obj<lean::Expr> {
    handles::term(h, e)
}
/// The store terms of `os`, when the engine has a variable for each they mention (`known_expr`).
fn known_terms<C: Core>(rt: &mut Rt<H<C>>, os: &[Ref<'_, lean::Expr>]) -> R<Option<smallvec::SmallVec<[Expr; 8]>>> {
    let mut v = smallvec::SmallVec::with_capacity(os.len());
    for &o in os {
        if keep_lean_expr(rt, o)? { return Ok(None); }
        match handles::known_expr(&mut rt.host, o.erase())? {
            Some(e) => v.push(e),
            None => return Ok(None),
        }
    }
    Ok(Some(v))
}
/// `instantiate` and its variants: bound variable `i` (past `s`) becomes `subst[i]`, or `subst[n - 1 - i]`
/// when `rev`.
fn inst_go<C: Core>(rt: &mut Rt<H<C>>, e: Ref<'_, lean::Expr>, subst: &[Ref<'_, lean::Expr>], rev: bool) -> R<Obj<lean::Expr>> {
    if subst.is_empty() || handles::expr_range(rt, e.erase())? == 0 {
        return Ok(e.to_owned());
    }
    if let Some(native) = handles::expr_handle(&mut rt.host, e.erase())? {
        // A variable selects one argument. Do not import the rest of the
        // substitution into the store, in particular during `inferAppType`.
        if let E::BVar(i) = rt.elab().m.st_ref().get(native) {
            return terms::instantiate_bvar(rt, i, 0, 0, subst, rev);
        }
        if let Some(mut values) = known_terms(rt, subst)? {
            if !rev { values.reverse(); }
            let r = rt.elab().m.st().instantiate_rev(native, &values);
            return Ok(lean_expr(&mut rt.host, r));
        }
        return terms::constructors::instantiate_native_expr(rt, native, 0, subst, rev);
    }
    terms::instantiate(rt, e, 0, subst, rev)
}
/// `instantiateRange` and `instantiateRevRange`: `subst[begin..end]`, which must be within it.
fn inst_range<C: Core>(rt: &mut Rt<H<C>>, e: Ref<'_, lean::Expr>, begin: Ref<'_, Nat>, end: Ref<'_, Nat>, subst: Ref<'_, Array<lean::Expr>>, rev: bool) -> R<Obj<lean::Expr>> {
    let s = subst.as_slice();
    match (begin.to_machine::<usize>(), end.to_machine::<usize>()) {
        (Some(b), Some(en)) if b <= en && en <= s.len() => inst_go(rt, e, &s[b..en], rev),
        (Some(_), Some(_)) => trap(if rev { "instantiateRevRange: invalid range" } else { "instantiateRange: invalid range" }),
        _ => trap("index out of range"),
    }
}
/// `abstract`: free variables (or metavariables) `xs` to bound variables, `xs[n - 1]` the innermost.
fn abstract_go<C: Core>(rt: &mut Rt<H<C>>, e: Ref<'_, lean::Expr>, xs: &[Ref<'_, lean::Expr>]) -> R<Obj<lean::Expr>> {
    if xs.is_empty() || handles::expr_flags(rt, e.erase())? & (3 << 40) == 0 {
        return Ok(e.to_owned());
    }
    if let Some(native) = handles::expr_handle(&mut rt.host, e.erase())? {
        let mut ids: smallvec::SmallVec<[u32; 8]> = smallvec::SmallVec::with_capacity(xs.len());
        let has_mvar = rt.elab().m.st_ref().ex.has_mvar(native);
        let mut ok = true;
        for &x in xs {
            match handles::known_expr(&mut rt.host, x.erase())? {
                Some(ex) => match rt.elab().m.st_ref().get(ex) {
                    E::FVar(i) => ids.push(i),
                    E::MVar(_) if has_mvar => { ok = false; break; }
                    _ => ids.push(u32::MAX),
                },
                None => {
                    if has_mvar && matches!(x.view(rt)?, lean::ExprView::Mvar(_)) {
                        ok = false;
                        break;
                    }
                    ids.push(u32::MAX);
                }
            }
        }
        if ok {
            let r = rt.elab().m.abstract_fvars_newer_at(native, 0, &ids);
            return Ok(lean_expr(&mut rt.host, r));
        }
    }
    // Plain Lean objects, Lean code's own variables, or metavariables abstracted (`abstractM`).
    terms::abstract_(rt, e, xs)
}
/// `Expr.liftLooseBVars e s d`.
fn lift_loose_of<C: Core>(rt: &mut Rt<H<C>>, e: Ref<'_, lean::Expr>, s: Ref<'_, Nat>, d: Ref<'_, Nat>) -> R<Obj<lean::Expr>> {
    let Some(d) = d.small() else { return Ok(e.to_owned()) };
    let Some(s) = s.to_machine::<u32>().filter(|_| d != 0) else { return Ok(e.to_owned()) };
    let range = handles::expr_range(rt, e.erase())?;
    if s >= range { return Ok(e.to_owned()); }
    let d: u32 = u32::try_from(d).ok().filter(|&d| d <= MAX_BVAR_RANGE.saturating_sub(range))
        .ok_or_else(|| Trap("too many bound variables".into()))?;
    match handles::expr_handle(&mut rt.host, e.erase())? {
        Some(e) => {
            let r = rt.elab().m.st().lift_loose(e, s, d);
            Ok(lean_expr(&mut rt.host, r))
        }
        None => terms::lift(rt, e, s, d),
    }
}
/// `Expr.lowerLooseBVars e s d`.
fn lower_loose_of<C: Core>(rt: &mut Rt<H<C>>, e: Ref<'_, lean::Expr>, s: Ref<'_, Nat>, d: Ref<'_, Nat>) -> R<Obj<lean::Expr>> {
    let Some(s) = s.to_machine::<u32>() else { return Ok(e.to_owned()) };
    let Some(d) = d.to_machine::<u32>().filter(|&d| d != 0 && d <= s) else { return Ok(e.to_owned()) };
    if s >= handles::expr_range(rt, e.erase())? { return Ok(e.to_owned()); }
    match handles::expr_handle(&mut rt.host, e.erase())? {
        Some(e) => {
            let r = rt.elab().m.st().lower_loose(e, s, d);
            Ok(lean_expr(&mut rt.host, r))
        }
        None => terms::lower(rt, e, s, d),
    }
}
/// `Expr.hasLooseBVar e index`.
pub(super) fn has_loose_bvar_of<C: Core>(rt: &mut Rt<H<C>>, e: Ref<'_, lean::Expr>, index: Ref<'_, Nat>) -> R<bool> {
    let Some(i) = index.to_machine::<u32>() else { return Ok(false) };
    if i >= handles::expr_range(rt, e.erase())? { return Ok(false) };
    match handles::expr_handle(&mut rt.host, e.erase())? {
        Some(e) => Ok(rt.elab().m.st_ref().has_loose_bvar(e, i)),
        None => terms::has_loose_bvar(rt, e, i),
    }
}
/// `replaceImpl (f? : Expr → Option Expr) (e)`: replace subterms where `f?` gives a replacement, top-down.
/// `Expr.replaceImpl f e`: replace subterms where `f` gives a replacement, top-down.
fn replace_of<C: Core>(rt: &mut Rt<H<C>>, f: Ref<'_>, e: Ref<'_, lean::Expr>) -> R<Obj<lean::Expr>> {
    // On store terms while the replacements are terms the engine knows; on Lean objects otherwise.
    if let Some(x) = handles::expr_handle(&mut rt.host, e.erase())? {
        let mut memo = rustc_hash::FxHashMap::default();
        if let Some(r) = replace_go(rt, f, x, &mut memo)? {
            // Nothing replaced: the term itself, as Lean's `replace` gives it back (`update*` keeps what did not
            // change), which `ptrEq` tells apart from a copy.
            if r == x {
                return Ok(e.to_owned());
            }
            return Ok(lean_expr(&mut rt.host, r));
        }
    }
    terms::replace_with(rt, e, f)
}
/// `None` when a replacement mentions variables the engine does not know yet.
fn replace_go<C: Core>(rt: &mut Rt<H<C>>, f: Ref<'_>, e: Expr, memo: &mut rustc_hash::FxHashMap<Expr, Expr>) -> R<Option<Expr>> {
    if let Some(&r) = memo.get(&e) {
        return Ok(Some(r));
    }
    let h = expr(&mut rt.host, e);
    let r: Obj<Opt<lean::Expr>> = rt.apply_obj(f.to_owned(), [h])?;
    let out = if let Some(v) = r.borrow().get() {
        match handles::known_expr(&mut rt.host, v.erase())? {
            Some(v) => v,
            None => return Ok(None),
        }
    } else {
        let n = rt.elab().m.st_ref().get(e);
        match n {
            E::App(g, x) => {
                let Some(g) = replace_go(rt, f, g, memo)? else { return Ok(None) };
                let Some(x) = replace_go(rt, f, x, memo)? else { return Ok(None) };
                rt.elab().m.st().app(g, x)
            }
            E::Lam(n, bi, t, b) | E::Pi(n, bi, t, b) => {
                let Some(t) = replace_go(rt, f, t, memo)? else { return Ok(None) };
                let Some(b) = replace_go(rt, f, b, memo)? else { return Ok(None) };
                if matches!(rt.elab().m.st_ref().get(e), E::Lam(..)) { rt.elab().m.st().lam(n, bi, t, b) } else { rt.elab().m.st().pi(n, bi, t, b) }
            }
            E::Let(n, t, v, b, nd) => {
                let Some(t) = replace_go(rt, f, t, memo)? else { return Ok(None) };
                let Some(v) = replace_go(rt, f, v, memo)? else { return Ok(None) };
                let Some(b) = replace_go(rt, f, b, memo)? else { return Ok(None) };
                rt.elab().m.st().mk(E::Let(n, t, v, b, nd))
            }
            E::Proj(s, i, y) => {
                let Some(y) = replace_go(rt, f, y, memo)? else { return Ok(None) };
                rt.elab().m.st().mk(E::Proj(s, i, y))
            }
            E::MData(kv, y) => {
                let Some(y) = replace_go(rt, f, y, memo)? else { return Ok(None) };
                rt.elab().m.st().mdata(kv, y)
            }
            _ => e,
        }
    };
    memo.insert(e, out);
    Ok(Some(out))
}
/// `findImpl? (p : Expr → Bool) (e)`: the first subterm satisfying `p`, pre-order.
/// `Expr.findImpl? p e`, or `findExtImpl? p e` when `ext` (`p` gives a `FindStep`: `found` 0, `visit` 1, `done` 2):
/// the first subterm `p` accepts, in Lean's order.
fn find_of<C: Core>(rt: &mut Rt<H<C>>, p: Ref<'_>, e: Ref<'_, lean::Expr>, ext: bool) -> R<Obj<Opt<lean::Expr>>> {
    let fast_pred = if !ext { super::terms::match_find_pred(rt, p) } else { None };
    // Lean-owned expressions and lazy value roots are searched through their own projections; only term handles walk
    // the native store (whose handles match their projections).
    if !matches!(handles::kind_of(e.erase()), Some((handles::K_EXPR, _))) {
        if let Some(pred) = fast_pred {
            return super::terms::find_fast_lean(rt, e, pred);
        }
        return terms::find(rt, e, p, ext);
    }
    let e_native = to_expr(&mut rt.host, e.erase())?;
    if let Some(pred) = fast_pred {
        let bit = 1u16 << (pred as u8);
        let shared = e.is_shared();
        if shared && !rt.host.find_neg_cache.is_empty() && rt.host.find_neg_cache.get(&e.addr()).is_some_and(|(_, m)| m & bit != 0) {
            return Ok(Obj::none());
        }
        let res = find_fast_kexpr(rt, e_native, pred)?;
        if shared && res.borrow().obj_tag() == 0 {
            let addr = e.addr();
            if let Some((_, m)) = rt.host.find_neg_cache.get_mut(&addr) {
                *m |= bit;
            } else if rt.host.find_neg_cache.len() < super::terms::FIND_NEG_CACHE_CAP {
                rt.host.find_neg_cache.insert(addr, (e.to_owned(), bit));
            }
        }
        return Ok(res);
    }
    let e = e_native;
    let mut seen = rustc_hash::FxHashSet::default();
    let mut todo = vec![e];
    while let Some(x) = todo.pop() {
        if !seen.insert(x) {
            continue;
        }
        let h = lean_expr(&mut rt.host, x);
        let step: Obj = rt.apply_obj(p.to_owned(), [h.clone().erase()])?;
        match (ext, step.borrow().unbox()) {
            (false, 1) | (true, 0) => return Ok(Obj::some(h)),
            (true, 2) => continue,
            _ => {}
        }
        match rt.elab().m.st_ref().get(x) {
            E::App(mut g, y) if ext => {
                todo.push(y);
                while let E::App(f, a) = rt.elab().m.st_ref().get(g) {
                    todo.push(a);
                    g = f;
                }
                todo.push(g);
            }
            E::App(g, y) => todo.extend([y, g]),
            E::Lam(_, _, t, b) | E::Pi(_, _, t, b) => todo.extend([b, t]),
            E::Let(_, t, v, b, _) => todo.extend([b, v, t]),
            E::Proj(_, _, y) | E::MData(_, y) => todo.push(y),
            _ => {}
        }
    }
    Ok(Obj::none())
}


pub(super) fn find_fast_kexpr<C: Core>(rt: &mut Rt<H<C>>, root: Expr, pred: super::terms::FindPred) -> R<Obj<Opt<lean::Expr>>> {
    use super::terms::FindPred;
    let req_flag: u32 = match pred {
        FindPred::IsMData => crate::expr::F_MDATA,
        FindPred::IsProj => crate::expr::F_PROJ,
        FindPred::IsLet | FindPred::IsDepLet => crate::expr::F_LET,
        _ => 0,
    };
    if req_flag != 0 && (rt.elab().m.st_ref().ex.flags(root) & req_flag) == 0 {
        return Ok(Obj::none());
    }
    let mut seen: Option<rustc_hash::FxHashSet<Expr>> = None;
    let mut steps: usize = 0;
    let mut todo: smallvec::SmallVec<[Expr; 32]> = smallvec::smallvec![root];
    let target_name = match pred {
        FindPred::IsPreMatchCond => Some(rt.elab().m.st().names.of("Lean.Grind.PreMatchCond")),
        FindPred::IsSimpMatchDiscrsOnly => Some(rt.elab().m.st().names.of("Lean.Grind.simpMatchDiscrsOnly")),
        FindPred::IsBinderNameHint => Some(rt.elab().m.st().names.of("binderNameHint")),
        _ => None,
    };
    while let Some(x) = todo.pop() {
        steps += 1;
        if steps >= 16 {
            let set = seen.get_or_insert_with(rustc_hash::FxHashSet::default);
            if !set.insert(x) {
                continue;
            }
        }
        let st = rt.elab().m.st_ref();
        let node = st.get(x);
        let matched = match pred {
            FindPred::IsMData => matches!(node, E::MData(..)),
            FindPred::IsProj => matches!(node, E::Proj(..)),
            FindPred::IsLet => matches!(node, E::Let(..)),
            FindPred::IsDepLet => matches!(node, E::Let(_, _, _, _, false)),
            FindPred::IsPreMatchCond => {
                let tn = target_name.unwrap();
                matches!(node, E::App(f, _) if matches!(st.get(f), E::Const(c, _) if c == tn))
            }
            FindPred::IsSimpMatchDiscrsOnly => {
                let tn = target_name.unwrap();
                matches!(node, E::App(f, _) if matches!(st.get(f), E::App(g, _) if matches!(st.get(g), E::Const(c, _) if c == tn)))
            }
            FindPred::IsBinderNameHint => {
                let tn = target_name.unwrap();
                matches!(node, E::Const(c, _) if c == tn)
            }
            FindPred::IsEtaReducible => {
                matches!(node, E::Lam(..)) && super::terms::is_eta_reducible_native(st, x)
            }
            FindPred::IsUnnormalizedLevel => match node {
                E::Sort(u) => !super::terms::native_level_already_normalized_cheap(&st.lv, u),
                E::Const(_, us) => st.lv.list_get(us).iter().any(|&u| !super::terms::native_level_already_normalized_cheap(&st.lv, u)),
                _ => false,
            },
        };
        if matched {
            return Ok(Obj::some(lean_expr(&mut rt.host, x)));
        }
        let st = rt.elab().m.st_ref();
        let push_if = |todo: &mut smallvec::SmallVec<[Expr; 32]>, c: Expr| {
            if req_flag == 0 || (st.ex.flags(c) & req_flag) != 0 {
                todo.push(c);
            }
        };
        match node {
            E::App(g, y) => { push_if(&mut todo, y); push_if(&mut todo, g); }
            E::Lam(_, _, t, b) | E::Pi(_, _, t, b) => { push_if(&mut todo, b); push_if(&mut todo, t); }
            E::Let(_, t, v, b, _) => { push_if(&mut todo, b); push_if(&mut todo, v); push_if(&mut todo, t); }
            E::Proj(_, _, y) | E::MData(_, y) => push_if(&mut todo, y),
            _ => {}
        }
    }
    Ok(Obj::none())
}

/// `evalTactic stx` in the caller's `TacticM` (`tctx`, `goals_ref`, `t`): the elaborator's tactic, on the goals of
/// `Tactic.State`.
fn eval_tactic_of<C: Core>(rt: &mut Rt<H<C>>, stx: Ref<'_, lean::Syntax>, tctx: Ref<'_, lean::TacticContext>, goals_ref: Ref<'_, StRef<List<lean::MVarId>>>, t: TermRefs<'_>) -> R<Obj<IoResult<Any>>> {
    let old = t.enter(rt)?;
    let stx = entered_try!(rt, old, super::syntax::of_lean(&mut rt.host, stx.erase()));
    // `Tactic.State` has one field, so its reference holds the goal list itself.
    let mut goals = entered_try!(rt, old, super::goals_of(&mut rt.host, goals_ref.get_owned().borrow()));
    let trees0 = info_mark(rt);
    let realized0 = realization_marks(rt);
    // `evalTactic`'s `withRef` falls back to the caller's reference when the tactic has no position.
    let outer_ref = if stx.head_pos().is_none() {
        let reference = entered_try!(rt, old, super::syntax::of_lean(&mut rt.host, t.m.cctx.ref_().erase()));
        Some(std::mem::replace(&mut rt.elab().reference, reference))
    } else { None };
    let outer_recover = std::mem::replace(&mut rt.elab().tactic_recover, tctx.recover());
    let r = super::term_reader::with_caller(rt, t.tctx, t.m.cctx, |rt| with_error_recovery(rt, t.tctx, |rt|
        super::traces::with_core_traces(rt, t.m.csref, |rt|
            super::options::with_core(rt, t.m.cctx, t.m.csref, |e| {
                let lctx = e.m.lctx();
                e.with_tactic_context(lctx, |e| e.eval_tactic(&stx, &mut goals))
            })).and_then(|r| r))).and_then(|r| r);
    if let Some(reference) = outer_ref { rt.elab().reference = reference; }
    let r = r.and_then(|r| commit_command_aux(rt, t.m.cctx, t.m.csref).map(|c| r.and_then(|x| c.map(|()| x))));
    rt.elab().tactic_recover = outer_recover;
    let r = entered_try!(rt, old, r);
    if rt.trace_frames
        && let Err(e) = &r
    {
        eprintln!("[meta] evalTactic `{}` failed: {e:?}", rt.elab().text(&stx).chars().take(200).collect::<String>());
    }
    let roots: Vec<Expr> = goals.iter().map(|&g| rt.elab().m.st().mvar(g)).collect();
    let caller = leave(rt, old, &roots)?;
    hand_realizations(rt, realized0, t.m.csref)?;
    hand_info_trees(rt, trees0, t.m)?;
    let gl = super::lean_goals(&mut rt.host, &goals);
    drop(goals_ref.swap(rt, gl)?);
    match r {
        Ok(()) => Ok(Obj::<IoResult<Any>>::ok(Obj::scalar(0))),
        Err(e) => caller.ex_result(rt, e),
    }
}

/// The native elaborator's metavariable error registrations made since `mark`, into the Lean caller's term state (the
/// reference `term_ref`), where Lean's `logUnassignedUsingErrorInfos` reads them.
fn hand_mvar_errors<C: Core>(rt: &mut Rt<H<C>>, mark: &crate::elab::mvar_errors::MVarErrorsMark, tsref: Ref<'_, StRef<lean::TermState>>) -> R<()> {
    use crate::elab::mvar_errors::ExportedKind;
    let (infos, names) = rt.elab().mvar_errors.since(mark);
    // Only metavariables the caller's context still declares: a backtracking point can drop one after its registration.
    let declared = |rt: &mut Rt<H<C>>, id: u32| rt.elab().m.mdecl(id).declared();
    let infos: Vec<_> = infos.into_iter().filter(|(id, _, _)| declared(rt, *id)).collect();
    let names: Vec<_> = names.into_iter().filter(|(id, _)| declared(rt, *id)).collect();
    if infos.is_empty() && names.is_empty() {
        return Ok(());
    }
    let mvar = |rt: &mut Rt<H<C>>, id: u32| { let e = rt.elab().m.st().mvar(id); lean_expr(&mut rt.host, e) };
    let mut objs = Vec::with_capacity(infos.len());
    for (id, reference, kind) in infos {
        let m = mvar(rt, id);
        let r = super::syntax::to_lean_owned(&mut rt.host, &reference);
        let info = match kind {
            ExportedKind::Hole => lean_rt::calls::mvar_error_hole(rt, m.borrow(), r)?,
            ExportedKind::ImplicitArg(ctx, app) => {
                let lctx = super::state::lean_lctx(rt, ctx)?;
                let app = lean_expr(&mut rt.host, app);
                lean_rt::calls::mvar_error_implicit_arg(rt, m.borrow(), r, lctx, app)?
            }
            ExportedKind::Custom(data) => {
                let msg = native_msg(rt, &data)?;
                lean_rt::calls::mvar_error_custom(rt, m.borrow(), r, msg)?
            }
        };
        objs.push(info);
    }
    let mut pairs = Vec::with_capacity(names.len());
    for (id, n) in names {
        let m = mvar(rt, id);
        pairs.push(Obj::pair(m, super::syntax::lean_name_owned(&mut rt.host, n)));
    }
    let (objs, pairs) = (Obj::array_of(objs.into_iter()), Obj::array_of(pairs.into_iter()));
    tsref.take_with(rt, |rt, state| Ok((lean_rt::calls::add_mvar_error_infos(rt, state, objs.borrow(), pairs.borrow())?, ())))
}

/// Where the native elaborator's realizations stood when a Lean caller's term elaboration began: its constants and
/// the memoized realizations it replayed.
fn realization_marks<C: Core>(rt: &mut Rt<H<C>>) -> (usize, usize) {
    let e = rt.elab();
    (e.effects.consts.len(), e.replayed.len())
}

/// The constants the native elaborator realized since `marks` (a reserved name it resolved, say) and the memoized
/// realizations it replayed, in the Lean caller's environment (its `Core.State` in `core_ref`), as Lean's
/// `realizeConst` adds them there.
fn hand_realizations<C: Core>(rt: &mut Rt<H<C>>, (consts, replayed): (usize, usize), core_ref: Ref<'_, StRef<lean::CoreState>>) -> R<()> {
    let e = rt.elab();
    let added: Vec<crate::name::Name> = e.effects.consts[consts.min(e.effects.consts.len())..].iter().map(|c| c.name).collect();
    let replays: Vec<crate::name::Name> = { let at = replayed.min(e.replayed.len()); e.replayed.drain(at..).collect() };
    super::env::added_constants(rt, &added, core_ref)?;
    super::env::replayed_constants(rt, &replays, core_ref)
}

/// Where the native elaborator's info state stood when a Lean caller's elaboration began: its trees, and the holes it
/// had filled (`InfoState.assignment`).
struct InfoMark {
    trees: usize,
    assignment: crate::elab::info_tree::InfoAssignment,
}

fn info_mark<C: Core>(rt: &mut Rt<H<C>>) -> InfoMark {
    let info = &rt.elab().info;
    InfoMark { trees: info.trees.len(), assignment: info.assignment.clone() }
}

/// The trees the native elaborator recorded since `mark`, and the holes tactic blocks it ran filled since, in the Lean
/// caller's info state (its `Core.State` in `core_ref`): a tactic block the caller's synthesis runs fills the hole the
/// term's tree left for it, which the caller's tree has. A tactic block runs once; a postponed term's hole stays the
/// native elaborator's, which may elaborate it again (`withInfoHole` fills a hole at each attempt), its last attempt
/// the one its conversion takes.
fn hand_info_trees<C: Core>(rt: &mut Rt<H<C>>, mark: InfoMark, m: MetaRefs<'_>) -> R<()> {
    let trees = rt.elab().info.trees.split_off(mark.trees);
    let filled: Vec<(u32, std::rc::Rc<crate::elab::info_tree::Tree>)> = rt.elab().info.assignment.iter()
        .filter(|&(m, t)| t.is_tactic_block() && mark.assignment.get(m).is_none_or(|old| !std::rc::Rc::ptr_eq(old, t)))
        .map(|(&m, t)| (m, t.clone()))
        .collect();
    // The Meta state is read, not written, while its trees go to the Core state.
    let st = m.sref.get_owned();
    super::info::push_core_trees(rt, m.csref, st.borrow().mctx().to_owned(), &trees, &filled)
}


/// Build the throwing MetaM operation in the context in which the diagnostic arises.
pub(super) fn throw_action<C: Core>(rt: &mut Rt<H<C>>, text: &str, msg: &crate::meta::Msg) -> R<super::env::State> {
    use super::env::State;
    use crate::meta::Msg;
    let lean = match msg {
        Msg::Text => "Leap.throwText",
        Msg::Instance { kind, .. } => kind.function(),
        Msg::PatternCount { .. } => "Leap.throwMatchPatternCount",
        Msg::DeprecatedArg { .. } => "Leap.throwDeprecatedArg",
        Msg::InvalidNamedArg { .. } => "Leap.throwInvalidNamedArg",
        Msg::PatternNamedArgs { .. } => "Leap.throwInvalidPatternNamedArgs",
        Msg::ResolveLVal { .. } => "Leap.throwResolveLVal",
        Msg::Throw { lean, .. } => lean.name(),
        Msg::Data { .. } => "Leap.throwData",
    };
    let mut args: Vec<State> = match msg {
        Msg::Text => vec![State::from(Obj::string(text))],
        Msg::Instance { args, note, .. } => {
            let mut args: Vec<State> = args.iter().map(|&e| State::from(expr(&mut rt.host, e))).collect();
            let extra: Obj<Opt<Any>> = match note {
                None => Obj::none(),
                Some(crate::meta::InstanceNote::Text(s)) => Obj::some(lean_rt::calls::instance_note_of_string(rt, Obj::string_of(s))?.erase()),
                Some(crate::meta::InstanceNote::Lean(m)) => Obj::some(m.clone()),
                Some(crate::meta::InstanceNote::Numeral(v, ty)) => {
                    let ty = lean_expr(&mut rt.host, *ty);
                    Obj::some(lean_rt::calls::numeral_instance_note(rt, Obj::string_of(v), ty)?.erase())
                }
            };
            args.push(State::from(extra));
            args
        }
        Msg::PatternCount { expected, patterns } => {
            let pats = Obj::array_of(patterns.iter().map(|p| super::syntax::to_lean_owned(&mut rt.host, p)));
            vec![State::from(Obj::scalar(*expected)), State::from(pats.erase())]
        }
        Msg::DeprecatedArg { reference, decl, old, rename } => vec![
            State::from(super::syntax::to_lean_owned(&mut rt.host, reference).erase()),
            State::from(super::syntax::lean_name_owned(&mut rt.host, *decl).erase()),
            State::from(super::syntax::lean_name_owned(&mut rt.host, *old).erase()),
            State::from(Obj::scalar(usize::from(*rename))),
        ],
        Msg::InvalidNamedArg { reference, name, function, valid } => {
            let valid = Obj::array_of(valid.iter().map(|&n| super::syntax::lean_name_owned(&mut rt.host, n)));
            vec![
                State::from(super::syntax::to_lean_owned(&mut rt.host, reference).erase()),
                State::from(super::syntax::lean_name_owned(&mut rt.host, *name).erase()),
                State::from(super::syntax::lean_name_owned(&mut rt.host, *function).erase()),
                State::from(valid.erase()),
            ]
        }
        Msg::PatternNamedArgs { fun_id, refs, names, params, used } => {
            let refs = Obj::array_of(refs.iter().map(|r| super::syntax::to_lean_owned(&mut rt.host, r)));
            let mut names_of = |ns: &[crate::name::Name]| {
                State::from(Obj::array_of(ns.iter().map(|&n| super::syntax::lean_name_owned(&mut rt.host, n))).erase())
            };
            let (names, params, used) = (names_of(names), names_of(params), names_of(used));
            vec![State::from(super::syntax::to_lean_owned(&mut rt.host, fun_id).erase()), State::from(refs.erase()), names, params, used]
        }
        Msg::ResolveLVal { args, field_ref, full_ref } => {
            let field_ref = State::from(super::syntax::to_lean_owned(&mut rt.host, field_ref).erase());
            let full_ref = State::from(super::syntax::to_lean_owned(&mut rt.host, full_ref).erase());
            [field_ref, full_ref].into_iter()
                .chain(args.iter().map(|&e| State::from(expr(&mut rt.host, e))))
                .collect()
        }
        Msg::Throw { lean: crate::meta::LeanThrow::RflUnsolved { heq }, args } => {
            let (goal, rest) = args.split_first().expect("rfl goal");
            let rest = Obj::array(rest.iter().map(|&e| expr(&mut rt.host, e)));
            vec![State::from(Obj::scalar(usize::from(*heq))), State::from(expr(&mut rt.host, *goal)), State::from(rest)]
        }
        Msg::Throw { lean, args } => {
            let mut fixed: Vec<_> = lean.name_args().into_iter().map(|n| State::from(super::syntax::lean_name_owned(&mut rt.host, n).erase())).collect();
            if let crate::meta::LeanThrow::ApplyUnification { subject, conclusion } = lean {
                fixed.push(State::from(Obj::scalar(*subject as usize)));
                fixed.push(State::from(Obj::scalar(usize::from(*conclusion))));
            } else if let crate::meta::LeanThrow::ApplyArity(n) | crate::meta::LeanThrow::ApplyNMismatch(n) = lean {
                fixed.push(State::from(Obj::scalar(*n)));
            } else if let crate::meta::LeanThrow::CalcEndpoint { right } = lean {
                fixed.push(State::from(Obj::scalar(usize::from(*right))));
            } else if let crate::meta::LeanThrow::LValUnusableParameter { allow_named, coerced, .. } = lean {
                fixed.push(State::from(Obj::scalar(usize::from(*allow_named))));
                fixed.push(State::from(Obj::scalar(usize::from(*coerced))));
            } else if let crate::meta::LeanThrow::LValNoParameter { coerced, .. } = lean {
                fixed.push(State::from(Obj::scalar(usize::from(*coerced))));
            }
            if let crate::meta::LeanThrow::RewriteEquations(decl, hint) = lean {
                fixed.push(State::from(super::syntax::lean_name_owned(&mut rt.host, *decl).erase()));
                fixed.push(State::from(Obj::scalar(usize::from(*hint))));
            }
            fixed.extend(args.iter().map(|&x| State::from(expr(&mut rt.host, x))));
            fixed
        }
        Msg::Data { data, .. } => vec![State::from(native_msg(rt, data)?)],
    };
    meta_action(rt, lean, &mut args)
}

/// The structure of `msg` as Lean code observes it: a deferred context-free throw made now, at its reference.
pub(super) fn observed_structure<C: Core>(rt: &mut Rt<H<C>>, msg: &crate::meta::ErrMsg) -> R<Option<super::StructuredMessage>> {
    if let Some(data) = msg.structure() {
        return Ok(Some(data.clone()));
    }
    let Some(deferred) = msg.deferred() else { return Ok(None) };
    let reference = msg.reference().cloned().unwrap_or_else(|| rt.elab().get_ref().clone());
    super::StructuredMessage::capture(rt, reference, super::messages::NativeAction::Throw(deferred.clone())).map(Some)
}

pub(super) fn ambiguity_action<C: Core>(rt: &mut Rt<H<C>>, messages: &[crate::meta::ErrMsg]) -> R<super::env::State> {
    use super::env::State;
    let mut data = Vec::with_capacity(messages.len());
    for msg in messages {
        let message = observed_structure(rt, msg)?.ok_or_else(|| lean_rt::interp::Trap(super::messages::error_text(rt, msg).to_owned()))?;
        data.push(message.data(rt)?);
    }
    let mut args = vec![State::from(Obj::array_of(data.into_iter()))];
    meta_action(rt, "Leap.throwAppAmbiguity", &mut args)
}

pub(super) fn wrap_diagnostic<C: Core>(rt: &mut Rt<H<C>>, msg: &crate::meta::ErrMsg, function: &'static str,
    roots: &[Expr],
) -> R<super::messages::Action> {
    use super::{env::State, messages::Action};
    if let Some(cause) = observed_structure(rt, msg)? {
        let reference = rt.elab().get_ref().clone();
        cause.bind(rt, &reference)?;
        let arguments = roots.iter().map(|&e| State::from(expr(&mut rt.host, e))).collect();
        return Ok(Action::Rewrite { cause: cause.clone(), function, arguments });
    }
    let text = super::messages::error_text(rt, msg);
    let mut args = vec![throw_action(rt, text, &crate::meta::Msg::Text)?];
    args.extend(roots.iter().map(|&e| State::from(expr(&mut rt.host, e))));
    meta_action(rt, function, &mut args).map(Action::Throw)
}

pub(super) fn hint_action<C: Core>(rt: &mut Rt<H<C>>, message: &crate::meta::ErrMsg, hint: &crate::meta::DiagnosticHint) -> R<super::env::State> {
    use super::env::State;
    use crate::meta::SuggestionReplacement;
    let k = match observed_structure(rt, message)? {
        Some(data) => {
            let data = State::from(data.data(rt)?);
            meta_action(rt, "Leap.raiseDiagnostic", &mut vec![data])?
        }
        None => {
            let text = super::messages::error_text(rt, message);
            throw_action(rt, text, &crate::meta::Msg::Text)?
        }
    };
    let mut suggestions = Vec::with_capacity(hint.suggestions.len());
    for suggestion in &hint.suggestions {
        let h = &mut rt.host;
        // `TryThis.SuggestionText`: `tsyntax` of a syntax category's term, or `string`.
        let replacement = match &suggestion.replacement {
            SuggestionReplacement::Text(text) => Obj::ctor(1, [Obj::string_of(text).erase()], 0),
            SuggestionReplacement::Syntax(cat, stx) =>
                Obj::ctor(0, [super::syntax::lean_name_owned(h, *cat).erase(), super::syntax::to_lean_owned(h, stx).erase()], 0),
        };
        let span = suggestion.span.as_ref().map_or_else(Obj::none, |r| Obj::some(Obj::pair(Obj::<lean_rt::view::Nat>::small(r.start as usize), Obj::<lean_rt::view::Nat>::small(r.end as usize))));
        let preview = suggestion.preview.as_ref().map_or_else(Obj::none, |s| Obj::some(super::syntax::to_lean_owned(h, s)));
        let title = suggestion.title.as_ref().map_or_else(Obj::none, |t| Obj::some(Obj::string_of(t)));
        let label = suggestion.constant_label.map_or_else(Obj::none, |n| Obj::some(super::syntax::lean_name_owned(h, n)));
        let pre_info = suggestion.pre_info.as_ref().map_or_else(Obj::none, |t| Obj::some(Obj::string_of(t)));
        suggestions.push(lean_rt::calls::native_hint_suggestion(rt, replacement, span, preview, title, label,
            suggestion.without_diff, pre_info)?);
    }
    let reference = super::syntax::to_lean_owned(&mut rt.host, &hint.reference).erase();
    let mut args = vec![k, State::from(reference), State::from(native_msg(rt, &hint.text)?),
        State::from(Obj::array_of(suggestions.into_iter()))];
    meta_action(rt, "Leap.throwWithHint", &mut args)
}

/// `Leap.NativeMsg` of `m` (owned).
pub(super) fn native_msg<C: Core>(rt: &mut Rt<H<C>>, m: &crate::meta::msg_data::MsgData) -> R<Obj> {
    use crate::meta::msg_data::MsgData;
    let name = |rt: &mut Rt<H<C>>, n| super::syntax::lean_name_owned(&mut rt.host, n).erase();
    Ok(match m {
        MsgData::Text(s) => Obj::ctor(0, [Obj::string(s)], 0),
        MsgData::Expr(e) => Obj::ctor(1, [expr(&mut rt.host, *e)], 0),
        MsgData::Goal(g) => Obj::ctor(2, [super::handles::mvar_name(&mut rt.host, *g).erase()], 0),
        MsgData::ConstName(n) => Obj::ctor(3, [name(rt, *n)], 0),
        MsgData::Name(n) => Obj::ctor(4, [name(rt, *n)], 0),
        MsgData::Line => Obj::scalar(5),
        MsgData::Nest(k, m) => Obj::ctor(6, [Obj::scalar(*k as usize), native_msg(rt, m)?], 0),
        MsgData::Compose(ms) => Obj::ctor(7, [Obj::array(ms.iter().map(|m| native_msg(rt, m)).collect::<R<Vec<_>>>()?.into_iter())], 0),
        MsgData::InlineExpr(e) => Obj::ctor(8, [expr(&mut rt.host, *e)], 0),
        MsgData::Note(ms) => Obj::ctor(9, [Obj::array(ms.iter().map(|m| native_msg(rt, m)).collect::<R<Vec<_>>>()?.into_iter())], 0),
        MsgData::Tagged(t, m) => Obj::ctor(10, [name(rt, *t), native_msg(rt, m)?], 0),
        MsgData::Indent(e) => Obj::ctor(11, [expr(&mut rt.host, *e)], 0),
        MsgData::HasTypeButIsExpected(a, b) => Obj::ctor(12, [expr(&mut rt.host, *a), expr(&mut rt.host, *b)], 0),
        MsgData::Hint(s) => Obj::ctor(13, [Obj::string(s)], 0),
        MsgData::ExprArray(es) => Obj::ctor(14, [Obj::array(es.iter().map(|&e| expr(&mut rt.host, e)))], 0),
        MsgData::OptionalExprArray(es) => Obj::ctor(15, [Obj::array(es.iter().map(|e| match e {
            Some(e) => Obj::ctor(1, [expr(&mut rt.host, *e)], 0),
            None => Obj::scalar(0),
        }))], 0),
        MsgData::Captured(msg) => match observed_structure(rt, msg)? {
            Some(data) => Obj::ctor(16, [data.data(rt)?.erase()], 0),
            None => Obj::ctor(0, [Obj::string(super::messages::error_text(rt, msg))], 0),
        },
        MsgData::Syntax(stx) => Obj::ctor(17, [super::syntax::to_lean_owned(&mut rt.host, stx).erase()], 0),
        MsgData::AutoImplicitFailure { name: id, expected } => Obj::ctor(18, [name(rt, *id), Obj::string(expected)], 0),
        MsgData::InlineExprTrailing(e) => Obj::ctor(19, [expr(&mut rt.host, *e)], 0),
        MsgData::Level(l) => Obj::ctor(20, [super::handles::level(&mut rt.host, *l).erase()], 0),
        MsgData::ExprList(es) => Obj::ctor(21, [Obj::array(es.iter().map(|&e| expr(&mut rt.host, e)))], 0),
        MsgData::ExprDiff { before, lhs, between, rhs, disable_smart_unfolding } => {
            let mut message = Obj::ctor(22, [
                Obj::string(before), expr(&mut rt.host, *lhs), Obj::string(between), expr(&mut rt.host, *rhs),
            ], 1);
            message.set_scalar_field::<u8>(4, 0, u8::from(*disable_smart_unfolding));
            message
        }
        MsgData::LevelList(ls) => Obj::ctor(23, [Obj::array(ls.iter().map(|&l| super::handles::level(&mut rt.host, l).erase()))], 0),
        MsgData::UniverseConstraint { entry, stuck, .. } => {
            let mut message = Obj::ctor(24, [super::postponed::encode_entry(rt, entry, None)?.erase()], 1);
            message.set_scalar_field::<u8>(1, 0, u8::from(*stuck));
            message
        }
    })
}

/// A partially applied MetaM function, including any erased type arguments before its fixed arguments.
pub(super) fn meta_action<C: Core>(rt: &mut Rt<H<C>>, name: &str, fixed: &mut Vec<super::env::State>) -> R<super::env::State> {
    let f = super::fun(rt, name);
    let f = super::boxed_function(rt, f)?;
    let arity = rt.arity(f).expect("MetaM function arity");
    // The function's arguments before its five `MetaM` ones: its erased ones, then those `fixed` gives.
    let erased = (arity - 5).checked_sub(fixed.len()).expect("MetaM function arguments");
    let args = std::iter::repeat_with(|| Obj::scalar(0)).take(erased).chain(fixed.drain(..).map(super::env::State::into_obj)).collect();
    Ok(super::env::State::from(lean_rt::obj::Obj::closure_of(f, arity, args)))
}

/// [`ex_result`] at the erased object type.
pub(super) fn ex_error<C: Core>(rt: &mut Rt<H<C>>, e: crate::meta::Ex) -> R<Obj> {
    ex_result::<C, Any>(rt, e).map(Obj::erase)
}

/// The result `r` (owned) of an override whose native code swallowed a runtime exception: that exception instead.
#[cold]
pub(super) fn raise_pending<C: Core, T>(rt: &mut Rt<H<C>>, r: Obj<IoResult<T>>) -> R<Obj<IoResult<T>>> {
    drop(r);
    let pending = crate::meta::take_pending().expect("a swallowed runtime exception");
    ex_result(rt, pending.raise())
}

/// The `IO` error result of the engine's exception `e`: an exception crosses the boundary with the message data and
/// source reference it acquired when raised.
pub(super) fn ex_result<C: Core, T>(rt: &mut Rt<H<C>>, e: crate::meta::Ex) -> R<Obj<IoResult<T>>> {
    Ok(Obj::<IoResult<T>>::error(exception(rt, e)?))
}

/// Lean's `Exception` for the engine's exception `e`.
pub(super) fn exception<C: Core>(rt: &mut Rt<H<C>>, e: crate::meta::Ex) -> R<Obj> {
    exception_with_ref(rt, e, |rt| {
        let reference = rt.elab().get_ref().clone();
        super::syntax::to_lean_owned(&mut rt.host, &reference)
    })
}

fn exception_with_ref<C: Core>(
    rt: &mut Rt<H<C>>, e: crate::meta::Ex, caller_ref: impl FnOnce(&mut Rt<H<C>>) -> Obj<lean::Syntax>,
) -> R<Obj> {
    use crate::meta::{Caught, RuntimeParts};
    Ok(match e.into_caught() {
        Err(runtime) => match runtime.into_parts() {
            // A limit Lean code raised, as raised.
            RuntimeParts::Limit(_, msg) if msg.structure().is_some() => {
                let data = msg.structure().expect("a structure").clone();
                structured_exception(rt, &msg, data)?
            }
            RuntimeParts::Limit(limit, msg) => {
                // Lean's `throwMaxRecDepthAt` and `throwMaxHeartbeat`: the message tagged with the limit, which
                // `Exception.isRuntime` reads, so that only `tryCatchRuntimeEx` catches the exception.
                let tag = limit.tag().expect("a limit's tag");
                let text = super::messages::error_text(rt, &msg).to_owned();
                let reference = match msg.reference() {
                    Some(reference) => super::syntax::to_lean_owned(&mut rt.host, reference),
                    None => caller_ref(rt),
                };
                // `MessageData.ofFormat (.text text)`.
                let data = lean_rt::calls::instance_note_of_string(rt, Obj::string_of(&text))?;
                let data = Obj::<lean::MessageData>::tagged(Obj::<lean::Name>::of_str(tag), data);
                Obj::ctor(0, [reference.erase(), data.erase()], 0)
            }
            RuntimeParts::Interrupt(ex) => ex.value,
        },
        Ok(Caught::Error(msg)) => match observed_structure(rt, &msg)? {
            None => {
                // A plain error at the reference it has.
                let text = super::messages::error_text(rt, &msg).to_owned();
                let reference = match msg.reference() {
                    Some(reference) => super::syntax::to_lean_owned(&mut rt.host, reference),
                    None => caller_ref(rt),
                };
                lean_rt::calls::mk_error_at(rt, reference, Obj::string_of(&text))?
            }
            Some(data) => structured_exception(rt, &msg, data)?,
        },
        Ok(Caught::AutoBound(n)) => {
            let n = super::syntax::lean_name_owned(&mut rt.host, n);
            lean_rt::calls::mk_auto_bound_exception(rt, n)?
        }
        Ok(Caught::Stuck) => lean_rt::calls::mk_stuck_exception(rt, Obj::scalar(0))?,
        Ok(Caught::StringLitToCtor) => lean_rt::calls::mk_string_lit_to_ctor_exception(rt, Obj::scalar(0))?,
        Ok(Caught::Postpone) => lean_rt::calls::mk_postpone_exception(rt, Obj::scalar(0))?,
        Ok(Caught::AbortTerm) => lean_rt::calls::mk_abort_term_exception(rt, Obj::scalar(0))?,
        Ok(Caught::Abort) => lean_rt::calls::mk_abort_command_exception(rt, Obj::scalar(0))?,
        Ok(Caught::AbortTactic) => lean_rt::calls::mk_abort_tactic_exception(rt, Obj::scalar(0))?,
        Ok(Caught::Internal(ex)) => ex.value,
        Ok(Caught::UnsupportedSyntax) => lean_rt::calls::mk_unsupported_syntax_exception(rt, Obj::scalar(0))?,
    })
}

/// `Exception.error ref data` of the error `msg` whose message is `data`.
fn structured_exception<C: Core>(rt: &mut Rt<H<C>>, msg: &crate::meta::ErrMsg, data: super::StructuredMessage) -> R<Obj> {
    let reference = msg.reference().cloned().unwrap_or_else(|| rt.elab().get_ref().clone());
    data.bind(rt, &reference)?;
    let reference = super::syntax::to_lean_owned(&mut rt.host, &reference);
    Ok(Obj::ctor(0, [reference.erase(), data.data(rt)?.erase()], 0))
}


#[derive(Clone, Copy)]
enum CommandEntry {
    Command,
    Declaration,
}

// A Lean command calls a native elaborator in its own scope and environment. The macro scopes continue from the
// caller and back; the native elaborator and the Lean code it runs have metavariable versions of their own.
fn elab_command_of<C: Core>(rt: &mut Rt<H<C>>, syntax: Ref<'_, lean::Syntax>, cctx: Ref<'_, lean::CommandContext>, csref: Ref<'_, StRef<lean::CommandState>>, entry: CommandEntry) -> R<Obj<IoResult<Any>>> {
    let stx = super::parser::stx_of(&mut rt.host, syntax)?;
    let suppress = cctx.suppress_elab_errors();
    let check_deprecated = crate::elab::DeprecationCheck::of_lean_index(cctx.check_deprecated());
    csref.with_value(rt, |st| super::advance_macro_scope(st.next_macro_scope()))?;
    // The Lean caller's state, which it goes on with whatever the command does (its declarations keep the engine's
    // terms: `Elab::reset` defers to the command the Lean code runs in).
    let outer = rt.host.sync.suspend_command();
    // `elabCommand` runs the command's steps in Core contexts of their own, which `Command.liftCoreM` starts at the
    // heartbeat count then: the command's budget starts now, at the caller's `maxHeartbeats`.
    let outer_budget = {
        let m = &mut rt.elab().m;
        let now = m.heartbeats();
        let outer_budget = m.replace_core_budget((now, 0));
        m.replace_core_budget((now, outer_budget.1));
        outer_budget
    };
    let outer_indices = state::replace_projection_counters(rt, (0, 0));
    let command = std::mem::replace(&mut rt.host.command, false);
    let lean_frames = std::mem::replace(&mut rt.host.lean_frames, 0);
    // The caller's `suppressElabErrors` and `checkDeprecated` (`Command.Context`) are the command's.
    let outer_suppress = std::mem::replace(&mut rt.elab().suppress_elab_errors, suppress);
    let outer_check_deprecated = std::mem::replace(&mut rt.elab().check_deprecated, check_deprecated);
    let forward_depth = rt.host.forward_depth;
    rt.host.forward_depth += 1;
    let scope = super::messages::enter(rt, super::messages::Caller::Command(csref.to_owned()));
    let outer_view = super::enter_caller(rt, csref);
    let outer_scope = rt.elab().m.engine().enter_tactic_scope();
    let outer_meta_settings = rt.elab().m.engine().save_command_settings();
    // A declaration can be elaborated inside a tactic via liftCommandElabM.
    // Its reset must not freeze the caller's unfinished frames or consume its holes.
    let enabled = rt.elab().info.enabled;
    let outer_info = std::mem::take(&mut rt.elab().info);
    rt.elab().info.enabled = enabled;
    let outer_scope_options = rt.elab().command.scope.options.clone();
    let r = forwarded_command(rt, syntax, cctx, csref, &stx, entry);
    rt.elab().info = outer_info;
    rt.elab().m.engine().restore_command_settings(outer_meta_settings);
    rt.elab().m.engine().leave_tactic_scope(outer_scope);
    super::leave_caller(rt, outer_view);
    let messages = super::messages::leave(rt, scope);
    rt.host.forward_depth = forward_depth;
    rt.host.command = command;
    rt.host.lean_frames = lean_frames;
    rt.elab().suppress_elab_errors = outer_suppress;
    rt.elab().check_deprecated = outer_check_deprecated;
    state::replace_projection_counters(rt, outer_indices);
    rt.elab().m.replace_core_budget(outer_budget);
    state::resume_command(rt, outer);
    // The scopes the elaborator leaves are the caller's.
    let scopes = super::scopes::all(rt);
    // `forwarded_command`'s `with_native_from` restored `m.opts()` to the outer command's; restore
    // `scope.options` so `options::caller(rt)` stays in sync with `m.opts()`.
    rt.elab().command.scope.options = outer_scope_options;
    let (scopes, set) = match scopes {
        Ok(l) => (Ok(()), Some(l)),
        Err(e) => (Err(e), None),
    };
    csref.modify(rt, |st| {
        let mut st = st.into_mut();
        st.set_next_macro_scope(Obj::<Nat>::small(crate::elab::hygiene::next_scope() as usize));
        if let Some(l) = set { st.set_scopes(l); }
        (st.into_obj(), ())
    })?;
    scopes?;
    messages?;
    match r? {
        Ok(Some(report)) => match entry {
            CommandEntry::Command => super::kernel_exception::log(rt, syntax, cctx, csref, &report),
            CommandEntry::Declaration => {
                let opts = command_options(rt, csref)?;
                super::kernel_exception::kernel_result(rt, Some(&report), "", opts.borrow())
            }
        },
        Ok(None) => Ok(Obj::<IoResult<Any>>::ok(Obj::scalar(0))),
        Err(ex) => ex_result(rt, ex),
    }
}

/// The command `stx` elaborated for the Lean caller of `elab_command` (its arguments `a`), in the namespace and
/// visibility of the caller's innermost scope: its kernel diagnostic, if the kernel refused a declaration.
/// Its info trees and parser entries are the caller's.
fn forwarded_command<C: Core>(rt: &mut Rt<H<C>>, _syntax: Ref<'_, lean::Syntax>, cctx: Ref<'_, lean::CommandContext>, csref: Ref<'_, StRef<lean::CommandState>>, stx: &crate::parse::stx::Stx, entry: CommandEntry) -> R<crate::meta::R<Option<crate::kernel::report::Report>>> {
    super::take_up_before_native(rt, csref)?;
    let state = csref.get_owned();
    let env = state.borrow().env().to_owned();
    // The command elaborates in the caller's environment: what Lean code added that it no longer sees is gone
    // (`#eval` runs its action after dropping its `_eval`; the engine does not see its constants, `enter_caller`), and
    // the command's epochs descend from that environment's, so that none of them brings it back.
    let (command_exporting, env_exts) = {
        let checked = super::env::Env::of(env.borrow())?;
        super::env::select_constants_epoch(rt, checked);
        super::layers::select_environment(rt, checked.epoch(), super::layers::Selection::After(0)).map_err(lean_rt::interp::Trap)?;
        (checked.exporting(), super::env::State::of(checked.exts()))
    };
    // In the caller's scopes (`Command.State.scopes`), which Lean code may have changed (`withWeakNamespace`,
    // `withScope`, `modifyScope`, the commands it ran).
    let outer_options = super::options::caller(rt)?;
    if let Err(e) = super::scopes::set_native(rt, state.borrow().scopes())? {
        return Ok(Err(e));
    }
    drop(state);
    let opts = command_options(rt, csref)?;
    let consts0 = rt.elab().effects.consts.len();
    let before = super::env::forwarded_start(rt);
    let parser0 = rt.elab().effects.parser.len();
    // A refusal of the kernel's before this command is not its.
    drop(rt.elab().m.take_kernel_report());
    super::info::freeze_command_trees(rt, csref)?;
    let trees0 = rt.elab().info.trees.len();
    rt.elab().info_readers += 1;
    // The command's records are in a layer of its own, in the caller's environment once it returns.
    let layer = super::layers::enter(rt);
    let r = super::env::with_forwarded_declarations(rt, consts0, |rt| {
        super::overlay::with(rt, env, |rt| {
            super::env::with_forwarded_extensions(rt, env_exts, |rt| {
                super::options::with_native_from(rt, outer_options, opts, |rt| {
                    let el = rt.elab();
                    // In the caller's environment's scope, public when it `isExporting` (`withExporting`).
                    let exporting = el.exporting();
                    let outer = std::mem::replace(&mut el.command_exporting, command_exporting);
                    // The forwarded command publishes its own namespaces to the caller's environment.
                    let mut outer_namespaces = std::mem::take(&mut el.new_namespaces);
                    let r = elaborate_forwarded(rt, cctx, csref, stx, entry).map_err(crate::meta::Ex::trap);
                    let el = rt.elab();
                    outer_namespaces.append(&mut el.new_namespaces);
                    el.new_namespaces = outer_namespaces;
                    el.command_exporting = outer;
                    // The elaborator's own flag before the forwarded command (in a public scope its view with it).
                    el.set_exporting(exporting);
                    if let Err(ex) = r? {
                        if ex.is_error() && let Some(report) = el.m.take_kernel_report() {
                            return Ok(Some(report));
                        }
                        match entry {
                            CommandEntry::Command => el.with_ref(&stx.to_syntax(), |el| el.log_command_exception(ex))?,
                            CommandEntry::Declaration => {
                                // A compiler abort leaves the declarations added before it threw.
                                if ex.is_abort() { el.report_command_kernel_refusals(consts0)?; }
                                return Err(ex);
                            }
                        }
                    }
                    el.report_command_kernel_refusals(consts0)?;
                    Ok(None)
                })
            })
        })
    });
    rt.elab().info_readers -= 1;
    let layer = super::layers::leave(rt, layer);
    let (r, states) = r?;
    // The parser state changes as the command returns (`elabCommand`): what it registered is in force for the Lean
    // code's next commands and for the native elaborator's.
    let e = rt.elab();
    if e.effects.parser.len() > parser0
        && let Some(mut frontend) = e.parser_frontend.take()
    {
        let effects = e.effects.parser.split_off(parser0);
        let out = frontend.apply(rt.elab(), effects);
        rt.elab().parser_frontend = Some(frontend);
        match out {
            Ok(registered) => rt.host.applied_parser_effects.extend(registered),
            Err(x) => return trap(format!("the parser state of a command Lean code elaborates: {x}")),
        }
    }
    // The command's info trees are the Lean caller's (`elabCommand`'s `withInfoTreeContext` adds them to its state).
    let trees = rt.elab().info.trees.split_off(trees0);
    let holes = std::mem::take(&mut rt.elab().info.assignment);
    super::info::push_command_trees(rt, csref, &trees, &holes)?;
    // What the command added is in the Lean caller's environment (`elabCommand` changes `Command.State.env`): Lean code
    // that goes back to an earlier environment drops it, as it drops what Lean code adds (`withoutModifyingEnv`, a
    // docstring's examples). Lean code's parser extension takes up the syntax it declared.
    let added: Vec<crate::name::Name> = rt.elab().effects.consts[consts0..].iter().map(|c| c.name).collect();
    let epoch = super::env::forwarded_effects(rt, before, &added, states, csref)?;
    if let Some(layer) = layer {
        super::env::bind_record_layer_at(rt, layer, epoch);
    }
    Ok(r)
}

fn elaborate_forwarded<C: Core>(
    rt: &mut Rt<H<C>>, cctx: Ref<'_, lean::CommandContext>, csref: Ref<'_, StRef<lean::CommandState>>, stx: &crate::parse::stx::Stx, entry: CommandEntry,
) -> R<crate::meta::R<()>> {
    match entry {
        CommandEntry::Command => Ok(rt.elab().elab_nested_command(stx)),
        CommandEntry::Declaration => {
            let small = |n: Ref<'_, Nat>| n.small().map_or_else(|| trap("index out of range"), |v| Ok(v as u64));
            let context = lean_rt::calls::command_declaration_context(rt, cctx)?;
            let reference = super::syntax::of_lean(&mut rt.host, context.borrow().fst().erase())?;
            let reader = context.borrow().snd();
            let scope = small(reader.fst())?;
            let current = small(reader.snd())?;
            let limit = csref.with_value(rt, |st| small(st.max_rec_depth()))?;
            let depth = crate::core::RecursionDepth { current, limit: Some(limit) };
            let el = rt.elab();
            let saved = (el.aux_name_base, el.aux_name_idx, std::mem::take(&mut el.aux_name_parents));
            let result = set_decl_ngen(&mut rt.host, csref.get_owned().borrow().aux_decl_n_gen()).and_then(|()| {
                let outer = std::mem::replace(&mut rt.elab().command_scope, scope);
                let outer_depth = rt.elab().m.replace_recursion_depth(depth);
                let result = super::traces::with_command_traces(rt, csref, |rt| {
                    rt.elab().elab_nested_declaration(stx, &reference)
                });
                rt.elab().m.replace_recursion_depth(outer_depth);
                rt.elab().command_scope = outer;
                let generator = decl_ngen(&mut rt.host);
                csref.modify(rt, |st| {
                    let mut st = st.into_mut();
                    st.set_aux_decl_n_gen(generator);
                    (st.into_obj(), ())
                })?;
                result
            });
            let el = rt.elab();
            (el.aux_name_base, el.aux_name_idx, el.aux_name_parents) = saved;
            result
        }
    }
}



/// Use the Lean caller's recovery policy (`Term.Context.errToSorry`) for the entire native term operation, including
/// postponed work.
fn with_error_recovery<C: Core, T>(rt: &mut Rt<H<C>>, tctx: Ref<'_, lean::TermContext>, f: impl FnOnce(&mut Rt<H<C>>) -> T) -> T {
    let outer = std::mem::replace(&mut rt.elab().err_to_sorry, tctx.err_to_sorry());
    let result = f(rt);
    rt.elab().err_to_sorry = outer;
    result
}

/// The caller's `Term.Context.ignoreTCFailures` for the native operation; returns the native caller's.
fn enter_ignore_tc_failures<C: Core>(rt: &mut Rt<H<C>>, tctx: Ref<'_, lean::TermContext>) -> bool {
    std::mem::replace(&mut rt.elab().ignore_tc_failures, tctx.ignore_t_c_failures())
}

/// `withAutoBoundImplicit`, the variables it bound so far. An empty scope with `autoImplicit` off still
/// affects unknown-identifier diagnostics. Return the native caller's context for restoration.
fn enter_auto_bound<C: Core>(rt: &mut Rt<H<C>>, tctx: Ref<'_, lean::TermContext>) -> R<Option<Vec<Expr>>> {
    let bound = match tctx.auto_bound_implicit_context().get() {
        None => None,
        Some(ctx) if !ctx.auto_implicit_enabled() => Some(Vec::new()),
        Some(ctx) => {
            let mut xs = Vec::new();
            state::pa_elems(ctx.bound_variables(), &mut xs);
            Some(xs.into_iter().map(|x| to_expr(&mut rt.host, x.erase())).collect::<R<Vec<_>>>()?)
        }
    };
    Ok(std::mem::replace(&mut rt.elab().auto_bound, bound))
}


/// The native elaborator's universe names are the caller's `Term.State.levelNames` (`tsref`) while `f` runs, and what
/// it changed of them goes back there.
fn with_term_levels<C: Core, T>(rt: &mut Rt<H<C>>, tsref: Ref<'_, StRef<lean::TermState>>, f: impl FnOnce(&mut Rt<H<C>>) -> T) -> T {
    let names = super::frame::decode_levels(rt, tsref.get_owned().borrow().level_names());
    let saved = std::mem::replace(&mut rt.elab().level_names, names.clone());
    let result = f(rt);
    if rt.elab().level_names != names {
        let current = rt.elab().level_names.clone();
        let levels = super::frame::encode_levels(rt, &current);
        tsref.modify(rt, |st| {
            let mut st = st.into_mut();
            st.set_level_names(levels);
            (st.into_obj(), ())
        }).expect("the term state holds the level names Lean code set");
    }
    rt.elab().level_names = saved;
    result
}

/// `Term.elabTerm stx expectedType? catchExPostpone implicitLambda` in the caller's `TermElabM` (`t`): the native term
/// elaborator.
fn elab_term_of<C: Core>(rt: &mut Rt<H<C>>, stx: Ref<'_, lean::Syntax>, expected: Ref<'_, Opt<lean::Expr>>, catch: bool, implicit: bool, t: TermRefs<'_>) -> R<Obj<IoResult<lean::Expr>>> {
    let old = t.enter(rt)?;
    let stx = entered_try!(rt, old, super::syntax::of_lean(&mut rt.host, stx.erase()));
    let expected = match expected.get() {
        None => None,
        Some(x) => Some(entered_try!(rt, old, to_expr(&mut rt.host, x.erase()))),
    };
    // `Term.Context.mayPostpone` and `holesAsSyntheticOpaque`: the caller's, as Lean's `elabTerm` runs under them.
    let (may_postpone, holes_opaque) = (t.tctx.may_postpone(), t.tctx.holes_as_synthetic_opaque());
    let aux0 = entered_try!(rt, old, enter_aux_decls(rt, t.m.ctx));
    let auto = enter_auto_bound(rt, t.tctx);
    if auto.is_err() {
        std::rc::Rc::make_mut(&mut rt.elab().aux_rec_decls).truncate(aux0);
    }
    let outer_auto = entered_try!(rt, old, auto);
    let outer = std::mem::replace(&mut rt.elab().may_postpone, may_postpone);
    let outer_holes = std::mem::replace(&mut rt.elab().holes_as_synthetic_opaque, holes_opaque);
    let outer_sorry = std::mem::replace(&mut rt.elab().err_to_sorry, t.tctx.err_to_sorry());
    let outer_ignore = enter_ignore_tc_failures(rt, t.tctx);
    let trees0 = info_mark(rt);
    let errors0 = rt.elab().mvar_errors.mark();
    let realized0 = realization_marks(rt);
    let let_recs0 = rt.elab().let_recs_to_lift.len();
    let r = super::term_reader::with_caller(rt, t.tctx, t.m.cctx, |rt|
        with_error_recovery(rt, t.tctx, |rt| with_term_levels(rt, t.tsref, |rt|
            super::traces::with_core_traces(rt, t.m.csref, |rt|
                super::options::with_core(rt, t.m.cctx, t.m.csref, |e| e.elab_term(&stx, expected, catch, implicit))).and_then(|r| r)))).and_then(|r| r);
    std::rc::Rc::make_mut(&mut rt.elab().aux_rec_decls).truncate(aux0);
    let r = r.and_then(|r| commit_command_aux(rt, t.m.cctx, t.m.csref).map(|c| r.and_then(|x| c.map(|()| x))));
    rt.elab().may_postpone = outer;
    rt.elab().holes_as_synthetic_opaque = outer_holes;
    rt.elab().err_to_sorry = outer_sorry;
    rt.elab().ignore_tc_failures = outer_ignore;
    rt.elab().auto_bound = outer_auto;
    let r = entered_try!(rt, old, r);
    if rt.trace_frames {
        let e = rt.elab();
        let shown = match &r {
            Ok(t) => e.show(*t),
            Err(err) => format!("{err:?}"),
        };
        eprintln!("[meta] elabTerm `{}`: {}", e.text(&stx).chars().take(200).collect::<String>(), shown.chars().take(600).collect::<String>());
    }
    // The `let rec`s registered for a term state of Lean code's own are that term state's, as Lean's `elabLetRec`
    // registers them in the caller's; a root's is the native caller's, whose declaration lifts them.
    let let_recs = if rt.host.term_states.is_root(t.tsref) {
        Vec::new()
    } else {
        let e = rt.elab();
        e.let_recs_to_lift.split_off(let_recs0.min(e.let_recs_to_lift.len()))
    };
    let let_recs = if r.is_ok() { let_recs } else { Vec::new() };
    let mut roots: Vec<Expr> = r.as_ref().ok().copied().into_iter().collect();
    // The trees handed to the caller name their terms' metavariables in its context, where they are read: with the
    // assignments its later work makes, as Lean's own trees are.
    {
        let e = rt.elab();
        let trees = std::mem::take(&mut e.info.trees);
        let mut terms = Vec::new();
        for t in trees.get(trees0.trees..).unwrap_or_default() {
            t.terms(&mut |g| e.m.st().mvar(g), &mut terms);
        }
        for (m, t) in e.info.assignment.iter() {
            if trees0.assignment.get(m).is_none_or(|old| !std::rc::Rc::ptr_eq(old, t)) {
                t.terms(&mut |g| e.m.st().mvar(g), &mut terms);
            }
        }
        e.info.trees = trees;
        roots.extend(terms.into_iter().filter(|&t| e.m.st_ref().ex.has_any_mvar(t)));
    }
    for l in let_recs.iter().flatten() {
        let mvar = rt.elab().m.st().mvar(l.mvar);
        roots.extend([l.ty, l.val, mvar]);
        state::local_roots(&rt.elab().m, l.lctx, |term| roots.push(term));
    }
    let caller = leave(rt, old, &roots)?;
    hand_info_trees(rt, trees0, t.m)?;
    hand_realizations(rt, realized0, t.m.csref)?;
    hand_mvar_errors(rt, &errors0, t.tsref)?;
    if !let_recs.is_empty() {
        let registered = hand_let_recs(rt, let_recs, t)?;
        if let lean::EstOutView::Error(e) = registered.borrow().view() {
            return Ok(Obj::<IoResult<lean::Expr>>::error(e.field0().to_owned()));
        }
    }
    match r {
        Ok(e) => Ok(Obj::<IoResult<lean::Expr>>::ok(lean_expr(&mut rt.host, e))),
        Err(e) => caller.ex_result(rt, e),
    }
}

/// `Leap.registerNativeLetRecs` on the `let rec` blocks `blocks` in the caller's term state (`t`): its `TermElabM`
/// result.
fn hand_let_recs<C: Core>(rt: &mut Rt<H<C>>, blocks: Vec<Vec<crate::elab::let_rec::LetRecToLift>>, t: TermRefs<'_>) -> R<Obj<IoResult<Any>>> {
    let stx = |rt: &mut Rt<H<C>>, s: &crate::syntax::Syntax| super::syntax::to_lean_owned(&mut rt.host, s);
    let name = |rt: &mut Rt<H<C>>, n: crate::name::Name| super::syntax::lean_name_owned(&mut rt.host, n);
    let mut objs = Vec::with_capacity(blocks.len());
    for block in blocks {
        let mut recs = Vec::with_capacity(block.len());
        for l in block {
            let (fvar, mvar) = { let st = rt.elab().m.st(); (st.fvar(l.fvar), st.mvar(l.mvar)) };
            let lctx = state::lean_lctx(rt, l.lctx)?;
            let insts = state::lean_insts(rt, l.lctx)?;
            let attrs = Obj::array_of(l.attrs.iter().map(|s| stx(rt, s)).collect::<Vec<_>>().into_iter());
            let parent = if l.parent_name.is_anon() { Obj::none() } else { Obj::some(name(rt, l.parent_name)) };
            let doc = match &l.doc { None => Obj::none(), Some(d) => Obj::some(stx(rt, d)) };
            recs.push(Obj::<lean::LeapNativeLetRec>::new(
                stx(rt, &l.ref_), lean_expr(&mut rt.host, fvar), attrs, name(rt, l.short), name(rt, l.decl_name), parent,
                lctx, insts, lean_expr(&mut rt.host, l.ty), lean_expr(&mut rt.host, l.val), lean_expr(&mut rt.host, mvar),
                stx(rt, &l.termination.ref_), Obj::<Nat>::small(l.termination.extra_params), stx(rt, &l.binders), doc,
            ));
        }
        objs.push(Obj::array_of(recs.into_iter()));
    }
    let blocks = Obj::array_of(objs.into_iter());
    lean_rt::calls::register_native_let_recs(rt, blocks.borrow(), t.tctx, t.tsref, t.m.ctx, t.m.sref, t.m.cctx, t.m.csref, Erased)
}



/// A native term elaborator `call` on `expected` in the caller's `TermElabM` (`t`), in its term state, under its
/// `Term.Context.mayPostpone`.
fn term_callback_of<C: Core>(rt: &mut Rt<H<C>>, expected: Ref<'_, Opt<lean::Expr>>, t: TermRefs<'_>,
    call: impl FnOnce(&mut Rt<H<C>>, Option<Expr>) -> R<crate::meta::R<Expr>>,
) -> R<Obj<IoResult<lean::Expr>>> {
    with_term_state(rt, t.tsref, |rt| term_callback_body(rt, expected, t, call))
}

fn term_callback_body<C: Core>(rt: &mut Rt<H<C>>, expected: Ref<'_, Opt<lean::Expr>>, t: TermRefs<'_>,
    call: impl FnOnce(&mut Rt<H<C>>, Option<Expr>) -> R<crate::meta::R<Expr>>,
) -> R<Obj<IoResult<lean::Expr>>> {
    let old = t.enter(rt)?;
    let expected = match expected.get() {
        None => None,
        Some(x) => Some(entered_try!(rt, old, to_expr(&mut rt.host, x.erase()))),
    };
    let may_postpone = t.tctx.may_postpone();
    let aux0 = entered_try!(rt, old, enter_aux_decls(rt, t.m.ctx));
    let auto = enter_auto_bound(rt, t.tctx);
    if auto.is_err() {
        std::rc::Rc::make_mut(&mut rt.elab().aux_rec_decls).truncate(aux0);
    }
    let outer_auto = entered_try!(rt, old, auto);
    let outer = std::mem::replace(&mut rt.elab().may_postpone, may_postpone);
    let trees0 = info_mark(rt);
    let errors0 = rt.elab().mvar_errors.mark();
    let realized0 = realization_marks(rt);
    let r = super::term_reader::with_caller(rt, t.tctx, t.m.cctx, |rt| with_error_recovery(rt, t.tctx, |rt| with_term_levels(rt, t.tsref, |rt|
        super::options::with_core_rt(rt, t.m.cctx, t.m.csref, |rt| call(rt, expected))))).and_then(|r| r);
    std::rc::Rc::make_mut(&mut rt.elab().aux_rec_decls).truncate(aux0);
    let r = r.and_then(|r| commit_command_aux(rt, t.m.cctx, t.m.csref).map(|c| r.and_then(|x| c.map(|()| x))));
    rt.elab().may_postpone = outer;
    rt.elab().auto_bound = outer_auto;
    let r = entered_try!(rt, old, r);
    let caller = leave(rt, old, r.as_ref().ok().copied().as_slice())?;
    hand_info_trees(rt, trees0, t.m)?;
    hand_realizations(rt, realized0, t.m.csref)?;
    hand_mvar_errors(rt, &errors0, t.tsref)?;
    match r {
        Ok(e) => Ok(Obj::<IoResult<lean::Expr>>::ok(lean_expr(&mut rt.host, e))),
        Err(e) => caller.ex_result(rt, e),
    }
}
fn postpone(b: u8) -> crate::elab::Postpone {
    match b {
        0 => crate::elab::Postpone::Yes,
        1 => crate::elab::Postpone::No,
        _ => crate::elab::Postpone::Partial,
    }
}
/// Run synthesis on the current term state's pending metavariables, including those registered in Lean, in the
/// caller's `TermElabM` (`t`).
fn synthesize_of<C: Core>(
    rt: &mut Rt<H<C>>, t: TermRefs<'_>, run: impl FnOnce(&mut Elab<C>) -> crate::meta::R<usize>,
) -> R<Obj<IoResult<Any>>> {
    let out = lean_rt::calls::take_pending(rt, t.tctx, t.tsref, t.m.ctx, t.m.sref, t.m.cctx, t.m.csref, Erased)?;
    let pending = match out.borrow().view() {
        lean::EstOutView::Error(e) => return Ok(Obj::<IoResult<Any>>::error(e.field0().to_owned())),
        lean::EstOutView::Ok(v) => v.field0(),
    };
    let old = t.enter(rt)?;
    let outer_ignore = enter_ignore_tc_failures(rt, t.tctx);
    let r = super::register_pending(rt, pending);
    drop(out);
    let trees0 = info_mark(rt);
    let r = r.and_then(|()| super::term_reader::with_caller(rt, t.tctx, t.m.cctx, |rt| with_error_recovery(rt, t.tctx, |rt|
        super::options::with_core(rt, t.m.cctx, t.m.csref, run)))).and_then(|r| r);
    let r = r.and_then(|r| commit_command_aux(rt, t.m.cctx, t.m.csref).map(|k| r.and_then(|x| k.map(|()| x))));
    rt.elab().ignore_tc_failures = outer_ignore;
    let r = entered_try!(rt, old, r);
    let caller = leave(rt, old, &[])?;
    hand_info_trees(rt, trees0, t.m)?;
    match r {
        Ok(value) => Ok(Obj::<IoResult<Any>>::ok(Obj::scalar(value))),
        Err(e) => caller.ex_result(rt, e),
    }
}

/// A `TermElabM` read of the term state's error registries: `f` in the caller's `TermElabM` (`t`), under its term
/// reader and Core context.
fn term_registry_of<C: Core>(
    rt: &mut Rt<H<C>>, t: TermRefs<'_>, f: impl FnOnce(&mut Rt<H<C>>) -> R<crate::meta::R<bool>>,
) -> R<Obj<IoResult<Any>>> {
    let old = t.enter(rt)?;
    let r = super::term_reader::with_caller(rt, t.tctx, t.m.cctx, |rt|
        super::options::with_core_rt(rt, t.m.cctx, t.m.csref, f)).and_then(|r| r);
    let r = entered_try!(rt, old, r);
    let caller = leave(rt, old, &[])?;
    match r {
        Ok(logged) => Ok(Obj::<IoResult<Any>>::ok(Obj::scalar(usize::from(logged)))),
        Err(e) => caller.ex_result(rt, e),
    }
}

/// A registration of Lean code (`registerMVarErrorInfo`, `registerMVarArgName`, `registerLevelMVarErrorInfo`, each
/// variant of which passes the term state `ts_ref`) in that term state's registries.
fn register_in<C: Core>(rt: &mut Rt<H<C>>, ts_ref: Ref<'_>, make: impl FnOnce(&mut Rt<H<C>>) -> R<super::LeanRegistration>) -> R<Obj<IoResult<Any>>> {
    let ts_ref = ts_ref.as_st_ref::<lean::TermState>().map_err(Trap)?;
    with_term_state(rt, ts_ref, |rt| {
        let registration = make(rt)?;
        rt.elab().push_lean_registration(registration);
        Ok(Obj::<IoResult<Any>>::ok(Obj::scalar(0)))
    })
}

/// `Term.logUnassignedUsingErrorInfos pendingMVarIds extraMsg?` in the caller's `TermElabM` (`t`).
fn log_unassigned_using_error_infos_of<C: Core>(rt: &mut Rt<H<C>>, pending: Ref<'_, Array<lean::Name>>, extra: Ref<'_, Opt<lean::MessageData>>, t: TermRefs<'_>) -> R<Obj<IoResult<Any>>> {
    term_registry_of(rt, t, |rt| {
        let pending = pending.iter().map(|n| super::registry::mvar_of(rt, n, false)).collect::<R<Vec<_>>>()?;
        let extra = match extra.get() {
            None => None,
            Some(m) => Some(super::registry::lean_message(rt, m)?),
        };
        Ok(rt.elab().log_unassigned_using_error_infos(&pending, extra))
    })
}

/// `Term.logUnassignedLevelMVarsUsingErrorInfos pendingLevelMVarIds` in the caller's `TermElabM` (`t`).
fn log_unassigned_levels_of<C: Core>(rt: &mut Rt<H<C>>, pending: Ref<'_, Array<lean::Name>>, t: TermRefs<'_>) -> R<Obj<IoResult<Any>>> {
    term_registry_of(rt, t, |rt| {
        let pending = pending.iter().map(|n| super::registry::mvar_of(rt, n, true)).collect::<R<Vec<_>>>()?;
        Ok(rt.elab().log_unassigned_levels(&pending))
    })
}

/// `mkLambdaFVars`/`mkForallFVars` of `xs` over `e` with the flags `o` in the caller's `MetaM` (`m`): the engine's
/// `mkBinding`.
fn binding_of<C: Core>(rt: &mut Rt<H<C>>, xs: Ref<'_, Array<lean::Expr>>, e: Obj<lean::Expr>, o: crate::meta::binding::BindingOpts, m: MetaRefs<'_>) -> R<Obj<IoResult<lean::Expr>>> {
    use crate::meta::binding::Bound;
    if xs.is_empty() {
        return Ok(Obj::<IoResult<lean::Expr>>::ok(e));
    }
    let old = enter_independent(rt, m)?;
    let mut bound = Vec::with_capacity(xs.len());
    for x in xs.iter() {
        let x = entered_try!(rt, old, to_expr_here(rt, x));
        bound.push(match rt.elab().m.st_ref().get(x) {
            E::FVar(i) => Bound::FVar(i),
            E::MVar(m) => Bound::MVar(m),
            _ => return abort(rt, old, lean_rt::interp::Trap("mkBinding of a term that is neither a free variable nor a metavariable".into())),
        });
    }
    let body = entered_try!(rt, old, to_expr_here(rt, e.borrow()));
    // Lean's `mkFreshBinderName` for each bound metavariable without a user name, from the last to the first.
    let anonymous = bound.iter().filter(|x| matches!(x, Bound::MVar(m) if rt.elab().m.mdecl(*m).user_name == crate::name::Name::ANON)).count();
    let mut fresh = Vec::with_capacity(anonymous);
    for _ in 0..anonymous {
        let name = m.csref.take_with(rt, |rt, st| {
            let out = lean_rt::calls::fresh_binder_name(rt, m.cctx.to_owned(), st)?;
            Ok((out.borrow().snd().to_owned(), out.borrow().fst().to_owned()))
        });
        let name = entered_try!(rt, old, name);
        fresh.push(super::syntax::native_name_ref(&mut rt.host, name.borrow()));
    }
    let before = rt.elab().m.num_mvars();
    let r = rt.elab().m.mk_binding_vars(&bound, body, o, &fresh);
    let after = rt.elab().m.num_mvars();
    if after > before {
        // The engine's new metavariables take the names the Core state's generator gives next.
        let core = m.csref.get_owned();
        let ngen = core.borrow().ngen();
        let first = entered_try!(rt, old, ngen.idx().small().map_or_else(|| trap("name generator index out of range"), Ok));
        for i in before..after {
            let name = Obj::<lean::Name>::num(ngen.name_prefix().to_owned(), Obj::<Nat>::small(first + i - before));
            rt.host.hs.binding_mvar_name(i as u32, name);
        }
        drop(core);
        entered_try!(rt, old, advance_ngen(rt, m.csref, (after - before) as u64));
    }
    let caller = leave(rt, old, r.as_ref().ok().copied().as_slice())?;
    match r {
        Ok(e) => Ok(Obj::<IoResult<lean::Expr>>::ok(terms::lean_term(rt, e)?)),
        Err(e) => caller.ex_result(rt, e),
    }
}
fn binder_info(b: u8) -> crate::expr::BI {
    match b {
        0 => crate::expr::BI::Default,
        1 => crate::expr::BI::Implicit,
        2 => crate::expr::BI::StrictImplicit,
        _ => crate::expr::BI::Inst,
    }
}

/// `Match.getEquationsForImpl matchDeclName` in the caller's `MetaM` (`m`): the native elaborator's equations and
/// splitter of the matcher, realized on demand as Lean's, as Lean's `MatchEqns`.
fn get_match_equations_of<C: Core>(rt: &mut Rt<H<C>>, name: Ref<'_, lean::Name>, m: MetaRefs<'_>) -> R<Obj<IoResult<lean::MetaMatchMatchEqns>>> {
    let old = enter_independent(rt, m)?;
    let n = super::syntax::native_name_ref(&mut rt.host, name);
    // `match_eqns` is the `realizeConst` keyed on the splitter.
    let r = entered_try!(rt, old, super::reserved::realize(rt, m.cctx, m.csref, |e| e.match_eqns(n)));
    let caller = leave(rt, old, &[])?;
    let eqns = match r {
        Ok(x) => x,
        Err(e) => return caller.ex_result(rt, e),
    };
    let info = super::records::matcher_info(rt, &eqns.splitter_info)?;
    let names = Obj::array_of(eqns.eqn_names.iter().map(|&x| super::syntax::lean_name_owned(&mut rt.host, x)).collect::<Vec<_>>().into_iter());
    let splitter = super::syntax::lean_name_owned(&mut rt.host, eqns.splitter);
    Ok(Obj::<IoResult<lean::MetaMatchMatchEqns>>::ok(lean_rt::calls::match_eqns_of(rt, names, splitter, info)?))
}

/// The head `mkAppM` (a constant's name) or `mkAppM'` (a term) applies.
enum AppHead<'a> {
    Const(Ref<'a, lean::Name>),
    Term(Ref<'a, lean::Expr>),
}

/// `mkAppM` and `mkAppM'` of `head` to `lean_xs` in the caller's `MetaM` (`m`): the engine's application builder
/// (`Elab::mk_app_m_built`), in the environment of Lean code's Core state. The application is Lean code's own objects
/// where unification left an argument (or `mkAppM'`'s head) as it was, as Lean's `mkAppN f args` keeps them.
fn mk_app_m_of<C: Core>(rt: &mut Rt<H<C>>, head: AppHead<'_>, lean_xs: Ref<'_, Array<lean::Expr>>, m: MetaRefs<'_>) -> R<Obj<IoResult<lean::Expr>>> {
    let old = m.enter(rt)?;
    let mut xs: Vec<Expr> = Vec::with_capacity(lean_xs.len());
    for x in lean_xs.iter() {
        xs.push(entered_try!(rt, old, to_expr_here(rt, x)));
    }
    let native_head = match head {
        AppHead::Const(n) => Err(super::syntax::native_name_ref(&mut rt.host, n)),
        AppHead::Term(f) => Ok(entered_try!(rt, old, to_expr_here(rt, f))),
    };
    let env = state_env(m.csref);
    let fresh0 = rt.elab().app_builder_fresh;
    let r = super::overlay::with_synth(rt, env, |rt| {
        let e = rt.elab();
        Ok(match native_head {
            Err(c) => e.mk_app_m_built(c, &xs),
            Ok(f) => e.mk_app_m_term_built(f, &xs),
        })
    });
    let r = entered_try!(rt, old, r);
    let drawn = rt.elab().app_builder_fresh - fresh0;
    entered_try!(rt, old, advance_ngen(rt, m.csref, drawn));
    use crate::elab::app_builder::Outcome;
    let built = match r {
        Ok(Outcome::Application(b)) => b,
        Ok(Outcome::Mismatch(f, x, mut ctx)) => {
            // Outer variables are read-only at a new depth. Extend the caller's persistent
            // context with the builder's private bindings only for the throwing action.
            ctx.variables.exprs.retain(|(_, d, _, _)| d.depth >= ctx.variables.depth);
            ctx.variables.levels.retain(|(_, depth, _)| *depth >= ctx.variables.depth);
            // Normal write-back numbers the private variables without exporting them.
            let caller = leave(rt, old, &[])?;
            let base = m.sref.with_value(rt, |st| st.mctx().to_owned());
            let local = state::extend_captured_context(rt, base, &ctx.variables)?;
            let msg = crate::meta::Msg::Throw { lean: crate::meta::LeanThrow::AppTypeMismatch, args: vec![f, x] };
            return caller.throw(rt, &msg, m.ctx.to_owned(), local, None);
        }
        Err(e) => return old.leave_error(rt, e),
    };
    let app = rt.elab().m.st().apps(built.head, &built.args);
    leave(rt, old, &[app])?;
    let lean_head = match (head, native_head) {
        (AppHead::Term(f), Ok(x)) if x == built.head => f.to_owned(),
        _ => lean_expr(&mut rt.host, built.head),
    };
    let args = Obj::array_of(built.args.iter().zip(&built.from).map(|(&x, &from)| match from.and_then(|k| Some(k).zip(lean_xs.get(k))) {
        Some((k, o)) if xs[k] == x => o.to_owned(),
        _ => lean_expr(&mut rt.host, x),
    }));
    Ok(Obj::<IoResult<lean::Expr>>::ok(mk_app_n_of(rt, lean_head, args.borrow())?))
}



/// `setComputedFields computedFields` in the caller's `MetaM` (`m`): the native port (`Elab::lean_computed_fields`)
/// in the environment of Lean code's Core state, whose constants Lean code's environment has from then on, as Lean's
/// `addDecl`s put them there.
fn set_computed_fields_of<C: Core>(rt: &mut Rt<H<C>>, computed: Ref<'_, Array<Prod<lean::Name, Array<lean::Name>>>>, m: MetaRefs<'_>) -> R<Obj<IoResult<Any>>> {
    if !(rt.host.command && rt.host.realizing.is_empty()) {
        return meta_result(rt, "setComputedFields from Lean code outside a command elaborator");
    }
    let old = enter_elaborator(rt, m)?;
    if let Err(e) = entered_try!(rt, old, commit_command_aux(rt, m.cctx, m.csref)) {
        return old.leave_error(rt, e);
    }
    let env = state_env(m.csref);
    let mut blocks = Vec::new();
    let mut inlines = rustc_hash::FxHashMap::default();
    for pair in computed.iter() {
        let ind = super::syntax::native_name_ref(&mut rt.host, pair.fst());
        let mut fields = Vec::with_capacity(pair.snd().len());
        for name in pair.snd().iter() {
            let field = super::syntax::native_name_ref(&mut rt.host, name);
            // The fields' definitions can already have attributes in this Lean command's environment.
            let caller_env = m.csref.get_owned().borrow().env().to_owned();
            let inline = entered_try!(rt, old, lean_rt::calls::get_inline_attribute(rt, caller_env, name.to_owned()));
            if let Some(kind) = inline.borrow().get() {
                inlines.insert(field, kind.obj_tag() as u8);
            }
            fields.push(field);
        }
        blocks.push((ind, fields));
    }
    let before = rt.elab().effects.consts.len();
    let r = entered_try!(rt, old, for_core_state(rt, m.csref, |rt| super::overlay::with(rt, env, |rt| Ok(rt.elab().lean_computed_fields(&blocks, &inlines)))).and_then(|r| r));
    let names: Vec<crate::name::Name> = rt.elab().effects.consts[before..].iter().map(|c| c.name).collect();
    super::env::added_constants(rt, &names, m.csref)?;
    if let Err(e) = r {
        return old.leave_error(rt, e);
    }
    leave(rt, old, &[])?;
    Ok(Obj::<IoResult<Any>>::ok(Obj::scalar(0)))
}

/// `mkAuxTheorem type value zetaDelta kind? cache` in the caller's `MetaM` (`m`): the elaborator's auxiliary lemma of
/// the closure of `value : type`, named, made private or public and taken from the module's cache as the native
/// tactics' are, applied to what it closes over.
fn mk_aux_theorem_of<C: Core>(rt: &mut Rt<H<C>>, ty: Ref<'_, lean::Expr>, value: Ref<'_, lean::Expr>, zeta: bool, kind: Ref<'_, Opt<lean::Name>>, cache: bool, m: MetaRefs<'_>) -> R<Obj<IoResult<lean::Expr>>> {
    let old = enter_independent(rt, m)?;
    let ty = entered_try!(rt, old, to_expr_here(rt, ty));
    let value = entered_try!(rt, old, to_expr_here(rt, value));
    let kind = match kind.get() {
        None => "_proof".to_string(),
        Some(k) => {
            let n = super::syntax::native_name_ref(&mut rt.host, k);
            rt.elab().m.st_ref().names.display(n).to_string()
        }
    };
    entered_try!(rt, old, decl_ngen_from_core(&mut rt.host, m.csref));
    let exporting = m.csref.with_value(rt, |st| super::env::Env::lean(st.env()).exporting());
    // Marked in the caller's environment, after what it went back from left (`for_core_state`).
    // Enter the caller's message log so `warn_if_uses_sorry` sees errors logged in `m.csref`.
    let saved_msgs = super::messages::enter(rt, super::messages::Caller::Core(m.csref.to_owned()));
    let aux_res = for_core_state(rt, m.csref, |rt| {
        let e = rt.elab();
        let before = e.aux_decls.len();
        // The caller's flag, which `mkAuxLemma` reads (`isExporting`) for its cache key and the lemma's visibility; its
        // one constant lookup, `hasUnsafe`, runs with exporting off (`mk_aux_lemma_kind`).
        let exporting = e.replace_exporting(exporting);
        let base = e.aux_name_base;
        let r = e.mk_aux_theorem_kind(ty, value, zeta, &kind, base, cache);
        e.set_exporting(exporting);
        (r, before)
    });
    let leave_msgs = super::messages::leave(rt, saved_msgs);
    let (r, before) = entered_try!(rt, old, leave_msgs.and(aux_res));
    let names: Vec<crate::name::Name> = rt.elab().aux_decls[before..].iter().map(|d| d.name).collect();
    decl_ngen_to_core(rt, m.csref)?;
    super::env::added_constants(rt, &names, m.csref)?;
    let r = match r {
        Ok(r) => r,
        Err(e) => return old.leave_error(rt, e),
    };
    leave(rt, old, &[r])?;
    Ok(Obj::<IoResult<lean::Expr>>::ok(lean_expr(&mut rt.host, r)))
}

/// `Match.Extension.getMatcherInfo? env declName`: Lean's, and for a matcher the native elaborator made in a
/// declaration replay, whose extension states do not take the module's records (`log_record`), the native one: Lean
/// code sees it, as Lean's matcher creation adds it at once.
fn matcher_info_of<C: Core>(rt: &mut Rt<H<C>>, env: Obj<Any>, name: Obj<lean::Name>) -> R<Obj<Opt<lean::MatcherInfo>>> {
    let r: Obj<Opt<lean::MatcherInfo>> = rt.fallback_fn((env, name.clone()))?;
    if !r.borrow().is_scalar() || super::file_build() {
        return Ok(r);
    }
    let n = super::syntax::native_name_ref(&mut rt.host, name.borrow());
    let Some(mi) = rt.elab().m.info().matchers.get(&n).map(|m| m.to_owned()) else { return Ok(r) };
    Ok(Obj::some(super::records::matcher_info(rt, &mi)?))
}

lean_rt::prim! {
    /// Lean's match-equation query also sees equations realized by the native matcher compiler.
    fn is_match_eqn_theorem[C: Core](rt: H<C>) for lean_rt::overrides::MatchIsMatchEqnTheorem => (env, name) -> bool {
        let n = super::syntax::native_name_ref(&mut rt.host, name.borrow());
        if rt.elab().is_match_eqn_theorem(n) {
            return Ok(true);
        }
        rt.fallback_fn((env, name))
    }
}

/// Cached `getReducibilityStatusCore (env) (name)` in `rt.host.reducibility`, avoiding interpreter dispatch on hit.
pub(super) fn reducibility_status_cached<C: Core>(rt: &mut Rt<H<C>>, env: Ref<'_>, name: Ref<'_, lean::Name>) -> R<u8> {
    reducibility_at(rt, env);
    if let Some(&value) = rt.host.reducibility.values.get(&lean_rt::name::NameRef(name)) {
        return Ok(value as u8);
    }
    lean_rt::calls::get_reducibility_status_core(rt, env.to_owned(), name.to_owned())
}

/// Cached `getProjectionFnInfo? (env) (name)` (isSome check) in `rt.host.reducibility`, avoiding dispatch on hit.
pub(super) fn is_projection_fn_cached<C: Core>(rt: &mut Rt<H<C>>, env: Ref<'_>, name: Ref<'_, lean::Name>) -> R<bool> {
    reducibility_at(rt, env);
    if let Some(value) = rt.host.reducibility.projections.get(&lean_rt::name::NameRef(name)) {
        return Ok(value.borrow().get().is_some());
    }
    Ok(lean_rt::calls::get_projection_fn_info(rt, env.to_owned(), name.to_owned())?.borrow().get().is_some())
}

lean_rt::prim! {
    /// Memoize `getReducibilityStatusCore (env) (declName)` in the caller's environment.
    fn reducibility_status[C: Core](rt: H<C>) for lean_rt::overrides::GetReducibilityStatusCore => (env, name) -> u8 {
        reducibility_at(rt, env.borrow());
        if let Some(&value) = rt.host.reducibility.values.get(&lean_rt::name::NameRef(name.borrow())) {
            return Ok(value as u8);
        }
        let value: u8 = rt.fallback_fn((env.clone(), name.clone()))?;
        reducibility_at(rt, env.borrow());
        rt.host.reducibility.values.insert(lean_rt::name::NameKey::from_owned(name), value as u64);
        Ok(value)
    }
}

/// Lean's default transparency hierarchy, without rebuilding its monadic branches for each query.
/// `canUnfoldDefault cfg info` in the caller's `CoreM`: whether `cfg`'s transparency unfolds the constant.
fn can_unfold_default_of<C: Core>(rt: &mut Rt<H<C>>, cfg: Ref<'_, lean::MetaConfig>, info: Ref<'_, lean::ConstantInfo>, csref: Ref<'_, lean_rt::view::StRef<lean::CoreState>>) -> R<Obj<IoResult<Any>>> {
    let unfolds = |b: bool| Ok(Obj::<IoResult<Any>>::ok(Obj::scalar(b as usize)));
    let mode = cfg.transparency();
    if mode == 0 { return unfolds(true); }
    if mode == 4 { return unfolds(false); }
    // `ConstantInfo`'s value's `ConstantVal`'s name.
    let name = info.erase().field(0).field(0).field(0).downcast::<lean::Name>().map_err(Trap)?;
    let env = csref.get_owned().borrow().env().to_owned();
    let status = reducibility_status_cached(rt, env.borrow(), name)?;
    unfolds(match mode {
        1 => status != 2,
        2 => status == 0,
        3 => status == 0 || status == 4,
        5 => status == 0 || status == 4 || status == 3,
        _ => return trap("transparency mode"),
    })
}

/// Projection metadata for a supplied environment at its current extension-state stamp, including negative queries.
fn projection_info_of<C: Core>(rt: &mut Rt<H<C>>, env: Obj<Any>, name: Obj<lean::Name>) -> R<Obj<Opt<Any>>> {
    reducibility_at(rt, env.borrow());
    if let Some(value) = rt.host.reducibility.projections.get(&lean_rt::name::NameRef(name.borrow())) {
        return Ok(value.clone());
    }
    let value: Obj<Opt<Any>> = rt.fallback_fn((env.clone(), name.clone()))?;
    reducibility_at(rt, env.borrow());
    rt.host.reducibility.projections.insert(lean_rt::name::NameKey::from_owned(name), value.clone());
    Ok(value)
}

lean_rt::prim! {
    /// `Expr.abstract (e : @&) (xs : @&)`.
    pub(super) fn abstract_[C: Core](rt: H<C>) for lean_rt::overrides::ExprAbstract => (e, xs) -> Obj<lean::Expr> {
        abstract_go(rt, e, xs.as_slice())
    }
}

lean_rt::prim! {
    /// `Expr.abstractRange (e : @&) (n : @&) (xs : @&)`.
    pub(super) fn abstract_range[C: Core](rt: H<C>) for lean_rt::overrides::ExprAbstractRange => (e, n, xs) -> Obj<lean::Expr> {
        let xs = xs.as_slice();
        abstract_go(rt, e, &xs[..n.small().map_or(xs.len(), |k| k.min(xs.len()))])
    }
}

lean_rt::prim! {
    /// `Expr.data`.
    pub(super) fn e_data[C: Core](rt: H<C>) for lean_rt::overrides::ExprData => (e) -> u64 {
        handles::expr_data(rt, e.erase())
    }
}

lean_rt::prim! {
    /// `Expr.dbgToString (e : @&)`.
    pub(super) fn dbg_to_string[C: Core](rt: H<C>) for lean_rt::overrides::ExprDbgToString => (e) -> Obj<lean_rt::view::Str> {
        terms::debug::to_string(rt, e)
    }
}

lean_rt::prim! {
    /// `Expr.equal`.
    pub(super) fn equal[C: Core](rt: H<C>) for lean_rt::overrides::ExprEqual => (x, y) -> bool {
        terms::expr_eq(rt, x, y, true)
    }
}

lean_rt::prim! {
    /// `Expr.eqv`.
    pub(super) fn eqv[C: Core](rt: H<C>) for lean_rt::overrides::ExprEqv => (x, y) -> bool {
        terms::expr_eq(rt, x, y, false)
    }
}

lean_rt::prim! {
    /// `Expr.eqvBudgeted`.
    pub(super) fn eqv_budgeted[C: Core](rt: H<C>) for lean_rt::overrides::ExprEqvBudgeted => (x, y, budget, _w) -> u8 {
        terms::eq_budgeted(rt, x, y, false, budget)
    }
}

lean_rt::prim! {
    /// `Expr.equalBudgeted`.
    pub(super) fn equal_budgeted[C: Core](rt: H<C>) for lean_rt::overrides::ExprEqualBudgeted => (x, y, budget, _w) -> u8 {
        terms::eq_budgeted(rt, x, y, true, budget)
    }
}

lean_rt::prim! {
    /// `Expr.findExtImpl? (p : @&) (e : @&)`.
    pub(super) fn find_ext[C: Core](rt: H<C>) for lean_rt::overrides::ExprFindExtImpl => (p, e) -> Obj<Opt<lean::Expr>> {
        find_of(rt, p, e, true)
    }
}

lean_rt::prim! {
    /// `Expr.findImpl? (p : @&) (e : @&)`.
    pub(super) fn find[C: Core](rt: H<C>) for lean_rt::overrides::ExprFindImpl => (p, e) -> Obj<Opt<lean::Expr>> {
        find_of(rt, p, e, false)
    }
}

lean_rt::prim! {
    /// `Expr.hasLooseBVar`.
    pub(super) fn has_loose_bvar[C: Core](rt: H<C>) for lean_rt::overrides::ExprHasLooseBVar => (e, i) -> bool {
        has_loose_bvar_of(rt, e, i)
    }
}

lean_rt::prim! {
    /// `Expr.instantiate (e : @&) (subst : @&)`.
    pub(super) fn instantiate[C: Core](rt: H<C>) for lean_rt::overrides::ExprInstantiate => (e, subst) -> Obj<lean::Expr> {
        inst_go(rt, e, subst.as_slice(), false)
    }
}

lean_rt::prim! {
    /// `Expr.instantiate1 (e : @&) (subst : @&)`.
    pub(super) fn instantiate1[C: Core](rt: H<C>) for lean_rt::overrides::ExprInstantiate1 => (e, subst) -> Obj<lean::Expr> {
        inst_go(rt, e, &[subst], false)
    }
}

lean_rt::prim! {
    /// `Expr.instantiateRange (e : @&) (beginIdx endIdx : @&) (subst : @&)`.
    pub(super) fn instantiate_range[C: Core](rt: H<C>) for lean_rt::overrides::ExprInstantiateRange => (e, begin, end, subst) -> Obj<lean::Expr> {
        inst_range(rt, e, begin, end, subst, false)
    }
}

lean_rt::prim! {
    /// `Expr.instantiateRev (e : @&) (subst : @&)`.
    pub(super) fn instantiate_rev[C: Core](rt: H<C>) for lean_rt::overrides::ExprInstantiateRev => (e, subst) -> Obj<lean::Expr> {
        inst_go(rt, e, subst.as_slice(), true)
    }
}

lean_rt::prim! {
    /// `Expr.instantiateRevRange (e : @&) (beginIdx endIdx : @&) (subst : @&)`.
    pub(super) fn instantiate_rev_range[C: Core](rt: H<C>) for lean_rt::overrides::ExprInstantiateRevRange => (e, begin, end, subst) -> Obj<lean::Expr> {
        inst_range(rt, e, begin, end, subst, true)
    }
}

lean_rt::prim! {
    /// `Expr.liftLooseBVars (e : @&) (s d : @&)`.
    pub(super) fn lift_loose[C: Core](rt: H<C>) for lean_rt::overrides::ExprLiftLooseBVars => (e, s, d) -> Obj<lean::Expr> {
        lift_loose_of(rt, e, s, d)
    }
}

lean_rt::prim! {
    /// `Expr.lowerLooseBVars (e : @&) (s d : @&)`.
    pub(super) fn lower_loose[C: Core](rt: H<C>) for lean_rt::overrides::ExprLowerLooseBVars => (e, s, d) -> Obj<lean::Expr> {
        lower_loose_of(rt, e, s, d)
    }
}

lean_rt::prim! {
    /// `Expr.lt`.
    pub(super) fn expr_lt[C: Core](rt: H<C>) for lean_rt::overrides::ExprLt => (x, y) -> bool {
        terms::lt(rt, x, y, false)
    }
}

lean_rt::prim! {
    /// `Expr.mkAppData (fData) (aData)`.
    pub(super) fn mk_app_data[C: Core](rt: H<C>) for lean_rt::overrides::ExprMkAppData => (f, x) -> u64 {
        Ok(lean_rt::prog::expr_app_data(f, x))
    }
}

lean_rt::prim! {
    /// `Expr.mkData (h) (looseBVarRange) (approxDepth) (hasFVar hasExprMVar hasLevelMVar hasLevelParam)`.
    pub(super) fn mk_data[C: Core](rt: H<C>) for lean_rt::overrides::ExprMkData => (h, range, depth, fvar, mvar, lmvar, param) -> u64 {
        let Some(range) = range.borrow().small().filter(|&r| r <= MAX_BVAR_RANGE as usize) else {
            return trap("too many bound variables");
        };
        let depth = (depth as u64).min(255);
        Ok((h as u32 as u64) + (depth << 32) + ((fvar as u64) << 40) + ((mvar as u64) << 41) + ((lmvar as u64) << 42) + ((param as u64) << 43) + ((range as u64) << 44))
    }
}

lean_rt::prim! {
    /// `Expr.quickLt`.
    pub(super) fn expr_quick_lt[C: Core](rt: H<C>) for lean_rt::overrides::ExprQuickLt => (x, y) -> bool {
        terms::lt(rt, x, y, true)
    }
}

lean_rt::prim! {
    /// `Expr.replaceImpl (f? : @&) (e : @&)`.
    pub(super) fn replace[C: Core](rt: H<C>) for lean_rt::overrides::ExprReplaceImpl => (p, e) -> Obj<lean::Expr> {
        replace_of(rt, p, e)
    }
}

lean_rt::prim! {
    /// `Level.beq`.
    pub(super) fn level_beq[C: Core](rt: H<C>) for lean_rt::overrides::LevelBeq => (x, y) -> bool {
        terms::level_eq(rt, x, y)
    }
}

lean_rt::prim! {
    /// `Level.mkData (h) (depth) (hasMVar hasParam)`.
    pub(super) fn level_mk_data[C: Core](rt: H<C>) for lean_rt::overrides::LevelMkData => (h, depth, mvar, param) -> u64 {
        let Some(depth) = depth.borrow().small().filter(|&d| d < 1 << 24) else {
            return trap("universe level depth is too big");
        };
        Ok((h as u32 as u64) + ((mvar as u64) << 32) + ((param as u64) << 33) + ((depth as u64) << 40))
    }
}

lean_rt::prim! {
    /// `inferType (e)` in `MetaM`.
    pub(super) fn infer_type[C: Core](rt: H<C>) for lean_rt::overrides::MetaInferType => (e, ctx, sref, cctx, csref, w) -> Obj<IoResult<lean::Expr>> {
        let m = MetaRefs::of(&ctx, &sref, &cctx, &csref);
        let Some(view) = native_infer_view(rt, e.borrow(), m)? else {
            return rt.fallback_fn((e, ctx, sref, cctx, csref, w));
        };
        infer_type_of(rt, e.borrow(), view, m)
    }
}

lean_rt::prim! {
    /// `isExprDefEqAux (t s)` in `MetaM`.
    pub(super) fn is_def_eq[C: Core](rt: H<C>) for lean_rt::overrides::MetaIsExprDefEqAux => (t, s, ctx, sref, cctx, csref, w) -> Obj<IoResult<Any>> {
        let m = MetaRefs::of(&ctx, &sref, &cctx, &csref);
        // Proof irrelevance queries both types through inferType.
        if !m.native(rt) || approx_depth(rt, t.borrow())? == u8::MAX || approx_depth(rt, s.borrow())? == u8::MAX {
            return rt.fallback_fn((t, s, ctx, sref, cctx, csref, w));
        }
        is_def_eq_of(rt, t.borrow(), s.borrow(), m)
    }
}

lean_rt::prim! {
    /// `isLevelDefEqAux (u v)` in `MetaM`.
    pub(super) fn is_level_def_eq[C: Core](rt: H<C>) for lean_rt::overrides::MetaIsLevelDefEqAux => (u, v, ctx, sref, cctx, csref, w) -> Obj<IoResult<Any>> {
        if !MetaRefs::of(&ctx, &sref, &cctx, &csref).native(rt) {
            return rt.fallback_fn((u, v, ctx, sref, cctx, csref, w));
        }
        is_level_def_eq_of(rt, u.borrow(), v.borrow(), MetaRefs::of(&ctx, &sref, &cctx, &csref))
    }
}

lean_rt::prim! {
    /// `synthPending (mvarId)` in `MetaM`.
    pub(super) fn synth_pending[C: Core](rt: H<C>) for lean_rt::overrides::MetaSynthPending => (mvar, ctx, sref, cctx, csref, w) -> Obj<IoResult<Any>> {
        if !MetaRefs::of(&ctx, &sref, &cctx, &csref).native(rt) {
            return rt.fallback_fn((mvar, ctx, sref, cctx, csref, w));
        }
        synth_pending_of(rt, mvar.borrow(), MetaRefs::of(&ctx, &sref, &cctx, &csref))
    }
}

lean_rt::prim! {
    /// `whnf (e)` in `MetaM`.
    pub(super) fn whnf[C: Core](rt: H<C>) for lean_rt::overrides::MetaWhnf => (e, ctx, sref, cctx, csref, w) -> Obj<IoResult<lean::Expr>> {
        let m = MetaRefs::of(&ctx, &sref, &cctx, &csref);
        match whnf_of(rt, e, m, m.ctx.keyed_config().config().transparency())? {
            Ok(value) => Ok(value),
            Err(e) => rt.fallback_fn((e, ctx, sref, cctx, csref, w)),
        }
    }
}

lean_rt::prim! {
    /// `instantiateExprMVarsImp (mctx) (e)`.
    pub(super) fn instantiate_mvars[C: Core](rt: H<C>) for lean_rt::overrides::InstantiateExprMVarsImp => (mctx, e) -> Obj<Prod<lean::MetavarContext, lean::Expr>> {
        let (mctx, e) = instantiate_mvars_of(rt, mctx.borrow(), e.borrow())?;
        Ok(Obj::pair(mctx, e))
    }
}

/// `instantiateMVarsCore` runs one `instantiateExprMVars` in a fresh state and discards
/// the empty expression cache. Return the updated context with the expression directly.
fn instantiate_core<C: Core>(rt: &mut Rt<H<C>>, mctx: Obj<lean::MetavarContext>, e: Obj<lean::Expr>) -> R<Obj<Prod<lean::Expr, lean::MetavarContext>>> {
    let (mctx, e) = instantiate_mvars_of(rt, mctx.borrow(), e.borrow())?;
    Ok(Obj::pair(e, mctx))
}

lean_rt::prim! {
    fn instantiate_core_prim[C: Core](rt: H<C>) for lean_rt::overrides::InstantiateMVarsCore => (mctx, e) -> Obj<Prod<lean::Expr, lean::MetavarContext>> {
        instantiate_core(rt, mctx, e)
    }
}

lean_rt::prim! {
    fn instantiate_core_st[C: Core](rt: H<C>) for lean_rt::overrides::InstantiateMVarsCoreST => (mctx, e, sigma, world) -> Obj<Prod<lean::Expr, lean::MetavarContext>> {
        instantiate_core(rt, mctx, e)
    }
}

lean_rt::prim! {
    /// `instantiateLevelMVarsImp (mctx) (l)`.
    pub(super) fn instantiate_lmvars[C: Core](rt: H<C>) for lean_rt::overrides::InstantiateLevelMVarsImp => (mctx, l) -> Obj<Prod<lean::MetavarContext, lean::Level>> {
        instantiate_lmvars_of(rt, mctx.borrow(), l.borrow())
    }
}

lean_rt::prim! {
    /// `Leap.termStateRoot (r : @&)`.
    fn term_state_root[C: Core](rt: H<C>) for lean_rt::overrides::LeapTermStateRoot => (r, _w) -> Obj<Any> {
        term_state_root_of(rt, r)
    }
}

lean_rt::prim! {
    /// `Match.Extension.getMatcherInfo? (env) (declName)`.
    fn matcher_info[C: Core](rt: H<C>) for lean_rt::overrides::MatchGetMatcherInfo => (env, name) -> Obj<Opt<lean::MatcherInfo>> {
        matcher_info_of(rt, env, name)
    }
}

lean_rt::prim! {
    /// `Environment.getProjectionFnInfo? (env) (projName)`.
    fn projection_info[C: Core](rt: H<C>) for lean_rt::overrides::EnvironmentGetProjectionFnInfo => (env, name) -> Obj<Opt<Any>> {
        projection_info_of(rt, env, name)
    }
}

lean_rt::prim! {
    /// `Core.checkSystem (moduleName)` in `CoreM`.
    fn check_system_prim[C: Core](rt: H<C>) for lean_rt::overrides::CoreCheckSystem => (module, cctx, csref, _w) -> Obj<IoResult<Any>> {
        Ok(check_system_of(rt, Ok(module.borrow()), cctx, csref)?.unwrap_or_else(|| Obj::<IoResult<Any>>::ok(Obj::scalar(0))))
    }
}

lean_rt::prim! {
    /// `whnfD (e)` in `MetaM`.
    fn whnf_d[C: Core](rt: H<C>) for lean_rt::overrides::MetaWhnfD => (e, ctx, sref, cctx, csref, w) -> Obj<IoResult<lean::Expr>> {
        let m = MetaRefs { ctx, sref, cctx, csref };
        match whnf_of(rt, e, m, 1)? {
            Ok(value) => Ok(value),
            Err(e) => rt.fallback_fn((e, ctx, sref, cctx, csref, w)),
        }
    }
}

lean_rt::prim! {
    /// `whnfR (e)` in `MetaM`.
    fn whnf_r[C: Core](rt: H<C>) for lean_rt::overrides::MetaWhnfR => (e, ctx, sref, cctx, csref, w) -> Obj<IoResult<lean::Expr>> {
        let m = MetaRefs { ctx, sref, cctx, csref };
        match whnf_of(rt, e, m, 2)? {
            Ok(value) => Ok(value),
            Err(e) => rt.fallback_fn((e, ctx, sref, cctx, csref, w)),
        }
    }
}

lean_rt::prim! {
    /// `whnfI (e)` in `MetaM`.
    fn whnf_i[C: Core](rt: H<C>) for lean_rt::overrides::MetaWhnfI => (e, ctx, sref, cctx, csref, w) -> Obj<IoResult<lean::Expr>> {
        let m = MetaRefs { ctx, sref, cctx, csref };
        match whnf_of(rt, e, m, 3)? {
            Ok(value) => Ok(value),
            Err(e) => rt.fallback_fn((e, ctx, sref, cctx, csref, w)),
        }
    }
}

lean_rt::prim! {
    /// `getUnfoldableConst? (constName)` in `MetaM`.
    fn get_unfoldable_const[C: Core](rt: H<C>) for lean_rt::overrides::MetaGetUnfoldableConst => (name, ctx, sref, cctx, csref, w) -> Obj<IoResult<Opt<lean::ConstantInfo>>> {
        let m = MetaRefs { ctx, sref, cctx, csref };
        if !m.native(rt) { return rt.fallback_fn((name, ctx, sref, cctx, csref, w)); }
        get_unfoldable(rt, name.borrow(), m, false)
    }
}

lean_rt::prim! {
    /// `getUnfoldableConstNoEx? (constName)` in `MetaM`.
    fn get_unfoldable_const_no_ex[C: Core](rt: H<C>) for lean_rt::overrides::MetaGetUnfoldableConstNoEx => (name, ctx, sref, cctx, csref, w) -> Obj<IoResult<Opt<lean::ConstantInfo>>> {
        let m = MetaRefs { ctx, sref, cctx, csref };
        if !m.native(rt) { return rt.fallback_fn((name, ctx, sref, cctx, csref, w)); }
        get_unfoldable(rt, name.borrow(), m, true)
    }
}

lean_rt::prim! {
    /// `whnfCore (e)` in `MetaM`.
    fn whnf_core[C: Core](rt: H<C>) for lean_rt::overrides::MetaWhnfCore => (e, ctx, sref, cctx, csref, w) -> Obj<IoResult<lean::Expr>> {
        let m = MetaRefs { ctx, sref, cctx, csref };
        match whnf_core_of(rt, e, m)? {
            Ok(value) => Ok(value),
            Err(e) => rt.fallback_fn((e, ctx, sref, cctx, csref, w)),
        }
    }
}

lean_rt::prim! {
    /// `whnfCore.go (e)` in `MetaM`.
    fn whnf_core_go[C: Core](rt: H<C>) for lean_rt::overrides::MetaWhnfCoreGo => (e, ctx, sref, cctx, csref, w) -> Obj<IoResult<lean::Expr>> {
        let m = MetaRefs { ctx, sref, cctx, csref };
        match whnf_core_of(rt, e, m)? {
            Ok(value) => Ok(value),
            Err(e) => rt.fallback_fn((e, ctx, sref, cctx, csref, w)),
        }
    }
}

lean_rt::prim! {
    /// `whnfEasyCases (e) (k)` in `MetaM`.
    fn whnf_easy_cases[C: Core](rt: H<C>) for lean_rt::overrides::MetaWhnfEasyCases => (e, k, ctx, sref, cctx, csref, w) -> Obj<IoResult<lean::Expr>> {
        let m = MetaRefs { ctx, sref, cctx, csref };
        if !m.native(rt) { return rt.fallback_fn((e, k, ctx, sref, cctx, csref, w)); }
        let mut e = e;
        match whnf_easy_cases_of(rt, &mut e, m)? {
            WhnfCase::Value => Ok(Obj::<IoResult<lean::Expr>>::ok(e)),
            WhnfCase::Lean => rt.fallback_fn((e, k, ctx, sref, cctx, csref, w)),
            WhnfCase::Reduce => {
                let args = [e.erase(), ctx.to_owned().erase(), sref.to_owned().erase(), cctx.to_owned().erase(), csref.to_owned().erase(), Obj::scalar(0)];
                rt.apply_obj(k, args)
            }
        }
    }
}

lean_rt::prim! {
    /// `Match.getEquationsForImpl (matchDeclName)` in `MetaM`.
    fn get_match_equations[C: Core](rt: H<C>) for lean_rt::overrides::MatchGetEquationsForImpl => (name, ctx, sref, cctx, csref, w) -> Obj<IoResult<lean::MetaMatchMatchEqns>> {
        if !MetaRefs::of(&ctx, &sref, &cctx, &csref).native(rt) {
            return rt.fallback_fn((name, ctx, sref, cctx, csref, w));
        }
        get_match_equations_of(rt, name.borrow(), MetaRefs::of(&ctx, &sref, &cctx, &csref))
    }
}

lean_rt::prim! {
    /// `canUnfoldDefault (cfg : @&) (info : @&)` in `CoreM`.
    fn can_unfold_default[C: Core](rt: H<C>) for lean_rt::overrides::MetaCanUnfoldDefault => (cfg, info, cctx, csref, w) -> Obj<IoResult<Any>> {
        if !elaborates_in(rt, csref) { return rt.fallback_fn((cfg, info, cctx, csref, w)); }
        can_unfold_default_of(rt, cfg, info, csref)
    }
}

lean_rt::prim! {
    /// `Leap.initHeartbeats : BaseIO Nat`: the heartbeat count the running command's budget starts from.
    fn init_heartbeats[C: Core](rt: H<C>) for lean_rt::overrides::LeapInitHeartbeats => (_w) -> Obj<Nat> {
        Ok(Obj::<Nat>::of_u64(rt.elab().m.hb_core_init()))
    }
}

lean_rt::prim! {
    /// `Leap.keptFrameOptions (opts traces : @&)`.
    fn frame_options[C: Core](rt: H<C>) for lean_rt::overrides::LeapKeptFrameOptions => (opts, traces) -> Obj<Any> {
        frame_options_of(rt, opts, traces)
    }
}

lean_rt::prim! {
    /// `Leap.keptKeyedConfig (key)`.
    fn keyed_config[C: Core](rt: H<C>) for lean_rt::overrides::LeapKeptKeyedConfig => (key) -> Obj<lean::MetaConfigWithKey> {
        keyed_config_of(rt, key)
    }
}

lean_rt::prim! {
    /// `Leap.auxDeclNGen : BaseIO DeclNameGenerator`: the native elaborator's.
    fn aux_decl_ngen[C: Core](rt: H<C>) for lean_rt::overrides::LeapAuxDeclNGen => (_w) -> Obj<lean::DeclNameGenerator> {
        Ok(decl_ngen(&mut rt.host))
    }
}

lean_rt::prim! {
    /// `Leap.setAuxDeclNGen (g) : BaseIO Unit`: `g` becomes the native elaborator's generator.
    fn set_aux_decl_ngen[C: Core](rt: H<C>) for lean_rt::overrides::LeapSetAuxDeclNGen => (g, _w) -> Obj<Any> {
        set_decl_ngen(&mut rt.host, g.borrow())?;
        Ok(Obj::scalar(0))
    }
}

lean_rt::prim! {
    /// `inferConstType (c) (us)` in `MetaM`.
    fn infer_const_type[C: Core](rt: H<C>) for lean_rt::overrides::MetaInferConstType => (name, us, ctx, sref, cctx, csref, w) -> Obj<IoResult<lean::Expr>> {
        let m = MetaRefs { ctx, sref, cctx, csref };
        if !m.native(rt) { return rt.fallback_fn((name, us, ctx, sref, cctx, csref, w)); }
        infer_const_type_of(rt, name.borrow(), us.borrow(), m)
    }
}

/// Whether `e` is an `Expr.fvar` (as a Lean object or a `K_EXPR` handle).
fn is_fvar_expr(e: Ref<'_, lean::Expr>) -> bool {
    e.erase()
        .external_word()
        .map_or(e.erase().obj_tag(), |(k, _)| handles::handle_tag(k))
        == handles::tags::FVAR
}

/// Whether `m`'s `localInstances` are all `Expr.fvar`s (e.g. `Lean.Meta.Deriving` pushes metavariable
/// local instances, which fall back to Lean's `synthInstance?` where non-fvar local instances are supported).
fn local_instances_are_fvars(m: MetaRefs<'_>) -> bool {
    m.ctx.local_instances().iter().all(|inst| is_fvar_expr(inst.fvar()))
}

lean_rt::prim! {
    /// `synthInstance? (type) (maxResultSize?)` and `synthInstanceCore?` in `MetaM`.
    fn synth_instance[C: Core](rt: H<C>) for lean_rt::overrides::MetaSynthInstance => (ty, max, ctx, sref, cctx, csref, w) -> Obj<IoResult<Opt<lean::Expr>>> {
        let m = MetaRefs { ctx, sref, cctx, csref };
        if !m.native(rt) || !local_instances_are_fvars(m) || super::options::check_cache_hits(m.cctx) {
            return rt.fallback_fn((ty, max, ctx, sref, cctx, csref, w));
        }
        match synth_instance_of(rt, ty.borrow(), max.borrow(), m)? {
            Some(v) => Ok(v),
            None => rt.fallback_fn((ty, max, ctx, sref, cctx, csref, w)),
        }
    }
}

lean_rt::prim! {
    /// `synthInstanceCore? (type) (maxResultSize?)` in `MetaM`.
    fn synth_instance_core[C: Core](rt: H<C>) for lean_rt::overrides::MetaSynthInstanceCore => (ty, max, ctx, sref, cctx, csref, w) -> Obj<IoResult<Opt<lean::Expr>>> {
        let m = MetaRefs { ctx, sref, cctx, csref };
        if !m.native(rt) || !local_instances_are_fvars(m) || super::options::check_cache_hits(m.cctx) {
            return rt.fallback_fn((ty, max, ctx, sref, cctx, csref, w));
        }
        match synth_instance_of(rt, ty.borrow(), max.borrow(), m)? {
            Some(v) => Ok(v),
            None => rt.fallback_fn((ty, max, ctx, sref, cctx, csref, w)),
        }
    }
}

lean_rt::prim! {
    /// `mkAppN (f) (args : @&)`.
    fn mk_app_n[C: Core](rt: H<C>) for lean_rt::overrides::MkAppN => (f, args) -> Obj<lean::Expr> {
        mk_app_n_of(rt, f, args)
    }
}

/// Enter the engine only for a `Core.State` carrying its environment. A separately imported Lean environment
/// uses Lean's own elaborators on the same runtime.
/// `f` with the Lean caller's `Core.State` reference `state` as the one the native elaborator runs in, seeing the
/// module's constants that environment sees (`enter_caller`): what it adds for Lean code is in that caller's
/// environment, as Lean's `addDecl` puts it in the environment of the code calling it.
pub(super) fn for_core_state<C: Core, T>(rt: &mut Rt<H<C>>, state: Ref<'_, StRef<lean::CoreState>>, f: impl FnOnce(&mut Rt<H<C>>) -> T) -> R<T> {
    let engine = super::layers::prepare_caller(rt, state)?;
    let view = super::enter_caller(rt, state);
    let records = engine.then(|| super::layers::enter(rt));
    let outer = rt.host.replace_core_state(Some(state.to_owned()));
    let r = f(rt);
    if let Some(records) = records {
        super::layers::leave_into(rt, records, state)?;
    }
    rt.host.replace_core_state(outer);
    super::leave_caller(rt, view);
    Ok(r)
}



lean_rt::prim! {
    /// `Tactic.evalTactic (stx)` in `TacticM`.
    fn eval_tactic[C: Core](rt: H<C>) for lean_rt::overrides::TacticEvalTactic => (stx, tac, goals, tctx, tsref, ctx, sref, cctx, csref, w) -> Obj<IoResult<Any>> {
        let t = TermRefs { tctx, tsref, m: MetaRefs { ctx, sref, cctx, csref } };
        if !t.m.native(rt) { return rt.fallback_fn((stx, tac, goals, tctx, tsref, ctx, sref, cctx, csref, w)); }
        with_term_state(rt, tsref, |rt| eval_tactic_of(rt, stx.borrow(), tac, goals, t))
    }
}

lean_rt::prim! {
    /// `Term.elabTerm (stx) (expectedType?) (catchExPostpone implicitLambda)` in `TermElabM`.
    fn elab_term[C: Core](rt: H<C>) for lean_rt::overrides::TermElabTerm => (stx, expected, catch, implicit, tctx, tsref, ctx, sref, cctx, csref, w) -> Obj<IoResult<lean::Expr>> {
        let t = TermRefs { tctx, tsref, m: MetaRefs { ctx, sref, cctx, csref } };
        if !t.m.native(rt) { return rt.fallback_fn((stx, expected, catch, implicit, tctx, tsref, ctx, sref, cctx, csref, w)); }
        with_term_state(rt, tsref, |rt| elab_term_of(rt, stx.borrow(), expected.borrow(), catch, implicit, t))
    }
}

lean_rt::prim! {
    /// Lean's builtin `do` elaborator (`Term.elabDo (stx) (expectedType?)` in `TermElabM`, as Lean code calls it when its own
    /// `do` elaborator declines or delegates): the native one, which stands in for it, under the caller's
    /// `Term.Context.mayPostpone`.
    fn elab_do[C: Core](rt: H<C>) for lean_rt::overrides::TermElabDo => (stx, expected, tctx, tsref, ctx, sref, cctx, csref, w) -> Obj<IoResult<lean::Expr>> {
        let t = TermRefs { tctx, tsref, m: MetaRefs { ctx, sref, cctx, csref } };
        if !t.m.native(rt) { return rt.fallback_fn((stx, expected, tctx, tsref, ctx, sref, cctx, csref, w)); }
        let syntax = super::syntax::of_lean(&mut rt.host, stx.borrow().erase())?;
        term_callback_of(rt, expected.borrow(), t, |rt, expected| Ok(rt.elab().elab_do(&syntax, expected)))
    }
}
lean_rt::prim! {
    /// `Leap.runFixedTerm (id) : Term.FixedTermElab`: the native fixed term elaborator `id` on `(expectedType?)` in
    /// `TermElabM`.
    fn run_fixed_term[C: Core](rt: H<C>) for lean_rt::overrides::LeapRunFixedTerm => (id, expected, tctx, tsref, ctx, sref, cctx, csref, w) -> Obj<IoResult<lean::Expr>> {
        let t = TermRefs { tctx, tsref, m: MetaRefs { ctx, sref, cctx, csref } };
        let Some(id) = id.borrow().small() else { return trap("index out of range") };
        term_callback_of(rt, expected.borrow(), t, |rt, expected| Ok(rt.elab().run_native_fixed(id, expected)))
    }
}

lean_rt::prim! {
    /// `Leap.runNativeDoAction (id) (reader) (arg?)` in `TermElabM`: the native `do` action `id`.
    fn run_native_do_action[C: Core](rt: H<C>) for lean_rt::overrides::LeapRunNativeDoAction => (id, reader, arg, tctx, tsref, ctx, sref, cctx, csref, w) -> Obj<IoResult<lean::Expr>> {
        let t = TermRefs { tctx, tsref, m: MetaRefs { ctx, sref, cctx, csref } };
        let Some(id) = id.borrow().small() else { return trap("index out of range") };
        term_callback_of(rt, arg.borrow(), t, |rt, arg| super::do_handlers::run_native_action(rt, id, reader, arg))
    }
}

lean_rt::prim! {
    /// `Command.elabCommand (stx)` in `CommandElabM`.
    fn elab_command[C: Core](rt: H<C>) for lean_rt::overrides::CommandElabCommand => (stx, cctx, csref, w) -> Obj<IoResult<Any>> {
        if !elaborates_command_in(rt, csref) { return rt.fallback_fn((stx, cctx, csref, w)); }
        elab_command_of(rt, stx.borrow(), cctx, csref, CommandEntry::Command)
    }
}

lean_rt::prim! {
    /// `Command.elabDeclaration (stx)` in `CommandElabM`.
    fn elab_declaration[C: Core](rt: H<C>) for lean_rt::overrides::CommandElabDeclaration => (stx, cctx, csref, w) -> Obj<IoResult<Any>> {
        if !elaborates_command_in(rt, csref) { return rt.fallback_fn((stx, cctx, csref, w)); }
        elab_command_of(rt, stx.borrow(), cctx, csref, CommandEntry::Declaration)
    }
}

lean_rt::prim! {
    /// `Term.synthesizeSyntheticMVars (postpone) (ignoreStuckTC)` in `TermElabM`.
    fn synthesize[C: Core](rt: H<C>) for lean_rt::overrides::TermSynthesizeSyntheticMVars => (mode, ignore, tctx, tsref, ctx, sref, cctx, csref, w) -> Obj<IoResult<Any>> {
        let t = TermRefs { tctx, tsref, m: MetaRefs { ctx, sref, cctx, csref } };
        if !t.m.native(rt) { return rt.fallback_fn((mode, ignore, tctx, tsref, ctx, sref, cctx, csref, w)); }
        with_term_state(rt, tsref, |rt| synthesize_of(rt, t, |e| e.synthesize_stuck_tc(postpone(mode), ignore).map(|()| 0)))
    }
}

lean_rt::prim! {
    /// `Term.synthesizeSyntheticMVarsNoPostponing (ignoreStuckTC)` in `TermElabM`.
    fn synthesize_no_postponing[C: Core](rt: H<C>) for lean_rt::overrides::TermSynthesizeSyntheticMVarsNoPostponing => (ignore, tctx, tsref, ctx, sref, cctx, csref, w) -> Obj<IoResult<Any>> {
        let t = TermRefs { tctx, tsref, m: MetaRefs { ctx, sref, cctx, csref } };
        if !t.m.native(rt) { return rt.fallback_fn((ignore, tctx, tsref, ctx, sref, cctx, csref, w)); }
        with_term_state(rt, tsref, |rt| synthesize_of(rt, t, |e| e.synthesize_stuck_tc(crate::elab::Postpone::No, ignore).map(|()| 0)))
    }
}

lean_rt::prim! {
    /// `Term.synthesizeUsingDefault` uses the same pending list as `synthesizeSyntheticMVars`.
    fn synthesize_using_default[C: Core](rt: H<C>) for lean_rt::overrides::TermSynthesizeUsingDefault => (tctx, tsref, ctx, sref, cctx, csref, w) -> Obj<IoResult<Any>> {
        let t = TermRefs { tctx, tsref, m: MetaRefs { ctx, sref, cctx, csref } };
        if !t.m.native(rt) { return rt.fallback_fn((tctx, tsref, ctx, sref, cctx, csref, w)); }
        with_term_state(rt, tsref, |rt| synthesize_of(rt, t, |e| e.synthesize_using_default_pub().map(usize::from)))
    }
}

lean_rt::prim! {
    /// `Term.registerMVarErrorInfo (info)` in `TermElabM`.
    fn register_mvar_error_info[C: Core](rt: H<C>) for lean_rt::overrides::TermRegisterMVarErrorInfo => (info, _tctx, tsref, _ctx, _sref, _cctx, _csref, _w) -> Obj<IoResult<Any>> {
        register_in(rt, tsref.erase(), |rt| super::LeanRegistration::mvar_error(rt, info.borrow()))
    }
}

lean_rt::prim! {
    /// `Term.registerMVarErrorInfo._redArg (info) (tsref : @&)`.
    fn register_mvar_error_info_red[C: Core](rt: H<C>) for lean_rt::overrides::TermRegisterMVarErrorInfoRedArg => (info, tsref, _w) -> Obj<IoResult<Any>> {
        register_in(rt, tsref.erase(), |rt| super::LeanRegistration::mvar_error(rt, info.borrow()))
    }
}

lean_rt::prim! {
    /// `Term.registerMVarArgName (mvarId) (argName)` in `TermElabM`.
    fn register_mvar_arg_name[C: Core](rt: H<C>) for lean_rt::overrides::TermRegisterMVarArgName => (id, name, _tctx, tsref, _ctx, _sref, _cctx, _csref, _w) -> Obj<IoResult<Any>> {
        register_in(rt, tsref.erase(), |rt| super::LeanRegistration::arg_name(rt, id.borrow(), name.borrow()))
    }
}

lean_rt::prim! {
    /// `Term.registerMVarArgName._redArg (mvarId) (argName) (tsref : @&)`.
    fn register_mvar_arg_name_red[C: Core](rt: H<C>) for lean_rt::overrides::TermRegisterMVarArgNameRedArg => (id, name, tsref, _w) -> Obj<IoResult<Any>> {
        register_in(rt, tsref.erase(), |rt| super::LeanRegistration::arg_name(rt, id.borrow(), name.borrow()))
    }
}

lean_rt::prim! {
    /// `Term.registerLevelMVarErrorInfo (info)` in `TermElabM`.
    fn register_level_mvar_error_info[C: Core](rt: H<C>) for lean_rt::overrides::TermRegisterLevelMVarErrorInfo => (info, _tctx, tsref, _ctx, _sref, _cctx, _csref, _w) -> Obj<IoResult<Any>> {
        register_in(rt, tsref.erase(), |rt| super::LeanRegistration::level(rt, info.borrow()))
    }
}

lean_rt::prim! {
    /// `Term.registerLevelMVarErrorInfo._redArg (info) (tsref : @&)`.
    fn register_level_mvar_error_info_red[C: Core](rt: H<C>) for lean_rt::overrides::TermRegisterLevelMVarErrorInfoRedArg => (info, tsref, _w) -> Obj<IoResult<Any>> {
        register_in(rt, tsref.erase(), |rt| super::LeanRegistration::level(rt, info.borrow()))
    }
}

lean_rt::prim! {
    /// `Term.logUnassignedUsingErrorInfos (pendingMVarIds : @&) (extraMsg?)` in `TermElabM`.
    fn log_unassigned_using_error_infos[C: Core](rt: H<C>) for lean_rt::overrides::TermLogUnassignedUsingErrorInfos => (pending, extra, tctx, tsref, ctx, sref, cctx, csref, w) -> Obj<IoResult<Any>> {
        let t = TermRefs { tctx, tsref, m: MetaRefs { ctx, sref, cctx, csref } };
        if !t.m.native(rt) { return rt.fallback_fn((pending, extra, tctx, tsref, ctx, sref, cctx, csref, w)); }
        with_term_state(rt, tsref, |rt| log_unassigned_using_error_infos_of(rt, pending, extra.borrow(), t))
    }
}

lean_rt::prim! {
    /// `Term.logUnassignedLevelMVarsUsingErrorInfos (pendingLevelMVarIds : @&)` in `TermElabM`.
    fn log_unassigned_levels[C: Core](rt: H<C>) for lean_rt::overrides::TermLogUnassignedLevelMVarsUsingErrorInfos => (pending, tctx, tsref, ctx, sref, cctx, csref, w) -> Obj<IoResult<Any>> {
        let t = TermRefs { tctx, tsref, m: MetaRefs { ctx, sref, cctx, csref } };
        if !t.m.native(rt) { return rt.fallback_fn((pending, tctx, tsref, ctx, sref, cctx, csref, w)); }
        with_term_state(rt, tsref, |rt| log_unassigned_levels_of(rt, pending, t))
    }
}

lean_rt::prim! {
    /// `mkLambdaFVars (xs : @&) (e) (usedOnly usedLetOnly etaReduce generalizeNondepLet) (binderInfoForMVars)` in `MetaM`.
    fn mk_lambda_fvars[C: Core](rt: H<C>) for lean_rt::overrides::MetaMkLambdaFVars => (xs, e, used, used_let, eta, nondep, bi, ctx, sref, cctx, csref, w) -> Obj<IoResult<lean::Expr>> {
        let m = MetaRefs { ctx, sref, cctx, csref };
        if !m.native(rt) { return rt.fallback_fn((xs, e, used, used_let, eta, nondep, bi, ctx, sref, cctx, csref, w)); }
        let o = crate::meta::binding::BindingOpts {
            lambda: true, used_only: used, used_let_only: used_let, eta_reduce: eta, generalize_nondep: nondep, mvar_bi: binder_info(bi),
        };
        binding_of(rt, xs, e, o, m)
    }
}

lean_rt::prim! {
    /// `mkForallFVars (xs : @&) (e) (usedOnly usedLetOnly generalizeNondepLet) (binderInfoForMVars)` in `MetaM`.
    fn mk_forall_fvars[C: Core](rt: H<C>) for lean_rt::overrides::MetaMkForallFVars => (xs, e, used, used_let, nondep, bi, ctx, sref, cctx, csref, w) -> Obj<IoResult<lean::Expr>> {
        let m = MetaRefs { ctx, sref, cctx, csref };
        if !m.native(rt) { return rt.fallback_fn((xs, e, used, used_let, nondep, bi, ctx, sref, cctx, csref, w)); }
        let o = crate::meta::binding::BindingOpts {
            lambda: false, used_only: used, used_let_only: used_let, eta_reduce: false, generalize_nondep: nondep, mvar_bi: binder_info(bi),
        };
        binding_of(rt, xs, e, o, m)
    }
}

lean_rt::prim! {
    /// `mkAuxTheorem (type) (value) (zetaDelta) (kind?) (cache)` in `MetaM`.
    fn mk_aux_theorem[C: Core](rt: H<C>) for lean_rt::overrides::MetaMkAuxTheorem => (ty, value, zeta, kind, cache, ctx, sref, cctx, csref, w) -> Obj<IoResult<lean::Expr>> {
        let m = MetaRefs { ctx, sref, cctx, csref };
        if !m.native(rt) { return rt.fallback_fn((ty, value, zeta, kind, cache, ctx, sref, cctx, csref, w)); }
        mk_aux_theorem_of(rt, ty.borrow(), value.borrow(), zeta, kind.borrow(), cache, m)
    }
}

lean_rt::prim! {
    /// `mkAppM (constName) (xs)` in `MetaM`.
    fn mk_app_m[C: Core](rt: H<C>) for lean_rt::overrides::MetaMkAppM => (name, xs, ctx, sref, cctx, csref, w) -> Obj<IoResult<lean::Expr>> {
        let m = MetaRefs { ctx, sref, cctx, csref };
        if !m.native(rt) { return rt.fallback_fn((name, xs, ctx, sref, cctx, csref, w)); }
        mk_app_m_of(rt, AppHead::Const(name.borrow()), xs.borrow(), m)
    }
}

lean_rt::prim! {
    /// `mkAppM' (f) (xs)` in `MetaM`.
    fn mk_app_m_term[C: Core](rt: H<C>) for lean_rt::overrides::MetaMkAppMTerm => (f, xs, ctx, sref, cctx, csref, w) -> Obj<IoResult<lean::Expr>> {
        let m = MetaRefs { ctx, sref, cctx, csref };
        if !m.native(rt) { return rt.fallback_fn((f, xs, ctx, sref, cctx, csref, w)); }
        mk_app_m_of(rt, AppHead::Term(f.borrow()), xs.borrow(), m)
    }
}

lean_rt::prim! {
    /// `ComputedFields.setComputedFields (computedFields)` in `MetaM`.
    fn set_computed_fields[C: Core](rt: H<C>) for lean_rt::overrides::ComputedFieldsSetComputedFields => (fields, ctx, sref, cctx, csref, w) -> Obj<IoResult<Any>> {
        let m = MetaRefs { ctx, sref, cctx, csref };
        if !m.native(rt) { return rt.fallback_fn((fields, ctx, sref, cctx, csref, w)); }
        set_computed_fields_of(rt, fields.borrow(), m)
    }
}

lean_rt::prim! {
    /// `FVarId.getType (fvarId)` in `MetaM`.
    fn fvar_get_type[C: Core](rt: H<C>) for lean_rt::overrides::FVarIdGetType => (id, ctx, _sref, cctx, csref, _w) -> Obj<IoResult<lean::Expr>> {
        fvar_type_of(rt, id.borrow(), ctx, cctx, csref)
    }
}

lean_rt::prim! {
    /// `FVarId.getType._redArg (fvarId)`, with the Meta and Core contexts and the Core state reference.
    fn fvar_get_type_red[C: Core](rt: H<C>) for lean_rt::overrides::FVarIdGetTypeRedArg => (id, ctx, cctx, csref, _w) -> Obj<IoResult<lean::Expr>> {
        fvar_type_of(rt, id.borrow(), ctx, cctx, csref)
    }
}

lean_rt::prim! {
    /// `withSynthesizeImp (k) (postpone)` in `TermElabM`.
    fn with_synthesize[C: Core](rt: H<C>) for lean_rt::overrides::TermWithSynthesizeImp => (ty, k, postpone, tctx, tsref, ctx, sref, cctx, csref, w) -> Obj<IoResult<Any>> {
        with_synthesis_scope(rt, tsref, |rt| rt.fallback_fn((ty, k, postpone, tctx, tsref, ctx, sref, cctx, csref, w)))
    }
}

lean_rt::prim! {
    /// `withSynthesizeImp._redArg (k) (postpone)` in `TermElabM`.
    fn with_synthesize_red[C: Core](rt: H<C>) for lean_rt::overrides::TermWithSynthesizeImpRedArg => (k, postpone, tctx, tsref, ctx, sref, cctx, csref, w) -> Obj<IoResult<Any>> {
        with_synthesis_scope(rt, tsref, |rt| rt.fallback_fn((k, postpone, tctx, tsref, ctx, sref, cctx, csref, w)))
    }
}

lean_rt::prim! {
    /// `withSynthesizeLightImp (k)` in `TermElabM`.
    fn with_synthesize_light[C: Core](rt: H<C>) for lean_rt::overrides::TermWithSynthesizeLightImp => (ty, k, tctx, tsref, ctx, sref, cctx, csref, w) -> Obj<IoResult<Any>> {
        with_synthesis_scope(rt, tsref, |rt| rt.fallback_fn((ty, k, tctx, tsref, ctx, sref, cctx, csref, w)))
    }
}

lean_rt::prim! {
    /// `withSynthesizeLightImp._redArg (k)` in `TermElabM`.
    fn with_synthesize_light_red[C: Core](rt: H<C>) for lean_rt::overrides::TermWithSynthesizeLightImpRedArg => (k, tctx, tsref, ctx, sref, cctx, csref, w) -> Obj<IoResult<Any>> {
        with_synthesis_scope(rt, tsref, |rt| rt.fallback_fn((k, tctx, tsref, ctx, sref, cctx, csref, w)))
    }
}

lean_rt::prim! {
    /// `Term.saveState` in `TermElabM`.
    fn save_state[C: Core](rt: H<C>) for lean_rt::overrides::TermSaveState => (tctx, tsref, ctx, sref, cctx, csref, w) -> Obj<IoResult<lean::TermSavedState>> {
        let r = rt.fallback_fn((tctx, tsref, ctx, sref, cctx, csref, w))?;
        term_save_state_of(rt, tsref, r)
    }
}

lean_rt::prim! {
    /// `Term.saveState._redArg (tsref) (sref) (csref)`.
    fn save_state_red[C: Core](rt: H<C>) for lean_rt::overrides::TermSaveStateRedArg => (tsref, sref, csref, w) -> Obj<IoResult<lean::TermSavedState>> {
        let r = rt.fallback_fn((tsref, sref, csref, w))?;
        term_save_state_of(rt, tsref, r)
    }
}

lean_rt::prim! {
    /// `Term.SavedState.restore (s) (restoreInfo)` in `TermElabM`.
    fn saved_state_restore[C: Core](rt: H<C>) for lean_rt::overrides::TermSavedStateRestore => (s, restore_info, tctx, tsref, ctx, sref, cctx, csref, w) -> Obj<IoResult<Any>> {
        let saved = s.clone();
        term_saved_state_restore_of(rt, saved.borrow(), tsref, |rt| rt.fallback_fn((s, restore_info, tctx, tsref, ctx, sref, cctx, csref, w)))
    }
}

pub fn register<C: Core>(rt: &mut Rt<H<C>>) {
    rt.over_specialized("Lean.MessageData.formatAux", super::messages::format_message::<C>, lean_rt::interp::Own::Borrow);
    rt.over_specialized("Lean.logAt", super::messages::observe_log_at::<C>, lean_rt::interp::Own::Borrow);
    rt.over_specialized("Lean.logAt._redArg", super::messages::observe_log_at::<C>, lean_rt::interp::Own::Borrow);
    rt.over_specialized("Lean.Elab.logException", super::messages::observe_log_exception::<C>, lean_rt::interp::Own::Borrow);
    rt.over_specialized("Lean.Elab.logException._redArg", super::messages::observe_log_exception::<C>, lean_rt::interp::Own::Borrow);
    rt.over_specialized("Lean.MessageData.hasSyntheticSorry", super::messages::observe_has_synthetic_sorry::<C>, lean_rt::interp::Own::Borrow);
    rt.over_specialized("Lean.MessageData.hasTag", super::messages::observe_has_tag::<C>, lean_rt::interp::Own::Borrow);
    rt.over_sig(instantiate_core_prim::<C>());
    rt.over_sig(instantiate_core_st::<C>());
    rt.over_sig(term_state_root::<C>());
    rt.over_sig(matcher_info::<C>());
    if super::file_build() { rt.over_sig(projection_info::<C>()); }
    rt.over_sig(check_system_prim::<C>());
    rt.over_sig(fvar_get_type::<C>());
    rt.over_sig(fvar_get_type_red::<C>());
    rt.over_sig(with_synthesize::<C>());
    rt.over_sig(with_synthesize_red::<C>());
    rt.over_sig(with_synthesize_light::<C>());
    rt.over_sig(with_synthesize_light_red::<C>());
    rt.over_sig(save_state::<C>());
    rt.over_sig(save_state_red::<C>());
    rt.over_sig(saved_state_restore::<C>());
    terms::register(rt);
    rt.over_sig(super::messages::commit_prim::<C>());
    rt.over_sig(super::messages::defer_info_report_prim::<C>());
    rt.over_sig(super::messages::commit_snapshot_tasks_prim::<C>());
    let ps: &[(&str, Typed<H<C>>)] = &[
        ("Leap.currentMessages", super::messages::current_prim::<C>()),
        ("Leap.currentSnapshotTasks", super::messages::current_snapshot_tasks_prim::<C>()),
        ("Leap.renderCapturedMessage", super::messages::render_captured_prim::<C>()),
    ];
    rt.over_sig(whnf_core::<C>());
    rt.over_sig(can_unfold_default::<C>());
    rt.over_sig(synth_instance::<C>());
    rt.over_sig(synth_instance_core::<C>());
    rt.over_sig(infer_const_type::<C>());
    rt.over_sig(get_unfoldable_const::<C>());
    rt.over_sig(get_unfoldable_const_no_ex::<C>());
    rt.over_sig(whnf_core_go::<C>());
    rt.over_sig(is_match_eqn_theorem::<C>());
    rt.over_sig(reducibility_status::<C>());
    rt.over_sig(init_heartbeats::<C>());
    rt.over_sig(suppress_elab_errors::<C>());
    rt.over_sig(mk_app_n::<C>());
    rt.over_sig(mk_app_m::<C>());
    rt.over_sig(mk_app_m_term::<C>());
    rt.over_sig(register_mvar_error_info::<C>());
    rt.over_sig(register_mvar_error_info_red::<C>());
    rt.over_sig(register_mvar_arg_name::<C>());
    rt.over_sig(register_mvar_arg_name_red::<C>());
    rt.over_sig(register_level_mvar_error_info::<C>());
    rt.over_sig(register_level_mvar_error_info_red::<C>());
    rt.over_sig(whnf_d::<C>());
    rt.over_sig(whnf_r::<C>());
    rt.over_sig(whnf_i::<C>());
    rt.over_sig(whnf_easy_cases::<C>());
    rt.over_sig(mk_lambda_fvars::<C>());
    rt.over_sig(mk_forall_fvars::<C>());
    rt.over_sig(mk_aux_theorem::<C>());
    rt.over_sig(eval_tactic::<C>());
    rt.over_sig(elab_term::<C>());
    rt.over_sig(elab_do::<C>());
    rt.over_sig(run_fixed_term::<C>());
    rt.over_sig(run_native_do_action::<C>());
    rt.over_sig(synthesize::<C>());
    rt.over_sig(synthesize_no_postponing::<C>());
    rt.over_sig(synthesize_using_default::<C>());
    rt.over_sig(log_unassigned_using_error_infos::<C>());
    rt.over_sig(log_unassigned_levels::<C>());
    rt.over_sig(get_match_equations::<C>());
    rt.over_sig(frame_options::<C>());
    rt.over_sig(keyed_config::<C>());
    rt.over_sig(aux_decl_ngen::<C>());
    rt.over_sig(set_aux_decl_ngen::<C>());
    rt.over_sig(set_computed_fields::<C>());
    rt.over_sig(elab_command::<C>());
    rt.over_sig(elab_declaration::<C>());
    for &(n, f) in ps {
        rt.over_typed(n, f);
    }
}

#[cfg(test)]
mod expression_tests {
    use super::*;
    use super::handles::tags;
    use crate::meta::Transparency;

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn expression_search_keeps_lean_objects_and_matches_native_views() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            lean_rt::prim! {
                fn predicate[const EXTENDED: bool](rt: H<Native>, e: Ref) -> Obj {
                    let e = e.downcast::<lean::Expr>().map_err(lean_rt::interp::Trap)?;
                    let found = matches!(e.view(rt)?, ExprView::Fvar(_));
                    Ok(Obj::scalar(if EXTENDED { usize::from(!found) } else { usize::from(found) }))
                }
            }
            super::super::set_imports(&["Lean".into()]);
            let mut layer = super::super::Meta::<Native>::load().expect("meta image");
            let mut elab = crate::elab::Elab::new(Native::new(crate::env::Store::empty(),
                crate::env::Env::new(Vec::new()), crate::info::Info::default()));
            let ty = elab.m.st.prop();
            let name = elab.m.st.names.of("x");
            let local = elab.m.push_local(name, ty, None, crate::expr::BI::Default, true);
            layer.rt.with_test_elab(&mut elab, |rt| {
                let name = || Obj::<lean::Name>::of_str("x");
                let raw = lean_rt::calls::expr_fvar(rt, name()).unwrap();
                let view = lean_expr(&mut rt.host, local);
                let mut nodes = vec![raw.clone(), view.clone()];
                for child in [raw, view] {
                    let c = || child.clone();
                    nodes.push(lean_rt::calls::expr_app(rt, c(), c()).unwrap());
                    nodes.push(lean_rt::calls::expr_lam(rt, name(), c(), c(), 0).unwrap());
                    nodes.push(lean_rt::calls::expr_forall(rt, name(), c(), c(), 0).unwrap());
                    nodes.push(lean_rt::calls::expr_let(rt, name(), c(), c(), c(), false).unwrap());
                    nodes.push(lean_rt::calls::expr_mdata(rt, Obj::list_of(std::iter::empty()), c()).unwrap());
                    nodes.push(lean_rt::calls::expr_proj(rt, name(), Obj::<Nat>::small(0), c()).unwrap());
                }
                nodes.push(lean_rt::calls::expr_fvar(rt, Obj::<lean::Name>::of_str("unknown")).unwrap());
                for (extended, handler) in [(false, predicate::<false>()), (true, predicate::<true>())] {
                    let f = rt.fun_id_of(Obj::<lean::Name>::of_str(if extended { "testFindExt" } else { "testFind" }).borrow());
                    rt.fns[f as usize].kind = lean_rt::interp::Kind::prim(handler.imp, lean_rt::interp::Own::Typed(handler.sig));
                    let p = lean_rt::obj::Obj::closure_of(f, 1, Vec::new());
                    for e in &nodes {
                        let expected = terms::find(rt, e.borrow(), p.borrow(), extended).unwrap();
                        let expressions = rt.elab().m.st_ref().ex.len();
                        let out = find_of(rt, p.borrow(), e.borrow(), extended).unwrap();
                        assert_eq!(rt.elab().m.st_ref().ex.len(), expressions);
                        assert_eq!(out.borrow().get().map(|x| x.addr()), expected.borrow().get().map(|x| x.addr()));
                    }
                }
            });
        }).unwrap().join().unwrap();
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn whnf_easy_cases_use_the_callers_depth_and_declarations() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            use super::super::{config, frame, metam::testing};
            use lean_rt::calls;
            super::super::set_imports(&["Lean".into()]);
            let mut layer = super::super::Meta::<Native>::load().expect("meta image");
            let mut elab = crate::elab::Elab::new(Native::new(crate::env::Store::empty(),
                crate::env::Env::new(Vec::new()), crate::info::Info::default()));
            let prop = elab.m.st.prop();
            let one = elab.m.st.lv.succ(crate::level::Level(0));
            let ty = elab.m.st.sort(one);
            let hole = elab.m.new_mvar(ty, crate::meta::MKind::Natural);
            let E::MVar(id) = elab.m.st.get(hole) else { unreachable!() };
            layer.rt.with_test_elab(&mut elab, |rt| {
                let env = super::super::env::environment(rt, crate::name::Name::ANON).unwrap().into_obj();
                let cs = testing::core_state(rt, env);
                let core = testing::core_context(rt, 1000);
                let base = calls::meta_context_default(rt).unwrap();
                let ms = testing::meta_state(rt, &[hole]);
                let prop = lean_expr(&mut rt.host, prop);
                let ty = lean_expr(&mut rt.host, ty);
                let hole = lean_expr(&mut rt.host, hole);
                let name = handles::mvar_name(&mut rt.host, id);
                let imp = rt.find_str("Lean.Meta.whnfImp").unwrap();
                let imp = rt.typed_fn::<_, Obj<IoResult<lean::Expr>>>(imp);
                let easy = rt.find_str("Lean.Meta.whnfEasyCases").unwrap();
                let whnf_r = rt.find_str("Lean.Meta.whnfR").unwrap();
                let whnf_r = rt.typed_fn::<_, Obj<IoResult<lean::Expr>>>(whnf_r);
                let whnf_i = rt.find_str("Lean.Meta.whnfI").unwrap();
                let whnf_i = rt.typed_fn::<_, Obj<IoResult<lean::Expr>>>(whnf_i);
                let fresh = || Obj::<lean::Name>::of_str("missing");
                let unknown = calls::expr_fvar(rt, fresh()).unwrap();
                for depth in [1000, 999, 1001] {
                    let cc = core_at_depth(core.borrow(), depth);
                    for e in [&prop, &hole, &unknown] {
                        let args = (e.clone(), base.clone(), ms.clone(), cc.clone(), cs.clone(), Erased);
                        let expected = terms::testing::lean(rt, imp, &[easy], args).unwrap();
                        let args = (e.clone(), base.borrow(), ms.borrow(), cc.borrow(), cs.borrow(), Erased);
                        let d = calls::whnf_d(rt, e.clone(), args.1, args.2, args.3, args.4, Erased);
                        for result in [
                            calls::whnf(rt, e.clone(), base.clone(), ms.clone(), cc.clone(), cs.clone(), Erased),
                            d, rt.call_fn(whnf_r, args.clone()), rt.call_fn(whnf_i, args),
                        ] {
                            let actual = result.unwrap();
                            assert_eq!(actual.borrow().ok().is_some(), expected.borrow().ok().is_some(), "whnf at depth {depth}");
                            if depth == 1000 {
                                let Err(err) = frame::ok_or_runtime(rt, actual.borrow()).unwrap() else { panic!("expected maxRecDepth") };
                                assert!(matches!(err.into_parts(), crate::meta::RuntimeParts::Limit(crate::meta::RuntimeLimit::RecDepth, _)));
                            } else if let Some(v) = expected.borrow().ok() {
                                assert!(terms::eq(rt, v, actual.borrow().ok().unwrap(), false).unwrap());
                            }
                        }
                    }
                }
                // Follow a caller-only assignment through metadata to a let declaration.
                let a = Obj::<lean::Name>::of_str("a");
                let var = calls::expr_fvar(rt, a.clone()).unwrap();
                let rhs = calls::expr_mdata(rt, Obj::list_of(std::iter::empty()), var.clone()).unwrap();
                ms.borrow().modify(rt, |st| {
                    let mut st = st.into_mut();
                    st.update_mctx(|mc| state::assign_expr(mc, name.borrow(), rhs));
                    (st.into_obj(), ())
                }).unwrap();
                let before = rt.host.hs.fvar_of.len();
                for (nondep, kind, zeta, selected) in [
                    (true, 0, true, true), (false, 0, false, false), (false, 0, true, false),
                    (false, 0, false, true), (false, 1, false, false), (false, 2, false, false),
                ] {
                    let l = state::lctx_mk_let_decl(base.borrow().lctx().to_owned(), a.clone(), a.clone(), ty.clone(), prop.clone(), nondep, kind);
                    let mut ctx = base.clone().into_mut();
                    ctx.set_lctx(l);
                    let mut cfg = base.borrow().keyed_config().config().to_owned().into_mut();
                    cfg.set_zeta_delta(zeta);
                    let cfg = cfg.into_obj();
                    let key = config::key_in(cfg.borrow());
                    ctx.set_keyed_config(Obj::<lean::MetaConfigWithKey>::new(cfg, key));
                    ctx.set_track_zeta_delta(true);
                    if selected {
                        ctx.set_zeta_delta_set(terms::name_set_insert_obj(Obj::<lean::TreeImpl<_, _>>::leaf(), a.clone()).unwrap());
                    }
                    let ctx = ctx.into_obj();
                    let state = ms.borrow().get_owned();
                    let oracle = rt.new_ref(state.clone());
                    let actual = rt.new_ref(state);
                    let args = (hole.clone(), ctx.clone(), oracle.clone(), core.clone(), cs.clone(), Erased);
                    let expected = terms::testing::lean(rt, imp, &[easy], args).unwrap();
                    let result = calls::whnf(rt, hole.clone(), ctx.clone(), actual.clone(), core.clone(), cs.clone(), Erased).unwrap();
                    let unfolded = !nondep && (kind != 0 || zeta || selected);
                    let got = result.borrow().ok().expect("whnf");
                    assert!(terms::eq(rt, got, expected.borrow().ok().expect("Lean whnf"), false).unwrap());
                    assert!(terms::eq(rt, got, if unfolded { prop.borrow() } else { var.borrow() }, false).unwrap());
                    for state in [oracle, actual] {
                        let state = state.borrow().get_owned();
                        assert_eq!(terms::name_tree_value(state.borrow().zeta_delta_f_var_ids(), a.borrow()).is_some(), unfolded);
                    }
                }
                assert_eq!(rt.host.hs.fvar_of.len(), before, "easy cases need no local context import");
                assert!(rt.elab().m.assignment(id).is_none());
                rt.host.sync.end_declaration();
                rt.host.hs.end_declaration();
            });
        }).unwrap().join().unwrap();
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn whnf_uses_the_declarations_of_the_receiving_context() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            use super::super::metam::testing;
            use lean_rt::calls;
            type Native = crate::meta::Meta;
            super::super::set_imports(&["Lean".into()]);
            let mut layer = super::super::Meta::<Native>::load().expect("meta image");
            let mut elab = crate::elab::Elab::new(Native::new(crate::env::Store::empty(), crate::env::Env::new(Vec::new()), Default::default()));
            let prop = elab.m.st.prop();
            let one = elab.m.st.lv.succ(crate::level::Level(0));
            let ty = elab.m.st.sort(one);
            let x = elab.m.n("x");
            let body = elab.m.st.bvar(0);
            let identity = elab.m.st.lam(x, crate::expr::BI::Default, ty, body);
            layer.rt.with_test_elab(&mut elab, |rt| {
                let env = super::super::env::environment(rt, crate::name::Name::ANON).unwrap().into_obj();
                let cs = testing::core_state(rt, env);
                let core = testing::core_context(rt, 1000);
                let base = calls::meta_context_default(rt).unwrap();
                let prop = lean_expr(&mut rt.host, prop);
                let ty = lean_expr(&mut rt.host, ty);
                let a = Obj::<lean::Name>::of_str("a");
                let b = Obj::<lean::Name>::of_str("b");
                let x = Obj::<lean::Name>::of_str("x");
                let var = calls::expr_fvar(rt, a.clone()).unwrap();
                let vars = [false, true].map(|nondep| {
                    state::lctx_mk_let_decl(base.borrow().lctx().to_owned(), a.clone(), a.clone(), ty.clone(), prop.clone(), nondep, 0)
                });
                // A handle to a from the first context is also a valid Lean term in the second.
                state::to_ctx_typed(rt, vars[0].borrow()).unwrap();
                let original = to_expr(&mut rt.host, var.borrow().erase()).unwrap();
                let handle = lean_expr(&mut rt.host, original);
                assert!(handle.borrow().is_external());
                // LocalDecl.setNondep changes a while retaining both dependents by pointer.
                let let_b = Obj::<lean::LocalDecl>::ldecl(Obj::<Nat>::small(1), b.clone(), b.clone(), ty.clone(), handle.clone(), false, 0);
                let local_x = Obj::<lean::LocalDecl>::cdecl(Obj::<Nat>::small(2), x.clone(), x.clone(), handle.clone(), 0, 0);
                let contexts = vars.map(|l| {
                    let l = state::lctx_add_decl(l, b.clone(), let_b.clone());
                    let l = state::lctx_add_decl(l, x.clone(), local_x.clone());
                    let mut ctx = base.clone().into_mut();
                    ctx.set_lctx(l);
                    ctx.into_obj()
                });
                let bvar = calls::expr_fvar(rt, b).unwrap();
                let xvar = calls::expr_fvar(rt, x).unwrap();
                let id = lean_expr(&mut rt.host, identity);
                let direct = calls::expr_app(rt, id.clone(), handle.clone()).unwrap();
                let term = calls::expr_app(rt, id, bvar).unwrap();
                let go = rt.find_str("_private.Lean.Meta.WHNF.0.Lean.Meta.whnfCore.go").unwrap();
                let whnf = rt.find_str("Lean.Meta.whnfCore").unwrap();
                let easy = rt.find_str("Lean.Meta.whnfEasyCases").unwrap();
                let imp = rt.typed_fn::<_, Obj<IoResult<lean::Expr>>>(whnf);
                let mut failures = Vec::new();
                for nondep in [false, true, false, true] {
                    let ctx = &contexts[nondep as usize];
                    let ms = testing::meta_state(rt, &[]);
                    let m = MetaRefs::of(ctx, &ms, &core, &cs);
                    let want = if nondep { var.borrow() } else { prop.borrow() };
                    for (label, expr) in [("handle", &handle), ("beta", &direct), ("dependent let", &term)] {
                        let args = (expr.clone(), m.ctx, m.sref, m.cctx, m.csref, Erased);
                        let expected = terms::testing::lean(rt, imp, &[go, easy], args.clone()).unwrap();
                        assert!(terms::eq(rt, expected.borrow().ok().unwrap(), want, false).unwrap(), "Lean whnfCore {label}, nondep = {nondep}");
                        let core = rt.call_fn(imp, args).unwrap();
                        if !terms::eq(rt, core.borrow().ok().unwrap(), want, false).unwrap() {
                            failures.push(("whnfCore", label, nondep));
                        }
                        let actual = calls::whnf(rt, expr.clone(), ctx.clone(), ms.clone(), m.cctx.to_owned(), cs.clone(), Erased).unwrap();
                        if !terms::eq(rt, actual.borrow().ok().unwrap(), want, false).unwrap() {
                            failures.push(("whnf", label, nondep));
                        }
                    }
                    // Types and let values both refer to the current declaration of a.
                    let c = state::to_ctx_typed(rt, ctx.borrow().lctx()).unwrap();
                    let xv = to_expr(&mut rt.host, xvar.borrow().erase()).unwrap();
                    let xv = rt.elab().m.fvars_in_context(c, xv);
                    let a = rt.elab().m.fvars_in_context(c, original);
                    let idx = rt.elab().m.fvar_id(xv);
                    if rt.elab().m.fdecl(idx).ty != a {
                        failures.push(("type", "dependent local", nondep));
                    }
                }
                assert!(failures.is_empty(), "{failures:?}");
                rt.host.sync.end_declaration();
                rt.host.hs.end_declaration();
            });
        }).unwrap().join().unwrap();
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn whnf_core_only_counts_nested_reductions_at_wide_depths() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            use super::super::metam::testing;
            use lean_rt::calls;
            type Native = crate::meta::Meta;
            super::super::set_imports(&["Lean".into()]);
            let mut layer = super::super::Meta::<Native>::load().expect("meta image");
            let mut elab = crate::elab::Elab::new(Native::new(crate::env::Store::empty(), crate::env::Env::new(Vec::new()), Default::default()));
            let prop = elab.m.st.prop();
            let body = elab.m.st.bvar(0);
            let id = elab.m.st.lam(crate::name::Name::ANON, crate::expr::BI::Default, prop, body);
            let local = elab.m.push_local(crate::name::Name::ANON, prop, None, crate::expr::BI::Default, false);
            let beta = elab.m.st.app(id, local);
            let structure = elab.m.n("S");
            let proj = elab.m.st.proj(structure, 0, local);
            let lctx = elab.m.lctx();
            layer.rt.with_test_elab(&mut elab, |rt| {
                let env = super::super::env::environment(rt, crate::name::Name::ANON).unwrap().into_obj();
                let cs = testing::core_state(rt, env);
                let ms = testing::meta_state(rt, &[]);
                let mut ctx = calls::meta_context_default(rt).unwrap().into_mut();
                ctx.set_lctx(state::lean_lctx(rt, lctx).unwrap());
                let ctx = ctx.into_obj();
                let big = Obj::<Nat>::of_big(num_bigint::BigInt::from(u64::MAX) + 1u32);
                for (depth, limit, term, want) in [(Obj::<Nat>::small(1), 1, beta, local), (big, 0, proj, proj)] {
                    let mut core = testing::core_context(rt, limit).into_mut();
                    core.set_curr_rec_depth(depth);
                    let core = core.into_obj();
                    let m = MetaRefs::of(&ctx, &ms, &core, &cs);
                    let term = lean_expr(&mut rt.host, term);
                    let want = lean_expr(&mut rt.host, want);
                    let easy = rt.find_str("Lean.Meta.whnfEasyCases").unwrap();
                    let go = rt.find_str("_private.Lean.Meta.WHNF.0.Lean.Meta.whnfCore.go").unwrap();
                    let entry = rt.find_str("Lean.Meta.whnfCore").unwrap();
                    for f in [entry, go] {
                        let function = rt.typed_fn::<_, Obj<IoResult<lean::Expr>>>(f);
                        let args = (term.clone(), m.ctx, m.sref, m.cctx, m.csref, Erased);
                        let ir = [go, easy];
                        let extra = if f == entry { &ir[..] } else { &ir[1..] };
                        let (expected, actual) = terms::testing::lean_and_host(rt, function, extra, args).unwrap();
                        for result in [expected, actual] {
                            let value = result.borrow().ok().expect("whnfCore enters only for a nested whnf");
                            assert!(terms::eq(rt, value, want.borrow(), false).unwrap());
                        }
                    }
                }
                rt.host.sync.end_declaration();
                rt.host.hs.end_declaration();
            });
        }).unwrap().join().unwrap();
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn whnf_distinguishes_let_opacity_across_local_contexts() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            use super::super::metam::testing;
            use lean_rt::calls;
            type Native = crate::meta::Meta;
            super::super::set_imports(&["Lean".into()]);
            let mut layer = super::super::Meta::<Native>::load().expect("meta image");
            let mut elab = crate::elab::Elab::new(Native::new(crate::env::Store::empty(), crate::env::Env::new(Vec::new()), Default::default()));
            let prop = elab.m.st.prop();
            let one = elab.m.st.lv.succ(crate::level::Level(0));
            let ty = elab.m.st.sort(one);
            let x = elab.m.n("x");
            let body = elab.m.st.bvar(0);
            let identity = elab.m.st.lam(x, crate::expr::BI::Default, ty, body);
            layer.rt.with_test_elab(&mut elab, |rt| {
                let env = super::super::env::environment(rt, crate::name::Name::ANON).unwrap().into_obj();
                let cs = testing::core_state(rt, env);
                let core = testing::core_context(rt, 1000);
                let base = calls::meta_context_default(rt).unwrap();
                let ms = testing::meta_state(rt, &[]);
                let prop = lean_expr(&mut rt.host, prop);
                let ty = lean_expr(&mut rt.host, ty);
                let identity = lean_expr(&mut rt.host, identity);
                let a = Obj::<lean::Name>::of_str("a");
                let var = calls::expr_fvar(rt, a.clone()).unwrap();
                // Only after beta reduction does whnf see the local variable.
                let term = calls::expr_app(rt, identity, var.clone()).unwrap();
                let imp = rt.find_str("Lean.Meta.whnfImp").unwrap();
                let imp = rt.typed_fn::<_, Obj<IoResult<lean::Expr>>>(imp);
                let ir = ["Lean.Meta.whnfEasyCases", "Lean.Meta.whnfCore", "_private.Lean.Meta.WHNF.0.Lean.Meta.whnfCore.go"]
                    .map(|name| rt.find_str(name).unwrap());
                // LocalDecl.setNondep preserves the id, type, value and kind.
                let contexts = [false, true].map(|nondep| {
                    let mut ctx = base.clone().into_mut();
                    ctx.set_lctx(state::lctx_mk_let_decl(base.borrow().lctx().to_owned(), a.clone(), a.clone(), ty.clone(), prop.clone(), nondep, 0));
                    ctx.into_obj()
                });
                for nondep in [false, true, false, true] {
                    let ctx = &contexts[nondep as usize];
                    let args = (term.clone(), ctx.clone(), ms.clone(), core.clone(), cs.clone(), Erased);
                    let expected = terms::testing::lean(rt, imp, &ir, args).unwrap();
                    let actual = calls::whnf(rt, term.clone(), ctx.clone(), ms.clone(), core.clone(), cs.clone(), Erased).unwrap();
                    let want = if nondep { var.borrow() } else { prop.borrow() };
                    assert!(terms::eq(rt, expected.borrow().ok().unwrap(), want, false).unwrap(), "Lean whnf, nondep = {nondep}");
                    assert!(terms::eq(rt, actual.borrow().ok().unwrap(), want, false).unwrap(), "native whnf, nondep = {nondep}");
                }
                rt.host.sync.end_declaration();
                rt.host.hs.end_declaration();
            });
        }).unwrap().join().unwrap();
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn whnf_reads_assignments_in_a_separate_metavariable_context() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            use super::super::metam::testing;
            super::super::set_imports(&["Lean".into()]);
            let mut layer = super::super::Meta::<Native>::load().expect("meta image");
            let mut elab = crate::elab::Elab::new(Native::new(crate::env::Store::empty(),
                crate::env::Env::new(Vec::new()), crate::info::Info::default()));
            let prop = elab.m.st.prop();
            let one = elab.m.st.lv.succ(crate::level::Level(0));
            let ty = elab.m.st.sort(one);
            let holes: Vec<_> = (0..256).map(|_| elab.m.new_mvar(ty, crate::meta::MKind::Natural)).collect();
            let E::MVar(id) = elab.m.st.get(holes[0]) else { unreachable!() };
            let bound = elab.m.st.bvar(0);
            let identity = elab.m.st.lam(crate::name::Name::ANON, crate::expr::BI::Default, ty, bound);
            let beta = elab.m.st.app(identity, prop);
            layer.rt.with_test_elab(&mut elab, |rt| {
                let ctx = lean_rt::calls::meta_context_default(rt).unwrap();
                let cctx = testing::core_context(rt, 1000);
                let env = super::super::env::environment(rt, crate::name::Name::ANON).unwrap().into_obj();
                let csref = testing::core_state(rt, env);
                let outer = testing::meta_state(rt, &[]);
                let saved = rt.host.sync.suspend();
                let inner = testing::meta_state(rt, &holes[..127]);
                let prefix = inner.borrow().get_owned().borrow().mctx().to_owned();
                let limit = state::write_back(rt, prefix.clone(), &holes[127..128]).unwrap();
                let full = state::write_back(rt, limit.clone(), &holes[128..]).unwrap();
                assert!(rt.host.sync.cheap_whnf_sync(prefix.borrow()));
                inner.borrow().modify(rt, |st| {
                    let mut st = st.into_mut();
                    st.set_mctx(full);
                    (st.into_obj(), ())
                }).unwrap();
                let m = MetaRefs::of(&ctx, &inner, &cctx, &csref);
                let name = handles::mvar_name(&mut rt.host, id);
                let term = lean_rt::calls::expr_mvar(rt, name.clone()).unwrap();
                let rhs = lean_expr(&mut rt.host, beta);
                inner.borrow().modify(rt, |st| {
                    let mut st = st.into_mut();
                    st.update_mctx(|mc| state::assign_expr(mc, name.borrow(), rhs));
                    (st.into_obj(), ())
                }).unwrap();
                // Assignments changed, but the engine still has all the declarations.
                assert!(m.cheap_whnf_sync(rt));
                state::resume(rt, saved);
                // The engine reserves all the indices, but only the reachable declarations
                // need importing. Count differences in the maps, even at matching counters.
                assert!(rt.host.sync.cheap_whnf_sync(prefix.borrow()));
                assert!(!rt.host.sync.cheap_whnf_sync(limit.borrow()));
                assert!(m.native(rt) && !m.cheap_whnf_sync(rt));
                let expected = lean_expr(&mut rt.host, prop);
                let reduce = |rt: &mut Rt<H<Native>>, method: &str| {
                    let f = rt.find_str(method).expect("WHNF entry point");
                    let f = rt.typed_fn::<_, Obj<IoResult<lean::Expr>>>(f);
                    rt.call_fn(f, (term.clone(), m.ctx, m.sref, m.cctx, m.csref, Erased))
                };
                for reduced in [
                    lean_rt::calls::whnf(rt, term.clone(), ctx.clone(), inner.clone(), cctx.clone(), csref.clone(), Erased),
                    lean_rt::calls::whnf_d(rt, term.clone(), m.ctx, m.sref, m.cctx, m.csref, Erased),
                    reduce(rt, "Lean.Meta.whnfR"),
                    reduce(rt, "Lean.Meta.whnfI"),
                    reduce(rt, "_private.Lean.Meta.WHNF.0.Lean.Meta.whnfCore.go"),
                    lean_rt::calls::whnf_core(rt, term.clone(), m.ctx, m.sref, m.cctx, m.csref, Erased),
                ] {
                    let value = reduced.unwrap().into_result().ok().expect("whnf");
                    assert!(terms::eq(rt, value.borrow(), expected.borrow(), false).unwrap());
                }
                let state = outer.borrow().get_owned();
                assert!(rt.host.sync.versions.last().unwrap().context().same(state.borrow().mctx()));
                assert!(rt.elab().m.assignment(id).is_none());
                rt.host.sync.end_declaration();
                rt.host.hs.end_declaration();
            });
        }).unwrap().join().unwrap();
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn infer_type_can_enter_a_binder_across_the_u32_boundary() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            use super::super::metam::testing;
            use lean_rt::calls;
            type Native = crate::meta::Meta;
            super::super::set_imports(&["Lean".into()]);
            let mut layer = super::super::Meta::<Native>::load().expect("meta image");
            let mut elab = crate::elab::Elab::new(Native::new(crate::env::Store::empty(), crate::env::Env::new(Vec::new()), Default::default()));
            let prop = elab.m.st.prop();
            let x = elab.m.n("x");
            let body = elab.m.st.bvar(0);
            let identity = elab.m.st.lam(x, crate::expr::BI::Default, prop, body);
            let arrow = elab.m.st.pi(x, crate::expr::BI::Default, prop, prop);
            layer.rt.with_test_elab(&mut elab, |rt| {
                let env = super::super::env::environment(rt, crate::name::Name::ANON).unwrap().into_obj();
                let cs = testing::core_state(rt, env);
                let mut core = testing::core_context(rt, 0).into_mut();
                core.set_curr_rec_depth(Obj::<Nat>::of_u64(u32::MAX as u64 - 1));
                let ctx = calls::meta_context_default(rt).unwrap();
                let ms = testing::meta_state(rt, &[]);
                let identity = lean_expr(&mut rt.host, identity);
                let arrow = lean_expr(&mut rt.host, arrow);
                let args = (identity, ctx, ms, core.into_obj(), cs, Erased);
                let imp = rt.find_str("Lean.Meta.inferTypeImp").unwrap();
                let imp = rt.typed_fn::<_, Obj<IoResult<lean::Expr>>>(imp);
                let expected = rt.call_fn(imp, args.clone()).unwrap();
                let (term, ctx, ms, core, cs, w) = args;
                let actual = calls::infer_type(rt, term, ctx, ms, core, cs, w).unwrap();
                for value in [expected, actual] {
                    let ty = value.borrow().ok().expect("a disabled limit permits the nested inference");
                    assert!(terms::eq(rt, ty, arrow.borrow(), true).unwrap());
                }
            });
        }).unwrap().join().unwrap();
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn infer_type_reports_nested_limits_at_the_callers_reference() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            use super::super::{frame, metam::testing};
            use crate::env::{Block, Const, Env, Hints, Kind, Store};
            use crate::modules::Exported;
            use lean_rt::calls;
            type Native = crate::meta::Meta;
            super::super::set_imports(&["Lean".into()]);
            let mut layer = super::super::Meta::<Native>::load().expect("meta image");
            let mut elab = crate::elab::Elab::new(Native::new(Store::empty(), Env::new(Vec::new()), Default::default()));
            let prop = elab.m.st.prop();
            let one = elab.m.st.lv.succ(crate::level::Level(0));
            let ty = elab.m.st.sort(one);
            let arrow = elab.m.st.pi(crate::name::Name::ANON, crate::expr::BI::Default, prop, prop);
            let alias = elab.m.n("Arrow");
            let kind = Kind::Def { value: arrow, hints: Hints::Abbrev, all: Block::Alone, partial: false };
            elab.m.add_const(Const { name: alias, lparams: vec![], ty, kind, unsafe_: false }, Exported::AsIs);
            let indirect = elab.m.st.cnst(alias, &[]);
            let mut axiom = |s, ty| {
                let name = elab.m.n(s);
                elab.m.add_const(Const { name, lparams: vec![], ty, kind: Kind::Axiom, unsafe_: false }, Exported::AsIs);
                elab.m.st.cnst(name, &[])
            };
            let p = axiom("p", prop);
            let f = axiom("f", arrow);
            let g = axiom("g", indirect);
            let direct = elab.m.st.app(f, p);
            let through_alias = elab.m.st.app(g, p);
            layer.rt.with_test_elab(&mut elab, |rt| {
                let env = super::super::env::environment(rt, crate::name::Name::ANON).unwrap().into_obj();
                let cs = testing::core_state(rt, env);
                let core = testing::core_context(rt, 1000);
                let ctx = calls::meta_context_default(rt).unwrap();
                let ms = testing::meta_state(rt, &[]);
                let imp = rt.find_str("Lean.Meta.inferTypeImp").unwrap();
                let imp = rt.typed_fn::<_, Obj<IoResult<lean::Expr>>>(imp);
                // Both applications infer their head. The second also unfolds its type in whnf.
                for (term, depth) in [(direct, 999), (through_alias, 998)] {
                    let term = lean_expr(&mut rt.host, term);
                    let mut at = core_at_depth(core.borrow(), depth).into_mut();
                    at.set_ref(Obj::<lean::Syntax>::atom(Obj::<lean::SourceInfo>::none_(), Obj::string_of("call-site")));
                    let at = at.into_obj();
                    let actual = calls::infer_type(rt, term.clone(), ctx.clone(), ms.clone(), at.clone(), cs.clone(), Erased).unwrap();
                    let expected = rt.call_fn(imp, (term.clone(), ctx.clone(), ms.clone(), at, cs.clone(), Erased)).unwrap();
                    for value in [expected, actual] {
                        let Err(error) = frame::ok_or_runtime(rt, value.borrow()).unwrap() else { panic!("expected maxRecDepth on the application head or its type") };
                        let crate::meta::RuntimeParts::Limit(crate::meta::RuntimeLimit::RecDepth, msg) = error.into_parts() else { panic!("expected maxRecDepth") };
                        assert_eq!(msg.reference().and_then(|r| r.atom_val()), Some("call-site"));
                    }
                    let deeper = core_at_depth(core.borrow(), depth - 1);
                    let actual = calls::infer_type(rt, term, ctx.clone(), ms.clone(), deeper, cs.clone(), Erased).unwrap();
                    let target = lean_expr(&mut rt.host, prop);
                    assert!(terms::eq(rt, actual.borrow().ok().expect("one more level suffices"), target.borrow(), true).unwrap());
                }
            });
        }).unwrap().join().unwrap();
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn fixed_transparency_queries_match_lean_and_preserve_the_callers_mode() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            use super::super::metam::testing;
            super::super::set_imports(&["Lean".into()]);
            let mut layer = super::super::Meta::<Native>::load().expect("meta image");
            let mut elab = crate::elab::Elab::new(Native::new(crate::env::Store::empty(),
                crate::env::Env::new(Vec::new()), crate::info::Info::default()));
            layer.rt.with_test_elab(&mut elab, |rt| {
                let context = lean_rt::calls::meta_context_default(rt).unwrap();
                let reference = testing::meta_state(rt, &[]);
                let prop = rt.elab().m.st.prop();
                let bound = rt.elab().m.st.bvar(0);
                let identity = rt.elab().m.st.lam(crate::name::Name::ANON, crate::expr::BI::Default, prop, bound);
                let beta = rt.elab().m.st.app(identity, prop);
                // `whnf` reads the Core state's environment and the Core context's limits.
                let core_ctx = testing::core_context(rt, 1000);
                let env = super::super::env::environment(rt, crate::name::Name::ANON).unwrap().into_obj();
                let core_state = testing::core_state(rt, env);
                for mode in 0..6u8 {
                    let keyed = lean_rt::calls::config_set_transparency(rt, mode, context.borrow().keyed_config().to_owned()).unwrap();
                    let mut ctx = context.clone().into_mut();
                    ctx.set_keyed_config(keyed.clone());
                    let ctx = ctx.into_obj();
                    macro_rules! check {
                        ($sig:ty, $mode:literal) => {
                            let ir = rt.ir_fn::<$sig>().unwrap();
                            for term in [prop, identity, beta] {
                                let term = lean_expr(&mut rt.host, term);
                                let expected = rt.call_ir_sig(ir, (term.clone(), ctx.borrow(), reference.borrow(), core_ctx.borrow(), core_state.borrow(), Erased)).unwrap();
                                let actual = whnf_of(rt, term.clone(), MetaRefs::of(&ctx, &reference, &core_ctx, &core_state), $mode).unwrap().ok().expect("small context");
                                let (Ok(expected), Ok(actual)) = (expected.into_result(), actual.into_result()) else { panic!("whnf threw") };
                                assert!(terms::eq(rt, expected.borrow(), actual.borrow(), false).unwrap());
                                assert_eq!(keyed.borrow().config().transparency(), mode);
                                assert_eq!(ctx.borrow().keyed_config().addr(), keyed.borrow().addr());
                                assert_eq!(rt.elab().m.transparency(), Transparency::Default);
                            }
                        };
                    }
                    check!(lean_rt::overrides::MetaWhnfD, 1);
                    check!(lean_rt::overrides::MetaWhnfR, 2);
                    check!(lean_rt::overrides::MetaWhnfI, 3);
                }
                rt.host.sync.end_declaration();
                rt.host.hs.end_declaration();
            });
        }).unwrap().join().unwrap();
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn searches_retain_the_found_handle_after_the_predicate_consumes_its_argument() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            super::super::set_imports(&["Lean".into()]);
            let mut layer = super::super::Meta::<Native>::load().expect("meta image");
            let mut elab = crate::elab::Elab::new(Native::new(crate::env::Store::empty(),
                crate::env::Env::new(Vec::new()), crate::info::Info::default()));
            layer.rt.with_test_elab(&mut elab, |rt| {
                lean_rt::prim! {
                    fn yes(_rt, _arg: Obj) -> Obj { Ok(Obj::scalar(1)) }
                }
                lean_rt::prim! {
                    fn found(_rt, _arg: Obj) -> Obj { Ok(Obj::scalar(0)) }
                }
                for (name, handler) in [("search_yes", yes::<H<Native>>()), ("search_found", found::<H<Native>>())] {
                    let f = rt.fun_id_of(Obj::<lean::Name>::of_str(name).borrow());
                    rt.fns[f as usize].kind = lean_rt::interp::Kind::prim(handler.imp, lean_rt::interp::Own::Typed(handler.sig));
                }
                let term = rt.elab().m.st.prop();
                let input = handles::term(&mut rt.host, term);
                for (name, ext) in [("search_yes", false), ("search_found", true)] {
                    let function = rt.find_str(name).unwrap();
                    let predicate = Obj::closure_of(function, 1, Vec::new());
                    let before = input.borrow().ref_count();
                    let result = find_of(rt, predicate.borrow(), input.borrow(), ext).unwrap();
                    assert!(result.borrow().erase().field(0).same(input.borrow().erase()));
                    drop(result);
                    assert_eq!(input.borrow().ref_count(), before);
                    drop(predicate);
                }
                drop(input);
                rt.host.hs.end_declaration();
            });
        }).unwrap().join().unwrap();
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn instantiation_ranges_keep_unchanged_terms_and_check_bounds() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            super::super::set_imports(&["Lean".into()]);
            let mut layer = super::super::Meta::<Native>::load().expect("meta image");
            let mut elab = crate::elab::Elab::new(Native::new(crate::env::Store::empty(), crate::env::Env::new(Vec::new()), crate::info::Info::default()));
            layer.rt.with_test_elab(&mut elab, |rt| {
                let locals: Vec<Obj<lean::Expr>> = ["x", "y", "z"].into_iter()
                    .map(|text| lean_rt::calls::expr_fvar(rt, lean_rt::name::mk_str(lean_rt::name::mk_str(Obj::<lean::Name>::anonymous_impl(), "range"), text)).unwrap())
                    .collect();
                let values = Obj::array_of(locals.iter().cloned());
                // `instantiateRange` (`instantiateRevRange` when `rev`) of term `e` by `values[begin..end]`.
                let inst_range_of = |rt: &mut Rt<H<Native>>, e: Ref<'_, lean::Expr>, begin: usize, end: usize, rev: bool| {
                    let (begin, end) = (Obj::<Nat>::small(begin), Obj::<Nat>::small(end));
                    inst_range(rt, e, begin.borrow(), end.borrow(), values.borrow(), rev)
                };
                let zero = rt.elab().m.st.bvar(0);
                let one = rt.elab().m.st.bvar(1);
                let app = rt.elab().m.st.app(one, zero);
                let prop = rt.elab().m.st.prop();
                let bound = rt.elab().m.st.lam(crate::name::Name::ANON, crate::expr::BI::Default, prop, one);
                let closed = rt.elab().m.st.lam(crate::name::Name::ANON, crate::expr::BI::Default, prop, zero);
                let closed_term = lean_expr(&mut rt.host, closed);
                for term in [zero, app, bound, closed] {
                    let term = lean_expr(&mut rt.host, term);
                    let range = handles::expr_range(rt, term.borrow().erase()).unwrap();
                    assert_eq!(range, (handles::expr_data(rt, term.borrow().erase()).unwrap() >> 44) as u32);
                    for start in 0..=range + 1 {
                        let start = Obj::<Nat>::small(start as usize);
                        // A shift by nothing, or of the bound variables past the range, keeps the term.
                        for (lower, delta) in [(false, 0), (true, 0), (false, 1)] {
                            let delta_nat = Obj::<Nat>::small(delta);
                            let result = if lower { lower_loose_of(rt, term.borrow(), start.borrow(), delta_nat.borrow()) }
                                else { lift_loose_of(rt, term.borrow(), start.borrow(), delta_nat.borrow()) }.unwrap();
                            if delta == 0 || start.borrow().small().unwrap() >= range as usize { assert_eq!(result.borrow().addr(), term.borrow().addr()); }
                        }
                    }
                    for begin in 0..=locals.len() {
                        for end in begin..=locals.len() {
                            for rev in [false, true] {
                                let result = inst_range_of(rt, term.borrow(), begin, end, rev).unwrap();
                                if begin == end || term.borrow().addr() == closed_term.borrow().addr() { assert_eq!(result.borrow().addr(), term.borrow().addr()); }
                            }
                        }
                    }
                }
                let closed_object = lean_rt::calls::expr_const(rt, Obj::<lean::Name>::of_str("closedObject"), Obj::list_of(std::iter::empty())).unwrap();
                let before = rt.elab().m.st.ex.local_len();
                assert!(!has_loose_bvar_of(rt, closed_object.borrow(), Obj::<Nat>::small(0).borrow()).unwrap());
                for lower in [false, true] {
                    let (s, d) = (Obj::<Nat>::small(0), Obj::<Nat>::small(1));
                    let result = if lower { lower_loose_of(rt, closed_object.borrow(), s.borrow(), d.borrow()) }
                        else { lift_loose_of(rt, closed_object.borrow(), s.borrow(), d.borrow()) }.unwrap();
                    assert_eq!(result.borrow().addr(), closed_object.borrow().addr());
                }
                assert_eq!(rt.elab().m.st.ex.local_len(), before);
                let typed: Vec<Ref<lean::Expr>> = locals.iter().map(|l| l.borrow()).collect();
                let closed_local = inst_go(rt, typed[0], &typed[1..], false).unwrap();
                assert_eq!(closed_local.borrow().addr(), locals[0].borrow().addr());
                assert!(inst_range_of(rt, closed_term.borrow(), 2, 1, false).is_err());
                assert!(inst_range_of(rt, closed_term.borrow(), 0, 4, true).is_err());
                rt.host.hs.end_declaration();
            });
        }).unwrap().join().unwrap();
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn wide_bound_variable_indices_and_shifts_cannot_wrap() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            super::super::set_imports(&["Lean".into()]);
            let mut layer = super::super::Meta::<Native>::load().expect("meta image");
            let mut elab = crate::elab::Elab::new(Native::new(crate::env::Store::empty(), crate::env::Env::new(Vec::new()), crate::info::Info::default()));
            layer.rt.with_test_elab(&mut elab, |rt| {
                let zero = terms::mk_bvar(rt, 0).unwrap();
                let native_zero = rt.elab().m.st.bvar(0);
                let external_zero = lean_expr(&mut rt.host, native_zero);
                let wide = 1usize << 32;
                let heap = Obj::<Nat>::of_big(num_bigint::BigInt::from(u64::MAX) + 1u32);
                let nat = Obj::<Nat>::small;
                for term in [zero, external_zero] {
                    let term = term.borrow();
                    for index in [nat(wide), heap.clone()] {
                        assert!(!has_loose_bvar_of(rt, term, index.borrow()).unwrap());
                        let lowered = lower_loose_of(rt, term, nat(0).borrow(), index.borrow()).unwrap();
                        assert!(lowered.borrow().same(term));
                    }
                    assert!(lift_loose_of(rt, term, nat(0).borrow(), nat(wide).borrow()).is_err());
                    let boxed = lift_loose_of(rt, term, nat(0).borrow(), heap.borrow()).unwrap();
                    assert!(boxed.borrow().same(term));
                    assert!(lift_loose_of(rt, term, nat(0).borrow(), nat(MAX_BVAR_RANGE as usize).borrow()).is_err());
                    let unchanged = lift_loose_of(rt, term, nat(wide).borrow(), nat(1).borrow()).unwrap();
                    assert!(unchanged.borrow().same(term));
                }
                let mut invalid = Obj::ctor(tags::BVAR as u8, [Obj::scalar(wide)], 8);
                invalid.set_scalar_field::<u64>(1, 0, 1 << 44);
                assert!(matches!(handles::to_expr(&mut rt.host, invalid.borrow()), Err(Trap(message)) if message == "too many bound variables"));
                let invalid = invalid.borrow().downcast::<lean::Expr>().expect("a bound variable");
                assert!(!terms::has_loose_bvar(rt, invalid, 0).unwrap());
                assert!(terms::lift(rt, invalid, 0, 1).unwrap().borrow().same(invalid));
                rt.host.hs.end_declaration();
            });
        }).unwrap().join().unwrap();
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn local_queries_match_lean_for_variables_and_opaque_lets() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            use super::super::metam::testing;
            super::super::set_imports(&["Lean".into()]);
            let mut layer = super::super::Meta::<Native>::load().expect("meta image");
            let mut elab = crate::elab::Elab::new(Native::new(crate::env::Store::empty(), crate::env::Env::new(Vec::new()), crate::info::Info::default()));
            let prop = elab.m.st.prop();
            let one = elab.m.st.lv.succ(crate::level::Level(0));
            let ty = elab.m.st.sort(one);
            let mut locals = Vec::new();
            for i in 0..96 {
                let name = elab.m.st.names.of(&format!("locals.x{i}"));
                locals.push(elab.m.push_local(name, ty, if i % 2 == 0 { None } else { Some(prop) }, crate::expr::BI::Default, true));
            }
            layer.rt.with_test_elab(&mut elab, |rt| {
                let native_lctx = rt.elab().m.lctx();
                let lctx = state::lean_lctx(rt, native_lctx).unwrap();
                let mut context = lean_rt::calls::meta_context_default(rt).unwrap().into_mut();
                context.set_lctx(lctx.clone());
                let context = context.into_obj();
                // Lean's own code throughout: the getter and its reduced-arity variant it calls.
                for name in ["Lean.FVarId.getType", "Lean.FVarId.getType._redArg"] {
                    let f = super::super::fun(rt, name);
                    rt.fns[f as usize].kind = lean_rt::interp::Kind::Ir;
                    rt.fns[f as usize].host = false;
                }
                let core_ctx = testing::core_context(rt, 0);
                let env = super::super::env::environment(rt, crate::name::Name::ANON).unwrap().into_obj();
                let core_state = testing::core_state(rt, env);
                let meta_state = testing::meta_state(rt, &[]);
                let ir = rt.ir_fn::<lean_rt::overrides::FVarIdGetType>().unwrap();
                for e in locals {
                    let e = lean_expr(&mut rt.host, e);
                    let ExprView::Fvar(var) = e.borrow().view(rt).unwrap() else { unreachable!("the local") };
                    let id = var.fvar_id(rt).unwrap();
                    let decl = super::super::phm::id_value(lctx.borrow().fvar_id_to_decl(), id).expect("local lookup");
                    let decl_id = match decl.view() {
                        lean::LocalDeclView::Cdecl(d) => d.fvar_id(),
                        lean::LocalDeclView::Ldecl(d) => d.fvar_id(),
                    };
                    assert_eq!(decl_id.addr(), id.addr());
                    let expected = rt.call_ir_sig(ir, (id.to_owned(), context.borrow(), meta_state.borrow(), core_ctx.borrow(), core_state.borrow(), Erased)).unwrap();
                    let actual = fvar_type_of(rt, id, context.borrow(), core_ctx.borrow(), core_state.borrow()).unwrap();
                    let (Ok(expected), Ok(actual)) = (expected.into_result(), actual.into_result()) else { panic!("FVarId.getType threw") };
                    assert!(terms::eq(rt, expected.borrow(), actual.borrow(), false).unwrap());
                }
            });
        }).unwrap().join().unwrap();
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn system_check_matches_lean_at_heartbeat_boundaries_and_cancellation() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            use super::super::metam::testing;
            super::super::set_imports(&["Lean".into()]);
            let mut layer = super::super::Meta::<Native>::load().expect("meta image");
            let rt = &mut layer.rt;
            let module = Obj::<lean_rt::view::Str>::string_of("transform");
            let base = testing::core_context(rt, 0);
            let core_state = testing::core_state(rt, Obj::scalar(0));
            let ir = rt.ir_fn::<lean_rt::overrides::CoreCheckSystem>().unwrap();
            let saved_beats = lean_rt::obj::heartbeats();
            for cancel in 0..3 {
                let token = lean_rt::calls::cancel_token_new(rt, Erased).unwrap();
                if cancel == 2 {
                    lean_rt::calls::cancel_token_set(rt, token.borrow(), Erased).unwrap();
                }
                let tk = if cancel == 0 { Obj::none() } else { Obj::some(token.clone()) };
                for (init, max, now) in [(0, 0, 1000), (0, 100, 99), (0, 100, 100), (0, 100, 101), (100, 100, 200), (100, 100, 201), (1000, 1, 1)] {
                    let mut ctx = base.clone().into_mut();
                    ctx.update_to_cold(|cold| {
                        let mut cold = cold.into_mut();
                        cold.set_init_heartbeats(Obj::<Nat>::small(init));
                        cold.set_max_heartbeats(Obj::<Nat>::small(max));
                        cold.set_cancel_tk(tk.clone());
                        cold.into_obj()
                    });
                    let ctx = ctx.into_obj();
                    lean_rt::obj::set_heartbeats(now);
                    let expected = rt.call_ir_sig(ir, (module.clone(), ctx.borrow(), core_state.borrow(), Erased)).unwrap();
                    lean_rt::obj::set_heartbeats(now);
                    let exclusive = ctx.is_exclusive();
                    let actual = check_system_of(rt, Ok(module.borrow()), ctx.borrow(), core_state.borrow()).unwrap().unwrap_or_else(|| Obj::<IoResult<Any>>::ok(Obj::scalar(0)));
                    assert_eq!(ctx.is_exclusive(), exclusive, "checkSystem retained its caller's context");
                    let at = format!("cancel {cancel}, init {init}, max {max}, now {now}");
                    match (expected.into_result(), actual.into_result()) {
                        (Ok(e), Ok(a)) => assert_eq!(e.borrow().addr(), a.borrow().addr(), "{at}"),
                        (Err(e), Err(a)) => assert_eq!(e.borrow().tag(), a.borrow().tag(), "{at}"),
                        _ => panic!("checkSystem's outcome differs: {at}"),
                    }
                }
            }
            lean_rt::obj::set_heartbeats(saved_beats);
        }).unwrap().join().unwrap();
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn transparency_hierarchy_equals_lean_across_local_reducibility_changes() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            use super::super::metam::testing;
            super::super::set_imports(&["Lean".into()]);
            let mut layer = super::super::Meta::<Native>::load().expect("meta image");
            let mut elab = crate::elab::Elab::new(Native::new(crate::env::Store::empty(), crate::env::Env::new(Vec::new()), crate::info::Info::default()));
            layer.rt.with_test_elab(&mut elab, |rt| {
                let n = rt.elab().n("Reducibility.fixture");
                let name = super::super::syntax::lean_name_owned(&mut rt.host, n);
                let prop = rt.elab().m.st().prop();
                let ty = lean_expr(&mut rt.host, prop);
                let cv = Obj::<lean::ConstantVal>::new(name.clone(), Obj::list_of(std::iter::empty()), ty);
                let info = Obj::<lean::ConstantInfo>::axiom_info(Obj::<lean::AxiomVal>::new(cv, false));
                let env = super::super::env::environment(rt, crate::name::Name::ANON).unwrap().into_obj();
                let core_ctx = testing::core_context(rt, 0);
                let f = super::super::fun(rt, "Lean.Meta.canUnfoldDefault");
                rt.fns[f as usize].kind = lean_rt::interp::Kind::Ir;
                rt.fns[f as usize].host = false;
                let ir = rt.ir_fn::<lean_rt::overrides::MetaCanUnfoldDefault>().unwrap();
                for status in [crate::info::Red::Reducible, crate::info::Red::Semireducible, crate::info::Red::Irreducible,
                    crate::info::Red::ImplicitReducible, crate::info::Red::InstanceReducible] {
                    let env = lean_rt::calls::set_reducibility_status_core(rt, env.clone(), name.clone(), status as u8, 1, Obj::<lean::Name>::anonymous_impl()).unwrap();
                    let state = testing::core_state(rt, env);
                    for mode in 0..6u8 {
                        let mut cfg = Obj::ctor(0, [], 32);
                        cfg.set_scalar_field::<u8>(0, 9, mode);
                        let cfg = cfg.borrow().downcast::<lean::MetaConfig>().expect("a Meta.Config").to_owned();
                        let expected = rt.call_ir_sig(ir, (cfg.borrow(), info.borrow(), core_ctx.borrow(), state.borrow(), Erased)).unwrap();
                        let actual = can_unfold_default_of(rt, cfg.borrow(), info.borrow(), state.borrow()).unwrap();
                        let (Ok(expected), Ok(actual)) = (expected.into_result(), actual.into_result()) else { panic!("canUnfoldDefault threw") };
                        assert_eq!(actual.borrow().unbox(), expected.borrow().unbox(), "{status:?}, mode {mode}");
                    }
                }
            });
        }).unwrap().join().unwrap();
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn projection_queries_follow_immutable_environment_versions() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            super::super::set_imports(&["Lean".into()]);
            let mut layer = super::super::Meta::<Native>::load().expect("meta image");
            let mut elab = crate::elab::Elab::new(Native::new(crate::env::Store::empty(), crate::env::Env::new(Vec::new()), crate::info::Info::default()));
            layer.rt.with_test_elab(&mut elab, |rt| {
                let env = super::super::env::environment(rt, crate::name::Name::ANON).unwrap().into_obj();
                let dotted = |c: &str| lean_rt::name::mk_str(Obj::<lean::Name>::of_str("ProjectionQuery"), c);
                let (projection, ctor) = (dotted("field"), dotted("mk"));
                let extended = lean_rt::calls::add_projection_fn_info(rt, env.clone(), projection.clone(), ctor, Obj::<Nat>::small(2), Obj::<Nat>::small(1), true).unwrap();
                let ir = rt.ir_fn::<lean_rt::overrides::EnvironmentGetProjectionFnInfo>().unwrap();
                for source in [&env, &env, &extended, &extended, &env, &extended] {
                    let expected = rt.call_ir_sig(ir, (source.clone(), projection.clone())).unwrap();
                    // Through the runtime's dispatch, which runs the native replacement as Lean code calls it.
                    let actual = lean_rt::calls::get_projection_fn_info(rt, source.clone(), projection.clone()).unwrap();
                    let (expected, actual) = (expected.borrow().get().map(|i| i.addr()), actual.borrow().get().map(|i| i.addr()));
                    assert_eq!(expected, actual);
                    assert_eq!(actual.is_none(), source.borrow().addr() == env.borrow().addr());
                }
                rt.host.reducibility.clear();
            });
        }).unwrap().join().unwrap();
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn instantiate_mvars_core_returns_the_expression_and_compressed_context() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            type Context = Obj<lean::MetavarContext>;
            type Term = Obj<lean::Expr>;
            type ResultPair = Obj<Prod<lean::Expr, lean::MetavarContext>>;
            super::super::set_imports(&["Lean".into()]);
            let mut layer = super::super::Meta::<Native>::load().expect("meta image");
            let mut elab = crate::elab::Elab::new(Native::new(crate::env::Store::empty(), crate::env::Env::new(Vec::new()), Default::default()));
            let prop = elab.m.st.prop();
            let level = elab.m.st.lv.succ(crate::level::Level(0));
            let ty = elab.m.st.sort(level);
            let holes = [0, 1].map(|_| elab.m.new_mvar(ty, crate::meta::MKind::Natural));
            let ids = holes.map(|var| match elab.m.st.get(var) { E::MVar(id) => id, _ => unreachable!() });
            layer.rt.with_test_elab(&mut elab, |rt| {
                let initial = state::initial(rt, &holes).unwrap();
                let [x, y] = ids.map(|id| handles::mvar_name(&mut rt.host, id));
                let a = lean_rt::calls::expr_mvar(rt, x.clone()).unwrap();
                let b = lean_rt::calls::expr_mvar(rt, y.clone()).unwrap();
                let value = lean_expr(&mut rt.host, prop);
                let one = state::assign_expr(initial.clone(), x.borrow(), b.clone());
                let two = state::assign_expr(one.clone(), y.borrow(), value.clone());
                let imp = rt.find_str("Lean.instantiateMVarsCore").unwrap();
                let imp = rt.typed_fn::<(Context, Term), ResultPair>(imp);
                let run = rt.find_str("Lean.instantiateMVarsCore._lam_0").unwrap();
                let run = rt.typed_fn::<(Context, Term, Erased, Erased), ResultPair>(run);
                let ir = rt.ir_fn::<lean_rt::overrides::InstantiateMVarsCoreST>().unwrap();
                for (mc, term, expected) in [
                    (&initial, &a, &a), (&one, &a, &b), (&two, &a, &value),
                    (&two, &value, &value), (&initial, &a, &a),
                ] {
                    let reference = rt.call_ir_sig(ir, (mc.clone(), term.clone(), Erased, Erased)).unwrap();
                    for output in [
                        rt.call_fn(imp, (mc.clone(), term.clone())).unwrap(),
                        rt.call_fn(run, (mc.clone(), term.clone(), Erased, Erased)).unwrap(),
                    ] {
                        assert!(terms::eq(rt, output.borrow().fst(), expected.borrow(), true).unwrap());
                        for id in [&x, &y] {
                            let lookup = |p: &ResultPair| super::super::phm::id_value(p.borrow().snd().e_assignment(), id.borrow()).map(|e| e.to_owned());
                            match (lookup(&reference), lookup(&output)) {
                                (None, None) => {}
                                (Some(a), Some(b)) => assert!(terms::eq(rt, a.borrow(), b.borrow(), true).unwrap()),
                                _ => panic!("different assignment domains"),
                            }
                        }
                    }
                }
            });
        }).unwrap().join().unwrap();
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn application_array_fold_equals_lean_on_objects_and_native_handles() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            super::super::set_imports(&["Lean".into()]);
            let mut layer = super::super::Meta::<Native>::load().expect("meta image");
            let mut elab = crate::elab::Elab::new(Native::new(crate::env::Store::empty(), crate::env::Env::new(Vec::new()), crate::info::Info::default()));
            let prop = elab.m.st().prop();
            layer.rt.with_test_elab(&mut elab, |rt| {
                let ir = rt.ir_fn::<lean_rt::overrides::MkAppN>().unwrap();
                let head = lean_expr(&mut rt.host, prop);
                for n in 0..=3 {
                    let args = Obj::array_of(std::iter::repeat_n(head.clone(), n));
                    let mut expected_head = head.clone();
                    for _ in 0..3 {
                        let expected = rt.call_ir_sig(ir, (expected_head.clone(), args.borrow())).unwrap();
                        let actual = mk_app_n_of(rt, expected_head, args.borrow()).unwrap();
                        assert!(terms::eq(rt, expected.borrow(), actual.borrow(), true).unwrap());
                        assert_eq!(handles::expr_data(rt, expected.borrow().erase()).unwrap(), handles::expr_data(rt, actual.borrow().erase()).unwrap());
                        expected_head = expected;
                    }
                }
            });
        }).unwrap().join().unwrap();
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn whnf_unchanged_respects_at_matcher_and_reducibility_updates() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            use super::super::metam::testing;
            super::super::set_imports(&["Lean".into()]);
            let mut layer = super::super::Meta::<Native>::load().expect("meta image");
            let mut st = crate::env::Store::empty();
            let prop = st.prop();
            let zero_name = st.names.of("Zero.zero");
            let pat_name = st.names.of("Test.matchPatDef");
            let red_name = st.names.of("Test.redTargetDef");
            let def = |name| crate::env::Const {
                name,
                lparams: Vec::new(),
                ty: prop,
                unsafe_: false,
                kind: crate::env::Kind::Def {
                    value: prop,
                    hints: crate::env::Hints::Regular(1),
                    all: crate::env::Block::Alone,
                    partial: false,
                },
            };
            // Imported definitions (index < imported_len), matching the `whnf_unchanged` fast path.
            let native_env = crate::env::Env::new(vec![def(zero_name), def(pat_name), def(red_name)]);
            let mut info = crate::info::Info::default();
            info.match_patterns.insert(pat_name);
            let mut elab = crate::elab::Elab::new(Native::new(st, native_env, info));
            let zero_expr = elab.m.st().cnst(zero_name, &[]);
            let pat_expr = elab.m.st().cnst(pat_name, &[]);
            let red_expr = elab.m.st().cnst(red_name, &[]);
            let prop_expr = elab.m.st().prop();
            let module = elab.module;

            layer.rt.with_test_elab(&mut elab, |rt| {
                let context = lean_rt::calls::meta_context_default(rt).unwrap();
                let reference = testing::meta_state(rt, &[]);
                let core_ctx = testing::core_context(rt, 1000);
                let env = super::super::env::environment(rt, module).unwrap().into_obj();
                let core_state = testing::core_state(rt, env.clone());
                let prop_lean = lean_expr(&mut rt.host, prop_expr);

                // 1. `canUnfoldPredicateConfig == .atMatcher` must bypass `whnf_unchanged` and unfold
                //    `Zero.zero` and `@[match_pattern]` definitions even at `.reducible`/`.instances`/`.none`.
                for mode in [2u8, 3u8, 4u8] {
                    let keyed_default = lean_rt::calls::config_set_transparency(rt, mode, context.borrow().keyed_config().to_owned()).unwrap();
                    let mut cfg_at = keyed_default.borrow().config().to_owned().into_mut();
                    cfg_at.set_can_unfold_predicate_config(1);
                    let mut keyed_at = keyed_default.clone().into_mut();
                    keyed_at.set_config(cfg_at.into_obj());
                    keyed_at.set_key(keyed_default.borrow().key() | (1u64 << 23));
                    let keyed_at = keyed_at.into_obj();

                    let mut ctx_default = context.clone().into_mut();
                    ctx_default.set_keyed_config(keyed_default);
                    let ctx_default = ctx_default.into_obj();

                    let mut ctx_at = context.clone().into_mut();
                    ctx_at.set_keyed_config(keyed_at);
                    let ctx_at = ctx_at.into_obj();

                    let m_default = MetaRefs::of(&ctx_default, &reference, &core_ctx, &core_state);
                    let m_at = MetaRefs::of(&ctx_at, &reference, &core_ctx, &core_state);
                    for term in [zero_expr, pat_expr] {
                        let term_lean = lean_expr(&mut rt.host, term);
                        // Without `.atMatcher`, semireducible defs stay unreduced.
                        let unreduced = whnf_of(rt, term_lean.clone(), m_default, mode).unwrap().ok().expect("small context").into_result().ok().expect("whnf ok");
                        assert!(terms::eq(rt, unreduced.borrow(), term_lean.borrow(), false).unwrap(), "default mode {mode}");
                        // With `.atMatcher`, `whnf_unchanged` must return `None` and `whnf_of` must unfold.
                        assert!(whnf_unchanged(rt, term_lean.borrow(), m_at, mode).unwrap().is_none(), "atMatcher whnf_unchanged mode {mode}");
                        let meta_args = super::super::metam::MetaArgs {
                            ctx: ctx_at.borrow(), state: reference.borrow(), core_ctx: core_ctx.borrow(), core_state: core_state.borrow(),
                        };
                        assert!(!discr_step_unchanged(rt, term_lean.borrow(), meta_args).unwrap(), "atMatcher discr_step_unchanged mode {mode}");
                        let unfolded = whnf_of(rt, term_lean.clone(), m_at, mode).unwrap().ok().expect("small context").into_result().ok().expect("whnf ok");
                        assert!(terms::eq(rt, unfolded.borrow(), prop_lean.borrow(), false).unwrap(), "atMatcher whnf_of mode {mode}");
                    }
                }

                // 2. Native `info.red` override (e.g. `in_equation_view`) must bypass `whnf_unchanged`.
                let red_lean = lean_expr(&mut rt.host, red_expr);
                let red_name_lean = super::super::syntax::lean_name_owned(&mut rt.host, red_name);
                let m_base = MetaRefs::of(&context, &reference, &core_ctx, &core_state);
                assert_eq!(reducibility_status_cached(rt, env.borrow(), red_name_lean.borrow()).unwrap(), 1);
                let unreduced = whnf_of(rt, red_lean.clone(), m_base, 2).unwrap().ok().expect("small context").into_result().ok().expect("whnf ok");
                assert!(terms::eq(rt, unreduced.borrow(), red_lean.borrow(), false).unwrap());

                rt.elab().m.info_mut().red.insert(red_name, crate::info::Red::Reducible);
                assert!(whnf_unchanged(rt, red_lean.borrow(), m_base, 2).unwrap().is_none());
                let unfolded = whnf_of(rt, red_lean.clone(), m_base, 2).unwrap().ok().expect("small context").into_result().ok().expect("whnf ok");
                assert!(terms::eq(rt, unfolded.borrow(), prop_lean.borrow(), false).unwrap());
                rt.elab().m.info_mut().red.remove(&red_name);

                // 3. In-place extension state updates on the same `env` pointer (logged records / `BuiltStateStamp`)
                //    must invalidate `rt.host.reducibility`.
                assert_eq!(reducibility_status_cached(rt, env.borrow(), red_name_lean.borrow()).unwrap(), 1);
                let env_addr = env.borrow().addr();
                let mod_str = rt.elab().m.st_ref().names.display(module).to_string();
                super::super::log_record(|| mod_str.clone(), &crate::record::Record::Reducibility {
                    name: red_name,
                    status: "reducible".to_string(),
                    scope: None,
                }, 0);
                assert_eq!(env.borrow().addr(), env_addr);
                assert_eq!(reducibility_status_cached(rt, env.borrow(), red_name_lean.borrow()).unwrap(), 0);

                rt.host.reducibility.clear();
                rt.host.sync.end_declaration();
                rt.host.hs.end_declaration();
            });
        }).unwrap().join().unwrap();
    }
}
