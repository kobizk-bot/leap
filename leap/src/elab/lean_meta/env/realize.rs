//! Declaration-time environments for Lean's generic realization cache.
#![forbid(unsafe_code)]
use super::*;

#[path = "realize/reader.rs"]
pub(in crate::elab::lean_meta) mod reader;
use std::rc::{Rc, Weak};
use lean_rt::typed::Arg as _;

pub(in crate::elab::lean_meta) const K_MODULES: usize = 15;
const SCOPE_BITS: usize = 32;
const EPOCH_MASK: usize = (1 << SCOPE_BITS) - 1;
pub(super) const FROZEN: usize = 1 << 63;
pub(in crate::elab::lean_meta) const BOOTSTRAP_CONTEXT: usize = ESCAPED_CONTEXT - 1;

/// A kept query's answer ([`Scopes::keep_query`]): a word, or a Lean object it holds.
#[derive(Clone)]
pub(super) enum Kept {
    Word(u64),
    Object(State),
}

#[derive(Default)]
pub(super) struct Scopes {
    contexts: Vec<Weak<Context>>,
    /// Only contexts filled by this job can contain answers from its
    /// private suffix. Slot reuse within a job is harmless on invalidation.
    reader_answers: rustc_hash::FxHashSet<usize>,
    free_contexts: Vec<usize>,
    expired: Rc<std::cell::RefCell<Vec<usize>>>,
    retired: Rc<std::cell::RefCell<Vec<Rc<Context>>>>,
    imported: FxHashMap<u32, State>,
    /// Only `RealizationContext.realizeMapRef` cells can be read as a
    /// memo table. Keep their identities valid until their contexts retire.
    memo_cells: FxHashMap<usize, (State, std::sync::Arc<()>)>,
    /// The import roots programs' `importModules` made, by their imports ([`ImportKey`]): kept for the process.
    import_roots: FxHashMap<ImportKey, Rc<Context>>,
    /// Lean's persistent `localRealizationCtxMap`, shared by every consumer of this environment.
    declared: Option<State>,
    pub(super) active: usize,
    invocation: usize,
    next_invocation: usize,
    objects: super::super::handles::Objects,
    native_options: Option<NativeOptions>,
    /// Constant lookups answered in frozen contexts (`lookup_constant`), by context, environment epoch, exporting
    /// view and name: the constant (retained) or none. A context does not change once frozen; its answers go when its
    /// slot expires.
    lookups: FxHashMap<(usize, usize, bool, u32), Option<State>>,
    /// Answers of the read-only extension queries in frozen contexts (`env::kept_query`), by context, environment
    /// epoch, frozen extension versions, exporting view, query, extension, name and the query's other input: the
    /// answer, and whether it is a Lean object (retained).
    queries: FxHashMap<QueryKey, Kept>,
}

pub(super) type QueryKey = (usize, usize, usize, usize, bool, u8, usize, u32, u64);

struct NativeOptions {
    source: State,
    value: crate::meta::Opts,
}

struct ContextBody {
    native: std::sync::Arc<crate::meta::realize::Environment>,
    records: super::super::Records,
    realizations_enabled: crate::elab::PersistentMap<Name, usize>,
    realization_barriers: Vec<std::sync::Arc<Vec<Name>>>,
    view: View,
    epoch: usize,
}

struct Context {
    module: Name,
    module_file: bool,
    body: std::cell::RefCell<Option<ContextBody>>,
    template: State,
    /// Whether the context's extensions have their imported states: all but an import root's that a program's
    /// `importModules` made without `loadExts`, whose extensions have their initial states, as Lean's do.
    extensions_loaded: bool,
    /// The extension states built in the context because its view lacks them, by extension index: its view and
    /// records are frozen, so each is built once.
    built: std::cell::RefCell<FxHashMap<usize, State>>,
    /// The extension view the last lookup in the context left, which the next starts from ([`with_query_scope`]):
    /// a lookup logs no records, so the states it built are the context's.
    query_view: std::cell::RefCell<Option<View>>,
    /// The `const2ModIdx` of the context's module, materialized once (`context_const2modidx`): Lean code borrows its
    /// fields as long as the context lives.
    const2modidx: std::cell::OnceCell<State>,
    /// The 4 import layer IDs computed once for this context's immutable view, reused even across non-query scopes.
    cached_layers: std::cell::Cell<Option<[usize; 4]>>,
    _slot: ContextSlot,
}

impl Context {
    fn body(&self) -> std::cell::Ref<'_, ContextBody> {
        std::cell::Ref::map(self.body.borrow(), |b| b.as_ref().expect("frozen realization context"))
    }
}

struct ContextSlot {
    id: usize,
    /// The numeric slot can be reused after a rollback.
    identity: std::sync::Arc<()>,
    expired: Rc<std::cell::RefCell<Vec<usize>>>,
}

impl Drop for ContextSlot {
    fn drop(&mut self) { self.expired.borrow_mut().push(self.id); }
}

/// Native-backed environment fields retain their declaration-time context. Finalizers enqueue their roots;
/// releasing the context's Lean values runs outside the runtime's external-object finalization walk.
pub(super) struct Root {
    pub(super) id: usize,
    context: Option<Rc<Context>>,
    const2modidx: std::cell::OnceCell<State>,
    retired: Option<Rc<std::cell::RefCell<Vec<Rc<Context>>>>>,
    retired_objects: Option<Rc<std::cell::RefCell<Vec<State>>>>,
}

impl Root {
    pub(super) fn current(retired_objects: Rc<std::cell::RefCell<Vec<State>>>) -> Self {
        Self { id: 0, context: None, const2modidx: std::cell::OnceCell::new(), retired: None, retired_objects: Some(retired_objects) }
    }
}

impl Drop for Root {
    fn drop(&mut self) {
        if let (Some(ctx), Some(retired)) = (self.context.take(), self.retired.as_ref()) {
            retired.borrow_mut().push(ctx);
        }
        if let (Some(map), Some(retired)) = (self.const2modidx.take(), self.retired_objects.as_ref()) {
            retired.borrow_mut().push(map);
        }
    }
}

impl lean_rt::containers::ExternalKind for Root {
    const KIND: usize = K_MODULES;
}

/// The persistent extension (`PersistentEnvExtension`) of each extension taking the module's records, with the record
/// revision its states hold them through.
pub(in crate::elab::lean_meta) type Applied = FxHashMap<usize, (State, usize)>;

/// The extension view's states and logs, copied on write: a saved view shares them with the current one until
/// either changes.
#[derive(Clone, Default)]
pub(super) struct View {
    selection: Selection,
    declared: Option<State>,
    base: ExtensionStates,
    envs: FxHashMap<u32, State>,
    forwarded_prefix: Option<usize>,
    forwarded_exts: Option<State>,
    consts: FxHashMap<u32, (super::ConstVersion, State)>,
    dependency_layer: usize,
    layers_ready: bool,
    scoped_dependency_layer: usize,
    scoped_entries_layer: usize,
    entries_layer: usize,
    applied: Shared<Applied>,
    found: super::Found,
    found_imported: super::Found,
    found_imported_public: super::Found,
    checked_env: Option<CheckedEnvironment>,
    record_layers: Shared<super::RecordLayers>,
    layered_bases: Shared<FxHashMap<usize, (State, usize, usize)>>,
}

/// The binding history, import order, and scope changes of a view. Layer
/// indices and materialized lookups are private to the reading runtime.
#[derive(Clone, Default)]
pub(super) struct Selection {
    current_epoch: usize,
    frames_epoch: usize,
    added_at: BoundConstants,
    main_module: Option<ModuleId>,
    order: crate::shared::Shared<Vec<(ModuleId, bool)>>,
    scope_log: Shared<Vec<ScopeOp>>,
    scope_seen: Shared<FxHashMap<usize, usize>>,
    initial: Shared<rustc_hash::FxHashSet<usize>>,
    replay_local: Shared<rustc_hash::FxHashSet<usize>>,
    record_module: Option<(Name, String)>,
    visible: Option<crate::shared::Shared<FxHashMap<usize, bool>>>,
    module_error: Option<String>,
    project: crate::shared::Shared<Vec<(ModuleId, bool)>>,
    carried: Shared<rustc_hash::FxHashSet<usize>>,
}

impl std::ops::Deref for View {
    type Target = Selection;
    fn deref(&self) -> &Selection { &self.selection }
}

impl std::ops::DerefMut for View {
    fn deref_mut(&mut self) -> &mut Selection { &mut self.selection }
}

impl View {
    fn take(exts: &mut Exts) -> Self {
        let mut view = Self::default();
        view.swap(exts);
        view
    }
    pub(super) fn swap(&mut self, exts: &mut Exts) {
        // Realization counts and environment revisions are local to the selected frame.
        exts.realized_view = None;
        std::mem::swap(&mut self.declared, &mut exts.realizations.declared);
        macro_rules! fields { ($($f:ident),* $(,)?) => { $(std::mem::swap(&mut self.$f, &mut exts.$f);)* } }
        fields!(base, envs, current_epoch, frames_epoch, forwarded_prefix, forwarded_exts, added_at, consts, dependency_layer, layers_ready,
            main_module, order, scoped_dependency_layer, scoped_entries_layer, scope_log, scope_seen, initial,
            replay_local, record_module, visible, module_error, project, carried,
            entries_layer, applied, found, found_imported, found_imported_public, checked_env, record_layers, layered_bases);
        super::super::set_log_epoch(exts.current_epoch);
    }
    /// The current view, its derived lookups left out: they start empty in an isolated realization or a
    /// restored view, and the caller keeps its warmed caches.
    pub(super) fn capture(exts: &Exts) -> Self {
        Self {
            declared: exts.realizations.declared.clone(),
            selection: Selection {
                current_epoch: exts.current_epoch,
                frames_epoch: exts.frames_epoch,
                added_at: exts.added_at.clone(),
                main_module: exts.main_module,
                order: exts.order.clone(),
                scope_log: exts.scope_log.clone(),
                scope_seen: exts.scope_seen.clone(),
                initial: exts.initial.clone(),
                replay_local: exts.replay_local.clone(),
                record_module: exts.record_module.clone(),
                visible: exts.visible.clone(),
                module_error: exts.module_error.clone(),
                project: exts.project.clone(),
                carried: exts.carried.clone(),
            },
            base: exts.base.clone(),
            forwarded_prefix: exts.forwarded_prefix,
            forwarded_exts: exts.forwarded_exts.clone(),
            dependency_layer: exts.dependency_layer,
            layers_ready: exts.layers_ready,
            scoped_dependency_layer: exts.scoped_dependency_layer,
            scoped_entries_layer: exts.scoped_entries_layer,
            entries_layer: exts.entries_layer,
            applied: exts.applied.clone(),
            record_layers: exts.record_layers.clone(),
            layered_bases: exts.layered_bases.clone(),
            ..Default::default()
        }
    }

    /// A realization starts its own record layer. Its caller supplies the
    /// declaration map of the environment being frozen, absent at import.
    fn for_context(exts: &Exts, declared: Option<State>) -> Self {
        Self {
            declared, forwarded_prefix: None, forwarded_exts: None,
            record_layers: Default::default(), layered_bases: Default::default(),
            ..Self::capture(exts)
        }
    }

    /// Make this view's extension states the current ones and keep the current ones here: the extension states and
    /// scope changes, the record bookkeeping, the import view they are of, and the environment objects made from them.
    /// The constants view (the epochs, the bindings and the lookups made of them) stays: an environment object's
    /// constants are its own, its epoch and bindings, and a constant it saw that left the engine since is a retired
    /// form of its binding. Swapping again goes back.
    pub(super) fn swap_extensions(&mut self, exts: &mut Exts) {
        macro_rules! fields { ($($f:ident),* $(,)?) => { $(std::mem::swap(&mut self.$f, &mut exts.$f);)* } }
        fields!(base, envs, forwarded_exts, dependency_layer, layers_ready, main_module, order, scoped_dependency_layer,
            scoped_entries_layer, scope_log, scope_seen, initial, replay_local, record_module, visible, module_error, project,
            carried, entries_layer, applied, record_layers, layered_bases);
    }
    /// Whether the current extension states (`swap_extensions`) are this view's, captured and not changed since.
    pub(super) fn extensions_current(&self, exts: &Exts) -> bool {
        let same = |a: &Option<Shared<FxHashMap<usize, bool>>>, b: &Option<Shared<FxHashMap<usize, bool>>>| match (a, b) {
            (Some(a), Some(b)) => Shared::ptr_eq(a, b),
            (a, b) => a.is_none() && b.is_none(),
        };
        self.base.ptr_eq(&exts.base) && self.forwarded_exts == exts.forwarded_exts
            && self.dependency_layer == exts.dependency_layer && self.layers_ready == exts.layers_ready
            && self.main_module == exts.main_module && Shared::ptr_eq(&self.order, &exts.order) && self.scoped_dependency_layer == exts.scoped_dependency_layer
            && self.scoped_entries_layer == exts.scoped_entries_layer && Shared::ptr_eq(&self.scope_log, &exts.scope_log)
            && Shared::ptr_eq(&self.scope_seen, &exts.scope_seen) && Shared::ptr_eq(&self.initial, &exts.initial)
            && Shared::ptr_eq(&self.replay_local, &exts.replay_local) && self.record_module == exts.record_module
            && same(&self.visible, &exts.visible) && self.module_error == exts.module_error
            && Shared::ptr_eq(&self.project, &exts.project) && Shared::ptr_eq(&self.carried, &exts.carried)
            && self.entries_layer == exts.entries_layer && Shared::ptr_eq(&self.applied, &exts.applied)
            && Shared::ptr_eq(&self.record_layers, &exts.record_layers) && Shared::ptr_eq(&self.layered_bases, &exts.layered_bases)
    }
    /// Whether the current view is this one, captured and not changed since.
    pub(super) fn is_current(&self, exts: &Exts) -> bool {
        let same = |a: &Option<Shared<FxHashMap<usize, bool>>>, b: &Option<Shared<FxHashMap<usize, bool>>>| match (a, b) {
            (Some(a), Some(b)) => Shared::ptr_eq(a, b),
            (a, b) => a.is_none() && b.is_none(),
        };
        self.declared == exts.realizations.declared && self.base.ptr_eq(&exts.base) && self.current_epoch == exts.current_epoch && self.frames_epoch == exts.frames_epoch && self.forwarded_prefix == exts.forwarded_prefix && self.forwarded_exts == exts.forwarded_exts && self.added_at.ptr_eq(&exts.added_at)
            && self.dependency_layer == exts.dependency_layer && self.layers_ready == exts.layers_ready
            && self.main_module == exts.main_module && Shared::ptr_eq(&self.order, &exts.order) && self.scoped_dependency_layer == exts.scoped_dependency_layer
            && self.scoped_entries_layer == exts.scoped_entries_layer && Shared::ptr_eq(&self.scope_log, &exts.scope_log)
            && Shared::ptr_eq(&self.scope_seen, &exts.scope_seen) && Shared::ptr_eq(&self.initial, &exts.initial)
            && Shared::ptr_eq(&self.replay_local, &exts.replay_local) && self.record_module == exts.record_module
            && same(&self.visible, &exts.visible) && self.module_error == exts.module_error
            && Shared::ptr_eq(&self.project, &exts.project) && Shared::ptr_eq(&self.carried, &exts.carried)
            && self.entries_layer == exts.entries_layer && Shared::ptr_eq(&self.applied, &exts.applied)
            && Shared::ptr_eq(&self.record_layers, &exts.record_layers) && Shared::ptr_eq(&self.layered_bases, &exts.layered_bases)
    }
}

impl Exts {
    pub(in crate::elab::lean_meta) fn bootstrapping() -> Self {
        Self { realizations: Scopes { invocation: BOOTSTRAP_CONTEXT, ..Scopes::default() }, ..Self::default() }
    }

    pub(in crate::elab::lean_meta) fn finish_bootstrap(&mut self) {
        debug_assert_eq!(self.realizations.invocation, BOOTSTRAP_CONTEXT);
        self.realizations.invocation = 0;
    }
}

/// Convert the value written into a cell that outlives its invocation, replacing `previous`: as a changed extension
/// state is, sharing the parts earlier writes already certified, so that a cell updated once per command (a module's
/// list of commands, linter states) costs what changed, not what it holds.
pub(in crate::elab::lean_meta) fn retain_cell_value<C: Core>(rt: &mut Rt<H<C>>, target: usize, value: Ref<'_>, previous: usize) -> R<Obj> {
    if rt.host.exts.realizations.invocation == BOOTSTRAP_CONTEXT {
        // Before the elaborator attaches, values cannot contain its local handles. Any cells
        // reachable from them will have a different context from later elaboration calls.
        debug_assert!(!rt.host.has_elab());
        return Ok(value.to_owned());
    }
    let mut objects = std::mem::take(&mut rt.host.exts.realizations.objects);
    let r = objects.copy_cell(rt, target, value, previous);
    rt.host.exts.realizations.objects = objects;
    r
}

/// `o` (borrowed) made lasting with its immutable compound values published, so that later values sharing them
/// convert only what they add.
pub(in crate::elab::lean_meta) fn published<C: Core, T: lean_rt::verified::Shape + lean_rt::obj::Erasable>(rt: &mut Rt<H<C>>, o: Ref<'_, T>) -> R<Obj<T>> {
    let mut objects = std::mem::take(&mut rt.host.exts.realizations.objects);
    let r = objects.copy_published(rt, o.erase());
    rt.host.exts.realizations.objects = objects;
    r?.downcast::<T>().map_err(Trap)
}

/// State `o` (owned) that replaces one of extension version `v`'s: lasting when the declaration made the version's
/// states lasting (`own_extension_version`).
pub(super) fn version_state_value<C: Core>(rt: &mut Rt<H<C>>, v: usize, o: Obj) -> R<State> {
    if !rt.host.exts.realizations.objects.owned_versions.contains_key(&v) { return Ok(State::from(o)); }
    let lasting = published(rt, o.borrow())?;
    rt.host.exts.realizations.objects.owned_states.insert(lasting.borrow().addr());
    Ok(State::from(lasting))
}

/// Make a borrowed value lasting, preserving immutable or persistent objects and copying shared mutable objects.
pub(in crate::elab::lean_meta) fn owned<C: Core, T: lean_rt::verified::Shape + lean_rt::obj::Erasable>(rt: &mut Rt<H<C>>, value: Ref<'_, T>) -> R<Obj<T>> {
    owned_state(rt, value.erase())?.0.downcast::<T>().map_err(Trap)
}

fn owned_state<C: Core>(rt: &mut Rt<H<C>>, o: Ref<'_>) -> R<(Obj, bool)> {
    let mut objects = std::mem::take(&mut rt.host.exts.realizations.objects);
    let r = objects.copy_immutable_indexed(rt, o);
    rt.host.exts.realizations.objects = objects;
    r
}

pub(super) fn updated_state<C: Core>(rt: &mut Rt<H<C>>, o: Ref<'_>, previous: Ref<'_>) -> R<(Obj, bool)> {
    let mut objects = std::mem::take(&mut rt.host.exts.realizations.objects);
    let r = objects.copy_delta(rt, o, previous);
    rt.host.exts.realizations.objects = objects;
    r
}

pub(super) fn imported_state<C: Core>(rt: &mut Rt<H<C>>, input: Ref<'_>, previous: Ref<'_>) -> R<Obj> {
    let mut objects = std::mem::take(&mut rt.host.exts.realizations.objects);
    let r = objects.copy_import(rt, input, previous);
    rt.host.exts.realizations.objects = objects;
    r
}

pub(super) fn imported_state_checked<C: Core>(rt: &mut Rt<H<C>>, input: Ref<'_>, previous: Ref<'_>) -> R<(Obj, bool)> {
    let mut objects = std::mem::take(&mut rt.host.exts.realizations.objects);
    let r = objects.copy_import_checked(rt, input, previous);
    rt.host.exts.realizations.objects = objects;
    r
}

pub(super) fn imported_state_checked_escaped<C: Core>(rt: &mut Rt<H<C>>, input: Ref<'_>, previous: Ref<'_>) -> R<(Obj, bool, super::super::handles::EscapedKind)> {
    let mut objects = std::mem::take(&mut rt.host.exts.realizations.objects);
    let r = objects.copy_import_checked_escaped(rt, input, previous);
    rt.host.exts.realizations.objects = objects;
    r
}

pub(in crate::elab::lean_meta) fn check_global_constant<C: Core>(rt: &mut Rt<H<C>>, value: Ref<'_>) -> bool {
    rt.host.exts.realizations.objects.is_immutable_graph(value, &mut rt.host.hs, &rt.host.im)
}

pub(in crate::elab::lean_meta) fn is_certified<C: Core>(rt: &mut Rt<H<C>>, value: Ref<'_>) -> bool {
    rt.host.exts.realizations.objects.is_certified(value, &mut rt.host.hs, &rt.host.im)
}

pub(in crate::elab::lean_meta) fn is_immutable_graph<C: Core>(rt: &mut Rt<H<C>>, value: Ref<'_>) -> bool {
    rt.host.exts.realizations.objects.is_immutable_graph(value, &mut rt.host.hs, &rt.host.im)
}

pub(in crate::elab::lean_meta) fn certify_pure_root<C: Core>(rt: &mut Rt<H<C>>, root: Ref<'_>) {
    rt.host.exts.realizations.objects.certify_pure_root(root, &mut rt.host.hs, &rt.host.im);
}

pub(in crate::elab::lean_meta) fn note_escaped_cell<C: Core>(rt: &mut Rt<H<C>>, addr: usize) {
    rt.host.exts.realizations.objects.note_escaped_cell(addr);
}

pub(in crate::elab::lean_meta) fn note_escaped_ref_cell<C: Core>(rt: &mut Rt<H<C>>, addr: usize) {
    rt.host.exts.realizations.objects.note_escaped_ref_cell(addr);
}

pub(in crate::elab::lean_meta) fn certify_escaped<C: Core>(rt: &mut Rt<H<C>>, root: Ref<'_>) {
    rt.host.exts.realizations.objects.certify_escaped(root, &mut rt.host.hs, &rt.host.im);
}

pub(in crate::elab::lean_meta) fn certify_escaped_with_refs<C: Core>(rt: &mut Rt<H<C>>, root: Ref<'_>) {
    rt.host.exts.realizations.objects.certify_escaped_with_refs(root, &mut rt.host.hs, &rt.host.im);
}

pub(in crate::elab::lean_meta) fn verify_pure_publish() -> bool {
    super::super::handles::verify_pure_publish()
}

pub(in crate::elab::lean_meta) fn certify_escaped_batch<C: Core, const ALLOW_REFS: bool>(
    rt: &mut Rt<H<C>>,
    verify_roots: &[Ref<'_>],
    visit: impl FnOnce(&mut dyn FnMut(Ref<'_>) -> bool),
) {
    rt.host.exts.realizations.objects.certify_escaped_batch::<ALLOW_REFS>(&mut rt.host.hs, &rt.host.im, verify_roots, visit);
}

pub(in crate::elab::lean_meta) fn is_escaped<C: Core>(rt: &Rt<H<C>>, value: Ref<'_>) -> bool {
    rt.host.exts.realizations.objects.is_escaped(value)
}

#[cfg(test)]
pub(in crate::elab::lean_meta) fn end_module_for_test<C: Core>(rt: &mut Rt<H<C>>) {
    rt.host.exts.realizations.objects.end_module();
}

pub(super) fn certify_imported_pair<C: Core>(rt: &mut Rt<H<C>>, entries: Ref<'_>, whole: Ref<'_>, payload_stable: bool) {
    rt.host.exts.realizations.objects.certify_imported_pair(&mut rt.host.hs, &rt.host.im, entries, whole, payload_stable);
}

impl Scopes {
    pub(super) fn objects_mut(&mut self) -> &mut super::super::handles::Objects { &mut self.objects }
    pub(super) fn retained_contexts(&self) -> usize { self.contexts.iter().filter(|c| c.strong_count() > 0).count() }
    pub(super) fn end_declaration(&mut self) { self.objects.end_declaration(); }
    pub(super) fn active(&self) -> usize { self.active }
    pub(super) fn is_import_root(&self, module: Name) -> bool {
        self.import_roots.values().any(|c| c.module == module)
    }
    pub(super) fn finish_initializers(&mut self, module: Name) { self.imported.remove(&module.0); }
    pub(super) fn end_module(&mut self) {
        self.objects.end_module();
        self.memo_cells.retain(|_, (v, _)| v.ref_handle().ref_count() != 1);
        self.declared = None;
    }
    pub(super) fn forget_imported(&mut self) {
        self.objects.end_declaration();
        self.imported.clear();
        self.declared = None;
    }
    pub(super) fn collect(&mut self) -> bool {
        let mut collected = false;
        loop {
            let expired = std::mem::take(&mut *self.expired.borrow_mut());
            let any_expired = !expired.is_empty();
            if any_expired {
                self.memo_cells.retain(|_, (v, _)| v.ref_handle().ref_count() != 1);
            }
            for &id in &expired {
                self.lookups.retain(|k, _| k.0 != id);
                self.queries.retain(|k, _| k.0 != id);
            }
            for id in expired {
                debug_assert_eq!(self.contexts[id - 1].strong_count(), 0);
                // Weak references keep the entire Context allocation reserved after its fields die.
                // No native environment field can refer to the slot once the last context owner dies.
                self.contexts[id - 1] = Weak::new();
                self.free_contexts.push(id);
            }
            let retired = std::mem::take(&mut *self.retired.borrow_mut());
            if retired.is_empty() && !any_expired { break; }
            collected = true;
            drop(retired);
        }
        collected
    }
    /// The answer of a lookup `lookup_constant` made in a frozen context, if it made it (the constant borrowed).
    pub(super) fn lookup(&self, key: (usize, usize, bool, u32)) -> Option<Option<State>> {
        self.lookups.get(&key).cloned()
    }
    /// Keep a frozen context's lookup answer (`value` retained).
    pub(super) fn keep_lookup(&mut self, key: (usize, usize, bool, u32), value: Option<State>) {
        self.lookups.insert(key, value);
    }
    /// The answer of a query `kept_query` answered in a frozen context, if it did (an object borrowed).
    pub(super) fn query(&self, key: QueryKey) -> Option<Kept> {
        self.queries.get(&key).cloned()
    }
    /// Keep a frozen context's query answer.
    pub(super) fn keep_query(&mut self, key: QueryKey, answer: Kept) {
        self.queries.insert(key, answer);
    }
    pub(super) fn root(&self, id: usize) -> Root {
        Root { id, context: Some(self.context(id)), const2modidx: std::cell::OnceCell::new(), retired: Some(self.retired.clone()), retired_objects: None }
    }
    fn context(&self, id: usize) -> Rc<Context> {
        self.contexts[id - 1].upgrade().expect("a referenced realization context")
    }
    fn modules(&self, id: usize, retired_objects: &Rc<std::cell::RefCell<Vec<State>>>) -> Obj {
        if id == 0 {
            return Obj::<lean_rt::containers::External<Root>>::new(Root::current(retired_objects.clone())).erase();
        }
        Obj::<lean_rt::containers::External<Root>>::new(self.root(id)).erase()
    }
}

/// Reconstruct a saved environment without a self-reference from its context to its own native fields.
pub(super) fn active_environment<C: Core>(rt: &mut Rt<H<C>>, module: Name) -> Option<State> {
    let id = rt.host.exts.realizations.active;
    if id == 0 { return None; }
    let context = rt.host.exts.realizations.context(id);
    let epoch = if rt.host.exts.realizations.active == id { rt.host.exts.current_epoch } else { context.body().epoch };
    (context.module == module).then(|| State::from(frozen_environment(rt, id, context.template.ref_handle(), epoch)))
}

/// The module of context `id`'s environments: the build's current one for none (0).
pub(super) fn context_module<C: Core>(rt: &mut Rt<H<C>>, id: usize) -> Name {
    if id == 0 { rt.elab().module } else { rt.host.exts.realizations.context(id).module }
}

/// Whether context `id` is of an import root's environment ([`import_root_environment`]): the root's own, or a branch
/// Lean code made of it, of the root's module.
pub(super) fn in_import_root<C: Core>(rt: &Rt<H<C>>, id: usize) -> bool {
    if id == 0 { return false; }
    let module = rt.host.exts.realizations.context(id).module;
    rt.host.exts.realizations.is_import_root(module)
}

/// Whether the running context's extensions have their imported states ([`Context::extensions_loaded`]).
pub(super) fn extensions_loaded<C: Core>(rt: &Rt<H<C>>) -> bool {
    let id = rt.host.exts.realizations.active;
    id == 0 || rt.host.exts.realizations.context(id).extensions_loaded
}

pub(in crate::elab::lean_meta) fn cell_context<C: Core>(rt: &Rt<H<C>>) -> &usize { &rt.host.exts.realizations.invocation }

/// Enter a fresh cell-context invocation so `ST.Ref`s allocated during the scope (including inline
/// native `Form::RefMk` allocations) carry a distinct `cell_context` in `[cmd_inv, BOOTSTRAP_CONTEXT)`,
/// while pre-existing cells fall back to the slow path on native writes and are distinguishable from local state.
pub(in crate::elab::lean_meta) fn enter_cell_invocation<C: Core>(rt: &mut Rt<H<C>>) -> (usize, usize) {
    let scopes = &mut rt.host.exts.realizations;
    scopes.next_invocation = scopes.next_invocation.checked_add(1).expect("realization context identities");
    assert!(scopes.next_invocation < BOOTSTRAP_CONTEXT);
    let next = scopes.next_invocation;
    let prev = std::mem::replace(&mut scopes.invocation, next);
    (prev, next)
}

/// Restore the cell-context invocation saved by [`enter_cell_invocation`].
pub(in crate::elab::lean_meta) fn leave_cell_invocation<C: Core>(rt: &mut Rt<H<C>>, prev: usize) {
    rt.host.exts.realizations.invocation = prev;
}

pub(super) fn with_epoch_data(env: super::Env<'_>, epoch: usize) -> usize { env.scope() << SCOPE_BITS | epoch }

pub(super) fn epoch(data: usize) -> usize { data & EPOCH_MASK }
/// The realization scope of constants of epoch data `data`.
pub(super) fn scope_of(data: usize) -> usize { data >> SCOPE_BITS }

pub(super) fn extension_scope<C: Core>(rt: &Rt<H<C>>, version: usize) -> usize {
    if version & FROZEN != 0 { version & !FROZEN }
    else if version == 0 { 0 }
    else { rt.host.exts.version_scopes[version - 1] }
}

pub(super) fn version_state<C: Core>(rt: &Rt<H<C>>, v: usize, i: usize) -> Option<State> {
    if v == 0 { return None; }
    if v & FROZEN != 0 {
        let id = v & !FROZEN;
        if rt.host.exts.realizations.active == id { rt.host.exts.base.get(&i).cloned() }
        else { rt.host.exts.realizations.context(id).body().view.base.get(&i).cloned() }
    } else {
        rt.host.exts.versions[v - 1].get(&i).cloned()
    }
}

pub(super) fn version_states<C: Core>(rt: &Rt<H<C>>, v: usize) -> ExtensionStates {
    if v == 0 { ExtensionStates::default() }
    else if v & FROZEN != 0 {
        let id = v & !FROZEN;
        if rt.host.exts.realizations.active == id { rt.host.exts.base.clone() }
        else { rt.host.exts.realizations.context(id).body().view.base.clone() }
    } else { rt.host.exts.versions[v - 1].clone() }
}

pub(super) fn same_version_states<C: Core>(rt: &Rt<H<C>>, v: usize, expected: &ExtensionStates) -> bool {
    if v == 0 { expected.is_empty() }
    else if v & FROZEN != 0 {
        let id = v & !FROZEN;
        if rt.host.exts.realizations.active == id { rt.host.exts.base.ptr_eq(expected) }
        else { rt.host.exts.realizations.context(id).body().view.base.ptr_eq(expected) }
    } else { rt.host.exts.versions[v - 1].ptr_eq(expected) }
}

/// A Lean frame can carry transient states in its version overlay until it escapes.
fn capture_version_state<C: Core>(rt: &mut Rt<H<C>>, base: &mut ExtensionStates, i: usize, input: State) -> R<()> {
    if base.get(&i).is_none_or(|state| state != &input) {
        let prior = base.get(&i).map_or(Ref::scalar(0), |s| s.ref_handle());
        let state = State::from(updated_state(rt, input.ref_handle(), prior)?.0);
        base.insert(i, state);
    }
    Ok(())
}

/// Capture the module's persistent roots with the extension changes visible on this branch: in the environment's own
/// context, whose module and view the branch's are (an environment after import's, or an import root's).
pub(super) fn freeze<C: Core>(rt: &mut Rt<H<C>>, env: super::Env<'_>, imported: bool) -> R<Obj> {
    with_scope(rt, env.scope(), |rt| {
        let context = freeze_context(rt, env, imported, environment_template(env.get()))?;
        let epoch = context.body().epoch;
        Ok(frozen_environment(rt, context._slot.id, env.get(), epoch))
    })
}

/// Freeze the current module's live environment into a realization context, returning the frozen
/// `Environment` handle that retains the context until dropped.
pub(in crate::elab::lean_meta) fn freeze_current<C: Core>(rt: &mut Rt<H<C>>, module: Name) -> R<Obj> {
    let env = super::environment(rt, module)?;
    freeze(rt, super::Env::of(env.ref_handle())?, false)
}

/// `freeze` of a kernel environment (borrowed), whose context rebuilds environments from `template`.
fn freeze_kernel<C: Core>(rt: &mut Rt<H<C>>, kenv: Ref<'_>, template: State) -> R<Obj> {
    let context = freeze_context(rt, super::Env::of(kenv)?, false, template)?;
    let epoch = context.body().epoch;
    Ok(frozen_kernel(rt, context._slot.id, kenv, epoch))
}

/// A context of the current branch for environment `env` (an `Environment` or a `Kernel.Environment`, borrowed), at
/// the constants epoch of `env`: the registry holds it weakly, so the caller keeps it until an environment does.
fn freeze_context<C: Core>(rt: &mut Rt<H<C>>, env: super::Env<'_>, imported: bool, template: State) -> R<Rc<Context>> {
    ensure_import_layers(rt);
    let module = rt.elab().module;
    let native = rt.elab().m.realization_environment(imported);
    let module_file = rt.elab().module_file;
    let declared = if imported {
        None
    } else if env.full() {
        Some(State::of(env.get().field(6)))
    } else {
        // Kernel.Environment has no localRealizationCtxMap. Its enclosing
        // realization scope supplies the map for native declarations.
        rt.host.exts.realizations.declared.clone()
    };
    let mut view = View::for_context(&rt.host.exts, declared);
    let version = exts_version(env.exts())?;
    sync_version(rt, version)?;
    if version > 0 && version & FROZEN == 0 {
        for (i, state) in rt.host.exts.versions[version - 1].clone() {
            capture_version_state(rt, &mut view.base, i, state)?;
        }
    }
    // A kernel environment is the checked one.
    let checked = if !env.full() { env.exts().to_owned() } else { checked_exts(rt, env.get())? };
    let checked_version = exts_version(checked.borrow())?;
    sync_version(rt, checked_version)?;
    if checked_version & FROZEN != 0 {
        let checked = version_states(rt, checked_version);
        if !checked.ptr_eq(&view.base) {
            for &i in &rt.host.exts.checked_extensions {
                if let Some(state) = checked.get(&i) {
                    view.base.insert(i, state.clone());
                }
            }
        }
    } else if checked_version != version && checked_version != 0 {
        for (i, state) in version_states(rt, checked_version) {
            if rt.host.exts.checked_extensions.contains(&i) {
                capture_version_state(rt, &mut view.base, i, state)?;
            }
        }
    }
    let mut records = super::super::RECORDS.with(|r| r.borrow().clone());
    if imported {
        let current = rt.elab().m.st_ref().names.display(module);
        let is_image = rt.host.exts.module_indices.get(&current).copied();
        let mut changed_visible = false;
        if let Some(image) = is_image {
            if let Some(visible) = &mut view.visible {
                if visible.contains_key(&image) {
                    visible.remove(&image);
                    changed_visible = true;
                }
            }
        }
        let current_id = rt.host.exts.artifacts.module_names.ids.get(current.as_str()).copied();
        let mut changed_project = false;
        if let Some(cid) = current_id {
            if Some(cid) != view.main_module && view.project.iter().any(|(m, _)| *m == cid) {
                view.project.retain(|(m, _)| *m != cid);
                changed_project = true;
            }
        }
        let mut changed_order = false;
        if let Some(cid) = current_id {
            if let Some((cached_id, cached_src, cached_dst)) = &rt.host.exts.imported_order
                && *cached_id == cid
                && Shared::ptr_eq(cached_src, &view.order)
            {
                changed_order = !Shared::ptr_eq(cached_src, cached_dst);
                view.order = cached_dst.clone();
            } else {
                let src_order = view.order.clone();
                if view.order.iter().any(|(m, _)| *m == cid) {
                    view.order.retain(|(m, _)| *m != cid);
                    changed_order = true;
                }
                rt.host.exts.imported_order = Some((cid, src_order, view.order.clone()));
            }
        }
        records.remove(&current);
        view.base.clear();
        view.initial = Default::default();
        view.replay_local = Default::default();
        view.applied = Default::default();
        view.carried = Default::default();
        // `ensure_import_layers` already skips non-image `main_module` entries in `order`, so removing
        // the current non-image main module from `order` leaves all four import layers identical.
        let layers_valid = view.layers_ready
            && !changed_visible
            && !changed_project
            && (!changed_order || (is_image.is_none() && current_id == view.main_module));
        if !layers_valid {
            view.layers_ready = false;
            view.dependency_layer = 0;
            view.entries_layer = 0;
            view.scoped_dependency_layer = 0;
            view.scoped_entries_layer = 0;
        }
    }
    let epoch = env.epoch();
    let realizations_enabled = if imported { crate::elab::PersistentMap::default() } else { rt.elab().command.realizations_enabled.clone() };
    let realization_barriers = if imported { Vec::new() } else { rt.elab().realization_barriers.clone() };
    let body = std::cell::RefCell::new(Some(ContextBody { native: native.into(), records, realizations_enabled, realization_barriers, view, epoch }));
    Ok(register_context(rt, |_slot| Context { module, module_file, body,
        template, extensions_loaded: true, built: Default::default(), query_view: Default::default(), const2modidx: Default::default(), cached_layers: std::cell::Cell::new(None), _slot }))
}

/// A new context in a free slot of the registry, which holds it weakly.
fn register_context<C: Core>(rt: &mut Rt<H<C>>, context: impl FnOnce(ContextSlot) -> Context) -> Rc<Context> {
    let scopes = &mut rt.host.exts.realizations;
    let id = scopes.free_contexts.pop().unwrap_or(scopes.contexts.len() + 1);
    let context = Rc::new(context(ContextSlot { id, identity: Default::default(), expired: scopes.expired.clone() }));
    if id <= scopes.contexts.len() {
        scopes.contexts[id - 1] = Rc::downgrade(&context);
    } else {
        scopes.contexts.push(Rc::downgrade(&context));
    }
    context
}

/// The environment a running program's `Lean.importModules` makes, of import root `root` (`Core::import_root`), whose
/// native environment is `native` and whose module view is `view`, `order` its import order (`Meta::module_view`,
/// `Meta::module_import_order` of the root). It is a context of its own, as an environment after import is: its view
/// the root's imports' (as `freeze_context` makes the imported view of the current module), with the records of the
/// modules it sees and no extension state yet, which it builds in itself (`context_state`). Its header has the trust
/// level `trust_level` and no main module, and its realizations the options `opts` (borrowed). With `load_exts`, the
/// `[init]` declarations of the modules it imports that have not run run first (`run_initializers`), as Lean's
/// `runInitAttrs` does at import, and its extensions have their imported states; without, their initial states. `Err`:
/// the `IO.Error` an initializer threw, owned; the root is then not kept for another import of the same key, which
/// runs the initializers not reached.
pub(super) fn import_root_environment<C: Core>(rt: &mut Rt<H<C>>, root: Name, native: crate::meta::realize::Environment,
    view: &[(String, bool)], order: &[(String, bool)], key: ImportKey, opts: Ref<'_>) -> R<Result<Obj, O>> {
    let (trust_level, load_exts) = (key.2, key.3);
    let mut header = header(rt, root)?.ref_handle().copy_ctor();
    header.set(0, Obj::scalar(0));
    header.set_scalar_field::<u32>(8, 0, trust_level);
    let consts = constants_object(&rt.host.exts, rt.host.exts.current_epoch, &rt.host.exts.added_at, header.borrow());
    let exts = rt.host.exts.version_object(0);
    let fresh = State::from(new_environment(rt, consts, exts, header)?);
    let template = environment_template(fresh.ref_handle());
    let mut root_view = View::for_context(&rt.host.exts, None);
    let (visible, project, missing) = view_modules(rt, view);
    let order: Vec<(ModuleId, bool)> = order.iter().map(|(m, private)| (rt.host.exts.intern_module(m), *private)).collect();
    let project = super::project_imports(project, &order, &rt.host.exts.artifacts.module_names.names);
    root_view.visible = Some(visible.into());
    root_view.project = project.into();
    root_view.module_error = missing;
    root_view.main_module = order.last().map(|&(m, _)| m);
    root_view.order = order.into();
    root_view.base.clear();
    root_view.initial = Default::default();
    root_view.replay_local = Default::default();
    root_view.applied = Default::default();
    root_view.carried = Default::default();
    root_view.scope_log = Default::default();
    root_view.scope_seen = Default::default();
    root_view.record_module = None;
    root_view.layers_ready = false;
    // The root has no constants of its own: the build module's added ones are not its.
    root_view.added_at = Default::default();
    let seen: FxHashSet<&str> = view.iter().map(|(m, _)| m.as_str()).collect();
    let mut records = super::super::RECORDS.with(|r| r.borrow().clone());
    records.retain(|m, _| seen.contains(m.as_str()));
    root_view.swap(&mut rt.host.exts);
    let outer_records = super::super::RECORDS.with(|r| r.replace(records.clone()));
    ensure_import_layers(rt);
    super::super::RECORDS.with(|r| r.replace(outer_records));
    root_view.swap(&mut rt.host.exts);
    let epoch = rt.host.exts.current_epoch;
    let module_file = rt.elab().module_file;
    let body = std::cell::RefCell::new(Some(ContextBody { native: native.into(), records, realizations_enabled: crate::elab::PersistentMap::default(), realization_barriers: Vec::new(), view: root_view, epoch }));
    let context = register_context(rt, |_slot| Context { module: root, module_file, body,
        template, extensions_loaded: load_exts, built: Default::default(), query_view: Default::default(), const2modidx: Default::default(), cached_layers: std::cell::Cell::new(None), _slot });
    let env = root_environment(rt, &context, opts)?;
    rt.host.exts.realizations.import_roots.insert(key.clone(), context.clone());
    if load_exts && let Err(e) = with_scope(rt, context._slot.id, |rt| run_initializers(rt, root))? {
        rt.host.exts.realizations.import_roots.remove(&key);
        return Ok(Err(e));
    }
    Ok(Ok(env))
}

/// The imports of a program's `importModules` that name its import root: each import (module, public, all, meta),
/// the import level, the trust level and whether with the extensions.
pub(super) type ImportKey = (Vec<(Name, bool, bool, bool)>, super::OLeanLevel, u32, bool);

/// The environment of the import root of `key` a program's `importModules` made before, if any, with the realization
/// options `opts` (borrowed): the import of the same modules again, at the same level and trust, with or without the
/// extensions as before, is the same context.
pub(super) fn reused_import_root<C: Core>(rt: &mut Rt<H<C>>, key: &ImportKey, opts: Ref<'_>) -> R<Option<Obj>> {
    let Some(context) = rt.host.exts.realizations.import_roots.get(key).cloned() else { return Ok(None) };
    root_environment(rt, &context, opts).map(Some)
}

/// A new environment of import root context `context`, as `finalizeImport` makes one: of its own realization context,
/// of its frozen self, the options `opts` (borrowed) and an empty realization map, with the header extension states of
/// the root's import level.
fn root_environment<C: Core>(rt: &mut Rt<H<C>>, context: &Rc<Context>, opts: Ref<'_>) -> R<Obj> {
    let id = context._slot.id;
    let f = rt.host.fns.realization_helpers[1];
    let map = helper_obj(rt, f, [Obj::scalar(0)])?;
    let epoch = context.body().epoch;
    let saved = frozen_environment(rt, id, context.template.ref_handle(), epoch);
    let is_module = super::header(rt, context.module)?.ref_handle().scalar_field::<u8>(8, 4) != 0;
    let saved = super::at_import_level(rt, context.module, is_module, State::from(saved))?.into_obj();
    let cell = Obj::<lean_rt::view::StRef<Any>>::unattached(map.clone()).erase();
    rt.host.exts.realizations.memo_cells.entry(cell.borrow().addr()).or_insert_with(|| (State::of(cell.borrow()), Default::default()));
    let realization = Obj::ctor(0, [saved, opts.to_owned(), cell], 0);
    let mut env = frozen_environment(rt, id, context.template.ref_handle(), epoch);
    env.set(5, some_obj(realization));
    env.set(6, map);
    super::at_import_level(rt, context.module, is_module, State::from(env)).map(State::into_obj)
}

/// The environment fields not supplied by the saved native view. The template stays internal until
/// `frozen_environment` installs the context's constants, module index and extension version.
fn environment_template(env: Ref<'_>) -> State {
    let mut kernel = env.field(0).field(0).copy_ctor();
    for field in [0, 2, 3] {
        kernel.set(field, Obj::scalar(0));
    }
    let mut copy = env.copy_ctor();
    copy.set(0, Obj::ctor(0, [kernel.clone(), kernel], 0));
    for field in [1, 2] {
        copy.set(field, Obj::scalar(0));
    }
    let map = super::async_consts::template_async_consts_map(copy.borrow().field(3));
    copy.set(3, map);
    State::from(copy)
}

/// Kernel environment `kenv` (borrowed) as context `id` has it at constants epoch `epoch`.
fn frozen_kernel<C: Core>(rt: &mut Rt<H<C>>, id: usize, kenv: Ref<'_>, epoch: usize) -> Obj {
    assert!(epoch <= EPOCH_MASK && id < 1 << 31);
    let mut kcopy = kenv.copy_ctor();
    let consts = if rt.host.exts.realizations.active == id {
        constants_object(&rt.host.exts, id << SCOPE_BITS | epoch, &rt.host.exts.added_at, kenv.field(7))
    } else {
        let ctx = rt.host.exts.realizations.context(id);
        let body = ctx.body();
        constants_object(&rt.host.exts, id << SCOPE_BITS | epoch, &body.view.added_at, kenv.field(7))
    };
    kcopy.set(0, consts);
    kcopy.set(2, rt.host.exts.realizations.modules(id, &rt.host.exts.retired_objects));
    kcopy.set(3, rt.host.exts.version_object(FROZEN | id));
    kcopy.set(4, Obj::external_word(K_IR_EXTS, id));
    kcopy
}

fn frozen_environment<C: Core>(rt: &mut Rt<H<C>>, id: usize, env: Ref<'_>, epoch: usize) -> Obj {
    let kcopy = frozen_kernel(rt, id, env.field(0).field(0), epoch);
    let exts = kcopy.borrow().field(3).to_owned();
    let map = super::async_consts::async_consts_map(&mut rt.host.exts, kcopy.borrow().field(0), env.field(3));
    let mut copy = env.copy_ctor();
    copy.set(0, Obj::ctor(0, [kcopy.clone(), kcopy.clone()], 0));
    copy.set(1, exts);
    copy.set(2, Obj::completed_task(kcopy, rt.tasks.owner_id()));
    copy.set(3, map);
    copy
}

/// The ids of module `module`'s records logged after revision `since` that context `id`'s log held when it was frozen.
pub(super) fn context_record_ids<C: Core>(rt: &Rt<H<C>>, id: usize, module: &str, since: usize) -> rustc_hash::FxHashSet<u64> {
    if rt.host.exts.realizations.active == id {
        return super::super::RECORDS.with(|r| {
            r.borrow().get(module).map(|log| log.entries.iter().rev().take_while(|l| l.id as usize > since).map(|l| l.id).collect())
                .unwrap_or_default()
        });
    }
    let ctx = rt.host.exts.realizations.context(id);
    ctx.body().records.get(module).map(|log| log.entries.iter().rev().take_while(|l| l.id as usize > since).map(|l| l.id).collect())
        .unwrap_or_default()
}

#[inline(always)]
pub(super) fn with_scope<C: Core, T>(rt: &mut Rt<H<C>>, id: usize, f: impl FnOnce(&mut Rt<H<C>>) -> R<T>) -> R<T> {
    if id == 0 || rt.host.exts.realizations.active == id { return f(rt); }
    isolated_scope(rt, id, false, f)
}

/// [`with_scope`] for a lookup in the environment `env` (borrowed): entering another context, the lookup starts from
/// the extension states the context's earlier lookups built, and leaves those it builds for the next one, unless it
/// logged records.
#[inline(always)]
pub(super) fn with_query_scope<C: Core, T>(rt: &mut Rt<H<C>>, env: super::Env<'_>, f: impl FnOnce(&mut Rt<H<C>>) -> R<T>) -> R<T> {
    let id = env.scope();
    if id == 0 || rt.host.exts.realizations.active == id { return f(rt); }
    isolated_scope(rt, id, true, f)
}

/// Snapshot a currently-active live `run_in_command_scope` context into its `body` before temporarily switching
/// `active` to another scope, so reads of its frozen handles or nested re-entry see its live state.
fn suspend_live_scope<C: Core>(rt: &mut Rt<H<C>>) -> Option<Rc<Context>> {
    let prev = rt.host.exts.realizations.active;
    if prev == 0 { return None; }
    let ctx = rt.host.exts.realizations.context(prev);
    if ctx.body.borrow().is_some() { return None; }
    ensure_import_layers(rt);
    let native = rt.elab().m.realization_environment(false);
    let view = View::for_context(&rt.host.exts, rt.host.exts.realizations.declared.clone());
    let records = super::super::RECORDS.with(|r| r.borrow().clone());
    let realizations_enabled = rt.elab().command.realizations_enabled.clone();
    let realization_barriers = rt.elab().realization_barriers.clone();
    let epoch = rt.host.exts.current_epoch;
    *ctx.body.borrow_mut() = Some(ContextBody {
        native: native.into(), records, realizations_enabled, realization_barriers, view, epoch,
    });
    Some(ctx)
}

#[cold]
#[inline(never)]
fn isolated_scope<C: Core, T>(rt: &mut Rt<H<C>>, id: usize, query: bool, f: impl FnOnce(&mut Rt<H<C>>) -> R<T>) -> R<T> {
    let suspended = suspend_live_scope(rt);
    let ctx = rt.host.exts.realizations.context(id);
    let (core, enabled, barriers, initial_view, initial_records) = {
        let body = ctx.body();
        let core = rt.elab().m.fork_realization(&body.native);
        let initial_view = query.then(|| ctx.query_view.borrow_mut().take()).flatten().unwrap_or_else(|| body.view.clone());
        (core, body.realizations_enabled.clone(), body.realization_barriers.clone(), initial_view, body.records.clone())
    };
    // The fork shares the caller's term store and so its name table.
    let kinds = rt.elab().k.clone();
    let mut elab = crate::elab::Elab::with_kinds(core, kinds);
    elab.module = ctx.module;
    elab.module_file = ctx.module_file;
    elab.command.realizations_enabled = enabled;
    elab.realization_barriers = barriers;
    // The realization's work is a command of its own: the records logged from now on are its.
    elab.begin_command_records();
    let result = rt.with_replaced_elab(&mut elab, |rt| {
        let mut view = initial_view;
        if !view.layers_ready && let Some([dep, ent, sdep, sent]) = ctx.cached_layers.get() {
            view.dependency_layer = dep;
            view.entries_layer = ent;
            view.scoped_dependency_layer = sdep;
            view.scoped_entries_layer = sent;
            view.layers_ready = true;
        }
        view.swap(&mut rt.host.exts);
        let revision = super::super::record_revision();
        let records = super::super::RECORDS.with(|r| r.replace(initial_records));
        let active = std::mem::replace(&mut rt.host.exts.realizations.active, id);
        let scopes = &mut rt.host.exts.realizations;
        scopes.next_invocation = scopes.next_invocation.checked_add(1).expect("realization context identities");
        assert!(scopes.next_invocation < BOOTSTRAP_CONTEXT);
        let invocation = std::mem::replace(&mut scopes.invocation, scopes.next_invocation);
        let mut names = super::super::handles::Handles::default();
        rt.host.hs.swap_context(&mut names);
        let fns = rt.host.sync.f;
        let (mvars, lmvars) = (rt.elab().m.num_mvars(), rt.elab().m.num_lmvars());
        let sync = std::mem::replace(&mut rt.host.sync, super::super::state::Sync::for_isolated_scope(fns, mvars, lmvars));
        let reducibility = std::mem::take(&mut rt.host.reducibility);
        let grind = std::mem::take(&mut rt.host.grind_simprocs);
        let command = std::mem::replace(&mut rt.host.command, false);
        let lean_frames = std::mem::replace(&mut rt.host.lean_frames, 0);
        let core_state = rt.host.replace_core_state(None);
        let realizing = std::mem::take(&mut rt.host.realizing);
        let adds_native = rt.host.adds_native.take();
        let result = super::super::state::initial(rt, &[]).and_then(|initial| {
            drop(initial);
            f(rt)
        });
        super::super::messages::freeze(rt);
        rt.host.adds_native = adds_native;
        rt.host.realizing = realizing;
        rt.host.replace_core_state(core_state);
        rt.host.lean_frames = lean_frames;
        rt.host.command = command;
        rt.host.grind_simprocs = grind;
        rt.host.reducibility = reducibility;
        rt.host.sync.end_declaration();
        rt.host.sync = sync;
        rt.host.hs.swap_context(&mut names);
        names.end_declaration();
        rt.host.exts.realizations.active = active;
        rt.host.exts.realizations.invocation = invocation;
        super::super::RECORDS.with(|r| r.replace(records));
        rt.host.exts.forget_terms();
        // A lookup that logged no records leaves states that are functions of the context's frozen view and records.
        let keep = query && super::super::record_revision() == revision;
        if !keep {
            rt.host.exts.base.clear();
            // The context's view shares these states: dropping them releases the scope's own copy, if it made one.
            rt.host.exts.applied = Default::default();
        }
        view.swap(&mut rt.host.exts);
        if view.layers_ready && ctx.cached_layers.get().is_none() {
            ctx.cached_layers.set(Some([
                view.dependency_layer,
                view.entries_layer,
                view.scoped_dependency_layer,
                view.scoped_entries_layer,
            ]));
        }
        if keep {
            if rt.host.exts.reader_live_epochs.is_some() {
                rt.host.exts.realizations.reader_answers.insert(id);
            }
            *ctx.query_view.borrow_mut() = Some(view);
        }
        result
    });
    rt.elab().m.restore_realization(elab.m);
    if let Some(ctx) = suspended { *ctx.body.borrow_mut() = None; }
    result
}

/// Enter a command's frozen declaration, extension and record roots. The
/// consumer supplies the task-local state and returns any borrowed buffers.
pub(in crate::elab::lean_meta) fn with_command_context<C: Core, T>(
    rt: &mut Rt<H<C>>,
    frozen_env: Ref<'_>,
    setup: impl FnOnce(&mut crate::elab::Elab<C>, &mut crate::elab::Elab<C>),
    f: impl FnOnce(&mut Rt<H<C>>) -> R<T>,
    teardown: impl FnOnce(&mut crate::elab::Elab<C>, &mut crate::elab::Elab<C>),
) -> R<T> {
    let id = super::Env::of(frozen_env)?.scope();
    let suspended = suspend_live_scope(rt);
    let ctx = rt.host.exts.realizations.context(id);
    let (core, barriers) = {
        let body = ctx.body();
        (rt.elab().m.fork_realization(&body.native), body.realization_barriers.clone())
    };
    let kinds = rt.elab().k.clone();
    let mut elab = crate::elab::Elab::with_kinds(core, kinds);
    elab.module = ctx.module;
    elab.module_file = ctx.module_file;
    elab.realization_barriers = barriers;
    elab.begin_command_records();
    // The setup installs the command state captured with this environment, including
    // declaration-time realization visibility.
    setup(&mut elab, rt.elab());
    let result = rt.with_replaced_elab(&mut elab, |rt| activate_command(rt, id, &ctx, f));
    teardown(&mut elab, rt.elab());
    rt.elab().m.restore_realization(elab.m);
    if let Some(ctx) = suspended { *ctx.body.borrow_mut() = None; }
    result
}

/// A command reader already entered the exact published native environment.
/// Enter its Lean projection in that elaborator. No parent native scope or
/// metavariable state needs to be suspended in a dedicated reader.
pub(in crate::elab::lean_meta) fn with_reader_context<T>(
    rt: &mut Rt<H<crate::meta::Meta>>,
    frozen_env: Ref<'_>,
    f: impl FnOnce(&mut Rt<H<crate::meta::Meta>>) -> R<T>,
) -> R<T> {
    let id = super::Env::of(frozen_env)?.scope();
    let ctx = rt.host.exts.realizations.context(id);
    rt.elab().realization_barriers = ctx.body().realization_barriers.clone();
    rt.elab().begin_command_records();
    activate_command(rt, id, &ctx, f)
}

fn activate_command<C: Core, T>(
    rt: &mut Rt<H<C>>, id: usize, ctx: &Context, f: impl FnOnce(&mut Rt<H<C>>) -> R<T>,
) -> R<T> {
    let (initial_view, initial_records) = {
        let body = ctx.body();
        (body.view.clone(), body.records.clone())
    };
    let mut view = initial_view;
    if !view.layers_ready && let Some([dep, ent, sdep, sent]) = ctx.cached_layers.get() {
        view.dependency_layer = dep;
        view.entries_layer = ent;
        view.scoped_dependency_layer = sdep;
        view.scoped_entries_layer = sent;
        view.layers_ready = true;
    }
    view.swap(&mut rt.host.exts);
    let records = super::super::RECORDS.with(|r| r.replace(initial_records));
    let active = std::mem::replace(&mut rt.host.exts.realizations.active, id);
    let scopes = &mut rt.host.exts.realizations;
    scopes.next_invocation = scopes.next_invocation.checked_add(1).expect("realization context identities");
    assert!(scopes.next_invocation < BOOTSTRAP_CONTEXT);
    let invocation = std::mem::replace(&mut scopes.invocation, scopes.next_invocation);
    let mut names = super::super::handles::Handles::default();
    rt.host.hs.swap_context(&mut names);
    let fns = rt.host.sync.f;
    let (mvars, lmvars) = (rt.elab().m.num_mvars(), rt.elab().m.num_lmvars());
    let sync = std::mem::replace(&mut rt.host.sync, super::super::state::Sync::for_isolated_scope(fns, mvars, lmvars));
    let reducibility = std::mem::take(&mut rt.host.reducibility);
    let grind = std::mem::take(&mut rt.host.grind_simprocs);
    let command = std::mem::replace(&mut rt.host.command, false);
    let core_state = rt.host.replace_core_state(None);
    let realizing = std::mem::take(&mut rt.host.realizing);
    let adds_native = rt.host.adds_native.take();
    // A native command starts without a Lean metavariable frame.
    // Its first callback establishes the base at that callback's entry,
    // after any intervening native assignments.
    let result = f(rt);
    super::super::messages::freeze(rt);
    rt.host.adds_native = adds_native;
    rt.host.realizing = realizing;
    rt.host.replace_core_state(core_state);
    rt.host.command = command;
    rt.host.grind_simprocs = grind;
    rt.host.reducibility = reducibility;
    rt.host.sync.end_declaration();
    rt.host.sync = sync;
    rt.host.hs.swap_context(&mut names);
    names.end_declaration();
    rt.host.exts.realizations.active = active;
    rt.host.exts.realizations.invocation = invocation;
    super::super::RECORDS.with(|r| r.replace(records));
    rt.host.exts.forget_terms();
    rt.host.exts.base.clear();
    rt.host.exts.applied = Default::default();
    view.swap(&mut rt.host.exts);
    result
}

/// Retag extension version object `exts` from realization scope `from_id` to `to_id`, copying a non-frozen
/// version into a new version belonging to `to_id` so the caller's version stays untouched.
fn retag_exts<C: Core>(rt: &mut Rt<H<C>>, exts: Ref<'_>, from_id: usize, to_id: usize) -> R<Obj> {
    let v = exts_version(exts)?;
    if v == FROZEN | from_id {
        Ok(rt.host.exts.version_object(FROZEN | to_id))
    } else if v > 0 && v & FROZEN == 0 && rt.host.exts.version_scopes[v - 1] == from_id {
        let states = rt.host.exts.versions[v - 1].clone();
        let marks = rt.host.exts.version_records[v - 1].clone();
        Ok(rt.host.exts.push_marked_version(states, to_id, marks))
    } else {
        Ok(exts.to_owned())
    }
}

/// Retag a Lean `Environment` (borrowed) from `from_id` to `to_id` so every bridge query and `addDecl` inside
/// `run_in_command_scope` runs directly in the active scope without per-call `isolated_scope` forks.
fn retag_environment<C: Core>(rt: &mut Rt<H<C>>, env: Ref<'_>, from_id: usize, to_id: usize, bindings: &Bindings) -> R<Obj> {
    let kenv0 = env.field(0).field(0);
    let env_exts = env.field(1);
    let k_exts = kenv0.field(3);
    let new_env_exts = retag_exts(rt, env_exts, from_id, to_id)?;
    let new_k_exts = if k_exts.same(env_exts) {
        new_env_exts.clone()
    } else {
        retag_exts(rt, k_exts, from_id, to_id)?
    };
    let ep = epoch(constants_data(kenv0.field(0)));
    let constants = constants_ref(kenv0.field(0));
    let mut kcopy = kenv0.copy_ctor();
    kcopy.set(0, constants_object_with_extra(&rt.host.exts, to_id << SCOPE_BITS | ep, bindings, constants.imported.clone(), constants.extra.clone()));
    kcopy.set(2, rt.host.exts.realizations.modules(to_id, &rt.host.exts.retired_objects));
    kcopy.set(3, new_k_exts);
    kcopy.set(4, Obj::external_word(K_IR_EXTS, to_id));
    let mut copy = env.copy_ctor();
    let map = super::async_consts::async_consts_map(&mut rt.host.exts, kcopy.borrow().field(0), env.field(3));
    copy.set(0, Obj::ctor(0, [kcopy.clone(), kcopy.clone()], 0));
    copy.set(1, new_env_exts);
    copy.set(2, Obj::completed_task(kcopy, rt.tasks.owner_id()));
    copy.set(3, map);
    Ok(copy)
}

/// Make the final `Command.State.env`'s extension versions lasting before `run_in_command_scope` destroys its
/// declaration-local handle maps, without walking `IncrementalState.initialSnap`'s task DAG.
fn own_command_result_env<C: Core>(rt: &mut Rt<H<C>>, out: Ref<'_>) -> R<()> {
    if out.is_scalar() || out.obj_tag() != 0 { return Ok(()); }
    let inc = if out.num_objs() == 2 { out.field(0) } else if out.num_objs() == 3 { out } else { return Ok(()); };
    if inc.is_scalar() || inc.num_objs() < 1 { return Ok(()); }
    let state = inc.field(0);
    if state.is_scalar() || state.num_objs() < 1 { return Ok(()); }
    let cmd_state = state.field(0);
    if cmd_state.is_scalar() || cmd_state.num_objs() < 1 { return Ok(()); }
    let env = cmd_state.field(0);
    if env.is_scalar() || env.num_objs() < 2 { return Ok(()); }
    let mut objects = std::mem::take(&mut rt.host.exts.realizations.objects);
    let r = (|| {
        let exts = env.field(1);
        if exts.external::<super::Version>().is_some() {
            super::own_extension_version(rt, &mut objects, exts)?;
        }
        let checked = env.field(0);
        if !checked.is_scalar() && checked.num_objs() >= 1 {
            let kenv = checked.field(0);
            if !kenv.is_scalar() && kenv.num_objs() >= 4 {
                let k_exts = kenv.field(3);
                if k_exts.external::<super::Version>().is_some() && !k_exts.same(exts) {
                    super::own_extension_version(rt, &mut objects, k_exts)?;
                }
            }
        }
        Ok(())
    })();
    rt.host.exts.realizations.objects = objects;
    r
}

/// Run `IO.processCommandsIncrementally` (when `old?` is `none`) inside a fresh mutable realization scope cloned from
/// `command_state.env`'s context, then freeze the final state into that same scope before leaving. Every command,
/// lookup and `addDecl` then runs directly in the active scope without per-call `fork_realization` / `Info::clone`
/// overhead, and every `Environment` in the returned state (including messages and snapshots) already points to the
/// finalized context.
pub(super) fn run_in_command_scope<C: Core>(
    rt: &mut Rt<H<C>>,
    command_state: Obj,
    f: impl FnOnce(&mut Rt<H<C>>, Obj) -> R<Obj>,
) -> R<Obj> {
    let env = command_state.borrow().field(0);
    let checked = super::Env::of(env)?;
    let src_id = if checked.engine() { checked.scope() } else { 0 };
    if src_id == 0 || rt.host.exts.realizations.active == src_id {
        return super::super::state::isolated(rt, |rt| f(rt, command_state));
    }
    let suspended = suspend_live_scope(rt);
    let src_ctx = rt.host.exts.realizations.context(src_id);
    let run_ctx = register_context(rt, |_slot| Context {
        module: src_ctx.module,
        module_file: src_ctx.module_file,
        body: std::cell::RefCell::new(None),
        template: src_ctx.template.clone(),
        extensions_loaded: src_ctx.extensions_loaded,
        built: Default::default(),
        query_view: Default::default(),
        const2modidx: Default::default(),
        cached_layers: std::cell::Cell::new(src_ctx.cached_layers.get()),
        _slot,
    });
    let run_id = run_ctx._slot.id;
    let (core, enabled, barriers, initial_view, initial_records, retagged_env) = {
        let body = src_ctx.body();
        let retagged = retag_environment(rt, env, src_id, run_id, &body.view.added_at)?;
        let core = rt.elab().m.fork_realization(&body.native);
        (core, body.realizations_enabled.clone(), body.realization_barriers.clone(), body.view.clone(), body.records.clone(), retagged)
    };
    let command_state = replace_field(command_state.borrow(), 0, retagged_env);
    let kinds = rt.elab().k.clone();
    let mut elab = crate::elab::Elab::with_kinds(core, kinds);
    elab.module = src_ctx.module;
    elab.module_file = src_ctx.module_file;
    elab.command.realizations_enabled = enabled;
    elab.realization_barriers = barriers;
    elab.begin_command_records();
    let result = rt.with_replaced_elab(&mut elab, |rt| {
        let mut view = initial_view;
        if !view.layers_ready && let Some([dep, ent, sdep, sent]) = src_ctx.cached_layers.get() {
            view.dependency_layer = dep;
            view.entries_layer = ent;
            view.scoped_dependency_layer = sdep;
            view.scoped_entries_layer = sent;
            view.layers_ready = true;
        }
        view.swap(&mut rt.host.exts);
        let records = super::super::RECORDS.with(|r| r.replace(initial_records));
        let active = std::mem::replace(&mut rt.host.exts.realizations.active, run_id);
        let scopes = &mut rt.host.exts.realizations;
        scopes.next_invocation = scopes.next_invocation.checked_add(1).expect("realization context identities");
        assert!(scopes.next_invocation < BOOTSTRAP_CONTEXT);
        let invocation = std::mem::replace(&mut scopes.invocation, scopes.next_invocation);
        let mut names = super::super::handles::Handles::default();
        rt.host.hs.swap_context(&mut names);
        let fns = rt.host.sync.f;
        let (mvars, lmvars) = (rt.elab().m.num_mvars(), rt.elab().m.num_lmvars());
        let sync = std::mem::replace(&mut rt.host.sync, super::super::state::Sync::for_isolated_scope(fns, mvars, lmvars));
        let reducibility = std::mem::take(&mut rt.host.reducibility);
        let grind = std::mem::take(&mut rt.host.grind_simprocs);
        let command = std::mem::replace(&mut rt.host.command, false);
        let lean_frames = std::mem::replace(&mut rt.host.lean_frames, 0);
        let core_state = rt.host.replace_core_state(None);
        let realizing = std::mem::take(&mut rt.host.realizing);
        let adds_native = rt.host.adds_native.take();
        let result = super::super::state::initial(rt, &[]).and_then(|initial| {
            drop(initial);
            let out = f(rt, command_state)?;
            super::super::messages::freeze(rt);
            own_command_result_env(rt, out.borrow())?;
            Ok(out)
        });
        super::super::messages::freeze(rt);
        ensure_import_layers(rt);
        let final_native = rt.elab().m.realization_environment(false);
        let final_view = View::for_context(&rt.host.exts, rt.host.exts.realizations.declared.clone());
        let final_records = super::super::RECORDS.with(|r| r.borrow().clone());
        let final_enabled = rt.elab().command.realizations_enabled.clone();
        let final_barriers = rt.elab().realization_barriers.clone();
        let final_epoch = rt.host.exts.current_epoch;
        *run_ctx.body.borrow_mut() = Some(ContextBody {
            native: final_native.into(),
            records: final_records,
            realizations_enabled: final_enabled,
            realization_barriers: final_barriers,
            view: final_view,
            epoch: final_epoch,
        });
        rt.host.adds_native = adds_native;
        rt.host.realizing = realizing;
        rt.host.replace_core_state(core_state);
        rt.host.lean_frames = lean_frames;
        rt.host.command = command;
        rt.host.grind_simprocs = grind;
        rt.host.reducibility = reducibility;
        rt.host.sync.end_declaration();
        rt.host.sync = sync;
        rt.host.hs.swap_context(&mut names);
        names.end_declaration();
        rt.host.exts.realizations.active = active;
        rt.host.exts.realizations.invocation = invocation;
        super::super::RECORDS.with(|r| r.replace(records));
        rt.host.exts.forget_terms();
        rt.host.exts.base.clear();
        rt.host.exts.applied = Default::default();
        view.swap(&mut rt.host.exts);
        if view.layers_ready && src_ctx.cached_layers.get().is_none() {
            src_ctx.cached_layers.set(Some([
                view.dependency_layer,
                view.entries_layer,
                view.scoped_dependency_layer,
                view.scoped_entries_layer,
            ]));
        }
        result
    });
    rt.elab().m.restore_realization(elab.m);
    if let Some(ctx) = suspended { *ctx.body.borrow_mut() = None; }
    result
}

/// Extension `index`'s state in context `id` that its view lacks, `build` building it there. A context entered from
/// outside builds from its frozen view and records, so the state is kept with the context; the running context
/// builds it in its live view.
pub(super) fn context_state<C: Core>(rt: &mut Rt<H<C>>, id: usize, index: usize, build: impl FnOnce(&mut Rt<H<C>>) -> R<State>) -> R<State> {
    if rt.host.exts.realizations.active == id { return build(rt); }
    let ctx = rt.host.exts.realizations.context(id);
    if let Some(s) = ctx.built.borrow().get(&index) { return Ok(s.clone()); }
    let s = isolated_scope(rt, id, false, build)?;
    if rt.host.exts.reader_live_epochs.is_some() {
        rt.host.exts.realizations.reader_answers.insert(id);
    }
    ctx.built.borrow_mut().insert(index, s.clone());
    Ok(s)
}

pub(super) fn with_constants<C: Core, T>(rt: &mut Rt<H<C>>, consts: Ref<'_>, f: impl FnOnce(&mut Rt<H<C>>) -> R<T>) -> R<T> {
    with_scope(rt, constants_data(consts) >> SCOPE_BITS, f)
}

#[inline(always)]
pub(super) fn with_environment<C: Core, T>(rt: &mut Rt<H<C>>, env: super::Env<'_>, f: impl FnOnce(&mut Rt<H<C>>) -> R<T>) -> R<T> {
    with_scope(rt, env.scope(), f)
}

/// A write to a saved environment creates a new branch, leaving its declaration-time context intact.
pub(super) fn with_core_environment<C: Core, T>(rt: &mut Rt<H<C>>, state: super::CoreRef<'_>, f: impl FnOnce(&mut Rt<H<C>>) -> R<T>) -> R<T> {
    let id = state.with_value(rt, |st| super::Env::lean(st.env()).scope());
    if id == 0 || rt.host.exts.realizations.active == id { return f(rt); }
    isolated_scope(rt, id, false, |rt| {
        let result = f(rt)?;
        let env = state.get_owned().borrow().env().to_owned();
        let branch = freeze(rt, super::Env::of(env.borrow())?, false)?;
        super::update_state_environment(rt, state, |_, _| branch)?;
        Ok(result)
    })
}

/// Lean code's `addDecl` on the value `env` (borrowed) of a saved environment (`Environment.importEnv?`, the
/// environment after import, or a realization's): Lean's environments are values, so `add` adds to that
/// environment's declaration-time context, and the environment it returns (`Except.ok`) is a branch of its own.
pub(super) fn add_to_saved<C: Core>(rt: &mut Rt<H<C>>, env: super::Env<'_>, add: impl FnOnce(&mut Rt<H<C>>) -> R<Obj>) -> R<Obj> {
    let id = env.scope();
    if id == 0 || rt.host.exts.realizations.active == id { return add(rt); }
    let template = rt.host.exts.realizations.context(id).template.clone();
    isolated_scope(rt, id, false, |rt| {
        let r = add(rt)?;
        if r.borrow().obj_tag() != 1 { return Ok(r); }
        let out = r.borrow().field(0);
        let branch = if out.num_objs() == 8 { freeze_kernel(rt, out, template)? } else { freeze(rt, super::Env::of(out)?, false)? };
        let mut copy = r.unshared();
        copy.set(0, branch);
        Ok(copy)
    })
}

fn context_lookup<C: Core>(rt: &mut Rt<H<C>>, map: Ref<'_>, name: Ref<'_>) -> R<Obj> {
    let f = rt.host.fns.realization_helpers[0];
    helper_obj(rt, f, [map.to_owned(), name.to_owned()])
}

pub(super) fn initialize<C: Core>(rt: &mut Rt<H<C>>, module: Name, env: Ref<'_>) -> R<Obj> {
    let f = rt.host.fns.realization_helpers[1];
    let map = helper_obj(rt, f, [Obj::scalar(0)])?;
    let env = replace_field(env, 6, map.clone());
    // Imported contexts are shared by every branch of this module's environment.
    let context = if let Some(ctx) = rt.host.exts.realizations.imported.get(&module.0) { ctx.clone() } else {
        let saved = freeze(rt, super::Env::of(env.borrow())?, true)?;
        let opts = super::super::options::imported(rt)?.erase();
        let ref_ = Obj::<lean_rt::view::StRef<Any>>::unattached(map).erase();
        rt.host.exts.realizations.memo_cells.entry(ref_.borrow().addr()).or_insert_with(|| (State::of(ref_.borrow()), Default::default()));
        let ctx = State::from(Obj::ctor(0, [saved, opts, ref_], 0));
        rt.host.exts.realizations.imported.insert(module.0, ctx.clone());
        ctx
    };
    Ok(replace_field(env.borrow(), 5, some_obj(context.into_obj())))
}

/// Install the declaration-time root when reconstructing the module's active
/// environment. An existing environment value always carries its own root.
pub(super) fn with_declarations(scopes: &Scopes, env: State) -> State {
    if let Some(map) = &scopes.declared && !env.ref_handle().field(6).same(map.ref_handle()) {
        return State::from(replace_field(env.ref_handle(), 6, map.clone().into_obj()));
    }
    env
}

lean_rt::prim! {
    /// `enableRealizationsForConst (env) (opts) (c) (world)`.
    pub(super) fn enable[C: Core](rt: H<C>, env_arg: Obj, opts: Obj, name_arg: Obj, _w: Erased) -> Obj {
        // Lean checks the declaration and async branch, and constructs the context and its map reference.
        let f = rt.host.fns.realization_helpers[2];
        let result = rt.call_ir_values(f, vec![
            lean_rt::typed::Value::Obj(env_arg.clone()),
            lean_rt::typed::Value::Obj(opts),
            lean_rt::typed::Value::Obj(name_arg.clone()),
            lean_rt::typed::Value::Obj(Obj::scalar(0)),
        ])?;
        enable_after(rt, env_arg.borrow(), name_arg.borrow(), result)
    }
}

/// The rest of `enable`: the declaration-time context of the realizations `result` enabled for `name` in `env`.
fn enable_after<C: Core>(rt: &mut Rt<H<C>>, env: Ref<'_>, name: Ref<'_>, result: Obj) -> R<Obj> {
    let after = result.borrow().field(6);
    if env.field(6).same(after) { return Ok(result); }
    let out = context_lookup(rt, after, name)?;
    let n = super::super::syntax::native_name_ref(&mut rt.host, name);
    let status = super::super::boundary::reducibility_status_cached(rt, env, name.downcast::<lean::Name>().map_err(Trap)?)?;
    use crate::info::Red;
    let status = [Red::Reducible, Red::Semireducible, Red::Irreducible, Red::ImplicitReducible, Red::InstanceReducible][status as usize];
    let env_checked = super::Env::of(env)?;
    if env_checked.scope() == 0 || env_checked.scope() == rt.host.exts.realizations.active {
        rt.elab().enable_lean_realizations(n, status);
    }
    let saved = freeze(rt, env_checked, false)?;
    let saved_id = super::Env::of(saved.borrow())?.scope();
    if saved_id != 0 {
        let saved_ctx = rt.host.exts.realizations.context(saved_id);
        let mut body = saved_ctx.body.borrow_mut();
        if let Some(b) = body.as_mut() {
            let next = b.realizations_enabled.len();
            b.realizations_enabled.entry(n).or_insert(next);
        }
    }
    let mut context = out.borrow().field(0).copy_ctor();
    context.set(0, saved);
    let cell = context.borrow().field(2);
    rt.host.exts.realizations.memo_cells.entry(cell.addr()).or_insert_with(|| (State::of(cell), Default::default()));
    drop(out);
    let f = rt.host.fns.realization_helpers[3];
    let map = helper_obj(rt, f, [after.to_owned(), name.to_owned(), context])?;
    // Publish only after freezing the declaration's environment. Its memo must
    // never acquire a strong reference to itself through the context map.
    if env_checked.scope() == 0 || env_checked.scope() == rt.host.exts.realizations.active {
        rt.host.exts.realizations.declared = Some(State::from(map.clone()));
    }
    let mut copy = result.borrow().copy_ctor();
    copy.set(6, map);
    Ok(copy)
}

pub(super) fn modules_contains<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    let n = a.len();
    if n < 2 { return rt.fallback(a); }
    let Some([map, name]) = rt.object_args(a, [n - 2, n - 1]) else { return rt.fallback(a) };
    let Some(root) = map.external::<Root>() else {
        return rt.fallback(a);
    };
    with_scope(rt, root.get().id, |rt| Ok(lean_module_idx(rt, name)?.is_some() as u64))
}

/// The `const2ModIdx` of module handle `modules` (borrowed as long as `modules`), materialized in its context.
pub(super) fn handle_const2modidx<'a, C: Core>(rt: &mut Rt<H<C>>, modules: Ref<'a>) -> R<Ref<'a>> {
    let root = modules.external::<Root>().expect("a module handle").get();
    if root.id == 0 {
        if let Some(map) = root.const2modidx.get() { return Ok(map.ref_handle()); }
        let map = super::imported_const2modidx(rt)?;
        let _ = root.const2modidx.set(map);
        return Ok(root.const2modidx.get().expect("materialized const2ModIdx").ref_handle());
    }
    let context = root.context.as_ref().expect("a live context root");
    if let Some(map) = context.const2modidx.get() { return Ok(map.ref_handle()); }
    let map = with_scope(rt, root.id, super::module_const2modidx)?;
    if context.const2modidx.set(map).is_err() { unreachable!("a context's const2ModIdx materialized twice"); }
    Ok(context.const2modidx.get().expect("materialized const2ModIdx").ref_handle())
}

/// The context of module handle `map` (borrowed, `K_MODULES`): its root's, or 0 for the build module's own.
pub(super) fn modules_scope(map: Ref<'_>) -> usize {
    map.external::<Root>().expect("a module handle").get().id
}

pub(super) fn value<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    // Specialization can remove dictionaries; the environment, constant, key, action and world remain.
    // Closed values and internal lambdas share the specialization prefix, but are not cache calls.
    let n = a.len();
    if n < 5 { return rt.fallback(a); }
    let Some(_) = rt.object_arg(a, n - 5).filter(|env| env.object_kind() == ObjKind::Ctor(0) && env.num_objs() == 13) else {
        return rt.fallback(a);
    };
    let (key_index, action_index) = (n - 3, n - 2);
    let (Some(_), Some(key), Some(action)) = (rt.object_arg(a, n - 4), rt.object_arg(a, key_index), rt.object_arg(a, action_index)) else {
        return rt.fallback(a);
    };
    let key = owned(rt, key)?;
    let f = rt.host.fns.realization_helpers[4];
    let closure = Obj::closure_of(f, 4, vec![action.to_owned()]);
    let mut args = a.to_vec();
    args[key_index] = key.borrow().word();
    args[action_index] = closure.borrow().word();
    // Lean selects the declaration-time context, owns the promise map, and resets the heartbeat count.
    rt.fallback(&args)
}

lean_rt::prim! {
    /// `Leap.realizeValueIsolated (action) (env) (opts) (world)`.
    pub(super) fn isolated[C: Core](rt: H<C>) for lean_rt::overrides::LeapRealizeValueIsolated => (action, env, opts, _w) -> Obj {
        isolated_in(rt, action.borrow(), super::Env::of(env.borrow())?, opts)
    }
}

/// `realizeValueIsolated` of `action` and `env` in the options `opts`.
fn isolated_in<C: Core>(rt: &mut Rt<H<C>>, action: Ref<'_>, env: super::Env<'_>, opts: Obj<lean_rt::views::Options>) -> R<Obj> {
    let id = env.scope();
    if id == 0 { return trap("a realization needs a declaration-time environment"); }
    // The cache retains the result, not the action. Copy captured local handles only on a miss, while
    // their caller's native name maps are still active.
    let action = owned(rt, action)?;
    crate::elab::hygiene::with_realization_scope(|| isolated_scope(rt, id, false, |rt| {
        rt.elab().command_scope = crate::elab::hygiene::FRONTEND_SCOPE;
        let hygiene = rt.elab().m.opts().hygiene;
        *rt.elab().m.opts_mut() = native_options(rt, opts.borrow().erase())?;
        rt.elab().m.opts_mut().hygiene = hygiene;
        super::super::options::with_inherited(rt, opts.clone(), |rt| {
            let result: Obj = rt.apply_obj(action.clone(), [env.get().to_owned(), opts.clone().erase(), Obj::scalar(0)])?;
            owned(rt, result.borrow())
        })
    }))
}

/// Decode an immutable option snapshot once while it remains the last one used by a realization.
fn native_options<C: Core>(rt: &mut Rt<H<C>>, opts: Ref<'_>) -> R<crate::meta::Opts> {
    if let Some(cached) = &rt.host.exts.realizations.native_options && cached.source.ref_handle().same(opts) {
        return Ok(cached.value);
    }
    let f = rt.host.fns.realization_helpers[5];
    let values = rt.call_objs(f, vec![opts.to_owned()])?;
    let mut value = crate::meta::Opts::default();
    for (i, key) in ["debug.terminalTacticsAsSorry", "backward.isDefEq.respectTransparency", "backward.isDefEq.respectTransparency.types",
        "maxSynthPendingDepth", "autoImplicit", "relaxedAutoImplicit", "match.ignoreUnusedAlts", "Elab.async",
        "maxHeartbeats", "synthInstance.maxHeartbeats", "backward.inferInstanceAs.wrap.reuseSubInstances",
        "tactic.hygienic", "tactic.simp.trace", "tactic.skipAssignedInstances", "backward.inferInstanceAs.wrap",
        "backward.inferInstanceAs.wrap.instances", "backward.inferInstanceAs.wrap.data", "autoLift",
        "backward.isDefEq.lazyWhnfCore", "backward.isDefEq.lazyProjDelta", "backward.isDefEq.implicitBump",
        "backward.isDefEq.throwOnStuckAfterApp", "backward.isDefEq.respectTransparency.instanceSearchTypes",
        "backward.whnf.reducibleClassField", "backward.synthInstance.canonInstances", "simp.rfl.checkTransparency"].iter().enumerate() {
        value.set(key, values.borrow().array_get(i).str());
    }
    rt.host.exts.realizations.native_options = Some(NativeOptions { source: State::of(opts), value });
    Ok(value)
}

#[cfg(test)]
mod tests {
    use crate::elab::lean_meta::lend::Lend as _;
    use super::*;

    #[test]
    fn realization_templates_release_replaced_native_fields() {
        let state = Obj::string("native environment state");
        let mut kernel = Obj::ctor(0, [state.clone(), Obj::scalar(2), state.clone(), state.clone(), Obj::scalar(3), Obj::scalar(9), Obj::scalar(10), Obj::scalar(4)], 1);
        kernel.set_scalar_field::<u8>(8, 0, 1);
        let base = Obj::ctor(0, [kernel.clone(), kernel.clone()], 0);
        let task = Obj::completed_task(kernel, 1);
        // `asyncConstsMap`: a collection Lean code made at the private level, none at the public one.
        let collection = Obj::string("collection Lean code made");
        let collection_at = collection.borrow().addr();
        let async_consts = Obj::ctor(0, [collection, Obj::scalar(0)], 0);
        let env = State::from(Obj::ctor(0, [base, state.clone(), task, async_consts, Obj::scalar(6), Obj::scalar(7), Obj::scalar(8), Obj::scalar(0), Obj::scalar(0), Obj::scalar(0), Obj::scalar(0), Obj::scalar(0), Obj::scalar(0)], 2));
        let template = environment_template(env.ref_handle());
        drop(env);
        assert_eq!(state.borrow().ref_count(), 1, "the template must not retain overwritten native state");
        let template = template.ref_handle();
        let kernel = template.field(0).field(0);
        assert!([1, 4, 7].iter().zip([2, 3, 4]).all(|(&i, n)| kernel.field(i).same(Ref::scalar(n))));
        assert_eq!(kernel.scalar_field::<u8>(8, 0), 1);
        let map = template.field(3);
        assert_eq!(map.field(0).addr(), collection_at);
        assert!(map.field(1).same(Ref::scalar(0)));
        assert_eq!(map.field(0).ref_count(), 1, "the template keeps the collection as the base of later views");
        for i in 4..7 { assert!(template.field(i).same(Ref::scalar(i + 2))); }
    }

    #[test]
    fn captured_views_share_history_and_leave_derived_caches_with_the_caller() {
        let mut exts = Exts::default();
        for _ in 0..7 { exts.enter_constants_epoch(Name(2), exts.newest_epoch(), &[]); }
        exts.added_at.insert(10, Binding::new(Name(2), 3, None), 7);
        exts.envs.insert(1, State::from(Obj::scalar(11)));
        exts.consts.insert(2, (super::ConstVersion { kind: 2, ty: crate::expr::Expr(0), value: None }, State::from(Obj::scalar(12))));
        let found = Obj::<lean_rt::views::Name>::of_str("found");
        exts.found.insert(found.borrow().erase());
        exts.found_imported.insert(found.borrow().erase());
        exts.found_imported_public.insert(found.borrow().erase());
        let checked = State::from(Obj::string("checked environment"));
        let kernel = Obj::ctor(0, std::array::from_fn::<Obj, 8, _>(|_| Obj::scalar(0)), 1);
        let kernel = kernel.borrow().downcast::<lean_rt::views::KernelEnvironment>().unwrap().to_owned();
        exts.checked_env = Some(CheckedEnvironment {
            object: checked.clone(),
            kernel: State::from(kernel.erase()),
            scope: 0,
            exporting: false,
            no_lean_async: true,
            no_extra: true,
        });
        let dependency = exts.intern_module("Dependency");
        exts.order = vec![(dependency, true)].into();
        let declarations = Obj::string("module declaration contexts");
        exts.realizations.declared = Some(State::of(declarations.borrow()));
        let root = View::for_context(&exts, None);
        assert!(root.declared.is_none());
        assert_eq!(declarations.borrow().ref_count(), 2);
        let captured = View::capture(&mut exts);
        assert_eq!(captured.current_epoch, 7);
        assert_eq!(captured.added_at.get(&10).map(|b| b.epoch), Some(3));
        assert!(captured.envs.is_empty());
        assert!(captured.consts.is_empty());
        assert!(captured.found.is_empty());
        assert!(captured.found_imported.is_empty());
        assert!(captured.found_imported_public.is_empty());
        assert!(captured.checked_env.is_none());
        assert!(exts.envs[&1].ref_handle().same(Ref::scalar(11)));
        assert!(exts.consts[&2].1.ref_handle().same(Ref::scalar(12)));
        assert!(exts.found.contains(found.borrow().erase()));
        assert!(exts.found_imported.contains(found.borrow().erase()));
        assert!(exts.found_imported_public.contains(found.borrow().erase()));
        drop(found);
        assert!(exts.checked_env.as_ref().is_some_and(|s| s.object.ref_handle().same(checked.ref_handle())));
        assert_eq!(checked.ref_handle().ref_count(), 2);
        assert_eq!(captured.order.as_ptr(), exts.order.as_ptr());
        assert!(captured.is_current(&exts));
        let project = exts.intern_module("Project");
        exts.order.push((project, false));
        assert_eq!(captured.order.len(), 1);
        assert!(!captured.is_current(&exts));
        let again = View::capture(&exts);
        exts.base.insert(4, State::from(Obj::scalar(14)));
        assert!(again.base.is_empty());
        assert!(!again.is_current(&exts));
        exts.added_at.insert(10, Binding::new(Name(2), 8, None), 8);
        exts.added_at.insert(20, Binding::new(Name(2), 9, None), 9);
        assert_eq!(captured.added_at.get(&10).map(|b| b.epoch), Some(3));
        assert!(!captured.added_at.contains_key(&20));
        exts.forget_terms();
        assert!(exts.checked_env.is_none());
        assert_eq!(checked.ref_handle().ref_count(), 1);
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH and lake build RealizeTests"]
    fn imported_constants_keep_their_own_module_indices() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            super::super::super::set_imports(&["RealizeTests".into()]);
            let mut layer = super::super::super::Meta::<Native>::load().expect("LEAP_LEAN_PATH");
            let mut elab = crate::elab::Elab::new(Native::new(crate::env::Store::empty(), crate::env::Env::new(vec![]), crate::info::Info::default()));
            layer.rt.with_test_elab(&mut elab, |rt| {
                let header = header(rt, Name::ANON).unwrap();
                let data = header.ref_handle().field(7);
                let module = (1..data.array_size()).map(|i| data.array_get(i)).find(|m| m.field(1).array_size() > 0).unwrap();
                let name = module.field(1).array_get(0).downcast::<lean::Name>().unwrap();
                let other = Obj::array([module.to_owned()].into_iter());
                let map = imported_consts_handle(&rt.host.exts, other.borrow());
                assert!(map.ref_handle().same(imported_consts_handle(&rt.host.exts, other.borrow()).ref_handle()));
                drop(other);
                let caller = imported_consts_handle(&rt.host.exts, data);
                assert!(!map.ref_handle().same(caller.ref_handle()));
                let cache = Obj::none();
                let old = rt.host.exts.imported_consts_cache.len();
                let entry = imported_lookup::<_, true>(rt, map.ref_handle(), || cache.borrow(), name).unwrap();
                let ImportedLookup::Lean(value) = entry else { panic!("expected the projected module's tree") };
                assert!(value.borrow().field(0).field(0).same(module.field(2).array_get(0)));
                let again = imported_lookup::<_, true>(rt, map.ref_handle(), || cache.borrow(), name).unwrap();
                assert_eq!(again.index().unwrap(), Some(0));
                let tree = handle_field(rt, map.ref_handle(), 1, K_IMPORTED_CONSTS).unwrap();
                assert!(tree.same(handle_field(rt, map.ref_handle(), 1, K_IMPORTED_CONSTS).unwrap()));
                let owned = map.ref_handle().external::<ImportedConstsHandle>().unwrap().get().materialized.get().unwrap().borrow();
                let cache = owned.cache().get().unwrap().to_owned();
                let entries = cache.borrow().external::<LookupCacheTable>().unwrap().get();
                assert_eq!(entries.entries.borrow().len(), 1);
                drop(map);
                assert_eq!(cache.borrow().ref_count(), 1);
                assert_eq!(rt.host.exts.imported_consts_cache.len(), old);

                // A header made from the runtime images is independent of the installed
                // directory, even when it is the active header.
                rt.elab().m.modules = Some(crate::modules::Modules::empty());
                rt.elab().module = Name::ANON;
                let empty = Obj::none();
                let found = imported_lookup::<_, false>(rt, caller.ref_handle(), || empty.borrow(), name).unwrap();
                assert!(found.index().unwrap().is_some());
            });
        }).unwrap().join().unwrap();
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH and lake build RealizeTests"]
    fn imported_build_parts_are_independent_of_the_realization_reading_them() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            super::super::super::set_imports(&["RealizeTests".into()]);
            let mut layer = super::super::super::Meta::<Native>::load().expect("LEAP_LEAN_PATH");
            let mut elab = crate::elab::Elab::new(Native::new(crate::env::Store::empty(), crate::env::Env::new(vec![]), crate::info::Info::default()));
            layer.rt.with_test_elab(&mut elab, |rt| {
                use lean_rt::region::module_data::{CONSTANTS, CONST_NAMES, IMPORTS};
                let dep = rt.elab().m.n("Projection.Dependency");
                let consumer = rt.elab().m.n("Projection.Consumer");
                let root = rt.elab().m.n("Projection.Root");
                let n = rt.elab().m.n("Projection.proposition");
                rt.elab().m.modules = Some(crate::modules::Modules::empty());
                let before = rt.elab().m.realization_environment(false);
                let d = rt.elab().m.modules.as_mut().unwrap().add_module(dep, &[], true);
                rt.elab().m.enter_module(dep);
                let prop = rt.elab().m.st.prop();
                let one = rt.elab().m.st.lv.succ(crate::level::Level(0));
                let ty = rt.elab().m.st.sort(one);
                let kind = Kind::Def { value: prop, hints: Hints::Abbrev, all: crate::env::Block::Alone, partial: false };
                rt.elab().m.add_const(Const { name: n, lparams: vec![], ty, kind, unsafe_: false }, Exported::Axiom);
                rt.elab().m.modules.as_mut().unwrap().add_module(consumer, &[(d, true, false, false)], true);
                rt.elab().m.enter_module(consumer);
                rt.elab().module = consumer;
                let id = rt.host.exts.intern_module("Projection.Dependency");
                let public = build_module_data(rt, dep, id, Some(OLeanLevel::Exported)).unwrap();
                let private = build_module_data(rt, dep, id, Some(OLeanLevel::Private)).unwrap();
                let ir = build_module_data(rt, dep, id, None).unwrap();
                let data = Obj::array([ir.clone().into_obj(), private.clone().into_obj()].into_iter());
                let map = imported_consts_handle(&rt.host.exts, data.borrow());
                let name = super::super::super::syntax::lean_name_owned(&mut rt.host, n);
                let cache = Obj::none();
                // For the exported part read just the names while the module is current.
                assert_eq!(module_data_field(rt, public.ref_handle(), CONST_NAMES).unwrap().array_size(), 1);
                let mut earlier = rt.elab().m.fork_realization(&before);
                let mut nested = crate::elab::Elab::new(earlier.fork_realization(&before));
                rt.with_replaced_elab(&mut nested, |rt| {
                    assert!(rt.elab().m.modules.as_ref().unwrap().index(dep).is_none());
                    assert!(rt.elab().m.env.index_of(n).is_none());
                    assert_eq!(module_data_field(rt, public.ref_handle(), CONSTANTS).unwrap().array_get(0).obj_tag(), 0);
                    assert_eq!(module_data_field(rt, private.ref_handle(), IMPORTS).unwrap().array_size(), 0);
                    for i in [CONST_NAMES, CONSTANTS] {
                        assert_eq!(module_data_field(rt, ir.ref_handle(), i).unwrap().array_size(), 0);
                    }
                    // Materializing the private tree reads both fields for the first time.
                    let found = imported_lookup::<_, true>(rt, map.ref_handle(), || cache.borrow(), name.borrow()).unwrap();
                    let ImportedLookup::Lean(value) = found else { panic!("foreign header") };
                    assert_eq!(value.borrow().field(0).field(0).obj_tag(), 1);
                    assert_eq!(value.borrow().field(0).field(1).unbox(), 1);
                });
                earlier.restore_realization(nested.m);
                rt.elab().m.restore_realization(earlier);
                assert_eq!(module_data_field(rt, private.ref_handle(), CONST_NAMES).unwrap().array_size(), 1);

                let key = (vec![(dep, true, false, false)], OLeanLevel::Exported, 0, false);
                let native = rt.elab().m.import_root(root, &key.0, true, false).ok().unwrap();
                let opts = super::super::super::options::caller(rt).unwrap().erase();
                let initial = import_root_environment(rt, root, native.environment, &[], &[], key.clone(), opts.borrow()).unwrap().ok().unwrap();
                let old = super::Env::lean(initial.borrow()).kernel().field(7).field(7).to_owned();
                drop(initial);
                rt.host.exts.forget_module_headers();
                let reused = reused_import_root(rt, &key, opts.borrow()).unwrap().unwrap();
                let env = super::Env::lean(reused.borrow());
                assert!(old.borrow().same(rt.host.exts.headers[&root.0].header.ref_handle().field(7)));
                let projected = imported_projection(env);
                with_scope(rt, env.scope(), |rt| {
                    rt.elab().m.set_hidden_names(&[n]);
                    let found = imported_lookup::<_, true>(rt, projected.ref_handle(), || cache.borrow(), name.borrow())?;
                    let ImportedLookup::Native(Some(entry)) = found else { panic!("a reused import root's native declaration") };
                    assert_eq!(entry.position, 0);
                    assert!(entry.axiom);
                    assert_eq!(indexed_constant_obj(&mut rt.host, entry.constant, entry.axiom).borrow().obj_tag(), 0);
                    Ok(())
                }).unwrap();
            });
        }).unwrap().join().unwrap();
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH and lake build RealizeTests"]
    fn generic_realizations_keep_their_context_and_discard_computation_state() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            super::super::super::set_imports(&["RealizeTests".into()]);
            let mut layer = super::super::super::Meta::<Native>::load().expect("LEAP_LEAN_PATH");
            let mut elab = crate::elab::Elab::new(Native::new(crate::env::Store::empty(), crate::env::Env::new(vec![]), crate::info::Info::default()));
            layer.rt.with_test_elab(&mut elab, |rt| {
                let graph = Obj::ctor(0, [Obj::string("command-local conversion memo")], 0);
                let retained = owned(rt, graph.borrow()).unwrap();
                drop(graph);
                assert!(!retained.is_exclusive());
                rt.host.exts.forget_file_terms();
                // The conversion memo let it go; the index of published immutable graphs keeps it while anything else does.
                assert_eq!(retained.borrow().ref_count(), 2);
                assert_eq!(retained.borrow().field(0).str(), "command-local conversion memo");
                drop(retained);
                let opts = super::super::super::options::caller(rt).unwrap().erase();
                let profile = rt.profile.replace(lean_rt::interp::Profile::new(u64::MAX, || 0));
                let original = native_options(rt, opts.borrow()).unwrap();
                let calls = rt.profile.as_ref().unwrap().calls;
                assert_eq!(native_options(rt, opts.borrow()).unwrap().max_synth_pending_depth, original.max_synth_pending_depth);
                assert_eq!(rt.profile.as_ref().unwrap().calls, calls);
                rt.profile = profile;
                rt.elab().command.scope.options.push(("maxSynthPendingDepth".into(), "9".into()));
                let changed = super::super::super::options::caller(rt).unwrap().erase();
                rt.elab().command.scope.options.pop();
                assert_eq!(native_options(rt, changed.borrow()).unwrap().max_synth_pending_depth, 9);
                assert_eq!(native_options(rt, opts.borrow()).unwrap().max_synth_pending_depth, original.max_synth_pending_depth);
                drop((changed, opts));
                let state = Obj::string("retained extension state");
                let mut states = ExtensionStates::default();
                states.insert(0, State::of(state.borrow()));
                let version = rt.host.exts.push_version(states, 0);
                let index = exts_version(version.borrow()).unwrap();
                let root = Obj::ctor(0, [version.erase()], 0);
                let retained = owned(rt, root.borrow()).unwrap();
                drop(root);
                rt.host.exts.realizations.end_declaration();
                rt.host.exts.collect_versions();
                assert_eq!(state.borrow().ref_count(), 2);
                assert!(rt.host.exts.versions[index - 1][&0].ref_handle().same(state.borrow()));
                drop(retained);
                rt.host.exts.collect_versions();
                assert!(rt.host.exts.versions[index - 1].is_empty());
                assert_eq!(state.borrow().ref_count(), 1);
                drop(state);
                let tasks = rt.find_str("Leap.RealizeTests.tasks").unwrap();
                let out = rt.call_objs(tasks, vec![Obj::scalar(0)]).unwrap();
                drop(est_value_obj(rt, out, "promise semantics").unwrap());
                let n = rt.elab().m.n("realizationFixture");
                let ty = rt.elab().m.st().prop();
                let ty = rt.elab().m.st().persist(ty).unwrap();
                rt.elab().m.env.push(crate::env::Const { name: n, lparams: vec![], ty, kind: Kind::Axiom, unsafe_: false });
                let key = rt.elab().m.new_mvar(ty, crate::meta::MKind::Natural);
                let key_handle = expr(&mut rt.host, key);
                let key = key_handle.borrow();
                let bootstrap_child = super::super::super::fun(rt, "Leap.RealizeTests.bootstrapChild");
                let reference = rt.call_objs(bootstrap_child, vec![Obj::scalar(0)]).unwrap();
                let cell = reference.borrow().as_any_ref().unwrap();
                drop(cell.swap(rt, key_handle.clone()).unwrap());
                // A nonpersistent child was written into a persistent reference during initialization.
                assert!(!cell.get_owned().borrow().same(key));
                assert_eq!(cell.cell_context(), ESCAPED_CONTEXT);
                let closed = expr(&mut rt.host, ty);
                let first = Obj::ctor(0, [closed], 0);
                super::super::super::handles::make_lasting(&mut rt.host, first.borrow(), Ref::scalar(0)).unwrap();
                let first_at = first.borrow().addr();
                drop(first);
                let reused = Obj::ctor(0, [key.to_owned()], 0);
                assert_eq!(reused.borrow().addr(), first_at);
                assert!(super::super::super::handles::make_lasting(&mut rt.host, reused.borrow(), Ref::scalar(0)).is_err());
                drop(reused);
                // A local handle beside a reference back to its parent requires a copied cyclic graph.
                let reference = Obj::<lean_rt::view::StRef<Any>>::unattached(Obj::scalar(0));
                let graph = Obj::ctor(0, [reference.clone().erase(), key.to_owned()], 0);
                reference.borrow().update_in_place(rt, |_, _| Ok((graph.clone(), ()))).unwrap();
                let copy = owned(rt, graph.borrow()).unwrap();
                assert!(!copy.borrow().same(graph.borrow()));
                assert!(copy.borrow().field(0).same(reference.borrow()));
                assert!(reference.borrow().get(rt).same(copy.borrow()));
                assert!(!copy.borrow().field(1).same(key));
                reference.borrow().update_in_place(rt, |_, _| Ok((Obj::scalar(0), ()))).unwrap();
                drop((copy, graph));
                let env_root = environment(rt, Name::ANON).unwrap();
                let env = env_root.ref_handle();
                let auxiliary = rt.elab().m.n("isolatedAuxiliary");
                rt.elab().m.aux.push(crate::env::Const { name: auxiliary, lparams: vec![], ty, kind: Kind::Axiom, unsafe_: false }, crate::modules::Exported::AsIs);
                let cached_index = usize::MAX >> 2;
                let cached = Obj::string("captured extension state");
                let cached_at = cached.borrow().addr();
                rt.host.exts.base.insert(cached_index, State::from(cached));
                // An older environment carries its own declaration root. A
                // command can advance that root before the first cache read.
                let current = rt.host.exts.realizations.declared.take();
                let insert = rt.host.fns.realization_helpers[3];
                let next_name = Obj::<lean::Name>::of_str("nextContext").erase();
                let next = State::from(helper_obj(rt, insert, [
                    env.field(6).to_owned(), next_name, env.field(5).field(0).to_owned(),
                ]).unwrap());
                rt.host.exts.realizations.declared = Some(next.clone());
                let frozen = freeze(rt, super::Env::lean(env), false).unwrap();
                let frozen_id = super::Env::lean(frozen.borrow()).scope();
                with_scope(rt, frozen_id, |rt| {
                    let saved = rt.host.exts.realizations.declared.as_ref().unwrap();
                    assert!(saved.ref_handle().same(env.field(6)));
                    rt.host.exts.realizations.declared = Some(next.clone());
                    let first = environment(rt, Name::ANON)?;
                    let second = environment(rt, Name::ANON)?;
                    assert!(first.ref_handle().field(6).same(next.ref_handle()));
                    assert!(second.ref_handle().same(first.ref_handle()));
                    Ok(())
                }).unwrap();
                rt.host.exts.realizations.declared = current;
                drop(next);
                let ext = Obj::ctor(0, [Obj::scalar(cached_index)], 0);
                let invocation = rt.host.exts.realizations.next_invocation;
                let version = exts_version(super::Env::of(frozen.borrow()).map(|e| e.exts()).unwrap()).unwrap();
                assert_eq!(super::super::state(rt, ext.borrow(), version).unwrap().ref_handle().addr(), cached_at);
                assert_eq!(built_state(rt, ext.borrow(), super::Env::lean(frozen.borrow())).unwrap().unwrap().ref_handle().addr(), cached_at);
                {
                    let context = rt.host.exts.realizations.context(super::Env::lean(frozen.borrow()).scope());
                    assert!(context.body().view.base.ptr_eq(&rt.host.exts.base));
                    install_state(rt, cached_index, State::from(Obj::string("later state")), "test").unwrap();
                    assert!(!context.body().view.base.ptr_eq(&rt.host.exts.base));
                    assert_eq!(version_state(rt, version, cached_index).map(|o| o.ref_handle().addr()), Some(cached_at));
                }
                assert_eq!(rt.host.exts.realizations.next_invocation, invocation);
                drop(ext);
                // Unresolving a name in a saved message tries the same candidates
                // repeatedly. Only a distinct query needs another context switch.
                let absent = Obj::<lean::Name>::of_str("absentCandidate");
                rt.host.formatting_message = true;
                for (skip, entered) in [(true, 1), (true, 1), (false, 2), (false, 2)] {
                    let env = super::Env::lean(frozen.borrow());
                    assert_eq!(super::super::environment_contains(rt, env, absent.borrow().erase(), skip).unwrap(), 0);
                    assert_eq!(rt.host.exts.realizations.next_invocation, invocation + entered);
                }
                rt.host.formatting_message = false;
                rt.host.format_names = Default::default();
                let auxiliary = super::super::super::syntax::lean_name_owned(&mut rt.host, auxiliary);
                let auxiliary = auxiliary.borrow().erase();
                let constant = lookup_constant(rt, super::Env::lean(frozen.borrow()), auxiliary).unwrap().unwrap();
                assert_eq!(constant.ref_handle().obj_tag(), 0);
                // Ours and the frozen context's kept answer, which a second lookup returns.
                assert_eq!(constant.ref_handle().ref_count(), 2);
                let again = lookup_constant(rt, super::Env::lean(frozen.borrow()), auxiliary).unwrap().unwrap();
                assert!(again.ref_handle().same(constant.ref_handle()));
                drop(again);
                let map = frozen.borrow().field(0).field(0).field(0);
                // A DeclKeyedMap retains just the imported half of the frozen ConstMap.
                let projected = handle_field(rt, map, 0, K_CONSTS).unwrap().to_owned();
                let from_map = constants_find(rt, map, auxiliary).unwrap().unwrap();
                assert_eq!(from_map.ref_handle().obj_tag(), 0);
                assert_eq!(from_map.ref_handle().ref_count(), 1);
                drop(constant);
                drop(from_map);
                let id = super::Env::lean(frozen.borrow()).scope();
                let temporary = Obj::string("isolated constant cache");
                with_scope(rt, id, |rt| {
                    let version = (super::ConstVersion { kind: 2, ty: crate::expr::Expr(0), value: None }, State::of(temporary.borrow()));
                    assert!(rt.host.exts.consts.insert(u32::MAX, version).is_none());
                    Ok(())
                }).unwrap();
                assert_eq!(temporary.borrow().ref_count(), 1);
                drop(temporary);
                let state = Obj::string("isolated extension state");
                let descriptor = Obj::string("isolated extension descriptor");
                let retained = with_scope(rt, id, |rt| {
                    assert!(rt.host.exts.base.insert(usize::MAX, State::of(state.borrow())).is_none());
                    assert!(rt.host.exts.applied.insert(usize::MAX, (State::of(descriptor.borrow()), 0)).is_none());
                    Ok(State::of(state.borrow()))
                }).unwrap();
                assert_eq!(state.borrow().ref_count(), 2);
                assert_eq!(descriptor.borrow().ref_count(), 1);
                drop(retained);
                assert_eq!(state.borrow().ref_count(), 1);
                drop((state, descriptor));
                let borrowed = Obj::string("isolated built-state lookup");
                let index = usize::MAX >> 1;
                let ext = Obj::ctor(0, [Obj::scalar(index)], 0);
                let retained = with_scope(rt, id, |rt| {
                    assert!(rt.host.exts.base.insert(index, State::of(borrowed.borrow())).is_none());
                    Ok(built_state(rt, ext.borrow(), super::Env::of(frozen.borrow())?)?.unwrap())
                }).unwrap();
                assert_eq!(borrowed.borrow().ref_count(), 2);
                drop(retained);
                assert_eq!(borrowed.borrow().ref_count(), 1);
                drop((borrowed, ext));
                let discarded = Obj::string("failed realization extension state");
                let result: R<()> = with_scope(rt, id, |rt| {
                    assert!(rt.host.exts.base.insert(usize::MAX, State::of(discarded.borrow())).is_none());
                    trap("realization fixture failure")
                });
                assert!(result.is_err());
                assert_eq!(discarded.borrow().ref_count(), 1);
                drop(discarded);
                let branch = rt.host.exts.push_version(Default::default(), id);
                let root = Obj::ctor(0, [frozen.borrow().field(0).field(0).field(0).to_owned()], 0);
                drop(owned(rt, root.borrow()).unwrap());
                drop((root, frozen));
                rt.host.exts.forget_file_terms();
                assert!(rt.host.exts.realizations.contexts[id - 1].upgrade().is_some());
                drop(branch);
                rt.host.exts.forget_file_terms();
                // The index of published immutable graphs keeps the converted root, and the branch's extension states its
                // context, until they are swept: the module's end releases what only the index holds, and the declaration's
                // end the dead versions and the declaration's states.
                rt.host.exts.realizations.end_module();
                rt.host.exts.end_declaration();
                assert!(rt.host.exts.realizations.contexts[id - 1].upgrade().is_none());
                let name = auxiliary.downcast::<lean::Name>().unwrap();
                let cache = Obj::none();
                let invocation = rt.host.exts.realizations.next_invocation;
                let found = imported_lookup::<_, false>(rt, projected.borrow(), || cache.borrow(), name).unwrap();
                assert_eq!(found.index().unwrap(), None);
                assert_eq!(rt.host.exts.realizations.next_invocation, invocation);
                rt.host.exts.realizations.forget_imported();
                rt.host.exts.forget_terms();
                let held = State::from(freeze(rt, super::Env::lean(env), false).unwrap());
                let held_id = super::Env::lean(held.ref_handle()).scope();
                let held_context = rt.host.exts.realizations.context(held_id);
                let slots = rt.host.exts.realizations.contexts.len();
                for _ in 0..8 {
                    let temporary = State::from(freeze(rt, super::Env::lean(env), false).unwrap());
                    let temporary_id = super::Env::lean(temporary.ref_handle()).scope();
                    assert_ne!(temporary_id, held_id);
                    let context = rt.host.exts.realizations.context(temporary_id);
                    drop(temporary);
                    rt.host.exts.forget_terms();
                    assert!(rt.host.exts.realizations.contexts[temporary_id - 1].upgrade().is_some());
                    drop(context);
                    rt.host.exts.forget_terms();
                    assert!(Weak::ptr_eq(&rt.host.exts.realizations.contexts[temporary_id - 1], &Weak::new()));
                    assert!(Rc::ptr_eq(&held_context, &rt.host.exts.realizations.context(held_id)));
                }
                assert!(rt.host.exts.realizations.contexts.len() <= slots + 1);
                let found = imported_lookup::<_, false>(rt, projected.borrow(), || cache.borrow(), name).unwrap();
                assert_eq!(found.index().unwrap(), None);
                drop(projected);
                drop(held_context);
                drop(held);
                rt.host.exts.forget_terms();
                let cell = Obj::<lean_rt::view::StRef<Any>>::unattached(Obj::scalar(0)).erase();
                let (copy, immutable) = owned_state(rt, cell.borrow()).unwrap();
                assert!(!immutable);
                drop((copy, cell));
                let f = rt.find_str("Leap.RealizeTests.asyncExtensions").unwrap();
                let branch = rt.call_objs(f, vec![env.to_owned(), Obj::scalar(0)]).unwrap();
                let completed = State::from(completed_environment(rt, env, super::Env::lean(branch.borrow())).unwrap());
                let indices = changed_plain_extensions(rt, env, super::Env::lean(completed.ref_handle())).unwrap();
                assert_eq!(indices.len(), 2);
                carry(rt, super::Env::lean(completed.ref_handle()), &indices).unwrap();
                let f = rt.find_str("Leap.RealizeTests.checkAsyncExtensions").unwrap();
                let out = rt.call_objs(f, vec![env.to_owned(), Obj::scalar(0)]).unwrap();
                drop(est_value_obj(rt, out, "completed command extensions").unwrap());
                drop((branch, completed));
                rt.host.exts.base.clear();
                let name = super::super::super::syntax::lean_name_owned(&mut rt.host, n).erase();
                let first = rt.find_str("Leap.RealizeTests.first").unwrap();
                let out = rt.call_objs(first, vec![env.to_owned(), name.clone(), key.to_owned(), Obj::scalar(0)])
                    .unwrap_or_else(|e| panic!("{e:?}: {}", rt.trap_frames()));
                let out = est_value_obj(rt, out, "realization first phase").unwrap();
                let retained = owned(rt, out.borrow()).unwrap();
                drop(out);
                rt.host.hs.end_declaration();
                rt.host.sync.end_declaration();
                rt.host.exts.end_declaration();
                rt.elab().m.reset();
                drop(super::super::super::state::initial(rt, &[]).unwrap());
                let (saved_env, saved_key, result, level) = {
                    let retained = retained.borrow();
                    let tail = retained.field(1);
                    let result = tail.field(1);
                    (retained.field(0).to_owned(), tail.field(0).to_owned(), result.field(0).to_owned(), result.field(1).to_owned())
                };
                let second = rt.find_str("Leap.RealizeTests.second").unwrap();
                let out = rt.call_objs(second, vec![saved_env.clone(), name.clone(), saved_key.clone(), result, level, Obj::scalar(0)]).unwrap();
                drop(est_value_obj(rt, out, "realization second phase").unwrap());
                rt.host.hs.end_declaration();
                rt.host.sync.end_declaration();
                rt.host.exts.end_declaration();
                rt.elab().m.reset();
                drop(super::super::super::state::initial(rt, &[]).unwrap());
                let third = rt.find_str("Leap.RealizeTests.third").unwrap();
                let out = rt.call_objs(third, vec![saved_env, name.clone(), saved_key, Obj::scalar(0)]).unwrap();
                drop(est_value_obj(rt, out, "late mutable realization result").unwrap());
                drop(retained);
                let dir = std::env::temp_dir().join(format!("leap-realization-imports-{}", std::process::id()));
                std::fs::create_dir_all(&dir).unwrap();
                std::fs::write(dir.join("modules.txt"), "RealizeTests\nSource\n").unwrap();
                std::fs::write(dir.join("imports.txt"), "\n0pa\n").unwrap();
                let records = [1, 1].map(|n| crate::env::ModuleRec { hash: 0, bounds: [0, 0, 0, 0, 0, 0, 0, n] });
                std::fs::write(dir.join("modules.bin"), bytemuck::cast_slice(&records)).unwrap();
                std::fs::write(dir.join("dups.bin"), []).unwrap();
                std::fs::write(dir.join("visibility.jsonl"), "{\"module\":true}\n{\"module\":true}\n").unwrap();
                let e = rt.elab();
                e.m.modules = Some(crate::modules::Modules::load(&dir, &mut e.m.st.names, &e.m.env));
                e.m.modules.as_mut().unwrap().reserve_constants(e.m.env.len());
                e.module = e.m.n("Source");
                e.module_file = true;
                e.m.enter_module(e.module);
                e.project_options.push(("maxRecDepth".into(), "321".into()));
                let module = e.module;
                enter_module(rt, &[("RealizeTests".into(), true), ("Source".into(), true)], &[("RealizeTests".into(), true)], |_| true);
                let env_root = environment(rt, module).unwrap();
                let env_obj = env_root.ref_handle().to_owned();
                let f = rt.find_str("Leap.RealizeTests.imported").unwrap();
                let out = rt.call_objs(f, vec![env_obj.clone(), name, Obj::scalar(0)])
                    .unwrap_or_else(|e| panic!("{e:?}: {}", rt.trap_frames()));
                drop(est_value_obj(rt, out, "imported realizations").unwrap());
                let f = rt.find_str("Leap.RealizeTests.importedBranch").unwrap();
                let out = rt.call_objs(f, vec![env_obj, Obj::scalar(0)])
                    .unwrap_or_else(|e| panic!("{e:?}: {}", rt.trap_frames()));
                drop(est_value_obj(rt, out, "imported environment branches").unwrap());
                std::fs::remove_dir_all(dir).unwrap();
            });
        }).unwrap().join().unwrap();
    }
}
