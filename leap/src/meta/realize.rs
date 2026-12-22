//! Native computations in Lean's declaration-time realization environments. The term store and immutable
//! declaration data are shared; metavariable names, local contexts, caches and auxiliary declarations are local
//! to the computation.
use super::{Meta, Opts};
use crate::{env::{Env, Store}, info::{Info, UnificationHintScopes}, modules::ModuleSet, name::Name};

pub(super) struct Parent {
    independent_locals: bool,
    /// The import roots (`RootKernels::key`) of the caller's environment and of this one, when their kernels differ:
    /// the caller's kernel waits while this one's is `Meta::kernel`.
    kernels: Option<(Option<u32>, Option<u32>)>,
    /// The installed modules behind shared, lazy ModuleData projections. A realization's
    /// own module view can predate the installation of the module being inspected.
    installed: Option<crate::modules::Modules>,
    walk: crate::env::Walk,
    wf: crate::shared::Shared<rustc_hash::FxHashMap<Name, crate::env::WfEqnInfo>>,
    structural: crate::shared::Shared<rustc_hash::FxHashMap<Name, crate::env::StructuralEqnInfo>>,
}

/// The kernels of the import roots of the module's running programs (`Core::import_root`), each a kernel of its own
/// ([`crate::kernel::worker::BuildKernel::open_root`]) opened at the root's first realization, and what they are made
/// from. A realization over another environment than its caller's takes that environment's kernel as `Meta::kernel`
/// while it runs; the caller's waits here.
#[derive(Default)]
pub struct RootKernels {
    pub sources: crate::kernel::worker::KernelSources,
    /// Each root, by its module index.
    roots: rustc_hash::FxHashMap<u32, Root>,
    /// The kernels not in use, by root (none for the module's own).
    waiting: rustc_hash::FxHashMap<Option<u32>, crate::kernel::worker::BuildKernel>,
}

/// What an import root's kernel is opened with.
pub struct Root {
    pub name: String,
    /// The root's direct imports.
    pub imports: Vec<u32>,
    /// The imported partial definitions the root sees as axioms.
    pub partial_axioms: Vec<(u32, crate::kernel::worker::WireName)>,
    /// Whether the root sees all imported unexposed definitions (non-`module` root).
    pub expose_all: bool,
    /// Imported module indices whose unexposed definitions this root exposes (`import all`).
    pub expose_private_of: Vec<u32>,
    /// The imported sections of the root's import closure, each with the partial axioms its module sees and
    /// whether it came from the shared user cache.
    pub sections: Vec<(crate::kernel::worker::NativeModule, crate::kernel::worker::SectionAt, bool)>,
    /// The environment's length when the root was made: the root's own constants are at and after it.
    pub own_from: usize,
}

impl RootKernels {
    /// Import root `root`, new: a kernel an earlier root of its index had (one a rollback forgot) is closed.
    pub fn add_root(&mut self, root: u32, r: Root) {
        self.waiting.remove(&Some(root));
        self.roots.insert(root, r);
    }
    /// The import root an environment of `modules` is, if it is one.
    fn key(&self, modules: Option<&crate::modules::Modules>) -> Option<u32> {
        modules.and_then(|m| m.current).filter(|r| self.roots.contains_key(r))
    }
    /// The kernel of `key`'s environment: the waiting one, or for a root seen first a new one.
    fn take(&mut self, key: Option<u32>) -> crate::kernel::worker::BuildKernel {
        if let Some(kernel) = self.waiting.remove(&key) {
            return kernel;
        }
        let root = key.expect("the module's kernel waits while a root's runs");
        let parent_pid = self.waiting.get(&None).and_then(|k| k.worker_pid());
        let Root { name, imports, partial_axioms, expose_all, expose_private_of, sections, own_from } = &self.roots[&root];
        crate::kernel::worker::BuildKernel::open_root_with(
            || match parent_pid {
                Some(pid) => crate::kernel::worker::BuildKernel::open_session_on(pid),
                None => crate::kernel::worker::BuildKernel::start(),
            },
            &self.sources,
            sections,
            root,
            name,
            imports,
            partial_axioms,
            *expose_all,
            expose_private_of,
            *own_from,
        )
        .unwrap_or_else(|e| panic!("the kernel of import root {name}: {e}"))
    }
    /// Close open root kernel sessions (e.g. before `fork()`), keeping root descriptors so a later realization can
    /// reopen them.
    pub fn close_workers(&mut self) {
        self.waiting.retain(|key, _| key.is_none());
    }
    /// Close the roots' kernels: the module they belong to ended.
    pub fn close(&mut self) {
        self.roots.clear();
        self.close_workers();
    }
}

pub struct Environment {
    exporting: bool,
    revision: usize,
    constants: usize,
    registrations: super::xcache::Registrations,
    parameters: crate::shared::AppendVec<u32>,
    local: super::localinst::LocalInsts,
    info: Info,
    modules: Option<crate::modules::Modules>,
    wf: crate::shared::Shared<rustc_hash::FxHashMap<Name, crate::env::WfEqnInfo>>,
    structural: crate::shared::Shared<rustc_hash::FxHashMap<Name, crate::env::StructuralEqnInfo>>,
    rank: std::sync::Arc<[u32]>,
    trie: super::discr::InstTrie,
    visible: Option<ModuleSet>,
    visible_constants: Option<ModuleSet>,
    loaded: Option<ModuleSet>,
    hidden: Vec<Name>,
    hidden_instances: rustc_hash::FxHashSet<Name>,
    import_all_modules: Vec<Name>,
    aux: super::aux::Snapshot,
    opts: Opts,
    active: Vec<Name>,
    unification_hint_scope: UnificationHintScopes,
    hint_overlay: Option<std::sync::Arc<super::unification_hint::Overlay>>,
    overlay_red_changes: smallvec::SmallVec<[(Name, crate::info::Red); 4]>,
    overlay_red_hash: u64,
    local_instances: Vec<(Name, crate::record::InstancePriority)>,
    erased: Vec<Name>,
}

/// A read of the declaration state at a command boundary. The environment
/// is also the one used by a reader running on the command thread. No term
/// state, local assignments, or evaluation caches cross the boundary.
pub(crate) struct PublishedEnvironment {
    state: std::sync::Arc<Environment>,
    store: crate::env::PublishedStore,
    constants: crate::env::PublishedConstants,
    known: crate::known::Known,
    data_names: u32,
    import_revision: Option<(usize, usize)>,
}

/// Reuse the selected index and scratch allocations on one worker. All
/// evaluator answers are invalidated for each independent computation.
#[derive(Default)]
pub(crate) struct EnvironmentReader {
    index: Option<crate::env::ConstantReader>,
    buffers: Option<crate::env::ReaderBuffers>,
    memos: Option<super::RealizationMemos>,
}

impl EnvironmentReader {
    pub(crate) fn enter(&mut self, view: PublishedEnvironment) -> Meta {
        let constants = view.constants.branch(&mut self.index);
        let store = view.store.branch(self.buffers.take().unwrap_or_default());
        let mut inner = Meta::with_known_memos(store, constants, view.state.info.clone(),
            view.known, self.memos.take(), false);
        inner.import_revision = view.import_revision;
        inner.data_names = view.data_names;
        inner.use_environment(&view.state);
        inner
    }

    pub(crate) fn release(&mut self, inner: Meta) {
        self.buffers = Some(inner.st.into_buffers());
        self.index = Some(inner.env.into_reader());
        self.memos = Some(super::RealizationMemos::recycle(
            inner.imv_memo,
            inner.assign_epoch,
            inner.delayed_wb_epoch,
            inner.undo_epoch,
            inner.whnf_memo,
            inner.infer_memo,
        ));
    }
}

/// The native environment at a backtracking point. Metadata and module tables share their persistent roots;
/// metavariable assignments and local contexts have their own checkpoints.
pub struct Checkpoint {
    exporting: bool,
    revision: usize,
    generation: u64,
    entries_version: u64,
    tables: std::sync::Arc<Tables>,
    /// Searches can populate both answer indexes between checkpoints that share their tables.
    xcache_stored: u64,
    active: Vec<Name>,
    unification_hint_scope: UnificationHintScopes,
    hint_overlay: Option<std::sync::Arc<super::unification_hint::Overlay>>,
    overlay_red_changes: smallvec::SmallVec<[(Name, crate::info::Red); 4]>,
    overlay_red_hash: u64,
    instances: Vec<(Name, crate::record::InstancePriority)>,
    erased: Vec<Name>,
    pending: crate::shared::Shared<Vec<Name>>,
    branch: super::BranchState,
    aux: usize,
    limit: usize,
    /// How many records each open overlay had added (`Meta::overlay_entries`).
    overlay: Vec<usize>,
    journals: crate::shared::Shared<Vec<super::layers::EntryJournal>>,
}

/// Append-only declaration and overlay entries since a checkpoint, for resuming a tactic branch.
pub struct BranchEntries {
    aux: Vec<super::aux::Entry>,
    overlays: Vec<Vec<(crate::record::RecordLayer, crate::record::Record)>>,
}

/// The metadata and instance tables of a checkpoint. Checkpoints taken while the environment is unchanged
/// (`TablesKey`) share them.
pub(super) struct Tables {
    info: Info,
    modules: Option<crate::modules::Modules>,
    wf: crate::shared::Shared<rustc_hash::FxHashMap<Name, crate::env::WfEqnInfo>>,
    structural: crate::shared::Shared<rustc_hash::FxHashMap<Name, crate::env::StructuralEqnInfo>>,
    trie: super::discr::InstTrie,
    local: super::localinst::LocalInsts,
    registrations: super::xcache::Registrations,
    parameters: crate::shared::AppendVec<u32>,
}

/// What the tables depend on: the constants' branch, the metadata generation, the exporting view, the entries
/// version (`Meta::entries_changed`) and the number of big literal keys (the table only grows).
pub(super) type TablesKey = (usize, u64, bool, u64, usize);

impl Meta {
    fn kernel_imported_sections(&self) -> Vec<(crate::kernel::worker::NativeModule, crate::kernel::worker::SectionAt, bool)> {
        let modules = self.modules.as_ref().expect("the build's modules");
        let sources = &self.root_kernels.sources;
        let batch_axioms = (!sources.partial_axioms.is_empty() && sources.imported.len() >= crate::build::artifacts::PARTIAL_AXIOM_BATCH_THRESHOLD)
            .then(|| crate::build::artifacts::PartialAxiomIndex::new(&sources.partial_axioms, modules));
        sources.imported.iter().map(|(module, at, from_user_cache)| {
            let partial_axioms = match &batch_axioms {
                Some(index) => index.seen_axioms(&sources.partial_axioms, modules, module.index),
                None => crate::build::artifacts::module_partial_axioms(&sources.partial_axioms, modules, module.index),
            };
            (crate::kernel::worker::NativeModule { partial_axioms, ..module.clone() }, at.clone(), *from_user_cache)
        }).collect()
    }

    /// A kernel process of its own holding what the build's kernel holds: the dependencies' image and every section
    /// installed since, with their partial axioms ([`crate::kernel::worker::BuildKernel::from_sources`]).
    pub(crate) fn kernel_from_sources(&self) -> Result<crate::kernel::worker::BuildKernel, String> {
        crate::kernel::worker::BuildKernel::from_sources(&self.root_kernels.sources, self.kernel_imported_sections())
    }

    /// `f` on the build's kernel (none without one). A kernel process that ended, found before `f` or by it
    /// ([`crate::kernel::worker::LOST_IDLE`], [`crate::kernel::worker::LOST_IN_REQUEST`]), is replaced by one from its
    /// sources ([`Self::kernel_from_sources`]) and `f` runs again on it.
    pub(crate) fn with_live_kernel<T>(&mut self, mut f: impl FnMut(&mut crate::kernel::worker::BuildKernel) -> Result<T, String>) -> Option<Result<T, String>> {
        use crate::kernel::worker::{LOST_IDLE, LOST_IN_REQUEST};
        let lost = |e: &String| e.starts_with(LOST_IDLE) || e.starts_with(LOST_IN_REQUEST);
        // A lane's kernel is its session, whose loss ends the lane's process: its zygote builds its module again.
        if crate::build::recovery::in_lane() { return Some(f(self.kernel.as_mut()?)); }
        if let Some(why) = self.kernel.as_mut()?.loss_reason() { self.revive_kernel(&why); }
        Some(match f(self.kernel.as_mut()?) {
            Err(e) if lost(&e) => {
                self.revive_kernel(&e);
                f(self.kernel.as_mut()?)
            }
            result => result,
        })
    }

    fn revive_kernel(&mut self, why: &str) {
        eprintln!("kernel process {why}: starting one from its sources");
        let deferred: rustc_hash::FxHashSet<u32> = self.kernel_deferred.iter().map(|&(index, _, _)| index).collect();
        let imported: Vec<_> = self.kernel_imported_sections()
            .into_iter()
            .filter(|(m, _, _)| !deferred.contains(&m.index))
            .collect();
        let new = crate::kernel::worker::BuildKernel::from_sources(&self.root_kernels.sources, imported.clone())
            .unwrap_or_else(|e| panic!("restarting the build's kernel: {e}"));
        self.kernel.as_mut().expect("the build's kernel").replace_lost(new);
        self.kernel_replayed = imported.into_iter().map(|(m, at, from_user_cache)| (m.index, at, from_user_cache)).collect();
    }

    pub fn environment_checkpoint(&self) -> Checkpoint {
        let key = (self.env.revision(), self.environment_generation, self.exporting, self.entries_version, self.info.big_lits.len());
        let mut memo = self.checkpoint_tables.borrow_mut();
        let tables = match &*memo {
            Some((k, tables)) if *k == key => tables.clone(),
            _ => {
                let tables = std::sync::Arc::new(Tables {
                    info: self.info.clone(), modules: self.modules.clone(), wf: self.env.tables.wf.clone(),
                    structural: self.env.tables.structural.clone(), trie: self.inst_trie.clone(), local: self.local.environment(),
                    registrations: self.xcache.registrations(), parameters: self.xcands.parameters(self.info.instances.len()),
                });
                *memo = Some((key, tables.clone()));
                tables
            }
        };
        Checkpoint {
            exporting: self.exporting, revision: self.env.revision(), generation: self.environment_generation,
            entries_version: self.entries_version, tables,
            xcache_stored: self.xcache_stored(),
            active: self.active_ns.clone(), instances: self.local_insts.clone(), erased: self.erased_insts.clone(),
            unification_hint_scope: self.unification_hint_scope.clone(),
            hint_overlay: self.hint_overlay.clone(),
            overlay_red_changes: self.overlay_red_changes.clone(),
            overlay_red_hash: self.overlay_red_hash,
            pending: self.kernel_pending.clone(), aux: self.aux.len(), limit: self.environment_limit,
            branch: super::BranchState { view: self.branch_view.clone(), aux_revision: self.branch_aux_revision, found: None },
            overlay: self.overlay_entries.iter().map(Vec::len).collect(),
            journals: self.entry_journals.clone(),
        }
    }

    /// What an [`environment_checkpoint`](Self::environment_checkpoint) would restore, as one comparable value: two
    /// equal stamps around a computation mean it changed neither the environment nor its checkpointed metadata.
    pub(crate) fn environment_stamp(&self) -> (usize, u64, u64, usize) {
        (self.env.revision(), self.environment_generation, self.entries_version, self.aux.len())
    }

    /// The instance tables or other checkpointed metadata changed without a new generation: checkpoints taken
    /// from now on have their own tables.
    pub(crate) fn entries_changed(&mut self) {
        self.entries_version += 1;
    }

    /// Restore lookup tables, open overlays, and the pending kernel queue to this checkpoint.
    pub fn restore_environment(&mut self, saved: &Checkpoint) -> bool {
        self.truncate_aux(saved.aux);
        let (mut dropped, mut retracted) = (Vec::new(), Vec::new());
        if !crate::shared::Shared::ptr_eq(&self.kernel_pending, &saved.pending) {
            if let Some(kernel) = self.kernel.as_mut() {
                let common = self.kernel_pending.iter().zip(saved.pending.iter()).take_while(|(a, b)| a == b).count();
                dropped = self.kernel_pending[common..].to_vec();
                retracted = kernel.retract(&self.env, &dropped);
            }
            self.kernel_pending = saved.pending.clone();
        }
        let changed = self.restore_tables(saved);
        self.swap_branch_view(&mut saved.branch.clone());
        // The next request checks what it sees of the retracted layers in the restored environment.
        if let Some(kernel) = self.kernel.as_mut() && !retracted.is_empty() {
            kernel.discard_parked(&dropped);
            kernel.park(retracted.into_iter().filter(|installation| !dropped.contains(&installation.name)));
        }
        changed
    }

    /// `restore_environment`'s lookup tables and overlays.
    fn restore_tables(&mut self, saved: &Checkpoint) -> bool {
        // The records the native run added after the checkpoint are gone with it, also for the overlays they were in.
        for (added, &n) in self.overlay_entries.iter_mut().zip(&saved.overlay) {
            added.truncate(n);
        }
        if !crate::shared::Shared::ptr_eq(&self.entry_journals, &saved.journals) {
            self.entry_journals = saved.journals.clone();
        }
        if self.env.revision() == saved.revision && self.environment_generation == saved.generation
            && self.entries_version == saved.entries_version && self.exporting == saved.exporting
        {
            return false;
        }
        let keep_xcache = self.info.instances.len() == saved.tables.info.instances.len()
            && self.info.default_instance_record_count() == saved.tables.info.default_instance_record_count()
            && self.info.classes.len() == saved.tables.info.classes.len()
            && self.info.red.version() == saved.tables.info.red.version()
            && self.info.unification_hints.version() == saved.tables.info.unification_hints.version()
            && self.unification_hint_scope == saved.unification_hint_scope
            && self.hint_overlay.as_ref().map(std::sync::Arc::as_ptr) == saved.hint_overlay.as_ref().map(std::sync::Arc::as_ptr);
        self.env.select(saved.revision);
        self.exporting = saved.exporting;
        self.env.tables.wf = saved.tables.wf.clone();
        self.env.tables.structural = saved.tables.structural.clone();
        self.info.restore(saved.tables.info.clone());
        self.modules = saved.tables.modules.clone();
        if let Some(modules) = &mut self.modules { modules.reserve_constants(self.env.len()); }
        self.inst_trie = saved.tables.trie.clone();
        self.local = saved.tables.local.environment();
        if keep_xcache {
            self.xcache.keep_older_than(self.env.len());
            self.xcache.keep_stored_by(saved.xcache_stored);
        } else {
            self.xcache = saved.tables.registrations.cache();
        }
        self.xcache.red_version = self.info.red.version();
        self.xcands = super::xcands::XCands::with_parameters(saved.tables.parameters.clone());
        self.active_ns = saved.active.clone();
        self.unification_hint_scope.clone_from(&saved.unification_hint_scope);
        self.hint_overlay.clone_from(&saved.hint_overlay);
        self.overlay_hints_sig = Self::compute_overlay_hints_sig(self.hint_overlay.as_deref());
        self.overlay_red_changes.clone_from(&saved.overlay_red_changes);
        self.overlay_red_hash = saved.overlay_red_hash;
        self.local_insts = saved.instances.clone();
        self.erased_insts = saved.erased.clone();
        self.environment_limit = saved.limit;
        self.caches.clear();
        self.syntactic.clear();
        self.closed_let_to_have.clear();
        self.clear_config_stash();
        self.dq.transient.clear();
        self.dq.fun_info.clear();
        self.synth.clear_answers();
        self.synth.clear_scope_caches();
        self.environment_generation += 1;
        true
    }

    pub fn branch_entries(&self, base: &Checkpoint) -> BranchEntries {
        BranchEntries {
            aux: self.aux.since(base.aux).to_vec(),
            overlays: self.overlay_entries.iter().zip(&base.overlay).map(|(entries, &n)| entries[n..].to_vec()).collect(),
        }
    }

    pub fn resume_branch_entries(&mut self, entries: &BranchEntries) {
        for decl in &entries.aux { self.aux.push_entry(decl.clone()); }
        for (overlay, delta) in self.overlay_entries.iter_mut().zip(&entries.overlays) { overlay.extend(delta.iter().cloned()); }
    }

    pub fn realization_environment(&mut self, imported: bool) -> Environment {
        let (mut visible, mut loaded) = (self.visible.clone(), self.loaded.clone());
        if imported && let Some(modules) = &self.modules && let Some(current) = modules.current {
            for set in [&mut visible, &mut loaded].into_iter().flatten() {
                set.remove(current);
            }
        }
        let aux = if imported { super::aux::Snapshot::default() } else { self.aux.snapshot(&mut self.st) };
        let mut info = if imported && let (Some(modules), Some(visible)) = (&self.modules, &visible) {
            self.info.clone_module_view(&self.st.names, modules, visible, self.local.base)
        } else {
            self.info.clone()
        };
        let (trie, local) = if imported {
            info.instances.truncate(self.local.base);
            let mut local = super::localinst::LocalInsts::imported(&info);
            local.base = info.instances.len();
            (info.inst_trie.clone(), local)
        } else {
            (self.inst_trie.clone(), self.local.environment())
        };
        let parameters = self.xcands.parameters(info.instances.len());
        // The environment after import has the constant index as the imports left it.
        let (revision, constants) = match self.import_revision {
            Some(after_import) if imported => after_import,
            _ => (self.env.revision(), self.env.len()),
        };
        Environment {
            exporting: self.exporting, revision, constants,
            visible_constants: self.visible_constants.clone(),
            registrations: self.xcache.registrations(), parameters, local, info, modules: self.modules.clone(),
            wf: self.env.tables.wf.clone(), structural: self.env.tables.structural.clone(), rank: self.import_rank.clone(), trie, visible, loaded,
            hidden: if imported { Vec::new() } else { self.hidden_names().collect() },
            hidden_instances: if imported { Default::default() } else { self.hidden_instances.clone() },
            import_all_modules: self.import_all_modules.clone(),
            aux,
            opts: if imported { self.project_opts } else { self.opts },
            active: if imported { Vec::new() } else { self.active_ns.clone() },
            unification_hint_scope: if imported { Default::default() } else { self.unification_hint_scope.clone() },
            hint_overlay: if imported { None } else { self.hint_overlay.clone() },
            overlay_red_changes: if imported { smallvec::SmallVec::new() } else { self.overlay_red_changes.clone() },
            overlay_red_hash: if imported { 0 } else { self.overlay_red_hash },
            local_instances: if imported { Vec::new() } else { self.local_insts.clone() },
            erased: if imported { Vec::new() } else { self.erased_insts.clone() },
        }
    }

    /// The environment Lean's `importModules` of a program makes: the view of `root`, a module of no constants whose
    /// imports are the program's ([`crate::modules::Modules::add_module`]), as the environment after import is its
    /// module's (`realization_environment(true)`). The root's import closure does not have the build's current module,
    /// whose constants and instances come after the import's.
    pub fn import_root_environment(&mut self, root: Name) -> Environment {
        let modules = self.modules.as_ref().expect("an import root without the build's modules");
        let r = modules.index(root).expect("an import root among the modules");
        let (visible, loaded) = (modules.visible(r), modules.loaded(r));
        let import_all_modules = modules.view(&visible).into_iter()
            .filter_map(|(n, _)| (n != root && visible.private(modules.index(n).expect("visible module"))).then_some(n)).collect();
        let rank = modules.import_rank(r).into();
        let mut info = self.info.clone_module_view(&self.st.names, modules, &visible, self.local.base);
        info.instances.truncate(self.local.base);
        let mut local = super::localinst::LocalInsts::imported(&info);
        local.base = info.instances.len();
        let trie = info.inst_trie.clone();
        let parameters = self.xcands.parameters(info.instances.len());
        // The constants Lean code adds to the environment are the root's, which its view sees.
        let mut root_modules = modules.clone();
        root_modules.current = Some(r);
        Environment {
            exporting: false, revision: self.env.revision(), constants: self.env.len(),
            visible_constants: Some(visible.clone()),
            registrations: self.xcache.registrations(), parameters, local, info, modules: Some(root_modules),
            wf: self.env.tables.wf.clone(), structural: self.env.tables.structural.clone(), rank, trie,
            visible: Some(visible), loaded: Some(loaded),
            hidden: Vec::new(), hidden_instances: Default::default(), import_all_modules,
            aux: super::aux::Snapshot::default(), opts: self.project_opts, active: Vec::new(),
            unification_hint_scope: Default::default(), hint_overlay: None,
            overlay_red_changes: smallvec::SmallVec::new(), overlay_red_hash: 0, local_instances: Vec::new(), erased: Vec::new(),
        }
    }

    /// An engine of this one's known constants that holds nothing else ([`crate::core::Core::vacant`]).
    /// Swap-only placeholder shell: skips allocating the 1.15 MiB reduction memo tables.
    pub fn vacant(&self) -> Meta {
        Meta::with_known_memos(Store::empty(), Env::new(Vec::new()), crate::info::Info::default(), self.k.clone(), None, true)
    }

    /// Like the immutable declaration store, the build's module directory travels with
    /// the running engine through nested realizations. A fork only borrows it.
    pub(crate) fn installed_modules(&self) -> Option<&crate::modules::Modules> {
        match &self.realization_parent {
            Some(parent) => parent.installed.as_ref(),
            None => self.modules.as_ref(),
        }
    }

    fn installed_slot(&mut self) -> &mut Option<crate::modules::Modules> {
        match &mut self.realization_parent {
            Some(parent) => &mut parent.installed,
            None => &mut self.modules,
        }
    }

    /// Publish at the same instant as the frozen environment. Its local
    /// checkpoint and persistent segments define the shared identifier space.
    pub(crate) fn publish_environment(&mut self, state: std::sync::Arc<Environment>) -> Result<PublishedEnvironment, String> {
        if (state.revision, state.constants) != (self.env.revision(), self.env.len()) {
            return Err("the native environment advanced past this command".into());
        }
        Ok(PublishedEnvironment {
            state, store: self.st.publish(), constants: self.env.publish(),
            known: self.k.clone(), data_names: self.data_names, import_revision: self.import_revision,
        })
    }

    fn use_environment(&mut self, env: &Environment) {
        self.exporting = env.exporting;
        self.visible = env.visible.clone();
        self.visible_constants = env.visible_constants.clone();
        self.loaded = env.loaded.clone();
        self.set_hidden_names(&env.hidden);
        self.hidden_instances = env.hidden_instances.clone();
        self.import_all_modules = env.import_all_modules.clone();
        self.aux = super::aux::AuxDecls::from_snapshot(env.aux.clone());
        self.opts = env.opts;
        self.project_opts = env.opts;
        self.active_ns = env.active.clone();
        self.unification_hint_scope.clone_from(&env.unification_hint_scope);
        self.hint_overlay.clone_from(&env.hint_overlay);
        self.overlay_hints_sig = Self::compute_overlay_hints_sig(self.hint_overlay.as_deref());
        self.overlay_red_changes.clone_from(&env.overlay_red_changes);
        self.overlay_red_hash = env.overlay_red_hash;
        self.local_insts = env.local_instances.clone();
        self.erased_insts = env.erased.clone();
        self.modules = env.modules.clone();
        self.import_rank = env.rank.clone();
        self.inst_trie = env.trie.clone();
        self.environment_limit = env.constants;
        self.xcache = env.registrations.cache();
        self.xcands = super::xcands::XCands::with_parameters(env.parameters.clone());
        self.local = env.local.environment();
    }

    pub fn fork_realization(&mut self, env: &Environment) -> Meta {
        let empty = self.realization_stores.pop().unwrap_or_else(Store::empty);
        let empty_env = self.realization_envs.pop().unwrap_or_else(|| Env::new(Vec::new()));
        let memos = self.realization_memos.pop();
        let mut inner = Meta::with_known_memos(empty, empty_env, env.info.clone(), self.k.clone(), memos, false);
        Self::swap_realization_data(self, &mut inner);
        if inner.assign_epoch <= self.assign_epoch {
            inner.assign_epoch = self.assign_epoch + 1;
        }
        inner.last_lassign_change = inner.imv_epoch();
        // An import root's environment checks with the root's kernel, the others with the module's.
        let (from, to) = (inner.root_kernels.key(self.modules.as_ref()), inner.root_kernels.key(env.modules.as_ref()));
        let kernels = (from != to && inner.kernel.is_some()).then(|| {
            let caller = inner.kernel.take().expect("the caller's kernel");
            inner.root_kernels.waiting.insert(from, caller);
            inner.kernel = Some(inner.root_kernels.take(to));
            (from, to)
        });
        // The fork shares the parent's variables, so their aliases too.
        inner.st.fvar_alias.clone_from(&self.st.fvar_alias);
        inner.st.aliased_roots.clone_from(&self.st.aliased_roots);
        inner.st.fvar_alias_ver = self.st.fvar_alias_ver;
        // A cleared table of an earlier realization, if any.
        if let Some(m) = inner.membership_pool.pop() {
            inner.ctx_membership = m;
        }
        inner.import_revision = self.import_revision;
        inner.data_names = self.data_names;
        inner.use_environment(env);
        let walk = inner.env.enter(env.revision);
        let wf = std::mem::replace(&mut inner.env.tables.wf, env.wf.clone());
        let structural = std::mem::replace(&mut inner.env.tables.structural, env.structural.clone());
        let installed = self.installed_slot().take();
        inner.realization_parent = Some(Parent { independent_locals: false, installed, kernels, walk, wf, structural });
        inner.hb.units = self.hb.units;
        inner.hb.remainder = self.hb.remainder;
        inner.hb.core_init = lean_rt::obj::heartbeats();
        inner
    }

    pub fn restore_realization(&mut self, mut inner: Meta) {
        let origin = inner.origin();
        inner.go_to_trail(origin);
        self.kernel_missed |= inner.kernel_missed;
        let Parent { independent_locals, installed, kernels, walk, wf, structural } = inner.realization_parent.take().expect("an isolated realization");
        *self.installed_slot() = installed;
        if independent_locals { Self::swap_variables(self, &mut inner); }
        if let Some((from, to)) = kernels {
            let own = inner.kernel.take().expect("the realization's kernel");
            inner.root_kernels.waiting.insert(to, own);
            inner.kernel = Some(inner.root_kernels.waiting.remove(&from).expect("the caller's kernel waits"));
        }
        inner.env.leave(&walk);
        inner.env.tables.wf = wf;
        inner.env.tables.structural = structural;
        let mut membership = std::mem::take(&mut inner.ctx_membership);
        membership.clear();
        inner.membership_pool.push(membership);
        Self::swap_realization_data(self, &mut inner);
        // The fork's aliases go with it: a later fork reuses the store, and variable IDs are reused.
        inner.st.clear_fvar_aliases();
        if let Some(modules) = &mut self.modules { modules.reserve_constants(self.env.len()); }
        self.hb.units = inner.hb.units;
        self.hb.remainder = inner.hb.remainder;
        self.realization_stores.push(inner.st);
        self.realization_envs.push(inner.env);
        if self.realization_memos.len() < 2 {
            self.realization_memos.push(super::RealizationMemos::recycle(
                inner.imv_memo,
                inner.assign_epoch,
                inner.delayed_wb_epoch,
                inner.undo_epoch,
                inner.whnf_memo,
                inner.infer_memo,
            ));
        }
    }

    /// A realization can read its caller's variables. A proof task has
    /// its own binders and assignments, indexed relative to its header.
    /// Restore the caller's variables after unwinding the proof's trail.
    pub(crate) fn independent_proof_locals(&mut self, outer: &mut Meta) {
        let parent = self.realization_parent.as_mut().expect("a frozen proof scope");
        assert!(!parent.independent_locals);
        parent.independent_locals = true;
        Self::swap_variables(self, outer);
    }

    fn swap_variables(a: &mut Meta, b: &mut Meta) {
        macro_rules! swap { ($($field:ident),* $(,)?) => { $(std::mem::swap(&mut a.$field, &mut b.$field);)* } }
        swap!(
            fvars, ctx_nodes, custom_inst_ctxs, mvars, massign, massign_epoch, dassign, lmvars, lassign, lassign_epoch,
            delayed_wb_epoch, delayed_wb_prev, wb_prev_undo, compressed_from,
        );
    }

    fn swap_realization_data(a: &mut Meta, b: &mut Meta) {
        macro_rules! shared { ($($field:ident),* $(,)?) => { $(std::mem::swap(&mut a.$field, &mut b.$field);)* } }
        Self::swap_variables(a, b);
        shared!(
            st, env, kernel, root_kernels,
            realization_stores, realization_envs, realization_memos, membership_pool
        );
        std::mem::swap(&mut a.st.fvar_alias, &mut b.st.fvar_alias);
        std::mem::swap(&mut a.st.aliased_roots, &mut b.st.aliased_roots);
        std::mem::swap(&mut a.st.fvar_alias_ver, &mut b.st.fvar_alias_ver);
        std::mem::swap(&mut a.st.aliased_root_events, &mut b.st.aliased_root_events);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A root a rollback forgot leaves no kernel behind for a later root of its index, whose imports may differ.
    #[test]
    fn a_root_index_taken_again_does_not_inherit_the_forgotten_roots_kernel() {
        use crate::kernel::worker::BuildKernel;
        let mut roots = RootKernels::default();
        roots.add_root(5, Root { name: "_leap_import_root_1".into(), imports: vec![1], partial_axioms: Vec::new(), expose_all: true, expose_private_of: Vec::new(), sections: Vec::new(), own_from: 0 });
        roots.waiting.insert(Some(5), BuildKernel::Local(crate::kernel::Kernel::empty(std::num::NonZeroUsize::MIN)));
        roots.waiting.insert(None, BuildKernel::Local(crate::kernel::Kernel::empty(std::num::NonZeroUsize::MIN)));
        roots.add_root(5, Root { name: "_leap_import_root_2".into(), imports: vec![2], partial_axioms: Vec::new(), expose_all: true, expose_private_of: Vec::new(), sections: Vec::new(), own_from: 0 });
        assert!(!roots.waiting.contains_key(&Some(5)));
        assert!(roots.waiting.contains_key(&None));
        assert_eq!(roots.roots[&5].imports, [2]);
        roots.close();
        assert!(roots.roots.is_empty() && roots.waiting.len() == 1);
    }
    use crate::{env::{Const, Kind}, expr::BI, info::Red};

    #[test]
    fn checkpoints_share_tables_while_the_environment_is_unchanged() {
        let mut m = Meta::new(Store::empty(), Env::new(Vec::new()), Info::default());
        let a = m.environment_checkpoint();
        let b = m.environment_checkpoint();
        assert!(std::sync::Arc::ptr_eq(&a.tables, &b.tables));
        m.entries_changed();
        let c = m.environment_checkpoint();
        assert!(!std::sync::Arc::ptr_eq(&b.tables, &c.tables));
        crate::core::Core::info_mut(&mut m);
        let d = m.environment_checkpoint();
        assert!(!std::sync::Arc::ptr_eq(&c.tables, &d.tables));
    }

    #[test]
    fn checkpoints_sharing_tables_keep_their_own_instance_answers() {
        let mut m = Meta::new(Store::empty(), Env::new(Vec::new()), Info::default());
        let write = |m: &mut Meta, class: Name| {
            let goal = m.st.cnst(class, &[]);
            let key = m.xkey(goal, &[], true).unwrap();
            let mut deps = crate::meta::synth::SynthDeps::default();
            deps.classes.push(class);
            m.xcache_put_sized(key, &None, 1, 0, &deps);
            m.xcache_put_relevant(goal, &[], &None, 1, 0, &deps).unwrap();
            goal
        };
        let check = |m: &mut Meta, goal, present| {
            let key = m.xkey(goal, &[], true).unwrap();
            assert_eq!(m.xcache_get(&key).is_some(), present);
            assert_eq!(m.xcache_get_relevant(goal, &[]).unwrap().is_some(), present);
        };
        let (a, b) = (m.n("A"), m.n("B"));
        let before = m.environment_checkpoint();
        let first = write(&mut m, a);
        let after = m.environment_checkpoint();
        assert!(std::sync::Arc::ptr_eq(&before.tables, &after.tables));
        m.entries_changed();
        let second = write(&mut m, b);

        assert!(m.restore_environment(&after));
        check(&mut m, first, true);
        check(&mut m, second, false);
        assert!(m.restore_environment(&before));
        check(&mut m, first, false);
    }

    #[test]
    fn restoring_a_cache_cannot_reuse_a_checkpoints_write_numbers() {
        use crate::core::Core;
        let mut m = Meta::new(Store::empty(), Env::new(Vec::new()), Info::default());
        let class = m.n("Class");
        let goal = m.st.cnst(class, &[]);
        let outer = m.stash_xcache();
        let inner_key = m.xkey(goal, &[], true).unwrap();
        m.xcache_put(inner_key, &None);
        let inner = m.environment_checkpoint();

        m.restore_xcache(outer);
        m.entries_changed();
        let key = m.xkey(goal, &[], true).unwrap();
        m.xcache_put(key, &None);
        assert!(m.restore_environment(&inner));
        let key = m.xkey(goal, &[], true).unwrap();
        assert!(m.xcache_get(&key).is_none());
    }

    #[test]
    fn environment_checkpoint_discards_constants_and_metadata_but_keeps_assignments() {
        let mut m = Meta::new(Store::empty(), Env::new(Vec::new()), Info::default());
        let n = m.st.names.of("original");
        let late = m.st.names.of("branch");
        let prop = m.st.prop();
        let c = Const { name: n, lparams: vec![], ty: prop, kind: Kind::Axiom, unsafe_: false };
        m.env.push(c.clone());
        crate::core::Core::info_mut(&mut m).red.insert(n, Red::Reducible);
        crate::core::Core::register_structural_eqn(&mut m, n, crate::env::StructuralEqnInfo {
            lparams: vec![], ty: prop, value: prop, decl_names: vec![n], rec_arg_pos: 0,
            num_fixed: 0, perms: vec![], rev_deps: vec![], module: 0,
        });
        let value = m.new_mvar(prop, super::super::MKind::Natural);
        let local = m.push_local(n, prop, None, BI::Default, false);
        let id = m.fvar_id(local);
        let saved = m.environment_checkpoint();
        assert!(!m.restore_environment(&saved));
        m.exporting = false;
        assert!(m.restore_environment(&saved));
        assert!(m.exporting);
        m.add_const(Const { name: late, ..c.clone() }, crate::modules::Exported::AsIs);
        crate::core::Core::info_mut(&mut m).red.insert(n, Red::Irreducible);
        m.env.tables.structural.get_mut(&n).unwrap().num_fixed = 7;
        let fvar = m.st.fvar(id);
        let mv = match m.st.get(value) { crate::expr::E::MVar(mv) => mv, _ => unreachable!() };
        m.assign(mv, fvar);
        assert!(m.restore_environment(&saved));
        assert!(m.find(late).is_none());
        assert_eq!(m.info.red(n), Red::Reducible);
        assert_eq!(m.env.tables.structural[&n].num_fixed, 0);
        assert_eq!(m.assignment(mv), Some(fvar));
        m.add_const(Const { name: late, ..c }, crate::modules::Exported::AsIs);
        assert!(m.find(late).is_some());
        assert!(m.restore_environment(&saved));
        assert!(m.find(late).is_none());
    }

    #[test]
    fn parallel_commands_keep_their_declarations_and_instance_scope() {
        let mut m = Meta::new(Store::empty(), Env::new(Vec::new()), Info::default());
        let class = m.st.names.of("Class");
        let instance = m.st.names.of("instance");
        let later = m.st.names.of("later");
        let private = m.st.names.of("private");
        let prop = m.st.prop();
        let prop = m.st.persist(prop).unwrap();
        let ty = m.st.cnst(class, &[]);
        let ty = m.st.persist(ty).unwrap();
        let axiom = |name, ty| Const { name, lparams: vec![], ty, kind: Kind::Axiom, unsafe_: false };
        m.env.push(axiom(class, prop));
        m.env.push(axiom(instance, ty));
        m.info.classes.insert(class, Default::default());
        m.prepare_instance_indexes();
        m.set_scope(&[], &[(instance, 1000)], &[]);
        let state = m.realization_environment(false).into();
        let first = m.publish_environment(state).unwrap();
        let stale = m.realization_environment(false).into();
        let (send, receive) = std::sync::mpsc::sync_channel(0);
        let reader = std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(move || {
            let mut reader = EnvironmentReader::default();
            let mut a = reader.enter(first);
            let second = receive.recv().unwrap();
            assert!(a.find(later).is_none());
            assert_eq!(a.find(instance).unwrap().ty, ty);
            assert_eq!(a.get_instances(ty).unwrap().len(), 1);
            a.env.push(axiom(private, prop));
            a.info.red.insert(instance, Red::Irreducible);
            reader.release(a);
            let mut b = reader.enter(second);
            assert_eq!(b.find(later).unwrap().ty, prop);
            assert!(b.find(private).is_none());
            assert!(b.get_instances(ty).unwrap().is_empty());
            reader.release(b);
        }).unwrap();
        m.set_scope(&[], &[], &[]);
        m.env.push(axiom(later, prop));
        let state = m.realization_environment(false).into();
        assert!(m.publish_environment(stale).is_err());
        send.send(m.publish_environment(state).unwrap()).unwrap();
        reader.join().unwrap();
        assert!(m.find(private).is_none());
        assert_eq!(m.find(later).unwrap().ty, prop);
    }

    #[test]
    fn environment_reader_release_invalidates_evaluator_memos() {
        let mut m = Meta::new(Store::empty(), Env::new(Vec::new()), Info::default());
        let ty_a = m.st.names.of("A");
        let ty_b = m.st.names.of("B");
        let val_a = m.st.names.of("a");
        let val_b = m.st.names.of("b");
        let id_a = m.st.names.of("idA");
        let id_b = m.st.names.of("idB");
        let x = m.st.names.of("x");
        let prop = m.st.prop();
        let prop = m.st.persist(prop).unwrap();
        let one = m.st.lv.succ(crate::level::Level(0));
        let type0 = m.st.sort(one);
        let type0 = m.st.persist(type0).unwrap();
        let a_ty = m.st.cnst(ty_a, &[]);
        let a_ty = m.st.persist(a_ty).unwrap();
        let b_ty = m.st.cnst(ty_b, &[]);
        let b_ty = m.st.persist(b_ty).unwrap();
        let a_val = m.st.cnst(val_a, &[]);
        let a_val = m.st.persist(a_val).unwrap();
        let b_val = m.st.cnst(val_b, &[]);
        let b_val = m.st.persist(b_val).unwrap();
        let id_a_ty = m.st.pi(x, BI::Default, a_ty, a_ty);
        let id_a_ty = m.st.persist(id_a_ty).unwrap();
        let bvar0 = m.st.bvar(0);
        let id_a_val = m.st.lam(x, BI::Default, a_ty, bvar0);
        let id_a_val = m.st.persist(id_a_val).unwrap();
        let id_b_ty = m.st.pi(x, BI::Default, b_ty, b_ty);
        let id_b_ty = m.st.persist(id_b_ty).unwrap();
        let id_b_val = m.st.lam(x, BI::Default, b_ty, bvar0);
        let id_b_val = m.st.persist(id_b_val).unwrap();
        let id_a_const = m.st.cnst(id_a, &[]);
        let id_a_const = m.st.persist(id_a_const).unwrap();
        let id_b_const = m.st.cnst(id_b, &[]);
        let id_b_const = m.st.persist(id_b_const).unwrap();
        let axiom = |name, ty| Const { name, lparams: vec![], ty, kind: Kind::Axiom, unsafe_: false };
        let defn = |name, ty, value| Const {
            name, lparams: vec![], ty,
            kind: Kind::Def { value, hints: crate::env::Hints::Regular(1), all: crate::env::Block::Alone, partial: false },
            unsafe_: false,
        };
        m.env.push(axiom(ty_a, prop));
        m.env.push(axiom(ty_b, type0));
        m.env.push(axiom(val_a, a_ty));
        m.env.push(axiom(val_b, b_ty));
        m.env.push(defn(id_a, id_a_ty, id_a_val));
        m.env.push(defn(id_b, id_b_ty, id_b_val));
        let state = std::sync::Arc::new(m.realization_environment(false));
        let first = m.publish_environment(state.clone()).unwrap();
        let second = m.publish_environment(state).unwrap();

        let mut reader = EnvironmentReader::default();
        let mut job1 = reader.enter(first);
        let e1 = job1.st.app(id_a_const, a_val);
        let mv1 = job1.new_mvar(a_ty, super::super::MKind::Natural);
        let mv1_id = match job1.st.get(mv1) { crate::expr::E::MVar(id) => id, _ => unreachable!() };
        job1.assign(mv1_id, a_val);
        let app_mv1 = job1.st.app(id_a_const, mv1);
        assert_eq!(job1.whnf(e1).unwrap(), a_val);
        assert_eq!(job1.infer(e1).unwrap(), a_ty);
        assert_eq!(job1.instantiate_mvars(app_mv1), e1);
        reader.release(job1);

        let mut job2 = reader.enter(second);
        let e2 = job2.st.app(id_b_const, b_val);
        // Same scratch Expr ID as job1's `e1` because the store restarts at the published boundary.
        assert_eq!(e2, e1);
        let mv2 = job2.new_mvar(b_ty, super::super::MKind::Natural);
        let app_mv2 = job2.st.app(id_b_const, mv2);
        assert_eq!(app_mv2, app_mv1);
        assert_eq!(job2.whnf(e2).unwrap(), b_val);
        assert_eq!(job2.infer(e2).unwrap(), b_ty);
        assert_eq!(job2.instantiate_mvars(app_mv2), app_mv2);
        reader.release(job2);
    }

    #[test]
    fn imported_realization_drops_local_instance_entries_and_candidates() {
        let mut m = Meta::new(Store::empty(), Env::new(Vec::new()), Info::default());
        let class = m.st.names.of("Class");
        let instance = m.st.names.of("instance");
        let polymorphic = m.st.names.of("polymorphic");
        let u = m.st.names.of("u");
        let sort = m.st.prop();
        let ty = m.st.cnst(class, &[]);
        for (name, ty) in [(class, sort), (instance, ty)] {
            m.env.push(Const { name, lparams: vec![], ty, kind: Kind::Axiom, unsafe_: false });
        }
        m.env.push(Const { name: polymorphic, lparams: vec![u], ty, kind: Kind::Axiom, unsafe_: false });
        m.info.classes.insert(class, Default::default());
        m.prepare_instance_indexes();
        m.set_scope(&[], &[(instance, 1000)], &[]);
        assert_eq!(m.get_instances(ty).unwrap().len(), 1);
        let saved = m.realization_environment(false);
        let imported = m.realization_environment(true);
        let mut inner = m.fork_realization(&imported);
        assert!(inner.get_instances(ty).unwrap().is_empty());
        inner.set_scope(&[], &[], &[]);
        inner.set_scope(&[], &[(instance, 1000)], &[]);
        assert_eq!(inner.get_instances(ty).unwrap().len(), 1);
        inner.set_scope(&[], &[], &[]);
        assert!(inner.get_instances(ty).unwrap().is_empty());
        inner.set_scope(&[], &[(polymorphic, 1000)], &[]);
        assert_eq!(inner.instance_lparams(0), Some(1));
        m.restore_realization(inner);
        assert_eq!(m.get_instances(ty).unwrap().len(), 1);
        let mut inner = m.fork_realization(&saved);
        assert_eq!(inner.get_instances(ty).unwrap().len(), 1);
        inner.set_scope(&[], &[], &[]);
        assert!(inner.get_instances(ty).unwrap().is_empty());
        m.restore_realization(inner);
        assert_eq!(m.get_instances(ty).unwrap().len(), 1);
    }

    #[test]
    fn realization_context_discards_assignments_constants_and_metadata() {
        let mut m = Meta::new(Store::empty(), Env::new(Vec::new()), Info::default());
        let n = m.st.names.of("frozen");
        let late = m.st.names.of("late");
        let prop = m.st.prop();
        let c = Const { name: n, lparams: vec![], ty: prop, kind: Kind::Axiom, unsafe_: false };
        m.env.push(c.clone());
        m.info.red.insert(n, Red::Reducible);
        m.env.tables.wf.insert(n, crate::env::WfEqnInfo { lparams: vec![], ty: prop, value: prop,
            decl_names: vec![n], non_rec: n, num_fixed: 0, perms: vec![], rev_deps: vec![], module: 0 });
        m.env.tables.structural.insert(n, crate::env::StructuralEqnInfo { lparams: vec![], ty: prop, value: prop,
            decl_names: vec![n], rec_arg_pos: 0, num_fixed: 0, perms: vec![], rev_deps: vec![], module: 0 });
        m.import_rank = vec![3, 1, 2].into();
        m.opts.max_heartbeats = 123;
        let local = m.push_local(n, prop, None, BI::Default, false);
        let var = m.new_mvar(prop, super::super::MKind::Natural);
        m.hidden_instances.insert(n);
        m.import_all_modules.push(n);
        m.exporting = false;
        let saved = m.realization_environment(false);
        m.exporting = true;
        m.hidden_instances.clear();
        m.import_all_modules.clear();
        m.env.forget(n);
        m.env.push(Const { name: late, ..c.clone() });
        m.info.red.insert(n, Red::Irreducible);
        m.env.tables.wf.get_mut(&n).unwrap().num_fixed = 7;
        m.env.tables.structural.get_mut(&n).unwrap().num_fixed = 7;
        m.import_rank = vec![2, 1, 3].into();
        m.opts.max_heartbeats = 456;
        let lctx = m.lctx;
        let mut inner = m.fork_realization(&saved);
        assert!(!inner.exporting);
        assert!(inner.find(n).is_some());
        assert!(inner.find(late).is_none());
        assert_eq!(inner.info.red(n), Red::Reducible);
        assert_eq!(inner.opts.max_heartbeats, 123);
        assert_eq!(inner.env.tables.wf[&n].num_fixed, 0);
        assert_eq!(inner.env.tables.structural[&n].num_fixed, 0);
        assert_eq!(&*inner.import_rank, &[3, 1, 2]);
        assert!(inner.hidden_instances.contains(&n));
        assert_eq!(inner.import_all_modules, vec![n]);
        assert_eq!(inner.lctx, super::super::Ctx(0));
        assert!(inner.local_insts.is_empty());
        let fresh = inner.new_mvar(prop, super::super::MKind::Natural);
        assert_ne!(var, fresh);
        inner.info.red.insert(n, Red::Semireducible);
        inner.env.tables.wf.get_mut(&n).unwrap().num_fixed = 9;
        inner.env.tables.structural.get_mut(&n).unwrap().num_fixed = 9;
        inner.env.forget(n);
        m.restore_realization(inner);
        assert!(m.find(n).is_none());
        assert!(m.find(late).is_some());
        assert_eq!(m.info.red(n), Red::Irreducible);
        assert_eq!(m.opts.max_heartbeats, 456);
        assert_eq!(m.env.tables.wf[&n].num_fixed, 7);
        assert_eq!(m.env.tables.structural[&n].num_fixed, 7);
        assert_eq!(&*m.import_rank, &[2, 1, 3]);
        assert_eq!(m.lctx, lctx);
        assert!(matches!(m.st.get(local), crate::expr::E::FVar(1)));
        assert_eq!(m.realization_stores.len(), 1);
        let mut inner = m.fork_realization(&saved);
        assert!(inner.find(n).is_some());
        assert_eq!(inner.info.red(n), Red::Reducible);
        assert_eq!(inner.env.tables.wf[&n].num_fixed, 0);
        assert_eq!(inner.env.tables.structural[&n].num_fixed, 0);
        assert_eq!(&*inner.import_rank, &[3, 1, 2]);
        assert!(inner.realization_stores.is_empty());
        let nested = inner.fork_realization(&saved);
        inner.restore_realization(nested);
        assert_eq!(inner.realization_stores.len(), 1);
        m.restore_realization(inner);
        assert_eq!(m.realization_stores.len(), 2);
        for empty in &m.realization_stores {
            assert_eq!(empty.ex.local_len(), 0);
            assert!(empty.fvar_alias.is_empty());
        }
        for _ in 0..3 {
            let mut inner = m.fork_realization(&saved);
            let nested = inner.fork_realization(&saved);
            inner.restore_realization(nested);
            m.restore_realization(inner);
            assert_eq!(m.realization_stores.len(), 2);
        }
        // A fork can read the caller's aliases. Each context cache sees only its own invalidations.
        let root = m.fvar_id(local);
        m.lctx = super::super::Ctx(0);
        let alias = m.push_local_alias(lctx, root, prop, None, false);
        let events = m.st.aliased_root_events.clone();
        let mut inner = m.fork_realization(&saved);
        assert!(inner.st.aliased_root_events.is_empty());
        assert_eq!(inner.fvars_in_context(lctx, alias), local);
        let x = inner.push_local(n, prop, None, BI::Default, false);
        let x_id = inner.fvar_id(x);
        let original = inner.lctx;
        inner.lctx = super::super::Ctx(0);
        let y = inner.push_local_alias(original, x_id, prop, None, false);
        let y_id = inner.fvar_id(y);
        assert_eq!(inner.st.fvar_root(y_id), x_id);
        assert_eq!(inner.st.aliased_root_events.len(), 1);
        m.restore_realization(inner);
        assert_eq!(m.st.aliased_root_events, events);
        assert_eq!(m.st.fvar_root(y_id), y_id);
        assert_eq!(m.fvars_in_context(lctx, alias), local);
        m.st.clear_fvar_aliases();
        let inner = m.fork_realization(&saved);
        assert!(inner.st.fvar_alias.is_empty());
        assert!(inner.st.aliased_roots.is_empty());
        assert!(inner.st.aliased_root_events.is_empty());
        m.restore_realization(inner);
    }

    #[test]
    fn a_resumed_proof_has_its_own_assignments() {
        let mut outer = Meta::new(Store::empty(), Env::new(Vec::new()), Info::default());
        let prop = outer.st.prop();
        let n = outer.st.names.of("value");
        let other = outer.st.cnst(n, &[]);
        let original = outer.new_mvar(prop, super::super::MKind::Natural);
        let crate::expr::E::MVar(id) = outer.st.get(original) else { panic!("expected mvar") };
        outer.assign(id, prop);
        let saved = outer.realization_environment(false);
        let mut proof = outer.fork_realization(&saved);
        proof.independent_proof_locals(&mut outer);
        assert!(proof.mvars.is_empty());
        let local = proof.new_mvar(prop, super::super::MKind::Natural);
        assert_eq!(local, original);
        proof.assign(id, other);
        assert_eq!(proof.instantiate_mvars(local), other);
        outer.restore_realization(proof);
        assert_eq!(outer.instantiate_mvars(original), prop);
    }

    #[test]
    fn fork_realization_recycles_memos_without_stale_entries() {
        let mut m = Meta::new(Store::empty(), Env::new(Vec::new()), Info::default());
        let prop = m.st.prop();
        let mv = m.new_mvar(prop, super::super::MKind::Natural);
        let crate::expr::E::MVar(mv_id) = m.st.get(mv) else { panic!("expected mvar") };
        let env = m.realization_environment(false);
        let mut inner = m.fork_realization(&env);
        // Populate memos in first realization so their lazily allocated buffers exist before recycling.
        let r1 = inner.instantiate_mvars(mv);
        assert_eq!(r1, mv);
        inner.whnf_memo.put(0, Default::default());
        inner.infer_memo.put(0, Default::default());
        let imv_ptr = inner.imv_memo.slots_ptr();
        let whnf_ptr = inner.whnf_memo.slots_ptr();
        let infer_ptr = inner.infer_memo.slots_ptr();
        m.restore_realization(inner);
        assert_eq!(m.realization_memos.len(), 1);
        // Assign mv before second realization; recycled imv_memo must not return stale uninstantiated mv.
        m.assign(mv_id, prop);
        let env2 = m.realization_environment(false);
        let mut inner2 = m.fork_realization(&env2);
        assert_eq!(inner2.imv_memo.slots_ptr(), imv_ptr);
        assert_eq!(inner2.whnf_memo.slots_ptr(), whnf_ptr);
        assert_eq!(inner2.infer_memo.slots_ptr(), infer_ptr);
        assert_eq!(inner2.instantiate_mvars(mv), prop);
        m.restore_realization(inner2);
    }

    #[test]
    fn restore_realization_releases_oversized_memos_immediately() {
        let mut m = Meta::new(Store::empty(), Env::new(Vec::new()), Info::default());
        let env = m.realization_environment(false);
        let mut inner = m.fork_realization(&env);
        for k in 0..5000u64 {
            inner.whnf_memo.put(k, Default::default());
            inner.infer_memo.put(k, Default::default());
        }
        let imv_ep = inner.assign_epoch;
        let uep = inner.undo_epoch;
        for k in 0..9000u32 {
            inner.imv_memo.put(k, k, imv_ep, uep, false);
        }
        assert!(inner.whnf_memo.slots_len() > (1 << 12));
        assert!(inner.infer_memo.slots_len() > (1 << 12));
        assert!(inner.imv_memo.slots_len() > (1 << 13));
        m.restore_realization(inner);
        let pooled = &m.realization_memos[0];
        assert_eq!(pooled.whnf_memo.slots_len(), 0);
        assert_eq!(pooled.infer_memo.slots_len(), 0);
        assert_eq!(pooled.imv_memo.slots_len(), 0);
    }
}
