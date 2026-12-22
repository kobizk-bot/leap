//! The Lean side of a command version. Native declarations, branch history,
//! and extension scope operations retain their original identities. Objects
//! that point into a runtime bind to its local caches on first use.
#![forbid(unsafe_code)]

use super::*;
mod returned;
pub(in crate::elab::lean_meta) use returned::Returned;
use crate::elab::lean_meta::{self as lean_meta, handles};
use lean_rt::containers::transfer::{Access, Heap};
use crate::expr::Expr;
use lean_meta::simp::trie::lazy;
use crate::level::Level;
use crate::meta::Meta;
use lean_rt::interp::LocalDecls;
use std::sync::Arc;

type Runtime = Rt<H<Meta>>;
type Result<T> = std::result::Result<T, String>;

enum Handle {
    Expr(Expr),
    Level(Level),
    ImportedConsts,
    LookupCache,
    Constants { scope: usize, epoch: usize, bindings: Bindings, extra: Vec<(u32, bool)> },
    Modules(usize),
    Declaration(Arc<Declaration>, usize),
    Saved(Arc<Declaration>),
    Subtree(Arc<Extension>, usize),
    Attribute(lean_rt::containers::SendObjs),
    InteractiveDiagnostics,
    Header(Name),
    Trie(lazy::Prefix),
    ModuleData(ModuleDataSource, bool, Persistent),
    Server(usize),
    Opaque(usize),
    Ir(usize),
    Extensions(usize),
    Async(bool),
    Memo(Arc<()>),
}

/// Builtin attribute implementations are installed once by import
/// initializers. Their closures can refer to the tables those initializers
/// populated. Both runtimes must use the registration itself.
#[derive(Default)]
pub(in crate::elab::lean_meta) struct Attributes {
    source: Option<State>,
    names: FxHashMap<usize, NameKey>,
    entries: NameMap<State>,
}

impl Attributes {
    fn refresh<C: Core>(rt: &mut Rt<H<C>>) -> Result<()> {
        let f = rt.find_str("Lean.attributeMapRef").ok_or("missing attribute registry")?;
        let reference = rt.call_objs(f, Vec::new()).map_err(|Trap(t)| t)?;
        let map = reference.borrow().as_any_ref().ok_or("attribute registry")?.get_owned();
        let cache = &mut rt.host.exts.builtin_attributes;
        if cache.source.as_ref().is_some_and(|s| s.ref_handle().same(map.borrow())) { return Ok(()); }
        let raw = map.borrow().downcast::<lean::HashMapRaw<lean::Name, Any>>()?;
        cache.names.clear();
        cache.entries.clear();
        for (name, implementation) in lean_meta::simp::hashmap_entries(raw) {
            let key = NameKey::of(name);
            cache.names.insert(implementation.addr(), key.clone());
            cache.entries.insert(key, State::of(implementation));
        }
        cache.source = Some(State::from(map));
        Ok(())
    }
}

/// Only the reader creates projection objects for an extension. Roots
/// without a dependency on the command or its realization environments
/// have one immutable description and one value per runtime.
struct Extension(std::sync::Mutex<Heap<Handle>>);

#[derive(Default)]
pub(in crate::elab::lean_meta) struct ExtensionCache {
    published: FxHashMap<usize, (State, Arc<Extension>)>,
    parts: FxHashMap<usize, (std::sync::Weak<Extension>, usize)>,
    live: usize,
    installed: RuntimeValues<Extension, Vec<State>>,
}

impl ExtensionCache {
    fn retain(&mut self, seen: &FxHashSet<usize>) {
        self.published.retain(|a, _| seen.contains(a));
        self.sweep();
    }

    /// A slot retains the local node until the last version that can
    /// address it is gone. Both ends of a job can reference the slot.
    fn keep(&mut self, version: &Arc<Extension>, values: Vec<State>) {
        for (index, node) in values.iter().enumerate().skip(1) {
            self.parts.insert(node.addr(), (Arc::downgrade(version), index));
        }
        self.installed.keep(version, values);
    }

    fn sweep(&mut self) {
        self.installed.sweep();
        if self.parts.len() > self.live + self.live / 2 {
            self.parts.retain(|_, (version, _)| version.strong_count() != 0);
            self.live = self.parts.len();
        }
    }

    fn subtree(&self, o: Ref<'_>) -> Option<Handle> {
        let (version, index) = self.parts.get(&o.addr())?;
        Some(Handle::Subtree(version.upgrade()?, *index))
    }
}

type ExtensionRoots = Vec<(usize, ExtensionRoot)>;

enum ExtensionRoot {
    Shared(Arc<Extension>),
    Local(usize),
}

/// A declaration's environment is a persistent value. For each insertion
/// in Lean's localRealizationCtxMap, publish only the changed path through
/// the tree and the new entry. Unchanged subtrees point at earlier slots.
/// The reader can open a version even if intervening commands ran locally.
struct Declaration {
    fragment: std::sync::Mutex<Fragment>,
    /// The input slot of a lazy realization in the owner's table. The
    /// slot stays live through the last reader and every returned graph.
    original: Option<usize>,
}

/// An entry in Lean's private localRealizationCtxMap is a three-field
/// RealizationContext. A name lookup needs only the map's spine. Project
/// the saved environment and its private memo the first time Lean reads
/// the context, keeping the projection alive as long as its handle.
pub(in crate::elab::lean_meta) const K_SAVED_REALIZATION: usize = 24;

struct SavedRealization {
    version: Arc<Declaration>,
    value: std::cell::OnceCell<State>,
    retired: Rc<std::cell::RefCell<Vec<State>>>,
}

impl lean_rt::containers::ExternalKind for SavedRealization {
    const KIND: usize = K_SAVED_REALIZATION;
}

impl Drop for SavedRealization {
    fn drop(&mut self) {
        if let Some(value) = self.value.take() { self.retired.borrow_mut().push(value); }
    }
}

pub(in crate::elab::lean_meta) fn realization_field<'a, C: Core>(
    rt: &mut Rt<H<C>>, object: Ref<'a>, index: usize,
) -> lean_rt::interp::R<Ref<'a>> {
    let saved = object.external::<SavedRealization>().expect("a saved realization").get();
    if saved.value.get().is_none() {
        let rt = (rt as &mut dyn std::any::Any).downcast_mut::<Runtime>().expect("a command reader");
        // This projection belongs to the immutable fragment, even if a
        // later command was the first one to demand it. Its constants must
        // keep their epochs alive past the end of that command.
        let local = rt.host.exts.reader_live_epochs.take();
        let projected = Reader { rt, contexts: Default::default(), versions: Default::default() }
            .declaration(&saved.version);
        rt.host.exts.reader_live_epochs = local;
        projected.map_err(Trap)?;
        let installed = rt.host.exts.published_declarations.installed.get(&saved.version)
            .expect("projected realization");
        saved.value.get_or_init(|| installed[0].clone());
    }
    Ok(saved.value.get().expect("projected realization").ref_handle().field(index))
}

struct Fragment {
    resources: Vec<Resource>,
    values: Heap<Handle>,
}

#[derive(Default)]
pub(in crate::elab::lean_meta) struct DeclarationCache {
    published: FxHashMap<usize, (State, Arc<Declaration>, usize)>,
    installed: RuntimeValues<Declaration, Vec<State>>,
    live: usize,
    /// A declaration fragment may share an environment or a memo with
    /// another fragment. Addresses and numeric slots can be recycled.
    contexts: RuntimeValues<(), Weak<Context>>,
    memos: RuntimeValues<(), State>,
}

type RealizationMap = lean::TreeImpl<lean::Name, Any>;

impl DeclarationCache {
    fn trim(&mut self) {
        if self.published.len() > self.live + self.live / 2 {
            self.published.retain(|_, (o, version, _)| {
                !o.ref_handle().is_sole_reference() || version.original.is_some() && Arc::strong_count(version) > 1
            });
            self.live = self.published.len();
        }
    }

    fn memo(&mut self, key: &Arc<()>) -> Obj {
        if let Some(cell) = self.memos.get(key) { return cell.clone().into_obj(); }
        let cell = Obj::<lean_rt::view::StRef<RealizationMap>>::unattached(Obj::<RealizationMap>::leaf()).erase();
        self.memos.keep(key, State::of(cell.borrow()));
        cell
    }

    /// The slot is shared only by projections in this runtime. Its value
    /// belongs to one job. Discard local realizations before dropping the
    /// private name and term segments, including on an error path.
    fn finish(&mut self) {
        for (_, cell) in self.memos.values.values() {
            cell.ref_handle().set_local_ref(Obj::<RealizationMap>::leaf().erase());
        }
        self.installed.sweep();
        self.memos.sweep();
        self.contexts.sweep();
    }
}

struct ContextImage {
    id: usize,
    identity: Arc<()>,
    native: Arc<crate::meta::realize::Environment>,
    module: Name,
    module_file: bool,
    extensions_loaded: bool,
    epoch: usize,
    records: lean_meta::Records,
    enabled: crate::elab::PersistentMap<Name, usize>,
    barriers: Vec<Arc<Vec<Name>>>,
    selection: Selection,
    template: usize,
    declared: Option<usize>,
    base: ExtensionRoots,
    applied: Vec<(usize, usize)>,
    values: Heap<Handle>,
}

enum Resource {
    Declaration(Arc<Declaration>),
    Context(Box<ContextImage>),
    Extensions {
        id: usize,
        scope: usize,
        marks: Marks,
        states: ExtensionRoots,
        values: Heap<Handle>,
    },
}

#[derive(Default)]
pub(in crate::elab::lean_meta) struct Roots {
    values: Vec<State>,
    interactive: FxHashSet<usize>,
}

impl Roots {
    pub(in crate::elab::lean_meta) fn add(&mut self, o: Ref<'_>) -> usize {
        let i = self.values.len();
        self.values.push(State::of(o));
        i
    }
    /// A completed `SnapshotTree` carries a mutable cache for interactive
    /// diagnostics. Rebuild only that cache on the reader. The snapshot,
    /// its message log and the task order are otherwise unchanged.
    pub(in crate::elab::lean_meta) fn tasks(&mut self, tasks: Ref<'_, lean_rt::view::Array<Any>>) -> Result<usize> {
        let mut todo = vec![tasks];
        while let Some(children) = todo.pop() {
            for task in children.iter() {
                let tree = lean_rt::tasks::try_result(task.field(3)).map_err(|Trap(t)| t)?
                    .ok_or("unfinished snapshot task")?;
                let slot = tree.field(0).field(1).field(1);
                if !slot.is_scalar() { self.interactive.insert(slot.field(0).addr()); }
                todo.push(tree.field(1).downcast().expect("snapshot children"));
            }
        }
        Ok(self.add(tasks.erase()))
    }
    fn state(&mut self, s: &State) -> usize { self.add(s.ref_handle()) }

    pub(in crate::elab::lean_meta) fn into_values(self) -> Vec<State> { self.values }
}

/// Each dependency precedes its users. Equal roots in different contexts
/// refer to the same declaration and extension versions in the reader.
pub(in crate::elab::lean_meta) struct Image {
    imports: usize,
    modules: Shared<ModuleNames>,
    epochs: epochs::EpochTree,
    revision: usize,
    declarations: LocalDecls,
    term_kinds: Arc<FxHashSet<String>>,
    side: SideTables,
    frozen: Vec<(lean_meta::info::FrozenKind, usize)>,
    resources: Vec<Resource>,
    values: Heap<Handle>,
}

#[derive(Debug, Clone, Copy, Hash, Eq, PartialEq)]
enum Key {
    Declaration(usize),
    Context(usize),
    Extensions(usize),
}

/// Entries referenced by native identities, outside the Lean object graph.
/// Weak keys keep a snapshot from resurrecting an obsolete branch.
struct SideTables {
    journal: Vec<(std::sync::Weak<lean_meta::Logged>, ExtensionRoot)>,
    retired: Vec<(std::sync::Weak<()>, [Option<usize>; 2])>,
    records: Vec<(Arc<lean_meta::Logged>, usize, bool)>,
    records_revision: usize,
    discarded: Vec<(u32, Vec<(usize, [Option<usize>; 2])>)>,
    memos: Vec<(Arc<()>, usize)>,
    values: Heap<Handle>,
}

struct Writer<'a, C: Core> {
    rt: &'a mut Rt<H<C>>,
    header: Option<(usize, Name)>,
    refused: FxHashSet<u32>,
    interactive: &'a FxHashSet<usize>,
    seen_extensions: FxHashSet<usize>,
    visiting: FxHashSet<Key>,
    captured: FxHashSet<Key>,
    resources: Vec<Resource>,
}

impl<C: Core> Writer<'_, C> {
    fn extension(&mut self, state: &State, roots: &mut Roots) -> Result<ExtensionRoot> {
        let o = state.ref_handle();
        let addr = o.addr();
        if o.is_scalar() { return Ok(ExtensionRoot::Local(roots.state(state))); }
        if let Some((_, graph)) = self.rt.host.exts.published_extensions.published.get(&addr) {
            self.seen_extensions.insert(addr);
            return Ok(ExtensionRoot::Shared(graph.clone()));
        }
        if self.seen_extensions.insert(addr) {
            let (graph, anchors) = Heap::publish_version(o, |node| {
                if node.is_shared() && let Some(part) = self.rt.host.exts.published_extensions.subtree(node) {
                    return Ok(Access::Handle(part));
                }
                self.access(node)
            })?;
            if graph.reusable(|h| matches!(h, Handle::Subtree(..) | Handle::Expr(_) | Handle::Level(_)
                | Handle::Trie(_) | Handle::Attribute(_) | Handle::Opaque(_) | Handle::Server(_)))
            {
                let graph = Arc::new(Extension(std::sync::Mutex::new(graph)));
                let cache = &mut self.rt.host.exts.published_extensions;
                let values = std::iter::once(state.clone()).chain(anchors.into_iter().map(State::from)).collect();
                cache.keep(&graph, values);
                cache.published.insert(addr, (state.clone(), graph.clone()));
                return Ok(ExtensionRoot::Shared(graph));
            }
        }
        Ok(ExtensionRoot::Local(roots.state(state)))
    }

    fn extensions(&mut self, states: &ExtensionStates, roots: &mut Roots) -> Result<ExtensionRoots> {
        states.iter().map(|(&i, state)| Ok((i, self.extension(state, roots)?))).collect()
    }

    fn side_tables(&mut self) -> Result<SideTables> {
        let exts = &self.rt.host.exts;
        let mut roots = Roots::default();
        let mut retired = Vec::new();
        for (key, old) in exts.retired_bindings.values.values() {
            if key.strong_count() == 0 { continue; }
            if old.staged.is_some() { return Err("a staged retired declaration".into()); }
            retired.push((key.clone(), old.forms.each_ref().map(|form| form.as_ref().map(|s| roots.state(s)))));
        }
        // Lean's realizeValue uses a NameMap of tasks. Memo contents are
        // sampled per command, even when the map of declarations is the
        // same as at the preceding publication. Empty maps need no root.
        let mut memos = Vec::new();
        for (cell, identity) in exts.realizations.memo_cells.values() {
            let value = cell.ref_handle().as_any_ref().expect("realization memo").get_owned();
            if !value.borrow().is_scalar() {
                memos.push((identity.clone(), roots.add(value.borrow())));
            }
        }
        let records = exts.retired.iter().map(|record| (
            record.record.clone(), record.epoch, record.bound_to_layer,
        )).collect();
        let records_revision = exts.retired_revision;
        let discarded = exts.discarded.iter().map(|(&name, versions)| (
            name,
            versions.iter().map(|(epoch, forms)| (
                *epoch, forms.each_ref().map(|form| form.as_ref().map(|state| roots.state(state))),
            )).collect(),
        )).collect();
        let entries: Vec<_> = exts.journal_payloads.values.values()
            .filter(|(key, _)| key.strong_count() != 0).cloned().collect();
        let mut journal = Vec::with_capacity(entries.len());
        for (key, state) in entries {
            journal.push((key, self.extension(&state, &mut roots)?));
        }
        let values = self.graph(&roots)?;
        Ok(SideTables { journal, retired, records, records_revision, discarded, memos, values })
    }

    fn declare(&mut self, map: &State) -> Result<()> {
        if map.ref_handle().is_scalar() || self.rt.host.exts.published_declarations.published.contains_key(&map.addr()) {
            return Ok(());
        }
        let mut roots = Roots::default();
        let mut todo = vec![map.ref_handle().downcast::<lean::TreeImpl<lean::Name, Any>>()?];
        let mut entries = Vec::new();
        let known = &self.rt.host.exts.published_declarations.published;
        while let Some(node) = todo.pop() {
            if known.contains_key(&node.addr()) { continue; }
            if let lean::TreeImplView::Inner(item) = node.view() {
                roots.add(node.erase());
                if !known.contains_key(&item.v().addr()) { entries.push(item.v()); }
                todo.extend([item.l(), item.r()]);
            }
        }
        for entry in entries {
            if self.rt.host.exts.published_declarations.published.contains_key(&entry.addr()) { continue; }
            let mut context = Roots::default();
            context.add(entry);
            self.fragment(&context, true)?;
        }
        self.fragment(&roots, false)
    }

    fn fragment(&mut self, roots: &Roots, saved: bool) -> Result<()> {
        let captured = std::mem::take(&mut self.captured);
        let resources = std::mem::take(&mut self.resources);
        let values = self.graph(roots)?;
        let resources = std::mem::replace(&mut self.resources, resources);
        self.captured = captured;
        let version = Arc::new(Declaration {
            fragment: std::sync::Mutex::new(Fragment { resources, values }),
            original: saved.then(|| roots.values[0].addr()),
        });
        let published = &mut self.rt.host.exts.published_declarations.published;
        for (i, root) in roots.values.iter().enumerate() {
            published.entry(root.addr()).or_insert_with(|| (root.clone(), version.clone(), i));
        }
        Ok(())
    }

    fn resource(&mut self, key: Key) -> Result<()> {
        if self.captured.contains(&key) { return Ok(()); }
        if !self.visiting.insert(key) { return Err("cyclic realization environment".into()); }
        let resource = match key {
            Key::Declaration(_) => unreachable!("a retained declaration is already captured"),
            Key::Context(id) => {
                let context = self.rt.host.exts.realizations.context(id);
                let body = context.body();
                let view = &body.view;
                if view.forwarded_exts.is_some() || !view.layered_bases.is_empty() {
                    return Err("an active extension transaction".into());
                }
                let mut roots = Roots::default();
                let template = roots.state(&context.template);
                if let Some(map) = &view.declared { self.declare(map)?; }
                let declared = view.declared.as_ref().map(|s| roots.state(s));
                let base = self.extensions(&view.base, &mut roots)?;
                // An applied extension stores its registration and the last
                // record it consumed. Both runtimes use the same registry.
                let applied = view.applied.iter().map(|(&i, (_, n))| (i, *n)).collect();
                let values = self.graph(&roots)?;
                Resource::Context(Box::new(ContextImage {
                    id, identity: context._slot.identity.clone(), native: body.native.clone(), module: context.module, module_file: context.module_file,
                    extensions_loaded: context.extensions_loaded, epoch: body.epoch,
                    records: body.records.clone(), enabled: body.realizations_enabled.clone(),
                    barriers: body.realization_barriers.clone(), selection: view.selection.clone(),
                    template, declared, base, applied, values,
                }))
            }
            Key::Extensions(id) => {
                let exts = &self.rt.host.exts;
                if exts.checked_views.contains_key(&id) { return Err("a diagnostic extension version".into()); }
                let scope = exts.version_scopes[id - 1];
                let marks = exts.version_records[id - 1].clone();
                let mut roots = Roots::default();
                let version = exts.versions[id - 1].clone();
                self.scope(scope)?;
                let states = self.extensions(&version, &mut roots)?;
                let values = self.graph(&roots)?;
                Resource::Extensions { id, scope, marks, states, values }
            }
        };
        self.resources.push(resource);
        self.visiting.remove(&key);
        self.captured.insert(key);
        Ok(())
    }

    fn scope(&mut self, id: usize) -> Result<()> {
        if id != 0 { self.resource(Key::Context(id))?; }
        Ok(())
    }

    #[inline(always)]
    fn access<'a>(&mut self, o: Ref<'a>) -> Result<Access<'a, Handle>> {
        use lean_rt::obj::ObjKind;
        // The host retains every identity used as a key. An exclusive
        // constructor inside an input cannot also be one of those roots.
        match o.object_kind() {
            ObjKind::Ctor(_) | ObjKind::Array if o.is_sole_reference() => Ok(Access::Inspect),
            ObjKind::ScalarArray | ObjKind::String | ObjKind::BigNum | ObjKind::StructArray => Ok(Access::Inspect),
            _ => self.resource_access(o),
        }
    }

    fn resource_access<'a>(&mut self, o: Ref<'a>) -> Result<Access<'a, Handle>> {
        use lean_rt::obj::ObjKind;
        let kind = o.object_kind();
        let rt = &mut *self.rt;
        // A module header reaches the data of every import. The header
        // belongs to the module, so one worker-local projection covers all
        // of the module's command and declaration environments.
        if let Some((addr, module)) = self.header && o.addr() == addr {
            return Ok(Access::Handle(Handle::Header(module)));
        }
        if o.is_persistent() && rt.host.hs.immutable_image_contains(&rt.host.im, o.addr()) {
            return Ok(Access::Shared);
        }
        if matches!(kind, ObjKind::Ctor(_)) && let Some((_, version, index)) = rt.host.exts.published_declarations.published.get(&o.addr()) {
            if version.original.is_some() {
                debug_assert_eq!(*index, 0);
                return Ok(Access::Handle(Handle::Saved(version.clone())));
            }
            if self.captured.insert(Key::Declaration(Arc::as_ptr(version).addr())) {
                self.resources.push(Resource::Declaration(version.clone()));
            }
            return Ok(Access::Handle(Handle::Declaration(version.clone(), *index)));
        }
        if o.as_any_ref().is_some() && let Some((_, identity)) = rt.host.exts.realizations.memo_cells.get(&o.addr()) {
            return Ok(Access::Handle(Handle::Memo(identity.clone())));
        }
        if matches!(kind, ObjKind::Ref) && self.interactive.contains(&o.addr()) { return Ok(Access::Handle(Handle::InteractiveDiagnostics)); }
        if matches!(kind, ObjKind::Ctor(_) | ObjKind::Closure)
            && let Some(key) = rt.host.exts.builtin_attributes.names.get(&o.addr())
        {
            let name = lean_rt::containers::SendObjs::try_new(vec![key.name().to_owned().erase()])?;
            return Ok(Access::Handle(Handle::Attribute(name)));
        }
        if let Some(closure) = o.closure() {
            let f = closure.fun_id();
            if self.refused.contains(&f) || rt.has_local_constant_value(f) {
                return Err("a closure needs runtime-local initialization".into());
            }
            // The import directory and every later slot are linked by name
            // when the command runtime starts. A closure carries just that
            // slot and its arguments, whose own bindings are checked below.
        }
        let Some((kind, data)) = o.external_word() else { return Ok(Access::Inspect) };
        let h = match kind & 0xff {
            handles::K_EXPR | handles::K_LEVEL => {
                let (kind, id) = handles::handle_id(o).map_err(|Trap(t)| t)?;
                let st = rt.elab().m.st_ref();
                if kind == handles::K_EXPR && st.ex.is_lasting(Expr(id)) {
                    Handle::Expr(Expr(id))
                } else if kind == handles::K_LEVEL && st.lv.is_lasting(Level(id)) {
                    Handle::Level(Level(id))
                } else { return Err("a term in command scratch storage".into()); }
            }
            lean_meta::lazy_value::K_LAZY_EXPR => return Ok(Access::Shared),
            lazy::K_LAZY_INST_TRIE | lazy::K_LAZY_TRIE => {
                let (prefix, roots) = lazy::Prefix::capture(o)?;
                return Ok(Access::Project(Handle::Trie(prefix), roots));
            }
            K_OPAQUE => Handle::Opaque(data),
            K_SERVER_EXTS => Handle::Server(data),
            K_MODULE_DATA => {
                let v = &rt.host.exts.module_data_views[data];
                Handle::ModuleData(v.source, v.private, Persistent::of(v.root).expect("permanent module data"))
            }
            K_IMPORTED_CONSTS => {
                let h = o.external::<ImportedConstsHandle>().unwrap().get();
                return Ok(Access::Project(Handle::ImportedConsts, vec![h.module_data.ref_handle()]));
            }
            K_LOOKUP_CACHE => Handle::LookupCache,
            K_CONSTS => {
                let c = constants_ref(o);
                let scope = scope_of(c.epoch_scope);
                self.scope(scope)?;
                let mut extra = Vec::new();
                let mut children = vec![c.imported.ref_handle()];
                if let Some(map) = &c.extra {
                    for (&n, entry) in map {
                        extra.push((n, entry.0.is_some()));
                        if let Some(v) = &entry.0 { children.push(v.borrow()); }
                    }
                }
                let h = Handle::Constants { scope, epoch: epoch(c.epoch_scope), bindings: c.bindings.clone(), extra };
                return Ok(Access::Project(h, children));
            }
            K_MODULES => {
                let scope = modules_scope(o);
                self.scope(scope)?;
                Handle::Modules(scope)
            }
            K_IR_EXTS => {
                self.scope(data)?;
                Handle::Ir(data)
            }
            K_EXTS => {
                let id = exts_version(o).map_err(|Trap(t)| t)?;
                if id & FROZEN != 0 { self.scope(id & !FROZEN)?; }
                else if id != 0 { self.resource(Key::Extensions(id))?; }
                Handle::Extensions(id)
            }
            K_ASYNC_CONSTS => {
                let (public, constants, base) = async_consts::parts(o);
                return Ok(Access::Project(Handle::Async(public), std::iter::once(constants).chain(base).collect()));
            }
            other => return Err(format!("unbound Lean host resource {other}")),
        };
        Ok(Access::Handle(h))
    }

    fn graph(&mut self, roots: &Roots) -> Result<Heap<Handle>> {
        let refs: Vec<_> = roots.values.iter().map(State::ref_handle).collect();
        Heap::publish(&refs, |o| self.access(o))
    }
}

struct Reader<'a> {
    rt: &'a mut Runtime,
    contexts: FxHashMap<usize, Rc<Context>>,
    versions: FxHashMap<usize, Obj>,
}

impl Reader<'_> {
    fn scope(&self, id: usize) -> usize {
        if id == 0 { 0 } else { self.contexts[&id]._slot.id }
    }

    fn graph(&mut self, values: &Heap<Handle>) -> Result<Vec<Obj>> {
        let owner = self.rt.tasks.owner_id();
        let contexts = &self.contexts;
        let scope_id = |id: usize| if id == 0 { 0 } else { contexts[&id]._slot.id };
        let mut bind = |h: &Handle, args: Vec<Obj>| -> Result<Obj> {
            let mut args = args.into_iter();
            Ok(match h {
                Handle::Trie(prefix) => prefix.install(&mut self.rt.host.exts.lazy_tries, args)?,
                Handle::Memo(id) => self.rt.host.exts.published_declarations.memo(id),
                Handle::Expr(e) => handles::expr(&mut self.rt.host, *e),
                Handle::Level(l) => handles::level(&mut self.rt.host, *l).erase(),
                Handle::ImportedConsts => {
                    let module_data = args.next().expect("imported module data");
                    imported_consts_handle(&self.rt.host.exts, module_data.borrow()).into_obj()
                }
                Handle::LookupCache => lookup_cache(),
                Handle::Constants { scope, epoch, bindings, extra } => {
                    let imported = State::from(args.next().expect("imported constants"));
                    let exts = &self.rt.host.exts;
                    let extra = (!extra.is_empty()).then(|| extra.iter().map(|&(n, present)| {
                        let value = present.then(|| args.next().expect("extra constant"));
                        (n, Rc::new(ExtraConst(value, exts.retired_objects.clone())))
                    }).collect());
                    constants_object_with_extra(exts, scope_id(*scope) << SCOPE_BITS | *epoch, bindings, imported, extra)
                }
                Handle::Subtree(version, index) => self.rt.host.exts.published_extensions.installed.get(version)
                    .expect("extension dependency")[*index].clone().into_obj(),
                Handle::Saved(version) => Obj::<lean_rt::containers::External<SavedRealization>>::new(SavedRealization {
                    version: version.clone(), value: Default::default(), retired: self.rt.host.exts.retired_objects.clone(),
                }).erase(),
                Handle::Declaration(version, index) => self.rt.host.exts.published_declarations.installed.get(version)
                    .expect("declaration dependency")[*index].clone().into_obj(),
                Handle::Attribute(name) => {
                    let key = NameRef::from_any(name.as_slice()[0].borrow());
                    self.rt.host.exts.builtin_attributes.entries.get(&key)
                        .ok_or_else(|| format!("unregistered attribute {}", lean_rt::name::to_string(key.0)))?
                        .clone().into_obj()
                }
                Handle::InteractiveDiagnostics => Obj::<lean_rt::view::StRef<Any>>::unattached(Obj::scalar(0)).erase(),
                Handle::Header(module) => header(self.rt, *module).map_err(|Trap(t)| t)?.into_obj(),
                Handle::ModuleData(source, private, root) => match source {
                    ModuleDataSource::Image(i) => artifact_module_data(self.rt, *i, *private, root.get()).to_owned(),
                    ModuleDataSource::Build(m) => build_module_data(
                        self.rt, *m, ModuleId(0), Some(OLeanLevel::declaration(*private)),
                    ).map_err(|Trap(t)| t)?.into_obj(),
                    ModuleDataSource::Ir(m, id) => build_module_data(
                        self.rt, *m, *id, None,
                    ).map_err(|Trap(t)| t)?.into_obj(),
                },
                Handle::Server(data) => Obj::external_word(K_SERVER_EXTS, *data),
                Handle::Opaque(data) => Obj::external_word(K_OPAQUE, *data),
                Handle::Modules(id) => {
                    let exts = &self.rt.host.exts;
                    exts.realizations.modules(scope_id(*id), &exts.retired_objects)
                }
                Handle::Ir(id) => Obj::external_word(K_IR_EXTS, scope_id(*id)),
                Handle::Extensions(id) => {
                    let v = if *id == 0 { 0 }
                        else if id & FROZEN != 0 { FROZEN | scope_id(id & !FROZEN) }
                        else { return Ok(self.versions[id].clone()) };
                    self.rt.host.exts.version_object(v)
                }
                Handle::Async(public) => async_consts::view(&mut self.rt.host.exts, args.next().expect("async constants"), *public, args.next()),
            })
        };
        values.open(owner, &mut bind)
    }

    fn extension(&mut self, version: &Arc<Extension>) -> Result<State> {
        if let Some(values) = self.rt.host.exts.published_extensions.installed.get(version) {
            return Ok(values[0].clone());
        }
        // A runtime may join at any command. Install missing versions in
        // dependency order without keeping ancestor locks or stack frames.
        let mut todo = vec![(version.clone(), false)];
        while let Some((v, ready)) = todo.pop() {
            let installed = &self.rt.host.exts.published_extensions.installed;
            if installed.get(&v).is_some() { continue; }
            let graph = v.0.lock().expect("published extension");
            if !ready {
                let start = todo.len();
                for h in graph.handles() {
                    if let Handle::Subtree(parent, _) = h && installed.get(parent).is_none() {
                        if todo.len() == start { todo.push((v.clone(), true)); }
                        if !Arc::ptr_eq(&todo.last().unwrap().0, parent) { todo.push((parent.clone(), false)); }
                    }
                }
                if todo.len() > start { continue; }
            }
            let values = self.graph(&graph)?.into_iter().map(State::from).collect();
            self.rt.host.exts.published_extensions.keep(&v, values);
        }
        Ok(self.rt.host.exts.published_extensions.installed.get(version).expect("installed root")[0].clone())
    }

    fn install_side(&mut self, side: SideTables) -> Result<()> {
        let values = self.graph(&side.values)?;
        for (key, forms) in side.retired {
            let Some(key) = key.upgrade() else { continue };
            let table = &mut self.rt.host.exts.retired_bindings;
            if table.get(&key).is_none() {
                let forms = forms.map(|i| i.map(|i| State::of(values[i].borrow())));
                table.keep(&key, RetiredConstant { forms, staged: None });
            }
        }
        self.rt.host.exts.retired = side.records.into_iter().map(|(record, epoch, bound_to_layer)|
            Retired { record, epoch, bound_to_layer }).collect();
        self.rt.host.exts.retired_revision = side.records_revision;
        self.rt.host.exts.retired_views.clear();
        self.rt.host.exts.discarded = side.discarded.into_iter().map(|(name, versions)| (
            name,
            versions.into_iter().map(|(epoch, forms)| (
                epoch, forms.map(|slot| slot.map(|i| State::of(values[i].borrow()))),
            )).collect(),
        )).collect();
        for (key, root) in side.journal {
            let Some(record) = key.upgrade() else { continue };
            if self.rt.host.exts.journal_payloads.get(&record).is_none() {
                let value = self.state(&root, &values)?;
                self.rt.host.exts.journal_payloads.keep(&record, value);
            }
        }
        for (key, slot) in side.memos {
            let cell = self.rt.host.exts.published_declarations.memo(&key);
            cell.borrow().set_local_ref(values[slot].clone());
        }
        Ok(())
    }

    fn state(&mut self, root: &ExtensionRoot, values: &[Obj]) -> Result<State> {
        match root {
            ExtensionRoot::Shared(root) => self.extension(root),
            ExtensionRoot::Local(slot) => Ok(State::of(values[*slot].borrow())),
        }
    }

    fn extensions(&mut self, states: &ExtensionRoots, values: &[Obj]) -> Result<ExtensionStates> {
        let mut base = ExtensionStates::default();
        for (i, root) in states {
            base.insert(*i, self.state(root, values)?);
        }
        Ok(base)
    }

    /// A declaration can close over the entire prefix that precedes it.
    /// Install one fragment at a time even when joining a long module late.
    fn declaration(&mut self, version: &Arc<Declaration>) -> Result<()> {
        if self.rt.host.exts.published_declarations.installed.get(version).is_some() { return Ok(()); }
        let mut todo = vec![(version.clone(), false)];
        while let Some((v, ready)) = todo.pop() {
            let installed = &self.rt.host.exts.published_declarations.installed;
            if installed.get(&v).is_some() { continue; }
            let part = v.fragment.lock().expect("published declaration");
            if !ready {
                let start = todo.len();
                for dep in &part.resources {
                    if let Resource::Declaration(parent) = dep && installed.get(parent).is_none() {
                        if todo.len() == start { todo.push((v.clone(), true)); }
                        todo.push((parent.clone(), false));
                    }
                }
                if todo.len() > start { continue; }
            }
            let mut reader = Reader {
                rt: self.rt,
                contexts: Default::default(), versions: Default::default(),
            };
            for dep in &part.resources {
                if !matches!(dep, Resource::Declaration(_)) { reader.install(dep)?; }
            }
            let entries = reader.graph(&part.values)?.into_iter().map(State::from).collect();
            self.rt.host.exts.published_declarations.installed.keep(&v, entries);
        }
        Ok(())
    }

    fn install(&mut self, resource: &Resource) -> Result<()> {
        match resource {
            Resource::Declaration(version) => self.declaration(version)?,
            Resource::Context(ctx) => {
                let cache = &mut self.rt.host.exts.published_declarations.contexts;
                if let Some(context) = cache.get(&ctx.identity).and_then(Weak::upgrade) {
                    self.contexts.insert(ctx.id, context);
                    return Ok(());
                }
                let values = self.graph(&ctx.values)?;
                let state = |index: usize| State::of(values[index].borrow());
                let mut applied = Applied::default();
                for &(i, revision) in &ctx.applied {
                    let p = persistent_ext(self.rt, i).map_err(|Trap(t)| t)?
                        .ok_or_else(|| format!("unregistered extension {i}"))?;
                    applied.insert(i, (p, revision));
                }
                let base = self.extensions(&ctx.base, &values)?;
                let view = View {
                    selection: ctx.selection.clone(),
                    declared: ctx.declared.map(state),
                    base,
                    applied: applied.into(),
                    ..Default::default()
                };
                let body = ContextBody {
                    native: ctx.native.clone(), records: ctx.records.clone(), realizations_enabled: ctx.enabled.clone(),
                    realization_barriers: ctx.barriers.clone(), view, epoch: ctx.epoch,
                };
                let context = register_context(self.rt, |_slot| Context {
                    module: ctx.module, module_file: ctx.module_file, body: std::cell::RefCell::new(Some(body)),
                    template: state(ctx.template), extensions_loaded: ctx.extensions_loaded,
                    built: Default::default(), query_view: Default::default(), const2modidx: Default::default(),
                    cached_layers: Default::default(), _slot,
                });
                let cache = &mut self.rt.host.exts.published_declarations.contexts;
                cache.values.remove(&Arc::as_ptr(&ctx.identity).addr());
                cache.keep(&ctx.identity, Rc::downgrade(&context));
                self.contexts.insert(ctx.id, context);
            }
            Resource::Extensions { id, scope, marks, states, values } => {
                let scope = self.scope(*scope);
                let values = self.graph(values)?;
                let states = self.extensions(states, &values)?;
                let version = self.rt.host.exts.push_marked_version(states, scope, marks.clone());
                self.versions.insert(*id, version);
            }
        }
        Ok(())
    }
}

impl Image {
    pub(in crate::elab::lean_meta) fn capture<C: Core>(rt: &mut Rt<H<C>>, roots: &mut Roots) -> Result<Self> {
        let imports = rt.imported_function_count();
        let declarations = rt.local_decls();
        let refused = declarations.refused().iter().map(|&(id, _)| id).collect();
        let module = rt.elab().module;
        let header = rt.host.exts.headers.get(&module.0).map(|h| (h.header.addr(), module));
        Attributes::refresh(rt)?;
        let mut writer = Writer { rt, header, refused, interactive: &roots.interactive, seen_extensions: Default::default(), visiting: Default::default(), captured: Default::default(), resources: Vec::new() };
        if let Some(imported) = writer.rt.host.exts.realizations.imported.get(&module.0)
            && !writer.rt.host.exts.published_declarations.published.contains_key(&imported.addr())
        {
            let mut initial = Roots::default();
            initial.state(imported);
            writer.fragment(&initial, false)?;
        }
        let side = writer.side_tables()?;
        let refs: Vec<_> = roots.values.iter().map(State::ref_handle).collect();
        // An input message can retain an environment older than the
        // signature. If a proof reports the message, return that exact
        // environment. Every extra root must have the same slot number
        // in the owner and reader, including indexed frozen contexts.
        let (values, indexed) = Heap::publish_indexed(
            &refs, &mut writer, Writer::access, |writer, o| {
                let mark = writer.rt.host.frozen_mctxs.mark(o);
                if mark.is_some() || matches!(o.object_kind(), lean_rt::obj::ObjKind::Ctor(0))
                    && o.num_objs() == 13 && Env::of(o).is_ok_and(|env| env.engine())
                {
                    Some((State::of(o), mark))
                } else { None }
            },
        )?;
        let mut frozen = Vec::new();
        for ((root, mark), i) in indexed {
            debug_assert_eq!(i, roots.values.len());
            roots.values.push(root);
            if let Some(kind) = mark { frozen.push((kind, i)); }
        }
        lean_meta::ensure_term_elab_kinds(writer.rt);
        let exts = &mut writer.rt.host.exts;
        exts.published_extensions.retain(&writer.seen_extensions);
        exts.published_declarations.trim();
        let term_kinds = lean_meta::TERM_ELAB_KINDS.with(|kinds| kinds.borrow().clone());
        Ok(Self {
            imports, modules: exts.artifacts.module_names.clone(), epochs: exts.epochs.clone(),
            revision: lean_meta::record_revision(), declarations, term_kinds, side, frozen, resources: writer.resources, values,
        })
    }

    pub(in crate::elab::lean_meta) fn register_local_initialized<C: crate::core::Core>(&self, rt: &mut lean_rt::interp::Rt<MetaHost<C>>) -> Result<()> {
        rt.register_local_initialized(&self.declarations)
    }

    pub(in crate::elab::lean_meta) fn install(self, rt: &mut Runtime) -> Result<Vec<Obj>> {
        assert_eq!(self.imports, rt.imported_function_count(), "command reader imports");
        rt.host.exts.artifacts.module_names = self.modules;
        rt.host.exts.epochs = self.epochs;
        lean_meta::RECORD_REVISION.set(self.revision);
        lean_meta::TERM_ELAB_KINDS.with(|kinds| kinds.replace(self.term_kinds));
        lean_meta::TERM_ELAB_KINDS_READY.set(true);
        lean_meta::TERM_ELAB_KIND_CACHE.with(|c| c.borrow_mut().clear());
        rt.host.exts.published_extensions.installed.sweep();
        let functions = rt.install_local_decls(&self.declarations);
        if functions.iter().any(|(source, target)| source != target) {
            return Err("unlinked function directory in command runtime".into());
        }
        Attributes::refresh(rt)?;
        rt.host.exts.published_declarations.installed.sweep();
        let mut reader = Reader { rt, contexts: Default::default(), versions: Default::default() };
        for resource in &self.resources { reader.install(resource)?; }
        reader.install_side(self.side)?;
        let values = reader.graph(&self.values)?;
        reader.rt.host.frozen_mctxs.install(self.frozen, &values)?;
        reader.rt.host.exts.reader_live_epochs = Some(Default::default());
        Ok(values)
    }
}

/// Jobs reuse immutable projections and the imported program. Scratch
/// lookup keys, cached extension answers and realized values are local to
/// the version just read, including when Lean raised an exception.
pub(in crate::elab::lean_meta) fn finish(rt: &mut Runtime) {
    rt.host.frozen_mctxs.clear();
    rt.host.info_elaborators.clear();
    rt.host.deprecated_args.clear();
    rt.host.core_macro_kinds.clear();
    lean_meta::TERM_ELAB_KIND_CACHE.with(|c| c.borrow_mut().clear());
    let exts = &mut rt.host.exts;
    exts.reader_live_epochs = None;
    exts.published_declarations.finish();
    exts.published_extensions.sweep();
    exts.module_idx_memo = None;
    exts.public_axioms.clear();
    exts.realizations.imported.clear();
    let empty = Obj::<RealizationMap>::leaf().erase();
    for (_, (cell, _)) in exts.realizations.memo_cells.drain() {
        cell.ref_handle().set_local_ref(empty.clone());
    }
    exts.realizations.lookups.clear();
    exts.realizations.queries.clear();
    exts.record_entries.clear();
    for id in exts.realizations.reader_answers.drain() {
        if let Some(context) = exts.realizations.contexts[id - 1].upgrade() {
            context.built.borrow_mut().clear();
            context.query_view.borrow_mut().take();
        }
    }
    // syntax::lean_name_ref and native_name_ref only cache IDs in
    // the shared prefix. Its length never decreases during the module.
}

pub(in crate::elab::lean_meta) fn verify(rt: &Runtime) {
    let host = &rt.host;
    let st = host.elab_ref().m.st_ref();
    host.hs.verify_reader(st);
    assert!(host.names.keys().all(|&n| st.names.is_stable(Name(n))));
    assert!(host.native_names.keys().all(|k| st.names.is_stable(*host.native_names.get(k).unwrap())));
    assert!(host.persistent_name_memo.iter().all(|&(_, n)| st.names.is_stable(n))
        && host.name_memo.iter().all(|&(_, n)| st.names.is_stable(n)));
    assert!(host.ident_raws.iter().all(|(id, raw)| raw.is_none() || st.names.is_stable(Name(*id))));
    assert!(host.info_elaborators.is_empty() && host.deprecated_args.is_empty() && host.core_macro_kinds.is_empty());
    assert!(host.exts.module_idx_memo.is_none() && host.exts.public_axioms.is_empty());
    assert!(host.exts.realizations.imported.is_empty() && host.exts.realizations.memo_cells.is_empty());
    assert!(host.exts.realizations.lookups.is_empty() && host.exts.realizations.queries.is_empty());
    assert!(host.exts.realizations.contexts.iter().filter_map(Weak::upgrade)
        .all(|ctx| ctx.built.borrow().is_empty() && ctx.query_view.borrow().is_none()));
    assert!(host.exts.published_declarations.memos.values.values()
        .all(|(_, cell)| cell.ref_handle().as_any_ref().unwrap().get_owned().borrow()
            .same(Obj::<RealizationMap>::leaf().borrow().erase())));
}

pub(in crate::elab::lean_meta) fn publish_environment<C: Core>(rt: &mut Rt<H<C>>, frozen: Ref<'_>) -> Result<crate::meta::realize::PublishedEnvironment> {
    let scope = super::super::Env::of(frozen).map_err(|Trap(t)| t)?.scope();
    let context = rt.host.exts.realizations.context(scope);
    let native = context.body().native.clone();
    rt.elab().m.engine().publish_environment(native)
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn realization_slots_alias_within_one_job_and_start_empty_in_the_next() {
        let mut cache = DeclarationCache::default();
        let id = Arc::new(());
        let empty = Obj::<RealizationMap>::leaf().erase();
        let get = |o: &Obj| o.borrow().as_any_ref().unwrap().get_owned();
        let first = cache.memo(&id);
        assert!(get(&first).borrow().same(empty.borrow()));
        let answer = Obj::string("reader-private result");
        first.borrow().set_local_ref(answer.clone());
        assert!(get(&cache.memo(&id)).borrow().same(answer.borrow()));
        cache.finish();
        assert!(get(&first).borrow().same(empty.borrow()));
        assert!(answer.borrow().is_sole_reference());
        assert!(get(&cache.memo(&id)).borrow().same(empty.borrow()));
    }

    #[test]
    fn command_images_cross_threads() {
        fn assert_send<T: Send>() {}
        assert_send::<Image>();
    }

    #[test]
    #[ignore = "requires a matching LeapMeta toolchain image"]
    fn another_runtime_reads_a_frozen_command() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            use crate::elab::{Elab, command_worker::CommandWorker};
            use crate::env::{Const, Env, Kind, Store};
            use crate::info::Info;
            use crate::meta::realize::EnvironmentReader;
            use crate::modules::Exported;
            use lean_meta::{Meta as Layer, CommandRuntime};

            lean_meta::set_imports(&["Lean".into()]);
            let fresh = || Elab::new(Meta::new(Store::empty(), Env::new(Vec::new()), Info::default()));
            let mut main = fresh();
            let runtime = CommandRuntime::capture(&mut main).unwrap();
            let module = main.m.st.names.of("ReaderTest");
            main.module = module;
            let name = main.m.st.names.of("ReaderTest.first");
            let ty = main.m.st.prop();
            main.m.st.set_checkpoint();
            let c = Const { name, lparams: Vec::new(), ty, kind: Kind::Axiom, unsafe_: false };
            main.m.add_const(c.clone(), Exported::AsIs);
            let (image, native, saved) = {
                let mut layer = Layer::<Meta>::enter(&mut main).unwrap();
                let rt = &mut layer.rt;
                let frozen = freeze_current(rt, module).unwrap();
                let mut roots = Roots::default();
                roots.add(frozen.borrow());
                let handle = handles::term(&mut rt.host, ty);
                let term = lean_meta::info::frozen_term(rt, handle.clone()).unwrap();
                assert!(term.borrow().same(handle.borrow()));
                roots.add(term.borrow().erase());
                // A lazy entry can be projected during a later job. Keep
                // the epoch distinct from the command's own constants.
                let hdr = header(rt, module).unwrap();
                let constants = constants_object(&rt.host.exts, 7, &Bindings::default(), hdr.ref_handle());
                let entry = Obj::ctor(0, [constants, Obj::scalar(0), Obj::scalar(0)], 0);
                let mut fragment = Roots::default();
                fragment.add(entry.borrow());
                Writer {
                    rt, header: None, refused: Default::default(), interactive: &roots.interactive,
                    seen_extensions: Default::default(), visiting: Default::default(),
                    captured: Default::default(), resources: Vec::new(),
                }.fragment(&fragment, true).unwrap();
                let saved = entry.borrow().addr();
                roots.add(Obj::ctor(0, [entry], 0).borrow());
                let image = Image::capture(rt, &mut roots).unwrap();
                (image, publish_environment(rt, frozen.borrow()).unwrap(), saved)
            };
            let worker = CommandWorker::start_native(runtime, fresh).unwrap();
            let next = main.m.st.names.of("ReaderTest.next");
            main.m.add_const(Const { name: next, ..c }, Exported::AsIs);
            let result = worker.submit(move |_| {
                let mut reader = EnvironmentReader::default();
                let mut e = Elab::new(reader.enter(native));
                let mut layer = Layer::<Meta>::enter(&mut e).unwrap();
                let rt = &mut layer.rt;
                let values = image.install(rt).unwrap();
                let local = handles::term(&mut rt.host, ty);
                assert!(values[1].borrow().same(local.borrow().erase()));
                assert_eq!(handles::to_expr(&mut rt.host, values[1].borrow()).unwrap(), ty);
                assert_eq!(handles::case_tag(rt, values[1].borrow()).unwrap(), handles::tags::SORT);
                with_command_context(rt, values[0].borrow(), |_, _| {}, |rt| {
                    let e = rt.elab();
                    assert_eq!(e.module, module);
                    assert!(e.m.find(name).is_some());
                    assert!(e.m.find(next).is_none());
                    let mut layer = Layer::<Meta>::enter(e).unwrap();
                    let env = super::super::super::environment(&mut layer.rt, module).unwrap();
                    assert!(super::super::super::Env::of(env.ref_handle()).unwrap().full());
                    Ok(())
                }, |_, _| {}).unwrap();
                let entry = values[2].borrow().field(0);
                assert!(!rt.host.exts.live_epochs.borrow().contains_key(&7));
                let constants = realization_field(rt, entry, 0).unwrap();
                assert_eq!(constants_ref(constants).epoch_scope, 7);
                assert!(!rt.host.exts.reader_live_epochs.as_ref().unwrap().borrow().contains_key(&7));
                let mut output = Roots::default();
                output.add(entry);
                let returned = Returned::capture(rt, &output, &values, 0).unwrap();
                drop(output);
                drop(values);
                finish(rt);
                assert!(rt.host.exts.live_epochs.borrow().contains_key(&7));
                drop(layer);
                reader.release(e.m);
                returned
            }).unwrap();
            let returned = result.wait().unwrap();
            drop(worker);
            let mut layer = Layer::<Meta>::enter(&mut main).unwrap();
            let cache = &mut layer.rt.host.exts.published_declarations;
            // Only the result graph holds the slot open on behalf of the reader.
            assert!(cache.published[&saved].0.ref_handle().is_sole_reference());
            cache.live = 0;
            cache.trim();
            let (values, _) = returned.install(&mut layer.rt, &[]).unwrap();
            assert_eq!(values[0].borrow().addr(), saved);
            drop(values);
            let cache = &mut layer.rt.host.exts.published_declarations;
            cache.live = 0;
            cache.trim();
            assert!(!cache.published.contains_key(&saved));
            drop(layer);
            assert!(main.m.find(next).is_some());
        }).unwrap().join().unwrap();
    }
}
