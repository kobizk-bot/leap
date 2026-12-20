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
    Constants { scope: usize, epoch: usize, bindings: Bindings, extra: Vec<(u32, bool)> },
    Modules(usize),
    Declaration(Arc<Declaration>, usize),
    Subtree(Arc<Extension>, usize),
    Attribute(usize),
    InteractiveDiagnostics,
    Header(Name),
    Trie(lazy::Prefix),
    ModuleData(ModuleDataSource, bool, Persistent),
    Server(usize),
    Opaque(usize),
    Ir(usize),
    Extensions(usize),
    Async(bool),
    Memo(usize),
}

/// Builtin attribute implementations are installed once by import
/// initializers. Their closures can refer to the tables those initializers
/// populated. Both runtimes must use the registration itself.
#[derive(Default)]
pub(in crate::elab::lean_meta) struct Attributes {
    source: Option<State>,
    entries: FxHashMap<usize, State>,
}

impl Attributes {
    fn refresh<C: Core>(rt: &mut Rt<H<C>>) -> Result<()> {
        let f = rt.find_str("Lean.attributeMapRef").ok_or("missing attribute registry")?;
        let reference = rt.call_objs(f, Vec::new()).map_err(|Trap(t)| t)?;
        let map = reference.borrow().as_any_ref().ok_or("attribute registry")?.get_owned();
        let cache = &mut rt.host.exts.builtin_attributes;
        if cache.source.as_ref().is_some_and(|s| s.ref_handle().same(map.borrow())) { return Ok(()); }
        let raw = map.borrow().downcast::<lean::HashMapRaw<lean::Name, Any>>()?;
        cache.entries = lean_meta::simp::hashmap_entries(raw).into_iter().map(|(_, implementation)| {
            (implementation.addr(), State::of(implementation))
        }).collect();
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
struct Declaration(std::sync::Mutex<Fragment>);

struct Fragment {
    resources: Vec<Resource>,
    values: Heap<Handle>,
}

#[derive(Default)]
pub(in crate::elab::lean_meta) struct DeclarationCache {
    published: FxHashMap<usize, (State, Arc<Declaration>, usize)>,
    installed: RuntimeValues<Declaration, Vec<State>>,
}

struct ContextImage {
    id: usize,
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
    Memo(usize, Heap<Handle>),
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
    frozen: Vec<(lean_meta::info::FrozenKind, usize)>,
    resources: Vec<Resource>,
    values: Heap<Handle>,
}

#[derive(Debug, Clone, Copy, Hash, Eq, PartialEq)]
enum Key {
    Declaration(usize),
    Memo(usize),
    Context(usize),
    Extensions(usize),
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

    fn declare(&mut self, map: &State) -> Result<()> {
        if map.ref_handle().is_scalar() || self.rt.host.exts.published_declarations.published.contains_key(&map.addr()) {
            return Ok(());
        }
        let mut roots = Roots::default();
        let mut todo = vec![map.ref_handle().downcast::<lean::TreeImpl<lean::Name, Any>>()?];
        let known = &self.rt.host.exts.published_declarations.published;
        while let Some(node) = todo.pop() {
            if known.contains_key(&node.addr()) { continue; }
            if let lean::TreeImplView::Inner(item) = node.view() {
                roots.add(node.erase());
                if !known.contains_key(&item.v().addr()) { roots.add(item.v()); }
                todo.extend([item.l(), item.r()]);
            }
        }
        self.fragment(&roots)
    }

    fn fragment(&mut self, roots: &Roots) -> Result<()> {
        let captured = std::mem::take(&mut self.captured);
        let resources = std::mem::take(&mut self.resources);
        let values = self.graph(roots)?;
        let resources = std::mem::replace(&mut self.resources, resources);
        self.captured = captured;
        let version = Arc::new(Declaration(std::sync::Mutex::new(Fragment { resources, values })));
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
            Key::Memo(id) => {
                let cell = self.rt.host.exts.realizations.memo_cells[&id].ref_handle();
                let snapshot = cell.as_any_ref().expect("realization memo").get_owned();
                let mut roots = Roots::default();
                roots.add(snapshot.borrow());
                let values = self.graph(&roots)?;
                Resource::Memo(id, values)
            }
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
                    id, native: body.native.clone(), module: context.module, module_file: context.module_file,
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
            if self.captured.insert(Key::Declaration(Arc::as_ptr(version).addr())) {
                self.resources.push(Resource::Declaration(version.clone()));
            }
            return Ok(Access::Handle(Handle::Declaration(version.clone(), *index)));
        }
        if o.as_any_ref().is_some() && rt.host.exts.realizations.memo_cells.contains_key(&o.addr()) {
            self.resource(Key::Memo(o.addr()))?;
            return Ok(Access::Handle(Handle::Memo(o.addr())));
        }
        if matches!(kind, ObjKind::Ref) && self.interactive.contains(&o.addr()) { return Ok(Access::Handle(Handle::InteractiveDiagnostics)); }
        if matches!(kind, ObjKind::Ctor(_) | ObjKind::Closure) && rt.host.exts.builtin_attributes.entries.contains_key(&o.addr()) { return Ok(Access::Handle(Handle::Attribute(o.addr()))); }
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
            K_CONSTS => {
                let c = constants_ref(o);
                let scope = scope_of(c.epoch_scope);
                self.scope(scope)?;
                let mut extra = Vec::new();
                let mut children = Vec::new();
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
    memos: FxHashMap<usize, Obj>,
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
                Handle::Memo(id) => self.memos[id].clone(),
                Handle::Expr(e) => handles::expr(&mut self.rt.host, *e),
                Handle::Level(l) => handles::level(&mut self.rt.host, *l).erase(),
                Handle::Constants { scope, epoch, bindings, extra } => {
                    let exts = &self.rt.host.exts;
                    let extra = (!extra.is_empty()).then(|| extra.iter().map(|&(n, present)| {
                        let value = present.then(|| args.next().expect("extra constant"));
                        (n, Rc::new(ExtraConst(value, exts.retired_objects.clone())))
                    }).collect());
                    constants_object_with_extra(exts, scope_id(*scope) << SCOPE_BITS | *epoch, bindings, extra)
                }
                Handle::Subtree(version, index) => self.rt.host.exts.published_extensions.installed.get(version)
                    .expect("extension dependency")[*index].clone().into_obj(),
                Handle::Declaration(version, index) => self.rt.host.exts.published_declarations.installed.get(version)
                    .expect("declaration dependency")[*index].clone().into_obj(),
                Handle::Attribute(addr) => self.rt.host.exts.builtin_attributes.entries.get(addr)
                    .ok_or("missing attribute implementation")?.clone().into_obj(),
                Handle::InteractiveDiagnostics => Obj::<lean_rt::view::StRef<Any>>::unattached(Obj::scalar(0)).erase(),
                Handle::Header(module) => header(self.rt, *module).map_err(|Trap(t)| t)?.into_obj(),
                Handle::ModuleData(source, private, root) => match source {
                    ModuleDataSource::Image(i) => artifact_module_data(self.rt, *i, *private, root.get()).to_owned(),
                    ModuleDataSource::Build(m) => build_module_data(self.rt, *m, *private).map_err(|Trap(t)| t)?.into_obj(),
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

    fn extensions(&mut self, states: &ExtensionRoots, values: &[Obj]) -> Result<ExtensionStates> {
        let mut base = ExtensionStates::default();
        for (i, root) in states {
            let v = match root {
                ExtensionRoot::Shared(root) => self.extension(root)?,
                ExtensionRoot::Local(slot) => State::of(values[*slot].borrow()),
            };
            base.insert(*i, v);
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
            let part = v.0.lock().expect("published declaration");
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
                rt: self.rt, memos: Default::default(),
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
            Resource::Memo(id, heap) => {
                let value = self.graph(&heap)?.pop().expect("the realization memo");
                let local = Obj::<lean_rt::view::StRef<Any>>::unattached(value).erase();
                self.memos.insert(*id, local);
            }
            Resource::Context(ctx) => {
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
    pub(in crate::elab::lean_meta) fn capture<C: Core>(rt: &mut Rt<H<C>>, roots: &Roots) -> Result<Self> {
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
            writer.fragment(&initial)?;
        }
        let refs: Vec<_> = roots.values.iter().map(State::ref_handle).collect();
        let (values, frozen) = Heap::publish_indexed(
            &refs, &mut writer, Writer::access, |writer, o| writer.rt.host.frozen_mctxs.mark(o),
        )?;
        let exts = &mut writer.rt.host.exts;
        exts.published_extensions.retain(&writer.seen_extensions);
        Ok(Self {
            imports, modules: exts.artifacts.module_names.clone(), epochs: exts.epochs.clone(),
            revision: lean_meta::record_revision(), declarations, frozen, resources: writer.resources, values,
        })
    }

    pub(in crate::elab::lean_meta) fn install(self, rt: &mut Runtime) -> Result<Vec<Obj>> {
        assert_eq!(self.imports, rt.imported_function_count(), "command reader imports");
        rt.host.exts.artifacts.module_names = self.modules;
        rt.host.exts.epochs = self.epochs;
        lean_meta::RECORD_REVISION.set(self.revision);
        rt.host.exts.published_extensions.sweep();
        let functions = rt.install_local_decls(&self.declarations);
        if functions.iter().any(|(source, target)| source != target) {
            return Err("unlinked function directory in command runtime".into());
        }
        Attributes::refresh(rt)?;
        rt.host.exts.published_declarations.installed.sweep();
        let mut reader = Reader { rt, memos: Default::default(), contexts: Default::default(), versions: Default::default() };
        for resource in &self.resources { reader.install(resource)?; }
        let values = reader.graph(&self.values)?;
        reader.rt.host.frozen_mctxs.install(self.frozen, &values)?;
        Ok(values)
    }
}

pub(in crate::elab::lean_meta) fn publish_environment<C: Core>(rt: &mut Rt<H<C>>, frozen: Ref<'_>) -> Result<crate::meta::realize::PublishedEnvironment> {
    let scope = super::super::Env::of(frozen).map_err(|Trap(t)| t)?.scope();
    let context = rt.host.exts.realizations.context(scope);
    let native = context.body().native.clone();
    Ok(rt.elab().m.engine().publish_environment(native))
}

#[cfg(test)]
mod tests {
    use super::*;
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
            let (image, native) = {
                let mut layer = Layer::<Meta>::enter(&mut main).unwrap();
                let rt = &mut layer.rt;
                let frozen = freeze_current(rt, module).unwrap();
                let mut roots = Roots::default();
                roots.add(frozen.borrow());
                let handle = handles::term(&mut rt.host, ty);
                let term = lean_meta::info::frozen_term(rt, handle.clone()).unwrap();
                assert!(term.borrow().same(handle.borrow()));
                roots.add(term.borrow().erase());
                let image = Image::capture(rt, &roots).unwrap();
                (image, publish_environment(rt, frozen.borrow()).unwrap())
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
                with_command_context(rt, values[0].borrow(), |_, _| {}, |e| {
                    assert_eq!(e.module, module);
                    assert!(e.m.find(name).is_some());
                    assert!(e.m.find(next).is_none());
                    let mut layer = Layer::<Meta>::enter(e).unwrap();
                    let env = super::super::super::environment(&mut layer.rt, module).unwrap();
                    assert!(super::super::super::Env::of(env.ref_handle()).unwrap().full());
                }, |_, _| {}).unwrap();
                drop(layer);
                reader.release(e.m);
            }).unwrap();
            result.wait().unwrap();
            assert!(main.m.find(next).is_some());
        }).unwrap().join().unwrap();
    }
}
