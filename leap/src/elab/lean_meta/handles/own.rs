//! Lean objects that can outlive a native context. Lasting native handles remain shared; handles for local
//! variables become ordinary Lean constructors, preserving their Lean names after the native context is gone.
#![forbid(unsafe_code)]
use super::*;
use super::super::env::State;
use lean_rt::obj::{ObjId, Root};

/// LIFO cycle-detection path for `Published::immutable`: a small linear slice for typical tree depths
/// (1-instruction `pop` and zero hashing), spilling into a reusable hash set only on deep graphs.
#[derive(Default)]
struct SmallPath {
    vec: Vec<usize>,
    set: rustc_hash::FxHashSet<usize>,
}

impl SmallPath {
    const INLINE_LIMIT: usize = 24;

    #[inline(always)]
    fn clear(&mut self) {
        self.vec.clear();
        if !self.set.is_empty() {
            self.set.clear();
        }
    }

    #[inline(always)]
    fn push(&mut self, addr: usize) -> bool {
        if self.set.is_empty() {
            if self.vec.contains(&addr) {
                return false;
            }
            if self.vec.len() < Self::INLINE_LIMIT {
                self.vec.push(addr);
                return true;
            }
            self.spill(addr)
        } else {
            self.set.insert(addr)
        }
    }

    #[cold]
    #[inline(never)]
    fn spill(&mut self, addr: usize) -> bool {
        self.set.extend(self.vec.drain(..));
        self.set.insert(addr)
    }

    #[inline(always)]
    fn pop(&mut self, addr: usize) {
        if self.set.is_empty() {
            let popped = self.vec.pop();
            debug_assert_eq!(popped, Some(addr));
        } else {
            self.set.remove(&addr);
        }
    }

    fn shrink(&mut self) {
        if self.vec.capacity() > 64 {
            self.vec.clear();
            self.vec.shrink_to(64);
        }
        if self.set.capacity() > 64 {
            self.set = rustc_hash::FxHashSet::default();
        }
    }
}

#[derive(Default)]
pub(crate) struct Objects {
    /// Converted inputs by address: the input and the converted result, one reference owned each.
    stable: FxHashMap<usize, (Obj, Obj)>,
    /// Converted immutable graphs made persistent by their owners; their addresses cannot be recycled.
    persistent: super::persistent::Persistent,
    published: Published,
    /// Module-scoped roots whose only non-pure descendants are already-escaped `Thunk`s, completed
    /// converted `Task`s, and immutable (`0` / `FROZEN`) extension versions. Skipped by `copy_graph`
    /// without weakening `published`'s strict immutability invariant (`is_immutable_graph`,
    /// `check_global_constant`, `handoff_pure`). Cleared at `end_module`.
    escaped: FxHashSet<Root>,
    /// Cell addresses (`Thunk` / `ST.Ref`) reachable from roots in `escaped`. Writing a non-escaped-safe
    /// value through one of these cells invalidates `escaped`; writes through unrelated cells (such as
    /// `Core.State` or `Command.State` refs) do not.
    escaped_cells: FxHashSet<usize>,
    escaped_live_after_sweep: usize,
    /// Indexed immutable subgraphs whose values contain no runtime-specific handle or closure, by address.
    handoff_pure: FxHashSet<Root>,
    pub(crate) versions: rustc_hash::FxHashSet<usize>,
    /// The extension versions whose states the declaration has made lasting, and those states' addresses. Each entry
    /// holds its version's object: a version's states change in place only while that object is exclusive, and the
    /// version's map holds its states.
    pub(crate) owned_versions: FxHashMap<usize, State>,
    pub(crate) owned_states: rustc_hash::FxHashSet<usize>,
}

impl Drop for Objects {
    fn drop(&mut self) { self.clear_memo(); }
}

/// Immutable compound values reachable from published extension states, by address. Each indexed address has
/// an owning reference, preventing pointer recycling and exclusive updates while it is recognized.
#[derive(Default)]
struct Published {
    zygote_nodes: FxHashSet<Root>,
    nodes: FxHashSet<Root>,
    live_after_sweep: usize,
    path: SmallPath,
    open: Vec<bool>,
}

/// Whether `o` is a handle of the declaration's terms.
#[inline(always)]
fn local_handle(o: Ref<'_>) -> bool {
    matches!(kind_of(o), Some((K_EXPR | K_LEVEL, HandleSlot::Local(_))))
}

/// Whether `o` is an environment's extensions object.
#[inline(always)]
fn extensions(o: Ref<'_>) -> bool {
    o.external_word().is_some_and(|(k, _)| k == super::super::env::K_EXTS)
}

impl Published {
    fn layer_for_lane(&mut self) {
        assert!(self.zygote_nodes.is_empty(), "a lane forked from a lane");
        self.zygote_nodes = std::mem::take(&mut self.nodes);
        self.live_after_sweep = 0;
    }

    fn shrink_scratch(&mut self) {
        self.path.shrink();
        if self.open.capacity() > 256 {
            self.open.clear();
            self.open.shrink_to(256);
        }
    }

    #[inline(always)]
    fn contains_id(&self, id: ObjId) -> bool {
        self.nodes.contains(&id)
            || (!self.zygote_nodes.is_empty() && self.zygote_nodes.contains(&id))
    }

    #[inline(always)]
    fn contains(&self, o: Ref<'_>) -> bool {
        self.contains_id(o.id())
    }

    #[inline]
    fn get(&self, addr: usize) -> Option<Obj> {
        let id = ObjId::from_addr(addr)?;
        self.nodes.get(&id).or_else(|| self.zygote_nodes.get(&id)).map(|r| r.clone().into_obj())
    }

    #[inline]
    fn retain(&mut self, o: Ref<'_>) {
        if !self.contains_id(o.id()) {
            self.nodes.insert(Root::of(o));
        }
    }

    /// Certify the root and shared subtrees. A compound with only one owner is reached by only one
    /// edge, so it needs no path entry and its parent keeps it alive. A cycle reachable from the
    /// root has a node with an incoming edge from within and from outside the cycle.
    fn immutable<const DELTA: bool>(&mut self, root: Ref<'_>, previous: Ref<'_>, images: &mut super::ImageRanges, persistent: &mut super::persistent::Persistent) -> bool {
        if DELTA {
            self.immutable_delta(root, previous, images, persistent)
        } else {
            self.immutable_fresh(root, images, persistent)
        }
    }

    #[inline(always)]
    fn child_needs_visit(&self, field: Ref<'_>, images: &mut super::ImageRanges, persistent: &mut super::persistent::Persistent) -> bool {
        if field.is_scalar() { return false; }
        let kind_needs = match field.graph_node() {
            lean_rt::obj::GraphNode::Leaf => return false,
            lean_rt::obj::GraphNode::Compound(fs) => {
                if fs.is_empty() { return false; }
                true
            }
            lean_rt::obj::GraphNode::Ref | lean_rt::obj::GraphNode::Thunk => field.ref_count() > 0,
            lean_rt::obj::GraphNode::External => extensions(field) || local_handle(field),
            lean_rt::obj::GraphNode::Promise | lean_rt::obj::GraphNode::Task => true,
        };
        if !kind_needs { return false; }
        let frc = field.ref_count();
        if frc != 1 {
            if frc == 0 {
                let fa = field.addr();
                if images.contains(fa) || persistent.contains(fa) { return false; }
            }
            if self.contains_id(field.id()) { return false; }
        }
        true
    }

    fn immutable_fresh(&mut self, root: Ref<'_>, images: &mut super::ImageRanges, persistent: &mut super::persistent::Persistent) -> bool {
        if root.is_scalar() || images.contains(root.addr()) { return true; }
        self.path.clear();
        self.immutable_fresh_rec(root, true, 0, images, persistent).unwrap_or(false)
    }

    /// Returns `Some(true)` if immutable, `Some(false)` if mutable content was found, `None` if a cycle aborted the walk.
    fn immutable_fresh_rec(
        &mut self,
        o: Ref<'_>,
        is_root: bool,
        depth: u32,
        images: &mut super::ImageRanges,
        persistent: &mut super::persistent::Persistent,
    ) -> Option<bool> {
        if o.is_scalar() { return Some(true); }
        let fields = match o.graph_node() {
            lean_rt::obj::GraphNode::Compound(fields) => {
                if fields.is_empty() { return Some(true); }
                fields
            }
            lean_rt::obj::GraphNode::Leaf => return Some(true),
            lean_rt::obj::GraphNode::Ref | lean_rt::obj::GraphNode::Thunk => {
                let rc = o.ref_count();
                return Some(rc <= 0);
            }
            lean_rt::obj::GraphNode::Promise => return Some(false),
            lean_rt::obj::GraphNode::Task => {
                let state = o.task_state();
                return Some(state.completed && state.converted && state.stable);
            }
            lean_rt::obj::GraphNode::External => {
                return Some(!(extensions(o) || local_handle(o)));
            }
        };
        let addr = o.addr();
        let rc = o.ref_count();
        if rc != 1 {
            if rc == 0 && (images.contains(addr) || persistent.contains(addr)) { return Some(true); }
            if self.contains_id(o.id()) { return Some(true); }
        }
        if depth >= 1024 {
            // Preserve any active ancestor path while completing this deep subtree iteratively.
            return Some(self.immutable_fresh_iter(o, is_root, images, persistent));
        }
        let track = is_root || rc != 1;
        if track && !self.path.push(addr) {
            return None;
        }
        let mut all_ok = true;
        for &field in fields {
            if field.is_scalar() { continue; }
            match self.immutable_fresh_rec(field, false, depth + 1, images, persistent) {
                Some(true) => {}
                Some(false) => all_ok = false,
                None => {
                    if track { self.path.pop(addr); }
                    return None;
                }
            }
        }
        if track {
            self.path.pop(addr);
            if all_ok {
                if rc == 0 {
                    persistent.insert(addr);
                } else {
                    self.nodes.insert(Root::of(o));
                }
            }
        }
        Some(all_ok)
    }

    #[cold]
    #[inline(never)]
    fn immutable_fresh_iter(&mut self, root: Ref<'_>, is_root: bool, images: &mut super::ImageRanges, persistent: &mut super::persistent::Persistent) -> bool {
        let _ = is_root;
        self.open.clear();
        let mut pending: smallvec::SmallVec<[Ref<'_>; 64]> = smallvec::SmallVec::new();
        pending.push(root);
        let mut root_ok = true;
        while let Some(o) = pending.pop() {
            if o.is_scalar() {
                let closing = pending.pop().expect("open node");
                self.path.pop(closing.addr());
                let ok = self.open.pop().expect("open immutability frame");
                if ok {
                    if closing.is_persistent() {
                        persistent.insert(closing.addr());
                    } else {
                        self.nodes.insert(Root::of(closing));
                    }
                } else if let Some(top) = self.open.last_mut() {
                    *top = false;
                } else {
                    root_ok = false;
                }
                continue;
            }
            let fields = match o.graph_node() {
                lean_rt::obj::GraphNode::Compound(fields) => {
                    if fields.is_empty() { continue; }
                    fields
                }
                lean_rt::obj::GraphNode::Leaf => continue,
                lean_rt::obj::GraphNode::Ref | lean_rt::obj::GraphNode::Thunk => {
                    if o.ref_count() > 0 {
                        if let Some(top) = self.open.last_mut() { *top = false; } else { root_ok = false; }
                    }
                    continue;
                }
                lean_rt::obj::GraphNode::Promise => {
                    if let Some(top) = self.open.last_mut() { *top = false; } else { root_ok = false; }
                    continue;
                }
                lean_rt::obj::GraphNode::Task => {
                    let state = o.task_state();
                    if !(state.completed && state.converted && state.stable) {
                        if let Some(top) = self.open.last_mut() { *top = false; } else { root_ok = false; }
                    }
                    continue;
                }
                lean_rt::obj::GraphNode::External => {
                    if extensions(o) || local_handle(o) {
                        if let Some(top) = self.open.last_mut() { *top = false; } else { root_ok = false; }
                    }
                    continue;
                }
            };
            let addr = o.addr();
            let rc = o.ref_count();
            if rc != 1 {
                if rc == 0 && (images.contains(addr) || persistent.contains(addr)) { continue; }
                if self.contains_id(o.id()) { continue; }
            }
            let track = o.same(root) || rc != 1;
            let mark = pending.len();
            if track {
                pending.push(o);
                pending.push(Ref::scalar(0));
            }
            let after_sentinel = pending.len();
            for &field in fields.iter().rev() {
                if self.child_needs_visit(field, images, persistent) {
                    pending.push(field);
                }
            }
            if track {
                if pending.len() == after_sentinel {
                    pending.truncate(mark);
                    if rc == 0 {
                        persistent.insert(addr);
                    } else {
                        self.nodes.insert(Root::of(o));
                    }
                } else {
                    if !self.path.push(addr) { return false; }
                    self.open.push(true);
                }
            }
        }
        root_ok
    }

    fn immutable_delta(&mut self, root: Ref<'_>, previous: Ref<'_>, images: &mut super::ImageRanges, persistent: &mut super::persistent::Persistent) -> bool {
        if root.same(previous) || root.is_scalar() || images.contains(root.addr()) { return true; }
        self.path.clear();
        self.immutable_delta_rec(root, previous, true, 0, images, persistent).unwrap_or(false)
    }

    fn immutable_delta_rec(
        &mut self,
        o: Ref<'_>,
        prior: Ref<'_>,
        is_root: bool,
        depth: u32,
        images: &mut super::ImageRanges,
        persistent: &mut super::persistent::Persistent,
    ) -> Option<bool> {
        if o.same(prior) || o.is_scalar() { return Some(true); }
        if prior.is_scalar() {
            return self.immutable_fresh_rec(o, is_root, depth, images, persistent);
        }
        let fields = match o.graph_node() {
            lean_rt::obj::GraphNode::Compound(fields) => {
                if fields.is_empty() { return Some(true); }
                fields
            }
            lean_rt::obj::GraphNode::Leaf => return Some(true),
            lean_rt::obj::GraphNode::Ref | lean_rt::obj::GraphNode::Thunk => {
                return Some(o.ref_count() <= 0);
            }
            lean_rt::obj::GraphNode::Promise => return Some(false),
            lean_rt::obj::GraphNode::Task => {
                let state = o.task_state();
                return Some(state.completed && state.converted && state.stable);
            }
            lean_rt::obj::GraphNode::External => {
                return Some(!(extensions(o) || local_handle(o)));
            }
        };
        let addr = o.addr();
        let rc = o.ref_count();
        if rc != 1 {
            if rc == 0 && (images.contains(addr) || persistent.contains(addr)) { return Some(true); }
            if self.contains_id(o.id()) { return Some(true); }
        }
        let prior_fields = prior.children_slice();
        if !is_root && prior_fields.len() <= 5 && prior_fields.iter().any(|&pf| o.same(pf)) {
            return Some(true);
        }
        if depth >= 1024 {
            return Some(self.immutable_delta_iter(o, prior, is_root, images, persistent));
        }
        let track = is_root || rc != 1;
        let mut pushed = false;
        let same_tag = o.tag() == prior.tag();
        let mut all_ok = true;
        for (index, &field) in fields.iter().enumerate() {
            if field.is_scalar() || field.same(prior) { continue; }
            let old = prior_fields.get(index).copied().unwrap_or(Ref::scalar(0));
            if field.same(old) { continue; }
            if prior_fields.len() <= 5 && prior_fields.iter().any(|&pf| field.same(pf)) { continue; }
            if track && !pushed {
                if !self.path.push(addr) { return None; }
                pushed = true;
            }
            let next_prior = if !old.is_scalar() {
                old
            } else if same_tag {
                prior
            } else {
                Ref::scalar(0)
            };
            let res = if next_prior.is_scalar() {
                self.immutable_fresh_rec(field, false, depth + 1, images, persistent)
            } else {
                self.immutable_delta_rec(field, next_prior, false, depth + 1, images, persistent)
            };
            match res {
                Some(true) => {}
                Some(false) => all_ok = false,
                None => {
                    if pushed { self.path.pop(addr); }
                    return None;
                }
            }
        }
        if track {
            if pushed { self.path.pop(addr); }
            if all_ok {
                if rc == 0 {
                    persistent.insert(addr);
                } else {
                    self.nodes.insert(Root::of(o));
                }
            }
        }
        Some(all_ok)
    }

    #[cold]
    #[inline(never)]
    fn immutable_delta_iter(&mut self, root: Ref<'_>, previous: Ref<'_>, is_root: bool, images: &mut super::ImageRanges, persistent: &mut super::persistent::Persistent) -> bool {
        let _ = is_root;
        self.open.clear();
        // `(o, prior)`: when `o` is scalar, `prior` is the node whose open immutability frame is closing.
        let mut pending: smallvec::SmallVec<[(Ref<'_>, Ref<'_>); 64]> = smallvec::SmallVec::new();
        pending.push((root, previous));
        let mut root_ok = true;
        while let Some((o, prior)) = pending.pop() {
            if o.is_scalar() {
                let closing = prior;
                self.path.pop(closing.addr());
                let ok = self.open.pop().expect("open immutability frame");
                if ok {
                    if closing.is_persistent() {
                        persistent.insert(closing.addr());
                    } else {
                        self.nodes.insert(Root::of(closing));
                    }
                } else if let Some(top) = self.open.last_mut() {
                    *top = false;
                } else {
                    root_ok = false;
                }
                continue;
            }
            let addr = o.addr();
            let rc = o.ref_count();
            if rc == 0 && persistent.contains(addr) { continue; }
            if rc != 1 && self.contains_id(o.id()) { continue; }
            let fields = match o.graph_node() {
                lean_rt::obj::GraphNode::Compound(fields) => fields,
                lean_rt::obj::GraphNode::Ref | lean_rt::obj::GraphNode::Thunk if rc <= 0 => continue,
                lean_rt::obj::GraphNode::Promise | lean_rt::obj::GraphNode::Ref | lean_rt::obj::GraphNode::Thunk => {
                    if let Some(top) = self.open.last_mut() { *top = false; } else { root_ok = false; }
                    continue;
                }
                lean_rt::obj::GraphNode::Task => {
                    let state = o.task_state();
                    if !(state.completed && state.converted && state.stable) {
                        if let Some(top) = self.open.last_mut() { *top = false; } else { root_ok = false; }
                    }
                    continue;
                }
                lean_rt::obj::GraphNode::External if extensions(o) || local_handle(o) => {
                    if let Some(top) = self.open.last_mut() { *top = false; } else { root_ok = false; }
                    continue;
                }
                _ => continue,
            };
            if fields.is_empty() { continue; }
            if prior.is_scalar() {
                let track = o.same(root) || rc != 1;
                let mark = pending.len();
                if track {
                    pending.push((Ref::scalar(0), o));
                }
                let after_sentinel = pending.len();
                for &field in fields.iter().rev() {
                    if self.child_needs_visit(field, images, persistent) {
                        pending.push((field, Ref::scalar(0)));
                    }
                }
                if track {
                    if pending.len() == after_sentinel {
                        pending.truncate(mark);
                        if rc == 0 {
                            persistent.insert(addr);
                        } else {
                            self.nodes.insert(Root::of(o));
                        }
                    } else {
                        if !self.path.push(addr) { return false; }
                        self.open.push(true);
                    }
                }
                continue;
            }
            let prior_fields = prior.children_slice();
            if !o.same(root) && prior_fields.len() <= 5 && prior_fields.iter().any(|&pf| o.same(pf)) {
                continue;
            }
            let track = o.same(root) || rc != 1;
            let mark = pending.len();
            if track {
                pending.push((Ref::scalar(0), o));
            }
            let after_sentinel = pending.len();
            let same_tag = o.tag() == prior.tag();
            for (index, &field) in fields.iter().enumerate().rev() {
                if field.is_scalar() || field.same(prior) { continue; }
                let old = prior_fields.get(index).copied().unwrap_or(Ref::scalar(0));
                if field.same(old) { continue; }
                if prior_fields.len() <= 5 && prior_fields.iter().any(|&pf| field.same(pf)) { continue; }
                if self.child_needs_visit(field, images, persistent) {
                    let next_prior = if !old.is_scalar() {
                        old
                    } else if same_tag {
                        prior
                    } else {
                        Ref::scalar(0)
                    };
                    pending.push((field, next_prior));
                }
            }
            if track {
                if pending.len() == after_sentinel {
                    pending.truncate(mark);
                    if rc == 0 {
                        persistent.insert(addr);
                    } else {
                        self.nodes.insert(Root::of(o));
                    }
                } else {
                    if !self.path.push(addr) { return false; }
                    self.open.push(true);
                }
            }
        }
        root_ok
    }

    /// [`Self::collect`] once the index has doubled since the last one, which bounds the cost of sweeping within a
    /// module by the index's growth.
    fn collect_grown(&mut self, persistent: &mut super::persistent::Persistent) {
        if self.nodes.len() < self.live_after_sweep.saturating_mul(2).max(4096) { return; }
        self.collect(persistent);
    }

    /// Release the indexed nodes only the index still owns, and then those they alone kept. One pass over the index
    /// reads each node's header once.
    fn collect(&mut self, persistent: &mut super::persistent::Persistent) {
        let mut dead: Vec<ObjId> = Vec::new();
        self.nodes.retain(|node| {
            let b = node.ref_handle();
            let rc = b.ref_count();
            if rc == 0 {
                persistent.insert(b.addr());
                return false;
            }
            if rc == 1 || rc == -1 { dead.push(node.id()); }
            true
        });
        let mut children: Vec<ObjId> = Vec::new();
        while let Some(id) = dead.pop() {
            if let Some(root) = self.nodes.take(&id) {
                // Only indexed children remain alive after the parent is dropped.
                children.clear();
                children.extend(
                    root.ref_handle().children_slice().iter()
                        .filter(|c| !c.is_scalar())
                        .map(|c| c.id())
                        .filter(|cid| self.nodes.contains(cid)),
                );
                drop(root);
                dead.extend(children.iter().copied().filter(|cid| self.nodes.get(cid).is_some_and(|n| n.ref_handle().is_sole_reference())));
            }
        }
        self.live_after_sweep = self.nodes.len();
    }
}

enum Shape {
    Plain,
    Native { kind: usize, tag: usize, data: u64, scalar: Option<u64> },
    Compound,
    /// A cell, with whether it is a thunk (vs `ST.Ref`) and whether it has a value and a function.
    Cell { is_thunk: bool, value: bool, fun: bool },
    Task { convert: bool },
    Promise,
    Extensions { immutable_version: bool },
}

enum Children<'s> {
    Slice(&'s [Ref<'s>]),
    Owned(smallvec::SmallVec<[Ref<'s>; 4]>),
}

impl<'s> Children<'s> {
    #[inline(always)]
    fn as_slice(&self) -> &[Ref<'s>] {
        match self {
            Self::Slice(s) => s,
            Self::Owned(v) => v.as_slice(),
        }
    }
}

struct Node<'s> {
    shape: Shape,
    children: Children<'s>,
    tracked: bool,
    had_escaped_child: bool,
}

/// An object's conversion: in progress, in progress with the shell a cycle refers to, or done (stable, escaped, or unstable).
enum Out {
    Pending,
    Shell(lean_rt::obj::Shell),
    DoneStable(Obj),
    DoneEscaped(Obj),
    DoneUnstable(Obj),
    /// The object keeps its identity unchanged and only reaches already-escaped thunks / immutable extension versions.
    UnchangedEscaped,
    /// The object keeps its identity unchanged, but reaches a mutable ref, pending task, or uncertified prior subtree.
    UnchangedUnstable,
}

const _: () = assert!(std::mem::size_of::<Out>() == 16);

#[inline(always)]
fn out_obj(o: Ref<'_>, values: &FxHashMap<usize, Out>) -> Obj {
    if o.is_scalar() { return o.to_owned(); }
    match values.get(&o.addr()) {
        Some(Out::DoneStable(v) | Out::DoneEscaped(v) | Out::DoneUnstable(v)) => v.clone(),
        Some(Out::Shell(shell)) => shell.object(),
        _ => o.to_owned(),
    }
}

impl Objects {
    fn clear_memo(&mut self) {
        for (_, (_, output)) in self.stable.drain() {
            let output = output.borrow();
            if !output.is_scalar() && output.ref_count() == 0 {
                self.persistent.insert(output.addr());
            }
        }
    }

    pub(crate) fn layer_for_lane(&mut self) {
        self.published.layer_for_lane();
    }

    pub(crate) fn end_declaration(&mut self) {
        self.owned_states.clear();
        self.owned_versions.clear();
        self.clear_memo();
        if self.published.nodes.len() >= self.published.live_after_sweep.saturating_mul(2).max(4096) {
            self.handoff_pure.retain(|o| {
                let rc = o.ref_handle().ref_count();
                rc == 0 || !matches!(rc, 2 | -2)
            });
        }
        self.published.collect_grown(&mut self.persistent);
        self.collect_escaped_grown();
        self.published.shrink_scratch();
        crate::shared::clear_map(&mut self.stable);
    }

    fn collect_escaped_grown(&mut self) {
        if self.escaped.len() < self.escaped_live_after_sweep.saturating_mul(2).max(4096) {
            return;
        }
        let mut dead: Vec<ObjId> = Vec::new();
        self.escaped.retain(|node| {
            let rc = node.ref_handle().ref_count();
            if rc == 0 {
                return false;
            }
            if rc == 1 || rc == -1 {
                dead.push(node.id());
            }
            true
        });
        let mut children: Vec<ObjId> = Vec::new();
        while let Some(id) = dead.pop() {
            if let Some(root) = self.escaped.take(&id) {
                children.clear();
                children.extend(
                    root.ref_handle().children_slice().iter()
                        .filter(|c| !c.is_scalar())
                        .map(|c| c.id())
                        .filter(|cid| self.escaped.contains(cid)),
                );
                drop(root);
                dead.extend(children.iter().copied().filter(|cid| self.escaped.get(cid).is_some_and(|n| n.ref_handle().is_sole_reference())));
            }
        }
        self.escaped_live_after_sweep = self.escaped.len();
    }

    /// After a module, whose extension states the next one no longer reads: release what only the index keeps.
    pub(crate) fn end_module(&mut self) {
        self.end_declaration();
        self.handoff_pure.clear();
        self.escaped.clear();
        self.escaped_cells.clear();
        self.escaped_live_after_sweep = 0;
        self.published.collect(&mut self.persistent);
    }

    pub(crate) fn handoff_is_pure(&self, o: Ref<'_>) -> bool { self.handoff_pure.contains(&o.id()) }

    /// A published node's reference in the index certifies its lifetime and immutable edges.
    pub(crate) fn handoff_remember_pure(&mut self, o: Ref<'_>) {
        if o.ref_count() == 0 || self.published.contains(o) {
            if !self.handoff_pure.contains(&o.id()) {
                self.handoff_pure.insert(Root::of(o));
            }
        }
    }

    /// [`Objects::copy_immutable`], indexing the immutable compound values it meets as published, so that a later
    /// conversion skips them: a value a module converts many times (a realization's action, reaching much of the
    /// environment) is certified once.
    pub(crate) fn copy_immutable_indexed<C: Core>(&mut self, rt: &mut Rt<MetaHost<C>>, root: Ref) -> R<(Obj, bool)> {
        self.copy_graph::<_, true>(rt, root, Ref::scalar(0)).map(|(v, s, _)| (v, s))
    }

    /// [`Objects::copy_immutable`]'s value, of `root`'s type.
    pub(crate) fn copy<C: Core, T: lean_rt::verified::Shape>(&mut self, rt: &mut Rt<MetaHost<C>>, root: Ref<'_, T>) -> R<Obj<T>> {
        self.copy_immutable(rt, root.erase())?.0.downcast().or_else(trap)
    }

    /// The converted value, and whether no mutable cell or extension version can introduce local handles.
    pub(crate) fn copy_immutable<C: Core>(&mut self, rt: &mut Rt<MetaHost<C>>, root: Ref) -> R<(Obj, bool)> {
        self.copy_graph::<_, false>(rt, root, Ref::scalar(0)).map(|(v, s, _)| (v, s))
    }

    /// Convert a value that outlives the declaration (an extension state, a logged message), indexing its immutable
    /// compound values as published.
    pub(crate) fn copy_published<C: Core>(&mut self, rt: &mut Rt<MetaHost<C>>, root: Ref) -> R<Obj> {
        self.copy_graph::<_, true>(rt, root, Ref::scalar(0)).map(|(value, _, _)| value)
    }

    /// Certify an already-immutable compound value (such as the `PersistentEnvExtensionState` wrapper around
    /// immutable `OrderedEntries` and an already-published payload) so subsequent `copy_delta` calls see
    /// `known_prior == true` and diff only the changed subtree instead of walking the full graph.
    pub(crate) fn certify_published(&mut self, o: Ref<'_>) {
        if !o.is_scalar() && !o.is_persistent() {
            self.published.retain(o);
        }
    }

    /// Record an already-escaped cell address (`Thunk` / `ST.Ref`) reachable from [`Self::certify_escaped`] roots.
    pub(crate) fn note_escaped_cell(&mut self, addr: usize) {
        self.escaped_cells.insert(addr);
    }

    /// Certify an already-escaped module-scoped object whose only non-pure descendants are escaped `Thunk`s,
    /// completed converted `Task`s, and immutable (`0` / `FROZEN`) extension versions.
    pub(crate) fn certify_escaped(&mut self, o: Ref<'_>, hs: &mut super::Handles, im: &lean_rt::images::Images) {
        if o.is_scalar() || o.is_persistent() {
            return;
        }
        hs.images.update(im);
        if self.is_certified_in(o, &mut hs.images) || self.escaped.contains(&o.id()) {
            return;
        }
        static VERIFY: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
        if *VERIFY.get_or_init(|| std::env::var_os("LEAP_VERIFY_PURE_PUBLISH").is_some()) {
            let holder = lean_rt::obj::Holder::default();
            let mut seen = FxHashSet::default();
            let mut stack = vec![o];
            while let Some(n) = stack.pop() {
                if n.is_scalar() || !seen.insert(n.addr()) {
                    continue;
                }
                if self.is_certified_in(n, &mut hs.images) || self.escaped.contains(&n.id()) {
                    continue;
                }
                match n.graph_node() {
                    lean_rt::obj::GraphNode::Leaf => {}
                    lean_rt::obj::GraphNode::Compound(fs) => stack.extend(fs.iter().copied()),
                    lean_rt::obj::GraphNode::Thunk => {
                        if n.ref_count() > 0 {
                            assert_eq!(n.cell_context(), lean_rt::obj::ESCAPED_CONTEXT, "certify_escaped saw unescaped thunk");
                            assert!(self.escaped_cells.contains(&n.addr()), "certify_escaped saw untracked thunk cell");
                            if let Some((v, f)) = n.cell_contents() {
                                if let Some(v) = v { stack.push(holder.keep(v)); }
                                if let Some(f) = f { stack.push(holder.keep(f)); }
                            }
                        }
                    }
                    lean_rt::obj::GraphNode::Ref => {
                        if n.ref_count() > 0 {
                            assert_eq!(n.cell_context(), lean_rt::obj::ESCAPED_CONTEXT, "certify_escaped saw unescaped ST.Ref");
                            assert!(self.escaped_cells.contains(&n.addr()), "certify_escaped saw untracked ST.Ref cell");
                            if let Some((v, f)) = n.cell_contents() {
                                if let Some(v) = v { stack.push(holder.keep(v)); }
                                if let Some(f) = f { stack.push(holder.keep(f)); }
                            }
                        }
                    }
                    lean_rt::obj::GraphNode::Promise => panic!("certify_escaped saw Promise"),
                    lean_rt::obj::GraphNode::Task => {
                        let st = n.task_state();
                        assert!(st.completed && st.converted, "certify_escaped saw incomplete/unconverted Task");
                        if let Some(res) = n.task_result_owned() {
                            stack.push(holder.keep(res));
                        }
                    }
                    lean_rt::obj::GraphNode::External => {
                        assert!(!local_handle(n), "certify_escaped saw local handle");
                        if extensions(n) {
                            let v = super::super::env::exts_version(n).expect("exts version");
                            assert!(v == 0 || (v & (1 << 63)) != 0, "certify_escaped saw mutable extension version {v}");
                        }
                    }
                }
            }
        }
        self.escaped.insert(Root::of(o));
    }

    /// Convert a changed extension state. The previous state has already escaped the declaration,
    /// so physically shared parts can be retained, including cells with the runtime's escape barrier.
    pub(crate) fn copy_delta<C: Core>(&mut self, rt: &mut Rt<MetaHost<C>>, root: Ref, previous: Ref) -> R<(Obj, bool)> {
        self.copy_graph::<_, true>(rt, root, previous).map(|(v, s, _)| (v, s))
    }

    #[inline(always)]
    fn is_certified_in(&self, o: Ref<'_>, images: &mut super::ImageRanges) -> bool {
        o.is_scalar()
            || images.contains(o.addr())
            || self.persistent.contains(o.addr())
            || self.published.contains(o)
    }

    pub(crate) fn is_certified(&self, o: Ref<'_>, hs: &mut super::Handles, im: &lean_rt::images::Images) -> bool {
        hs.images.update(im);
        self.is_certified_in(o, &mut hs.images)
    }

    pub(crate) fn is_escaped(&self, o: Ref<'_>) -> bool {
        !o.is_scalar() && self.escaped.contains(&o.id())
    }

    /// Certify `o` as immutable without mutating it; returns `false` if any reachable node is mutable or local.
    pub(crate) fn is_immutable_graph(&mut self, o: Ref<'_>, hs: &mut super::Handles, im: &lean_rt::images::Images) -> bool {
        hs.images.update(im);
        if self.is_certified_in(o, &mut hs.images) {
            return true;
        }
        self.published.immutable::<false>(o, Ref::scalar(0), &mut hs.images, &mut self.persistent)
    }

    /// Certify `root` as immutable in O(1) when the caller proved every input was certified and no impure
    /// operation occurred while constructing `root`.
    pub(crate) fn certify_pure_root(&mut self, root: Ref<'_>, hs: &mut super::Handles, im: &lean_rt::images::Images) {
        hs.images.update(im);
        if root.is_scalar() || self.is_certified_in(root, &mut hs.images) {
            return;
        }
        static VERIFY: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
        if *VERIFY.get_or_init(|| std::env::var_os("LEAP_VERIFY_PURE_PUBLISH").is_some()) {
            let mut probe = Published::default();
            let mut probe_persistent = super::persistent::Persistent::default();
            assert!(
                probe.immutable::<false>(root, Ref::scalar(0), &mut hs.images, &mut probe_persistent),
                "certify_pure_root called on non-immutable object!"
            );
        }
        if root.is_persistent() {
            self.persistent.insert(root.addr());
        } else {
            self.published.retain(root);
        }
    }

    /// Certify an immutable `importedEntries` array and, when `payload_stable` holds, the outer
    /// `PersistentEnvExtensionState` pair `[entries, published]` so subsequent delta publications reuse it.
    pub(crate) fn certify_imported_pair(&mut self, hs: &mut super::Handles, im: &lean_rt::images::Images, entries: Ref<'_>, whole: Ref<'_>, payload_stable: bool) {
        hs.images.update(im);
        if !entries.is_scalar() && !self.is_certified_in(entries, &mut hs.images) {
            if entries.is_persistent() {
                self.persistent.insert(entries.addr());
            } else {
                self.published.retain(entries);
            }
        }
        if payload_stable && !whole.is_scalar() && !self.is_certified_in(whole, &mut hs.images) {
            if whole.is_persistent() {
                self.persistent.insert(whole.addr());
            } else {
                self.published.retain(whole);
            }
        }
    }

    /// An earlier import fold may be usable as an immutable predecessor. Raw import
    /// caches also hold transient results, so use the predecessor only with a certificate.
    pub(crate) fn copy_import<C: Core>(&mut self, rt: &mut Rt<MetaHost<C>>, root: Ref, previous: Ref) -> R<Obj> {
        self.copy_import_checked(rt, root, previous).map(|(value, _)| value)
    }

    pub(crate) fn copy_import_checked<C: Core>(&mut self, rt: &mut Rt<MetaHost<C>>, root: Ref, previous: Ref) -> R<(Obj, bool)> {
        self.copy_import_checked_escaped(rt, root, previous).map(|(v, s, _)| (v, s))
    }

    pub(crate) fn copy_import_checked_escaped<C: Core>(&mut self, rt: &mut Rt<MetaHost<C>>, root: Ref, previous: Ref) -> R<(Obj, bool, bool)> {
        rt.host.hs.images.update(&rt.host.im);
        let previous = if !previous.is_scalar()
            && (self.is_certified_in(previous, &mut rt.host.hs.images) || self.escaped.contains(&previous.id()))
        {
            previous
        } else {
            Ref::scalar(0)
        };
        self.copy_graph::<_, true>(rt, root, previous)
    }

    /// The value written into a cell that outlives its invocation, after the cell's `previous` value (by address; may
    /// have been freed unless certified). A value the cell kept without converting it (written before the cell escaped)
    /// can hold local handles, so the previous value is a predecessor only with a certificate.
    pub(crate) fn copy_cell<C: Core>(&mut self, rt: &mut Rt<MetaHost<C>>, target: usize, root: Ref, previous: usize) -> R<Obj> {
        let previous = self.published.get(previous)
            .or_else(|| ObjId::from_addr(previous).and_then(|id| self.escaped.get(&id).map(|r| r.clone().into_obj())));
        let (value, _, escaped_safe) = self.copy_graph::<_, true>(rt, root, previous.as_ref().map_or_else(|| Ref::scalar(0), Obj::borrow))?;
        if !escaped_safe && target != 0 && self.escaped_cells.contains(&target) {
            // A cell reachable from `escaped` now holds an incomplete task, promise, or mutable
            // extension version; clear `escaped` so subsequent publications revisit graphs reaching it.
            self.escaped.clear();
            self.escaped_cells.clear();
            self.escaped_live_after_sweep = 0;
        }
        Ok(value)
    }

    fn copy_graph<C: Core, const PUBLISH: bool>(&mut self, rt: &mut Rt<MetaHost<C>>, root: Ref, previous: Ref) -> R<(Obj, bool, bool)> {
        let _meter = super::super::meters::enter(super::super::meters::Kind::Terms);
        if root.is_scalar() { return Ok((root.to_owned(), true, true)); }
        // This memo owns both graphs. Its entries are only a conversion shortcut; live realization values
        // and extension states keep their own references independently of the memo.
        if self.stable.len() >= 65536 { self.clear_memo(); }
        rt.host.hs.images.update(&rt.host.im);
        let key = root.addr();
        let root_rc = root.ref_count();
        if root_rc != 1 {
            if (root_rc == 0 && (rt.host.hs.images.contains(key) || self.persistent.contains(key))) || self.published.contains(root) {
                return Ok((root.to_owned(), true, true));
            }
            if self.escaped.contains(&root.id()) {
                return Ok((root.to_owned(), false, true));
            }
        }
        if let Some((_, output)) = self.stable.get(&key) {
            return Ok((output.clone(), true, true));
        }
        let prior_published = !previous.is_scalar()
            && (rt.host.hs.images.contains(previous.addr())
                || self.persistent.contains(previous.addr())
                || self.published.contains(previous));
        let prior_escaped = !prior_published && !previous.is_scalar() && self.escaped.contains(&previous.id());
        if PUBLISH {
            let images = &mut rt.host.hs.images;
            let stable = if prior_published {
                self.published.immutable::<true>(root, previous, images, &mut self.persistent)
            } else if previous.is_scalar() {
                self.published.immutable::<false>(root, Ref::scalar(0), images, &mut self.persistent)
            } else {
                // An escaped predecessor can reach mutable cells, e.g. lazy parser thunks.
                // Diff it directly below, keeping shared subtrees unstable/escaped. A fresh proof
                // of immutability would have to walk the shared parts as well.
                false
            };
            if stable {
                return Ok((root.to_owned(), true, true));
            }
        }
        // Replacing a cell or an extension state can drop its old graph during this walk. The holder keeps
        // values extracted from mutable cells/tasks/promises alive while their addresses identify the conversion.
        let holder = lean_rt::obj::Holder::default();
        let mut values: FxHashMap<usize, Out> = FxHashMap::default();
        let mut pending: Vec<(usize, Node)> = Vec::new();
        let mut stack: smallvec::SmallVec<[(Ref<'_>, Ref<'_>); 64]> = smallvec::SmallVec::new();
        stack.push((root, previous));
        let result = (|| {
            while let Some((first, second)) = stack.pop() {
                if !first.is_scalar() {
                    let (o, prior) = (first, second);
                    let key = o.addr();
                    let rc = o.ref_count();
                    if rc == 0 && self.persistent.contains(key) {
                        continue;
                    }
                    if rc != 1 {
                        if let Some(out) = values.get_mut(&key) {
                            // A pending conversion is an ancestor whose immutable shell a cycle needs.
                            if matches!(out, Out::Pending) { *out = Out::Shell(lean_rt::obj::Shell::of(o)); }
                            continue;
                        }
                        if self.published.contains_id(o.id()) {
                            continue;
                        }
                        if self.escaped.contains(&o.id()) {
                            values.insert(key, Out::UnchangedEscaped);
                            continue;
                        }
                    }
                    // A pop moves the tail of the old stack into the stack slot, and balanced trees
                    // rotate up to 5-field inner nodes. Like an unchanged field, that value already
                    // outlives the declaration.
                    let prior_fields = if prior.is_scalar() { &[] } else { prior.children_slice() };
                    if o.same(prior) || (prior_fields.len() <= 5 && prior_fields.iter().any(|&field| o.same(field))) {
                        if prior_published {
                            continue;
                        }
                        if prior_escaped {
                            values.insert(key, Out::UnchangedEscaped);
                            continue;
                        }
                        let node_kind = o.graph_node();
                        if !matches!(node_kind, lean_rt::obj::GraphNode::Task | lean_rt::obj::GraphNode::Promise) {
                            // A shared published subtree may still contain mutable cells.
                            values.insert(key, Out::UnchangedUnstable);
                            continue;
                        }
                    }
                    if rc != 1 && let Some((_, output)) = self.stable.get(&key) {
                        values.insert(key, Out::DoneStable(output.clone()));
                        continue;
                    }
                    let node_kind = o.graph_node();
                    let (shape, children) = match node_kind {
                        lean_rt::obj::GraphNode::Compound(fields) if !fields.is_empty() => {
                            (Shape::Compound, Children::Slice(fields))
                        }
                        lean_rt::obj::GraphNode::External if local_handle(o) => {
                            let (kind, id) = handle_id(o)?;
                            let st = rt.elab().m.st();
                            let closed = if kind == K_EXPR {
                                !st.ex.has_fvar(Expr(id)) && !st.ex.has_any_mvar(Expr(id))
                            } else { !st.lv.has_mvar(Level(id)) };
                            if closed {
                                // Publication owns a persistent handle. The live handle keeps its slot and projected fields.
                                let output = if kind == K_EXPR {
                                    let e = st.persist(Expr(id)).expect("a closed expression");
                                    expr(&mut rt.host, e)
                                } else {
                                    let l = st.lv.persist(Level(id)).expect("a closed level");
                                    level(&mut rt.host, l).erase()
                                };
                                values.insert(key, Out::DoneStable(output));
                                continue;
                            }
                            let t = case_tag(rt, o)?;
                            let n = if kind == K_EXPR { [1, 1, 1, 1, 2, 2, 3, 3, 4, 1, 2, 3][t] }
                                else { [0, 1, 2, 2, 1, 1][t] };
                            let mut owned = smallvec::SmallVec::with_capacity(n);
                            for i in 0..n { owned.push(proj(rt, o, i)?); }
                            let scalar = (kind == K_EXPR && matches!(t, tags::LAM | tags::FORALL | tags::LET))
                                .then(|| sproj(rt, o, n, 8)).transpose()?;
                            let data = if kind == K_EXPR {
                                expr_data(rt, o)?
                            } else if t != 0 {
                                level_data(rt, o)?
                            } else {
                                0
                            };
                            (Shape::Native { kind, tag: t, data, scalar }, Children::Owned(owned))
                        }
                        lean_rt::obj::GraphNode::Promise => {
                            let mut owned = smallvec::SmallVec::new();
                            owned.extend(o.promise_task().map(|task| holder.keep(task)));
                            values.insert(key, Out::UnchangedUnstable);
                            (Shape::Promise, Children::Owned(owned))
                        }
                        lean_rt::obj::GraphNode::Task => {
                            let state = o.task_state();
                            if !state.completed {
                                values.insert(key, Out::UnchangedUnstable);
                                continue;
                            }
                            let convert = !state.converted;
                            if !convert && state.stable {
                                (Shape::Plain, Children::Slice(&[]))
                            } else {
                                if convert {
                                    assert_eq!(state.owner, rt.tasks.owner_id(), "an unpublished task belongs to this runtime");
                                }
                                let mut owned = smallvec::SmallVec::new();
                                owned.push(holder.keep(o.task_result_owned().expect("a completed task's result")));
                                values.insert(key, Out::UnchangedUnstable);
                                (Shape::Task { convert }, Children::Owned(owned))
                            }
                        }
                        lean_rt::obj::GraphNode::Ref | lean_rt::obj::GraphNode::Thunk if o.ref_count() <= 0 => {
                            (Shape::Plain, Children::Slice(&[]))
                        }
                        lean_rt::obj::GraphNode::Ref | lean_rt::obj::GraphNode::Thunk => {
                            let is_thunk = matches!(node_kind, lean_rt::obj::GraphNode::Thunk);
                            let (value, fun) = o.cell_contents().expect("an unshared cell");
                            let shape = Shape::Cell { is_thunk, value: value.is_some(), fun: fun.is_some() };
                            let mut owned = smallvec::SmallVec::new();
                            owned.extend([value, fun].into_iter().flatten().map(|part| holder.keep(part)));
                            // Mutable cells keep their identity, including cycles through environments and
                            // promise maps. They and their ancestors are visited on every copy unless escaped-safe.
                            values.insert(key, Out::UnchangedUnstable);
                            (shape, Children::Owned(owned))
                        }
                        lean_rt::obj::GraphNode::External if extensions(o) => {
                            let v = super::super::env::exts_version(o)?;
                            let immutable_version = v == 0 || (v & (1 << 63)) != 0;
                            (Shape::Extensions { immutable_version }, Children::Slice(&[]))
                        }
                        _ => (Shape::Plain, Children::Slice(&[])),
                    };
                    if matches!(shape, Shape::Plain) {
                        continue;
                    }
                    let tracked = !(rc == 1 && matches!(shape, Shape::Compound));
                    if tracked {
                        values.entry(key).or_insert(Out::Pending);
                    }
                    stack.push((Ref::scalar(0), o));
                    let images = &mut rt.host.hs.images;
                    let mut had_escaped_child = false;
                    for (i, &child) in children.as_slice().iter().enumerate().rev() {
                        if child.is_scalar() { continue; }
                        match child.graph_node() {
                            lean_rt::obj::GraphNode::Leaf => continue,
                            lean_rt::obj::GraphNode::Compound(fs) if fs.is_empty() => continue,
                            lean_rt::obj::GraphNode::Ref | lean_rt::obj::GraphNode::Thunk if child.ref_count() <= 0 => continue,
                            lean_rt::obj::GraphNode::External if !extensions(child) && !local_handle(child) => continue,
                            _ => {}
                        }
                        let crc = child.ref_count();
                        if crc != 1 {
                            if crc == 0 {
                                let ca = child.addr();
                                if images.contains(ca) || self.persistent.contains(ca) { continue; }
                            }
                            if self.published.contains_id(child.id()) { continue; }
                            if self.escaped.contains(&child.id()) {
                                had_escaped_child = true;
                                continue;
                            }
                        }
                        let old = if child.same(prior) { prior } else { prior_fields.get(i).copied().unwrap_or(Ref::scalar(0)) };
                        if prior_escaped
                            && (child.same(old)
                                || (prior_fields.len() <= 5 && prior_fields.iter().any(|&pf| child.same(pf))))
                        {
                            had_escaped_child = true;
                            continue;
                        }
                        stack.push((child, old));
                    }
                    pending.push((key, Node { shape, children, tracked, had_escaped_child }));
                    continue;
                }
                let o = second;
                let key = o.addr();
                let (pending_key, node) = pending.pop().expect("an object's children were visited");
                debug_assert_eq!(key, pending_key);
                // Mutable cells already have their identity in the value table.
                let shell = if node.tracked {
                    match values.get_mut(&key).expect("a visited object") {
                        out @ Out::Shell(_) if !matches!(node.shape, Shape::Cell { .. }) => match std::mem::replace(out, Out::Pending) {
                            Out::Shell(shell) => Some(shell),
                            _ => unreachable!(),
                        },
                        _ => None,
                    }
                } else {
                    None
                };
                let mut stable = !node.had_escaped_child && !matches!(node.shape, Shape::Cell { .. } | Shape::Promise | Shape::Extensions { .. });
                let mut escaped_safe = match node.shape {
                    Shape::Compound | Shape::Native { .. } | Shape::Cell { .. } | Shape::Task { .. } | Shape::Plain => true,
                    Shape::Extensions { immutable_version } => immutable_version,
                    Shape::Promise => false,
                };
                let mut unchanged = true;
                let child_slice = node.children.as_slice();
                if !values.is_empty() {
                    for &child in child_slice {
                        if child.is_scalar() { continue; }
                        if let Some(out) = values.get(&child.addr()) {
                            match out {
                                Out::DoneStable(v) => unchanged &= child.same(v.borrow()),
                                Out::DoneEscaped(v) => {
                                    stable = false;
                                    unchanged &= child.same(v.borrow());
                                }
                                Out::UnchangedEscaped => {
                                    stable = false;
                                }
                                Out::DoneUnstable(v) => {
                                    stable = false;
                                    escaped_safe = false;
                                    unchanged &= child.same(v.borrow());
                                }
                                Out::UnchangedUnstable => {
                                    stable = false;
                                    escaped_safe = false;
                                }
                                Out::Shell(_) | Out::Pending => {
                                    stable = false;
                                    escaped_safe = false;
                                    unchanged = false;
                                }
                            }
                        }
                    }
                }
                // Immutable nodes need a shell only when a child changes or a cycle needs its address.
                let compound = matches!(node.shape, Shape::Compound);
                if compound && unchanged && shell.is_none() {
                    if stable {
                        let rc = o.ref_count();
                        if rc == 0 {
                            self.persistent.insert(key);
                            if node.tracked { values.remove(&key); }
                        } else if PUBLISH {
                            let shared = rc > 1 || rc < 0;
                            if o.same(root) || shared {
                                self.published.retain(o);
                                if node.tracked { values.remove(&key); }
                            }
                        } else {
                            let owned = o.to_owned();
                            self.stable.insert(key, (owned.clone(), owned));
                            if node.tracked { values.remove(&key); }
                        }
                    } else if escaped_safe {
                        if PUBLISH {
                            let rc = o.ref_count();
                            if rc != 0 && (o.same(root) || rc > 1 || rc < 0) {
                                self.escaped.insert(Root::of(o));
                            }
                        }
                        values.insert(key, Out::UnchangedEscaped);
                    } else {
                        values.insert(key, Out::UnchangedUnstable);
                    }
                    continue;
                }
                let output = match node.shape {
                    Shape::Compound if unchanged && (stable || shell.is_none()) => o.to_owned(),
                    Shape::Compound => {
                        let mut shell = shell.unwrap_or_else(|| lean_rt::obj::Shell::of(o));
                        for (i, &child) in child_slice.iter().enumerate() {
                            let v = if !child.is_scalar() && child.addr() == key {
                                shell.object()
                            } else {
                                out_obj(child, &values)
                            };
                            shell.set(i, v);
                        }
                        shell.finish()
                    }
                    Shape::Native { kind, tag, data, scalar } => {
                        use lean_rt::views as lean;
                        let child_typed = |i: usize| out_obj(child_slice[i], &values);
                        if kind == K_EXPR {
                            match tag {
                                tags::BVAR => Obj::<lean::Expr>::bvar_impl(data, child_typed(0).downcast().or_else(trap)?).erase(),
                                tags::FVAR => Obj::<lean::Expr>::fvar_impl(data, child_typed(0).downcast().or_else(trap)?).erase(),
                                tags::MVAR => Obj::<lean::Expr>::mvar_impl(data, child_typed(0).downcast().or_else(trap)?).erase(),
                                tags::SORT => Obj::<lean::Expr>::sort_impl(data, child_typed(0).downcast().or_else(trap)?).erase(),
                                tags::CONST => Obj::<lean::Expr>::const_impl(data, child_typed(0).downcast().or_else(trap)?, child_typed(1).downcast().or_else(trap)?).erase(),
                                tags::APP => Obj::<lean::Expr>::app_impl(data, child_typed(0).downcast().or_else(trap)?, child_typed(1).downcast().or_else(trap)?).erase(),
                                tags::LAM => Obj::<lean::Expr>::lam_impl(data, child_typed(0).downcast().or_else(trap)?, child_typed(1).downcast().or_else(trap)?, child_typed(2).downcast().or_else(trap)?, scalar.unwrap_or(0) as u8).erase(),
                                tags::FORALL => Obj::<lean::Expr>::forall_e_impl(data, child_typed(0).downcast().or_else(trap)?, child_typed(1).downcast().or_else(trap)?, child_typed(2).downcast().or_else(trap)?, scalar.unwrap_or(0) as u8).erase(),
                                tags::LET => Obj::<lean::Expr>::let_e_impl(data, child_typed(0).downcast().or_else(trap)?, child_typed(1).downcast().or_else(trap)?, child_typed(2).downcast().or_else(trap)?, child_typed(3).downcast().or_else(trap)?, scalar.unwrap_or(0) != 0).erase(),
                                tags::LIT => Obj::<lean::Expr>::lit_impl(data, child_typed(0).downcast().or_else(trap)?).erase(),
                                tags::MDATA => Obj::<lean::Expr>::mdata_impl(data, child_typed(0).downcast().or_else(trap)?, child_typed(1).downcast().or_else(trap)?).erase(),
                                tags::PROJ => Obj::<lean::Expr>::proj_impl(data, child_typed(0).downcast().or_else(trap)?, child_typed(1).downcast().or_else(trap)?, child_typed(2).downcast().or_else(trap)?).erase(),
                                _ => unreachable!("unknown Expr tag"),
                            }
                        } else {
                            match tag {
                                0 => Obj::<lean::Level>::zero_impl().erase(),
                                1 => Obj::<lean::Level>::succ_impl(data, child_typed(0).downcast().or_else(trap)?).erase(),
                                2 => Obj::<lean::Level>::max_impl(data, child_typed(0).downcast().or_else(trap)?, child_typed(1).downcast().or_else(trap)?).erase(),
                                3 => Obj::<lean::Level>::imax_impl(data, child_typed(0).downcast().or_else(trap)?, child_typed(1).downcast().or_else(trap)?).erase(),
                                4 => Obj::<lean::Level>::param_impl(data, child_typed(0).downcast().or_else(trap)?).erase(),
                                5 => Obj::<lean::Level>::mvar_impl(data, child_typed(0).downcast().or_else(trap)?).erase(),
                                _ => unreachable!("unknown Level tag"),
                            }
                        }
                    }
                    Shape::Cell { is_thunk: _, value, fun } => {
                        let mut idx = 0;
                        let v = value.then(|| { let r = out_obj(child_slice[idx], &values); idx += 1; r });
                        let f = fun.then(|| out_obj(child_slice[idx], &values));
                        o.escape_cell(v, f);
                        if escaped_safe {
                            if PUBLISH {
                                self.escaped_cells.insert(key);
                                let rc = o.ref_count();
                                if rc != 0 && (o.same(root) || rc > 1 || rc < 0) {
                                    self.escaped.insert(Root::of(o));
                                }
                            }
                            values.insert(key, Out::UnchangedEscaped);
                        }
                        continue;
                    }
                    Shape::Task { convert } => {
                        let result = out_obj(child_slice[0], &values);
                        if convert {
                            o.convert_task_result(rt.tasks.owner_id(), result, stable);
                        } else {
                            assert!(o.task_result_owned().is_some_and(|r| r.borrow().same(result.borrow())), "a shared task's result has lasting children");
                            if stable {
                                o.task_mark_result_stable();
                            }
                        }
                        if stable {
                            values.remove(&key);
                        } else if escaped_safe {
                            if PUBLISH {
                                let rc = o.ref_count();
                                if rc != 0 && (o.same(root) || rc > 1 || rc < 0) {
                                    self.escaped.insert(Root::of(o));
                                }
                            }
                            values.insert(key, Out::UnchangedEscaped);
                        }
                        continue;
                    }
                    Shape::Promise => continue,
                    Shape::Extensions { immutable_version } => {
                        if immutable_version {
                            values.insert(key, Out::UnchangedEscaped);
                        } else {
                            super::super::env::own_extension_version(rt, self, o)?;
                            values.insert(key, Out::UnchangedUnstable);
                        }
                        continue;
                    }
                    Shape::Plain => unreachable!("an atomic object has no changed children"),
                };
                let rc = o.ref_count();
                let out = output.borrow();
                if stable && o.same(out) && rc == 0 {
                    self.persistent.insert(key);
                } else if stable && PUBLISH && compound {
                    let shared = if o.same(out) { rc > 2 || rc < 0 } else { rc > 1 || rc < 0 };
                    if o.same(root) || shared {
                        self.published.retain(out);
                    }
                } else if stable {
                    self.stable.insert(key, (o.to_owned(), output.clone()));
                } else if escaped_safe && PUBLISH && compound && out.ref_count() != 0 {
                    let shared = if o.same(out) { rc > 2 || rc < 0 } else { rc > 1 || rc < 0 };
                    if o.same(root) || shared {
                        self.escaped.insert(Root::of(out));
                    }
                }
                values.insert(key, if stable {
                    Out::DoneStable(output)
                } else if escaped_safe {
                    Out::DoneEscaped(output)
                } else {
                    Out::DoneUnstable(output)
                });
            }
            let out = match values.get(&root.addr()) {
                Some(Out::DoneStable(v)) => (v.clone(), true, true),
                Some(Out::DoneEscaped(v)) => (v.clone(), false, true),
                Some(Out::DoneUnstable(v)) => (v.clone(), false, false),
                Some(Out::UnchangedEscaped) => (root.to_owned(), false, true),
                Some(Out::UnchangedUnstable) => (root.to_owned(), false, false),
                Some(Out::Shell(shell)) => (shell.object(), false, false),
                _ => (root.to_owned(), true, true),
            };
            Ok(out)
        })();
        drop(values);
        result
    }
}

#[cfg(test)]
mod tests {
    use crate::elab::lean_meta::lend::Lend as _;
    use super::*;

    #[test]
    fn publication_indexes_roots_and_shared_subtrees() {
        let mut published = Published::default();
        let mut images = super::super::ImageRanges::default();
        let mut persistent = super::super::persistent::Persistent::default();
        let unique = Obj::ctor(0, [Obj::scalar(0)], 0);
        let unique_id = unique.borrow().id();
        let shared = Obj::ctor(0, [unique], 0);
        let root = Obj::ctor(0, [shared.clone()], 0);

        assert!(published.immutable::<false>(root.borrow(), Ref::scalar(0), &mut images, &mut persistent));
        assert!(published.nodes.contains(&root.borrow().id()));
        assert!(published.nodes.contains(&shared.borrow().id()));
        assert!(!published.nodes.contains(&unique_id));
        assert_eq!(shared.borrow().field(0).ref_count(), 1);

        let with_cell = Obj::ctor(0, [Obj::new_cell(Obj::scalar(7))], 0);
        with_cell.mark_persistent();
        assert!(published.immutable::<false>(with_cell.borrow(), Ref::scalar(0), &mut images, &mut persistent));
        assert!(persistent.contains(with_cell.borrow().addr()));

        let sibling = Obj::ctor(0, [Obj::scalar(0)], 0);
        sibling.mark_mt();
        let sibling_id = sibling.borrow().id();
        let mutable = Obj::ctor(0, [Obj::new_cell(Obj::scalar(0)), sibling], 0);
        assert!(!published.immutable::<false>(mutable.borrow(), Ref::scalar(0), &mut images, &mut persistent));
        assert!(!published.nodes.contains(&mutable.borrow().id()));
        assert!(published.nodes.contains(&sibling_id));
        drop((mutable, root, shared));
        published.collect(&mut persistent);
        assert!(published.nodes.is_empty());
    }

    #[test]
    fn publication_skips_and_collects_thread_shared_certified_subtrees() {
        let mut published = Published::default();
        let mut images = super::super::ImageRanges::default();
        let mut persistent = super::super::persistent::Persistent::default();
        let sub = Obj::ctor(0, [Obj::scalar(0)], 0);
        let first = Obj::ctor(0, [sub.clone()], 0);
        first.mark_mt();
        assert!(sub.borrow().ref_count() < 0);
        assert!(published.immutable::<false>(first.borrow(), Ref::scalar(0), &mut images, &mut persistent));
        assert!(published.nodes.contains(&sub.borrow().id()));
        drop(sub);
        // A later root sharing a certified subtree does not walk it again: this one holds a declaration's handle,
        // which would make the root mutable were it walked.
        let handle = lean_rt::obj::ExternalEntry::new(K_EXPR, LOCAL, 0);
        let indexed = Obj::ctor(0, [handle.object().to_owned()], 0);
        indexed.mark_mt();
        published.nodes.insert(Root::of(indexed.borrow()));
        let second = Obj::ctor(0, [indexed], 0);
        second.mark_mt();
        assert!(published.immutable::<false>(second.borrow(), Ref::scalar(0), &mut images, &mut persistent));
        // Once only the index holds them, they are released.
        drop((first, second));
        published.collect(&mut persistent);
        assert!(published.nodes.is_empty());
    }

    #[test]
    fn immutable_delta_skips_prepended_list_tail_pop_and_rotations() {
        let mut published = Published::default();
        let mut images = super::super::ImageRanges::default();
        let mut persistent = super::super::persistent::Persistent::default();
        // Build a large-ish subtree whose internal unique node is unindexed.
        let deep = Obj::ctor(0, [Obj::string("deep")], 0);
        let deep_id = deep.borrow().id();
        let entry0 = Obj::ctor(0, [deep, Obj::scalar(1)], 0);
        let stack0 = Obj::ctor(1, [entry0, Obj::scalar(0)], 0);
        assert!(published.immutable::<false>(stack0.borrow(), Ref::scalar(0), &mut images, &mut persistent));
        assert!(!published.nodes.contains(&deep_id));

        // Prepend (`pushScope`): `stack1 = cons(entry1, stack0)` where `entry1` reuses `entry0.field(0)`.
        let entry1 = Obj::ctor(0, [stack0.borrow().field(0).field(0).to_owned(), Obj::scalar(2)], 0);
        let stack1 = Obj::ctor(1, [entry1, stack0.clone()], 0);
        assert!(published.immutable::<true>(stack1.borrow(), stack0.borrow(), &mut images, &mut persistent));
        assert!(published.nodes.contains(&stack1.borrow().id()));
        // `deep` was skipped via `field.same(prior)` and `field.same(old)`, never walked/indexed.
        assert!(!published.nodes.contains(&deep_id));

        // Pop (`popScope`): `stack2 = stack1.field(1)` (= `stack0`).
        let outer1 = Obj::ctor(0, [stack1.clone(), Obj::scalar(0)], 0);
        assert!(published.immutable::<true>(outer1.borrow(), stack1.borrow(), &mut images, &mut persistent));
        let outer2 = Obj::ctor(0, [stack0.clone(), Obj::scalar(0)], 0);
        assert!(published.immutable::<true>(outer2.borrow(), outer1.borrow(), &mut images, &mut persistent));

        // Impure epoch bumps on cell allocation and stays steady across pure ctors.
        let e0 = lean_rt::obj::impure_epoch();
        let _pure = Obj::ctor(0, [Obj::string("pure")], 0);
        assert_eq!(lean_rt::obj::impure_epoch(), e0);
        let _cell = Obj::new_cell(Obj::scalar(0));
        assert_ne!(lean_rt::obj::impure_epoch(), e0);
    }

    #[test]
    fn publication_reuses_unindexed_children_of_its_predecessor() {
        let mut published = Published::default();
        let mut images = super::super::ImageRanges::default();
        let mut persistent = super::super::persistent::Persistent::default();
        let child = Obj::ctor(0, [Obj::scalar(0)], 0);
        let child_id = child.borrow().id();
        let prior = Obj::ctor(0, [child, Obj::scalar(0)], 0);
        assert!(published.immutable::<false>(prior.borrow(), Ref::scalar(0), &mut images, &mut persistent));
        let next = Obj::ctor(0, [prior.borrow().field(0).to_owned(), Obj::scalar(1)], 0);
        assert!(published.immutable::<true>(next.borrow(), prior.borrow(), &mut images, &mut persistent));
        assert!(!published.nodes.contains(&child_id));
        assert!(published.nodes.contains(&next.borrow().id()));
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn unchanged_unstable_compound_reuses_its_pointer_and_revisits_its_cell() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            super::super::super::set_imports(&["Lean".into()]);
            let mut layer = super::super::super::Meta::<Native>::load().expect("meta image");
            let mut elab = crate::elab::Elab::new(Native::new(crate::env::Store::empty(), crate::env::Env::new(Vec::new()), crate::info::Info::default()));
            layer.rt.with_test_elab(&mut elab, |rt| {
                let mut objects = Objects::default();
                let cell = Obj::new_cell(Obj::scalar(0));
                let graph = Obj::ctor(0, [cell.clone()], 0);
                let first = objects.copy(rt, graph.borrow()).unwrap();
                let second = objects.copy(rt, first.borrow()).unwrap();
                assert!(first.borrow().same(graph.borrow()) && second.borrow().same(graph.borrow()));

                let term = rt.elab().m.st().nat_lit(19);
                cell.borrow().set_cell(expr(&mut rt.host, term));
                let third = objects.copy(rt, graph.borrow()).unwrap();
                assert!(third.borrow().same(graph.borrow()));
                assert_eq!(cell.borrow().cell_context(), ESCAPED_CONTEXT);
                let value = cell.borrow().cell_contents().unwrap().0.unwrap();
                assert_eq!(kind_of(value.borrow()).map(|(k, _)| k), Some(K_EXPR));
                drop((value, third, second, first, graph, cell));
            });
        }).unwrap().join().unwrap();
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn mutable_stack_delta_visits_new_cells_without_rewalking_the_tail() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            super::super::super::set_imports(&["Lean".into()]);
            let mut layer = super::super::super::Meta::<Native>::load().expect("meta image");
            let mut elab = crate::elab::Elab::new(Native::new(crate::env::Store::empty(), crate::env::Env::new(Vec::new()), crate::info::Info::default()));
            layer.rt.with_test_elab(&mut elab, |rt| {
                let mut objects = Objects::default();
                let child = Obj::ctor(0, [Obj::string("payload")], 0);
                let layer = Obj::ctor(0, [Obj::new_cell(Obj::scalar(0)), child], 0);
                let tail = Obj::ctor(1, [layer, Obj::scalar(0)], 0);
                let (old, stable) = objects.copy_delta(rt, tail.borrow(), Ref::scalar(0)).unwrap();
                assert!(!stable);
                // Only now give the payload a second owner. A fresh walk would index it.
                let payload = old.borrow().field(0).field(1).to_owned();
                assert!(!objects.published.contains(payload.borrow()));
                let fresh = Obj::new_cell(Obj::scalar(1));
                let pushed = Obj::ctor(1, [fresh.clone(), old.clone()], 0);
                let (next, stable) = objects.copy_delta(rt, pushed.borrow(), old.borrow()).unwrap();
                assert!(!stable && next.borrow().same(pushed.borrow()));
                assert_eq!(fresh.borrow().cell_context(), ESCAPED_CONTEXT);
                assert!(!objects.published.contains(payload.borrow()));
                let (popped, stable) = objects.copy_delta(rt, old.borrow(), next.borrow()).unwrap();
                assert!(!stable && popped.borrow().same(old.borrow()));
                assert!(!objects.published.contains(payload.borrow()));
                assert!(!objects.published.contains(old.borrow()));
            });
        }).unwrap().join().unwrap();
    }

    #[test]
    fn dropping_conversion_memos_preserves_live_values_and_extension_traversals() {
        let input = Obj::string("input");
        let output = Obj::string("output");
        let mut objects = Objects::default();
        objects.stable.insert(input.borrow().addr(), (input.clone(), output.clone()));
        objects.versions.insert(7);
        objects.clear_memo();
        assert_eq!(input.borrow().ref_count(), 1);
        assert_eq!(output.borrow().ref_count(), 1);
        assert_eq!(output.borrow().str(), "output");
        assert!(objects.versions.contains(&7));
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn lasting_roots_reuse_immutable_graphs_and_revisit_mutable_cells() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            super::super::super::set_imports(&["Lean".into()]);
            let mut layer = super::super::super::Meta::<Native>::load().expect("meta image");
            let mut elab = crate::elab::Elab::new(Native::new(crate::env::Store::empty(), crate::env::Env::new(Vec::new()), crate::info::Info::default()));
            layer.rt.with_test_elab(&mut elab, |rt| {
                let mut objects = Objects::default();
                let term = rt.elab().m.st().nat_lit(19);
                let local = expr(&mut rt.host, term);
                let saved = objects.copy(rt, local.borrow()).unwrap();
                let (_, id) = handle_id(saved.borrow()).unwrap();
                objects.end_declaration();
                rt.host.hs.end_declaration();
                drop(local);
                rt.host.hs.collect_lasting();
                assert_eq!(to_expr(&mut rt.host, saved.borrow()).unwrap(), Expr(id));
                drop(saved);
                rt.host.hs.collect_lasting();
                assert!(!rt.host.hs.lasting.contains_key(&id));

                let immutable = Obj::ctor(0, [Obj::string("immutable imported state")], 0);
                let converted = objects.copy(rt, immutable.borrow()).unwrap();
                assert!(converted.borrow().same(immutable.borrow()));
                converted.mark_persistent();
                objects.end_declaration();
                assert!(objects.persistent.contains(converted.borrow().addr()));
                assert!(objects.copy(rt, immutable.borrow()).unwrap().borrow().same(immutable.borrow()));
                assert!(objects.stable.is_empty());

                let imported = Obj::ctor(0, [Obj::string("persistent immutable state")], 0);
                imported.mark_persistent();
                assert!(objects.copy(rt, imported.borrow()).unwrap().borrow().same(imported.borrow()));
                assert!(objects.persistent.contains(imported.borrow().addr()));
                assert!(objects.stable.is_empty());

                let zero = level(&mut rt.host, crate::level::LevelStore::ZERO).erase();
                let owned_zero = objects.copy(rt, zero.borrow()).unwrap();
                objects.end_declaration();
                drop((owned_zero, zero));

                let cell = Obj::new_cell(Obj::scalar(0));
                let graph = Obj::ctor(0, [immutable.clone(), cell.clone()], 0);
                // A graph with a mutable cell is not certified: a later copy revisits the cell.
                let first = objects.copy(rt, graph.borrow()).unwrap();
                objects.end_declaration();
                assert!(!objects.persistent.contains(first.borrow().addr()));
                let ty = rt.elab().m.st().prop();
                let term = rt.elab().m.new_mvar(ty, crate::meta::MKind::Natural);
                // Replacing the ref's contents releases the original record. Projecting the application
                // then allocates its metavariable handle in the same size class as that record.
                let record = Obj::ctor(0, [Obj::new_cell(Obj::scalar(0)), Obj::scalar(0), Obj::scalar(0), Obj::scalar(0),
                    Obj::scalar(0), Obj::scalar(0), Obj::scalar(0)], 0);
                let argument = rt.elab().m.st().persist(ty).unwrap();
                let app = rt.elab().m.st().app(term, argument);
                let roots = Obj::ctor(0, [Obj::new_cell(record), expr(&mut rt.host, app)], 0);
                let saved = objects.copy(rt, roots.borrow()).unwrap();
                let saved_app = saved.borrow().field(1);
                assert_eq!(saved_app.field(0).tag(), tags::MVAR as u8);
                assert_eq!(to_expr(&mut rt.host, saved_app).unwrap(), app);
                drop((saved, roots));

                cell.borrow().set_cell(expr(&mut rt.host, term));
                let second = objects.copy(rt, first.borrow()).unwrap();
                assert_eq!(cell.borrow().cell_context(), ESCAPED_CONTEXT);
                let value = second.borrow().field(1).cell_contents().unwrap().0.unwrap();
                assert_eq!(value.borrow().tag(), tags::MVAR as u8);

                let recursive_cell = Obj::new_cell(Obj::scalar(0));
                let recursive = Obj::ctor(0, [recursive_cell.clone(), expr(&mut rt.host, term)], 0);
                recursive_cell.borrow().set_cell(recursive.clone());
                let copied = objects.copy(rt, recursive.borrow()).unwrap();
                assert!(!copied.borrow().same(recursive.borrow()));
                assert!(recursive_cell.borrow().cell_contents().unwrap().0.unwrap().borrow().same(copied.borrow()));
                assert!(copied.borrow().field(0).same(recursive_cell.borrow()));
                assert_eq!(copied.borrow().field(1).tag(), tags::MVAR as u8);
                recursive_cell.borrow().set_cell(Obj::scalar(0));
                drop((copied, recursive, recursive_cell));
                objects.end_declaration();
                rt.host.hs.end_declaration();
                assert_eq!(value.borrow().tag(), tags::MVAR as u8);
                drop((value, second, graph, first, cell, immutable));
            });
        }).unwrap().join().unwrap();
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn escaped_thunk_certified_without_weakening_immutability_and_skips_5_field_rotations() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            super::super::super::set_imports(&["Lean".into()]);
            let mut layer = super::super::super::Meta::<Native>::load().expect("meta image");
            let mut elab = crate::elab::Elab::new(Native::new(crate::env::Store::empty(), crate::env::Env::new(Vec::new()), crate::info::Info::default()));
            layer.rt.with_test_elab(&mut elab, |rt| {
                let mut objects = Objects::default();
                let thunk_fn = Obj::ctor(0, [Obj::string("closure-payload")], 0);
                let thunk = Obj::new_thunk_in(thunk_fn, 7);
                let sub = Obj::ctor(0, [thunk.clone()], 0);
                // 5-field `TreeImpl.inner(size, k, v, l, r)` shape.
                let tree0 = Obj::ctor(0, [Obj::scalar(1), Obj::string("k0"), sub.clone(), Obj::scalar(1), Obj::scalar(1)], 0);
                let (pub0, stable0, escaped0) = objects.copy_import_checked_escaped(rt, tree0.borrow(), Ref::scalar(0)).unwrap();
                assert!(!stable0 && escaped0 && pub0.borrow().same(tree0.borrow()));
                assert_eq!(thunk.borrow().cell_context(), ESCAPED_CONTEXT);
                assert!(objects.escaped.contains(&pub0.borrow().id()));
                // Strict purity (`published` / `is_immutable_graph`) must still reject thunks.
                assert!(!objects.published.contains(pub0.borrow()));
                assert!(!objects.is_immutable_graph(pub0.borrow(), &mut rt.host.hs, &rt.host.im));

                // Rotate `sub` into another slot of a 5-field node over `pub0` as predecessor.
                let tree1 = Obj::ctor(0, [Obj::scalar(2), Obj::string("k1"), Obj::string("v1"), sub.clone(), pub0.clone()], 0);
                let (pub1, stable1, escaped1) = objects.copy_import_checked_escaped(rt, tree1.borrow(), pub0.borrow()).unwrap();
                assert!(!stable1 && escaped1 && pub1.borrow().same(tree1.borrow()));
                assert!(objects.escaped.contains(&pub1.borrow().id()));

                // A write through an unrelated cell preserves `escaped`; writing an incomplete task
                // through a tracked cell reachable from `escaped` clears it.
                let rf = Obj::new_cell(Obj::scalar(0));
                let other_rf = Obj::new_cell(Obj::scalar(0));
                let with_ref = Obj::ctor(0, [rf.clone()], 0);
                let (_, stable_r, escaped_r) = objects.copy_import_checked_escaped(rt, with_ref.borrow(), Ref::scalar(0)).unwrap();
                assert!(!stable_r && escaped_r);
                assert!(!objects.published.contains(with_ref.borrow()));
                assert!(objects.escaped.contains(&with_ref.borrow().id()));
                assert!(objects.escaped_cells.contains(&rf.borrow().addr()));
                let pending_task = Obj::pending_task(Obj::scalar(0), rt.tasks.owner_id());
                let _ = objects.copy_cell(rt, other_rf.borrow().addr(), pending_task.borrow(), 0).unwrap();
                assert!(objects.escaped.contains(&with_ref.borrow().id()));
                let _ = objects.copy_cell(rt, rf.borrow().addr(), pending_task.borrow(), 0).unwrap();
                assert!(objects.escaped.is_empty());
                assert!(objects.escaped_cells.is_empty());

                objects.end_module();
                assert!(objects.escaped.is_empty());
            });
        }).unwrap().join().unwrap();
    }
}
