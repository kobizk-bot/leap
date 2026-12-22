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

/// Classification of an escaped publication result (outside strict `published` immutability).
#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub(in crate::elab::lean_meta) enum EscapedKind {
    None,
    /// Reaches only escaped `Thunk`s, immutable extension versions, and certified `Task`s (no `ST.Ref`s).
    ThunksOnly,
    /// Also reaches escaped `ST.Ref` cells (such as `Environment`'s `RealizationContext` ref).
    WithRefs,
}

impl EscapedKind {
    #[inline(always)]
    pub(in crate::elab::lean_meta) fn is_escaped(self) -> bool {
        self != Self::None
    }
}

#[derive(Default)]
pub(crate) struct Objects {
    /// Converted inputs by address: the input and the converted result, one reference owned each.
    stable: FxHashMap<usize, (Obj, Obj)>,
    /// Converted immutable graphs made persistent by their owners; their addresses cannot be recycled.
    persistent: super::persistent::Persistent,
    published: Published,
    /// Module-scoped roots whose only non-pure descendants are already-escaped `Thunk`s (tracked in
    /// `escaped_cells`), completed converted `Task`s, and immutable (`0` / `FROZEN`) extension versions —
    /// with ZERO `ST.Ref` cells. Skipped by `copy_graph` without weakening `published`'s strict
    /// immutability invariant (`is_immutable_graph`, `check_global_constant`, `handoff_pure`) and never
    /// invalidated by writes to mutable `ST.Ref`s (such as `RealizationContext` or `Core.State`).
    escaped: FxHashSet<Root>,
    /// Escaped `Thunk` addresses reachable from roots in `escaped`. Writing a non-thunk-escaped-safe
    /// value through one of these thunks invalidates `escaped` (and `escaped_with_refs`).
    escaped_cells: FxHashSet<usize>,
    escaped_live_after_sweep: usize,
    /// Module-scoped roots that also reach escaped `ST.Ref` cells (such as `parserExtension`'s lazy
    /// thunks capturing `env_root -> RealizationContext.ref_`). Invalidated independently of `escaped`
    /// when a tracked `ST.Ref` receives a non-escaped-safe write.
    escaped_with_refs: FxHashSet<Root>,
    /// Escaped `ST.Ref` (and ref-reaching `Thunk`) addresses reachable from roots in `escaped_with_refs`.
    escaped_ref_cells: FxHashSet<usize>,
    escaped_with_refs_live_after_sweep: usize,
    /// Reusable `values` table for `copy_graph` to avoid per-call hash map allocation.
    scratch_values: FxHashMap<usize, Out>,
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
    /// Negative results are valid only during this immutable walk. Captured
    /// environments share earlier context maps, including their mutable memo cells.
    unstable: FxHashSet<usize>,
    declarations: Option<std::rc::Rc<Frontier>>,
    open: Vec<bool>,
}

/// The immutable edges of a saved declaration map lead to a small set of
/// mutable objects. Retain the root to prevent exclusive updates. Edges
/// *out* of a cell, promise or unfinished task must be read on every visit.
struct Frontier {
    root: Root,
    mutable: std::cell::OnceCell<Option<Vec<Root>>>,
}

impl Frontier {
    /// A captured error may be discarded without forcing its message.
    /// Index the map only when a consumer actually reaches it.
    fn edges(&self, objects: &Objects, images: &mut super::ImageRanges) -> Option<&[Root]> {
        self.mutable.get_or_init(|| self.scan(objects, images)).as_deref()
    }

    fn scan(&self, objects: &Objects, images: &mut super::ImageRanges) -> Option<Vec<Root>> {
        use lean_rt::obj::GraphNode::*;
        let results = lean_rt::obj::Holder::default();
        let mut todo = vec![self.root.ref_handle()];
        let mut seen = FxHashSet::default();
        let mut mutable = Vec::new();
        while let Some(o) = todo.pop() {
            if o.is_scalar() || !seen.insert(o.id()) { continue; }
            if o.ref_count() == 0 && (images.contains(o.addr()) || objects.persistent.contains(o.addr())) { continue; }
            if objects.published.contains(o) { continue; }
            match o.graph_node() {
                Compound(children) => todo.extend(children.iter().rev().copied()),
                Leaf => {}
                External if local_handle(o) => return None,
                External if !extensions(o) || super::super::env::published_extension(o) => {}
                Ref | Thunk if o.is_shared_cell() => {}
                Task => {
                    let state = o.task_state();
                    if !state.converted {
                        mutable.push(Root::of(o));
                    } else if !state.stable {
                        // Only the conversion can replace a task's result.
                        todo.push(results.keep(o.task_result_owned().expect("converted task")));
                    }
                }
                External | Promise | Ref | Thunk => mutable.push(Root::of(o)),
            }
        }
        Some(mutable)
    }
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
        std::mem::forget(std::mem::take(&mut self.path));
        std::mem::forget(std::mem::take(&mut self.unstable));
        std::mem::forget(std::mem::take(&mut self.open));
    }

    fn shrink_scratch(&mut self) {
        self.path.shrink();
        if self.unstable.capacity() > 256 { self.unstable = FxHashSet::default(); }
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
        self.unstable.clear();
        if let Some(frontier) = &self.declarations { self.unstable.insert(frontier.root.addr()); }
        if DELTA {
            self.immutable_delta(root, previous, images, persistent)
        } else {
            self.immutable_fresh(root, images, persistent)
        }
    }

    #[inline(always)]
    fn child_needs_visit(&self, field: Ref<'_>, images: &mut super::ImageRanges, persistent: &mut super::persistent::Persistent) -> bool {
        if field.is_scalar() || images.in_startup_pack(field.addr()) { return false; }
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
        if frc.unsigned_abs() != 1 {
            if frc == 0 {
                let fa = field.addr();
                if images.contains(fa) || persistent.contains(fa) { return false; }
            }
            if self.contains_id(field.id()) { return false; }
        }
        true
    }

    /// True when a non-root compound's fields form a linear chain of at most 4 small (`<= 2`-field)
    /// pure constructors terminating at scalars, startup pack objects, leaves, or empty compounds (e.g. `IR.Arg.var`,
    /// `Name.str`, `Name.num`, `LCNF.Arg.fvar`). Such nodes are acyclic and immutable and cheaper to
    /// re-check in place than to probe, pin, and sweep in `Published::nodes`.
    #[inline]
    fn is_shallow_pure(mut fields: &[Ref<'_>], images: &super::ImageRanges) -> bool {
        for _ in 0..4 {
            if fields.len() > 2 { return false; }
            let mut next: Option<&[Ref<'_>]> = None;
            for &f in fields {
                if f.is_scalar() || images.in_startup_pack(f.addr()) { continue; }
                match f.graph_node() {
                    lean_rt::obj::GraphNode::Leaf => {}
                    lean_rt::obj::GraphNode::Compound(fs) => {
                        if fs.is_empty() { continue; }
                        if next.is_some() { return false; }
                        next = Some(fs);
                    }
                    _ => return false,
                }
            }
            let Some(fs) = next else { return true; };
            fields = fs;
        }
        false
    }

    fn immutable_fresh(&mut self, root: Ref<'_>, images: &mut super::ImageRanges, persistent: &mut super::persistent::Persistent) -> bool {
        if root.is_scalar() || images.contains(root.addr()) { return true; }
        self.path.clear();
        self.immutable_fresh_rec(root, true, 0, images, persistent).unwrap_or(false)
    }

    /// Returns `Some(true)` if immutable, `Some(false)` if mutable content was found, `None` if a cycle aborted the walk.
    /// Callers must filter out scalars and mapped image objects before calling.
    fn immutable_fresh_rec(
        &mut self,
        mut o: Ref<'_>,
        is_root: bool,
        depth: u32,
        images: &mut super::ImageRanges,
        persistent: &mut super::persistent::Persistent,
    ) -> Option<bool> {
        let mut tail_ok = true;
        loop {
            if o.is_scalar() || images.in_startup_pack(o.addr()) { return Some(tail_ok); }
            let fields = match o.graph_node() {
                lean_rt::obj::GraphNode::Compound(fields) => {
                    if fields.is_empty() { return Some(tail_ok); }
                    fields
                }
                lean_rt::obj::GraphNode::Leaf => return Some(tail_ok),
                lean_rt::obj::GraphNode::Ref | lean_rt::obj::GraphNode::Thunk => {
                    return Some(tail_ok && o.ref_count() <= 0);
                }
                lean_rt::obj::GraphNode::Promise => return Some(false),
                lean_rt::obj::GraphNode::Task => {
                    let state = o.task_state();
                    return Some(tail_ok && state.completed && state.converted && state.stable);
                }
                lean_rt::obj::GraphNode::External => {
                    return Some(tail_ok && !(extensions(o) || local_handle(o)));
                }
            };
            let rc = o.ref_count();
            if rc.unsigned_abs() != 1 {
                let addr = o.addr();
                if rc == 0 {
                    if images.contains(addr) || persistent.contains(addr) { return Some(tail_ok); }
                } else {
                    if !is_root && fields.len() <= 2 && Self::is_shallow_pure(fields, images) { return Some(tail_ok); }
                    if self.contains_id(o.id()) { return Some(tail_ok); }
                }
                if self.unstable.contains(&addr) { return Some(false); }
            }
            if depth >= 1024 {
                // `depth` does not change in the tail loop, so this only fires on entry before `tail_ok` can clear.
                debug_assert!(tail_ok);
                // Preserve any active ancestor path while completing this deep subtree iteratively.
                return Some(self.immutable_fresh_iter(o, is_root, images, persistent));
            }
            if !is_root && rc.unsigned_abs() == 1 {
                // Sole owner (`rc == 1` or atomic `-1`, not root): cannot close a cycle without passing through an
                // `rc.unsigned_abs() != 1` node, so tail-loop on the last field without stack growth.
                let Some((&last, init)) = fields.split_last() else {
                    return Some(tail_ok);
                };
                for &field in init {
                    if field.is_scalar() { continue; }
                    tail_ok &= self.immutable_fresh_rec(field, false, depth + 1, images, persistent)?;
                }
                o = last;
                continue;
            }
            let addr = o.addr();
            if !self.path.push(addr) {
                return None;
            }
            let mut all_ok = true;
            for &field in fields {
                if field.is_scalar() || images.contains(field.addr()) { continue; }
                match self.immutable_fresh_rec(field, false, depth + 1, images, persistent) {
                    Some(true) => {}
                    Some(false) => all_ok = false,
                    None => {
                        self.path.pop(addr);
                        return None;
                    }
                }
            }
            self.path.pop(addr);
            if all_ok {
                if rc == 0 {
                    persistent.insert(addr);
                } else {
                    self.nodes.insert(Root::of(o));
                }
            } else if rc.unsigned_abs() != 1 {
                self.unstable.insert(addr);
            }
            return Some(tail_ok && all_ok);
        }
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
                } else {
                    if !closing.is_sole_reference() { self.unstable.insert(closing.addr()); }
                    if let Some(top) = self.open.last_mut() { *top = false; } else { root_ok = false; }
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
            if rc.unsigned_abs() != 1 {
                if rc == 0 {
                    if images.contains(addr) || persistent.contains(addr) { continue; }
                } else {
                    if !o.same(root) && fields.len() <= 2 && Self::is_shallow_pure(fields, images) { continue; }
                    if self.contains_id(o.id()) { continue; }
                }
                if self.unstable.contains(&addr) {
                    if let Some(top) = self.open.last_mut() { *top = false; } else { root_ok = false; }
                    continue;
                }
            }
            let track = o.same(root) || rc.unsigned_abs() != 1;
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

    #[inline(always)]
    fn delta_next_prior<'a>(
        fields: &[Ref<'a>],
        prior: Ref<'a>,
        prior_fields: &[Ref<'a>],
        same_tag: bool,
        old: Ref<'a>,
    ) -> Ref<'a> {
        if fields.len() == 1 && prior_fields.len() > 1 && prior_fields.len() <= 5 {
            prior
        } else if !same_tag && fields.len() <= 32 && prior_fields.len() <= 5 && fields.len() > prior_fields.len() {
            prior
        } else if !old.is_scalar() {
            old
        } else if same_tag {
            prior
        } else {
            Ref::scalar(0)
        }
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
        if o.same(prior) || o.is_scalar() || images.in_startup_pack(o.addr()) || images.contains(o.addr()) { return Some(true); }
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
        if rc.unsigned_abs() != 1 {
            if rc == 0 {
                if images.contains(addr) || persistent.contains(addr) { return Some(true); }
            } else {
                if !is_root && fields.len() <= 2 && Self::is_shallow_pure(fields, images) { return Some(true); }
                if self.contains_id(o.id()) { return Some(true); }
            }
            if self.unstable.contains(&addr) { return Some(false); }
        }
        let prior_fields = prior.children_slice();
        if !is_root && prior_fields.len() <= 5 && prior_fields.iter().any(|&pf| o.same(pf)) {
            return Some(true);
        }
        if depth >= 1024 {
            return Some(self.immutable_delta_iter(o, prior, is_root, images, persistent));
        }
        let track = is_root || rc.unsigned_abs() != 1;
        let mut pushed = false;
        let same_tag = o.tag() == prior.tag();
        let mut all_ok = true;
        for (index, &field) in fields.iter().enumerate() {
            if field.is_scalar() || field.same(prior) || images.contains(field.addr()) { continue; }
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
            } else if rc.unsigned_abs() != 1 {
                self.unstable.insert(addr);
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
                } else {
                    if !closing.is_sole_reference() { self.unstable.insert(closing.addr()); }
                    if let Some(top) = self.open.last_mut() { *top = false; } else { root_ok = false; }
                }
                continue;
            }
            let addr = o.addr();
            let rc = o.ref_count();
            if rc == 0 && persistent.contains(addr) { continue; }
            if rc.unsigned_abs() != 1 && self.contains_id(o.id()) { continue; }
            if rc.unsigned_abs() != 1 && self.unstable.contains(&addr) {
                if let Some(top) = self.open.last_mut() { *top = false; } else { root_ok = false; }
                continue;
            }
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
            if !o.same(root) && rc != 1 && rc != 0 && fields.len() <= 2 && Self::is_shallow_pure(fields, images) { continue; }
            if prior.is_scalar() {
                let track = o.same(root) || rc.unsigned_abs() != 1;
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
            let track = o.same(root) || rc.unsigned_abs() != 1;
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
        self.release(dead);
        self.live_after_sweep = self.nodes.len();
    }

    /// Dropping an indexed root can leave its children with no other owner.
    fn release(&mut self, mut dead: Vec<ObjId>) {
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
    had_escaped_ref_child: bool,
}

#[derive(Copy, Clone, Debug, Eq, PartialEq)]
enum DeltaClass {
    Pure,
    EscapedThunk,
    EscapedRef,
}

impl DeltaClass {
    #[inline(always)]
    fn merge(self, other: Self) -> Self {
        match (self, other) {
            (Self::EscapedRef, _) | (_, Self::EscapedRef) => Self::EscapedRef,
            (Self::EscapedThunk, _) | (_, Self::EscapedThunk) => Self::EscapedThunk,
            (Self::Pure, Self::Pure) => Self::Pure,
        }
    }
}

/// An object's conversion: in progress, in progress with the shell a cycle refers to, or done (stable, escaped, or unstable).
enum Out {
    Pending,
    Shell(lean_rt::obj::Shell),
    DoneStable(Obj),
    DoneEscaped(Obj),
    DoneEscapedRef(Obj),
    DoneUnstable(Obj),
    /// The object keeps its identity unchanged and only reaches already-escaped thunks / immutable extension versions.
    UnchangedEscaped,
    /// The object keeps its identity unchanged and also reaches escaped `ST.Ref`s.
    UnchangedEscapedRef,
    /// The object keeps its identity unchanged, but reaches a pending task, promise, or uncertified prior subtree.
    UnchangedUnstable,
}

const _: () = assert!(std::mem::size_of::<Out>() == 16);

pub(crate) fn verify_pure_publish() -> bool {
    static VERIFY: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *VERIFY.get_or_init(|| std::env::var_os("LEAP_VERIFY_PURE_PUBLISH").is_some())
}

#[inline(always)]
fn out_obj(o: Ref<'_>, values: &FxHashMap<usize, Out>) -> Obj {
    if o.is_scalar() { return o.to_owned(); }
    match values.get(&o.addr()) {
        Some(Out::DoneStable(v) | Out::DoneEscaped(v) | Out::DoneEscapedRef(v) | Out::DoneUnstable(v)) => v.clone(),
        Some(Out::Shell(shell)) => shell.object(),
        _ => o.to_owned(),
    }
}

impl Objects {
    /// An object can be indexed both for its immutable edges and for its
    /// interpretation by the host. Neither index is a user. Drop the
    /// host's entry first, then retire our certificate and its children.
    pub(crate) fn sweep_with(&mut self, sweep: impl FnOnce(&mut dyn FnMut(Ref<'_>) -> bool)) {
        let mut dead = Vec::new();
        sweep(&mut |o| match o.ref_count().unsigned_abs() {
            1 => true,
            2 if self.published.nodes.contains(&o.id()) => {
                dead.push(o.id());
                true
            }
            _ => false,
        });
        self.published.release(dead);
    }

    fn clear_memo(&mut self) {
        for (_, (_, output)) in self.stable.drain() {
            let output = output.borrow();
            if !output.is_scalar() && output.ref_count() == 0 {
                self.persistent.insert(output.addr());
            }
        }
    }

    pub(crate) fn layer_for_lane(&mut self) {
        self.persistent.layer_for_lane();
        self.published.layer_for_lane();
        std::mem::forget(std::mem::take(&mut self.scratch_values));
    }

    pub(crate) fn end_declaration(&mut self) {
        self.published.declarations = None;
        self.owned_states.clear();
        self.owned_versions.clear();
        self.clear_memo();
        if self.published.nodes.len() >= self.published.live_after_sweep.saturating_mul(2).max(4096) {
            self.handoff_pure.retain(|o| {
                let rc = o.ref_handle().ref_count();
                rc == 0 || !matches!(rc, 2 | -2)
            });
        }
        Self::collect_root_set_grown(&mut self.escaped_with_refs, &mut self.escaped_with_refs_live_after_sweep);
        Self::collect_root_set_grown(&mut self.escaped, &mut self.escaped_live_after_sweep);
        self.published.collect_grown(&mut self.persistent);
        self.published.shrink_scratch();
        crate::shared::clear_map(&mut self.stable);
        if self.scratch_values.capacity() > 4096 {
            self.scratch_values = FxHashMap::default();
        }
    }

    fn collect_root_set_grown(set: &mut FxHashSet<Root>, live_after_sweep: &mut usize) {
        if set.len() < live_after_sweep.saturating_mul(2).max(4096) {
            return;
        }
        let mut dead: Vec<ObjId> = Vec::new();
        set.retain(|node| {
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
            if let Some(root) = set.take(&id) {
                children.clear();
                children.extend(
                    root.ref_handle().children_slice().iter()
                        .filter(|c| !c.is_scalar())
                        .map(|c| c.id())
                        .filter(|cid| set.contains(cid)),
                );
                drop(root);
                dead.extend(children.iter().copied().filter(|cid| set.get(cid).is_some_and(|n| n.ref_handle().is_sole_reference())));
            }
        }
        *live_after_sweep = set.len();
    }

    /// After a module, whose extension states the next one no longer reads: release what only the index keeps.
    pub(crate) fn end_module(&mut self) {
        self.end_declaration();
        self.handoff_pure.clear();
        self.escaped.clear();
        self.escaped_cells.clear();
        self.escaped_live_after_sweep = 0;
        self.escaped_with_refs.clear();
        self.escaped_ref_cells.clear();
        self.escaped_with_refs_live_after_sweep = 0;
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
        self.copy_graph::<_, true, false>(rt, root, Ref::scalar(0)).map(|(v, s, _)| (v, s))
    }

    /// [`Objects::copy_immutable`]'s value, of `root`'s type.
    pub(crate) fn copy<C: Core, T: lean_rt::verified::Shape + lean_rt::obj::Erasable>(&mut self, rt: &mut Rt<MetaHost<C>>, root: Ref<'_, T>) -> R<Obj<T>> {
        self.copy_immutable(rt, root.erase())?.0.downcast().or_else(trap)
    }

    pub(crate) fn track_declarations(&mut self, map: Ref<'_>) {
        if map.is_scalar() || self.published.contains(map) {
            self.published.declarations = None;
        } else if self.published.declarations.as_ref().is_none_or(|f| f.root.addr() != map.addr()) {
            let frontier = Frontier { root: Root::of(map), mutable: Default::default() };
            self.published.declarations = Some(std::rc::Rc::new(frontier));
        }
    }

    /// The converted value, and whether no mutable cell or extension version can introduce local handles.
    pub(crate) fn copy_immutable<C: Core>(&mut self, rt: &mut Rt<MetaHost<C>>, root: Ref) -> R<(Obj, bool)> {
        self.copy_graph::<_, false, false>(rt, root, Ref::scalar(0)).map(|(v, s, _)| (v, s))
    }

    /// Convert a value that outlives the declaration (an extension state, a logged message), indexing its immutable
    /// compound values as published.
    pub(crate) fn copy_published<C: Core>(&mut self, rt: &mut Rt<MetaHost<C>>, root: Ref) -> R<Obj> {
        self.copy_graph::<_, true, false>(rt, root, Ref::scalar(0)).map(|(value, _, _)| value)
    }

    /// Certify an already-immutable compound value (such as the `PersistentEnvExtensionState` wrapper around
    /// immutable `OrderedEntries` and an already-published payload) so subsequent `copy_delta` calls see
    /// `known_prior == true` and diff only the changed subtree instead of walking the full graph.
    pub(crate) fn certify_published(&mut self, o: Ref<'_>) {
        if !o.is_scalar() && !o.is_persistent() {
            self.published.retain(o);
        }
    }

    /// Record an already-escaped `Thunk` cell address reachable from [`Self::certify_escaped`] roots.
    pub(crate) fn note_escaped_cell(&mut self, addr: usize) {
        self.escaped_cells.insert(addr);
    }

    /// Record an already-escaped cell address (`ST.Ref` or ref-reaching `Thunk`) reachable from
    /// [`Self::certify_escaped_with_refs`] roots.
    pub(crate) fn note_escaped_ref_cell(&mut self, addr: usize) {
        self.escaped_ref_cells.insert(addr);
    }

    /// Certify an already-escaped module-scoped object whose only non-pure descendants are escaped `Thunk`s,
    /// completed converted `Task`s, and immutable (`0` / `FROZEN`) extension versions (no `ST.Ref`s).
    pub(crate) fn certify_escaped(&mut self, o: Ref<'_>, hs: &mut super::Handles, im: &lean_rt::images::Images) {
        self.certify_escaped_inner::<false>(o, hs, im);
    }

    /// Like [`Self::certify_escaped`], for roots that also reach escaped `ST.Ref` cells (tracked in
    /// `escaped_ref_cells` so `ST.Ref` mutations invalidate only `escaped_with_refs`, not `escaped`).
    pub(crate) fn certify_escaped_with_refs(&mut self, o: Ref<'_>, hs: &mut super::Handles, im: &lean_rt::images::Images) {
        self.certify_escaped_inner::<true>(o, hs, im);
    }

    /// Independently walks `root` without trusting `published`, `persistent`, `escaped`, or `escaped_with_refs`
    /// membership, asserting every invariant required for `LEAP_VERIFY_PURE_PUBLISH`.
    fn verify_escaped_graph(&self, root: Ref<'_>, allow_refs: bool, pure_only: bool, images: &mut super::ImageRanges) {
        let holder = lean_rt::obj::Holder::default();
        let mut seen = FxHashSet::default();
        let mut stack = vec![root];
        while let Some(n) = stack.pop() {
            if n.is_scalar() || !seen.insert(n.addr()) || images.contains(n.addr()) {
                continue;
            }
            match n.graph_node() {
                lean_rt::obj::GraphNode::Leaf => {}
                lean_rt::obj::GraphNode::Compound(fs) => stack.extend(fs.iter().copied()),
                lean_rt::obj::GraphNode::Thunk => {
                    if n.ref_count() > 0 {
                        assert!(!pure_only, "verify_escaped_graph saw mutable Thunk in pure graph");
                        assert_eq!(n.cell_context(), lean_rt::obj::ESCAPED_CONTEXT, "verify_escaped_graph saw unescaped thunk");
                        let tracked = self.escaped_cells.contains(&n.addr())
                            || (allow_refs && self.escaped_ref_cells.contains(&n.addr()));
                        assert!(tracked, "verify_escaped_graph saw untracked thunk cell");
                        if let Some((v, f)) = n.cell_contents() {
                            if let Some(v) = v { stack.push(holder.keep(v)); }
                            if let Some(f) = f { stack.push(holder.keep(f)); }
                        }
                    }
                }
                lean_rt::obj::GraphNode::Ref => {
                    if n.ref_count() > 0 {
                        assert!(!pure_only, "verify_escaped_graph saw mutable ST.Ref in pure graph");
                        assert!(allow_refs, "verify_escaped_graph saw mutable ST.Ref in thunk-only graph");
                        assert_eq!(n.cell_context(), lean_rt::obj::ESCAPED_CONTEXT, "verify_escaped_graph saw unescaped ST.Ref");
                        assert!(self.escaped_ref_cells.contains(&n.addr()), "verify_escaped_graph saw untracked ST.Ref cell");
                        if let Some((v, f)) = n.cell_contents() {
                            if let Some(v) = v { stack.push(holder.keep(v)); }
                            if let Some(f) = f { stack.push(holder.keep(f)); }
                        }
                    }
                }
                lean_rt::obj::GraphNode::Promise => panic!("verify_escaped_graph saw Promise"),
                lean_rt::obj::GraphNode::Task => {
                    let st = n.task_state();
                    assert!(st.completed && st.converted, "verify_escaped_graph saw incomplete/unconverted Task");
                    if pure_only {
                        assert!(st.stable, "verify_escaped_graph saw unstable Task in pure graph");
                    }
                    if let Some(res) = n.task_result_owned() {
                        stack.push(holder.keep(res));
                    }
                }
                lean_rt::obj::GraphNode::External => {
                    assert!(!local_handle(n), "verify_escaped_graph saw local handle");
                    if extensions(n) {
                        assert!(!pure_only, "verify_escaped_graph saw extension version in pure graph");
                        let v = super::super::env::exts_version(n).expect("exts version");
                        assert!(v == 0 || (v & (1 << 63)) != 0, "verify_escaped_graph saw mutable extension version {v}");
                    }
                }
            }
        }
    }

    fn certify_escaped_inner<const ALLOW_REFS: bool>(&mut self, o: Ref<'_>, hs: &mut super::Handles, im: &lean_rt::images::Images) {
        if o.is_scalar() || o.is_persistent() {
            return;
        }
        if !ALLOW_REFS && verify_pure_publish() {
            assert!(
                !self.escaped_with_refs.contains(&o.id()),
                "certify_escaped::<false> called on object already in escaped_with_refs"
            );
        }
        hs.images.update(im);
        if self.is_certified_in(o, &mut hs.images)
            || self.escaped.contains(&o.id())
            || (ALLOW_REFS && self.escaped_with_refs.contains(&o.id()))
        {
            return;
        }
        if verify_pure_publish() {
            self.verify_escaped_graph(o, ALLOW_REFS, false, &mut hs.images);
        }
        if ALLOW_REFS {
            self.escaped_with_refs.insert(Root::of(o));
        } else {
            self.escaped.insert(Root::of(o));
        }
    }

    /// Certify a batch of escaped roots produced together (e.g. a materialized `ParserExtensionState`
    /// after `pending` folds): updates image ranges once, skips redundant set probes on fresh sole-owner
    /// (`rc == 1`) nodes, and lets the visitor prune already-certified subtrees when `visit` returns `false`.
    pub(crate) fn certify_escaped_batch<const ALLOW_REFS: bool>(
        &mut self,
        hs: &mut super::Handles,
        im: &lean_rt::images::Images,
        verify_roots: &[Ref<'_>],
        visit: impl FnOnce(&mut dyn FnMut(Ref<'_>) -> bool),
    ) {
        hs.images.update(im);
        let verify = verify_pure_publish();
        if verify {
            for &root in verify_roots {
                if !root.is_scalar() && !root.is_persistent() {
                    self.verify_escaped_graph(root, ALLOW_REFS, false, &mut hs.images);
                }
            }
        }
        let mut insert_one = |o: Ref<'_>| -> bool {
            if o.is_scalar() || o.is_persistent() {
                return false;
            }
            if !ALLOW_REFS && verify {
                assert!(
                    !self.escaped_with_refs.contains(&o.id()),
                    "certify_escaped::<false> called on object already in escaped_with_refs"
                );
            }
            if o.ref_count() != 1
                && (self.is_certified_in(o, &mut hs.images)
                    || self.escaped.contains(&o.id())
                    || (ALLOW_REFS && self.escaped_with_refs.contains(&o.id())))
            {
                return false;
            }
            if ALLOW_REFS {
                self.escaped_with_refs.insert(Root::of(o));
            } else {
                self.escaped.insert(Root::of(o));
            }
            true
        };
        visit(&mut insert_one);
    }

    /// Convert a changed extension state. The previous state has already escaped the declaration,
    /// so physically shared parts can be retained, including cells with the runtime's escape barrier.
    pub(crate) fn copy_delta<C: Core>(&mut self, rt: &mut Rt<MetaHost<C>>, root: Ref, previous: Ref) -> R<(Obj, bool)> {
        self.copy_graph::<_, true, false>(rt, root, previous).map(|(v, s, _)| (v, s))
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
        !o.is_scalar() && (self.escaped.contains(&o.id()) || self.escaped_with_refs.contains(&o.id()))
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
        if verify_pure_publish() {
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

    pub(crate) fn copy_import_checked_escaped<C: Core>(&mut self, rt: &mut Rt<MetaHost<C>>, root: Ref, previous: Ref) -> R<(Obj, bool, EscapedKind)> {
        rt.host.hs.images.update(&rt.host.im);
        let previous = if !previous.is_scalar()
            && (self.is_certified_in(previous, &mut rt.host.hs.images)
                || self.escaped.contains(&previous.id())
                || self.escaped_with_refs.contains(&previous.id()))
        {
            previous
        } else {
            Ref::scalar(0)
        };
        self.copy_graph::<_, true, false>(rt, root, previous)
    }

    /// The value written into a cell that outlives its invocation, after the cell's `previous` value (by address; may
    /// have been freed unless certified). A value the cell kept without converting it (written before the cell escaped)
    /// can hold local handles, so the previous value is a predecessor only with a certificate.
    pub(crate) fn copy_cell<C: Core>(&mut self, rt: &mut Rt<MetaHost<C>>, target: usize, root: Ref, previous: usize) -> R<Obj> {
        let previous = self.published.get(previous)
            .or_else(|| ObjId::from_addr(previous).and_then(|id| {
                self.escaped.get(&id)
                    .or_else(|| self.escaped_with_refs.get(&id))
                    .map(|r| r.clone().into_obj())
            }));
        let (value, _, escaped_kind) = self.copy_graph::<_, true, false>(rt, root, previous.as_ref().map_or_else(|| Ref::scalar(0), Obj::borrow))?;
        if target != 0 {
            if escaped_kind != EscapedKind::ThunksOnly && self.escaped_cells.contains(&target) {
                // A `Thunk` reachable from `escaped` now holds an `ST.Ref`, incomplete task, promise,
                // or mutable extension version; clear both escaped sets (since `escaped_with_refs`
                // roots can also reach `escaped_cells`).
                self.escaped.clear();
                self.escaped_cells.clear();
                self.escaped_live_after_sweep = 0;
                self.escaped_with_refs.clear();
                self.escaped_ref_cells.clear();
                self.escaped_with_refs_live_after_sweep = 0;
            } else if escaped_kind == EscapedKind::None && self.escaped_ref_cells.contains(&target) {
                // A tracked `ST.Ref` (or ref-reaching `Thunk`) now holds an incomplete task, promise,
                // or mutable extension version; clear only `escaped_with_refs`, leaving thunk-only
                // `escaped` roots (`simpExtension`, `instanceExtension`, `NameMapExtension`, etc.) intact.
                self.escaped_with_refs.clear();
                self.escaped_ref_cells.clear();
                self.escaped_with_refs_live_after_sweep = 0;
            }
        }
        Ok(value)
    }

    /// Zero-allocation recursive diff over an already-certified `escaped` (`ALLOW_REFS = false`) or
    /// `escaped_with_refs` (`ALLOW_REFS = true`) predecessor. Escapes brand-new pure/escaped `Thunk`s
    /// in place and classifies strictly immutable subtrees directly into `published`.
    fn escaped_delta<const ALLOW_REFS: bool>(
        &mut self,
        root: Ref<'_>,
        previous: Ref<'_>,
        images: &mut super::ImageRanges,
    ) -> Option<DeltaClass> {
        let prior_class = if ALLOW_REFS { DeltaClass::EscapedRef } else { DeltaClass::EscapedThunk };
        if root.same(previous) {
            return Some(prior_class);
        }
        if root.is_scalar() || images.contains(root.addr()) {
            return Some(DeltaClass::Pure);
        }
        self.published.path.clear();
        self.escaped_delta_rec::<ALLOW_REFS>(root, previous, true, 0, images)
    }

    fn escaped_delta_rec<const ALLOW_REFS: bool>(
        &mut self,
        o: Ref<'_>,
        prior: Ref<'_>,
        is_root: bool,
        depth: u32,
        images: &mut super::ImageRanges,
    ) -> Option<DeltaClass> {
        if o.is_scalar() { return Some(DeltaClass::Pure); }
        let prior_class = if ALLOW_REFS { DeltaClass::EscapedRef } else { DeltaClass::EscapedThunk };
        if o.same(prior) { return Some(prior_class); }
        let fields = match o.graph_node() {
            lean_rt::obj::GraphNode::Compound(fields) => {
                if fields.is_empty() { return Some(DeltaClass::Pure); }
                fields
            }
            lean_rt::obj::GraphNode::Leaf => return Some(DeltaClass::Pure),
            lean_rt::obj::GraphNode::Ref => {
                if o.ref_count() <= 0 {
                    return Some(DeltaClass::Pure);
                }
                if ALLOW_REFS
                    && o.cell_context() == lean_rt::obj::ESCAPED_CONTEXT
                    && self.escaped_ref_cells.contains(&o.addr())
                {
                    return Some(DeltaClass::EscapedRef);
                }
                return None;
            }
            lean_rt::obj::GraphNode::Thunk => {
                let rc = o.ref_count();
                if rc <= 0 {
                    return Some(DeltaClass::Pure);
                }
                let addr = o.addr();
                let already_escaped = o.cell_context() == lean_rt::obj::ESCAPED_CONTEXT;
                if already_escaped {
                    if self.escaped_cells.contains(&addr) {
                        return Some(DeltaClass::EscapedThunk);
                    }
                    if ALLOW_REFS && self.escaped_ref_cells.contains(&addr) {
                        return Some(DeltaClass::EscapedRef);
                    }
                }
                if depth >= 512 || !self.published.path.push(addr) {
                    return None;
                }
                let Some((v, f)) = o.cell_contents() else {
                    self.published.path.pop(addr);
                    return None;
                };
                let mut inner = DeltaClass::EscapedThunk;
                let v_ok = match v.as_ref() {
                    Some(v_obj) => match self.escaped_delta_rec::<ALLOW_REFS>(v_obj.borrow(), Ref::scalar(0), false, depth + 1, images) {
                        Some(c) => { inner = inner.merge(c); true }
                        None => false,
                    },
                    None => true,
                };
                let f_ok = v_ok && match f.as_ref() {
                    Some(f_obj) => match self.escaped_delta_rec::<ALLOW_REFS>(f_obj.borrow(), Ref::scalar(0), false, depth + 1, images) {
                        Some(c) => { inner = inner.merge(c); true }
                        None => false,
                    },
                    None => true,
                };
                self.published.path.pop(addr);
                if !f_ok {
                    return None;
                }
                if !already_escaped {
                    o.escape_cell(v, f);
                }
                if inner == DeltaClass::EscapedRef {
                    self.escaped_ref_cells.insert(addr);
                    if is_root || rc != 1 {
                        self.escaped_with_refs.insert(Root::of(o));
                    }
                    return Some(DeltaClass::EscapedRef);
                }
                self.escaped_cells.insert(addr);
                if is_root || rc != 1 {
                    self.escaped.insert(Root::of(o));
                }
                return Some(DeltaClass::EscapedThunk);
            }
            lean_rt::obj::GraphNode::Promise => return None,
            lean_rt::obj::GraphNode::Task => {
                let state = o.task_state();
                if !state.completed || !state.converted {
                    return None;
                }
                if state.stable {
                    return Some(DeltaClass::Pure);
                }
                if self.escaped.contains(&o.id()) {
                    return Some(DeltaClass::EscapedThunk);
                }
                if ALLOW_REFS && self.escaped_with_refs.contains(&o.id()) {
                    return Some(DeltaClass::EscapedRef);
                }
                return None;
            }
            lean_rt::obj::GraphNode::External => {
                if local_handle(o) {
                    return None;
                }
                if extensions(o) {
                    let v = super::super::env::exts_version(o).ok()?;
                    return (v == 0 || (v & (1 << 63)) != 0).then_some(DeltaClass::EscapedThunk);
                }
                return Some(DeltaClass::Pure);
            }
        };
        let addr = o.addr();
        let rc = o.ref_count();
        if rc != 1 {
            if rc == 0 && (images.contains(addr) || self.persistent.contains(addr)) {
                return Some(DeltaClass::Pure);
            }
            if self.published.contains_id(o.id()) {
                return Some(DeltaClass::Pure);
            }
            if self.escaped.contains(&o.id()) {
                return Some(DeltaClass::EscapedThunk);
            }
            if ALLOW_REFS && self.escaped_with_refs.contains(&o.id()) {
                return Some(DeltaClass::EscapedRef);
            }
        }
        let prior_fields = if prior.is_scalar() { &[] } else { prior.children_slice() };
        if !is_root && !prior.is_scalar() && prior_fields.len() <= 5 && prior_fields.iter().any(|&pf| o.same(pf)) {
            return Some(prior_class);
        }
        if depth >= 512 {
            return None;
        }
        let track = is_root || rc != 1;
        let mut pushed = false;
        let same_tag = !prior.is_scalar() && o.tag() == prior.tag();
        let mut class = DeltaClass::Pure;
        for (index, &field) in fields.iter().enumerate() {
            if field.is_scalar() { continue; }
            if !prior.is_scalar() {
                if field.same(prior) {
                    class = class.merge(prior_class);
                    continue;
                }
                let old = prior_fields.get(index).copied().unwrap_or(Ref::scalar(0));
                if field.same(old) {
                    class = class.merge(prior_class);
                    continue;
                }
                if prior_fields.len() <= 5 && prior_fields.iter().any(|&pf| field.same(pf)) {
                    class = class.merge(prior_class);
                    continue;
                }
                if track && !pushed {
                    if !self.published.path.push(addr) { return None; }
                    pushed = true;
                }
                let next_prior = Published::delta_next_prior(fields, prior, prior_fields, same_tag, old);
                let Some(child_class) = self.escaped_delta_rec::<ALLOW_REFS>(field, next_prior, false, depth + 1, images) else {
                    if pushed { self.published.path.pop(addr); }
                    return None;
                };
                class = class.merge(child_class);
            } else {
                if track && !pushed {
                    if !self.published.path.push(addr) { return None; }
                    pushed = true;
                }
                let Some(child_class) = self.escaped_delta_rec::<ALLOW_REFS>(field, Ref::scalar(0), false, depth + 1, images) else {
                    if pushed { self.published.path.pop(addr); }
                    return None;
                };
                class = class.merge(child_class);
            }
        }
        if pushed { self.published.path.pop(addr); }
        if track {
            match class {
                DeltaClass::Pure => {
                    if rc == 0 {
                        self.persistent.insert(addr);
                    } else {
                        self.published.retain(o);
                    }
                }
                DeltaClass::EscapedThunk => {
                    if rc != 0 {
                        self.escaped.insert(Root::of(o));
                    }
                }
                DeltaClass::EscapedRef => {
                    if rc != 0 {
                        self.escaped_with_refs.insert(Root::of(o));
                    }
                }
            }
        }
        Some(class)
    }

    /// The certificates for values that outlive a declaration allow
    /// persistent handles. Sharing a cell with another runtime requires
    /// ordinary Lean terms even for those handles, and a fresh memo.
    pub(crate) fn share_cell<C: Core>(rt: &mut Rt<MetaHost<C>>, root: Ref) -> R<Obj> {
        Self::default().copy_graph::<_, false, true>(rt, root, Ref::scalar(0)).map(|(value, _, _)| value)
    }

    fn copy_graph<C: Core, const PUBLISH: bool, const PORTABLE: bool>(&mut self, rt: &mut Rt<MetaHost<C>>, root: Ref, previous: Ref) -> R<(Obj, bool, EscapedKind)> {
        let _meter = super::super::meters::enter(super::super::meters::Kind::Terms);
        if root.is_scalar() { return Ok((root.to_owned(), true, EscapedKind::ThunksOnly)); }
        // This memo owns both graphs. Its entries are only a conversion shortcut; live realization values
        // and extension states keep their own references independently of the memo.
        if self.stable.len() >= 65536 { self.clear_memo(); }
        rt.host.hs.images.update(&rt.host.im);
        let key = root.addr();
        let root_rc = root.ref_count();
        if root_rc.unsigned_abs() != 1 {
            if (root_rc == 0 && (rt.host.hs.images.contains(key) || self.persistent.contains(key))) || self.published.contains(root) {
                return Ok((root.to_owned(), true, EscapedKind::ThunksOnly));
            }
            if self.escaped.contains(&root.id()) {
                return Ok((root.to_owned(), false, EscapedKind::ThunksOnly));
            }
            if self.escaped_with_refs.contains(&root.id()) {
                return Ok((root.to_owned(), false, EscapedKind::WithRefs));
            }
        }
        if let Some((_, output)) = self.stable.get(&key) {
            return Ok((output.clone(), true, EscapedKind::ThunksOnly));
        }
        let prior_published = !previous.is_scalar()
            && (rt.host.hs.images.contains(previous.addr())
                || self.persistent.contains(previous.addr())
                || self.published.contains(previous));
        let prior_escaped = !prior_published && !previous.is_scalar() && self.escaped.contains(&previous.id());
        let prior_escaped_refs = !prior_published && !prior_escaped && !previous.is_scalar() && self.escaped_with_refs.contains(&previous.id());
        if PUBLISH {
            let images = &mut rt.host.hs.images;
            if prior_published {
                if self.published.immutable::<true>(root, previous, images, &mut self.persistent) {
                    return Ok((root.to_owned(), true, EscapedKind::ThunksOnly));
                }
            } else if previous.is_scalar() {
                if self.published.immutable::<false>(root, Ref::scalar(0), images, &mut self.persistent) {
                    return Ok((root.to_owned(), true, EscapedKind::ThunksOnly));
                }
            } else if prior_escaped {
                if let Some(class) = self.escaped_delta::<false>(root, previous, images) {
                    debug_assert!(class != DeltaClass::EscapedRef);
                    if verify_pure_publish() {
                        assert_ne!(class, DeltaClass::EscapedRef, "escaped_delta::<false> returned EscapedRef");
                        self.verify_escaped_graph(root, false, class == DeltaClass::Pure, images);
                    }
                    return Ok((root.to_owned(), class == DeltaClass::Pure, EscapedKind::ThunksOnly));
                }
            } else if prior_escaped_refs {
                if let Some(class) = self.escaped_delta::<true>(root, previous, images) {
                    let kind = if class == DeltaClass::EscapedRef { EscapedKind::WithRefs } else { EscapedKind::ThunksOnly };
                    if verify_pure_publish() {
                        self.verify_escaped_graph(root, kind == EscapedKind::WithRefs, class == DeltaClass::Pure, images);
                    }
                    return Ok((root.to_owned(), class == DeltaClass::Pure, kind));
                }
            }
        }
        // Replacing a cell or an extension state can drop its old graph during this walk. The holder keeps
        // values extracted from mutable cells/tasks/promises alive while their addresses identify the conversion.
        let frontier = self.published.declarations.clone();
        let holder = lean_rt::obj::Holder::default();
        let mut values = std::mem::take(&mut self.scratch_values);
        values.clear();
        let mut pending: smallvec::SmallVec<[(usize, Node); 64]> = smallvec::SmallVec::new();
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
                    if rc.unsigned_abs() != 1 {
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
                        if self.escaped_with_refs.contains(&o.id()) {
                            values.insert(key, Out::UnchangedEscapedRef);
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
                        if prior_escaped_refs {
                            values.insert(key, Out::UnchangedEscapedRef);
                            continue;
                        }
                        let node_kind = o.graph_node();
                        if !matches!(node_kind, lean_rt::obj::GraphNode::Task | lean_rt::obj::GraphNode::Promise) {
                            // A shared published subtree may still contain mutable cells.
                            values.insert(key, Out::UnchangedUnstable);
                            continue;
                        }
                    }
                    if let Some(f) = &frontier && key == f.root.addr()
                        && let Some(edges) = f.edges(self, &mut rt.host.hs.images)
                    {
                        values.insert(key, Out::UnchangedUnstable);
                        stack.extend(edges.iter().rev().map(|leaf| (leaf.ref_handle(), Ref::scalar(0))));
                        continue;
                    }
                    if rc.unsigned_abs() != 1 && let Some((_, output)) = self.stable.get(&key) {
                        values.insert(key, Out::DoneStable(output.clone()));
                        continue;
                    }
                    let node_kind = o.graph_node();
                    let (shape, children) = match node_kind {
                        lean_rt::obj::GraphNode::Compound(fields) if !fields.is_empty() => {
                            (Shape::Compound, Children::Slice(fields))
                        }
                        lean_rt::obj::GraphNode::External if local_handle(o)
                            || PORTABLE && matches!(kind_of(o), Some((K_EXPR | K_LEVEL, _))) => {
                            let (kind, id) = handle_id(o)?;
                            let (word, slot) = o.external_word().expect("a term handle");
                            let st = rt.elab().m.st();
                            let closed = if kind == K_EXPR {
                                !st.ex.has_fvar(Expr(id)) && !st.ex.has_any_mvar(Expr(id))
                            } else { !st.lv.has_mvar(Level(id)) };
                            if closed && !PORTABLE {
                                // A reader's own persistent segment also expires at job end.
                                // Preserve handles only for the published prefix. Represent a
                                // private term by Lean constructors, just like an open term.
                                let stable = if kind == K_EXPR {
                                    let e = st.persist(Expr(id)).expect("a closed expression");
                                    st.ex.is_stable(e).then_some(e.0)
                                } else {
                                    let l = st.lv.persist(Level(id)).expect("a closed level");
                                    st.lv.is_stable(l).then_some(l.0)
                                };
                                if let Some(id) = stable {
                                    let output = if kind == K_EXPR { expr(&mut rt.host, Expr(id)) }
                                        else { level(&mut rt.host, Level(id)).erase() };
                                    values.insert(key, Out::DoneStable(output));
                                    continue;
                                }
                            }
                            let t = case_tag(rt, o)?;
                            let n = if kind == K_EXPR { [1, 1, 1, 1, 2, 2, 3, 3, 4, 1, 2, 3][t] }
                                else { [0, 1, 2, 2, 1, 1][t] };
                            let mut owned = smallvec::SmallVec::with_capacity(n);
                            // Snapshotting a private universe must not request its declaration in the caller.
                            for i in 0..n { owned.push(read_field(rt, o, i, word, slot)?); }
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
                        _ if PORTABLE => return trap("an initialized value needs a runtime binding"),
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
                    let tracked = !(rc.unsigned_abs() == 1 && matches!(shape, Shape::Compound));
                    if tracked {
                        values.entry(key).or_insert(Out::Pending);
                    }
                    stack.push((Ref::scalar(0), o));
                    let images = &mut rt.host.hs.images;
                    let mut had_escaped_child = false;
                    let mut had_escaped_ref_child = false;
                    let child_slice = children.as_slice();
                    let same_tag = !prior.is_scalar() && o.tag() == prior.tag();
                    for (i, &child) in child_slice.iter().enumerate().rev() {
                        if child.is_scalar() { continue; }
                        match child.graph_node() {
                            lean_rt::obj::GraphNode::Leaf => continue,
                            lean_rt::obj::GraphNode::Compound(fs) if fs.is_empty() => continue,
                            lean_rt::obj::GraphNode::Ref | lean_rt::obj::GraphNode::Thunk if child.ref_count() <= 0 => continue,
                            lean_rt::obj::GraphNode::Task => {
                                let ts = child.task_state();
                                if ts.completed && ts.converted && ts.stable { continue; }
                            }
                            lean_rt::obj::GraphNode::External if !PORTABLE && !extensions(child) && !local_handle(child) => continue,
                            _ => {}
                        }
                        let crc = child.ref_count();
                        if crc.unsigned_abs() != 1 {
                            if crc == 0 {
                                let ca = child.addr();
                                if images.contains(ca) || self.persistent.contains(ca) { continue; }
                            }
                            if self.published.contains_id(child.id()) { continue; }
                            if self.escaped.contains(&child.id()) {
                                had_escaped_child = true;
                                continue;
                            }
                            if self.escaped_with_refs.contains(&child.id()) {
                                had_escaped_ref_child = true;
                                continue;
                            }
                        }
                        let old = if child.same(prior) {
                            prior
                        } else if !prior.is_scalar() {
                            let raw = prior_fields.get(i).copied().unwrap_or(Ref::scalar(0));
                            if prior_published || prior_escaped || prior_escaped_refs {
                                Published::delta_next_prior(child_slice, prior, prior_fields, same_tag, raw)
                            } else {
                                raw
                            }
                        } else {
                            Ref::scalar(0)
                        };
                        if (prior_escaped || prior_escaped_refs)
                            && (child.same(old)
                                || (prior_fields.len() <= 5 && prior_fields.iter().any(|&pf| child.same(pf))))
                        {
                            if prior_escaped { had_escaped_child = true; } else { had_escaped_ref_child = true; }
                            continue;
                        }
                        stack.push((child, old));
                    }
                    pending.push((key, Node { shape, children, tracked, had_escaped_child, had_escaped_ref_child }));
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
                let mut stable = !node.had_escaped_child && !node.had_escaped_ref_child
                    && !matches!(node.shape, Shape::Cell { .. } | Shape::Promise | Shape::Extensions { .. });
                let mut escaped_thunk_safe = !node.had_escaped_ref_child && match node.shape {
                    Shape::Compound | Shape::Native { .. } | Shape::Cell { is_thunk: true, .. } | Shape::Task { .. } | Shape::Plain => true,
                    Shape::Extensions { immutable_version } => immutable_version,
                    Shape::Cell { is_thunk: false, .. } | Shape::Promise => false,
                };
                let mut escaped_ref_safe = match node.shape {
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
                                Out::DoneEscapedRef(v) => {
                                    stable = false;
                                    escaped_thunk_safe = false;
                                    unchanged &= child.same(v.borrow());
                                }
                                Out::UnchangedEscapedRef => {
                                    stable = false;
                                    escaped_thunk_safe = false;
                                }
                                Out::DoneUnstable(v) => {
                                    stable = false;
                                    escaped_thunk_safe = false;
                                    escaped_ref_safe = false;
                                    unchanged &= child.same(v.borrow());
                                }
                                Out::UnchangedUnstable => {
                                    stable = false;
                                    escaped_thunk_safe = false;
                                    escaped_ref_safe = false;
                                }
                                Out::Shell(_) | Out::Pending => {
                                    stable = false;
                                    escaped_thunk_safe = false;
                                    escaped_ref_safe = false;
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
                            let shared = rc.unsigned_abs() > 1;
                            if o.same(root) || shared {
                                self.published.retain(o);
                                if node.tracked { values.remove(&key); }
                            }
                        } else {
                            let owned = o.to_owned();
                            self.stable.insert(key, (owned.clone(), owned));
                            if node.tracked { values.remove(&key); }
                        }
                    } else if escaped_thunk_safe {
                        if PUBLISH {
                            let rc = o.ref_count();
                            if rc != 0 && (o.same(root) || rc > 1 || rc < 0) {
                                self.escaped.insert(Root::of(o));
                            }
                        }
                        values.insert(key, Out::UnchangedEscaped);
                    } else if escaped_ref_safe {
                        if PUBLISH {
                            let rc = o.ref_count();
                            if rc != 0 && (o.same(root) || rc > 1 || rc < 0) {
                                self.escaped_with_refs.insert(Root::of(o));
                            }
                        }
                        values.insert(key, Out::UnchangedEscapedRef);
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
                        if escaped_thunk_safe {
                            if PUBLISH {
                                self.escaped_cells.insert(key);
                                let rc = o.ref_count();
                                if rc != 0 && (o.same(root) || rc > 1 || rc < 0) {
                                    self.escaped.insert(Root::of(o));
                                }
                            }
                            values.insert(key, Out::UnchangedEscaped);
                        } else if escaped_ref_safe {
                            if PUBLISH {
                                self.escaped_ref_cells.insert(key);
                                let rc = o.ref_count();
                                if rc != 0 && (o.same(root) || rc > 1 || rc < 0) {
                                    self.escaped_with_refs.insert(Root::of(o));
                                }
                            }
                            values.insert(key, Out::UnchangedEscapedRef);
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
                        } else if escaped_thunk_safe {
                            if PUBLISH {
                                let rc = o.ref_count();
                                if rc != 0 && (o.same(root) || rc > 1 || rc < 0) {
                                    self.escaped.insert(Root::of(o));
                                }
                            }
                            values.insert(key, Out::UnchangedEscaped);
                        } else if escaped_ref_safe {
                            if PUBLISH {
                                let rc = o.ref_count();
                                if rc != 0 && (o.same(root) || rc > 1 || rc < 0) {
                                    self.escaped_with_refs.insert(Root::of(o));
                                }
                            }
                            values.insert(key, Out::UnchangedEscapedRef);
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
                    let shared = rc.unsigned_abs() > if o.same(out) { 2 } else { 1 };
                    if o.same(root) || shared {
                        self.published.retain(out);
                    }
                } else if stable {
                    self.stable.insert(key, (o.to_owned(), output.clone()));
                } else if escaped_thunk_safe && PUBLISH && compound && out.ref_count() != 0 {
                    let shared = if o.same(out) { rc > 2 || rc < 0 } else { rc > 1 || rc < 0 };
                    if o.same(root) || shared {
                        self.escaped.insert(Root::of(out));
                    }
                } else if escaped_ref_safe && PUBLISH && compound && out.ref_count() != 0 {
                    let shared = if o.same(out) { rc > 2 || rc < 0 } else { rc > 1 || rc < 0 };
                    if o.same(root) || shared {
                        self.escaped_with_refs.insert(Root::of(out));
                    }
                }
                values.insert(key, if stable {
                    Out::DoneStable(output)
                } else if escaped_thunk_safe {
                    Out::DoneEscaped(output)
                } else if escaped_ref_safe {
                    Out::DoneEscapedRef(output)
                } else {
                    Out::DoneUnstable(output)
                });
            }
            let out = match values.get(&root.addr()) {
                Some(Out::DoneStable(v)) => (v.clone(), true, EscapedKind::ThunksOnly),
                Some(Out::DoneEscaped(v)) => (v.clone(), false, EscapedKind::ThunksOnly),
                Some(Out::DoneEscapedRef(v)) => (v.clone(), false, EscapedKind::WithRefs),
                Some(Out::DoneUnstable(v)) => (v.clone(), false, EscapedKind::None),
                Some(Out::UnchangedEscaped) => (root.to_owned(), false, EscapedKind::ThunksOnly),
                Some(Out::UnchangedEscapedRef) => (root.to_owned(), false, EscapedKind::WithRefs),
                Some(Out::UnchangedUnstable) => (root.to_owned(), false, EscapedKind::None),
                Some(Out::Shell(shell)) => (shell.object(), false, EscapedKind::None),
                _ => (root.to_owned(), true, EscapedKind::ThunksOnly),
            };
            Ok(out)
        })();
        values.clear();
        self.scratch_values = values;
        if PUBLISH && verify_pure_publish() {
            if let Ok((ref value, stable, kind)) = result {
                if stable || kind != EscapedKind::None {
                    self.verify_escaped_graph(value.borrow(), kind == EscapedKind::WithRefs, stable, &mut rt.host.hs.images);
                }
            }
        }
        result
    }
}

#[cfg(test)]
mod tests {
    use crate::elab::lean_meta::lend::Lend as _;
    use super::*;

    #[test]
    fn a_declaration_map_revisits_each_mutable_edge_once() {
        let cell = Obj::new_cell(Obj::scalar(0));
        let owner = 1;
        let pending = Obj::pending_task(Obj::scalar(0), owner);
        let done = Obj::completed_task(cell.clone(), owner);
        done.borrow().task_mark_result_converted();
        let mut map = Obj::ctor(0, [done, pending.clone()], 0);
        for _ in 0..64 {
            map = Obj::ctor(0, [map.clone(), map, cell.clone()], 0);
        }
        let mut objects = Objects::default();
        objects.track_declarations(map.borrow());
        let frontier = objects.published.declarations.as_ref().unwrap();
        assert!(frontier.mutable.get().is_none());
        let edges = frontier.edges(&objects, &mut Default::default()).unwrap();
        assert_eq!(edges.len(), 2);
        assert!(edges.iter().any(|o| o.id() == cell.borrow().id()));
        assert!(edges.iter().any(|o| o.id() == pending.borrow().id()));
        assert!(!objects.published.contains(map.borrow()));
        assert!(!map.is_exclusive());
        objects.end_declaration();
        assert!(map.is_exclusive());
    }

    #[test]
    fn publication_visits_each_unstable_shared_subtree_once_per_walk() {
        let mut published = Published::default();
        let mut images = super::super::ImageRanges::default();
        let mut persistent = super::super::persistent::Persistent::default();
        let mut value = Obj::new_cell(Obj::scalar(0));
        for _ in 0..48 { value = Obj::ctor(0, [value.clone(), value], 0); }
        assert!(!published.immutable::<false>(value.borrow(), Ref::scalar(0), &mut images, &mut persistent));
        assert_eq!(published.unstable.len(), 47);
        assert!(published.nodes.is_empty());
        let prior = Obj::ctor(0, [Obj::scalar(0), Obj::scalar(1)], 0);
        assert!(!published.immutable::<true>(value.borrow(), prior.borrow(), &mut images, &mut persistent));
        assert!(published.immutable::<false>(prior.borrow(), Ref::scalar(0), &mut images, &mut persistent));
        assert!(published.unstable.is_empty());
    }

    #[test]
    fn publication_indexes_roots_and_shared_subtrees() {
        let mut published = Published::default();
        let mut images = super::super::ImageRanges::default();
        let mut persistent = super::super::persistent::Persistent::default();
        let unique = Obj::ctor(0, [Obj::scalar(0)], 0);
        let unique_id = unique.borrow().id();
        let shared = Obj::ctor(0, [unique, Obj::scalar(1), Obj::scalar(2)], 0);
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

        let sibling = Obj::ctor(0, [Obj::scalar(0), Obj::scalar(1), Obj::scalar(2)], 0);
        sibling.mark_mt();
        let sibling_id = sibling.borrow().id();
        let single = Obj::ctor(0, [Obj::scalar(1)], 0);
        single.mark_mt();
        let single_id = single.borrow().id();
        let mutable = Obj::ctor(0, [Obj::new_cell(Obj::scalar(0)), sibling.clone(), single], 0);
        assert!(!published.immutable::<false>(mutable.borrow(), Ref::scalar(0), &mut images, &mut persistent));
        assert!(!published.nodes.contains(&mutable.borrow().id()));
        // Atomic counting alone does not give a subtree another owner.
        assert!(published.nodes.contains(&sibling_id));
        assert!(!published.nodes.contains(&single_id));
        drop((mutable, sibling, root, shared));
        published.collect(&mut persistent);
        assert!(published.nodes.is_empty());
    }

    #[test]
    fn publication_skips_shallow_pure_shared_chains_and_indexes_branching_or_deep() {
        let mut published = Published::default();
        let mut images = super::super::ImageRanges::default();
        let mut persistent = super::super::persistent::Persistent::default();

        // 1-hop (`IR.Arg.var`), 2-hop (`Name.num`), 3-hop (`LCNF.Arg.fvar`), and 4-hop linear chains.
        let arg_var = Obj::ctor(0, [Obj::scalar(42)], 0);
        let name_str = Obj::ctor(1, [Obj::scalar(0), Obj::string("_x")], 0);
        let name_num = Obj::ctor(2, [name_str.clone(), Obj::scalar(7)], 0);
        let arg_fvar = Obj::ctor(1, [name_num.clone()], 0);
        let hop4 = Obj::ctor(0, [arg_fvar.clone()], 0);
        // 5-hop linear chain exceeds the 4-hop shallow limit and is indexed when shared.
        let hop5 = Obj::ctor(0, [hop4.clone()], 0);
        // Branching 2-field constructor is NOT shallow and is indexed when shared.
        let branch = Obj::ctor(0, [arg_var.clone(), name_str.clone()], 0);
        let root = Obj::ctor(
            0,
            [arg_var.clone(), name_num.clone(), arg_fvar.clone(), hop4.clone(), hop5.clone(), branch.clone()],
            0,
        );

        assert!(published.immutable::<false>(root.borrow(), Ref::scalar(0), &mut images, &mut persistent));
        assert!(published.nodes.contains(&root.borrow().id()));
        assert!(!published.nodes.contains(&arg_var.borrow().id()));
        assert!(!published.nodes.contains(&name_str.borrow().id()));
        assert!(!published.nodes.contains(&name_num.borrow().id()));
        assert!(!published.nodes.contains(&arg_fvar.borrow().id()));
        assert!(!published.nodes.contains(&hop4.borrow().id()));
        assert!(published.nodes.contains(&hop5.borrow().id()));
        assert!(published.nodes.contains(&branch.borrow().id()));

        // A shallow pure object passed as root is STILL indexed so delta walks can reuse it as `previous`.
        assert!(published.immutable::<false>(arg_fvar.borrow(), Ref::scalar(0), &mut images, &mut persistent));
        assert!(published.nodes.contains(&arg_fvar.borrow().id()));

        // A shallow chain containing a mutable cell must still be rejected.
        let impure_chain = Obj::ctor(0, [Obj::ctor(0, [Obj::new_cell(Obj::scalar(0))], 0)], 0);
        let impure_root = Obj::ctor(0, [impure_chain.clone(), impure_chain], 0);
        assert!(!published.immutable::<false>(impure_root.borrow(), Ref::scalar(0), &mut images, &mut persistent));

        // Delta walk (`immutable::<true>`): a shared shallow child is not indexed and succeeds, while
        // a shallow chain holding a local cell still fails.
        let delta_shallow = Obj::ctor(1, [Obj::ctor(2, [name_str.clone(), Obj::scalar(99)], 0)], 0);
        let delta_next = Obj::ctor(0, [root.clone(), delta_shallow.clone()], 0);
        assert!(published.immutable::<true>(delta_next.borrow(), root.borrow(), &mut images, &mut persistent));
        assert!(published.nodes.contains(&delta_next.borrow().id()));
        assert!(!published.nodes.contains(&delta_shallow.borrow().id()));
        let delta_impure = Obj::ctor(0, [root.clone(), impure_root.borrow().field(0).to_owned()], 0);
        assert!(!published.immutable::<true>(delta_impure.borrow(), root.borrow(), &mut images, &mut persistent));

        // Iterative walkers (`depth >= 1024`): build chains recursing on field 0 so `depth` crosses 1024.
        let iter_shallow = Obj::ctor(0, [Obj::ctor(1, [Obj::scalar(0), Obj::string("iter")], 0)], 0);
        let mut deep_prev = Obj::ctor(0, [Obj::scalar(1), Obj::scalar(0)], 0);
        let mut deep_fresh = Obj::ctor(0, [iter_shallow.clone(), Obj::scalar(0)], 0);
        for i in 0..1040usize {
            deep_prev = Obj::ctor(0, [deep_prev, Obj::scalar(i)], 0);
            deep_fresh = Obj::ctor(0, [deep_fresh, Obj::scalar(i)], 0);
        }
        assert!(published.immutable::<false>(deep_prev.borrow(), Ref::scalar(0), &mut images, &mut persistent));
        assert!(published.immutable::<false>(deep_fresh.borrow(), Ref::scalar(0), &mut images, &mut persistent));
        assert!(published.nodes.contains(&deep_fresh.borrow().id()));
        assert!(!published.nodes.contains(&iter_shallow.borrow().id()));

        let delta_iter_shallow = Obj::ctor(0, [Obj::ctor(1, [Obj::scalar(0), Obj::string("diter")], 0)], 0);
        let mut deep_delta = Obj::ctor(0, [delta_iter_shallow.clone(), Obj::scalar(0)], 0);
        for i in 0..1040usize {
            deep_delta = Obj::ctor(0, [deep_delta, Obj::scalar(i)], 0);
        }
        assert!(published.immutable::<true>(deep_delta.borrow(), deep_prev.borrow(), &mut images, &mut persistent));
        assert!(published.nodes.contains(&deep_delta.borrow().id()));
        assert!(!published.nodes.contains(&delta_iter_shallow.borrow().id()));
    }

    #[test]
    fn publication_skips_and_collects_thread_shared_certified_subtrees() {
        let mut published = Published::default();
        let mut images = super::super::ImageRanges::default();
        let mut persistent = super::super::persistent::Persistent::default();
        let sub = Obj::ctor(0, [Obj::scalar(0), Obj::scalar(1), Obj::scalar(2)], 0);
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
                drop((value, third, second, first, graph));

                // An unfinished task can acquire a local term after the map
                // was captured. A ref can also point back into the map.
                let task = Obj::pending_task(Obj::scalar(0), rt.tasks.owner_id());
                let map = Obj::ctor(0, [cell.clone(), task.clone()], 0);
                objects.track_declarations(map.borrow());
                let ty = rt.elab().m.st().prop();
                let mvar = rt.elab().m.new_mvar(ty, crate::meta::MKind::Natural);
                let local = expr(&mut rt.host, mvar);
                assert!(matches!(task.borrow().task_try_publish_local(local.clone()), lean_rt::obj::TaskLocalPublish::Published));
                cell.borrow().set_cell(Obj::ctor(0, [map.clone(), local], 0));
                let wrapped = Obj::ctor(0, [map.clone(), map.clone()], 0);
                let (kept, immutable) = objects.copy_immutable_indexed(rt, wrapped.borrow()).unwrap();
                assert!(!immutable);
                assert!(kept.borrow().same(wrapped.borrow()));
                let contents = cell.borrow().cell_contents().unwrap().0.unwrap();
                assert!(contents.borrow().field(0).same(map.borrow()));
                assert_eq!(contents.borrow().field(1).tag(), tags::MVAR as u8);
                assert!(task.borrow().task_state().converted);
                assert_eq!(task.borrow().task_result_owned().unwrap().borrow().tag(), tags::MVAR as u8);
                cell.borrow().set_cell(Obj::scalar(0));
                objects.end_declaration();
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
                assert!(!stable0 && escaped0 == EscapedKind::ThunksOnly && pub0.borrow().same(tree0.borrow()));
                assert_eq!(thunk.borrow().cell_context(), ESCAPED_CONTEXT);
                assert!(objects.escaped.contains(&pub0.borrow().id()));
                assert!(!objects.escaped_with_refs.contains(&pub0.borrow().id()));
                // Strict purity (`published` / `is_immutable_graph`) must still reject thunks.
                assert!(!objects.published.contains(pub0.borrow()));
                assert!(!objects.is_immutable_graph(pub0.borrow(), &mut rt.host.hs, &rt.host.im));

                // Rotate `sub` into another slot of a 5-field node over `pub0` as predecessor.
                let tree1 = Obj::ctor(0, [Obj::scalar(2), Obj::string("k1"), Obj::string("v1"), sub.clone(), pub0.clone()], 0);
                let (pub1, stable1, escaped1) = objects.copy_import_checked_escaped(rt, tree1.borrow(), pub0.borrow()).unwrap();
                assert!(!stable1 && escaped1 == EscapedKind::ThunksOnly && pub1.borrow().same(tree1.borrow()));
                assert!(objects.escaped.contains(&pub1.borrow().id()));

                // Mutable `ST.Ref` graphs enter `escaped_with_refs` (not `escaped`), so writing an
                // incomplete task through a tracked `ST.Ref` clears only `escaped_with_refs` while
                // preserving thunk-only `escaped` roots (`simpExtension`, `instanceExtension`, etc.).
                let rf = Obj::new_cell(Obj::scalar(0));
                let other_rf = Obj::new_cell(Obj::scalar(0));
                let with_ref = Obj::ctor(0, [rf.clone()], 0);
                let (_, stable_r, escaped_r) = objects.copy_import_checked_escaped(rt, with_ref.borrow(), Ref::scalar(0)).unwrap();
                assert!(!stable_r && escaped_r == EscapedKind::WithRefs);
                assert!(!objects.published.contains(with_ref.borrow()));
                assert!(!objects.escaped.contains(&with_ref.borrow().id()));
                assert!(objects.escaped_with_refs.contains(&with_ref.borrow().id()));
                assert!(objects.escaped_ref_cells.contains(&rf.borrow().addr()));
                let pending_task = Obj::pending_task(Obj::scalar(0), rt.tasks.owner_id());
                let _ = objects.copy_cell(rt, other_rf.borrow().addr(), pending_task.borrow(), 0).unwrap();
                assert!(objects.escaped_with_refs.contains(&with_ref.borrow().id()));
                assert!(objects.escaped.contains(&pub1.borrow().id()));
                let _ = objects.copy_cell(rt, rf.borrow().addr(), pending_task.borrow(), 0).unwrap();
                assert!(objects.escaped_with_refs.is_empty());
                assert!(objects.escaped_ref_cells.is_empty());
                assert!(objects.escaped.contains(&pub1.borrow().id()));
                assert!(objects.escaped_cells.contains(&thunk.borrow().addr()));

                // Writing a `WithRefs` value (holding a tracked `ST.Ref`) through a tracked `Thunk`
                // in `escaped_cells` must clear BOTH escaped sets so no `escaped` root reaches a ref.
                let rf2 = Obj::new_cell(Obj::scalar(0));
                let with_ref2 = Obj::ctor(0, [rf2.clone()], 0);
                let (_, _, escaped_r2) = objects.copy_import_checked_escaped(rt, with_ref2.borrow(), Ref::scalar(0)).unwrap();
                assert_eq!(escaped_r2, EscapedKind::WithRefs);
                assert!(objects.escaped_with_refs.contains(&with_ref2.borrow().id()));
                assert!(objects.escaped.contains(&pub1.borrow().id()));
                let _ = objects.copy_cell(rt, thunk.borrow().addr(), with_ref2.borrow(), 0).unwrap();
                assert!(objects.escaped.is_empty());
                assert!(objects.escaped_cells.is_empty());
                assert!(objects.escaped_with_refs.is_empty());
                assert!(objects.escaped_ref_cells.is_empty());

                // Writing a non-escaped-safe (`None`, e.g. pending task) value through a tracked
                // `Thunk` cell likewise clears both escaped sets.
                let thunk_pending = Obj::new_thunk_in(Obj::ctor(0, [Obj::string("pending-closure")], 0), 7);
                let tree_pending = Obj::ctor(0, [thunk_pending.clone()], 0);
                let (_, _, escaped_p) = objects.copy_import_checked_escaped(rt, tree_pending.borrow(), Ref::scalar(0)).unwrap();
                assert_eq!(escaped_p, EscapedKind::ThunksOnly);
                let (_, _, escaped_r3) = objects.copy_import_checked_escaped(rt, with_ref2.borrow(), Ref::scalar(0)).unwrap();
                assert_eq!(escaped_r3, EscapedKind::WithRefs);
                assert!(objects.escaped.contains(&tree_pending.borrow().id()));
                assert!(objects.escaped_with_refs.contains(&with_ref2.borrow().id()));
                let _ = objects.copy_cell(rt, thunk_pending.borrow().addr(), pending_task.borrow(), 0).unwrap();
                assert!(objects.escaped.is_empty());
                assert!(objects.escaped_cells.is_empty());
                assert!(objects.escaped_with_refs.is_empty());
                assert!(objects.escaped_ref_cells.is_empty());

                objects.end_module();
                assert!(objects.escaped.is_empty());
                assert!(objects.escaped_with_refs.is_empty());
            });
        }).unwrap().join().unwrap();
    }

    #[test]
    fn escaped_delta_escapes_pure_thunks_in_place_and_separates_refs_from_thunks() {
        let mut objects = Objects::default();
        let mut images = super::super::ImageRanges::default();

        // Seed an escaped prior holding an already-escaped thunk (like `NameMapExtension`).
        let f1 = Obj::ctor(0, [Obj::string("base-closure")], 0);
        let thunk1 = Obj::new_thunk_in(f1.clone(), 5);
        thunk1.borrow().escape_cell(None, Some(f1));
        objects.note_escaped_cell(thunk1.borrow().addr());
        let prior = Obj::ctor(0, [Obj::string("entries0"), thunk1.clone()], 0);
        objects.escaped.insert(Root::of(prior.borrow()));

        // A chained unescaped thunk (`thunk2` capturing `thunk1` plus pure data) is escaped in place
        // by `escaped_delta`, while strictly pure siblings are certified directly in `published`.
        let pure_sibling = Obj::ctor(0, [Obj::string("strictly-pure")], 0);
        let f2 = Obj::ctor(0, [thunk1.clone(), pure_sibling.clone()], 0);
        let thunk2 = Obj::new_thunk_in(f2, 5);
        let next = Obj::ctor(0, [Obj::string("entries1"), thunk2.clone()], 0);
        assert_eq!(objects.escaped_delta::<false>(next.borrow(), prior.borrow(), &mut images), Some(DeltaClass::EscapedThunk));
        objects.verify_escaped_graph(next.borrow(), false, false, &mut images);
        assert_eq!(thunk2.borrow().cell_context(), ESCAPED_CONTEXT);
        assert!(objects.escaped_cells.contains(&thunk2.borrow().addr()));
        assert!(objects.escaped.contains(&next.borrow().id()));
        assert!(objects.published.contains(pure_sibling.borrow()));
        assert!(!objects.escaped.contains(&pure_sibling.borrow().id()));

        // Under `ALLOW_REFS = false`, an unescaped thunk capturing a mutable `ST.Ref` is rejected
        // WITHOUT escaping the thunk.
        let rf = Obj::new_cell(Obj::scalar(0));
        let bad_thunk = Obj::new_thunk_in(Obj::ctor(0, [rf.clone()], 0), 9);
        let with_bad_thunk = Obj::ctor(0, [Obj::string("entries2"), bad_thunk.clone()], 0);
        assert_eq!(objects.escaped_delta::<false>(with_bad_thunk.borrow(), next.borrow(), &mut images), None);
        assert_eq!(bad_thunk.borrow().cell_context(), 9);
        assert!(!objects.escaped_cells.contains(&bad_thunk.borrow().addr()));

        // Under `ALLOW_REFS = true`, a tracked escaped `ST.Ref` captured by a new thunk escapes into
        // `escaped_ref_cells` / `escaped_with_refs` (never `escaped` / `escaped_cells`).
        rf.borrow().escape_cell(Some(Obj::scalar(0)), Some(Obj::scalar(0)));
        objects.note_escaped_ref_cell(rf.borrow().addr());
        let prior_ref = Obj::ctor(0, [rf.clone(), Obj::string("r0")], 0);
        objects.escaped_with_refs.insert(Root::of(prior_ref.borrow()));
        let ref_thunk = Obj::new_thunk_in(Obj::ctor(0, [rf.clone()], 0), 9);
        let next_ref = Obj::ctor(0, [rf.clone(), ref_thunk.clone()], 0);
        assert_eq!(objects.escaped_delta::<true>(next_ref.borrow(), prior_ref.borrow(), &mut images), Some(DeltaClass::EscapedRef));
        objects.verify_escaped_graph(next_ref.borrow(), true, false, &mut images);
        assert_eq!(ref_thunk.borrow().cell_context(), ESCAPED_CONTEXT);
        assert!(objects.escaped_ref_cells.contains(&ref_thunk.borrow().addr()));
        assert!(!objects.escaped_cells.contains(&ref_thunk.borrow().addr()));
        assert!(objects.escaped_with_refs.contains(&next_ref.borrow().id()));
        assert!(!objects.escaped.contains(&next_ref.borrow().id()));

        // A completed, converted-but-unstable task holding an unescaped `ST.Ref` must be rejected.
        let owner = 19usize;
        let bad_task = Obj::pending_task(Obj::scalar(0), owner);
        let task_ref = Obj::new_cell(Obj::scalar(0));
        bad_task.borrow().task_publish(task_ref.clone());
        bad_task.borrow().convert_task_result(owner, task_ref, false);
        let with_bad_task = Obj::ctor(0, [thunk2.clone(), bad_task], 0);
        assert_eq!(objects.escaped_delta::<false>(with_bad_task.borrow(), next.borrow(), &mut images), None);

        // A pure replacement over an escaped prior certifies the root directly in `published`.
        let pure_root = Obj::ctor(0, [Obj::string("pure-a"), Obj::string("pure-b")], 0);
        assert_eq!(objects.escaped_delta::<false>(pure_root.borrow(), next.borrow(), &mut images), Some(DeltaClass::Pure));
        objects.verify_escaped_graph(pure_root.borrow(), false, true, &mut images);
        assert!(objects.published.contains(pure_root.borrow()));
        assert!(!objects.escaped.contains(&pure_root.borrow().id()));

        // PHashMap split (`Entry.entry -> Entry.ref -> Node.entries -> Array`) keeps `prior` aligned.
        let val0 = Obj::ctor(0, [thunk2.clone()], 0);
        let entry0 = Obj::ctor(0, [Obj::string("k0"), val0], 0);
        let map0 = Obj::ctor(0, [Obj::array([entry0.clone()].into_iter())], 0);
        objects.escaped.insert(Root::of(map0.borrow()));
        let entry1 = Obj::ctor(0, [Obj::string("k1"), Obj::string("v1")], 0);
        let inner = Obj::ctor(0, [Obj::array([entry0, entry1].into_iter())], 0);
        let ref_entry = Obj::ctor(1, [inner], 0);
        let map1 = Obj::ctor(0, [Obj::array([ref_entry].into_iter())], 0);
        assert_eq!(objects.escaped_delta::<false>(map1.borrow(), map0.borrow(), &mut images), Some(DeltaClass::EscapedThunk));
        assert!(objects.escaped.contains(&map1.borrow().id()));
    }

    #[test]
    fn immutable_fresh_tail_loops_deep_exclusive_chains_and_preserves_siblings() {
        let mut published = Published::default();
        let mut images = super::super::ImageRanges::default();
        let mut persistent = super::super::persistent::Persistent::default();

        // Deep exclusive (`rc == 1`) chain of 3,000 nodes classifies without hitting depth limit.
        let mut chain = Obj::string("tail");
        for _ in 0..3000 {
            chain = Obj::ctor(0, [Obj::scalar(1), chain], 0);
        }
        assert!(published.immutable::<false>(chain.borrow(), Ref::scalar(0), &mut images, &mut persistent));
        assert!(published.nodes.contains(&chain.borrow().id()));

        // A shared pure tail after an earlier mutable sibling inside an exclusive node is still indexed,
        // while the overall walk returns false.
        let tail = Obj::ctor(0, [Obj::string("pure-tail"), Obj::scalar(1), Obj::scalar(2)], 0);
        let tail_id = tail.borrow().id();
        let inner = Obj::ctor(0, [Obj::new_cell(Obj::scalar(0)), tail.clone()], 0);
        let root = Obj::ctor(0, [Obj::scalar(0), inner], 0);
        assert!(!published.immutable::<false>(root.borrow(), Ref::scalar(0), &mut images, &mut persistent));
        assert!(!published.nodes.contains(&root.borrow().id()));
        assert!(published.nodes.contains(&tail_id));

        // A shared pure sibling before a mutable last field is also indexed, and a scalar last field
        // returns the accumulated `tail_ok` from earlier siblings.
        let head = Obj::ctor(0, [Obj::string("pure-head"), Obj::scalar(1), Obj::scalar(2)], 0);
        let head_id = head.borrow().id();
        let inner2 = Obj::ctor(0, [head.clone(), Obj::new_cell(Obj::scalar(0))], 0);
        let root2 = Obj::ctor(0, [inner2, Obj::scalar(7)], 0);
        assert!(!published.immutable::<false>(root2.borrow(), Ref::scalar(0), &mut images, &mut persistent));
        assert!(!published.nodes.contains(&root2.borrow().id()));
        assert!(published.nodes.contains(&head_id));
    }
}
