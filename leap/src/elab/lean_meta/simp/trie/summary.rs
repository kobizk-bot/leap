//! Rust fast path for Lean 4.37's `registerSimpleScopedEnvExtensionWithSummaries`
//! (`SimpModuleSummary.addImported` and `InstanceModuleSummary.addImported`) and
//! `DiscrTree.ofModuleRoots` / `DiscrTree.mergeTries`.
#![forbid(unsafe_code)]
use super::map::{DiscrKeyKey, MapKey, NameKey, OriginKey, empty, origin_quick_cmp};
use super::{Value, InstanceEntry, SimpTheorem, key_cmp_typed, key_eq_typed};
use super::super::H;
use crate::core::Core;
use crate::elab::lean_meta::env::{self, State, realize};
use crate::elab::lean_meta::phm;
use lean_rt::containers::ConcreteDiscrTrie;
use lean_rt::interp::{Host, R, Rt, Trap};
use lean_rt::obj::{Any, ESCAPED_CONTEXT, Obj, Ref};
use lean_rt::view::{Array, Nat, Prod};
use lean_rt::views::{self as lean, DiscrKey, DiscrTrie};
use rustc_hash::{FxHashMap, FxHashSet};
use smallvec::SmallVec;
use std::convert::Infallible;

/// Verified Lean 4.37 function IDs for `registerSimpleScopedEnvExtensionWithSummaries` and the
/// specialized `DiscrTree.mergeGroup` closures of `SimpModuleSummary` and `InstanceModuleSummary`.
#[derive(Clone, Copy)]
pub(in crate::elab::lean_meta) struct SummaryMergeFns {
    pub(in crate::elab::lean_meta) with_summaries_lam: u32,
    pub(in crate::elab::lean_meta) simp_add_imported: u32,
    pub(in crate::elab::lean_meta) simp_add_imported_boxed: u32,
    pub(in crate::elab::lean_meta) inst_add_imported: u32,
    pub(in crate::elab::lean_meta) inst_add_imported_boxed: u32,
    pub(in crate::elab::lean_meta) simp_merge_group_lam: u32,
    pub(in crate::elab::lean_meta) inst_merge_group_lam: u32,
    pub(in crate::elab::lean_meta) scoped_insert: u32,
}

impl SummaryMergeFns {
    pub(in crate::elab::lean_meta) fn lookup<C: Core>(rt: &Rt<H<C>>) -> Option<Self> {
        Some(Self {
            with_summaries_lam: rt.find_str("Lean.registerSimpleScopedEnvExtensionWithSummaries._redArg._lam_3._boxed")?,
            simp_add_imported: rt.find_str("Lean.Meta.SimpModuleSummary.addImported")?,
            simp_add_imported_boxed: rt.find_str("Lean.Meta.SimpModuleSummary.addImported._boxed")?,
            inst_add_imported: rt.find_str("Lean.Meta.InstanceModuleSummary.addImported")?,
            inst_add_imported_boxed: rt.find_str("Lean.Meta.InstanceModuleSummary.addImported._boxed")?,
            simp_merge_group_lam: rt.find_str(
                "_private.Lean.Meta.DiscrTree.Basic.0.Lean.Meta.DiscrTree.mergeGroup._at_.Lean.Meta.DiscrTree.ofModuleRoots._at_.Lean.Meta.SimpModuleSummary.addImported.spec_8.spec_13._lam_0",
            )?,
            inst_merge_group_lam: rt.find_str(
                "_private.Lean.Meta.DiscrTree.Basic.0.Lean.Meta.DiscrTree.mergeGroup._at_.Lean.Meta.DiscrTree.ofModuleRoots._at_.Lean.Meta.InstanceModuleSummary.addImported.spec_2.spec_3._lam_0",
            )?,
            scoped_insert: rt.find_str("Lean.ScopedEnvExtension.ScopedEntries.insert")?,
        })
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(in crate::elab::lean_meta) enum SummaryKind {
    Simp,
    Instance,
}

#[inline]
fn hash_addrs(addrs: &[usize]) -> u64 {
    let mut h: u64 = addrs.len() as u64;
    for &a in addrs {
        h = h.rotate_left(5) ^ (a as u64);
        h = h.wrapping_mul(0x517c_c1b7_2722_0a95);
    }
    h
}

/// Strictly bounded LRU of final per-module summary artifacts keyed by the exact sequence of
/// persistent input array addresses. Only final module results enter this LRU (never intermediate
/// fold prefixes), preventing both unbounded cache growth and `SMap` CoW copies during folding.
struct BoundedSeqLru<V> {
    entries: Vec<(u64, Vec<usize>, V)>,
}

impl<V> Default for BoundedSeqLru<V> {
    fn default() -> Self {
        Self { entries: Vec::new() }
    }
}

impl<V> BoundedSeqLru<V> {
    fn get(&mut self, hash: u64, addrs: &[usize]) -> Option<&V> {
        let pos = self.entries.iter().position(|(h, k, _)| *h == hash && k.as_slice() == addrs)?;
        if pos + 1 < self.entries.len() {
            let item = self.entries.remove(pos);
            self.entries.push(item);
        }
        self.entries.last().map(|(_, _, v)| v)
    }

    fn insert(&mut self, hash: u64, addrs: Vec<usize>, val: V) {
        if let Some(pos) = self.entries.iter().position(|(h, k, _)| *h == hash && k.as_slice() == addrs.as_slice()) {
            self.entries.remove(pos);
        } else if self.entries.len() >= MAX_CACHED_FINAL_PER_SLOT {
            self.entries.remove(0);
        }
        self.entries.push((hash, addrs, val));
    }
}

/// Small zygote-only table of persistent (`lasting`) prefix checkpoints (at most `MAX_PREFIXES`
/// per warmed extension), read-only in forked lanes.
struct ZygotePrefixes<V> {
    entries: Vec<(Vec<usize>, V)>,
}

impl<V> Default for ZygotePrefixes<V> {
    fn default() -> Self {
        Self { entries: Vec::new() }
    }
}

impl<V> ZygotePrefixes<V> {
    fn longest_prefix(&self, addrs: &[usize]) -> Option<(usize, &V)> {
        let mut best: Option<(usize, &V)> = None;
        for (pref, val) in &self.entries {
            if addrs.starts_with(pref.as_slice()) && best.is_none_or(|(len, _)| pref.len() > len) {
                best = Some((pref.len(), val));
            }
        }
        best
    }

    fn insert(&mut self, addrs: Vec<usize>, val: V) {
        if self.entries.iter().any(|(p, _)| p == &addrs) {
            return;
        }
        self.entries.push((addrs, val));
    }
}

/// Persistent zygote-warmed `DiscrTree.ofModuleRoots` prefix (`root` + per-key trie lists),
/// shared read-only across forked lanes so each module only folds its small non-prefix tail.
pub(in crate::elab::lean_meta) struct SummaryDiscrPrefix {
    root: State,
    /// Key hash -> `(first_seen_key, tries_in_order)` for all root keys in this prefix.
    groups: FxHashMap<u64, SmallVec<[(Obj<DiscrKey>, SmallVec<[Obj; 2]>); 1]>>,
    pure: bool,
}

impl SummaryDiscrPrefix {
    fn lookup_tries(&self, key: Ref<'_, DiscrKey>, hash: u64) -> Option<(Ref<'_, DiscrKey>, &[Obj])> {
        let bucket = self.groups.get(&hash)?;
        for (k, tries) in bucket {
            if key_eq_typed(k.borrow(), key) {
                return Some((k.borrow(), tries.as_slice()));
            }
        }
        None
    }
}

pub(in crate::elab::lean_meta) struct CachedSummaryTree {
    pub(in crate::elab::lean_meta) tree: State,
    pub(in crate::elab::lean_meta) thunks: Vec<Obj>,
    pub(in crate::elab::lean_meta) pure: bool,
}

const MAX_CACHED_FINAL_PER_SLOT: usize = 4;

/// Caches for `registerSimpleScopedEnvExtensionWithSummaries` (`SimpModuleSummary` and
/// `InstanceModuleSummary`). All lane caches are strictly bounded to [`MAX_CACHED_FINAL_PER_SLOT`]
/// final entries per extension/slot, and zygote prefix tables are populated only during pre-fork
/// warming.
#[derive(Default)]
pub(in crate::elab::lean_meta) struct SummaryImportCache {
    /// Persistent `.olean` `ext` entry array address -> whether it contains any `.scoped` entry (`tag != 0`).
    has_scoped: FxHashMap<usize, bool>,
    /// Empty `ScopedEntries` object obtained once from `ScopedEnvExtension.mkInitial`.
    empty_scoped: Option<State>,
    /// Zygote-warmed persistent `ScopedEntries` prefixes by `ext_idx`.
    scoped_prefixes: FxHashMap<usize, ZygotePrefixes<State>>,
    /// Bounded LRU of final `ScopedEntries` by `ext_idx`.
    scoped_final: FxHashMap<usize, BoundedSeqLru<State>>,
    /// Zygote-warmed persistent `ImportedDeclKeyedMap.foreign` prefixes by `ext_idx`.
    foreign_prefixes: FxHashMap<usize, ZygotePrefixes<State>>,
    /// Bounded LRU of final `ImportedDeclKeyedMap.foreign` maps by `ext_idx`.
    foreign_final: FxHashMap<usize, BoundedSeqLru<State>>,
    /// Zygote-warmed persistent `(toUnfold, toUnfoldThms)` prefixes by `ext_idx`.
    simp_rest_prefixes: FxHashMap<usize, ZygotePrefixes<(State, State)>>,
    /// Bounded LRU of final `(toUnfold, toUnfoldThms)` pairs by `ext_idx`.
    simp_rest_final: FxHashMap<usize, BoundedSeqLru<(State, State)>>,
    /// Zygote-warmed persistent `DiscrTree` prefixes by `(ext_idx, slot)`.
    discr_prefixes: FxHashMap<(usize, u8), ZygotePrefixes<std::rc::Rc<SummaryDiscrPrefix>>>,
    /// Bounded LRU of final `DiscrTree`s by `(ext_idx, slot)` (`slot` 0 = `pre` / `discrTree`, `slot` 1 = `post`).
    trees: FxHashMap<(usize, u8), BoundedSeqLru<CachedSummaryTree>>,
}

impl SummaryImportCache {
    fn has_scoped_entry(&mut self, arr: Ref<'_>) -> bool {
        if arr.is_persistent() {
            let addr = arr.addr();
            if let Some(&has) = self.has_scoped.get(&addr) {
                return has;
            }
            let has = (0..arr.array_size()).any(|k| arr.array_get(k).obj_tag() != 0);
            self.has_scoped.insert(addr, has);
            has
        } else {
            (0..arr.array_size()).any(|k| arr.array_get(k).obj_tag() != 0)
        }
    }
}

/// Construct a lazy `DiscrTree.mergeGroup` thunk marked task-shared before first use so
/// `force_shared_thunk` saves/restores heartbeats uniformly across cold, cached, zygote, and
/// nested merges (matching Lean 4.37's task-spawned `importModulesCore` / `lean_thunk_get_core`).
#[inline]
fn mk_merge_thunk<V: Value>(
    merge_group_lam: u32,
    g_arr: Obj<Array<DiscrTrie<V::Lean>>>,
    cell_ctx: usize,
) -> Obj {
    let mut slot = Some(g_arr.erase());
    let closure = Obj::closure_from_fn(merge_group_lam, 2, 1, |_| slot.take().expect("single arg"));
    let thunk = Obj::new_thunk_in(closure, cell_ctx);
    thunk.borrow().mark_task_shared();
    thunk
}

#[derive(Clone, Copy)]
struct DiscrKeyRef<'a>(Ref<'a, DiscrKey>);

impl PartialEq for DiscrKeyRef<'_> {
    #[inline]
    fn eq(&self, other: &Self) -> bool {
        key_eq_typed(self.0, other.0)
    }
}
impl Eq for DiscrKeyRef<'_> {}
impl std::hash::Hash for DiscrKeyRef<'_> {
    #[inline]
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        state.write_u64(DiscrKeyKey::hash_key(self.0));
    }
}

#[inline]
fn is_empty_phm<K, V>(node: Ref<'_, lean::PersistentHashMap<K, V>>) -> bool {
    match node.view() {
        lean::PhmNodeView::Entries(n) => n.es().iter().all(|e| matches!(e.view(), lean::PhmEntryView::Null)),
        lean::PhmNodeView::Collision(c) => c.ks().is_empty(),
    }
}

/// Insert `(key, val)` into `node`, preserving `DiscrTree.ofModuleRoots`'s exact collision-node
/// order by moving an updated existing key to the end of its collision node (keeping the existing
/// first-seen key object, matching `groupByKey`).
fn phm_insert_move_to_end<V>(
    node: Obj<lean::DiscrTree<V>>,
    hash: u64,
    depth: u64,
    key: Obj<DiscrKey>,
    val: Obj<DiscrTrie<V>>,
) -> Obj<lean::DiscrTree<V>> {
    if let lean::PhmNodeView::Collision(c) = node.borrow().view() {
        let found = c.ks().iter().position(|old| DiscrKeyKey::eq_key(key.borrow(), old));
        if let Some(j) = found {
            let lean::PhmNodeMut::Collision(mut c) = node.into_mut() else { unreachable!("a collision") };
            let (ks, vs) = (c.replace_ks(Obj::empty()), c.replace_vs(Obj::empty()));
            let (ks, old_key) = ks.remove(j);
            let (vs, old_val) = vs.remove(j);
            drop(old_val);
            c.set_ks(ks.push(old_key));
            c.set_vs(vs.push(val));
            return c.into_obj();
        }
        return phm::phm_insert(&mut DiscrKeyKey, node, hash, depth, key, val)
            .unwrap_or_else(|never| match never {});
    }
    let j = (hash & 31) as usize;
    let mode = {
        let lean::PhmNodeView::Entries(n) = node.borrow().view() else { unreachable!("entries") };
        match n.es().get(j).expect("phm slot").view() {
            lean::PhmEntryView::Ref(_) => 2u8,
            lean::PhmEntryView::Entry(e) if DiscrKeyKey::eq_key(key.borrow(), e.key()) => 1u8,
            _ => 0u8,
        }
    };
    if mode == 0 {
        return phm::phm_insert(&mut DiscrKeyKey, node, hash, depth, key, val)
            .unwrap_or_else(|never| match never {});
    }
    let lean::PhmNodeMut::Entries(mut n) = node.into_mut() else { unreachable!("entries") };
    n.update_es(|mut entries| {
        entries.update(j, |entry| match entry.into_mut() {
            lean::PhmEntryMut::Entry(mut e) => {
                // Keep the existing first-seen key (matching `groupByKey`).
                e.set_val(val);
                e.into_obj()
            }
            lean::PhmEntryMut::Ref(mut r) => {
                r.update_node(|child| phm_insert_move_to_end(child, hash >> 5, depth + 1, key, val));
                r.into_obj()
            }
            lean::PhmEntryMut::Null => unreachable!("checked above"),
        });
        entries
    });
    n.into_obj()
}

/// Extend a warmed `SummaryDiscrPrefix` with `tail_arrays`, touching only the keys present in the
/// tail while reproducing the exact bit-for-bit `PHashMap` structure of `DiscrTree.ofModuleRoots`.
fn of_module_roots_extend<C: Core, V: Value>(
    rt: &mut Rt<H<C>>,
    prefix: &SummaryDiscrPrefix,
    tail_arrays: &[Ref<'_, Array<Prod<DiscrKey, DiscrTrie<V::Lean>>>>],
    merge_group_lam: u32,
    escaped_safe: bool,
) -> (Obj<lean::DiscrTree<V::Lean>>, Vec<Obj>) {
    let mut idx: FxHashMap<DiscrKeyRef<'_>, u32> = FxHashMap::default();
    let mut groups: Vec<(Ref<'_, DiscrKey>, SmallVec<[Ref<'_, DiscrTrie<V::Lean>>; 2]>, u32)> = Vec::new();
    let mut pos: u32 = 0;
    for &arr in tail_arrays {
        for pair in arr.iter() {
            let k = pair.fst();
            let t = pair.snd();
            if let Some(&gi) = idx.get(&DiscrKeyRef(k)) {
                let g = &mut groups[gi as usize];
                g.1.push(t);
                g.2 = pos;
            } else {
                let gi = groups.len() as u32;
                idx.insert(DiscrKeyRef(k), gi);
                let mut v = SmallVec::new();
                v.push(t);
                groups.push((k, v, pos));
            }
            pos = pos.wrapping_add(1);
        }
    }
    groups.sort_unstable_by_key(|g| g.2);
    let cell_ctx = if escaped_safe { ESCAPED_CONTEXT } else { *<H<C> as Host>::cell_context(rt) };
    let mut root: Obj<lean::DiscrTree<V::Lean>> = prefix.root.clone().into_obj().downcast().expect("prefix DiscrTree");
    let mut thunks: Vec<Obj> = Vec::new();
    for (k, tail_tries, _) in groups {
        let h = DiscrKeyKey::hash_key(k);
        let (key_obj, val) = if let Some((first_k, pref_tries)) = prefix.lookup_tries(k, h) {
            let total_len = pref_tries.len() + tail_tries.len();
            debug_assert!(total_len >= 2);
            let mut all = Vec::with_capacity(total_len);
            for pt in pref_tries {
                all.push(pt.clone().downcast::<DiscrTrie<V::Lean>>().expect("prefix trie"));
            }
            for tt in tail_tries {
                all.push(tt.to_owned());
            }
            let g_arr = Obj::<Array<DiscrTrie<V::Lean>>>::array_of(all.into_iter());
            let thunk = mk_merge_thunk::<V>(merge_group_lam, g_arr, cell_ctx);
            if escaped_safe {
                thunks.push(thunk.clone());
            }
            (first_k.to_owned(), Obj::<DiscrTrie<V::Lean>>::lazy(thunk))
        } else if tail_tries.len() == 1 {
            (k.to_owned(), tail_tries[0].to_owned())
        } else {
            let g_arr = Obj::<Array<DiscrTrie<V::Lean>>>::array_of(tail_tries.into_iter().map(Ref::to_owned));
            let thunk = mk_merge_thunk::<V>(merge_group_lam, g_arr, cell_ctx);
            if escaped_safe {
                thunks.push(thunk.clone());
            }
            (k.to_owned(), Obj::<DiscrTrie<V::Lean>>::lazy(thunk))
        };
        root = phm_insert_move_to_end(root, h, 1, key_obj, val);
    }
    (root, thunks)
}

/// Certify every uncertified internal `PhmNode` (and its `entries` array, `PhmEntry::Ref` children,
/// and `Trie::lazy` leaves) bottom-up into `Objects::escaped` (or `Published` if `pure`), so
/// subsequent `ScopeOp` / attribute `copy_delta` walks stop in O(1) on every untouched HAMT subtree.
fn certify_phm_spine<C: Core, V: lean_rt::obj::Erasable>(rt: &mut Rt<H<C>>, node: Ref<'_, lean::DiscrTree<V>>, pure: bool) {
    let r = node.erase();
    if r.is_scalar() || r.is_persistent() || realize::is_certified(rt, r) {
        return;
    }
    if !pure && realize::is_escaped(rt, r) {
        return;
    }
    match node.view() {
        lean::PhmNodeView::Entries(n) => {
            let es = n.es();
            for e in es.iter() {
                match e.view() {
                    lean::PhmEntryView::Null => {}
                    lean::PhmEntryView::Ref(rf) => {
                        certify_phm_spine(rt, rf.node(), pure);
                        if pure {
                            realize::certify_pure_root(rt, e.erase());
                        } else {
                            realize::certify_escaped(rt, e.erase());
                        }
                    }
                    lean::PhmEntryView::Entry(en) => {
                        if !pure {
                            let val = en.val().erase();
                            if !val.is_scalar() && !val.is_persistent() && val.obj_tag() == 2 {
                                realize::certify_escaped(rt, val);
                            }
                        }
                    }
                }
            }
            if pure {
                realize::certify_pure_root(rt, es.erase());
            } else {
                realize::certify_escaped(rt, es.erase());
            }
        }
        lean::PhmNodeView::Collision(c) => {
            if !pure {
                for v in c.vs().iter() {
                    let vr = v.erase();
                    if !vr.is_scalar() && !vr.is_persistent() && vr.obj_tag() == 2 {
                        realize::certify_escaped(rt, vr);
                    }
                }
            }
        }
    }
    if pure {
        realize::certify_pure_root(rt, r);
    } else {
        realize::certify_escaped(rt, r);
    }
}

/// Build `DiscrTree.ofModuleRoots mods` directly in Rust, preserving Lean 4.37's exact root-key
/// last-occurrence insertion order (and therefore exact `PHashMap` collision-node iteration order).
fn of_module_roots<C: Core, V: Value>(
    rt: &mut Rt<H<C>>,
    root_arrays: &[Ref<'_, Array<Prod<DiscrKey, DiscrTrie<V::Lean>>>>],
    merge_group_lam: u32,
    escaped_safe: bool,
) -> (Obj<lean::DiscrTree<V::Lean>>, Vec<Obj>) {
    let mut idx: FxHashMap<DiscrKeyRef<'_>, u32> = FxHashMap::default();
    let mut groups: Vec<(Ref<'_, DiscrKey>, SmallVec<[Ref<'_, DiscrTrie<V::Lean>>; 2]>, u32)> = Vec::new();
    let mut pos: u32 = 0;
    for &arr in root_arrays {
        for pair in arr.iter() {
            let k = pair.fst();
            let t = pair.snd();
            if let Some(&gi) = idx.get(&DiscrKeyRef(k)) {
                let g = &mut groups[gi as usize];
                g.1.push(t);
                g.2 = pos;
            } else {
                let gi = groups.len() as u32;
                idx.insert(DiscrKeyRef(k), gi);
                let mut v = SmallVec::new();
                v.push(t);
                groups.push((k, v, pos));
            }
            pos = pos.wrapping_add(1);
        }
    }
    groups.sort_unstable_by_key(|g| g.2);
    let cell_ctx = if escaped_safe { ESCAPED_CONTEXT } else { *<H<C> as Host>::cell_context(rt) };
    let mut root = empty::<DiscrKey, DiscrTrie<V::Lean>>();
    let mut thunks: Vec<Obj> = Vec::new();
    for (k, tries, _) in groups {
        let val = if tries.len() == 1 {
            tries[0].to_owned()
        } else {
            let g_arr = Obj::<Array<DiscrTrie<V::Lean>>>::array_of(tries.into_iter().map(Ref::to_owned));
            let thunk = mk_merge_thunk::<V>(merge_group_lam, g_arr, cell_ctx);
            if escaped_safe {
                thunks.push(thunk.clone());
            }
            Obj::<DiscrTrie<V::Lean>>::lazy(thunk)
        };
        let h = DiscrKeyKey::hash_key(k);
        root = phm::phm_insert(&mut DiscrKeyKey, root, h, 1, k.to_owned(), val)
            .unwrap_or_else(|never| match never {});
    }
    (root, thunks)
}

/// Re-register all non-persistent `Thunk` cells reachable from a cached `DiscrTree`'s top-level
/// `mergeGroup` thunks into the current module's `Objects::escaped_cells`. Returns `false` if any
/// forced trie reached a non-escaped or non-task-shared thunk or unexpected object shape.
fn re_register_cached_thunks<C: Core>(rt: &mut Rt<H<C>>, thunks: &[Obj]) -> bool {
    let mut work: Vec<Obj> = Vec::new();
    let mut seen: FxHashSet<usize> = FxHashSet::default();
    for thunk in thunks {
        let r = thunk.borrow();
        if r.ref_count() <= 0 {
            continue;
        }
        if r.cell_context() != ESCAPED_CONTEXT || !r.is_task_shared_cell() {
            return false;
        }
        realize::note_escaped_cell(rt, r.addr());
        if let Some(val) = r.thunk_value_owned() {
            work.push(val);
        }
    }
    while let Some(node) = work.pop() {
        let r = node.borrow();
        if r.is_scalar() || !seen.insert(r.addr()) || realize::is_certified(rt, r) {
            continue;
        }
        match r.obj_tag() {
            // `DiscrTree.Trie.chain (key : Key) (child : Trie α)`
            0 => {
                let child = r.field(1);
                if !child.is_scalar() && !realize::is_certified(rt, child) {
                    work.push(child.to_owned());
                }
            }
            // `DiscrTree.Trie.node (vs : Array α) (children : Array (Key × Trie α))`
            1 => {
                let children = r.field(1);
                for k in 0..children.array_size() {
                    let pair = children.array_get(k);
                    let child = pair.field(1);
                    if !child.is_scalar() && !realize::is_certified(rt, child) {
                        work.push(child.to_owned());
                    }
                }
            }
            // `DiscrTree.Trie.lazy (t : Thunk (Trie α))`
            2 => {
                let t = r.field(0);
                if t.ref_count() <= 0 {
                    continue;
                }
                if t.cell_context() != ESCAPED_CONTEXT || !t.is_task_shared_cell() {
                    return false;
                }
                realize::note_escaped_cell(rt, t.addr());
                if let Some(val) = t.thunk_value_owned() {
                    work.push(val);
                }
            }
            // `DiscrTree.Trie.suffix (keys : Array Key) (i : Nat) (v : α)` — pure immutable.
            3 => {}
            _ => return false,
        }
    }
    true
}

/// Rust port of Lean 4.37's `DiscrTree.mergeTries` (specialized to `SimpTheorem` and
/// `InstanceEntry`). Returns `Ok(None)` if an unexpected `.lazy` input trie is encountered so the
/// caller falls back to Lean.
fn merge_tries_rust<C: Core, V: Value>(
    rt: &mut Rt<H<C>>,
    ts: Obj<Array<DiscrTrie<V::Lean>>>,
    merge_group_lam: u32,
) -> R<Option<Obj<DiscrTrie<V::Lean>>>> {
    let all_certified = !lean_rt::obj::global_has_impure()
        && ts.borrow().iter().all(|t| realize::is_certified(rt, t.erase()));

    let mut vs: Option<Obj<Array<V::Lean>>> = None;
    let mut owned_keys: Vec<Obj<DiscrKey>> = Vec::new();
    let mut group_tries: Vec<SmallVec<[Obj<DiscrTrie<V::Lean>>; 2]>> = Vec::new();
    // Map from key hash/eq (indexing into `owned_keys`) -> group index.
    let mut key_buckets: FxHashMap<u64, SmallVec<[u32; 2]>> = FxHashMap::default();

    let push_child = |k: Ref<'_, DiscrKey>,
                      child: Obj<DiscrTrie<V::Lean>>,
                      owned_keys: &mut Vec<Obj<DiscrKey>>,
                      group_tries: &mut Vec<SmallVec<[Obj<DiscrTrie<V::Lean>>; 2]>>,
                      key_buckets: &mut FxHashMap<u64, SmallVec<[u32; 2]>>| {
        let h = DiscrKeyKey::hash_key(k);
        if let Some(bucket) = key_buckets.get(&h) {
            for &gi in bucket {
                if key_eq_typed(owned_keys[gi as usize].borrow(), k) {
                    group_tries[gi as usize].push(child);
                    return;
                }
            }
        }
        let gi = owned_keys.len() as u32;
        owned_keys.push(k.to_owned());
        let mut v = SmallVec::new();
        v.push(child);
        group_tries.push(v);
        key_buckets.entry(h).or_default().push(gi);
    };

    let merge_val = |rt: &mut Rt<H<C>>, vs: &mut Option<Obj<Array<V::Lean>>>, v: Ref<'_, V::Lean>| -> R<()> {
        match vs {
            None => {
                *vs = Some(Obj::array_of([v.to_owned()].into_iter()));
            }
            Some(arr) => {
                let mut found = None;
                for (j, old) in arr.borrow().iter().enumerate() {
                    if V::eq(rt, v, old)? {
                        found = Some(j);
                        break;
                    }
                }
                let taken = std::mem::replace(arr, Obj::empty());
                *arr = if let Some(j) = found {
                    taken.set(j, v.to_owned())
                } else {
                    taken.push(v.to_owned())
                };
            }
        }
        Ok(())
    };

    for t in ts.borrow().iter() {
        match t.try_concrete().expect("a concrete trie node") {
            ConcreteDiscrTrie::Chain { key, child } => {
                push_child(key, child.to_owned(), &mut owned_keys, &mut group_tries, &mut key_buckets);
            }
            ConcreteDiscrTrie::Node { vs: tvs, children } => {
                if !tvs.is_empty() {
                    if vs.is_none() {
                        vs = Some(tvs.to_owned());
                    } else {
                        for v in tvs.iter() {
                            merge_val(rt, &mut vs, v)?;
                        }
                    }
                }
                for pair in children.iter() {
                    push_child(pair.fst(), pair.snd().to_owned(), &mut owned_keys, &mut group_tries, &mut key_buckets);
                }
            }
            ConcreteDiscrTrie::Suffix { keys, i, v } => {
                let idx = i.to_machine::<usize>().unwrap_or(usize::MAX);
                if idx < keys.len() {
                    let k = keys.get(idx).expect("suffix key");
                    let next_suffix = Obj::<DiscrTrie<V::Lean>>::suffix(
                        keys.to_owned(),
                        Obj::<Nat>::of_u64((idx + 1) as u64),
                        v.to_owned(),
                    );
                    if all_certified {
                        realize::certify_pure_root(rt, next_suffix.borrow().erase());
                    }
                    push_child(k, next_suffix, &mut owned_keys, &mut group_tries, &mut key_buckets);
                } else {
                    merge_val(rt, &mut vs, v)?;
                }
            }
            ConcreteDiscrTrie::Lazy { .. } => return Ok(None),
        }
    }

    let mut order: Vec<usize> = (0..owned_keys.len()).collect();
    order.sort_unstable_by(|&a, &b| key_cmp_typed(owned_keys[a].borrow(), owned_keys[b].borrow()));

    let cell_ctx = if all_certified { ESCAPED_CONTEXT } else { *<H<C> as Host>::cell_context(rt) };
    let mut has_thunks = false;
    let mut cs: Vec<Obj<Prod<DiscrKey, DiscrTrie<V::Lean>>>> = Vec::with_capacity(order.len());
    for gi in order {
        let k = owned_keys[gi].clone();
        let tries = std::mem::take(&mut group_tries[gi]);
        let child = if tries.len() == 1 {
            tries.into_iter().next().expect("single trie")
        } else {
            let g_arr = Obj::<Array<DiscrTrie<V::Lean>>>::array_of(tries.into_iter());
            let thunk = mk_merge_thunk::<V>(merge_group_lam, g_arr, cell_ctx);
            if all_certified {
                realize::note_escaped_cell(rt, thunk.borrow().addr());
                has_thunks = true;
            }
            Obj::<DiscrTrie<V::Lean>>::lazy(thunk)
        };
        cs.push(Obj::<Prod<DiscrKey, DiscrTrie<V::Lean>>>::pair(k, child));
    }

    let vs_arr = vs.unwrap_or_else(Obj::empty);
    let out = if vs_arr.borrow().is_empty() && cs.len() == 1 {
        let pair = cs.into_iter().next().expect("single child");
        let (k, child) = (pair.borrow().fst().to_owned(), pair.borrow().snd().to_owned());
        Obj::<DiscrTrie<V::Lean>>::chain(k, child)
    } else {
        Obj::<DiscrTrie<V::Lean>>::node(vs_arr, Obj::array_of(cs.into_iter()))
    };
    if all_certified && !lean_rt::obj::global_has_impure() {
        if has_thunks {
            realize::certify_escaped(rt, out.borrow().erase());
        } else {
            realize::certify_pure_root(rt, out.borrow().erase());
        }
    }
    Ok(Some(out))
}

fn imported_origin_contains<C: Core>(
    rt: &mut Rt<H<C>>,
    consts: Ref<'_>,
    owned_keys: Ref<'_, Array<Array<lean::SimpOrigin>>>,
    foreign: Ref<'_, lean::PersistentHashMap<lean::SimpOrigin, Any>>,
    origin: Ref<'_, lean::SimpOrigin>,
) -> R<bool> {
    let h = OriginKey::hash_key(origin);
    if phm::phm_find(foreign, h, |k| Ok::<_, Infallible>(OriginKey::eq_key(k, origin)))
        .unwrap_or_else(|never| match never {})
        .is_some()
    {
        return Ok(true);
    }
    if owned_keys.is_empty() {
        return Ok(false);
    }
    let Some(i) = env::imported_consts_mod_idx_ref(rt, consts, OriginKey::name(origin))? else {
        return Ok(false);
    };
    let Some(ks) = owned_keys.get(i) else { return Ok(false) };
    let n = ks.len();
    if n == 0 {
        return Ok(false);
    }
    Ok(ks.bin_search(0, n - 1, |k| origin_quick_cmp(k, origin)).is_some())
}

/// Fold `.scoped` entries from `ext_entries` (in module order) into `ScopedEntries`.
/// Never retains or certifies intermediate `ScopedEntries` states (whose stage-1 `Std.HashMap`
/// would CoW-copy on every step); instead folds in place from the longest persistent zygote
/// prefix and caches only the final result in a bounded 4-entry LRU.
fn build_scoped_entries<C: Core>(
    rt: &mut Rt<H<C>>,
    ext_idx: usize,
    descr: Ref<'_>,
    fns: SummaryMergeFns,
    ext_entries: &[Option<Ref<'_>>],
    warm: bool,
) -> R<(Obj, bool)> {
    let empty_scoped = if let Some(s) = rt.host.exts.summary_cache.empty_scoped.clone() {
        s.into_obj()
    } else {
        let out = lean_rt::calls::scoped_env_extension_mk_initial(
            rt,
            lean_rt::typed::Erased,
            lean_rt::typed::Erased,
            lean_rt::typed::Erased,
            descr.to_owned(),
            lean_rt::typed::Erased,
        )?;
        let init = crate::elab::lean_meta::io_value(rt, out, "scoped summary initial state")?;
        let scoped = init.borrow().erase().field(1).to_owned();
        if !lean_rt::obj::global_has_impure() {
            realize::certify_pure_root(rt, scoped.borrow());
        }
        rt.host.exts.summary_cache.empty_scoped = Some(State::from(scoped.clone()));
        scoped
    };

    let mut non_empty: Vec<Ref<'_>> = Vec::new();
    let mut all_persistent = true;
    let mut all_certified = !lean_rt::obj::global_has_impure() && realize::is_certified(rt, empty_scoped.borrow());
    for &opt in ext_entries {
        let Some(arr) = opt else { continue };
        if arr.array_size() == 0 {
            continue;
        }
        if !rt.host.exts.summary_cache.has_scoped_entry(arr) {
            continue;
        }
        if !arr.is_persistent() {
            all_persistent = false;
        }
        if all_certified && !realize::is_certified(rt, arr) {
            all_certified = false;
        }
        non_empty.push(arr);
    }
    if non_empty.is_empty() {
        return Ok((empty_scoped, all_certified));
    }

    if all_persistent {
        let addrs: Vec<usize> = non_empty.iter().map(|a| a.addr()).collect();
        let hash = hash_addrs(&addrs);
        if !warm
            && let Some(hit) = rt.host.exts.summary_cache.scoped_final.get_mut(&ext_idx).and_then(|l| l.get(hash, &addrs)).cloned()
        {
            let pure = !lean_rt::obj::global_has_impure() && realize::is_certified(rt, hit.ref_handle());
            return Ok((hit.into_obj(), pure));
        }
        let (start, mut scoped) = if let Some((pref_len, pref)) = rt
            .host
            .exts
            .summary_cache
            .scoped_prefixes
            .get(&ext_idx)
            .and_then(|z| z.longest_prefix(&addrs))
        {
            let obj = pref.clone().into_obj();
            if pref_len == addrs.len() {
                let pure = !lean_rt::obj::global_has_impure() && realize::is_certified(rt, obj.borrow());
                return Ok((obj, pure));
            }
            (pref_len, obj)
        } else {
            (0, empty_scoped)
        };
        let ep = lean_rt::obj::impure_epoch();
        for &arr in &non_empty[start..] {
            for k in 0..arr.array_size() {
                let entry = arr.array_get(k);
                if entry.obj_tag() != 0 {
                    scoped = env::helper_obj(rt, fns.scoped_insert, [scoped, entry.field(0).to_owned(), entry.field(1).to_owned()])?;
                }
            }
        }
        let pure = all_certified && lean_rt::obj::impure_epoch() == ep && !lean_rt::obj::global_has_impure();
        if warm {
            scoped.borrow().lasting();
            if pure {
                realize::certify_pure_root(rt, scoped.borrow());
            }
            rt.host.exts.summary_cache.scoped_prefixes.entry(ext_idx).or_default().insert(addrs, State::from(scoped.clone()));
        } else {
            if pure {
                realize::certify_pure_root(rt, scoped.borrow());
            }
            rt.host.exts.summary_cache.scoped_final.entry(ext_idx).or_default().insert(hash, addrs, State::from(scoped.clone()));
        }
        return Ok((scoped, pure));
    }

    let mut scoped = empty_scoped;
    let ep = lean_rt::obj::impure_epoch();
    for arr in non_empty {
        for k in 0..arr.array_size() {
            let entry = arr.array_get(k);
            if entry.obj_tag() != 0 {
                scoped = env::helper_obj(rt, fns.scoped_insert, [scoped, entry.field(0).to_owned(), entry.field(1).to_owned()])?;
            }
        }
    }
    let pure = all_certified && lean_rt::obj::impure_epoch() == ep && !lean_rt::obj::global_has_impure();
    if pure {
        realize::certify_pure_root(rt, scoped.borrow());
    }
    Ok((scoped, pure))
}

/// Build or fetch a cached `DiscrTree` via `of_module_roots` for `(ext_idx, slot)`.
/// Returns `(tree, escaped_or_pure_ok)`.
fn build_cached_discr_tree<C: Core, V: Value>(
    rt: &mut Rt<H<C>>,
    ext_idx: usize,
    slot: u8,
    root_arrays: &[Ref<'_, Array<Prod<DiscrKey, DiscrTrie<V::Lean>>>>],
    merge_group_lam: u32,
) -> (Obj<lean::DiscrTree<V::Lean>>, bool) {
    let mut all_persistent = true;
    let mut all_certified = !lean_rt::obj::global_has_impure();
    let mut non_empty: Vec<Ref<'_, Array<Prod<DiscrKey, DiscrTrie<V::Lean>>>>> = Vec::with_capacity(root_arrays.len());
    for &arr in root_arrays {
        if arr.is_empty() {
            continue;
        }
        if !arr.erase().is_persistent() {
            all_persistent = false;
        }
        if all_certified && !realize::is_certified(rt, arr.erase()) {
            all_certified = false;
        }
        non_empty.push(arr);
    }
    if non_empty.is_empty() {
        let t = empty::<DiscrKey, DiscrTrie<V::Lean>>();
        if !lean_rt::obj::global_has_impure() {
            realize::certify_pure_root(rt, t.borrow().erase());
        }
        return (t, !lean_rt::obj::global_has_impure());
    }
    let cache_key = if all_persistent {
        let addrs: Vec<usize> = non_empty.iter().map(|a| a.erase().addr()).collect();
        let hash = hash_addrs(&addrs);
        if let Some(hit) = rt.host.exts.summary_cache.trees.get_mut(&(ext_idx, slot)).and_then(|l| l.get(hash, &addrs)) {
            let tree_obj = hit.tree.clone().into_obj();
            let pure = hit.pure;
            let thunks = hit.thunks.clone();
            let typed: Obj<lean::DiscrTree<V::Lean>> = tree_obj.downcast().expect("cached DiscrTree");
            let ok = if lean_rt::obj::global_has_impure() {
                false
            } else if pure {
                certify_phm_spine(rt, typed.borrow(), true);
                true
            } else if re_register_cached_thunks(rt, &thunks) {
                certify_phm_spine(rt, typed.borrow(), false);
                true
            } else {
                false
            };
            return (typed, ok);
        }
        if let Some((pref_len, prefix_rc)) = rt
            .host
            .exts
            .summary_cache
            .discr_prefixes
            .get(&(ext_idx, slot))
            .and_then(|z| z.longest_prefix(&addrs))
        {
            let prefix = prefix_rc.clone();
            if pref_len == addrs.len() {
                let typed: Obj<lean::DiscrTree<V::Lean>> = prefix.root.clone().into_obj().downcast().expect("prefix DiscrTree");
                return (typed, !lean_rt::obj::global_has_impure());
            }
            let (tree, thunks) = of_module_roots_extend::<C, V>(rt, &prefix, &non_empty[pref_len..], merge_group_lam, all_certified);
            let pure = all_certified && prefix.pure && thunks.is_empty();
            let ok = if !all_certified || lean_rt::obj::global_has_impure() {
                false
            } else if pure {
                certify_phm_spine(rt, tree.borrow(), true);
                true
            } else {
                for thunk in &thunks {
                    realize::note_escaped_cell(rt, thunk.borrow().addr());
                }
                certify_phm_spine(rt, tree.borrow(), false);
                true
            };
            if ok {
                rt.host.exts.summary_cache.trees.entry((ext_idx, slot)).or_default().insert(
                    hash,
                    addrs,
                    CachedSummaryTree { tree: State::from(tree.clone().erase()), thunks, pure },
                );
            }
            return (tree, ok);
        }
        Some((hash, addrs))
    } else {
        None
    };

    let (tree, thunks) = of_module_roots::<C, V>(rt, &non_empty, merge_group_lam, all_certified);
    let pure = all_certified && thunks.is_empty();
    let ok = if !all_certified || lean_rt::obj::global_has_impure() {
        false
    } else if pure {
        certify_phm_spine(rt, tree.borrow(), true);
        true
    } else {
        for thunk in &thunks {
            realize::note_escaped_cell(rt, thunk.borrow().addr());
        }
        certify_phm_spine(rt, tree.borrow(), false);
        true
    };
    if let Some((hash, addrs)) = cache_key && ok {
        rt.host.exts.summary_cache.trees.entry((ext_idx, slot)).or_default().insert(
            hash,
            addrs,
            CachedSummaryTree { tree: State::from(tree.clone().erase()), thunks, pure },
        );
    }
    (tree, ok)
}

/// Register every `PhmNode`, `entries` array, `PhmEntry::Ref`, and `Trie::lazy` in a persistent
/// (`lasting`) zygote `DiscrTree` in `Objects::persistent`, so forked lanes short-circuit every
/// shared subtree in O(1) during `copy_graph` / `copy_delta` / `certify_escaped`.
fn certify_persistent_phm_spine<C: Core, V: lean_rt::obj::Erasable>(rt: &mut Rt<H<C>>, node: Ref<'_, lean::DiscrTree<V>>) {
    let r = node.erase();
    if r.is_scalar() || realize::is_certified(rt, r) {
        return;
    }
    match node.view() {
        lean::PhmNodeView::Entries(n) => {
            let es = n.es();
            for e in es.iter() {
                match e.view() {
                    lean::PhmEntryView::Null => {}
                    lean::PhmEntryView::Ref(rf) => {
                        certify_persistent_phm_spine(rt, rf.node());
                        realize::certify_pure_root(rt, e.erase());
                    }
                    lean::PhmEntryView::Entry(en) => {
                        let val = en.val().erase();
                        if !val.is_scalar() && val.obj_tag() == 2 {
                            realize::certify_pure_root(rt, val);
                        }
                    }
                }
            }
            realize::certify_pure_root(rt, es.erase());
        }
        lean::PhmNodeView::Collision(c) => {
            for v in c.vs().iter() {
                let vr = v.erase();
                if !vr.is_scalar() && vr.obj_tag() == 2 {
                    realize::certify_pure_root(rt, vr);
                }
            }
        }
    }
    realize::certify_pure_root(rt, r);
}

/// Build and mark persistent (`lasting`) a zygote `SummaryDiscrPrefix` for `(ext_idx, slot)` over
/// `root_arrays` so forked lanes extend it incrementally with zero CoW on the shared prefix.
fn warm_discr_prefix<C: Core, V: Value>(
    rt: &mut Rt<H<C>>,
    ext_idx: usize,
    slot: u8,
    root_arrays: &[Ref<'_, Array<Prod<DiscrKey, DiscrTrie<V::Lean>>>>],
    merge_group_lam: u32,
) {
    if lean_rt::obj::global_has_impure() {
        return;
    }
    let mut non_empty: Vec<Ref<'_, Array<Prod<DiscrKey, DiscrTrie<V::Lean>>>>> = Vec::with_capacity(root_arrays.len());
    for &arr in root_arrays {
        if arr.is_empty() {
            continue;
        }
        if !arr.erase().is_persistent() || !realize::is_certified(rt, arr.erase()) {
            return;
        }
        non_empty.push(arr);
    }
    if non_empty.is_empty() {
        return;
    }
    let addrs: Vec<usize> = non_empty.iter().map(|a| a.erase().addr()).collect();
    if rt
        .host
        .exts
        .summary_cache
        .discr_prefixes
        .get(&(ext_idx, slot))
        .is_some_and(|z| z.entries.iter().any(|(p, _)| p == &addrs))
    {
        return;
    }
    let mut idx: FxHashMap<DiscrKeyRef<'_>, u32> = FxHashMap::default();
    let mut groups: Vec<(Ref<'_, DiscrKey>, SmallVec<[Ref<'_, DiscrTrie<V::Lean>>; 2]>, u32)> = Vec::new();
    let mut pos: u32 = 0;
    for &arr in &non_empty {
        for pair in arr.iter() {
            let k = pair.fst();
            let t = pair.snd();
            if let Some(&gi) = idx.get(&DiscrKeyRef(k)) {
                let g = &mut groups[gi as usize];
                g.1.push(t);
                g.2 = pos;
            } else {
                let gi = groups.len() as u32;
                idx.insert(DiscrKeyRef(k), gi);
                let mut v = SmallVec::new();
                v.push(t);
                groups.push((k, v, pos));
            }
            pos = pos.wrapping_add(1);
        }
    }
    groups.sort_unstable_by_key(|g| g.2);
    let mut root = empty::<DiscrKey, DiscrTrie<V::Lean>>();
    let mut prefix_groups: FxHashMap<u64, SmallVec<[(Obj<DiscrKey>, SmallVec<[Obj; 2]>); 1]>> = FxHashMap::default();
    for (k, tries, _) in groups {
        let h = DiscrKeyKey::hash_key(k);
        let mut stored_tries: SmallVec<[Obj; 2]> = SmallVec::with_capacity(tries.len());
        for &t in &tries {
            stored_tries.push(t.to_owned().erase());
        }
        prefix_groups.entry(h).or_default().push((k.to_owned(), stored_tries));
        let val = if tries.len() == 1 {
            tries[0].to_owned()
        } else {
            let g_arr = Obj::<Array<DiscrTrie<V::Lean>>>::array_of(tries.into_iter().map(Ref::to_owned));
            let thunk = mk_merge_thunk::<V>(merge_group_lam, g_arr, ESCAPED_CONTEXT);
            Obj::<DiscrTrie<V::Lean>>::lazy(thunk)
        };
        root = phm::phm_insert(&mut DiscrKeyKey, root, h, 1, k.to_owned(), val)
            .unwrap_or_else(|never| match never {});
    }
    // Mark the entire zygote prefix persistent (`rc == 0`) and register its HAMT spine in
    // `Objects::persistent` so forked lanes share it read-only with zero CoW and `copy_graph` /
    // `Published` / `certify_escaped` stop at every shared subtree in O(1).
    root.borrow().erase().lasting();
    certify_persistent_phm_spine(rt, root.borrow());
    rt.host.exts.summary_cache.discr_prefixes.entry((ext_idx, slot)).or_default().insert(
        addrs,
        std::rc::Rc::new(SummaryDiscrPrefix { root: State::from(root.erase()), groups: prefix_groups, pure: true }),
    );
}

/// Warm a summary-scoped extension (`SimpModuleSummary` or `InstanceModuleSummary`) once in the
/// zygote over the common dependency prefix, marking all cached `DiscrTree`s, `foreign` maps,
/// `rest` maps, and `scopedEntries` persistent (`lasting`) for zero-CoW reuse in forked lanes.
#[allow(clippy::too_many_arguments)]
pub(in crate::elab::lean_meta) fn warm_summary_prefix<C: Core>(
    rt: &mut Rt<H<C>>,
    ext_idx: usize,
    kind: SummaryKind,
    descr: Ref<'_>,
    fns: SummaryMergeFns,
    summary_entries: &[Option<Ref<'_>>],
    ext_entries: &[Option<Ref<'_>>],
) -> R<()> {
    match kind {
        SummaryKind::Simp => {
            let mut summaries: Vec<Ref<'_, lean::SimpModuleSummary>> = Vec::new();
            for &opt in summary_entries {
                if let Some(s_ref) = opt {
                    summaries.push(s_ref.downcast::<lean::SimpModuleSummary>().map_err(Trap)?);
                }
            }
            let pre_arrays: Vec<_> = summaries.iter().map(|s| s.pre()).collect();
            let post_arrays: Vec<_> = summaries.iter().map(|s| s.post()).collect();
            warm_discr_prefix::<C, SimpTheorem>(rt, ext_idx, 0, &pre_arrays, fns.simp_merge_group_lam);
            warm_discr_prefix::<C, SimpTheorem>(rt, ext_idx, 1, &post_arrays, fns.simp_merge_group_lam);
            let _ = build_simp_foreign(rt, ext_idx, &summaries, true);
            let _ = build_simp_rest_cached(rt, ext_idx, &summaries, true);
        }
        SummaryKind::Instance => {
            let mut summaries: Vec<Ref<'_, lean::InstanceModuleSummary>> = Vec::new();
            for &opt in summary_entries {
                if let Some(s_ref) = opt {
                    summaries.push(s_ref.downcast::<lean::InstanceModuleSummary>().map_err(Trap)?);
                }
            }
            let root_arrays: Vec<_> = summaries.iter().map(|s| s.roots()).collect();
            warm_discr_prefix::<C, InstanceEntry>(rt, ext_idx, 0, &root_arrays, fns.inst_merge_group_lam);
            let _ = build_inst_foreign(rt, ext_idx, &summaries, true);
        }
    }
    let _ = build_scoped_entries(rt, ext_idx, descr, fns, ext_entries, true)?;
    if let Some(es) = &rt.host.exts.summary_cache.empty_scoped {
        es.ref_handle().lasting();
    }
    Ok(())
}

/// Build or fetch a cached `SimpOrigin` `foreign` `PHashMap` from non-empty `SimpModuleSummary.foreign` arrays.
fn build_simp_foreign<C: Core>(
    rt: &mut Rt<H<C>>,
    ext_idx: usize,
    summaries: &[Ref<'_, lean::SimpModuleSummary>],
    warm: bool,
) -> (Obj<lean::PersistentHashMap<lean::SimpOrigin, Any>>, bool) {
    let mut non_empty: Vec<Ref<'_, Array<lean::SimpOrigin>>> = Vec::new();
    let mut all_persistent = true;
    let mut all_certified = !lean_rt::obj::global_has_impure();
    for &s in summaries {
        let arr = s.foreign();
        if arr.is_empty() {
            continue;
        }
        if !arr.erase().is_persistent() {
            all_persistent = false;
        }
        if all_certified && !realize::is_certified(rt, arr.erase()) {
            all_certified = false;
        }
        non_empty.push(arr);
    }
    if non_empty.is_empty() {
        let m = empty::<lean::SimpOrigin, Any>();
        if all_certified {
            realize::certify_pure_root(rt, m.borrow().erase());
        }
        return (m, all_certified);
    }
    if all_persistent {
        let addrs: Vec<usize> = non_empty.iter().map(|a| a.erase().addr()).collect();
        let hash = hash_addrs(&addrs);
        if !warm
            && let Some(hit) = rt.host.exts.summary_cache.foreign_final.get_mut(&ext_idx).and_then(|l| l.get(hash, &addrs)).cloned()
        {
            let pure = !lean_rt::obj::global_has_impure() && realize::is_certified(rt, hit.ref_handle());
            return (hit.into_obj().downcast().expect("cached simp foreign"), pure);
        }
        let (start, mut map): (usize, Obj<lean::PersistentHashMap<lean::SimpOrigin, Any>>) = if let Some((pref_len, pref)) = rt
            .host
            .exts
            .summary_cache
            .foreign_prefixes
            .get(&ext_idx)
            .and_then(|z| z.longest_prefix(&addrs))
        {
            let obj = pref.clone().into_obj().downcast().expect("cached simp foreign");
            if pref_len == addrs.len() {
                let pure = !lean_rt::obj::global_has_impure() && realize::is_certified(rt, obj.borrow().erase());
                return (obj, pure);
            }
            (pref_len, obj)
        } else {
            (0, empty())
        };
        let pure = all_certified && (start == 0 || realize::is_certified(rt, map.borrow().erase()));
        for &arr in &non_empty[start..] {
            for origin in arr.iter() {
                let h = OriginKey::hash_key(origin);
                map = phm::phm_insert(&mut OriginKey, map, h, 1, origin.to_owned(), Obj::scalar(0))
                    .unwrap_or_else(|never| match never {});
            }
        }
        if warm {
            map.borrow().erase().lasting();
            if pure {
                realize::certify_pure_root(rt, map.borrow().erase());
            }
            rt.host.exts.summary_cache.foreign_prefixes.entry(ext_idx).or_default().insert(addrs, State::from(map.clone().erase()));
        } else {
            if pure {
                realize::certify_pure_root(rt, map.borrow().erase());
            }
            rt.host.exts.summary_cache.foreign_final.entry(ext_idx).or_default().insert(hash, addrs, State::from(map.clone().erase()));
        }
        return (map, pure);
    }
    let mut map = empty::<lean::SimpOrigin, Any>();
    for arr in non_empty {
        for origin in arr.iter() {
            let h = OriginKey::hash_key(origin);
            map = phm::phm_insert(&mut OriginKey, map, h, 1, origin.to_owned(), Obj::scalar(0))
                .unwrap_or_else(|never| match never {});
        }
    }
    if all_certified {
        realize::certify_pure_root(rt, map.borrow().erase());
    }
    (map, all_certified)
}

/// Build or fetch a cached `InstanceEntry` `foreign` `PHashMap`. Returns `None` if a summary has
/// mismatched `foreign.fst` / `foreign.snd` lengths (falls back cleanly to Lean).
fn build_inst_foreign<C: Core>(
    rt: &mut Rt<H<C>>,
    ext_idx: usize,
    summaries: &[Ref<'_, lean::InstanceModuleSummary>],
    warm: bool,
) -> Option<(Obj<lean::PersistentHashMap<lean::Name, lean::MetaInstanceEntry>>, bool)> {
    let mut non_empty: Vec<Ref<'_, Prod<Array<lean::Name>, Array<lean::MetaInstanceEntry>>>> = Vec::new();
    let mut all_persistent = true;
    let mut all_certified = !lean_rt::obj::global_has_impure();
    for &s in summaries {
        let pair = s.foreign();
        let (ks, vs) = (pair.fst(), pair.snd());
        if ks.is_empty() {
            continue;
        }
        if ks.len() != vs.len() {
            return None;
        }
        if !pair.erase().is_persistent() {
            all_persistent = false;
        }
        if all_certified && !realize::is_certified(rt, pair.erase()) {
            all_certified = false;
        }
        non_empty.push(pair);
    }
    if non_empty.is_empty() {
        let m = empty::<lean::Name, lean::MetaInstanceEntry>();
        if all_certified {
            realize::certify_pure_root(rt, m.borrow().erase());
        }
        return Some((m, all_certified));
    }
    if all_persistent {
        let addrs: Vec<usize> = non_empty.iter().map(|p| p.erase().addr()).collect();
        let hash = hash_addrs(&addrs);
        if !warm
            && let Some(hit) = rt.host.exts.summary_cache.foreign_final.get_mut(&ext_idx).and_then(|l| l.get(hash, &addrs)).cloned()
        {
            let pure = !lean_rt::obj::global_has_impure() && realize::is_certified(rt, hit.ref_handle());
            return Some((hit.into_obj().downcast().expect("cached inst foreign"), pure));
        }
        let (start, mut map): (usize, Obj<lean::PersistentHashMap<lean::Name, lean::MetaInstanceEntry>>) = if let Some((pref_len, pref)) = rt
            .host
            .exts
            .summary_cache
            .foreign_prefixes
            .get(&ext_idx)
            .and_then(|z| z.longest_prefix(&addrs))
        {
            let obj = pref.clone().into_obj().downcast().expect("cached inst foreign");
            if pref_len == addrs.len() {
                let pure = !lean_rt::obj::global_has_impure() && realize::is_certified(rt, obj.borrow().erase());
                return Some((obj, pure));
            }
            (pref_len, obj)
        } else {
            (0, empty())
        };
        let pure = all_certified && (start == 0 || realize::is_certified(rt, map.borrow().erase()));
        for &pair in &non_empty[start..] {
            let (ks, vs) = (pair.fst(), pair.snd());
            for j in 0..ks.len() {
                let k = ks.get(j).expect("foreign key");
                let v = vs.get(j).expect("foreign val");
                let h = NameKey::hash_key(k);
                map = phm::phm_insert(&mut NameKey, map, h, 1, k.to_owned(), v.to_owned())
                    .unwrap_or_else(|never| match never {});
            }
        }
        if warm {
            map.borrow().erase().lasting();
            if pure {
                realize::certify_pure_root(rt, map.borrow().erase());
            }
            rt.host.exts.summary_cache.foreign_prefixes.entry(ext_idx).or_default().insert(addrs, State::from(map.clone().erase()));
        } else {
            if pure {
                realize::certify_pure_root(rt, map.borrow().erase());
            }
            rt.host.exts.summary_cache.foreign_final.entry(ext_idx).or_default().insert(hash, addrs, State::from(map.clone().erase()));
        }
        return Some((map, pure));
    }
    let mut map = empty::<lean::Name, lean::MetaInstanceEntry>();
    for pair in non_empty {
        let (ks, vs) = (pair.fst(), pair.snd());
        for j in 0..ks.len() {
            let k = ks.get(j).expect("foreign key");
            let v = vs.get(j).expect("foreign val");
            let h = NameKey::hash_key(k);
            map = phm::phm_insert(&mut NameKey, map, h, 1, k.to_owned(), v.to_owned())
                .unwrap_or_else(|never| match never {});
        }
    }
    if all_certified {
        realize::certify_pure_root(rt, map.borrow().erase());
    }
    Some((map, all_certified))
}

/// Build or fetch cached `(toUnfold, toUnfoldThms)` from `SimpModuleSummary.rest` when `rest`
/// contains only `ToUnfold` / `ToUnfoldThms` entries (as `SimpModuleSummary.ofEntries` produces).
/// Returns `None` if any `.thm` entry appears in `rest` (caller folds directly via `add_simp_entry_ref`).
fn build_simp_rest_cached<C: Core>(
    rt: &mut Rt<H<C>>,
    ext_idx: usize,
    summaries: &[Ref<'_, lean::SimpModuleSummary>],
    warm: bool,
) -> Option<(Obj<lean::PersistentHashMap<lean::Name, Any>>, Obj<lean::PersistentHashMap<lean::Name, Array<lean::Name>>>, bool)> {
    let mut non_empty: Vec<Ref<'_, Array<lean::MetaSimpEntry>>> = Vec::new();
    let mut all_persistent = true;
    let mut all_certified = !lean_rt::obj::global_has_impure();
    for &s in summaries {
        let arr = s.rest();
        if arr.is_empty() {
            continue;
        }
        if !arr.erase().is_persistent() {
            all_persistent = false;
        }
        if all_certified && !realize::is_certified(rt, arr.erase()) {
            all_certified = false;
        }
        non_empty.push(arr);
    }
    if non_empty.is_empty() {
        let u = empty::<lean::Name, Any>();
        let ut = empty::<lean::Name, Array<lean::Name>>();
        if all_certified {
            realize::certify_pure_root(rt, u.borrow().erase());
            realize::certify_pure_root(rt, ut.borrow().erase());
        }
        return Some((u, ut, all_certified));
    }
    let apply_rest = |mut u: Obj<lean::PersistentHashMap<lean::Name, Any>>,
                      mut ut: Obj<lean::PersistentHashMap<lean::Name, Array<lean::Name>>>,
                      arr: Ref<'_, Array<lean::MetaSimpEntry>>| {
        for e in arr.iter() {
            match e.view() {
                lean::MetaSimpEntryView::Thm(_) => return None,
                lean::MetaSimpEntryView::ToUnfold(unfold) => {
                    let n = unfold.field0();
                    let h = n.hash();
                    u = phm::phm_insert(&mut NameKey, u, h, 1, n.to_owned(), Obj::scalar(0))
                        .unwrap_or_else(|never| match never {});
                }
                lean::MetaSimpEntryView::ToUnfoldThms(unfold) => {
                    let (n, ns) = (unfold.field0(), unfold.field1());
                    let h = n.hash();
                    ut = phm::phm_insert(&mut NameKey, ut, h, 1, n.to_owned(), ns.to_owned())
                        .unwrap_or_else(|never| match never {});
                }
            }
        }
        Some((u, ut))
    };
    if all_persistent {
        let addrs: Vec<usize> = non_empty.iter().map(|a| a.erase().addr()).collect();
        let hash = hash_addrs(&addrs);
        if !warm
            && let Some((u, ut)) = rt.host.exts.summary_cache.simp_rest_final.get_mut(&ext_idx).and_then(|l| l.get(hash, &addrs)).cloned()
        {
            let pure = !lean_rt::obj::global_has_impure()
                && realize::is_certified(rt, u.ref_handle())
                && realize::is_certified(rt, ut.ref_handle());
            return Some((
                u.into_obj().downcast().expect("cached toUnfold"),
                ut.into_obj().downcast().expect("cached toUnfoldThms"),
                pure,
            ));
        }
        let (start, mut u, mut ut) = if let Some((pref_len, (pu, put))) = rt
            .host
            .exts
            .summary_cache
            .simp_rest_prefixes
            .get(&ext_idx)
            .and_then(|z| z.longest_prefix(&addrs))
        {
            let u_obj: Obj<lean::PersistentHashMap<lean::Name, Any>> = pu.clone().into_obj().downcast().expect("cached toUnfold");
            let ut_obj: Obj<lean::PersistentHashMap<lean::Name, Array<lean::Name>>> =
                put.clone().into_obj().downcast().expect("cached toUnfoldThms");
            if pref_len == addrs.len() {
                let pure = !lean_rt::obj::global_has_impure()
                    && realize::is_certified(rt, u_obj.borrow().erase())
                    && realize::is_certified(rt, ut_obj.borrow().erase());
                return Some((u_obj, ut_obj, pure));
            }
            (pref_len, u_obj, ut_obj)
        } else {
            (0, empty::<lean::Name, Any>(), empty::<lean::Name, Array<lean::Name>>())
        };
        let pure = all_certified
            && (start == 0
                || (realize::is_certified(rt, u.borrow().erase()) && realize::is_certified(rt, ut.borrow().erase())));
        for &arr in &non_empty[start..] {
            let (nu, nut) = apply_rest(u, ut, arr)?;
            u = nu;
            ut = nut;
        }
        if warm {
            u.borrow().erase().lasting();
            ut.borrow().erase().lasting();
            if pure {
                realize::certify_pure_root(rt, u.borrow().erase());
                realize::certify_pure_root(rt, ut.borrow().erase());
            }
            rt.host.exts.summary_cache.simp_rest_prefixes.entry(ext_idx).or_default().insert(
                addrs,
                (State::from(u.clone().erase()), State::from(ut.clone().erase())),
            );
        } else {
            if pure {
                realize::certify_pure_root(rt, u.borrow().erase());
                realize::certify_pure_root(rt, ut.borrow().erase());
            }
            rt.host.exts.summary_cache.simp_rest_final.entry(ext_idx).or_default().insert(
                hash,
                addrs,
                (State::from(u.clone().erase()), State::from(ut.clone().erase())),
            );
        }
        return Some((u, ut, pure));
    }
    let (mut u, mut ut) = (empty::<lean::Name, Any>(), empty::<lean::Name, Array<lean::Name>>());
    for arr in non_empty {
        let (nu, nut) = apply_rest(u, ut, arr)?;
        u = nu;
        ut = nut;
    }
    if all_certified {
        realize::certify_pure_root(rt, u.borrow().erase());
        realize::certify_pure_root(rt, ut.borrow().erase());
    }
    Some((u, ut, all_certified))
}

/// Build the full `ScopedEnvExtension.StateStack` for a `registerSimpleScopedEnvExtensionWithSummaries`
/// extension (`SimpModuleSummary` or `InstanceModuleSummary`) directly in Rust.
/// Returns `Ok(None)` when the rare fallback path is needed (e.g., backward+forward simp converse,
/// mismatched foreign arrays, or non-standard `finalizeImport` impurity).
#[allow(clippy::too_many_arguments)]
pub(in crate::elab::lean_meta) fn build_summary_scoped_state<C: Core>(
    rt: &mut Rt<H<C>>,
    ext_idx: usize,
    kind: SummaryKind,
    descr: Ref<'_>,
    initial: Ref<'_>,
    consts: Obj,
    fns: SummaryMergeFns,
    summary_entries: &[Option<Ref<'_>>],
    ext_entries: &[Option<Ref<'_>>],
) -> R<Option<(State, bool)>> {
    let n = summary_entries.len();
    let empty_arr = Obj::<Array<Any>>::array_of(std::iter::empty());

    let (global_obj, mut escaped_ok) = match kind {
        SummaryKind::Simp => {
            let init = initial.downcast::<lean::MetaSimpTheorems>().map_err(Trap)?;
            let mut summaries: Vec<Ref<'_, lean::SimpModuleSummary>> = Vec::new();
            let mut owned_keys_vec: Vec<Obj<Array<lean::SimpOrigin>>> = Vec::with_capacity(n);
            let mut owned_certified = !lean_rt::obj::global_has_impure();
            for &opt in summary_entries {
                if let Some(s_ref) = opt {
                    let s = s_ref.downcast::<lean::SimpModuleSummary>().map_err(Trap)?;
                    let ok_arr = s.owned();
                    if owned_certified && !realize::is_certified(rt, ok_arr.erase()) {
                        owned_certified = false;
                    }
                    owned_keys_vec.push(ok_arr.to_owned());
                    summaries.push(s);
                } else {
                    owned_keys_vec.push(Obj::empty());
                }
            }
            let owned_keys = Obj::<Array<Array<lean::SimpOrigin>>>::array_of(owned_keys_vec.into_iter());
            let owned_vals = Obj::<Array<Array<Any>>>::array_of((0..n).map(|_| empty_arr.clone()));
            if owned_certified {
                realize::certify_pure_root(rt, owned_keys.borrow().erase());
                realize::certify_pure_root(rt, owned_vals.borrow().erase());
            }
            let (foreign, foreign_pure) = build_simp_foreign(rt, ext_idx, &summaries, false);
            // Backward+forward converse check (SimpTheorems.lean:835).
            for &s in &summaries {
                let bwd = s.backward();
                if bwd.is_empty() {
                    continue;
                }
                for decl_name in bwd.iter() {
                    let probe = Obj::<lean::SimpOrigin>::decl(decl_name.to_owned(), 1, 0);
                    if imported_origin_contains(
                        rt,
                        consts.borrow(),
                        owned_keys.borrow(),
                        foreign.borrow(),
                        probe.borrow(),
                    )? {
                        return Ok(None);
                    }
                }
            }
            let imported = Obj::ctor(0, [consts, owned_keys.erase(), owned_vals.erase(), foreign.erase()], 0);
            let pre_arrays: Vec<_> = summaries.iter().map(|s| s.pre()).collect();
            let post_arrays: Vec<_> = summaries.iter().map(|s| s.post()).collect();
            let (pre, pre_ok) = build_cached_discr_tree::<C, SimpTheorem>(
                rt,
                ext_idx,
                0,
                &pre_arrays,
                fns.simp_merge_group_lam,
            );
            let (post, post_ok) = build_cached_discr_tree::<C, SimpTheorem>(
                rt,
                ext_idx,
                1,
                &post_arrays,
                fns.simp_merge_group_lam,
            );
            let lemma_names = Obj::ctor(
                0,
                [
                    imported,
                    empty::<lean::SimpOrigin, Any>().erase(),
                    empty::<lean::SimpOrigin, Any>().erase(),
                ],
                0,
            );
            let use_rest_cache = is_empty_phm(init.to_unfold()) && is_empty_phm(init.to_unfold_thms());
            let cached_rest = if use_rest_cache {
                build_simp_rest_cached(rt, ext_idx, &summaries, false)
            } else {
                None
            };
            let erased_pure = !lean_rt::obj::global_has_impure() && realize::is_certified(rt, init.erased().erase());
            if let Some((to_unfold, to_unfold_thms, rest_pure)) = cached_rest {
                let d = Obj::ctor(
                    0,
                    [
                        pre.erase(),
                        post.erase(),
                        lemma_names,
                        to_unfold.erase(),
                        init.erased().to_owned().erase(),
                        to_unfold_thms.erase(),
                    ],
                    0,
                );
                let ok = owned_certified && foreign_pure && pre_ok && post_ok && rest_pure && erased_pure;
                (d, ok)
            } else {
                let d_raw = Obj::ctor(
                    0,
                    [
                        pre.erase(),
                        post.erase(),
                        lemma_names,
                        init.to_unfold().to_owned().erase(),
                        init.erased().to_owned().erase(),
                        init.to_unfold_thms().to_owned().erase(),
                    ],
                    0,
                );
                // Any non-empty `rest` with `.thm` or non-empty `initial` falls back to applying
                // `SimpTheorems.addSimpEntry` through Lean so `K_IMPORTED_CONSTS` needs no downcast.
                let add_entry_fn = rt.find_str("Lean.Meta.SimpTheorems.addSimpEntry")
                    .ok_or_else(|| Trap("Lean.Meta.SimpTheorems.addSimpEntry not found".into()))?;
                let mut d = d_raw;
                for &s in &summaries {
                    for e in s.rest().iter() {
                        d = rt.call_objs(add_entry_fn, vec![d, e.to_owned().erase()])?;
                    }
                }
                (d, false)
            }
        }
        SummaryKind::Instance => {
            let init = initial.downcast::<lean::MetaInstances>().map_err(Trap)?;
            let mut summaries: Vec<Ref<'_, lean::InstanceModuleSummary>> = Vec::new();
            let mut owned_keys_vec: Vec<Obj<Array<lean::Name>>> = Vec::with_capacity(n);
            let mut owned_vals_vec: Vec<Obj<Array<lean::MetaInstanceEntry>>> = Vec::with_capacity(n);
            let mut owned_certified = !lean_rt::obj::global_has_impure();
            for &opt in summary_entries {
                if let Some(s_ref) = opt {
                    let s = s_ref.downcast::<lean::InstanceModuleSummary>().map_err(Trap)?;
                    let owned = s.owned();
                    let (ks, vs) = (owned.fst(), owned.snd());
                    if owned_certified
                        && (!realize::is_certified(rt, ks.erase()) || !realize::is_certified(rt, vs.erase()))
                    {
                        owned_certified = false;
                    }
                    owned_keys_vec.push(ks.to_owned());
                    owned_vals_vec.push(vs.to_owned());
                    summaries.push(s);
                } else {
                    owned_keys_vec.push(Obj::empty());
                    owned_vals_vec.push(Obj::empty());
                }
            }
            let owned_keys = Obj::<Array<Array<lean::Name>>>::array_of(owned_keys_vec.into_iter());
            let owned_vals = Obj::<Array<Array<lean::MetaInstanceEntry>>>::array_of(owned_vals_vec.into_iter());
            if owned_certified {
                realize::certify_pure_root(rt, owned_keys.borrow().erase());
                realize::certify_pure_root(rt, owned_vals.borrow().erase());
            }
            let Some((foreign, foreign_pure)) = build_inst_foreign(rt, ext_idx, &summaries, false) else {
                return Ok(None);
            };
            let imported = Obj::ctor(0, [consts, owned_keys.erase(), owned_vals.erase(), foreign.erase()], 0);
            let root_arrays: Vec<_> = summaries.iter().map(|s| s.roots()).collect();
            let (discr_tree, tree_ok) = build_cached_discr_tree::<C, InstanceEntry>(
                rt,
                ext_idx,
                0,
                &root_arrays,
                fns.inst_merge_group_lam,
            );
            let init_names = init.instance_names();
            let init_tail_pure = !lean_rt::obj::global_has_impure()
                && realize::is_certified(rt, init_names.removed().erase())
                && realize::is_certified(rt, init_names.added().erase())
                && realize::is_certified(rt, init.erased().erase())
                && realize::is_certified(rt, init.class_changes().erase());
            let instance_names = Obj::ctor(
                0,
                [
                    imported,
                    init_names.removed().to_owned().erase(),
                    init_names.added().to_owned().erase(),
                ],
                0,
            );
            let d = Obj::ctor(
                0,
                [
                    discr_tree.erase(),
                    instance_names,
                    init.erased().to_owned().erase(),
                    init.class_changes().to_owned().erase(),
                ],
                0,
            );
            let ok = owned_certified && foreign_pure && tree_ok && init_tail_pure;
            (d, ok)
        }
    };

    let (scoped_entries, scoped_pure) = build_scoped_entries(rt, ext_idx, descr, fns, ext_entries, false)?;
    if !scoped_pure {
        escaped_ok = false;
    }

    let before_addr = global_obj.borrow().addr();
    let ep = lean_rt::obj::impure_epoch();
    let finalize = descr.field(6).to_owned();
    let finalized: Obj = rt.apply_obj(finalize, [global_obj])?;
    if finalized.borrow().addr() != before_addr || lean_rt::obj::impure_epoch() != ep || lean_rt::obj::global_has_impure() {
        escaped_ok = false;
    }

    let active = Obj::<lean::TreeImpl<lean::Name, Any>>::leaf();
    let layer = Obj::<lean::ScopedState<Any>>::new(
        finalized,
        active,
        true,
        false,
        Obj::array_of(std::iter::empty()),
    )
    .erase();
    let state_stack = Obj::ctor(1, [layer, Obj::scalar(0)], 0);
    let out_state = State::from(Obj::ctor(0, [state_stack, scoped_entries, Obj::scalar(0)], 0));
    Ok(Some((out_state, escaped_ok)))
}

lean_rt::prim! {
    /// Override `mergeGroup._lam_0` for `SimpModuleSummary` lazy tries.
    fn merge_group_simp_lam[C: Core](rt: H<C>) for lean_rt::overrides::DiscrTreeMergeGroupSimpLam => (ts, unit) -> Obj<DiscrTrie<lean::MetaSimpTheorem>> {
        let Some(lam) = rt.find_str(
            "_private.Lean.Meta.DiscrTree.Basic.0.Lean.Meta.DiscrTree.mergeGroup._at_.Lean.Meta.DiscrTree.ofModuleRoots._at_.Lean.Meta.SimpModuleSummary.addImported.spec_8.spec_13._lam_0",
        ) else {
            return rt.fallback_fn((ts, unit));
        };
        match merge_tries_rust::<C, SimpTheorem>(rt, ts.clone(), lam)? {
            Some(out) => Ok(out),
            None => rt.fallback_fn((ts, unit)),
        }
    }
}

lean_rt::prim! {
    /// Override `mergeTries` for `SimpModuleSummary` lazy tries.
    fn merge_tries_simp[C: Core](rt: H<C>) for lean_rt::overrides::DiscrTreeMergeTriesSimp => (ts) -> Obj<DiscrTrie<lean::MetaSimpTheorem>> {
        let Some(lam) = rt.find_str(
            "_private.Lean.Meta.DiscrTree.Basic.0.Lean.Meta.DiscrTree.mergeGroup._at_.Lean.Meta.DiscrTree.ofModuleRoots._at_.Lean.Meta.SimpModuleSummary.addImported.spec_8.spec_13._lam_0",
        ) else {
            return rt.fallback_fn((ts,));
        };
        match merge_tries_rust::<C, SimpTheorem>(rt, ts.clone(), lam)? {
            Some(out) => Ok(out),
            None => rt.fallback_fn((ts,)),
        }
    }
}

lean_rt::prim! {
    /// Override `mergeGroup._lam_0` for `InstanceModuleSummary` lazy tries.
    fn merge_group_inst_lam[C: Core](rt: H<C>) for lean_rt::overrides::DiscrTreeMergeGroupInstLam => (ts, unit) -> Obj<DiscrTrie<lean::MetaInstanceEntry>> {
        let Some(lam) = rt.find_str(
            "_private.Lean.Meta.DiscrTree.Basic.0.Lean.Meta.DiscrTree.mergeGroup._at_.Lean.Meta.DiscrTree.ofModuleRoots._at_.Lean.Meta.InstanceModuleSummary.addImported.spec_2.spec_3._lam_0",
        ) else {
            return rt.fallback_fn((ts, unit));
        };
        match merge_tries_rust::<C, InstanceEntry>(rt, ts.clone(), lam)? {
            Some(out) => Ok(out),
            None => rt.fallback_fn((ts, unit)),
        }
    }
}

lean_rt::prim! {
    /// Override `mergeTries` for `InstanceModuleSummary` lazy tries.
    fn merge_tries_inst[C: Core](rt: H<C>) for lean_rt::overrides::DiscrTreeMergeTriesInst => (ts) -> Obj<DiscrTrie<lean::MetaInstanceEntry>> {
        let Some(lam) = rt.find_str(
            "_private.Lean.Meta.DiscrTree.Basic.0.Lean.Meta.DiscrTree.mergeGroup._at_.Lean.Meta.DiscrTree.ofModuleRoots._at_.Lean.Meta.InstanceModuleSummary.addImported.spec_2.spec_3._lam_0",
        ) else {
            return rt.fallback_fn((ts,));
        };
        match merge_tries_rust::<C, InstanceEntry>(rt, ts.clone(), lam)? {
            Some(out) => Ok(out),
            None => rt.fallback_fn((ts,)),
        }
    }
}

pub(super) fn register<C: Core>(rt: &mut Rt<H<C>>) {
    rt.over_sig(merge_group_simp_lam::<C>());
    rt.over_sig(merge_tries_simp::<C>());
    rt.over_sig(merge_group_inst_lam::<C>());
    rt.over_sig(merge_tries_inst::<C>());
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::elab::lean_meta::lend::Lend as _;
    use crate::elab::lean_meta::test_util::{force_ir, named_with_hash};

    fn mk_const_key(name: &str, hash: Option<u64>, nargs: usize) -> Obj<DiscrKey> {
        Obj::ctor(4, [named_with_hash(name, hash), Obj::scalar(nargs)], 0)
            .downcast::<DiscrKey>()
            .expect("DiscrKey.const")
    }

    fn mk_simp_thm(name: &str, prio: usize) -> Obj<lean::MetaSimpTheorem> {
        let proof = Obj::ctor(4, [Obj::<lean::Name>::of_str(name).erase(), Obj::scalar(0)], 8);
        Obj::ctor(0, [Obj::scalar(0), Obj::scalar(0), proof, Obj::scalar(prio), Obj::scalar(0)], 6)
            .downcast::<lean::MetaSimpTheorem>()
            .expect("SimpTheorem")
    }

    fn mk_suffix_trie(keys: &[Obj<DiscrKey>], i: usize, thm: Obj<lean::MetaSimpTheorem>) -> Obj<DiscrTrie<lean::MetaSimpTheorem>> {
        Obj::<DiscrTrie<lean::MetaSimpTheorem>>::suffix(
            Obj::array_of(keys.iter().cloned()),
            Obj::<Nat>::of_u64(i as u64),
            thm,
        )
    }

    fn force_trie_check_heartbeats<C: Core>(
        rt: &mut Rt<H<C>>,
        t: Ref<'_, DiscrTrie<lean::MetaSimpTheorem>>,
        expect_zero_thunk_beats: bool,
    ) -> Obj<DiscrTrie<lean::MetaSimpTheorem>> {
        match t.try_concrete().expect("trie") {
            ConcreteDiscrTrie::Lazy { t: thunk } => {
                let beats = <H<C> as Host>::heartbeats(rt);
                let forced = lean_rt::prims::sys::thunk_force(rt, thunk).expect("force lazy trie");
                if expect_zero_thunk_beats {
                    assert_eq!(
                        <H<C> as Host>::heartbeats(rt),
                        beats,
                        "forcing task-shared merge thunk must charge 0 heartbeats"
                    );
                }
                force_trie_check_heartbeats(rt, forced.borrow().downcast().expect("forced trie"), expect_zero_thunk_beats)
            }
            ConcreteDiscrTrie::Chain { key, child } => {
                let c = force_trie_check_heartbeats(rt, child, expect_zero_thunk_beats);
                Obj::<DiscrTrie<lean::MetaSimpTheorem>>::chain(key.to_owned(), c)
            }
            ConcreteDiscrTrie::Node { vs, children } => {
                let cs: Vec<_> = children
                    .iter()
                    .map(|p| {
                        let c = force_trie_check_heartbeats(rt, p.snd(), expect_zero_thunk_beats);
                        Obj::<Prod<DiscrKey, DiscrTrie<lean::MetaSimpTheorem>>>::pair(p.fst().to_owned(), c)
                    })
                    .collect();
                Obj::<DiscrTrie<lean::MetaSimpTheorem>>::node(vs.to_owned(), Obj::array_of(cs.into_iter()))
            }
            ConcreteDiscrTrie::Suffix { .. } => t.to_owned(),
        }
    }

    fn force_trie<C: Core>(rt: &mut Rt<H<C>>, t: Ref<'_, DiscrTrie<lean::MetaSimpTheorem>>) -> Obj<DiscrTrie<lean::MetaSimpTheorem>> {
        force_trie_check_heartbeats(rt, t, false)
    }

    /// Assert two `DiscrTree` PHashMaps have identical HAMT structure, identical collision-node key
    /// ordering, and identical forced tries for every key.
    fn assert_phm_eq<C: Core>(
        rt: &mut Rt<H<C>>,
        a: Ref<'_, lean::DiscrTree<lean::MetaSimpTheorem>>,
        b: Ref<'_, lean::DiscrTree<lean::MetaSimpTheorem>>,
    ) {
        match (a.view(), b.view()) {
            (lean::PhmNodeView::Entries(na), lean::PhmNodeView::Entries(nb)) => {
                assert_eq!(na.es().len(), nb.es().len());
                for j in 0..na.es().len() {
                    match (na.es().get(j).unwrap().view(), nb.es().get(j).unwrap().view()) {
                        (lean::PhmEntryView::Null, lean::PhmEntryView::Null) => {}
                        (lean::PhmEntryView::Ref(ra), lean::PhmEntryView::Ref(rb)) => {
                            assert_phm_eq(rt, ra.node(), rb.node());
                        }
                        (lean::PhmEntryView::Entry(ea), lean::PhmEntryView::Entry(eb)) => {
                            assert!(key_eq_typed(ea.key(), eb.key()));
                            let fa = force_trie_check_heartbeats(rt, ea.val(), true);
                            let fb = force_trie(rt, eb.val());
                            super::super::tests::same(fa.borrow().erase(), fb.borrow().erase());
                        }
                        _ => panic!("PHashMap entry shape mismatch at slot {j}"),
                    }
                }
            }
            (lean::PhmNodeView::Collision(ca), lean::PhmNodeView::Collision(cb)) => {
                assert_eq!(ca.ks().len(), cb.ks().len());
                assert_eq!(ca.vs().len(), cb.vs().len());
                for j in 0..ca.ks().len() {
                    assert!(key_eq_typed(ca.ks().get(j).unwrap(), cb.ks().get(j).unwrap()));
                    let fa = force_trie_check_heartbeats(rt, ca.vs().get(j).unwrap(), true);
                    let fb = force_trie(rt, cb.vs().get(j).unwrap());
                    super::super::tests::same(fa.borrow().erase(), fb.borrow().erase());
                }
            }
            _ => panic!("PHashMap node variant mismatch"),
        }
    }

    #[test]
    fn phm_insert_move_to_end_preserves_collision_order_and_first_key() {
        let ka1 = mk_const_key("Coll.a", Some(42), 0);
        let kb1 = mk_const_key("Coll.b", Some(42), 0);
        let kc1 = mk_const_key("Coll.c", Some(42), 0);
        let kd1 = mk_const_key("Coll.d", Some(42), 0);
        let ka2 = mk_const_key("Coll.a", Some(42), 0);
        let kn1 = mk_const_key("Unique.n", None, 1);
        let kn2 = mk_const_key("Unique.n", None, 1);
        let h_coll = DiscrKeyKey::hash_key(ka1.borrow());
        assert_eq!(h_coll, DiscrKeyKey::hash_key(kb1.borrow()));
        assert_eq!(h_coll, DiscrKeyKey::hash_key(kc1.borrow()));
        assert_eq!(h_coll, DiscrKeyKey::hash_key(kd1.borrow()));
        let h_uniq = DiscrKeyKey::hash_key(kn1.borrow());

        let v = |i: usize| -> Obj<DiscrTrie<lean::MetaSimpTheorem>> {
            Obj::<DiscrTrie<lean::MetaSimpTheorem>>::node(
                Obj::array_of([mk_simp_thm(&format!("T.v{i}"), i)].into_iter()),
                Obj::empty(),
            )
        };
        let mut root = empty::<DiscrKey, DiscrTrie<lean::MetaSimpTheorem>>();
        for (k, val) in [(&ka1, v(1)), (&kb1, v(2)), (&kc1, v(3)), (&kn1, v(4))] {
            let h = DiscrKeyKey::hash_key(k.borrow());
            root = phm::phm_insert(&mut DiscrKeyKey, root, h, 1, k.clone(), val)
                .unwrap_or_else(|never| match never {});
        }
        // Insert a new colliding key `d`, then update `a` and `n` with fresh equal key objects.
        let v5 = v(5);
        let v6 = v(6);
        let v7 = v(7);
        root = phm_insert_move_to_end(root, h_coll, 1, kd1.clone(), v5.clone());
        root = phm_insert_move_to_end(root, h_coll, 1, ka2, v6.clone());
        root = phm_insert_move_to_end(root, h_uniq, 1, kn2, v7.clone());

        // Descend to the collision node at `h_coll`: order must be [b, c, d, a] with `ka1` kept.
        let mut cur = root.borrow();
        let mut h = h_coll;
        let coll = loop {
            match cur.view() {
                lean::PhmNodeView::Collision(c) => break c,
                lean::PhmNodeView::Entries(n) => {
                    let lean::PhmEntryView::Ref(r) = n.es().get((h & 31) as usize).unwrap().view() else {
                        panic!("expected Ref along collision path");
                    };
                    cur = r.node();
                    h >>= 5;
                }
            }
        };
        assert_eq!(coll.ks().len(), 4);
        assert!(coll.ks().get(0).unwrap().erase().same(kb1.borrow().erase()));
        assert!(coll.ks().get(1).unwrap().erase().same(kc1.borrow().erase()));
        assert!(coll.ks().get(2).unwrap().erase().same(kd1.borrow().erase()));
        assert!(coll.ks().get(3).unwrap().erase().same(ka1.borrow().erase()));
        assert!(coll.vs().get(3).unwrap().erase().same(v6.borrow().erase()));

        // Updating a unique key in an `Entries` slot also preserves the first-seen key object.
        let mut cur = root.borrow();
        let mut h = h_uniq;
        let entry = loop {
            let lean::PhmNodeView::Entries(n) = cur.view() else { panic!("expected Entries") };
            match n.es().get((h & 31) as usize).unwrap().view() {
                lean::PhmEntryView::Entry(e) => break e,
                lean::PhmEntryView::Ref(r) => {
                    cur = r.node();
                    h >>= 5;
                }
                lean::PhmEntryView::Null => panic!("missing unique key"),
            }
        };
        assert!(entry.key().erase().same(kn1.borrow().erase()));
        assert!(entry.val().erase().same(v7.borrow().erase()));
    }

    fn force_phm<C: Core>(
        rt: &mut Rt<H<C>>,
        node: Ref<'_, lean::DiscrTree<lean::MetaSimpTheorem>>,
    ) -> Obj<lean::DiscrTree<lean::MetaSimpTheorem>> {
        match node.view() {
            lean::PhmNodeView::Entries(n) => {
                let es: Vec<Obj> = n
                    .es()
                    .iter()
                    .map(|e| match e.view() {
                        lean::PhmEntryView::Null => Obj::scalar(2),
                        lean::PhmEntryView::Ref(r) => {
                            let child = force_phm(rt, r.node());
                            Obj::ctor(1, [child.erase()], 0)
                        }
                        lean::PhmEntryView::Entry(en) => {
                            let v = force_trie(rt, en.val());
                            Obj::ctor(0, [en.key().to_owned().erase(), v.erase()], 0)
                        }
                    })
                    .collect();
                Obj::ctor(0, [Obj::array(es.into_iter())], 0).downcast().unwrap()
            }
            lean::PhmNodeView::Collision(c) => {
                let vs: Vec<_> = c.vs().iter().map(|v| force_trie(rt, v)).collect();
                Obj::ctor(1, [c.ks().to_owned().erase(), Obj::array_of(vs.into_iter()).erase()], 0)
                    .downcast()
                    .unwrap()
            }
        }
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn summary_of_module_roots_extend_and_merge_tries_equal_lean() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            crate::elab::lean_meta::set_imports(&["Lean".into()]);
            let mut layer = crate::elab::lean_meta::Meta::<Native>::load().expect("meta image");
            let mut e = crate::elab::Elab::new(Native::new(
                crate::env::Store::empty(),
                crate::env::Env::new(Vec::new()),
                crate::info::Info::default(),
            ));
            layer.rt.with_test_elab(&mut e, |rt| {
                let fns = SummaryMergeFns::lookup(rt).expect("4.37 summary merge functions");
                let lean_of_roots = rt
                    .find_str("Lean.Meta.DiscrTree.ofModuleRoots._at_.Lean.Meta.SimpModuleSummary.addImported.spec_8")
                    .expect("Lean SimpModuleSummary ofModuleRoots");
                let lean_merge_tries = rt
                    .find_str(<lean_rt::overrides::DiscrTreeMergeTriesSimp as lean_rt::typed::Signature>::NAME)
                    .expect("Lean SimpModuleSummary mergeTries");
                // Disable ALL Rust summary merge overrides while building and fully forcing the
                // stock Lean reference trees so `expected` exercises Lean's own `mergeGroup` and `mergeTries`.
                let saved_merge_tries = (
                    rt.fns[lean_merge_tries as usize].kind.clone(),
                    rt.fns[lean_merge_tries as usize].host,
                );
                let saved_merge_lam = (
                    rt.fns[fns.simp_merge_group_lam as usize].kind.clone(),
                    rt.fns[fns.simp_merge_group_lam as usize].host,
                );
                force_ir(rt, lean_of_roots);
                force_ir(rt, lean_merge_tries);
                force_ir(rt, fns.simp_merge_group_lam);

                let ka = mk_const_key("SumTest.collA", Some(77), 0);
                let kb = mk_const_key("SumTest.collB", Some(77), 0);
                let kc = mk_const_key("SumTest.collC", Some(77), 0);
                let ku = mk_const_key("SumTest.uniq", None, 2);
                let kbig: Obj<DiscrKey> = Obj::ctor(
                    2,
                    [Obj::ctor(0, [Obj::<Nat>::of_big((num_bigint::BigInt::from(1u64) << 64) + 1u64).erase()], 0)],
                    0,
                )
                .downcast()
                .expect("DiscrKey.lit big nat");
                let ksub1 = mk_const_key("SumTest.sub1", None, 0);
                let ksub2 = mk_const_key("SumTest.sub2", None, 0);

                // Module 1 (prefix): ka -> ksub1 -> suffix([ksub1, ksub2], 1, t1), kb (suffix), ku (node), kbig (big nat lit > 2^64).
                let m1 = Obj::array_of([
                    Obj::pair(ka.clone(), Obj::<DiscrTrie<lean::MetaSimpTheorem>>::chain(ksub1.clone(), mk_suffix_trie(&[ksub1.clone(), ksub2.clone()], 1, mk_simp_thm("SumTest.t1", 10)))),
                    Obj::pair(kb.clone(), mk_suffix_trie(&[ksub1.clone()], 0, mk_simp_thm("SumTest.t2", 20))),
                    Obj::pair(ku.clone(), Obj::<DiscrTrie<lean::MetaSimpTheorem>>::node(Obj::array_of([mk_simp_thm("SumTest.t3", 30)].into_iter()), Obj::empty())),
                    Obj::pair(kbig.clone(), mk_suffix_trie(&[ksub1.clone()], 0, mk_simp_thm("SumTest.tbig1", 60))),
                ].into_iter());
                // Module 2 (prefix): kc (new colliding), kb (second trie for kb -> lazy in prefix).
                let m2 = Obj::array_of([
                    Obj::pair(kc.clone(), mk_suffix_trie(&[ksub2.clone()], 1, mk_simp_thm("SumTest.t4", 40))),
                    Obj::pair(kb.clone(), mk_suffix_trie(&[ksub1.clone()], 0, mk_simp_thm("SumTest.t2", 25))),
                ].into_iter());
                // Module 3 (tail): ka (moves ka after kb/kc in collision node + creates nested lazy merge under ksub1), kbig (merges big nat lit).
                let m3 = Obj::array_of([
                    Obj::pair(ka.clone(), Obj::<DiscrTrie<lean::MetaSimpTheorem>>::node(
                        Obj::array_of([mk_simp_thm("SumTest.t5", 50)].into_iter()),
                        Obj::array_of([Obj::pair(ksub1.clone(), mk_suffix_trie(&[ksub1.clone(), ksub2.clone()], 1, mk_simp_thm("SumTest.t1", 99)))].into_iter()),
                    )),
                    Obj::pair(kbig.clone(), mk_suffix_trie(&[ksub2.clone()], 0, mk_simp_thm("SumTest.tbig2", 61))),
                ].into_iter());

                let mods_lean = Obj::array_of([m1.clone(), m2.clone(), m3.clone()].into_iter());
                let expected_raw: Obj<lean::DiscrTree<lean::MetaSimpTheorem>> = rt
                    .call_objs(lean_of_roots, vec![mods_lean.erase()])
                    .expect("Lean ofModuleRoots")
                    .downcast()
                    .expect("DiscrTree");
                let expected = force_phm(rt, expected_raw.borrow());

                let pair_ts = Obj::array_of([
                    Obj::<DiscrTrie<lean::MetaSimpTheorem>>::chain(ksub1.clone(), mk_suffix_trie(&[ksub1.clone(), ksub2.clone()], 1, mk_simp_thm("SumTest.t1", 10))),
                    Obj::<DiscrTrie<lean::MetaSimpTheorem>>::node(
                        Obj::array_of([mk_simp_thm("SumTest.t5", 50)].into_iter()),
                        Obj::array_of([Obj::pair(ksub1.clone(), mk_suffix_trie(&[ksub1.clone(), ksub2.clone()], 1, mk_simp_thm("SumTest.t1", 99)))].into_iter()),
                    ),
                    mk_suffix_trie(&[ksub1.clone()], 1, mk_simp_thm("SumTest.t5", 55)),
                ].into_iter());
                let expected_merged_raw: Obj<DiscrTrie<lean::MetaSimpTheorem>> = rt
                    .call_objs(lean_merge_tries, vec![pair_ts.clone().erase()])
                    .expect("Lean mergeTries")
                    .downcast()
                    .expect("Trie");
                let f_exp = force_trie(rt, expected_merged_raw.borrow());

                // Restore Rust summary overrides before evaluating all actual paths.
                rt.fns[lean_merge_tries as usize].kind = saved_merge_tries.0;
                rt.fns[lean_merge_tries as usize].host = saved_merge_tries.1;
                rt.fns[fns.simp_merge_group_lam as usize].kind = saved_merge_lam.0;
                rt.fns[fns.simp_merge_group_lam as usize].host = saved_merge_lam.1;

                // Cold uncached `of_module_roots`: forcing top-level & nested thunks must match
                // Lean and charge identical (0) merge heartbeats (checked inside `assert_phm_eq`).
                let (actual_full, thunks) = of_module_roots::<Native, SimpTheorem>(
                    rt,
                    &[m1.borrow(), m2.borrow(), m3.borrow()],
                    fns.simp_merge_group_lam,
                    true,
                );
                assert!(!thunks.is_empty());
                assert!(thunks.iter().all(|t| t.borrow().is_task_shared_cell()));
                assert_phm_eq(rt, actual_full.borrow(), expected.borrow());

                // Warm a persistent prefix over [m1, m2] and extend with [m3]: must match stock
                // Lean bit-for-bit, including collision-node order [kc, kb, ka] and lazy merges.
                m1.borrow().erase().lasting();
                m2.borrow().erase().lasting();
                m3.borrow().erase().lasting();
                realize::certify_pure_root(rt, m1.borrow().erase());
                realize::certify_pure_root(rt, m2.borrow().erase());
                realize::certify_pure_root(rt, m3.borrow().erase());
                warm_discr_prefix::<Native, SimpTheorem>(rt, 9999, 0, &[m1.borrow(), m2.borrow()], fns.simp_merge_group_lam);
                let (actual_ext, ext_ok) = build_cached_discr_tree::<Native, SimpTheorem>(
                    rt,
                    9999,
                    0,
                    &[m1.borrow(), m2.borrow(), m3.borrow()],
                    fns.simp_merge_group_lam,
                );
                assert!(ext_ok);

                // Force ONLY the outer `ka` thunk before `end_module`, leaving its nested `ksub1`
                // merge thunk unforced, and verify 0 merge heartbeats on cold forcing.
                let beats_ext = <H<Native> as Host>::heartbeats(rt);
                let (_, ka_trie) = phm::phm_find(actual_ext.borrow(), DiscrKeyKey::hash_key(ka.borrow()), |k| {
                    Ok::<_, Infallible>(key_eq_typed(k, ka.borrow()))
                })
                .unwrap()
                .expect("ka entry");
                let ConcreteDiscrTrie::Lazy { t: ka_thunk } = ka_trie.try_concrete().unwrap() else {
                    panic!("expected outer lazy thunk for ka");
                };
                let forced_ka = lean_rt::prims::sys::thunk_force(rt, ka_thunk).expect("force outer ka");
                assert_eq!(<H<Native> as Host>::heartbeats(rt), beats_ext);
                // Confirm the forced `ka` node contains a nested unforced task-shared lazy thunk at `ksub1`.
                let ConcreteDiscrTrie::Node { children, .. } = forced_ka
                    .borrow()
                    .downcast::<DiscrTrie<lean::MetaSimpTheorem>>()
                    .unwrap()
                    .try_concrete()
                    .unwrap()
                else {
                    panic!("expected forced ka Node");
                };
                let ConcreteDiscrTrie::Lazy { t: nested_thunk } = children.get(0).unwrap().snd().try_concrete().unwrap() else {
                    panic!("expected nested lazy thunk under ksub1");
                };
                assert!(nested_thunk.is_task_shared_cell());
                assert!(nested_thunk.thunk_value_owned().is_none());

                // Simulate a sibling module boundary: clears `Objects::escaped` and `escaped_cells`.
                realize::end_module_for_test(rt);
                assert!(!realize::is_escaped(rt, actual_ext.borrow().erase()));

                // Sibling cache hit must re-register BOTH outer and nested thunks and pass
                // `certify_escaped` (verified under `LEAP_VERIFY_PURE_PUBLISH=1`), and forcing the
                // remaining nested thunk must match the cold path's 0-heartbeat force semantics.
                let (actual_cached, cached_ok) = build_cached_discr_tree::<Native, SimpTheorem>(
                    rt,
                    9999,
                    0,
                    &[m1.borrow(), m2.borrow(), m3.borrow()],
                    fns.simp_merge_group_lam,
                );
                assert!(cached_ok);
                assert!(actual_cached.borrow().erase().same(actual_ext.borrow().erase()));
                assert!(realize::is_escaped(rt, actual_cached.borrow().erase()));
                assert_phm_eq(rt, actual_cached.borrow(), expected.borrow());

                // Direct `merge_tries_rust` vs pure-Lean `mergeTries`.
                let actual_merged = merge_tries_rust::<Native, SimpTheorem>(rt, pair_ts, fns.simp_merge_group_lam)
                    .expect("merge_tries_rust")
                    .expect("concrete inputs");
                let f_act = force_trie(rt, actual_merged.borrow());
                super::super::tests::same(f_act.borrow().erase(), f_exp.borrow().erase());

                // Bounded `ScopedEntries` cache: 32 unique scoped namespaces + 8 divergent views
                // must match Lean's `ScopedEntries.insert` and retain at most `MAX_CACHED_FINAL_PER_SLOT`
                // final maps (never intermediate `SMap`s).
                let simp_ext_fn = rt.find_str("Lean.Meta.simpExtension").expect("simpExtension");
                let simp_ext = rt.call_objs(simp_ext_fn, Vec::new()).expect("simpExtension obj");
                let descr = simp_ext.borrow().field(0).to_owned();
                let mut scoped_arrays: Vec<Obj> = Vec::new();
                for j in 0..32usize {
                    let ns = Obj::<lean::Name>::of_str(&format!("ScpNs.n{j}")).erase();
                    let entry = Obj::ctor(1, [ns, Obj::scalar(j + 1)], 0);
                    let arr = Obj::array([entry].into_iter());
                    arr.borrow().lasting();
                    realize::certify_pure_root(rt, arr.borrow());
                    scoped_arrays.push(arr);
                }
                let ext_entries: Vec<Option<Ref<'_>>> = scoped_arrays.iter().map(|a| Some(a.borrow())).collect();
                let (actual_scoped, scoped_pure) = build_scoped_entries(rt, 9998, descr.borrow(), fns, &ext_entries, false)
                    .expect("build_scoped_entries");
                assert!(scoped_pure);
                assert_eq!(rt.host.exts.summary_cache.scoped_final[&9998].entries.len(), 1);
                // Reference fold using Lean's `ScopedEntries.insert` directly.
                let mut expected_scoped = rt.host.exts.summary_cache.empty_scoped.clone().unwrap().into_obj();
                for j in 0..32usize {
                    let ns = Obj::<lean::Name>::of_str(&format!("ScpNs.n{j}")).erase();
                    expected_scoped = env::helper_obj(rt, fns.scoped_insert, [expected_scoped, ns, Obj::scalar(j + 1)])
                        .expect("Lean ScopedEntries.insert");
                }
                // Check every inserted namespace via `Lean.SMap.find?` on the stage-1 map.
                let find_fn = rt.find_str("Lean.SMap.find?._at_.Lean.ScopedEnvExtension.ScopedEntries.insert.spec_0._redArg")
                    .expect("SMap.find? for ScopedEntries");
                for j in 0..32usize {
                    let ns = Obj::<lean::Name>::of_str(&format!("ScpNs.n{j}")).erase();
                    let got = rt.call_objs(find_fn, vec![actual_scoped.clone(), ns.clone()]).expect("find actual");
                    let exp = rt.call_objs(find_fn, vec![expected_scoped.clone(), ns]).expect("find expected");
                    assert!(!got.borrow().is_scalar() && !exp.borrow().is_scalar());
                    let (got_pa, exp_pa) = (got.borrow().field(0), exp.borrow().field(0));
                    assert_eq!(got_pa.field(2).unbox(), exp_pa.field(2).unbox());
                    assert_eq!(got_pa.field(1).array_get(0).unbox(), j + 1);
                    assert_eq!(exp_pa.field(1).array_get(0).unbox(), j + 1);
                }
                // Divergent views beyond `MAX_CACHED_FINAL_PER_SLOT` stay strictly bounded.
                for len in 25..=32usize {
                    let _ = build_scoped_entries(rt, 9998, descr.borrow(), fns, &ext_entries[..len], false)
                        .expect("divergent view");
                }
                assert_eq!(
                    rt.host.exts.summary_cache.scoped_final[&9998].entries.len(),
                    MAX_CACHED_FINAL_PER_SLOT
                );
            });
        }).unwrap().join().unwrap();
    }
}
