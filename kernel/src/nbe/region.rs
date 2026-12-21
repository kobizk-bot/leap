//! Reclaim long reductions by copying live values past a persistent prefix.
//! The caller suspends its arena IDs while a loop owns a region. The loop
//! remaps its live roots together before resuming or returning a result.
use super::*;

/// Values allocated within a declaration attempt before a region may open.
pub(super) const REGION_TRIGGER: usize = 1_000_000;
/// Values allocated within a single `whnf_walk` or `conv` loop before opening a frame.
pub(super) const REGION_INNER_TRIGGER: usize = 256 * 1024;
#[derive(Default)]
pub(super) struct ScratchTables {
    pub(super) neus: NeuIndex,
    pub(super) extended: EnvIndex,
    pub(super) frame_ids: EnvIndex,
    pub(super) sorts: Table<V>,
    pub(super) vars: Table<V>,
    pub(super) heads: Table<V>,
    pub(super) nat_ids: FxHashMap<Arc<BigUint>, V>,
    pub(super) subst_ids: Table<u32>,
    pub(super) literals: FxHashMap<Expr, V>,
    pub(super) closures: FxHashMap<(bool, Expr, EnvId, Expr), V>,
    pub(super) sparse_envs: FxHashMap<(u32, Vec<(u32, V)>), EnvId>,
    pub(super) eval: Table<V>,
    pub(super) whnf: Table<V>,
    pub(super) unfolded: Table<V>,
    pub(super) infer: Table<(V, u32)>,
    pub(super) types: FxHashMap<V, V>,
    pub(super) checked: Table<V>,
    pub(super) props: FxHashMap<V, bool>,
    pub(super) equal: [Table<()>; 2],
    pub(super) unequal: [Table<()>; 2],
    pub(super) incongruent: [Table<()>; 2],
    /// Candidates for retaining the results of repeated reductions.
    pub(super) expensive_whnf: Vec<(u64, V)>,
}

impl ScratchTables {
    pub(super) fn clear(&mut self) {
        self.neus.clear();
        self.extended.clear();
        self.frame_ids.clear();
        self.sorts.clear();
        self.vars.clear();
        self.heads.clear();
        self.nat_ids.clear();
        self.subst_ids.clear();
        self.literals.clear();
        self.closures.clear();
        self.sparse_envs.clear();
        self.eval.clear();
        self.whnf.clear();
        self.unfolded.clear();
        self.infer.clear();
        self.types.clear();
        self.checked.clear();
        self.props.clear();
        self.equal[0].clear();
        self.equal[1].clear();
        self.unequal[0].clear();
        self.unequal[1].clear();
        self.incongruent[0].clear();
        self.incongruent[1].clear();
        self.expensive_whnf.clear();
    }
}

pub(super) struct RegionFrame {
    pub(super) vals_mark: usize,
    pub(super) spines_mark: usize,
    pub(super) spine_args_mark: usize,
    pub(super) envs_mark: usize,
    pub(super) frame_values_mark: usize,
    pub(super) nats_mark: usize,
    pub(super) nats_bytes_mark: usize,
    pub(super) substs_mark: usize,
    pub(super) locals_mark: usize,
    pub(super) next_ckpt: usize,
    /// Slots removed by checkpoints, net of the values reinstalled.
    pub(super) reclaimed: usize,
    pub(super) scratch: ScratchTables,
}

#[derive(Clone, Copy)]
enum ValRef {
    Pre(V),
    Plan(usize),
}

#[derive(Clone, Copy)]
enum EnvRef {
    Pre(EnvId),
    Plan(usize),
}

#[derive(Clone, Copy)]
enum SubstRef {
    None,
    Pre(u32),
    Plan(usize),
}

enum EvacHead {
    Const(Name, List, Class),
    Var(u32, ValRef),
    Local(u32),
    Let(ValRef, ValRef),
    Proj(Name, u32, ValRef),
    Stuck(ValRef),
}

enum EvacVal {
    Sort(Level),
    Str(Expr),
    Nat(usize),
    Lam(Expr, EnvRef, Expr),
    Pi(Expr, EnvRef, Expr),
    LamType(ValRef, EnvRef, Expr),
    Neutral(EvacHead, Vec<ValRef>),
}

enum EvacItem {
    SubstRoot {
        key: u64,
        params: Arc<[Name]>,
        levels: List,
    },
    EnvCons {
        parent: EnvRef,
        value: ValRef,
        len: u32,
        subst: SubstRef,
    },
    EnvDense {
        len: u32,
        subst: SubstRef,
        values: Vec<ValRef>,
    },
    EnvPruned {
        indexed: bool,
        parent: EnvRef,
        len: u32,
        subst: SubstRef,
        presence: u64,
        values: Vec<ValRef>,
    },
    Val(EvacVal, bool),
}

enum EvacWork {
    Val(V, bool),
    Env(EnvId, bool),
    Subst(u32),
}

struct EvacPlan {
    items: Vec<EvacItem>,
    nats: Vec<Arc<BigUint>>,
    /// `(old_val_plan_idx, target_ref)` pairs applied after structural reinstallation.
    whnf_stamps: Vec<(usize, ValRef)>,
    root_refs: Vec<ValRef>,
    evacuated_vals: usize,
}

const MAX_REDO_KEYS: usize = 65_536;
const MAX_REDO_ROOTS: usize = 32_768;

/// A repeat can retain a value, never supply a result. Even a collision
/// simply copies another valid root through the ordinary evacuation path.
fn redo_roots(seen: &mut FxHashMap<u64, ()>, frame: &RegionFrame, roots: &mut Vec<V>) -> Vec<u64> {
    let mut pinned = Vec::new();
    for &(fp, v) in &frame.scratch.expensive_whnf {
        if v.0 as usize >= frame.vals_mark && seen.contains_key(&fp) {
            roots.push(v);
            pinned.push(fp);
        }
    }
    // A repeat must cross a checkpoint or exit. Two occurrences in the
    // current frame alone do not show any work has been repeated.
    for &(fp, v) in &frame.scratch.expensive_whnf {
        if seen.len() >= MAX_REDO_KEYS {
            break;
        }
        if v.0 as usize >= frame.vals_mark {
            seen.insert(fp, ());
        }
    }
    pinned
}

/// All structural dependencies precede their users in the copy plan.
fn plan_index(index: &FxHashMap<u32, usize>, id: u32) -> usize {
    *index.get(&id).expect("missing copy plan dependency")
}

fn plan_values(values: &[V], mark: usize, index: &FxHashMap<u32, usize>) -> Vec<ValRef> {
    let mut refs = Vec::new();
    for &v in values {
        refs.push(if (v.0 as usize) < mark {
            ValRef::Pre(v)
        } else {
            ValRef::Plan(plan_index(index, v.0))
        });
    }
    refs
}

fn resolve_values(refs: Vec<ValRef>, installed: &[V]) -> Vec<V> {
    let mut values = Vec::new();
    for reference in refs {
        values.push(match reference {
            ValRef::Pre(v) => v,
            ValRef::Plan(i) => installed[i],
        });
    }
    values
}

impl Engine<'_> {
    /// Bounded hint for repeated reductions. It omits arena IDs that may
    /// be reused and only selects roots for copying.
    fn val_fingerprint(&self, v: V, depth: u8) -> u64 {
        let mut h: u64 = 0x517c_c1b7_2722_0a95;
        let mix = |acc: &mut u64, x: u64| {
            *acc = acc.wrapping_mul(0x9e37_79b9_7f4a_7c15) ^ x;
        };
        if depth == 0 {
            mix(&mut h, 0xff);
            return h;
        }
        match self.s.vals[v.0 as usize].val {
            Val::Sort(l) => {
                mix(&mut h, 1);
                mix(&mut h, u64::from(l));
            }
            Val::Str(e) => {
                mix(&mut h, 2);
                mix(&mut h, u64::from(e));
            }
            Val::Nat(i) => {
                mix(&mut h, 3);
                let big = &self.s.nats[i as usize];
                mix(&mut h, big.to_u64().unwrap_or(big.bits()));
            }
            Val::Lam(d, _, b) => {
                mix(&mut h, 4);
                mix(&mut h, pack(d, b));
            }
            Val::Pi(d, _, b) => {
                mix(&mut h, 5);
                mix(&mut h, pack(d, b));
            }
            Val::LamType(dom, _, b) => {
                mix(&mut h, 6);
                mix(&mut h, u64::from(b));
                mix(&mut h, self.val_fingerprint(dom, depth - 1));
            }
            Val::Neutral(head, sp) => {
                mix(&mut h, 7);
                match head {
                    Head::Const(n, ls, _) => {
                        mix(&mut h, 11);
                        mix(&mut h, pack(n, ls.0));
                    }
                    Head::Var(lv, ty) => {
                        mix(&mut h, 12);
                        mix(&mut h, u64::from(lv));
                        mix(&mut h, self.val_fingerprint(ty, depth - 1));
                    }
                    Head::Local(lid) => {
                        mix(&mut h, 13);
                        mix(&mut h, u64::from(lid));
                    }
                    Head::Let(val, ty) => {
                        mix(&mut h, 16);
                        mix(&mut h, self.val_fingerprint(val, depth - 1));
                        mix(&mut h, self.val_fingerprint(ty, depth - 1));
                    }
                    Head::Proj(n, idx, r) => {
                        mix(&mut h, 14);
                        mix(&mut h, pack(n, idx));
                        mix(&mut h, self.val_fingerprint(r, depth - 1));
                    }
                    Head::Stuck(f) => {
                        mix(&mut h, 15);
                        mix(&mut h, self.val_fingerprint(f, depth - 1));
                    }
                }
                let spn = self.s.spines[sp as usize];
                mix(&mut h, u64::from(spn.len));
                let start = spn.start as usize;
                let end = start + (spn.len as usize).min(8);
                for &a in &self.s.spine_args[start..end] {
                    mix(&mut h, self.val_fingerprint(a, depth - 1));
                }
            }
            Val::Unused => {}
        }
        h
    }

    #[inline]
    pub(super) fn record_expensive_whnf(&mut self, v: V) {
        if let Some(frame) = self.region.as_ref() {
            if (v.0 as usize) >= frame.vals_mark && frame.scratch.expensive_whnf.len() < MAX_REDO_ROOTS {
                let fp = self.val_fingerprint(v, 5);
                if let Some(active) = &mut self.region {
                    active.scratch.expensive_whnf.push((fp, v));
                }
            }
        }
    }

    #[inline(always)]
    pub(super) fn in_region(&self) -> bool {
        self.region.is_some()
    }

    #[inline(always)]
    pub(super) fn active_vals_mark(&self) -> u32 {
        self.region.as_ref().map_or(u32::MAX, |f| f.vals_mark as u32)
    }

    #[inline(always)]
    pub(super) fn active_envs_mark(&self) -> u32 {
        self.region.as_ref().map_or(u32::MAX, |f| f.envs_mark as u32)
    }

    #[inline(always)]
    pub(super) fn get_whnf(&self, v: V) -> Option<V> {
        let w = self.s.vals[v.0 as usize].whnf_or_domain;
        if w != NONE {
            return Some(V(w));
        }
        if let Some(f) = &self.region
            && (v.0 as usize) < f.vals_mark
        {
            return f.scratch.whnf.get(u64::from(v.0));
        }
        None
    }

    #[inline(always)]
    pub(super) fn set_red(&mut self, v: V, red: u32) {
        if let Some(frame) = &self.region
            && (v.0 as usize) < frame.vals_mark
        {
            return;
        }
        self.s.vals[v.0 as usize].red = red;
    }

    #[inline(always)]
    pub(super) fn set_whnf(&mut self, v: V, out: V) {
        if let Some(f) = &mut self.region
            && (v.0 as usize) < f.vals_mark
        {
            let key = u64::from(v.0);
            if f.scratch.whnf.get(key).is_none() {
                f.scratch.whnf.insert(key, out);
            }
            return;
        }
        self.s.vals[v.0 as usize].whnf_or_domain = out.0;
    }

    #[inline(always)]
    pub(super) fn set_domain(&mut self, v: V, dom: V) {
        if let Some(frame) = &self.region
            && (v.0 as usize) < frame.vals_mark
        {
            return;
        }
        self.s.vals[v.0 as usize].whnf_or_domain = dom.0;
    }

    /// Admit a long conversion or a reduction outside a numeral scan.
    #[cold]
    #[inline(never)]
    pub(super) fn maybe_open_region(&mut self, loop_entry_vals: usize) -> bool {
        if self.s.vals.len().saturating_sub(loop_entry_vals) < REGION_INNER_TRIGGER {
            return false;
        }
        let cur_vals = self.s.vals.len();
        if self.probe.is_some() || self.first_trial_env != NONE {
            return false;
        }
        if self.region.is_some() || cur_vals < self.region_at {
            return false;
        }
        // Keep enough of the persistent prefix to force the same release
        // before any later finite check can reuse the worker's store.
        if self.s.table_live_size() <= crate::parse::STORE_BYTES * 3 {
            self.region_at = cur_vals.saturating_add(REGION_INNER_TRIGGER);
            return false;
        }
        self.open_region();
        true
    }

    #[cold]
    pub(super) fn open_region(&mut self) {
        self.region = Some(Box::new(RegionFrame {
            vals_mark: self.s.vals.len(),
            spines_mark: self.s.spines.len(),
            spine_args_mark: self.s.spine_args.len(),
            envs_mark: self.s.envs.len(),
            frame_values_mark: self.s.frame_values.len(),
            nats_mark: self.s.nats.len(),
            nats_bytes_mark: self.s.nats_bytes,
            substs_mark: self.s.substs.len(),
            locals_mark: self.s.locals.len(),
            next_ckpt: REGION_INNER_TRIGGER,
            reclaimed: 0,
            scratch: ScratchTables::default(),
        }));
    }

    /// Stop remapping once the prefix and all fresh allocations in this
    /// walk exceed the value ID space. Brent then sees stable IDs even
    /// for a cycle longer than a checkpoint interval.
    #[inline]
    pub(super) fn region_should_checkpoint(&self) -> bool {
        if let Some(frame) = self.region.as_ref() {
            self.s.locals.len() == frame.locals_mark
                && self.s.vals.len().saturating_sub(frame.vals_mark) >= frame.next_ckpt
                && self.s.vals.len().saturating_add(frame.reclaimed) <= STUCK as usize
        } else {
            false
        }
    }

    /// Evacuate all post-mark values/envs/substs reachable from `roots` (iteratively, no recursion).
    /// `roots[..live_root_count]` are active loop roots (eligible for 1-hop `whnf_or_domain` preservation);
    /// `roots[live_root_count..]` are pre-mark `region_whnf` targets (already 1 hop, traversed structurally only).
    fn evacuate(
        &self,
        roots: &[V],
        live_root_count: usize,
        vals_mark: usize,
        envs_mark: usize,
        substs_mark: usize,
        frame_ids: &EnvIndex,
    ) -> EvacPlan {
        let mut items: Vec<EvacItem> = Vec::new();
        let mut nats: Vec<Arc<BigUint>> = Vec::new();
        let mut val_map: FxHashMap<u32, usize> = FxHashMap::default();
        let mut env_map: FxHashMap<u32, usize> = FxHashMap::default();
        let mut subst_map: FxHashMap<u32, usize> = FxHashMap::default();
        let mut seen_vals: FxHashMap<u32, ()> = FxHashMap::default();
        let mut seen_envs: FxHashMap<u32, ()> = FxHashMap::default();
        let mut pending_stamps: Vec<(V, V)> = Vec::new();
        let mut work: Vec<EvacWork> = Vec::new();
        let mut evacuated_vals: usize = 0;

        let s = &self.s;

        // Collect stamps only for the structural graph of the live roots.
        // Then copy the stamp targets and the side-table targets without
        // following a second layer of stamps.
        let mut pass_roots: Vec<V> = roots[..live_root_count].to_vec();
        let mut extra_roots: Vec<V> = roots[live_root_count..].to_vec();
        let mut pass: u8 = 0;

        loop {
            let collect_stamps = pass == 0;
            while let Some(root) = pass_roots.pop() {
                if (root.0 as usize) < vals_mark || val_map.contains_key(&root.0) {
                    continue;
                }
                work.push(EvacWork::Val(root, false));
                while let Some(item) = work.pop() {
                    match item {
                        EvacWork::Subst(k) => {
                            if (k as usize) < substs_mark || subst_map.contains_key(&k) {
                                continue;
                            }
                            let sb = &s.substs[k as usize];
                            let idx = items.len();
                            items.push(EvacItem::SubstRoot {
                                key: *self.region_subst_keys.get(&k).expect("missing substitution key"),
                                params: sb.params.clone(),
                                levels: sb.levels,
                            });
                            subst_map.insert(k, idx);
                            if (sb.root.0 as usize) >= envs_mark {
                                env_map.insert(sb.root.0, idx);
                            }
                        }
                        EvacWork::Env(e, false) => {
                            if (e.0 as usize) < envs_mark || seen_envs.insert(e.0, ()).is_some() {
                                continue;
                            }
                            let node = s.envs[e.0 as usize];
                            // A zero-mask pruned frame can also be empty and
                            // carry a substitution. Only its root is installed
                            // by the substitution plan item.
                            if node.is_cons() && node.len == 0 && node.subst != NONE {
                                work.push(EvacWork::Subst(node.subst));
                                continue;
                            }
                            work.push(EvacWork::Env(e, true));
                            if node.subst != NONE
                                && (node.subst as usize) >= substs_mark
                                && !subst_map.contains_key(&node.subst)
                            {
                                work.push(EvacWork::Subst(node.subst));
                            }
                            if node.is_cons() {
                                if (node.parent.0 as usize) >= envs_mark && !seen_envs.contains_key(&node.parent.0) {
                                    work.push(EvacWork::Env(node.parent, false));
                                }
                                if (node.value.0 as usize) >= vals_mark && !seen_vals.contains_key(&node.value.0) {
                                    work.push(EvacWork::Val(node.value, false));
                                }
                            } else if node.is_dense() {
                                let start = node.frame_start() as usize;
                                let end = start + node.len as usize;
                                for &v in &s.frame_values[start..end] {
                                    if (v.0 as usize) >= vals_mark && !seen_vals.contains_key(&v.0) {
                                        work.push(EvacWork::Val(v, false));
                                    }
                                }
                            } else {
                                if node.parent != ROOT
                                    && (node.parent.0 as usize) >= envs_mark
                                    && !seen_envs.contains_key(&node.parent.0)
                                {
                                    work.push(EvacWork::Env(node.parent, false));
                                }
                                if node.presence.is_power_of_two() {
                                    if (node.value.0 as usize) >= vals_mark && !seen_vals.contains_key(&node.value.0) {
                                        work.push(EvacWork::Val(node.value, false));
                                    }
                                } else if node.presence != 0 {
                                    let start = node.frame_start() as usize;
                                    let end = start + node.presence.count_ones() as usize;
                                    for &v in &s.frame_values[start..end] {
                                        if (v.0 as usize) >= vals_mark && !seen_vals.contains_key(&v.0) {
                                            work.push(EvacWork::Val(v, false));
                                        }
                                    }
                                }
                            }
                        }
                        EvacWork::Env(e, true) => {
                            if (e.0 as usize) < envs_mark || env_map.contains_key(&e.0) {
                                continue;
                            }
                            let node = s.envs[e.0 as usize];
                            let sref = if node.subst == NONE {
                                SubstRef::None
                            } else if (node.subst as usize) < substs_mark {
                                SubstRef::Pre(node.subst)
                            } else {
                                SubstRef::Plan(plan_index(&subst_map, node.subst))
                            };
                            let resolve_v = |v: V| -> ValRef {
                                if (v.0 as usize) < vals_mark {
                                    ValRef::Pre(v)
                                } else {
                                    ValRef::Plan(plan_index(&val_map, v.0))
                                }
                            };
                            let resolve_e = |ee: EnvId| -> EnvRef {
                                if (ee.0 as usize) < envs_mark {
                                    EnvRef::Pre(ee)
                                } else {
                                    EnvRef::Plan(plan_index(&env_map, ee.0))
                                }
                            };
                            let evac_item = if node.is_cons() {
                                EvacItem::EnvCons {
                                    parent: resolve_e(node.parent),
                                    value: resolve_v(node.value),
                                    len: node.len,
                                    subst: sref,
                                }
                            } else if node.is_dense() {
                                let start = node.frame_start() as usize;
                                let end = start + node.len as usize;
                                let values = plan_values(&s.frame_values[start..end], vals_mark, &val_map);
                                EvacItem::EnvDense {
                                    len: node.len,
                                    subst: sref,
                                    values,
                                }
                            } else {
                                let values = if node.presence.is_power_of_two() {
                                    vec![resolve_v(node.value)]
                                } else if node.presence != 0 {
                                    let start = node.frame_start() as usize;
                                    let end = start + node.presence.count_ones() as usize;
                                    plan_values(&s.frame_values[start..end], vals_mark, &val_map)
                                } else {
                                    Vec::new()
                                };
                                // Only an indexed frame has the canonical width and
                                // origin determined by the mask and captured cells.
                                let hash = env_frame_hash(&s.envs, &s.frame_values, e);
                                let indexed = frame_ids.get(hash, |id| id == e).is_some();
                                EvacItem::EnvPruned {
                                    indexed,
                                    parent: resolve_e(node.parent),
                                    len: node.len,
                                    subst: sref,
                                    presence: node.presence,
                                    values,
                                }
                            };
                            let idx = items.len();
                            items.push(evac_item);
                            env_map.insert(e.0, idx);
                        }
                        EvacWork::Val(v, false) => {
                            if (v.0 as usize) < vals_mark || seen_vals.insert(v.0, ()).is_some() {
                                continue;
                            }
                            work.push(EvacWork::Val(v, true));
                            let slot = &s.vals[v.0 as usize];
                            if collect_stamps && slot.whnf_or_domain != NONE {
                                pending_stamps.push((v, V(slot.whnf_or_domain)));
                            }
                            match slot.val {
                                Val::Sort(_) | Val::Str(_) | Val::Nat(_) | Val::Unused => {}
                                Val::Lam(_, env, _) | Val::Pi(_, env, _) => {
                                    if (env.0 as usize) >= envs_mark && !seen_envs.contains_key(&env.0) {
                                        work.push(EvacWork::Env(env, false));
                                    }
                                }
                                Val::LamType(dom, env, _) => {
                                    if (dom.0 as usize) >= vals_mark && !seen_vals.contains_key(&dom.0) {
                                        work.push(EvacWork::Val(dom, false));
                                    }
                                    if (env.0 as usize) >= envs_mark && !seen_envs.contains_key(&env.0) {
                                        work.push(EvacWork::Env(env, false));
                                    }
                                }
                                Val::Neutral(head, sp) => {
                                    match head {
                                        Head::Var(_, ty) => {
                                            if (ty.0 as usize) >= vals_mark && !seen_vals.contains_key(&ty.0) {
                                                work.push(EvacWork::Val(ty, false));
                                            }
                                        }
                                        Head::Let(val, ty) => {
                                            if (val.0 as usize) >= vals_mark && !seen_vals.contains_key(&val.0) {
                                                work.push(EvacWork::Val(val, false));
                                            }
                                            if (ty.0 as usize) >= vals_mark && !seen_vals.contains_key(&ty.0) {
                                                work.push(EvacWork::Val(ty, false));
                                            }
                                        }
                                        Head::Proj(_, _, r) | Head::Stuck(r) => {
                                            if (r.0 as usize) >= vals_mark && !seen_vals.contains_key(&r.0) {
                                                work.push(EvacWork::Val(r, false));
                                            }
                                        }
                                        Head::Const(..) | Head::Local(_) => {}
                                    }
                                    let spn = s.spines[sp as usize];
                                    for &a in &s.spine_args[spn.start as usize..spn.end()] {
                                        if (a.0 as usize) >= vals_mark && !seen_vals.contains_key(&a.0) {
                                            work.push(EvacWork::Val(a, false));
                                        }
                                    }
                                }
                            }
                        }
                        EvacWork::Val(v, true) => {
                            if (v.0 as usize) < vals_mark || val_map.contains_key(&v.0) {
                                continue;
                            }
                            let resolve_v = |vv: V| -> ValRef {
                                if (vv.0 as usize) < vals_mark {
                                    ValRef::Pre(vv)
                                } else {
                                    ValRef::Plan(plan_index(&val_map, vv.0))
                                }
                            };
                            let resolve_e = |ee: EnvId| -> EnvRef {
                                if (ee.0 as usize) < envs_mark {
                                    EnvRef::Pre(ee)
                                } else {
                                    EnvRef::Plan(plan_index(&env_map, ee.0))
                                }
                            };
                            let evac_val = match s.vals[v.0 as usize].val {
                                Val::Sort(l) => EvacVal::Sort(l),
                                Val::Str(e) => EvacVal::Str(e),
                                Val::Nat(i) => {
                                    let ni = nats.len();
                                    nats.push(s.nats[i as usize].clone());
                                    EvacVal::Nat(ni)
                                }
                                Val::Lam(d, env, b) => EvacVal::Lam(d, resolve_e(env), b),
                                Val::Pi(d, env, b) => EvacVal::Pi(d, resolve_e(env), b),
                                Val::LamType(d, env, b) => EvacVal::LamType(resolve_v(d), resolve_e(env), b),
                                Val::Neutral(head, sp) => {
                                    let eh = match head {
                                        Head::Const(n, ls, c) => EvacHead::Const(n, ls, c),
                                        Head::Var(lv, ty) => EvacHead::Var(lv, resolve_v(ty)),
                                        Head::Local(id) => EvacHead::Local(id),
                                        Head::Let(val, ty) => EvacHead::Let(resolve_v(val), resolve_v(ty)),
                                        Head::Proj(n, i, r) => EvacHead::Proj(n, i, resolve_v(r)),
                                        Head::Stuck(f) => EvacHead::Stuck(resolve_v(f)),
                                    };
                                    let spn = s.spines[sp as usize];
                                    let args =
                                        plan_values(&s.spine_args[spn.start as usize..spn.end()], vals_mark, &val_map);
                                    EvacVal::Neutral(eh, args)
                                }
                                Val::Unused => unreachable!("evacuating Val::Unused"),
                            };
                            let stuck = s.vals[v.0 as usize].red == STUCK;
                            let idx = items.len();
                            items.push(EvacItem::Val(evac_val, stuck));
                            val_map.insert(v.0, idx);
                            evacuated_vals += 1;
                        }
                    }
                }
            }
            if pass == 0 {
                pass = 1;
                for &(_, w) in &pending_stamps {
                    if (w.0 as usize) >= vals_mark && !val_map.contains_key(&w.0) {
                        pass_roots.push(w);
                    }
                }
            } else if pass == 1 {
                pass = 2;
                pass_roots = std::mem::take(&mut extra_roots);
            } else {
                break;
            }
        }

        let mut whnf_stamps = Vec::new();
        for (old_v, old_w) in pending_stamps {
            let target = if (old_w.0 as usize) < vals_mark {
                ValRef::Pre(old_w)
            } else {
                ValRef::Plan(plan_index(&val_map, old_w.0))
            };
            whnf_stamps.push((plan_index(&val_map, old_v.0), target));
        }
        let root_refs = plan_values(roots, vals_mark, &val_map);

        EvacPlan {
            items,
            nats,
            whnf_stamps,
            root_refs,
            evacuated_vals,
        }
    }

    fn truncate_to_frame(&mut self, frame: &RegionFrame) {
        // Closedness depends only on immutable value structure. Keep facts
        // for the prefix and discard every slot whose ID can be reused.
        self.s.closed.truncate(frame.vals_mark);
        self.s.vals.truncate(frame.vals_mark);
        self.s.spines.truncate(frame.spines_mark);
        self.s.spine_args.truncate(frame.spine_args_mark);
        self.s.envs.truncate(frame.envs_mark);
        self.s.frame_values.truncate(frame.frame_values_mark);
        self.s.nats.truncate(frame.nats_mark);
        self.s.nats_bytes = frame.nats_bytes_mark;
        self.s.substs.truncate(frame.substs_mark);
    }

    /// Rebuild the live graph in scratch at a checkpoint or in the base on exit.
    fn reinstall_plan(&mut self, plan: EvacPlan) -> Vec<V> {
        let mut new_vals: Vec<V> = vec![UNUSED; plan.items.len()];
        let mut new_envs: Vec<EnvId> = vec![ROOT; plan.items.len()];
        let mut new_substs: Vec<u32> = vec![NONE; plan.items.len()];

        for (idx, item) in plan.items.into_iter().enumerate() {
            match item {
                EvacItem::SubstRoot { key, params, levels } => {
                    let existing = self.lookup_subst_id(key);
                    let s_id = if let Some(sid) = existing {
                        sid
                    } else {
                        let sid = id(self.s.substs.len());
                        let root = env_id(self.s.envs.len());
                        self.s.envs.push(EnvNode {
                            parent: root,
                            value: V(0),
                            len: 0,
                            subst: sid,
                            link: root.0,
                            pruned: ROOT,
                            presence: 0,
                        });
                        self.s.substs.push(Subst { params, levels, root });
                        self.insert_subst_id(key, sid);
                        sid
                    };
                    new_substs[idx] = s_id;
                    new_envs[idx] = self.s.substs[s_id as usize].root;
                }
                EvacItem::EnvCons {
                    parent,
                    value,
                    len,
                    subst,
                } => {
                    let p = match parent {
                        EnvRef::Pre(e) => e,
                        EnvRef::Plan(j) => new_envs[j],
                    };
                    let v = match value {
                        ValRef::Pre(vv) => vv,
                        ValRef::Plan(j) => new_vals[j],
                    };
                    let sb = match subst {
                        SubstRef::None => NONE,
                        SubstRef::Pre(k) => k,
                        SubstRef::Plan(j) => new_substs[j],
                    };
                    // Copy the captured substitution. The ordinary extension
                    // index assumes it can be recovered from the parent.
                    let e = env_id(self.s.envs.len());
                    let p_node = self.s.envs[p.0 as usize];
                    let base_id = if p_node.is_frame() || p_node.len == 0 {
                        p
                    } else {
                        p_node.base_env()
                    };
                    let presence = (p_node.presence << 1) | 1;
                    self.s.envs.push(EnvNode {
                        parent: p,
                        value: v,
                        len,
                        subst: sb,
                        link: base_id.0,
                        pruned: ROOT,
                        presence,
                    });
                    new_envs[idx] = e;
                }
                EvacItem::EnvDense { len, subst, values } => {
                    let sb = match subst {
                        SubstRef::None => NONE,
                        SubstRef::Pre(k) => k,
                        SubstRef::Plan(j) => new_substs[j],
                    };
                    let start = frame_id(self.s.frame_values.len());
                    for vr in values {
                        let v = match vr {
                            ValRef::Pre(vv) => vv,
                            ValRef::Plan(j) => new_vals[j],
                        };
                        self.s.frame_values.push(v);
                    }
                    let e = env_id(self.s.envs.len());
                    self.s.envs.push(EnvNode {
                        parent: ROOT,
                        value: V(0),
                        len,
                        subst: sb,
                        link: start | ENV_DENSE,
                        pruned: ROOT,
                        presence: ALL_VARIABLES,
                    });
                    new_envs[idx] = e;
                }
                EvacItem::EnvPruned {
                    indexed,
                    parent,
                    len,
                    subst,
                    presence,
                    values,
                } => {
                    let p = match parent {
                        EnvRef::Pre(e) => e,
                        EnvRef::Plan(j) => new_envs[j],
                    };
                    let sb = match subst {
                        SubstRef::None => NONE,
                        SubstRef::Pre(k) => k,
                        SubstRef::Plan(j) => new_substs[j],
                    };
                    let resolved = resolve_values(values, &new_vals);
                    new_envs[idx] = if indexed {
                        self.intern_frame(sb, presence, &resolved)
                    } else {
                        // Preserve the width and parent of a sparse chain chunk.
                        let (start, inline_v) = if presence.is_power_of_two() {
                            (0, resolved[0])
                        } else {
                            let st = frame_id(self.s.frame_values.len());
                            self.s.frame_values.extend_from_slice(&resolved);
                            (st, V(0))
                        };
                        self.sparse_frame(p, len, sb, presence, start, inline_v)
                    };
                }
                EvacItem::Val(ev, stuck) => {
                    let v = match ev {
                        EvacVal::Sort(l) => {
                            let key = u64::from(l);
                            if let Some(found) = self.lookup_sort(key) {
                                found
                            } else {
                                let v = self.push(Val::Sort(l));
                                self.insert_sort(key, v);
                                v
                            }
                        }
                        EvacVal::Str(e) => {
                            if let Some(found) = self.lookup_literal(e) {
                                found
                            } else {
                                let v = self.push(Val::Str(e));
                                self.insert_literal(e, v);
                                v
                            }
                        }
                        EvacVal::Nat(ni) => {
                            let big = plan.nats[ni].clone();
                            if let Some(found) = self.lookup_nat_id(&big) {
                                found
                            } else {
                                let nat_idx = id(self.s.nats.len());
                                self.s.nats_bytes = self.s.nats_bytes.saturating_add(super::nat_limb_bytes(&big));
                                self.s.nats.push(big.clone());
                                let v = self.push(Val::Nat(nat_idx));
                                self.insert_nat_id(big, v);
                                v
                            }
                        }
                        EvacVal::Lam(d, env, b) => {
                            let e = match env {
                                EnvRef::Pre(ee) => ee,
                                EnvRef::Plan(j) => new_envs[j],
                            };
                            if let Some(found) = self.lookup_closure(false, d, e, b) {
                                found
                            } else {
                                let v = self.push(Val::Lam(d, e, b));
                                self.insert_closure(false, d, e, b, v);
                                v
                            }
                        }
                        EvacVal::Pi(d, env, b) => {
                            let e = match env {
                                EnvRef::Pre(ee) => ee,
                                EnvRef::Plan(j) => new_envs[j],
                            };
                            if let Some(found) = self.lookup_closure(true, d, e, b) {
                                found
                            } else {
                                let v = self.push(Val::Pi(d, e, b));
                                self.insert_closure(true, d, e, b, v);
                                v
                            }
                        }
                        EvacVal::LamType(dom, env, b) => {
                            let d = match dom {
                                ValRef::Pre(vv) => vv,
                                ValRef::Plan(j) => new_vals[j],
                            };
                            let e = match env {
                                EnvRef::Pre(ee) => ee,
                                EnvRef::Plan(j) => new_envs[j],
                            };
                            self.push(Val::LamType(d, e, b))
                        }
                        EvacVal::Neutral(eh, args) => {
                            let head = match eh {
                                EvacHead::Const(n, ls, c) => Head::Const(n, ls, c),
                                EvacHead::Var(lv, ty) => {
                                    let t = match ty {
                                        ValRef::Pre(vv) => vv,
                                        ValRef::Plan(j) => new_vals[j],
                                    };
                                    Head::Var(lv, t)
                                }
                                EvacHead::Local(lid) => Head::Local(lid),
                                EvacHead::Let(val, ty) => {
                                    let vv = match val {
                                        ValRef::Pre(v0) => v0,
                                        ValRef::Plan(j) => new_vals[j],
                                    };
                                    let tt = match ty {
                                        ValRef::Pre(t0) => t0,
                                        ValRef::Plan(j) => new_vals[j],
                                    };
                                    Head::Let(vv, tt)
                                }
                                EvacHead::Proj(n, i, r) => {
                                    let rr = match r {
                                        ValRef::Pre(vv) => vv,
                                        ValRef::Plan(j) => new_vals[j],
                                    };
                                    Head::Proj(n, i, rr)
                                }
                                EvacHead::Stuck(f) => {
                                    let ff = match f {
                                        ValRef::Pre(vv) => vv,
                                        ValRef::Plan(j) => new_vals[j],
                                    };
                                    Head::Stuck(ff)
                                }
                            };
                            let resolved_args = resolve_values(args, &new_vals);
                            // A captured constant may still be opaque after a declaration
                            // appears. Intern its full head, including the captured class,
                            // even when there are no arguments.
                            self.neutral_apply_head(head, &resolved_args)
                        }
                    };
                    if stuck && self.s.vals[v.0 as usize].red == NONE {
                        self.set_red(v, STUCK);
                    }
                    new_vals[idx] = v;
                }
            }
        }

        // Post-pass: apply preserved `whnf_or_domain` stamps (prefix-safe).
        for (v_idx, target_ref) in plan.whnf_stamps {
            let v = new_vals[v_idx];
            let t = match target_ref {
                ValRef::Pre(vv) => vv,
                ValRef::Plan(j) => new_vals[j],
            };
            if self.s.vals[v.0 as usize].whnf_or_domain == NONE {
                if matches!(self.s.vals[v.0 as usize].val, Val::Neutral(..)) {
                    self.set_whnf(v, t);
                } else {
                    self.set_domain(v, t);
                }
            }
        }

        resolve_values(plan.root_refs, &new_vals)
    }

    /// The loop and retained redo roots keep one hop of stamps. Side-table
    /// targets already represent that hop. Remap all roots together so a
    /// shared result is rebuilt once, even when it has several owners.
    fn transfer_region(&mut self, mut frame: Box<RegionFrame>, live: &[V], resume: bool) -> Vec<V> {
        let mut roots = live.to_vec();
        let pinned = redo_roots(&mut self.dropped_whnf_fps, &frame, &mut roots);
        let stamped = roots.len();
        let whnf = frame.scratch.whnf.entries();
        for &(_, target) in &whnf {
            roots.push(target);
        }
        // Keep the remap independent of the host hash map's iteration order.
        let unfolded = frame.scratch.unfolded.entries();
        for &(_, target) in &unfolded {
            roots.push(target);
        }
        let plan = self.evacuate(
            &roots,
            stamped,
            frame.vals_mark,
            frame.envs_mark,
            frame.substs_mark,
            &frame.scratch.frame_ids,
        );
        let before = self.s.vals.len();
        self.truncate_to_frame(&frame);
        if resume {
            frame.scratch.clear();
            frame.next_ckpt = REGION_INNER_TRIGGER.max(plan.evacuated_vals.saturating_mul(4));
            self.region = Some(frame);
        }
        let remapped = self.reinstall_plan(plan);
        if let Some(active) = &mut self.region {
            // Interning can coalesce copies, so use the actual length.
            let removed = before.saturating_sub(self.s.vals.len());
            active.reclaimed = active.reclaimed.saturating_add(removed);
            let mut i = live.len();
            for fp in pinned {
                active.scratch.expensive_whnf.push((fp, remapped[i]));
                i += 1;
            }
        }
        let mut i = stamped;
        for (key, _) in whnf {
            let v = V(key as u32);
            if let Some(active) = &mut self.region {
                active.scratch.whnf.insert(key, remapped[i]);
            } else {
                self.stamp_region_whnf_on_exit(v, remapped[i]);
            }
            i += 1;
        }
        for (key, _) in unfolded {
            self.insert_unfolded(((key >> 32) as Name, List(key as u32)), remapped[i]);
            i += 1;
        }
        #[cfg(any(debug_assertions, test))]
        self.assert_region_roots();
        remapped[..live.len()].to_vec()
    }

    #[cold]
    pub(super) fn checkpoint_region(&mut self, live: &[V]) -> Vec<V> {
        let frame = self.region.take().unwrap();
        self.transfer_region(frame, live, true)
    }

    /// The owner closes its frame before returning a value to the caller.
    #[cold]
    pub(super) fn exit_whnf_region(&mut self, result: Result<V>, trail: &[V]) -> Result<V> {
        let frame = self.region.take().unwrap();
        let out = result?;
        if self.s.locals.len() != frame.locals_mark {
            for &node in trail {
                self.set_whnf(node, out);
            }
            return Ok(out);
        }
        let mark = frame.vals_mark;
        let remapped = self.transfer_region(frame, &[out], false)[0];
        for &node in trail {
            if (node.0 as usize) < mark {
                self.stamp_region_whnf_on_exit(node, remapped);
            }
        }
        Ok(remapped)
    }

    fn stamp_region_whnf_on_exit(&mut self, key: V, target: V) {
        if self.s.vals[key.0 as usize].whnf_or_domain == NONE {
            self.s.vals[key.0 as usize].whnf_or_domain = target.0;
        }
    }

    /// Exit a region-owning `conv`.
    #[cold]
    pub(super) fn exit_conv_region(&mut self, result: Result<bool>, visited: &[u64], eager: usize) -> Result<bool> {
        let frame = self.region.take().unwrap();
        let Ok(verdict) = result else {
            return result;
        };
        if self.s.locals.len() == frame.locals_mark {
            self.truncate_to_frame(&frame);
        }
        let limit = self.s.vals.len();
        for &key in visited {
            if ((key >> 32) as usize) < limit && ((key as u32) as usize) < limit {
                self.insert_conv_verdict(eager, key, verdict);
            }
        }
        #[cfg(any(debug_assertions, test))]
        self.assert_region_roots();
        Ok(verdict)
    }

    // ---- Hot memo scratch helpers (infer, types, checked, props, equal, unequal, incongruent) ----

    #[inline]
    pub(super) fn lookup_infer(&self, key: u64) -> Option<(V, u32)> {
        if let Some(res) = self.s.infer.get(key) {
            return Some(res);
        }
        if let Some(f) = &self.region {
            if let Some(res) = f.scratch.infer.get(key) {
                return Some(res);
            }
        }
        None
    }

    #[inline]
    pub(super) fn insert_infer(&mut self, key: u64, val: (V, u32)) {
        if let Some(f) = &mut self.region {
            f.scratch.infer.insert(key, val);
        } else {
            self.s.infer.insert(key, val);
        }
    }

    #[inline]
    pub(super) fn lookup_type(&self, v: V) -> Option<V> {
        if let Some(&t) = self.s.types.get(&v) {
            return Some(t);
        }
        if let Some(f) = &self.region {
            if let Some(&t) = f.scratch.types.get(&v) {
                return Some(t);
            }
        }
        None
    }

    #[inline]
    pub(super) fn insert_type(&mut self, v: V, t: V) {
        if let Some(f) = &mut self.region {
            f.scratch.types.insert(v, t);
        } else {
            self.s.types.insert(v, t);
        }
    }

    #[inline]
    pub(super) fn lookup_checked(&self, key: u64) -> Option<V> {
        if let Some(t) = self.s.checked.get(key) {
            return Some(t);
        }
        if let Some(f) = &self.region {
            if let Some(t) = f.scratch.checked.get(key) {
                return Some(t);
            }
        }
        None
    }

    #[inline]
    pub(super) fn insert_checked(&mut self, key: u64, t: V) {
        if let Some(f) = &mut self.region {
            f.scratch.checked.insert(key, t);
        } else {
            self.s.checked.insert(key, t);
        }
    }

    #[inline]
    pub(super) fn lookup_prop(&self, ty: V) -> Option<bool> {
        if let Some(&r) = self.s.props.get(&ty) {
            return Some(r);
        }
        if let Some(f) = &self.region {
            if let Some(&r) = f.scratch.props.get(&ty) {
                return Some(r);
            }
        }
        None
    }

    #[inline]
    pub(super) fn insert_prop(&mut self, ty: V, r: bool) {
        if let Some(f) = &mut self.region {
            f.scratch.props.insert(ty, r);
        } else {
            self.s.props.insert(ty, r);
        }
    }

    #[inline]
    pub(super) fn is_equal(&self, eager: usize, key: u64) -> bool {
        if let Some(f) = &self.region {
            if ((key >> 32) as usize) >= f.vals_mark || ((key as u32) as usize) >= f.vals_mark {
                return f.scratch.equal[eager].get(key).is_some();
            }
            if f.scratch.equal[eager].get(key).is_some() {
                return true;
            }
        }
        self.s.equal[eager].get(key).is_some()
    }

    #[inline]
    pub(super) fn is_unequal(&self, eager: usize, key: u64) -> bool {
        if let Some(f) = &self.region {
            if ((key >> 32) as usize) >= f.vals_mark || ((key as u32) as usize) >= f.vals_mark {
                return f.scratch.unequal[eager].get(key).is_some();
            }
            if f.scratch.unequal[eager].get(key).is_some() {
                return true;
            }
        }
        self.s.unequal[eager].get(key).is_some()
    }

    #[inline]
    pub(super) fn is_incongruent(&self, eager: usize, key: u64) -> bool {
        if let Some(f) = &self.region {
            if ((key >> 32) as usize) >= f.vals_mark || ((key as u32) as usize) >= f.vals_mark {
                return f.scratch.incongruent[eager].get(key).is_some();
            }
            if f.scratch.incongruent[eager].get(key).is_some() {
                return true;
            }
        }
        self.s.incongruent[eager].get(key).is_some()
    }

    #[inline]
    pub(super) fn insert_conv_verdict(&mut self, eager: usize, key: u64, verdict: bool) {
        if let Some(f) = &mut self.region {
            if verdict {
                f.scratch.equal[eager].insert(key, ());
            } else {
                f.scratch.unequal[eager].insert(key, ());
            }
        } else if verdict {
            self.s.equal[eager].insert(key, ());
        } else {
            self.s.unequal[eager].insert(key, ());
        }
    }

    #[inline]
    pub(super) fn record_congruence_region(
        &mut self,
        eager: usize,
        key: u64,
        eq: bool,
        within_budget: bool,
    ) {
        if let Some(f) = &mut self.region {
            if eq {
                f.scratch.equal[eager].insert(key, ());
            } else if within_budget {
                f.scratch.incongruent[eager].insert(key, ());
            }
        } else {
            self.s.record_congruence(eager, key, eq, within_budget);
        }
    }

    #[inline]
    pub(super) fn lookup_unfolded(&self, key: &(Name, List)) -> Option<V> {
        if let Some(&v) = self.s.unfolded.get(key) {
            return Some(v);
        }
        if let Some(f) = &self.region {
            return f.scratch.unfolded.get(pack(key.0, key.1.0));
        }
        None
    }

    #[inline]
    pub(super) fn insert_unfolded(&mut self, key: (Name, List), v: V) {
        if let Some(f) = &mut self.region {
            f.scratch.unfolded.insert(pack(key.0, key.1.0), v);
        } else {
            self.s.unfolded.insert(key, v);
        }
    }

    // Interning tables are searched from oldest to newest.

    #[inline]
    pub(super) fn lookup_sort(&self, key: u64) -> Option<V> {
        if let Some(v) = self.s.sorts.get(key) {
            return Some(v);
        }
        if let Some(f) = &self.region {
            if let Some(v) = f.scratch.sorts.get(key) {
                return Some(v);
            }
        }
        None
    }

    #[inline]
    pub(super) fn insert_sort(&mut self, key: u64, v: V) {
        if let Some(f) = self.region.as_mut() {
            f.scratch.sorts.insert(key, v);
        } else {
            self.s.sorts.insert(key, v);
        }
    }

    #[inline]
    pub(super) fn lookup_nat_id(&self, n: &Arc<BigUint>) -> Option<V> {
        if let Some(&v) = self.s.nat_ids.get(n) {
            return Some(v);
        }
        if let Some(f) = &self.region {
            if let Some(&v) = f.scratch.nat_ids.get(n) {
                return Some(v);
            }
        }
        None
    }

    #[inline]
    pub(super) fn insert_nat_id(&mut self, n: Arc<BigUint>, v: V) {
        if let Some(f) = self.region.as_mut() {
            f.scratch.nat_ids.insert(n, v);
        } else {
            self.s.nat_ids.insert(n, v);
        }
    }

    #[inline]
    pub(super) fn lookup_var(&self, key: u64) -> Option<V> {
        if let Some(v) = self.s.vars.get(key) {
            return Some(v);
        }
        if let Some(f) = &self.region {
            if let Some(v) = f.scratch.vars.get(key) {
                return Some(v);
            }
        }
        None
    }

    #[inline]
    pub(super) fn insert_var(&mut self, key: u64, v: V) {
        if let Some(f) = self.region.as_mut() {
            f.scratch.vars.insert(key, v);
        } else {
            self.s.vars.insert(key, v);
        }
    }

    #[inline]
    pub(super) fn lookup_head(&self, key: u64) -> Option<V> {
        if let Some(v) = self.s.heads.get(key) {
            return Some(v);
        }
        if let Some(f) = &self.region {
            if let Some(v) = f.scratch.heads.get(key) {
                return Some(v);
            }
        }
        None
    }

    #[inline]
    pub(super) fn insert_head(&mut self, key: u64, v: V) {
        if let Some(f) = self.region.as_mut() {
            f.scratch.heads.insert(key, v);
        } else {
            self.s.heads.insert(key, v);
        }
    }

    #[inline]
    pub(super) fn lookup_subst_id(&self, key: u64) -> Option<u32> {
        if let Some(s) = self.s.subst_ids.get(key) {
            return Some(s);
        }
        if let Some(f) = &self.region {
            if let Some(s) = f.scratch.subst_ids.get(key) {
                return Some(s);
            }
        }
        None
    }

    #[inline]
    pub(super) fn insert_subst_id(&mut self, key: u64, sid: u32) {
        if let Some(f) = self.region.as_mut() {
            self.region_subst_keys.insert(sid, key);
            f.scratch.subst_ids.insert(key, sid);
        } else {
            self.s.subst_ids.insert(key, sid);
        }
    }

    #[inline]
    pub(super) fn lookup_closure(&self, is_pi: bool, d: Expr, env: EnvId, b: Expr) -> Option<V> {
        let key = (is_pi, d, env, b);
        if !self.closures.is_empty() {
            if let Some(&v) = self.closures.get(&key) {
                return Some(v);
            }
        }
        if let Some(f) = &self.region {
            if let Some(&v) = f.scratch.closures.get(&key) {
                return Some(v);
            }
        }
        None
    }

    #[inline]
    pub(super) fn insert_closure(&mut self, is_pi: bool, d: Expr, env: EnvId, b: Expr, v: V) {
        let key = (is_pi, d, env, b);
        if let Some(f) = self.region.as_mut() {
            f.scratch.closures.insert(key, v);
        } else {
            self.closures.insert(key, v);
        }
    }

    #[inline]
    pub(super) fn lookup_literal(&self, e: Expr) -> Option<V> {
        if let Some(&v) = self.s.literals.get(&e) {
            return Some(v);
        }
        if let Some(f) = &self.region {
            if let Some(&v) = f.scratch.literals.get(&e) {
                return Some(v);
            }
        }
        None
    }

    #[inline]
    pub(super) fn insert_literal(&mut self, e: Expr, v: V) {
        if let Some(f) = self.region.as_mut() {
            f.scratch.literals.insert(e, v);
        } else {
            self.s.literals.insert(e, v);
        }
    }

    #[inline]
    pub(super) fn lookup_eval_region(&self, key: u64) -> Option<V> {
        if let Some(active) = self.region.as_ref()
            && (key >> 32) as usize >= active.envs_mark
        {
            return active.scratch.eval.get(key);
        }
        if let Some(v) = self.s.eval.get(key) {
            return Some(v);
        }
        if let Some(f) = &self.region {
            if let Some(v) = f.scratch.eval.get(key) {
                return Some(v);
            }
        }
        None
    }

    #[inline]
    pub(super) fn insert_eval_region(&mut self, key: u64, v: V) {
        if let Some(f) = &mut self.region {
            f.scratch.eval.insert(key, v);
        }
    }

    #[cfg(any(debug_assertions, test))]
    pub(super) fn assert_region_roots(&self) {
        let s = &self.s;
        assert_eq!(s.nats_bytes, s.expected_nats_bytes());
        let value = |v: V| (v.0 as usize) < s.vals.len();
        let env = |e: EnvId| (e.0 as usize) < s.envs.len();
        let level = |l: Level| (l as usize) < s.u.levels.len();
        let list = |l: List| (l.0 as usize) < s.lists.len();
        let subst = |k: u32| k == NONE || (k as usize) < s.substs.len();
        for (i, sp) in s.spines.iter().enumerate() {
            assert!((sp.start as usize) + (sp.len as usize) <= s.spine_args.len());
            assert!(sp.len > 0 || i == 0, "Inv.spinesPos violated at spine {i}");
        }
        for slot in &s.vals {
            assert!(slot.red >= STUCK || value(V(slot.red)));
            assert!(slot.whnf_or_domain == NONE || value(V(slot.whnf_or_domain)));
            assert!(match slot.val {
                Val::Nat(i) => (i as usize) < s.nats.len(),
                Val::Neutral(head, spine) => {
                    (spine as usize) < s.spines.len()
                        && match head {
                            Head::Var(_, ty) => value(ty),
                            Head::Local(i) => (i as usize) < s.locals.len(),
                            Head::Let(val, ty) => value(val) && value(ty),
                            Head::Proj(_, _, r) | Head::Stuck(r) => value(r),
                            Head::Const(_, l, _) => list(l),
                        }
                }
                Val::Lam(_, e, _) | Val::Pi(_, e, _) => env(e),
                Val::LamType(d, e, _) => value(d) && env(e),
                Val::Sort(l) => level(l),
                Val::Str(_) | Val::Unused => true,
            });
        }
        for n in &s.envs {
            assert!(env(n.parent) && env(n.pruned) && subst(n.subst));
            if n.is_cons() {
                assert!(env(n.base_env()) && value(n.value));
            } else if n.is_dense() {
                let start = n.frame_start() as usize;
                assert!(start + (n.len as usize) <= s.frame_values.len());
            } else if n.presence.is_power_of_two() {
                assert!(value(n.value));
            } else if n.presence != 0 {
                let start = n.frame_start() as usize;
                assert!(start + (n.presence.count_ones() as usize) <= s.frame_values.len());
            }
        }
        assert!(s.frame_values.iter().copied().all(value));
        assert!(s.spine_args.iter().copied().all(value));
        assert!(s.substs.iter().all(|x| env(x.root) && list(x.levels)));
        assert!(s.neus.ids_below(s.vals.len()));
        assert!(s.extended.ids_below(s.envs.len()) && s.frame_ids.ids_below(s.envs.len()));
        if let Some(fr) = &self.region {
            let v_bound = s.vals.len();
            let e_bound = s.envs.len();
            let sb_bound = s.substs.len();
            let fv = |v: V| (v.0 as usize) < v_bound;
            let fe = |e: EnvId| (e.0 as usize) < e_bound;
            assert!(fr.scratch.expensive_whnf.len() <= MAX_REDO_ROOTS);
            assert!(fr.scratch.expensive_whnf.iter().all(|&(_, v)| fv(v)));
            assert!(fr.scratch.neus.ids_below(v_bound));
            assert!(fr.scratch.extended.ids_below(e_bound));
            assert!(fr.scratch.frame_ids.ids_below(e_bound));
            assert!(fr.scratch.sorts.all_entries(|_, _, v| fv(v)));
            assert!(fr.scratch.vars.all_entries(|_, ty, v| fv(V(ty)) && fv(v)));
            assert!(fr.scratch.heads.all_entries(|_, _, v| fv(v)));
            assert!(fr.scratch.nat_ids.values().all(|&v| fv(v)));
            assert!(fr.scratch.subst_ids.all_entries(|n, l, sb| {
                (sb as usize) < sb_bound && self.region_subst_keys.get(&sb) == Some(&pack(n, l))
            }));
            assert!(fr.scratch.literals.values().all(|&v| fv(v)));
            assert!(fr.scratch.sparse_envs.iter().all(|((sb, vs), &e)| {
                (*sb == NONE || (*sb as usize) < sb_bound) && vs.iter().all(|&(_, v)| fv(v)) && fe(e)
            }));
            assert!(fr.scratch.eval.all_entries(|e, _, v| fe(EnvId(e)) && fv(v)));
            assert!(fr.scratch.whnf.all_entries(|_, v, t| fv(V(v)) && fv(t)));
            assert!(fr.scratch.unfolded.all_entries(|_, l, v| list(List(l)) && fv(v)));
            assert!(fr.scratch.infer.all_entries(|e, _, (t, _)| fe(EnvId(e)) && fv(t)));
            assert!(fr.scratch.types.iter().all(|(&v, &t)| fv(v) && fv(t)));
            assert!(fr.scratch.checked.all_entries(|v, _, t| fv(V(v)) && fv(t)));
            assert!(fr.scratch.props.keys().all(|&ty| fv(ty)));
            for eager in 0..2 {
                assert!(fr.scratch.equal[eager].all_entries(|a, b, ()| fv(V(a)) && fv(V(b))));
                assert!(fr.scratch.unequal[eager].all_entries(|a, b, ()| fv(V(a)) && fv(V(b))));
                assert!(fr.scratch.incongruent[eager].all_entries(|a, b, ()| fv(V(a)) && fv(V(b))));
            }
        }
    }
}
