//! The build's module artifacts (`crate::artifact`): where they are stored, and the artifact hash of every module the
//! build has in its environment, which the artifacts of its importers name in their manifests, and the kernel section
//! of every module the kernel has installed, which the kernel's sections of its importers name.
use super::layout::Layout;
use crate::artifact::{DirectImport, Hash, Header, Import, Manifest, Origin};
use crate::kernel::worker::{BootstrapSections, HiddenByModule, HiddenNames, NativeModule, SectionAt, WireName, wire_name};
use std::path::PathBuf;

const DIRECT_PUBLIC: u8 = 1 << 0;
const DIRECT_ALL: u8 = 1 << 1;
const DIRECT_META: u8 = 1 << 2;

#[inline]
fn pack_direct_flags(flags: &str) -> u8 {
    let mut bits = 0u8;
    if flags.contains('p') { bits |= DIRECT_PUBLIC; }
    if flags.contains('a') { bits |= DIRECT_ALL; }
    if flags.contains('m') { bits |= DIRECT_META; }
    bits
}

pub(super) struct Artifacts {
    /// The store the build's artifacts are named by hash in.
    pub(super) dir: PathBuf,
    /// The identity of the toolchain's set the build lies over (`DependencySet::toolchain_key`).
    base: Hash,
    names: Vec<String>,
    /// The number of dependencies, which come first in the build's order.
    deps: usize,
    /// End index of all dependency-package modules (including those being built into the dependency set during a
    /// cold combined build). Modules below `dep_end` propagate opaque artifact digests so workspace `interface_key`s
    /// match `dep_set_digests` on subsequent incremental builds over the packed dependency set.
    dep_end: usize,
    /// The number of the toolchain's modules among them, which come first.
    toolchain: usize,
    /// The artifact of each dependency, and whether it is a stand-in.
    dep_artifacts: Vec<(Hash, bool)>,
    /// Each module's direct imports in source order, repeats included: `(index, packed DIRECT_* flags)`.
    direct: Vec<Vec<(usize, u8)>>,
    /// Lazily computed `(rank, by_rank)` in the canonical order of all modules (`by_rank[rank[k]] == k`).
    order: std::cell::RefCell<Option<(Vec<usize>, Vec<usize>)>>,
    /// Lazily memoized transitive import closures indexed by `rank[j]`, avoiding repeated `O(N log N)` DFS+sort.
    closure_bits: std::cell::RefCell<Vec<Option<Box<[u64]>>>>,
    /// The artifact of each module of the build in the environment, and whether it is a stand-in.
    present: Vec<Option<(Hash, bool)>>,
    /// The hash of each installed module's kernel section.
    kernel: Vec<Option<Hash>>,
    /// Per-module self and transitive interface digests (in build order) propagated to importers.
    digests: Vec<Option<super::interface::ModuleDigests>>,
    /// Each module's own computed `SelfDigests` (recorded in `UserCache` and `status.jsonl` even when `k < dep_end`).
    own_self_digests: Vec<Option<super::interface::SelfDigests>>,
    /// Modules whose installed artifact in this process is a kernel-equivalent baseline substitute (or transitively
    /// depends on one), so any newly built module over them marks `ifaceHit: true` to keep `ws.set` manifest-exact.
    baseline_override: Vec<bool>,
    /// Partial definitions that their declaring module exports as axioms.
    partial_axioms: Vec<(u32, WireName)>,
    /// Monotonic generation bumped whenever `partial_axioms` changes (append or truncate),
    /// ensuring `dep_vis` never serves stale owner runs after a truncate + same-length append.
    partial_axioms_gen: u64,
    /// Non-partial definitions exported as axioms, grouped by owning module index.
    unexposed_defs: HiddenByModule,
    /// Lazily computed topological visibility projection keyed by `(Modules::graph_gen(), partial_axioms_gen)`
    /// for fast bulk partial-axiom filtering; built only once a wave issues enough `module` queries at the same
    /// `graph_gen` (so small 1..15-module waves avoid paying a topological pass) and cleared before forking lanes.
    dep_vis: std::cell::RefCell<Option<(u64, u64, PartialAxiomIndex)>>,
    dep_vis_queries: std::cell::Cell<(u64, u32)>,
}

impl Artifacts {
    pub(super) fn new(
        dir: PathBuf,
        set: &super::deps::DependencySet,
        layout: &Layout,
        partial_axioms: Vec<(u32, WireName)>,
        unexposed_defs: HiddenByModule,
    ) -> Self {
        Self::new_with_digests(dir, set, layout, partial_axioms, unexposed_defs, None)
    }

    pub(super) fn new_with_digests(
        dir: PathBuf,
        set: &super::deps::DependencySet,
        layout: &Layout,
        partial_axioms: Vec<(u32, WireName)>,
        unexposed_defs: HiddenByModule,
        dep_digests: Option<&[super::interface::ModuleDigests]>,
    ) -> Self {
        let direct: Vec<Vec<(usize, u8)>> = layout.imports.iter()
            .map(|is| is.iter().map(|(j, flags)| (*j, pack_direct_flags(flags))).collect())
            .collect();
        let n = layout.names.len();
        let dep_artifacts = set.modules[..layout.deps].iter().map(|m| (m.hash, m.header.origin == Origin::StandIn)).collect();
        let mut digests = vec![None; n];
        match dep_digests {
            Some(pre) => {
                for (k, &d) in pre.iter().take(layout.deps).enumerate() {
                    digests[k] = Some(d);
                }
            }
            None => {
                for (k, d) in super::interface::dep_set_digests(set).into_iter().take(layout.deps).enumerate() {
                    digests[k] = Some(d);
                }
            }
        }
        Artifacts { dir, base: set.toolchain_key(), names: layout.names.clone(), deps: layout.deps, dep_end: layout.dep_end, toolchain: set.toolchain_len(),
            dep_artifacts, direct, order: std::cell::RefCell::new(None), closure_bits: std::cell::RefCell::new(vec![None; n]),
            present: vec![None; n], kernel: vec![None; n], digests, own_self_digests: vec![None; n],
            baseline_override: vec![false; n], partial_axioms, partial_axioms_gen: 0, unexposed_defs,
            dep_vis: std::cell::RefCell::new(None),
            dep_vis_queries: std::cell::Cell::new((0, 0)) }
    }

    /// Drop the per-module graph tables (`names`, `direct`, `order`, `dep_artifacts`) in a template before forking:
    /// every forked worker rebuilds them from its extended layout in [`Artifacts::extended`], so keeping them in the
    /// template only holds dead memory and causes workers to free inherited pages on replace.
    pub(super) fn trim_for_template(&mut self) {
        self.names = Vec::new();
        self.direct = Vec::new();
        *self.order.borrow_mut() = None;
        *self.closure_bits.borrow_mut() = Vec::new();
        *self.dep_vis.borrow_mut() = None;
        self.dep_vis_queries.set((0, 0));
        self.dep_artifacts = Vec::new();
    }

    /// Drop the lazily computed topological visibility table after a bulk restore wave so forked lanes
    /// do not carry its temporary bitsets.
    pub(super) fn clear_dep_vis(&self) {
        *self.dep_vis.borrow_mut() = None;
        self.dep_vis_queries.set((0, 0));
    }

    /// The artifacts over `layout`, which extends the layout these are over by modules after the same dependencies,
    /// with the dependencies' environment and kernel entries these hold.
    pub(super) fn extended(&self, set: &super::deps::DependencySet, layout: &Layout) -> Self {
        assert_eq!(layout.deps, self.deps, "an extended layout has the same dependencies");
        let mut a = Artifacts::new_with_digests(self.dir.clone(), set, layout, self.partial_axioms.clone(), self.unexposed_defs.clone(), Some(&[]));
        a.present[..self.deps].clone_from_slice(&self.present[..self.deps]);
        a.kernel[..self.deps].clone_from_slice(&self.kernel[..self.deps]);
        a.digests[..self.deps].clone_from_slice(&self.digests[..self.deps]);
        a.own_self_digests[..self.deps].clone_from_slice(&self.own_self_digests[..self.deps]);
        a.baseline_override[..self.deps].clone_from_slice(&self.baseline_override[..self.deps]);
        a
    }

    /// Module `k` is in the environment, from the artifact `hash` of origin `origin`.
    pub(super) fn set(&mut self, k: usize, hash: Hash, origin: Origin) {
        self.present[k] = Some((hash, origin == Origin::StandIn));
        if self.direct[k].iter().any(|&(j, _)| self.baseline_override[j]) {
            self.baseline_override[k] = true;
        }
    }

    pub(super) fn set_baseline_override(&mut self, k: usize) {
        self.baseline_override[k] = true;
    }

    pub(super) fn on_baseline_override(&self, k: usize) -> bool {
        self.baseline_override[k] || self.direct[k].iter().any(|&(j, _)| self.baseline_override[j])
    }

    /// Record module `k`'s self interface digests and derive its transitive digests from its direct imports.
    pub(super) fn set_digests(&mut self, k: usize, is_module: bool, self_d: super::interface::SelfDigests) {
        self.own_self_digests[k] = Some(self_d);
        let Some(edges) = self.direct[k].iter().map(|&(j, flags)| {
            let dep = self.digests[j]?;
            Some((super::interface::ImportEdge {
                module: &self.names[j],
                public: flags & DIRECT_PUBLIC != 0,
                all: flags & DIRECT_ALL != 0,
                meta: flags & DIRECT_META != 0,
            }, dep))
        }).collect::<Option<Vec<_>>>() else { return };
        let (_, trans_d) = super::interface::compute_import_and_trans(is_module, edges);
        let propagated_self = if k < self.dep_end {
            self.present[k].map_or(self_d, |(h, _)| super::interface::SelfDigests::opaque(h))
        } else {
            self_d
        };
        self.digests[k] = Some(super::interface::ModuleDigests { self_d: propagated_self, trans_d });
    }

    pub(super) fn self_digests(&self, k: usize) -> Option<super::interface::SelfDigests> {
        self.own_self_digests[k].or_else(|| self.digests[k].map(|d| d.self_d))
    }

    /// Compute module `k`'s interface-keyed `UserCache` key from its module key and its direct imports' digests.
    pub(super) fn interface_cache_key(&self, k: usize, module_key: &Hash, is_module: bool) -> Option<Hash> {
        let edges: Vec<_> = self.direct[k].iter().map(|&(j, flags)| {
            let dep = self.digests[j]?;
            Some((super::interface::ImportEdge {
                module: &self.names[j],
                public: flags & DIRECT_PUBLIC != 0,
                all: flags & DIRECT_ALL != 0,
                meta: flags & DIRECT_META != 0,
            }, dep))
        }).collect::<Option<_>>()?;
        let (import_trace, _) = super::interface::compute_import_and_trans(is_module, edges);
        Some(super::user_cache::UserCache::interface_key(module_key, is_module, &import_trace))
    }

    /// Module `k`'s kernel section, of hash `hash`, is installed in the kernel.
    pub(super) fn set_kernel(&mut self, k: usize, hash: Hash) {
        self.kernel[k] = Some(hash);
    }

    /// Clear module `k`'s recorded kernel section hash (e.g. when abandoning a preinstalled workspace image).
    pub(super) fn clear_kernel(&mut self, k: usize) {
        self.kernel[k] = None;
    }

    pub(super) fn kernel_hash(&self, k: usize) -> Option<Hash> {
        self.kernel[k]
    }

    pub(super) fn record_partial_axioms<'a>(&mut self, k: usize, st: &crate::env::Store,
        consts: impl IntoIterator<Item = &'a crate::env::Const>, visibility: &serde_json::Value,
    ) {
        let Some(axioms) = visibility["axioms"].as_array().filter(|axioms| !axioms.is_empty()) else { return };
        let before = self.partial_axioms.len();
        self.partial_axioms.extend(consts.into_iter().filter_map(|c| {
            if !matches!(c.kind, crate::env::Kind::Def { partial: true, .. }) {
                return None;
            }
            axioms.contains(&crate::record::name_json(&st.names, c.name))
                .then(|| (k as u32, wire_name(&st.names, c.name)))
        }));
        if self.partial_axioms.len() != before {
            self.partial_axioms_gen = self.partial_axioms_gen.wrapping_add(1);
        }
    }

    pub(super) fn partial_axioms_json<'a>(st: &crate::env::Store,
        consts: impl IntoIterator<Item = &'a crate::env::Const>, visibility: &serde_json::Value,
    ) -> Vec<serde_json::Value> {
        let Some(axioms) = visibility["axioms"].as_array().filter(|axioms| !axioms.is_empty()) else { return Vec::new() };
        consts.into_iter().filter_map(|c| {
            if !matches!(c.kind, crate::env::Kind::Def { partial: true, .. }) {
                return None;
            }
            let j = crate::record::name_json(&st.names, c.name);
            axioms.contains(&j).then_some(j)
        }).collect()
    }

    pub(super) fn record_partial_axioms_json(&mut self, k: usize, names: &mut crate::name::Names, partial_axioms: &[serde_json::Value]) {
        if partial_axioms.is_empty() {
            return;
        }
        for j in partial_axioms {
            let n = crate::info::name(names, j);
            self.partial_axioms.push((k as u32, wire_name(names, n)));
        }
        self.partial_axioms_gen = self.partial_axioms_gen.wrapping_add(1);
    }

    /// The partial definitions the build's modules export as axioms, by module.
    pub(super) fn partial_axioms(&self) -> &[(u32, WireName)] {
        &self.partial_axioms
    }

    pub(super) fn truncate_partial_axioms(&mut self, len: usize) {
        if len < self.partial_axioms.len() {
            self.partial_axioms.truncate(len);
            self.partial_axioms_gen = self.partial_axioms_gen.wrapping_add(1);
            self.clear_dep_vis();
        }
    }

    /// Non-partial definitions that their declaring module exports as axioms, grouped by module.
    pub(super) fn unexposed_defs(&self) -> &HiddenByModule {
        &self.unexposed_defs
    }

    pub(super) fn restore_unexposed_defs(&mut self, saved: HiddenByModule) {
        self.unexposed_defs = saved;
    }

    pub(super) fn record_unexposed_defs<'a>(
        &mut self,
        k: usize,
        st: &crate::env::Store,
        consts: impl IntoIterator<Item = &'a crate::env::Const>,
        visibility: &serde_json::Value,
    ) -> HiddenNames {
        let defs = unexposed_names(visibility, consts.into_iter().filter_map(|c| {
            matches!(c.kind, crate::env::Kind::Def { partial: false, .. })
                .then(|| wire_name(&st.names, c.name))
        }));
        self.record_unexposed_defs_list(k, defs)
    }

    pub(super) fn record_unexposed_defs_list(&mut self, k: usize, defs: Vec<WireName>) -> HiddenNames {
        let names: HiddenNames = defs.into();
        if names.is_empty() {
            if self.unexposed_defs.contains_key(&(k as u32)) {
                self.unexposed_defs.remove(&(k as u32));
            }
        } else {
            self.unexposed_defs.insert(k as u32, names.clone());
        }
        names
    }

    pub(super) fn name(&self, k: usize) -> &str {
        &self.names[k]
    }

    /// The artifact hash of module `k`, when it is in the environment.
    pub(super) fn artifact(&self, k: usize) -> Option<Hash> {
        self.present[k].map(|(hash, _)| hash)
    }

    /// The artifact hash of module `k`.
    pub(super) fn hash(&self, k: usize) -> Hash {
        self.present[k].unwrap_or_else(|| panic!("{} has no artifact", self.names[k])).0
    }

    pub(super) fn ensure_order(&self) {
        let mut order = self.order.borrow_mut();
        if order.is_some() {
            return;
        }
        let rank = dense_canonical_rank(&self.names, &self.direct);
        let mut by_rank = vec![0usize; self.names.len()];
        for (k, &r) in rank.iter().enumerate() {
            by_rank[r] = k;
        }
        *order = Some((rank, by_rank));
    }

    /// Ensure `closure_bits[k]` (and every transitive import's bitset) is populated in topological order.
    fn ensure_closure_bits(&self, root: usize) {
        self.ensure_order();
        let order = self.order.borrow();
        let (rank, _) = order.as_ref().expect("canonical order");
        let mut cache = self.closure_bits.borrow_mut();
        if cache[root].is_some() {
            return;
        }
        let words = self.names.len().div_ceil(64);
        let mut stack: Vec<(usize, bool)> = vec![(root, false)];
        while let Some((u, expanded)) = stack.pop() {
            if cache[u].is_some() {
                continue;
            }
            if !expanded {
                stack.push((u, true));
                for &(j, _) in &self.direct[u] {
                    if cache[j].is_none() {
                        stack.push((j, false));
                    }
                }
            } else {
                let mut bits = vec![0u64; words].into_boxed_slice();
                for &(j, _) in &self.direct[u] {
                    let r = rank[j];
                    bits[r >> 6] |= 1u64 << (r & 63);
                    if let Some(child) = cache[j].as_deref() {
                        for (dst, &src) in bits.iter_mut().zip(child.iter()) {
                            *dst |= src;
                        }
                    }
                }
                cache[u] = Some(bits);
            }
        }
    }

    /// Module `k`'s import closure, in canonical order.
    pub(super) fn closure(&self, k: usize) -> Vec<usize> {
        self.ensure_closure_bits(k);
        let order = self.order.borrow();
        let (_, by_rank) = order.as_ref().expect("canonical order");
        let cache = self.closure_bits.borrow();
        let bits = cache[k].as_deref().expect("computed closure bits");
        let count: usize = bits.iter().map(|w| w.count_ones() as usize).sum();
        let mut closure = Vec::with_capacity(count);
        for (wi, &word) in bits.iter().enumerate() {
            let mut w = word;
            let base = wi << 6;
            while w != 0 {
                let b = w.trailing_zeros() as usize;
                closure.push(by_rank[base + b]);
                w &= w - 1;
            }
        }
        closure
    }

    /// Compare `artifact`'s manifest against module `k`'s expected environment manifest without allocating
    /// `Vec<Import>` or `String` entries.
    pub(super) fn manifest_matches(&self, k: usize, artifact: &crate::artifact::Artifact) -> Result<bool, String> {
        self.ensure_closure_bits(k);
        let order = self.order.borrow();
        let (_, by_rank) = order.as_ref().expect("canonical order");
        let cache = self.closure_bits.borrow();
        let bits = cache[k].as_deref().expect("computed closure bits");
        let expected = bits.iter().enumerate().flat_map(|(wi, &word)| {
            let base = wi << 6;
            let mut w = word;
            std::iter::from_fn(move || {
                if w == 0 {
                    return None;
                }
                let b = w.trailing_zeros() as usize;
                w &= w - 1;
                Some(by_rank[base + b])
            })
        }).filter(|&j| j >= self.toolchain).map(|j| {
            let (hash, stand_in) = if j < self.deps {
                self.dep_artifacts[j]
            } else {
                self.present[j].unwrap_or_else(|| panic!("{} imports {}, which is not in the environment", self.names[k], self.names[j]))
            };
            (self.names[j].as_str(), hash, stand_in)
        });
        artifact.manifest_matches(expected)
    }

    /// The header of the artifact of module `k` of origin `origin`.
    pub(super) fn header(&self, k: usize, origin: Origin) -> Header {
        let direct = self.direct[k]
            .iter()
            .map(|&(j, flags)| DirectImport {
                module: self.names[j].clone(),
                public: flags & DIRECT_PUBLIC != 0,
                all: flags & DIRECT_ALL != 0,
                meta: flags & DIRECT_META != 0,
            })
            .collect();
        Header { module: self.names[k].clone(), origin, base: self.base, direct }
    }

    /// The manifest of module `k`'s artifact: its import closure outside the toolchain's set, the dependencies' and the
    /// build's, in canonical order, so that a module's artifact is the same however a build splits the modules over the
    /// toolchain between its dependencies and itself. Every module of the closure is in the environment.
    pub(super) fn manifest(&self, k: usize) -> Manifest {
        self.manifest_of(k, |j| self.present[j]).unwrap_or_else(|j| panic!("{} imports {}, which is not in the environment", self.names[k], self.names[j]))
    }

    pub(super) fn manifest_refs(&self, k: usize) -> Vec<crate::artifact::ImportRef<'_>> {
        self.closure(k).into_iter().filter(|&j| j >= self.toolchain).map(|j| {
            let (hash, stand_in) = if j < self.deps {
                self.dep_artifacts[j]
            } else {
                self.present[j].unwrap_or_else(|| panic!("{} imports {}, which is not in the environment", self.names[k], self.names[j]))
            };
            crate::artifact::ImportRef { module: &self.names[j], hash, stand_in }
        }).collect()
    }

    /// The manifest of module `k`'s artifact when each module `j` of its closure has the artifact `artifact(j)` (its
    /// hash, and whether it is a stand-in's): the first module of the closure without one when there is one.
    pub(super) fn manifest_of(&self, k: usize, artifact: impl Fn(usize) -> Option<(Hash, bool)>) -> Result<Manifest, usize> {
        self.closure(k).into_iter().filter(|&j| j >= self.toolchain).map(|j| {
            let (hash, stand_in) = if j < self.deps { self.dep_artifacts[j] } else { artifact(j).ok_or(j)? };
            Ok(Import { module: self.names[j].clone(), hash, stand_in })
        }).collect()
    }

    /// Module `k` as the kernel's sections name it: the kernel section of each direct import, in source order, repeats
    /// included. Every direct import is installed in the kernel.
    pub(super) fn native(&self, k: usize, modules: &crate::modules::Modules) -> NativeModule {
        let (expose_all, expose_private_of) = modules.body_visibility(k as u32);
        let partial_axioms = self.partial_axioms_for(k as u32, modules);
        self.native_with(k, partial_axioms, expose_all, expose_private_of)
    }

    fn partial_axioms_for(&self, k: u32, modules: &crate::modules::Modules) -> Vec<(u32, WireName)> {
        if self.partial_axioms.is_empty() {
            return Vec::new();
        }
        let current = modules.index(modules.name(k)).expect("known module");
        if !modules.is_module(current) {
            return Vec::new();
        }
        // Stand-ins (e.g. during stock `.olean` conversion batches) sit at or past `self.names.len()`
        // and are frequently created and rolled back; take the single-module visibility path so each
        // conversion does not rebuild the full topological visibility matrix.
        if (current as usize) >= self.names.len() {
            return module_partial_axioms(&self.partial_axioms, modules, k);
        }
        const DEP_VIS_THRESHOLD: u32 = PARTIAL_AXIOM_BATCH_THRESHOLD as u32;
        let graph_gen = modules.graph_gen();
        let pa_gen = self.partial_axioms_gen;
        let mut slot = self.dep_vis.borrow_mut();
        if slot.as_ref().is_none_or(|(g, p, _)| *g != graph_gen || *p != pa_gen) {
            let (q_gen, count) = self.dep_vis_queries.get();
            let next = if q_gen == graph_gen { count.saturating_add(1) } else { 1 };
            self.dep_vis_queries.set((graph_gen, next));
            if next < DEP_VIS_THRESHOLD {
                drop(slot);
                return module_partial_axioms(&self.partial_axioms, modules, k);
            }
            *slot = Some((graph_gen, pa_gen, PartialAxiomIndex::new(&self.partial_axioms, modules)));
        }
        let (_, _, index) = slot.as_ref().expect("computed dep_vis");
        index.seen_axioms(&self.partial_axioms, modules, k)
    }

    /// Rebuild the module descriptor for a saved kernel section. Its direct imports are settled before it is
    /// queued, and later modules cannot add partial axioms visible to it.
    pub(super) fn replay_section(&self, modules: &crate::modules::Modules, section: &(u32, SectionAt, bool)) -> (NativeModule, SectionAt, bool) {
        let (index, at, cached) = section;
        (self.native(*index as usize, modules), at.clone(), *cached)
    }

    /// The dependency set's modules, whose kernel sections are `placed`, as the kernel's bootstrap replay takes them.
    pub(super) fn bootstrap_sections(&self, placed: &[SectionAt], modules: &crate::modules::Modules) -> BootstrapSections {
        bootstrap_sections_from(&self.names, &self.direct, &self.partial_axioms, &self.unexposed_defs, placed, modules, 0)
    }

    pub(super) fn bootstrap_sections_prefix(
        &self,
        placed: &[SectionAt],
        modules: &crate::modules::Modules,
        partial_axioms_len: usize,
    ) -> BootstrapSections {
        let end = partial_axioms_len.min(self.partial_axioms.len());
        bootstrap_sections_from(&self.names, &self.direct, &self.partial_axioms[..end], &self.unexposed_defs, placed, modules, 0)
    }

    fn native_with<A>(&self, k: usize, partial_axioms: Vec<A>, expose_all: bool, expose_private_of: Vec<u32>) -> NativeModule<A> {
        let imports = self.direct[k].iter().map(|&(j, _)| {
            (j as u32, self.kernel[j].unwrap_or_else(|| panic!("{} imports {}, which the kernel does not have", self.names[k], self.names[j])))
        }).collect();
        NativeModule {
            index: k as u32,
            name: self.names[k].clone(),
            imports,
            partial_axioms,
            expose_all,
            expose_private_of,
            unexposed_defs: self.unexposed_defs.get(&(k as u32)).cloned().unwrap_or_default(),
        }
    }
}

/// The constants prefix contains every name and declaration header, including in an artifact
/// whose theorem proofs and kernel section are deferred.
pub(super) fn artifact_unexposed(a: &crate::artifact::Artifact, visibility: &serde_json::Value) -> Result<Vec<WireName>, String> {
    if !visibility["axioms"].as_array().is_some_and(|xs| !xs.is_empty()) {
        return Ok(Vec::new());
    }
    Ok(super::const_section::ConstSection::of_artifact(a)?.unexposed_defs(visibility))
}

/// Intersect the exported axiom names with the module's actual definition records.
pub(super) fn unexposed_names(visibility: &serde_json::Value, defs: impl Iterator<Item = WireName>) -> Vec<WireName> {
    use crate::kernel::worker::Component;
    let Some(axioms) = visibility["axioms"].as_array().filter(|a| !a.is_empty()) else {
        return Vec::new();
    };
    let mut wanted: rustc_hash::FxHashSet<WireName> = axioms.iter().map(|name| {
        name.as_array().expect("axiom name").iter().map(|part| match part {
            serde_json::Value::String(s) => Component::Str(s.clone()),
            n => Component::Num(n.as_u64().expect("name component")),
        }).collect()
    }).collect();
    let mut names = Vec::new();
    for name in defs {
        if wanted.remove(&name) {
            names.push(name);
            if wanted.is_empty() { break; }
        }
    }
    names
}

/// Build [`BootstrapSections`] directly from module names, direct import indices, exported partial axioms,
/// unexposed definitions, placed kernel sections, and module visibility.
#[allow(clippy::too_many_arguments)]
pub(super) fn bootstrap_sections_from<T>(
    names: &[String],
    direct: &[Vec<(usize, T)>],
    partial_axioms: &[(u32, WireName)],
    unexposed_defs: &HiddenByModule,
    placed: &[SectionAt],
    modules: &crate::modules::Modules,
    start: usize,
) -> BootstrapSections {
    let batch_index = (!partial_axioms.is_empty() && placed.len().saturating_sub(start) >= PARTIAL_AXIOM_BATCH_THRESHOLD)
        .then(|| PartialAxiomIndex::new(partial_axioms, modules));
    let sections = placed.iter().enumerate().map(|(k, at)| {
        if k < start {
            let native = NativeModule {
                index: k as u32,
                name: String::new(),
                imports: Vec::new(),
                partial_axioms: Vec::new(),
                expose_all: true,
                expose_private_of: Vec::new(),
                unexposed_defs: Default::default(),
            };
            return (native, at.clone());
        }
        let seen = match &batch_index {
            Some(index) => index.seen_indices(modules, k as u32),
            None => seen_by_module(partial_axioms, modules, k as u32).into_iter().map(|i| i as u32).collect(),
        };
        let (expose_all, expose_private_of) = modules.body_visibility(k as u32);
        let imports = direct[k].iter().map(|&(j, _)| (j as u32, placed[j].hash)).collect();
        let native = NativeModule {
            index: k as u32,
            name: names[k].clone(),
            imports,
            partial_axioms: seen,
            expose_all,
            expose_private_of,
            unexposed_defs: Default::default(),
        };
        (native, at.clone())
    }).collect();
    BootstrapSections {
        partial_axioms: partial_axioms.to_vec(),
        unexposed_defs: unexposed_defs.clone(),
        sections,
    }
}

/// Minimum number of module queries in a batch before building a [`PartialAxiomIndex`] topological projection.
pub(crate) const PARTIAL_AXIOM_BATCH_THRESHOLD: usize = 16;

/// Precomputed `(visible && !private)` projection for a slice of exported partial axioms across all modules,
/// avoiding repeated per-module `Modules::visible` DFS traversals and `MAX_CLOSURES` cache thrashing.
pub(crate) struct PartialAxiomIndex {
    vis: crate::modules::TargetVisibility,
    /// Consecutive runs `(target_bit, start_idx, end_idx)` in the `partial_axioms` slice.
    runs: Vec<(u32, u32, u32)>,
}

impl PartialAxiomIndex {
    pub(crate) fn new(all: &[(u32, WireName)], modules: &crate::modules::Modules) -> Self {
        let mut owner_to_slot: rustc_hash::FxHashMap<u32, u32> = rustc_hash::FxHashMap::default();
        let mut targets: Vec<u32> = Vec::new();
        let mut runs: Vec<(u32, u32, u32)> = Vec::new();
        for (i, &(owner, _)) in all.iter().enumerate() {
            let resolved = modules.index(modules.name(owner)).expect("known partial axiom owner");
            let slot = *owner_to_slot.entry(resolved).or_insert_with(|| {
                let s = u32::try_from(targets.len()).expect("partial axiom owner count");
                targets.push(resolved);
                s
            });
            let idx = u32::try_from(i).expect("partial axiom index");
            if let Some(last) = runs.last_mut() && last.0 == slot && last.2 == idx {
                last.2 = idx + 1;
            } else {
                runs.push((slot, idx, idx + 1));
            }
        }
        let vis = modules.target_axiom_visibility(&targets);
        Self { vis, runs }
    }

    pub(crate) fn seen_indices(&self, modules: &crate::modules::Modules, k: u32) -> Vec<u32> {
        let current = modules.index(modules.name(k)).expect("known module");
        let mask = self.vis.mask(current);
        if mask.is_empty() || mask.iter().all(|&w| w == 0) {
            return Vec::new();
        }
        let mut out = Vec::new();
        for &(slot, start, end) in &self.runs {
            if (mask[(slot >> 6) as usize] & (1u64 << (slot & 63))) != 0 {
                out.extend(start..end);
            }
        }
        out
    }

    pub(crate) fn seen_axioms(&self, all: &[(u32, WireName)], modules: &crate::modules::Modules, k: u32) -> Vec<(u32, WireName)> {
        let current = modules.index(modules.name(k)).expect("known module");
        let mask = self.vis.mask(current);
        if mask.is_empty() || mask.iter().all(|&w| w == 0) {
            return Vec::new();
        }
        let mut out = Vec::new();
        for &(slot, start, end) in &self.runs {
            if (mask[(slot >> 6) as usize] & (1u64 << (slot & 63))) != 0 {
                out.extend(all[start as usize..end as usize].iter().cloned());
            }
        }
        out
    }
}

/// The exported partial axioms `all` the build's module `k` sees as axioms.
pub(crate) fn module_partial_axioms(all: &[(u32, WireName)], modules: &crate::modules::Modules, k: u32) -> Vec<(u32, WireName)> {
    seen_by_module(all, modules, k).into_iter().map(|i| all[i].clone()).collect()
}

/// The indices in `all` of the exported partial axioms the build's module `k` sees as axioms.
fn seen_by_module(all: &[(u32, WireName)], modules: &crate::modules::Modules, k: u32) -> Vec<usize> {
    if all.is_empty() { return Vec::new(); }
    let current = modules.index(modules.name(k)).expect("known module");
    // Legacy (`!is_module`) files see every transitive import with `ImportAccess::Legacy` (private bodies visible),
    // so `view.contains(m) && !view.private(m)` is always false.
    if !modules.is_module(current) { return Vec::new(); }
    seen(all, modules, &modules.visible(current)).collect()
}

/// The exported partial axioms `all` a module of view `view` sees as axioms: those of the modules it sees, but not
/// those of a module whose private part it sees, as it sees their definitions.
pub(crate) fn seen_as_axioms(all: &[(u32, WireName)], modules: &crate::modules::Modules, view: &crate::modules::ModuleSet) -> Vec<(u32, WireName)> {
    seen(all, modules, view).map(|i| all[i].clone()).collect()
}

/// The indices in `all` of the exported partial axioms a module of view `view` sees as axioms ([`seen_as_axioms`]).
fn seen<'a>(all: &'a [(u32, WireName)], modules: &'a crate::modules::Modules, view: &'a crate::modules::ModuleSet) -> impl Iterator<Item = usize> + 'a {
    let mut last: Option<(u32, bool)> = None;
    all.iter().enumerate().filter(move |&(_, &(owner, _))| {
        if let Some((prev, vis)) = last && prev == owner {
            return vis;
        }
        let m = modules.index(modules.name(owner)).expect("known partial axiom owner");
        let vis = view.contains(m) && !view.private(m);
        last = Some((owner, vis));
        vis
    }).map(|(i, _)| i)
}

/// Dense `0..n` equivalent of [`crate::artifact::canonical_order`] returning `rank[k] = position`, avoiding
/// hash tables, per-module `Vec` allocations, and `String` clones.
fn dense_canonical_rank<T>(names: &[String], direct: &[Vec<(usize, T)>]) -> Vec<usize> {
    let n = names.len();
    let mut pending = vec![0usize; n];
    let mut importers: Vec<Vec<usize>> = vec![Vec::new(); n];
    for (k, deps) in direct.iter().enumerate() {
        pending[k] = deps.len();
        for &(j, _) in deps {
            importers[j].push(k);
        }
    }
    let mut ready: std::collections::BTreeSet<(&str, usize)> = (0..n)
        .filter(|&k| pending[k] == 0)
        .map(|k| (names[k].as_str(), k))
        .collect();
    let mut rank = vec![0usize; n];
    let mut pos = 0usize;
    while let Some((_, k)) = ready.pop_first() {
        rank[k] = pos;
        pos += 1;
        for &d in &importers[k] {
            pending[d] -= 1;
            if pending[d] == 0 {
                ready.insert((names[d].as_str(), d));
            }
        }
    }
    assert_eq!(pos, n, "an import cycle");
    rank
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn dense_canonical_rank_matches_artifact_canonical_order() {
        let names: Vec<String> = ["Root.Z", "Root.A", "Mid.B", "Mid.A", "Top.C", "Top.A"]
            .into_iter()
            .map(String::from)
            .collect();
        let mk_imp = |j: usize| (j, DirectImport { module: names[j].clone(), public: true, all: false, meta: false });
        let direct = vec![
            vec![],
            vec![],
            vec![mk_imp(0), mk_imp(1)],
            vec![mk_imp(1)],
            vec![mk_imp(2), mk_imp(3)],
            vec![mk_imp(2)],
        ];
        let all: Vec<usize> = (0..names.len()).collect();
        let order = crate::artifact::canonical_order(
            &all,
            &|j| direct[j].iter().map(|&(i, _)| i).collect(),
            &|j| names[j].clone(),
        );
        let mut expected = vec![0; names.len()];
        for (i, k) in order.into_iter().enumerate() {
            expected[k] = i;
        }
        assert_eq!(dense_canonical_rank(&names, &direct), expected);
    }

    #[test]
    fn bitset_closure_and_zero_copy_manifest_match_reference() {
        let names: Vec<String> = ["Tc.Init", "Dep.Z", "Dep.A", "Ws.Mid", "Ws.Top"]
            .into_iter()
            .map(String::from)
            .collect();
        let mk_imp = |j: usize| (j, DirectImport { module: names[j].clone(), public: true, all: false, meta: false });
        let direct = vec![
            vec![],
            vec![mk_imp(0)],
            vec![mk_imp(0)],
            vec![mk_imp(1), mk_imp(2)],
            vec![mk_imp(3), mk_imp(0)],
        ];
        let rank = dense_canonical_rank(&names, &direct);
        let packed_direct: Vec<Vec<(usize, u8)>> = direct
            .iter()
            .map(|row| {
                row.iter()
                    .map(|(j, d)| {
                        let bits = (u8::from(d.public) * DIRECT_PUBLIC)
                            | (u8::from(d.all) * DIRECT_ALL)
                            | (u8::from(d.meta) * DIRECT_META);
                        (*j, bits)
                    })
                    .collect()
            })
            .collect();
        let dir = std::env::temp_dir().join(format!("leap-artifacts-manifest-match-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        let artifacts = Artifacts {
            dir: dir.clone(),
            base: [0; 32],
            names: names.clone(),
            deps: 3,
            dep_end: 3,
            toolchain: 1,
            dep_artifacts: vec![([0; 32], false), ([1; 32], false), ([2; 32], true)],
            direct: packed_direct,
            order: std::cell::RefCell::new(None),
            closure_bits: std::cell::RefCell::new(vec![None; names.len()]),
            present: vec![Some(([0; 32], false)), Some(([1; 32], false)), Some(([2; 32], true)), Some(([3; 32], false)), None],
            kernel: vec![None; names.len()],
            digests: vec![None; names.len()],
            own_self_digests: vec![None; names.len()],
            baseline_override: vec![false; names.len()],
            partial_axioms: Vec::new(),
            partial_axioms_gen: 0,
            unexposed_defs: Default::default(),
            dep_vis: std::cell::RefCell::new(None),
            dep_vis_queries: std::cell::Cell::new((0, 0)),
        };
        assert_eq!(artifacts.closure(4), vec![0, 2, 1, 3]);
        let expected = artifacts.manifest(4);
        assert_eq!(expected.len(), 3);
        let h = crate::artifact::store(&dir, &artifacts.header(4, Origin::Built), &expected, &[(crate::artifact::Section::Records, b"")]).unwrap();
        let a = crate::artifact::Artifact::open(&dir, &h).unwrap();
        assert!(artifacts.manifest_matches(4, &a).unwrap());
        let mut wrong = expected.clone();
        wrong[0].hash = [9; 32];
        let h_wrong = crate::artifact::store(&dir, &artifacts.header(4, Origin::Built), &wrong, &[(crate::artifact::Section::Records, b"")]).unwrap();
        let a_wrong = crate::artifact::Artifact::open(&dir, &h_wrong).unwrap();
        assert!(!artifacts.manifest_matches(4, &a_wrong).unwrap());
        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn partial_axioms_dep_vis_matches_reference() {
        let mut names = crate::name::Names::new();
        let mut modules = crate::modules::Modules::empty();
        let m0 = modules.add_module(names.of("M0"), &[], true);
        let m1 = modules.add_module(names.of("M1"), &[(m0, true, false, false)], true);
        let m2 = modules.add_module(names.of("M2"), &[(m0, true, true, false)], true);
        let m3 = modules.add_module(names.of("M3"), &[(m1, true, false, false)], true);
        let m4 = modules.add_module(names.of("M4"), &[(m1, true, false, false), (m2, false, false, false)], false);

        let mod_names: Vec<String> = ["M0", "M1", "M2", "M3", "M4"].into_iter().map(String::from).collect();
        let n = mod_names.len();
        let ax0 = vec![crate::kernel::worker::Component::Str("ax0".into())];
        let ax1 = vec![crate::kernel::worker::Component::Str("ax1".into())];
        let artifacts = Artifacts {
            dir: PathBuf::new(),
            base: [0; 32],
            names: mod_names,
            deps: 0,
            dep_end: 0,
            toolchain: 0,
            dep_artifacts: Vec::new(),
            direct: vec![Vec::new(); n],
            order: std::cell::RefCell::new(None),
            closure_bits: std::cell::RefCell::new(vec![None; n]),
            present: vec![None; n],
            kernel: vec![None; n],
            digests: vec![None; n],
            own_self_digests: vec![None; n],
            baseline_override: vec![false; n],
            partial_axioms: vec![(m0, ax0.clone()), (m1, ax1.clone())],
            partial_axioms_gen: 0,
            unexposed_defs: Default::default(),
            dep_vis: std::cell::RefCell::new(None),
            dep_vis_queries: std::cell::Cell::new((0, 0)),
        };
        // Issue enough queries at the same `graph_gen` to cross `DEP_VIS_THRESHOLD` and populate `dep_vis`.
        for _ in 0..4 {
            for k in [m0, m1, m2, m3, m4] {
                let reference = seen_as_axioms(&artifacts.partial_axioms, &modules, &modules.visible(k));
                assert_eq!(artifacts.partial_axioms_for(k, &modules), reference, "dep_vis mismatch for module {k}");
                assert_eq!(module_partial_axioms(&artifacts.partial_axioms, &modules, k), reference, "short-circuit mismatch for module {k}");
            }
        }
        assert!(artifacts.dep_vis.borrow().is_some());
        artifacts.clear_dep_vis();
        assert!(artifacts.dep_vis.borrow().is_none());
        // M1 imports M0 publicly (sees ax0); M2 imports M0 with `import all` (private visible, so not an axiom);
        // M4 is legacy (private visible, so no partial axioms).
        assert_eq!(artifacts.partial_axioms_for(m1, &modules), vec![(m0, ax0.clone())]);
        assert!(artifacts.partial_axioms_for(m2, &modules).is_empty());
        assert!(artifacts.partial_axioms_for(m4, &modules).is_empty());

        // Populate `dep_vis` again before stand-in sequence.
        for _ in 0..16 {
            let _ = artifacts.partial_axioms_for(m1, &modules);
        }
        let gen_before_standin = artifacts.dep_vis.borrow().as_ref().map(|(g, _, _)| *g);
        assert_eq!(gen_before_standin, Some(modules.graph_gen()));

        let s0 = modules.stand_in(m0);
        // Querying m0 (whose `by_name` is now `s0 >= names.len()`) must NOT rebuild `dep_vis`.
        let s0_ref = seen_as_axioms(&artifacts.partial_axioms, &modules, &modules.visible(s0));
        assert_eq!(artifacts.partial_axioms_for(m0, &modules), s0_ref);
        assert_eq!(artifacts.dep_vis.borrow().as_ref().map(|(g, _, _)| *g), gen_before_standin);
        // Querying non-stand-in importers crosses threshold at the new `graph_gen`, rebuilds, and agrees with `seen_as_axioms`.
        for _ in 0..4 {
            for k in [m0, m1, m2, m3, m4] {
                let current = modules.index(modules.name(k)).expect("known module");
                let reference = seen_as_axioms(&artifacts.partial_axioms, &modules, &modules.visible(current));
                assert_eq!(artifacts.partial_axioms_for(k, &modules), reference, "after stand_in(m0) mismatch for {k}");
            }
        }
        assert_eq!(artifacts.partial_axioms_for(m1, &modules), vec![(m0, ax0.clone())]);

        // Roll back `s0`, then create a different stand-in `s1` for `m1` at the exact same `modules.len()`.
        modules.rollback_stand_in(s0, m0, 0);
        for _ in 0..4 {
            for k in [m0, m1, m2, m3, m4] {
                let current = modules.index(modules.name(k)).expect("known module");
                let reference = seen_as_axioms(&artifacts.partial_axioms, &modules, &modules.visible(current));
                assert_eq!(artifacts.partial_axioms_for(k, &modules), reference, "after rollback_stand_in mismatch for {k}");
            }
        }
        let gen_after_rollback = artifacts.dep_vis.borrow().as_ref().map(|(g, _, _)| *g);
        assert_eq!(gen_after_rollback, Some(modules.graph_gen()));

        let s1 = modules.stand_in(m1);
        assert_eq!(s1, s0, "second stand-in reuses the popped module index");
        // Querying m1 (now stand-in `s1 >= names.len()`) takes the single-module path without rebuilding `dep_vis`.
        let s1_ref = seen_as_axioms(&artifacts.partial_axioms, &modules, &modules.visible(s1));
        assert_eq!(artifacts.partial_axioms_for(m1, &modules), s1_ref);
        assert_eq!(artifacts.dep_vis.borrow().as_ref().map(|(g, _, _)| *g), gen_after_rollback);
        // Querying all modules (including M3 which imports M1 -> s1) invalidates via `graph_gen` and matches.
        for _ in 0..4 {
            for k in [m0, m1, m2, m3, m4] {
                let current = modules.index(modules.name(k)).expect("known module");
                let reference = seen_as_axioms(&artifacts.partial_axioms, &modules, &modules.visible(current));
                assert_eq!(artifacts.partial_axioms_for(k, &modules), reference, "after stand_in(m1) mismatch for {k}");
            }
        }
        assert_eq!(artifacts.partial_axioms_for(m3, &modules), vec![(m0, ax0), (m1, ax1)]);
    }

    #[test]
    fn bootstrap_sections_batch_matches_seen_by_module() {
        use crate::kernel::worker::Component;
        let mut st = crate::env::Store::empty();
        let mut modules = crate::modules::Modules::empty();
        let mut names = Vec::new();
        let mut direct: Vec<Vec<(usize, u8)>> = Vec::new();
        let mut placed = Vec::new();
        let n = 32usize;
        for i in 0..n {
            let is_mod = i % 5 != 4;
            let mut imps = Vec::new();
            let mut dimps = Vec::new();
            if i > 0 {
                imps.push((i as u32 - 1, i % 3 != 0, i % 7 == 0, false));
                dimps.push((i - 1, 0u8));
            }
            if i > 3 {
                imps.push((i as u32 - 4, true, false, false));
                dimps.push((i - 4, 0u8));
            }
            let name = format!("B{i}");
            modules.add_module(st.names.of(&name), &imps, is_mod);
            names.push(name);
            direct.push(dimps);
            placed.push(SectionAt { path: PathBuf::new(), hash: [i as u8; 32], offset: 0, len: 0 });
        }
        // Include repeated and out-of-order owners in `partial_axioms`.
        let partial_axioms: Vec<(u32, WireName)> = vec![
            (0, vec![Component::Str("a0".into())]),
            (0, vec![Component::Str("a1".into())]),
            (5, vec![Component::Str("b0".into())]),
            (0, vec![Component::Str("a2".into())]),
            (11, vec![Component::Str("c0".into())]),
        ];
        let hidden = HiddenByModule::default();
        let bs = bootstrap_sections_from(&names, &direct, &partial_axioms, &hidden, &placed, &modules, 0);
        assert_eq!(bs.sections.len(), n);
        for (k, (native, _)) in bs.sections.iter().enumerate() {
            let expected: Vec<u32> = seen_by_module(&partial_axioms, &modules, k as u32)
                .into_iter()
                .map(|i| i as u32)
                .collect();
            assert_eq!(native.partial_axioms, expected, "bootstrap mismatch at module {k}");
        }
    }

    #[test]
    fn partial_axioms_dep_vis_invalidates_after_truncate_and_same_len_push() {
        let mut names = crate::name::Names::new();
        let mut modules = crate::modules::Modules::empty();
        // M0 and M1 are siblings with different importers:
        // M2 publicly imports M0 only; M3 publicly imports M1 only; M4 imports M0 via `import all` and M1 publicly.
        let m0 = modules.add_module(names.of("M0"), &[], true);
        let m1 = modules.add_module(names.of("M1"), &[], true);
        let m2 = modules.add_module(names.of("M2"), &[(m0, true, false, false)], true);
        let m3 = modules.add_module(names.of("M3"), &[(m1, true, false, false)], true);
        let m4 = modules.add_module(names.of("M4"), &[(m0, true, true, false), (m1, true, false, false)], true);

        let mod_names: Vec<String> = ["M0", "M1", "M2", "M3", "M4"].into_iter().map(String::from).collect();
        let n = mod_names.len();
        let mut artifacts = Artifacts {
            dir: PathBuf::new(),
            base: [0; 32],
            names: mod_names,
            deps: 0,
            dep_end: 0,
            toolchain: 0,
            dep_artifacts: Vec::new(),
            direct: vec![Vec::new(); n],
            order: std::cell::RefCell::new(None),
            closure_bits: std::cell::RefCell::new(vec![None; n]),
            present: vec![None; n],
            kernel: vec![None; n],
            digests: vec![None; n],
            own_self_digests: vec![None; n],
            baseline_override: vec![false; n],
            partial_axioms: Vec::new(),
            partial_axioms_gen: 0,
            unexposed_defs: Default::default(),
            dep_vis: std::cell::RefCell::new(None),
            dep_vis_queries: std::cell::Cell::new((0, 0)),
        };

        // 1. Record 1 partial axiom for M0 and populate `dep_vis` at length 1.
        artifacts.record_partial_axioms_json(m0 as usize, &mut names, &[serde_json::json!(["ax_m0"])]);
        for _ in 0..4 {
            for k in [m0, m1, m2, m3, m4] {
                let expected = seen_as_axioms(&artifacts.partial_axioms, &modules, &modules.visible(k));
                assert_eq!(artifacts.partial_axioms_for(k, &modules), expected);
            }
        }
        assert!(artifacts.dep_vis.borrow().is_some());

        // 2. Roll back (truncate to 0) without changing `graph_gen`, then push 1 partial axiom for M1 (same length!).
        artifacts.truncate_partial_axioms(0);
        assert!(artifacts.dep_vis.borrow().is_none());
        assert_eq!(artifacts.dep_vis_queries.get(), (0, 0));

        artifacts.record_partial_axioms_json(m1 as usize, &mut names, &[serde_json::json!(["ax_m1"])]);
        assert_eq!(artifacts.partial_axioms.len(), 1);

        // 3. Query enough times to cross threshold and rebuild `dep_vis`; every module must match `seen_as_axioms`.
        for _ in 0..5 {
            for k in [m0, m1, m2, m3, m4] {
                let expected = seen_as_axioms(&artifacts.partial_axioms, &modules, &modules.visible(k));
                assert_eq!(artifacts.partial_axioms_for(k, &modules), expected, "stale dep_vis for module {k}");
            }
        }
        assert!(artifacts.dep_vis.borrow().is_some());
        assert!(artifacts.partial_axioms_for(m2, &modules).is_empty());
        assert_eq!(artifacts.partial_axioms_for(m3, &modules).len(), 1);
        assert_eq!(artifacts.partial_axioms_for(m4, &modules).len(), 1);
    }
}
