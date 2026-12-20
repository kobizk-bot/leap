//! The build's module artifacts (`crate::artifact`): where they are stored, and the artifact hash of every module the
//! build has in its environment, which the artifacts of its importers name in their manifests, and the kernel section
//! of every module the kernel has installed, which the kernel's sections of its importers name.
use super::layout::Layout;
use crate::artifact::{DirectImport, Hash, Header, Import, Manifest, Origin};
use crate::kernel::worker::{BootstrapSections, HiddenByModule, HiddenNames, NativeModule, SectionAt, WireName, wire_name};
use std::path::PathBuf;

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
    /// Each module's direct imports in source order, repeats included.
    direct: Vec<Vec<(usize, DirectImport)>>,
    /// Each module's place in the canonical order of all modules.
    rank: Vec<usize>,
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
    /// Non-partial definitions exported as axioms, grouped by owning module index.
    unexposed_defs: HiddenByModule,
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
        let direct: Vec<Vec<(usize, DirectImport)>> = layout.imports.iter().map(|is| is.iter().map(|(j, flags)| (*j, DirectImport {
            module: layout.names[*j].clone(),
            public: flags.contains('p'), all: flags.contains('a'), meta: flags.contains('m'),
        })).collect()).collect();
        let rank = dense_canonical_rank(&layout.names, &direct);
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
            dep_artifacts, direct, rank, present: vec![None; n], kernel: vec![None; n], digests, own_self_digests: vec![None; n],
            baseline_override: vec![false; n], partial_axioms, unexposed_defs }
    }

    /// Drop the per-module graph tables (`names`, `direct`, `rank`, `dep_artifacts`) in a template before forking:
    /// every forked worker rebuilds them from its extended layout in [`Artifacts::extended`], so keeping them in the
    /// template only holds dead memory and causes workers to free inherited pages on replace.
    pub(super) fn trim_for_template(&mut self) {
        self.names = Vec::new();
        self.direct = Vec::new();
        self.rank = Vec::new();
        self.dep_artifacts = Vec::new();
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
        let Some(edges) = self.direct[k].iter().map(|(j, d)| {
            let dep = self.digests[*j]?;
            Some((super::interface::ImportEdge { module: &d.module, public: d.public, all: d.all, meta: d.meta }, dep))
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
        let edges: Vec<_> = self.direct[k].iter().map(|(j, d)| {
            let dep = self.digests[*j]?;
            Some((super::interface::ImportEdge { module: &d.module, public: d.public, all: d.all, meta: d.meta }, dep))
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
        self.partial_axioms.extend(consts.into_iter().filter_map(|c| {
            if !matches!(c.kind, crate::env::Kind::Def { partial: true, .. }) {
                return None;
            }
            axioms.contains(&crate::record::name_json(&st.names, c.name))
                .then(|| (k as u32, wire_name(&st.names, c.name)))
        }));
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
        for j in partial_axioms {
            let n = crate::info::name(names, j);
            self.partial_axioms.push((k as u32, wire_name(names, n)));
        }
    }

    /// The partial definitions the build's modules export as axioms, by module.
    pub(super) fn partial_axioms(&self) -> &[(u32, WireName)] {
        &self.partial_axioms
    }

    pub(super) fn truncate_partial_axioms(&mut self, len: usize) {
        self.partial_axioms.truncate(len);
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
            self.unexposed_defs.remove(&(k as u32));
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

    /// Module `k`'s import closure, in canonical order.
    pub(super) fn closure(&self, k: usize) -> Vec<usize> {
        let mut closure = Vec::new();
        let mut seen = vec![false; self.names.len()];
        let mut todo: Vec<usize> = self.direct[k].iter().map(|&(j, _)| j).collect();
        while let Some(j) = todo.pop() {
            if std::mem::replace(&mut seen[j], true) { continue; }
            closure.push(j);
            todo.extend(self.direct[j].iter().map(|&(i, _)| i));
        }
        // Restricting a topological order with lexical tie-breaking to an import closure preserves its order.
        closure.sort_unstable_by_key(|&j| self.rank[j]);
        closure
    }

    /// The header of the artifact of module `k` of origin `origin`.
    pub(super) fn header(&self, k: usize, origin: Origin) -> Header {
        Header { module: self.names[k].clone(), origin, base: self.base, direct: self.direct[k].iter().map(|(_, d)| d.clone()).collect() }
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
        self.native_with(k, module_partial_axioms(&self.partial_axioms, modules, k as u32), expose_all, expose_private_of)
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
        let seen = seen_by_module(partial_axioms, modules, k as u32).into_iter().map(|i| i as u32).collect();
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

/// The exported partial axioms `all` the build's module `k` sees as axioms.
pub(crate) fn module_partial_axioms(all: &[(u32, WireName)], modules: &crate::modules::Modules, k: u32) -> Vec<(u32, WireName)> {
    seen_by_module(all, modules, k).into_iter().map(|i| all[i].clone()).collect()
}

/// The indices in `all` of the exported partial axioms the build's module `k` sees as axioms.
fn seen_by_module(all: &[(u32, WireName)], modules: &crate::modules::Modules, k: u32) -> Vec<usize> {
    if all.is_empty() { return Vec::new(); }
    let current = modules.index(modules.name(k)).expect("known module");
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
fn dense_canonical_rank(names: &[String], direct: &[Vec<(usize, DirectImport)>]) -> Vec<usize> {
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
}
