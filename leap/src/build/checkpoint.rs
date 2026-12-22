//! Immutable module results shared by the workers of a dependency build: each published module's status row, which
//! names a built module's artifact in the store `artifacts/`.
use super::output::{self, Required};
use super::cache::KernelImageKeys;
use super::module_data::ModuleData;
use super::driver::Cx;
use super::layout::Layout;
use crate::artifact::{Artifact, Section};
use crate::instr::delta;
use crate::kernel::worker::RequestError;
use crate::modules::Exported;
use crate::name::Name;
use crate::parse::state::Module;
use rustc_hash::FxHashMap;
use serde_json::Value;
use std::{fs, path::{Path, PathBuf}, time::Duration};

pub(super) struct Stripe {
    dir: PathBuf,
    index: usize,
    count: usize,
    /// Restored modules and the instructions their ingest, kernel check and metadata took.
    restores: std::cell::Cell<[u64; 4]>,
}

/// Whether to cryptographically verify an artifact on restore, and optionally with which reusable scratch buffer.
pub(super) enum Verify<'a> {
    Skip,
    Alloc,
    WithBuf(&'a mut [u8]),
}

impl Verify<'_> {
    fn from_flag(verify: bool) -> Self {
        if verify { Self::Alloc } else { Self::Skip }
    }
}

impl Stripe {
    /// Where a lane's process leaves what it learned about the runtime's functions for the zygote
    /// (`lean_rt::learned`): a file per module, under the checkpoints.
    pub(super) fn learned_dir(&self) -> PathBuf { self.dir.join("learned") }

    pub(super) fn from_env() -> Option<Self> {
        let text = std::env::var("LEAP_BUILD_STRIPE").ok()?;
        let (index, count) = text.split_once('/').expect("stripe INDEX/COUNT");
        let index = index.parse().expect("stripe index");
        let count = count.parse().expect("stripe count");
        assert!(index < count, "stripe index must be below count");
        let dir = std::env::var_os("LEAP_BUILD_CHECKPOINTS").expect("shared module checkpoint directory").into();
        Some(Self::lane(dir, index, count))
    }

    /// Lane `index` of `count` sharing the checkpoints in `dir`.
    pub(super) fn lane(dir: PathBuf, index: usize, count: usize) -> Self {
        Self { dir, index, count, restores: Default::default() }
    }

    /// The lane's plan: every selected module in build order (the imports it plans views and the meta layer for), and
    /// the scheduler that hands out the modules it builds or restores, besides those it `held` when it started.
    pub(super) fn plan(&self, layout: &Layout, selected: &[bool], held: &[bool]) -> (Vec<usize>, Lane) {
        let order: Vec<usize> = (layout.deps..layout.names.len()).filter(|&k| selected[k]).collect();
        (order, Lane::new(self, layout, selected, held))
    }

    pub(super) fn published(&self, k: usize) -> bool { published(&self.dir, k) }

    /// The plan of a process the build's zygote forked to build module `k`, whose imports it installed: `k` alone, none
    /// restored, and no other lane's state read from the checkpoint directory.
    pub(super) fn forked(&self, layout: &Layout, k: usize, held: &[bool]) -> Lane {
        let n = layout.names.len();
        let mut owned = vec![false; n];
        owned[k] = true;
        let mut local = held.to_vec();
        local[k] = true;
        Lane { selected: Vec::new(), priority: Vec::new(), importers: Vec::new(), unpublished_imports: Vec::new(),
            newly_published: Vec::new(), newly_ready: Vec::new(), changes: 0, owned, local, queue: [k].into(), deps: layout.deps,
            imports: Vec::new(), published: Vec::new(), claimed: Vec::new(), watch: None,
            gone: Vec::new(), released: false, held: false, starved: None }
    }

    /// Like [`Stripe::forked`], for a batch of mutually independent ready modules whose imports the zygote already
    /// installed.
    pub(super) fn forked_batch(&self, layout: &Layout, modules: &[usize], held: &[bool]) -> Lane {
        let n = layout.names.len();
        let mut owned = vec![false; n];
        let mut local = held.to_vec();
        for &k in modules {
            owned[k] = true;
            local[k] = true;
        }
        Lane { selected: Vec::new(), priority: Vec::new(), importers: Vec::new(), unpublished_imports: Vec::new(),
            newly_published: Vec::new(), newly_ready: Vec::new(), changes: 0, owned, local,
            queue: modules.iter().copied().collect(), deps: layout.deps,
            imports: Vec::new(), published: Vec::new(), claimed: Vec::new(), watch: None,
            gone: Vec::new(), released: false, held: false, starved: None }
    }

    /// Claim module `k` for this lane: false when another lane has.
    fn claim(&self, k: usize) -> bool { self.claim_for(k, self.index) }

    /// Claim module `k` for lane `lane`: false when another lane has.
    fn claim_for(&self, k: usize, lane: usize) -> bool {
        let path = self.dir.join(format!("claim-{k}"));
        match fs::OpenOptions::new().write(true).create_new(true).open(&path) {
            Ok(mut f) => {
                if let Err(e) = std::io::Write::write_all(&mut f, lane.to_string().as_bytes()) {
                    let _ = fs::remove_file(&path);
                    output::fatal(format_args!("write module claim {}", path.display()), e);
                }
                true
            }
            Err(err) if err.kind() == std::io::ErrorKind::AlreadyExists => false,
            Err(err) => output::fatal(format_args!("create module claim {}", path.display()), err),
        }
    }

    /// Release a claim on module `k`, if present, so a later attempt can claim it.
    fn unclaim(&self, k: usize) {
        match fs::remove_file(self.dir.join(format!("claim-{k}"))) {
            Ok(()) => {}
            Err(err) if err.kind() == std::io::ErrorKind::NotFound => {}
            Err(err) => output::fatal(format_args!("remove module claim {}", self.dir.join(format!("claim-{k}")).display()), err),
        }
    }

    fn claimed_by(&self, k: usize) -> Option<usize> {
        fs::read_to_string(self.dir.join(format!("claim-{k}"))).ok()?.trim().parse().ok()
    }

    /// Whether lane `i` ended for good, or retired: it builds nothing more, and holds no claim.
    fn gone(&self, i: usize) -> bool { self.dir.join(format!("gone-{i}")).exists() }

    /// Mark this lane gone, which wakes the others.
    fn mark_gone(&self) {
        output::write(self.dir.join(format!("gone-{}", self.index)), "");
    }

    /// This lane ended for good, as its supervisor saw: publish `failed`, the status row of the module it ended in
    /// (`(k, row)`), release its other claims, which the other lanes then take, and mark it gone, so that no lane waits
    /// for it.
    pub(super) fn abandon(&self, failed: Option<(usize, Value)>) {
        if let Some((k, row)) = failed && !self.published(k) {
            self.publish(k, &row);
        }
        for entry in fs::read_dir(&self.dir).expect("lane checkpoints").flatten() {
            let Some(k) = entry.file_name().to_str().and_then(|n| n.strip_prefix("claim-")?.parse::<usize>().ok()) else { continue };
            if self.claimed_by(k) == Some(self.index) && !self.published(k) {
                fs::remove_file(entry.path()).expect("release a claim");
            }
        }
        self.mark_gone();
    }

    /// The store of the build's artifacts.
    pub(super) fn artifacts(&self) -> PathBuf {
        self.dir.join("artifacts")
    }

    pub(super) fn load(&self, k: usize, wait: bool) -> Option<Value> {
        loop {
            match fs::read(self.dir.join(k.to_string()).join("status.json")) {
                Ok(bytes) => return Some(serde_json::from_slice(&bytes).expect("checkpoint status")),
                Err(err) if err.kind() == std::io::ErrorKind::NotFound && wait => {
                    std::thread::sleep(Duration::from_millis(50));
                }
                Err(err) if err.kind() == std::io::ErrorKind::NotFound => return None,
                Err(err) => panic!("read module checkpoint: {err}"),
            }
        }
    }

    /// Import module `k`, `module`, from the artifact its status row `row` names.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn restore(&self, cx: &mut Cx, k: usize, module: &str, row: &Value, verify: Verify<'_>, cache_store: Option<&Path>, defer_kernel: bool, warm_zygote: bool) -> bool {
        self.restore_with_repack(cx, k, module, row, verify, cache_store, defer_kernel, warm_zygote, false).is_some()
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn restore_with_repack(&self, cx: &mut Cx, k: usize, module: &str, row: &Value, verify: Verify<'_>, cache_store: Option<&Path>, defer_kernel: bool, warm_zygote: bool, allow_repack: bool) -> Option<Option<crate::artifact::Hash>> {
        let hash = crate::artifact::of_hex(row["artifact"].as_str().expect("a built module's artifact")).expect("an artifact hash");
        let store = cache_store.map(Path::to_path_buf).unwrap_or_else(|| cx.artifacts.dir.clone());
        let ([ingest, kernel, rest], repacked) = restore_artifact_with_trust(cx, &store, k, module, &hash, verify, true, cache_store.is_some(), defer_kernel, warm_zygote, allow_repack)?;
        let [n, i, kn, r] = self.restores.get();
        self.restores.set([n + 1, i + ingest, kn + kernel, r + rest]);
        Some(repacked)
    }

    #[allow(clippy::too_many_arguments)]
    fn restore_prefetched(&self, cx: &mut Cx, k: usize, module: &str, hash: &crate::artifact::Hash, prefetched: PrefetchedArtifact, from_user_cache: bool, defer_kernel: bool, warmup: RestoreWarmup, allow_repack: bool) -> Option<Option<crate::artifact::Hash>> {
        let ([ingest, kernel, rest], repacked) = install_prefetched_artifact(cx, k, module, hash, prefetched, true, from_user_cache, defer_kernel, warmup, allow_repack)?;
        let [n, i, kn, r] = self.restores.get();
        self.restores.set([n + 1, i + ingest, kn + kernel, r + rest]);
        Some(repacked)
    }
}

/// Import module `k`, `module`, from its artifact `hash` in the build's store, which must be the artifact this build
/// would make of it (its header and manifest the build's): the instructions it took (reading, the kernel section, the
/// rest), or none when it is another's. When `verify` is true (artifacts arriving from outside this build's own lanes),
/// every section's BLAKE3 hash is checked before installing.
pub(super) fn restore_artifact(cx: &mut Cx, k: usize, module: &str, hash: &crate::artifact::Hash, verify: bool) -> Option<[u64; 3]> {
    let store = cx.artifacts.dir.clone();
    restore_artifact_from(cx, &store, k, module, hash, verify, true)
}

/// Install a prefetched workspace import into a single-file LSP worker (`warm_zygote = false`, skipping per-import
/// view/meta/parser warming that only benefits processes which will fork further lanes, and pipelining kernel
/// section imports via `import_section_async`; the caller flushes imports after the loop).
pub(super) fn restore_lsp_prefetched(
    cx: &mut Cx,
    k: usize,
    module: &str,
    hash: &crate::artifact::Hash,
    prefetched: PrefetchedArtifact,
    mut timings: Option<&mut RestoreTimings>,
) -> Option<[u64; 3]> {
    install_prefetched_artifact_timed(cx, k, module, hash, prefetched, true, false, false, RestoreWarmup::None, false, true, timings.as_deref_mut()).map(|(c, _)| c)
}

/// Like [`restore_artifact`], reading the artifact from `store` and optionally skipping section verification or
/// `lean_meta::install_module_entries` when `module` is already mapped as a dependency image in `lean-rt`.
pub(super) fn restore_artifact_from(
    cx: &mut Cx,
    store: &Path,
    k: usize,
    module: &str,
    hash: &crate::artifact::Hash,
    verify: bool,
    load_entries: bool,
) -> Option<[u64; 3]> {
    restore_artifact_with_trust(cx, store, k, module, hash, Verify::from_flag(verify), load_entries, false, false, true, false).map(|(c, _)| c)
}

pub(super) fn restore_artifact_from_cache_with_repack(
    cx: &mut Cx,
    cache_store: &Path,
    k: usize,
    module: &str,
    hash: &crate::artifact::Hash,
    allow_repack: bool,
) -> Option<([u64; 3], Option<crate::artifact::Hash>)> {
    restore_artifact_with_trust(cx, cache_store, k, module, hash, Verify::Alloc, true, true, false, true, allow_repack)
}

/// Only fresh lane results need a shared view of their imports. Bulk cache replay
/// prepares parser and module caches without building a view for each hit.
#[derive(Clone, Copy, PartialEq, Eq)]
enum RestoreWarmup {
    None,
    Caches,
    Source,
}

impl RestoreWarmup {
    fn for_install(warm_zygote: bool, from_user_cache: bool, row: &Value) -> Self {
        // A repacked hit lives in the build's own store but still has its cache row.
        if !warm_zygote { Self::None }
        else if from_user_cache || row["cached"] == true { Self::Caches }
        else { Self::Source }
    }
}

pub(super) struct PrefetchedArtifact {
    artifact: Artifact,
    verified: bool,
    output: ModuleData,
    records: Vec<u8>,
}

/// Minimal `Section::Module` projection for repack-only imports and repack targets: skips parsing
/// `parser`, `recursion`, `renames`, `imports`, and meta entry tables when no source module needs them.
#[derive(serde::Deserialize)]
struct RepackModuleData {
    #[serde(default)]
    visibility: Value,
    #[serde(default)]
    partial_axioms: Vec<Value>,
    #[serde(default)]
    self_digests: Option<super::interface::SelfDigests>,
}

struct PrefetchedRepack {
    artifact: Artifact,
    verified: bool,
    output: RepackModuleData,
}

enum PrefetchedForRepack {
    Full(PrefetchedArtifact),
    RepackOnly(PrefetchedRepack),
}

impl PrefetchedForRepack {
    fn artifact(&self) -> &Artifact {
        match self {
            Self::Full(p) => &p.artifact,
            Self::RepackOnly(p) => &p.artifact,
        }
    }

    fn verified(&self) -> bool {
        match self {
            Self::Full(p) => p.verified,
            Self::RepackOnly(p) => p.verified,
        }
    }

    fn visibility(&self) -> &Value {
        match self {
            Self::Full(p) => &p.output.visibility,
            Self::RepackOnly(p) => &p.output.visibility,
        }
    }

    /// Its artifact completed when partial (`partial::whole_artifact`); a failure to complete it ends the process.
    fn into_whole(self) -> Self {
        let whole = |a: Artifact| super::partial::whole_artifact(a).unwrap_or_else(|e| super::partial::fatal(&e));
        match self {
            Self::Full(mut p) => {
                p.artifact = whole(p.artifact);
                Self::Full(p)
            }
            Self::RepackOnly(mut p) => {
                p.artifact = whole(p.artifact);
                Self::RepackOnly(p)
            }
        }
    }
}

fn prefetch_repack_artifact(store: &Path, module: &str, hash: &crate::artifact::Hash, verify: Verify<'_>) -> PrefetchedRepack {
    let artifact = Artifact::open(store, hash).unwrap_or_else(|e| panic!("{module}: {e}"));
    let verified = match verify {
        Verify::Skip => false,
        Verify::Alloc => {
            super::partial::verify(&artifact).unwrap_or_else(|e| panic!("{module}: {e}"));
            true
        }
        Verify::WithBuf(buf) => {
            super::partial::verify_with_buf(&artifact, buf).unwrap_or_else(|e| panic!("{module}: {e}"));
            true
        }
    };
    let output: RepackModuleData = crate::json::from_slice_deep(
        artifact.section(Section::Module).unwrap_or_else(|e| panic!("{module}: {e}")),
    ).expect("repack module data");
    PrefetchedRepack { artifact, verified, output }
}

#[derive(Default, Clone, Copy)]
pub(super) struct RestoreTimings {
    pub(super) entries_ns: u128,
    pub(super) consts_ns: u128,
    pub(super) kernel_ns: u128,
    pub(super) records_ns: u128,
}

pub(super) fn prefetch_artifact(store: &Path, module: &str, hash: &crate::artifact::Hash, verify: Verify<'_>) -> PrefetchedArtifact {
    let artifact = Artifact::open(store, hash).unwrap_or_else(|e| panic!("{module}: {e}"));
    let verified = match verify {
        Verify::Skip => false,
        Verify::Alloc => {
            super::partial::verify(&artifact).unwrap_or_else(|e| panic!("{module}: {e}"));
            true
        }
        Verify::WithBuf(buf) => {
            super::partial::verify_with_buf(&artifact, buf).unwrap_or_else(|e| panic!("{module}: {e}"));
            true
        }
    };
    let output: ModuleData = crate::json::from_slice_deep(
        artifact.section(Section::Module).unwrap_or_else(|e| panic!("{module}: {e}")),
    ).expect("module data");
    let records = artifact.section(Section::Records).unwrap_or_else(|e| panic!("{module}: {e}")).to_vec();
    PrefetchedArtifact { artifact, verified, output, records }
}

#[allow(clippy::too_many_arguments)]
fn restore_artifact_with_trust(
    cx: &mut Cx,
    store: &Path,
    k: usize,
    module: &str,
    hash: &crate::artifact::Hash,
    verify: Verify<'_>,
    load_entries: bool,
    from_user_cache: bool,
    defer_kernel: bool,
    warm_zygote: bool,
    allow_repack: bool,
) -> Option<([u64; 3], Option<crate::artifact::Hash>)> {
    let prefetched = prefetch_artifact(store, module, hash, verify);
    let warmup = if warm_zygote { RestoreWarmup::Caches } else { RestoreWarmup::None };
    install_prefetched_artifact(cx, k, module, hash, prefetched, load_entries, from_user_cache, defer_kernel, warmup, allow_repack)
}

fn flush_deferred_kernel_in(meta: &mut crate::meta::Meta, artifacts: &super::artifacts::Artifacts) {
    // Keep the current and remaining deferred entries in `meta.kernel_deferred` while importing so a
    // mid-flush `revive_kernel` skips them and `with_live_kernel` replays the current entry once.
    while let Some(&(index, ref at, from_cache)) = meta.kernel_deferred.front() {
        let at = at.clone();
        let native = artifacts.native(index as usize, meta.modules.as_ref().expect("the build's modules"));
        let mapped = meta.root_kernels.sources.image_module(native.clone());
        let Some(res) = meta.with_live_kernel(|kernel| {
            if from_cache {
                kernel.import_cached_section_async(mapped.clone(), at.clone())
            } else {
                kernel.import_section_async(mapped.clone(), at.clone())
            }
        }) else {
            meta.kernel_deferred.clear();
            return;
        };
        res.unwrap_or_else(|e| panic!("{}: installing deferred kernel section: {e}", native.name));
        meta.kernel_deferred.pop_front();
        meta.kernel_replayed.push((index, at, from_cache));
    }
}

#[allow(clippy::too_many_arguments)]
fn install_prefetched_artifact(
    cx: &mut Cx,
    k: usize,
    module: &str,
    hash: &crate::artifact::Hash,
    prefetched: PrefetchedArtifact,
    load_entries: bool,
    from_user_cache: bool,
    defer_kernel: bool,
    warmup: RestoreWarmup,
    allow_repack: bool,
) -> Option<([u64; 3], Option<crate::artifact::Hash>)> {
    install_prefetched_artifact_timed(cx, k, module, hash, prefetched, load_entries, from_user_cache, defer_kernel, warmup, allow_repack, false, None)
}

#[allow(clippy::too_many_arguments)]
fn install_prefetched_artifact_timed(
    cx: &mut Cx,
    k: usize,
    module: &str,
    hash: &crate::artifact::Hash,
    prefetched: PrefetchedArtifact,
    load_entries: bool,
    from_user_cache: bool,
    defer_kernel: bool,
    warmup: RestoreWarmup,
    allow_repack: bool,
    pipeline_kernel: bool,
    mut timings: Option<&mut RestoreTimings>,
) -> Option<([u64; 3], Option<crate::artifact::Hash>)> {
    let PrefetchedArtifact { artifact, verified: verified_manifest, mut output, records } = prefetched;
    let mut needs_repack = false;
    if verified_manifest {
        if artifact.header != cx.artifacts.header(k, artifact.header.origin) {
            return None;
        }
        if !cx.artifacts.manifest_matches(k, &artifact).unwrap_or_else(|e| panic!("{module}: {e}")) {
            if !allow_repack || cx.e.m.kernel.is_none() {
                return None;
            }
            needs_repack = true;
        }
    }
    if output.visibility["unknown"].as_array().is_some_and(|names| !names.is_empty()) {
        return None;
    }
    // A repack writes the artifact again from its sections: a partial artifact's, once completed.
    let artifact = if needs_repack { super::partial::whole_artifact(artifact).unwrap_or_else(|e| super::partial::fatal(&e)) } else { artifact };
    let (kernel_offset, kernel_len, kernel_hash) = artifact.place(Section::Kernel).unwrap_or_else(|e| panic!("{module}: {e}"));
    let is_zygote = !super::recovery::in_lane();
    if is_zygote && cx.e.m.ws_kernel_preinstalled.contains(&(k as u32))
        && (needs_repack || cx.artifacts.kernel_hash(k) != Some(kernel_hash))
    {
        return None;
    }
    let is_stand_in = artifact.header.origin == crate::artifact::Origin::StandIn;
    let lossy_stand_in = is_stand_in && cx.reference.is_some();
    if is_stand_in && (from_user_cache || verified_manifest) && !validate_stand_in_artifact_visibility(&cx.e.m, module, &artifact, &output.visibility, lossy_stand_in) {
        return None;
    }
    let t0 = crate::instr::count_with_workers();
    if is_zygote {
        let share = warmup == RestoreWarmup::Source && !is_stand_in;
        super::driver::enter_module_restore(cx, module, share);
        if share {
            super::driver::enter_module_lean_meta(cx);
        }
    } else {
        super::driver::enter_module(cx, module);
    }
    let t_step0 = timings.is_some().then(std::time::Instant::now);
    let defer_commit_side_effects = needs_repack || (!is_zygote && from_user_cache);
    if load_entries && !defer_commit_side_effects {
        crate::elab::lean_meta::install_module_entries(
            &mut cx.e, module, &artifact, output.entries_immutable,
            output.cold_entries_immutable, output.cold_entries_exts.take(),
            output.ir_immutable, output.ir_exts.take(), output.ir_decls.take(),
        ).expect("read module entries");
    }
    if let (Some(t), Some(t0)) = (timings.as_deref_mut(), t_step0) {
        t.entries_ns += t0.elapsed().as_nanos();
    }
    let t_step1 = timings.is_some().then(std::time::Instant::now);
    let meta = &mut cx.e.m;
    if lossy_stand_in
        && let Some(modules) = meta.modules.as_mut()
        && let Some(cur) = modules.current
    {
        modules.mark_lossy(cur);
    }
    let first_env = meta.env.len();
    let index = meta.modules.as_ref().expect("the build's modules").current.expect("the module entered");
    let (const_off, const_len, _) = artifact.place(Section::Constants).unwrap_or_else(|e| panic!("{module}: {e}"));
    let sec = super::const_section::ConstSection::of_artifact(&artifact).unwrap_or_else(|e| panic!("{module}: parse constants: {e}"));
    let mut name_memo = super::const_section::DecodeMemo::default();
    let mut const_entries = Vec::with_capacity(sec.const_count());
    let mut wf_names = Vec::with_capacity(sec.wf_count());
    let mut structural_names = Vec::with_capacity(sec.structural_count());
    {
        let empty = FxHashMap::default();
        let mut sink = super::const_section::MutStoreSink { st: &mut meta.st, persist: true, renamed: &empty };
        for i in 0..sec.const_count() {
            let (name_id, lparams) = sec.const_name_and_lparams(i);
            let name = sec.decode_name(name_id, &mut sink, &mut name_memo);
            const_entries.push((i as u32, name, lparams));
        }
        for i in 0..sec.wf_count() {
            let name = sec.decode_name(sec.wf_name_id(i), &mut sink, &mut name_memo);
            wf_names.push((i as u32, name));
        }
        for i in 0..sec.structural_count() {
            let name = sec.decode_name(sec.structural_name_id(i), &mut sink, &mut name_memo);
            structural_names.push((i as u32, name));
        }
    }
    let mapped = crate::env::MappedModule::deferred(artifact.path.clone(), const_off, const_len, artifact.hash);
    let mapped_mod = meta.env.add_mapped_module(mapped);
    if !defer_commit_side_effects {
        for (wf_idx, name) in &wf_names {
            meta.env.push_lazy_wf(*name, mapped_mod, *wf_idx, index);
        }
        for (struct_idx, name) in &structural_names {
            meta.env.push_lazy_structural(*name, mapped_mod, *struct_idx, index);
        }
    }
    let mut forms = FxHashMap::default();
    for (key, form) in [("absent", Exported::Absent), ("axioms", Exported::Axiom)] {
        for n in output.visibility[key].as_array().into_iter().flatten() {
            forms.insert(crate::info::name(&mut meta.st.names, n), form);
        }
    }
    let already_in_dep_kernel = is_zygote && meta.kernel_preinstalled.remove(&(k as u32));
    let already_in_ws_kernel = is_zygote && meta.ws_kernel_preinstalled.remove(&(k as u32));
    let prev_partial_axioms = cx.artifacts.partial_axioms().len();
    let prev_unexposed_defs = cx.artifacts.unexposed_defs().clone();
    let restored_unexposed = if already_in_dep_kernel {
        Default::default()
    } else {
        cx.artifacts.record_partial_axioms_json(k, &mut meta.st.names, &output.partial_axioms);
        let defs = const_entries.iter().filter_map(|&(idx, name, _)| {
            (forms.get(&name) == Some(&Exported::Axiom) && sec.is_non_partial_def(idx as usize))
                .then(|| crate::kernel::worker::wire_name(&meta.st.names, name))
        }).collect();
        cx.artifacts.record_unexposed_defs_list(k, defs)
    };
    for (const_idx, name, lparams) in const_entries {
        let form = forms.get(&name).copied().unwrap_or(Exported::AsIs);
        if meta.env.index_of(name).is_some() {
            meta.ensure_restore_visibility();
        }
        if is_stand_in {
            let loaded_hit = meta.env.index_of(name).is_some() && {
                meta.ensure_restore_visibility();
                let loaded = meta.loaded.as_ref().expect("loaded");
                let visible = meta.visible.as_ref().expect("visible");
                meta.loaded_copy_in(index, loaded, visible, name).is_some()
            };
            if loaded_hit {
                let c = meta.env.decode_mapped_const(mapped_mod, const_idx, &meta.st);
                meta.adopt_stand_in_const(&c, form, true)
                    .unwrap_or_else(|e| panic!("{module}: pre-validated stand-in adoption failed for {}: {e}", meta.st.names.display(name)));
                continue;
            }
            if needs_repack {
                let c = meta.env.decode_mapped_const(mapped_mod, const_idx, &meta.st);
                meta.add_const(c, form);
            } else {
                meta.add_lazy_const(name, (mapped_mod, const_idx), lparams, form);
            }
        } else if meta.loaded_copy(name).is_some() {
            let c = meta.env.decode_mapped_const(mapped_mod, const_idx, &meta.st);
            if meta.adopt_const(&c, form) {
                continue;
            }
            meta.add_const(c, form);
        } else if needs_repack {
            let c = meta.env.decode_mapped_const(mapped_mod, const_idx, &meta.st);
            meta.add_const(c, form);
        } else {
            meta.add_lazy_const(name, (mapped_mod, const_idx), lparams, form);
        }
    }
    if let (Some(t), Some(t1_w)) = (timings.as_deref_mut(), t_step1) {
        t.consts_ns += t1_w.elapsed().as_nanos();
    }
    let t_step2 = timings.is_some().then(std::time::Instant::now);
    let t1 = crate::instr::count_with_workers();
    let mut final_hash = *hash;
    let mut repacked_hash = None;
    // The kernel installs the module from its section, or re-checks its declarations over interface-identical
    // updated imports to produce a fresh kernel section when `needs_repack` is set.
    if needs_repack {
        if is_zygote && !meta.kernel_deferred.is_empty() {
            flush_deferred_kernel_in(meta, &cx.artifacts);
        }
        if is_zygote {
            // Recover a lost import before starting the repack. A refusal stays
            // recorded on the worker and is returned by begin_module.
            let _ = meta.with_live_kernel(|kernel| kernel.flush_imports());
        }
        let (mut added, unsafe_defs): (Vec<_>, Vec<_>) = meta.env.since(&meta.st, first_env).partition(|c| !c.unsafe_);
        added.extend(unsafe_defs);
        let native = cx.artifacts.native(k, meta.modules.as_ref().expect("the build's modules"));
        let provenance = if is_stand_in {
            crate::kernel::worker::Provenance::StandIn
        } else {
            crate::kernel::worker::Provenance::Source
        };
        let mapped = meta.root_kernels.sources.image_module(native.clone());
        let checked = meta.kernel.as_mut().map(|kernel| {
            let res = kernel.begin_module(mapped)
                .and_then(|()| {
                    kernel.check_stand_in(&meta.st, &meta.env, &added, &crate::kernel::worker::Limits::NONE)
                        .map_err(|e| RequestError::Refused(e.message))
                })
                .and_then(|()| kernel.commit_module(provenance));
            match res {
                Err(RequestError::Refused(reason)) => match kernel.rollback_module() {
                    Ok(()) => Err(RequestError::Refused(reason)),
                    Err(err) => Err(RequestError::Irreversible(format!("{reason} (kernel rollback failed: {err})"))),
                },
                other => other,
            }
        });
        let (new_kernel_hash, new_kernel_bytes) = match checked {
            Some(Ok(repacked)) => repacked,
            other => {
                if let Some(Err(err)) = other {
                    let reason = match err {
                        RequestError::Refused(reason) => reason,
                        RequestError::Irreversible(reason) => {
                            // A lane must be replaced by its supervisor. The zygote can restore
                            // the accepted imports on a fresh kernel before retrying from source.
                            if !is_zygote { panic!("{module}: irreversible kernel repack failure: {reason}"); }
                            let _ = meta.with_live_kernel(|_| Ok(()));
                            reason
                        }
                    };
                    eprintln!("{module}: kernel repack failed, rebuilding from source: {reason}");
                }
                cx.artifacts.truncate_partial_axioms(prev_partial_axioms);
                cx.artifacts.restore_unexposed_defs(prev_unexposed_defs);
                super::driver::forget_since(&mut cx.e.m, first_env);
                if let Some(modules) = cx.e.m.modules.as_mut() {
                    modules.rollback_module_consts(index, first_env);
                }
                cx.e.m.entries_changed();
                cx.e.reset();
                return None;
            }
        };
        let header = cx.artifacts.header(k, artifact.header.origin);
        let new_manifest = cx.artifacts.manifest_refs(k);
        let mut sections: Vec<(Section, &[u8])> = vec![
            (Section::Constants, artifact.section(Section::Constants).unwrap_or_else(|e| panic!("{module}: {e}"))),
            (Section::Records, &records),
            (Section::Module, artifact.section(Section::Module).unwrap_or_else(|e| panic!("{module}: {e}"))),
            (Section::Kernel, &new_kernel_bytes),
        ];
        for sec_kind in [Section::Entries, Section::ColdEntries, Section::Ir] {
            if let Ok(bytes) = artifact.section(sec_kind) {
                sections.push((sec_kind, bytes));
            }
        }
        let new_hash = crate::artifact::store_refs(&cx.artifacts.dir, &header, &new_manifest, &sections)
            .unwrap_or_else(|e| output::fatal(format_args!("store repacked artifact for {module} in {}", cx.artifacts.dir.display()), e));
        let new_artifact = Artifact::open(&cx.artifacts.dir, &new_hash)
            .unwrap_or_else(|e| panic!("{module}: opening repacked artifact: {e}"));
        let (new_const_off, new_const_len, _) = new_artifact.place(Section::Constants).unwrap_or_else(|e| panic!("{module}: {e}"));
        let new_mapped = crate::env::MappedModule::deferred(new_artifact.path.clone(), new_const_off, new_const_len, new_artifact.hash);
        let new_mapped_mod = meta.env.add_mapped_module(new_mapped);
        for (wf_idx, name) in wf_names {
            meta.env.push_lazy_wf(name, new_mapped_mod, wf_idx, index);
        }
        for (struct_idx, name) in structural_names {
            meta.env.push_lazy_structural(name, new_mapped_mod, struct_idx, index);
        }
        let (new_k_off, new_k_len, new_k_hash) = new_artifact.place(Section::Kernel).unwrap_or_else(|e| panic!("{module}: {e}"));
        debug_assert_eq!(new_k_hash, new_kernel_hash);
        let at = crate::kernel::worker::SectionAt { path: new_artifact.path.clone(), offset: new_k_off as u64, len: new_k_len as u64, hash: new_k_hash };
        if is_zygote {
            meta.kernel_replayed.push((native.index, at.clone(), false));
        }
        if !restored_unexposed.is_empty() {
            let mapped_k = meta.root_kernels.sources.image_index(k as u32);
            if let Some(res) = meta.with_live_kernel(|kernel| kernel.register_unexposed_defs(&[(mapped_k, restored_unexposed.clone())])) {
                res.unwrap_or_else(|e| panic!("{module}: registering unexposed defs after repack: {e}"));
            }
        }
        meta.root_kernels.sources.imported.push((crate::kernel::worker::NativeModule { partial_axioms: Vec::new(), ..native }, at, false));
        if meta.root_kernels.sources.partial_axioms.len() == prev_partial_axioms {
            meta.root_kernels.sources.partial_axioms.extend_from_slice(&cx.artifacts.partial_axioms()[prev_partial_axioms..]);
        } else {
            meta.root_kernels.sources.partial_axioms = cx.artifacts.partial_axioms().to_vec();
        }
        meta.root_kernels.sources.unexposed_defs = cx.artifacts.unexposed_defs().clone();
        cx.artifacts.set_kernel(k, new_k_hash);
        if load_entries {
            crate::elab::lean_meta::install_module_entries(
                &mut cx.e, module, &new_artifact, output.entries_immutable,
                output.cold_entries_immutable, output.cold_entries_exts.take(),
                output.ir_immutable, output.ir_exts.take(), output.ir_decls.take(),
            ).expect("read repacked module entries");
        }
        final_hash = new_hash;
        repacked_hash = Some(new_hash);
    } else if already_in_dep_kernel {
        assert_eq!(cx.artifacts.kernel_hash(k), Some(kernel_hash), "{module}: preinstalled kernel section hash mismatch");
    } else if already_in_ws_kernel {
        assert_eq!(cx.artifacts.kernel_hash(k), Some(kernel_hash), "{module}: preinstalled workspace kernel section hash mismatch");
        if !restored_unexposed.is_empty() {
            let mapped_k = meta.root_kernels.sources.image_index(k as u32);
            if let Some(res) = meta.with_live_kernel(|kernel| kernel.register_unexposed_defs(&[(mapped_k, restored_unexposed.clone())])) {
                res.unwrap_or_else(|e| panic!("{module}: registering preinstalled ws unexposed defs: {e}"));
            }
        }
        if meta.root_kernels.sources.partial_axioms.len() == prev_partial_axioms {
            meta.root_kernels.sources.partial_axioms.extend_from_slice(&cx.artifacts.partial_axioms()[prev_partial_axioms..]);
        } else {
            meta.root_kernels.sources.partial_axioms = cx.artifacts.partial_axioms().to_vec();
        }
        meta.root_kernels.sources.unexposed_defs = cx.artifacts.unexposed_defs().clone();
    } else {
        let at = crate::kernel::worker::SectionAt { path: artifact.path.clone(), offset: kernel_offset as u64, len: kernel_len as u64, hash: kernel_hash };
        let modules = meta.modules.as_ref().expect("the build's modules");
        let native = cx.artifacts.native(k, modules);
        if is_zygote && defer_kernel {
            meta.kernel_deferred.push_back((native.index, at.clone(), from_user_cache));
        } else {
            let mapped = meta.root_kernels.sources.image_module(native.clone());
            let import_res = meta.with_live_kernel(|kernel| {
                match (is_zygote || pipeline_kernel, from_user_cache) {
                    (true, false) => kernel.import_section_async(mapped.clone(), at.clone()),
                    (false, false) => kernel.import_section(mapped.clone(), at.clone()),
                    (true, true) => kernel.import_cached_section_async(mapped.clone(), at.clone()),
                    (false, true) => kernel.import_cached_section(mapped.clone(), at.clone()),
                }
            }).expect("checkpoint imports use the kernel");
            if let Err(err) = import_res {
                let alive = cx.e.m.kernel.as_mut().is_some_and(|k| k.alive());
                if !is_zygote && from_user_cache && alive {
                    eprintln!("{module}: cached kernel import refused, rebuilding: {err}");
                    cx.artifacts.truncate_partial_axioms(prev_partial_axioms);
                    cx.artifacts.restore_unexposed_defs(prev_unexposed_defs);
                    super::driver::forget_since(&mut cx.e.m, first_env);
                    if let Some(modules) = cx.e.m.modules.as_mut() {
                        modules.rollback_module_consts(index, first_env);
                    }
                    cx.e.m.entries_changed();
                    cx.e.reset();
                    return None;
                }
                panic!("{module}: installing its kernel section: {err}");
            }
            if is_zygote {
                cx.e.m.kernel_replayed.push((native.index, at.clone(), from_user_cache));
            }
        }
        if defer_commit_side_effects {
            for (wf_idx, name) in wf_names {
                cx.e.m.env.push_lazy_wf(name, mapped_mod, wf_idx, index);
            }
            for (struct_idx, name) in structural_names {
                cx.e.m.env.push_lazy_structural(name, mapped_mod, struct_idx, index);
            }
        }
        cx.e.m.root_kernels.sources.imported.push((crate::kernel::worker::NativeModule { partial_axioms: Vec::new(), ..native }, at, from_user_cache));
        if cx.e.m.root_kernels.sources.partial_axioms.len() == prev_partial_axioms {
            cx.e.m.root_kernels.sources.partial_axioms.extend_from_slice(&cx.artifacts.partial_axioms()[prev_partial_axioms..]);
        } else {
            cx.e.m.root_kernels.sources.partial_axioms = cx.artifacts.partial_axioms().to_vec();
        }
        cx.e.m.root_kernels.sources.unexposed_defs = cx.artifacts.unexposed_defs().clone();
        cx.artifacts.set_kernel(k, kernel_hash);
        if defer_commit_side_effects && load_entries {
            crate::elab::lean_meta::install_module_entries(
                &mut cx.e, module, &artifact, output.entries_immutable,
                output.cold_entries_immutable, output.cold_entries_exts.take(),
                output.ir_immutable, output.ir_exts.take(), output.ir_decls.take(),
            ).expect("read module entries");
        }
    }
    if let (Some(t), Some(t2_w)) = (timings.as_deref_mut(), t_step2) {
        t.kernel_ns += t2_w.elapsed().as_nanos();
    }
    let t_step3 = timings.is_some().then(std::time::Instant::now);
    let meta = &mut cx.e.m;
    meta.kernel_pending.clear();
    let t2 = crate::instr::count_with_workers();
    cx.e.restore_recursion(&output.recursion);
    crate::record_bin::decode_each(&mut cx.e, |e| &mut e.m.st.names, &records, |e, record| {
        if let crate::record::Record::FunIndInfo { name, fun_name, ref level_mask, ref params } = record {
            e.record_fun_ind_info(name, fun_name, level_mask.clone(), params);
        }
        e.m.install_entry(&record);
    }).expect("checkpoint records");
    let meta = &mut cx.e.m;
    crate::elab::lean_meta::drop_records(module);
    meta.entries_changed();
    let entries: Vec<_> = output.parser.as_array().expect("parser entries").iter()
        .map(|entry| crate::parse::state::entry_of(&mut meta.st.names, entry).expect("parser entry")).collect();
    let has_parser_entries = !entries.is_empty();
    cx.export.add(module.into(), Module { imports: output.imports, entries });
    if !has_parser_entries {
        cx.export.mark_empty_built(module);
    }
    if cx.reference.is_some() && !output.renames.is_empty() {
        cx.renamed.insert(index, output.renames.iter().map(|(stock, ours)| {
            (crate::info::name(&mut meta.st.names, stock), crate::info::name(&mut meta.st.names, ours))
        }).collect());
    }
    cx.artifacts.set(k, final_hash, artifact.header.origin);
    let is_module = output.visibility.get("module").and_then(|v| v.as_bool()).unwrap_or(false);
    let self_d = output.self_digests.unwrap_or_else(|| super::interface::SelfDigests::opaque(final_hash));
    cx.artifacts.set_digests(k, is_module, self_d);
    if let (Some(t), Some(t3_w)) = (timings.as_deref_mut(), t_step3) {
        t.records_ns += t3_w.elapsed().as_nanos();
    }
    if load_entries && !super::recovery::in_lane() {
        if warmup != RestoreWarmup::None {
            let warmed = cx.e.lean_meta_warm_module_keyed_decodes(module);
            if warmed {
                cx.e.m.root_kernels.close();
            }
            crate::elab::lean_meta::warm_restored_module_caches(&mut cx.e, module);
            crate::elab::lean_meta::on_zygote_restore(&cx.e, module, warmed);
        } else if crate::elab::lean_meta::is_precompiled_module(module) {
            crate::elab::lean_meta::warm_restored_module_caches(&mut cx.e, module);
        }
    }
    Some(([delta(t1, t0), delta(t2, t1), delta(crate::instr::count_with_workers(), t2)], repacked_hash))
}

/// Install ONLY the kernel, artifact-manifest, and `meta.env` constant-table state of module `k` in the
/// zygote so downstream `iface_hit` modules can be kernel-repacked (including `find_adopted_const_indices`
/// and stand-in validation) without decoding `Section::Records`, `lean_meta` entries, recursion, or parser
/// state. If a source-built module later needs `k`, [`finish_elaborator_restore`] completes the remaining
/// elaborator-only half using the returned `mapped_mod` without re-importing the kernel or constants.
fn install_repack_only_artifact(
    cx: &mut Cx,
    k: usize,
    module: &str,
    hash: &crate::artifact::Hash,
    prefetched: PrefetchedRepack,
    from_user_cache: bool,
    defer_kernel: bool,
) -> Option<([u64; 3], u32)> {
    debug_assert!(!super::recovery::in_lane(), "repack-only restore is zygote-only");
    let PrefetchedRepack { artifact, verified: verified_manifest, output } = prefetched;
    if verified_manifest {
        if artifact.header != cx.artifacts.header(k, artifact.header.origin) {
            return None;
        }
        if !cx.artifacts.manifest_matches(k, &artifact).unwrap_or_else(|e| panic!("{module}: {e}")) {
            return None;
        }
    }
    if output.visibility["unknown"].as_array().is_some_and(|names| !names.is_empty()) {
        return None;
    }
    let (kernel_offset, kernel_len, kernel_hash) = artifact.place(Section::Kernel).unwrap_or_else(|e| panic!("{module}: {e}"));
    if cx.e.m.ws_kernel_preinstalled.contains(&(k as u32))
        && cx.artifacts.kernel_hash(k) != Some(kernel_hash)
    {
        return None;
    }
    let is_stand_in = artifact.header.origin == crate::artifact::Origin::StandIn;
    let lossy_stand_in = is_stand_in && cx.reference.is_some();
    if is_stand_in && (from_user_cache || verified_manifest) && !validate_stand_in_artifact_visibility(&cx.e.m, module, &artifact, &output.visibility, lossy_stand_in) {
        return None;
    }
    let t0 = crate::instr::count_with_workers();
    super::driver::enter_module_restore(cx, module, false);
    let meta = &mut cx.e.m;
    if lossy_stand_in
        && let Some(modules) = meta.modules.as_mut()
        && let Some(cur) = modules.current
    {
        modules.mark_lossy(cur);
    }
    let index = meta.modules.as_ref().expect("the build's modules").current.expect("the module entered");
    let (const_off, const_len, _) = artifact.place(Section::Constants).unwrap_or_else(|e| panic!("{module}: {e}"));
    let sec = super::const_section::ConstSection::parse(artifact.section_lazy(Section::Constants).unwrap_or_else(|e| panic!("{module}: {e}")))
        .unwrap_or_else(|e| panic!("{module}: parse constants: {e}"));
    let mut name_memo = super::const_section::DecodeMemo::default();
    let mut const_entries = Vec::with_capacity(sec.const_count());
    {
        let empty = FxHashMap::default();
        let mut sink = super::const_section::MutStoreSink { st: &mut meta.st, persist: true, renamed: &empty };
        for i in 0..sec.const_count() {
            let (name_id, lparams) = sec.const_name_and_lparams(i);
            let name = sec.decode_name(name_id, &mut sink, &mut name_memo);
            const_entries.push((i as u32, name, lparams));
        }
    }
    let mapped = crate::env::MappedModule::deferred(artifact.path.clone(), const_off, const_len, artifact.hash);
    let mapped_mod = meta.env.add_mapped_module(mapped);
    let mut forms = FxHashMap::default();
    for (key, form) in [("absent", Exported::Absent), ("axioms", Exported::Axiom)] {
        for n in output.visibility[key].as_array().into_iter().flatten() {
            forms.insert(crate::info::name(&mut meta.st.names, n), form);
        }
    }
    let already_in_dep_kernel = meta.kernel_preinstalled.remove(&(k as u32));
    let already_in_ws_kernel = meta.ws_kernel_preinstalled.remove(&(k as u32));
    let prev_partial_axioms = cx.artifacts.partial_axioms().len();
    let restored_unexposed = if already_in_dep_kernel {
        Default::default()
    } else {
        cx.artifacts.record_partial_axioms_json(k, &mut meta.st.names, &output.partial_axioms);
        let defs = const_entries.iter().filter_map(|&(idx, name, _)| {
            (forms.get(&name) == Some(&Exported::Axiom) && sec.is_non_partial_def(idx as usize))
                .then(|| crate::kernel::worker::wire_name(&meta.st.names, name))
        }).collect();
        cx.artifacts.record_unexposed_defs_list(k, defs)
    };
    for (const_idx, name, lparams) in const_entries {
        let form = forms.get(&name).copied().unwrap_or(Exported::AsIs);
        if meta.env.index_of(name).is_some() {
            meta.ensure_restore_visibility();
        }
        if is_stand_in {
            let loaded_hit = meta.env.index_of(name).is_some() && {
                meta.ensure_restore_visibility();
                let loaded = meta.loaded.as_ref().expect("loaded");
                let visible = meta.visible.as_ref().expect("visible");
                meta.loaded_copy_in(index, loaded, visible, name).is_some()
            };
            if loaded_hit {
                let c = meta.env.decode_mapped_const(mapped_mod, const_idx, &meta.st);
                meta.adopt_stand_in_const(&c, form, true)
                    .unwrap_or_else(|e| panic!("{module}: pre-validated stand-in adoption failed for {}: {e}", meta.st.names.display(name)));
                continue;
            }
            meta.add_lazy_const(name, (mapped_mod, const_idx), lparams, form);
        } else if meta.loaded_copy(name).is_some() {
            let c = meta.env.decode_mapped_const(mapped_mod, const_idx, &meta.st);
            if meta.adopt_const(&c, form) {
                continue;
            }
            meta.add_const(c, form);
        } else {
            meta.add_lazy_const(name, (mapped_mod, const_idx), lparams, form);
        }
    }
    let t1 = crate::instr::count_with_workers();
    if already_in_dep_kernel {
        assert_eq!(cx.artifacts.kernel_hash(k), Some(kernel_hash), "{module}: preinstalled kernel section hash mismatch");
    } else if already_in_ws_kernel {
        assert_eq!(cx.artifacts.kernel_hash(k), Some(kernel_hash), "{module}: preinstalled workspace kernel section hash mismatch");
        if !restored_unexposed.is_empty() {
            let mapped_k = meta.root_kernels.sources.image_index(k as u32);
            if let Some(res) = meta.with_live_kernel(|kernel| kernel.register_unexposed_defs(&[(mapped_k, restored_unexposed.clone())])) {
                res.unwrap_or_else(|e| panic!("{module}: registering preinstalled ws unexposed defs: {e}"));
            }
        }
        if meta.root_kernels.sources.partial_axioms.len() == prev_partial_axioms {
            meta.root_kernels.sources.partial_axioms.extend_from_slice(&cx.artifacts.partial_axioms()[prev_partial_axioms..]);
        } else {
            meta.root_kernels.sources.partial_axioms = cx.artifacts.partial_axioms().to_vec();
        }
    } else {
        let at = crate::kernel::worker::SectionAt { path: artifact.path.clone(), offset: kernel_offset as u64, len: kernel_len as u64, hash: kernel_hash };
        let modules = meta.modules.as_ref().expect("the build's modules");
        let native = cx.artifacts.native(k, modules);
        if defer_kernel {
            meta.kernel_deferred.push_back((native.index, at.clone(), from_user_cache));
        } else {
            let mapped = meta.root_kernels.sources.image_module(native.clone());
            let import_res = meta.with_live_kernel(|kernel| {
                if from_user_cache {
                    kernel.import_cached_section_async(mapped.clone(), at.clone())
                } else {
                    kernel.import_section_async(mapped.clone(), at.clone())
                }
            }).expect("checkpoint imports use the kernel");
            if let Err(err) = import_res {
                panic!("{module}: installing its kernel section: {err}");
            }
            cx.e.m.kernel_replayed.push((native.index, at.clone(), from_user_cache));
        }
        cx.e.m.root_kernels.sources.imported.push((crate::kernel::worker::NativeModule { partial_axioms: Vec::new(), ..native }, at, from_user_cache));
        if cx.e.m.root_kernels.sources.partial_axioms.len() == prev_partial_axioms {
            cx.e.m.root_kernels.sources.partial_axioms.extend_from_slice(&cx.artifacts.partial_axioms()[prev_partial_axioms..]);
        } else {
            cx.e.m.root_kernels.sources.partial_axioms = cx.artifacts.partial_axioms().to_vec();
        }
        cx.artifacts.set_kernel(k, kernel_hash);
    }
    cx.e.m.root_kernels.sources.unexposed_defs = cx.artifacts.unexposed_defs().clone();
    cx.e.m.kernel_pending.clear();
    cx.artifacts.set(k, *hash, artifact.header.origin);
    let is_module = output.visibility.get("module").and_then(|v| v.as_bool()).unwrap_or(false);
    let self_d = output.self_digests.unwrap_or_else(|| super::interface::SelfDigests::opaque(*hash));
    cx.artifacts.set_digests(k, is_module, self_d);
    cx.e.reset();
    let t2 = crate::instr::count_with_workers();
    Some(([delta(t1, t0), delta(t2, t1), 0], mapped_mod))
}

/// Complete the elaborator-only half of a module previously installed via [`install_repack_only_artifact`]
/// (e.g. if a downstream repack fell back to source elaboration). Skips artifact verification, `meta.env`
/// constants, `cx.artifacts`, and kernel section import, which are already installed.
fn finish_elaborator_restore(
    cx: &mut Cx,
    module: &str,
    mapped_mod: u32,
    prefetched: PrefetchedArtifact,
    warm_zygote: bool,
) -> [u64; 3] {
    debug_assert!(!super::recovery::in_lane(), "upgrade restore is zygote-only");
    let PrefetchedArtifact { artifact, verified: _, mut output, records } = prefetched;
    let t0 = crate::instr::count_with_workers();
    super::driver::enter_module_restore(cx, module, false);
    crate::elab::lean_meta::install_module_entries(
        &mut cx.e, module, &artifact, output.entries_immutable,
        output.cold_entries_immutable, output.cold_entries_exts.take(),
        output.ir_immutable, output.ir_exts.take(), output.ir_decls.take(),
    ).expect("read module entries");
    let meta = &mut cx.e.m;
    let index = meta.modules.as_ref().expect("the build's modules").current.expect("the module entered");
    let sec = super::const_section::ConstSection::parse(artifact.section_lazy(Section::Constants).unwrap_or_else(|e| panic!("{module}: {e}")))
        .unwrap_or_else(|e| panic!("{module}: parse constants: {e}"));
    if sec.wf_count() > 0 || sec.structural_count() > 0 {
        let mut name_memo = super::const_section::DecodeMemo::default();
        let mut wf_names = Vec::with_capacity(sec.wf_count());
        let mut structural_names = Vec::with_capacity(sec.structural_count());
        {
            let empty = FxHashMap::default();
            let mut sink = super::const_section::MutStoreSink { st: &mut meta.st, persist: true, renamed: &empty };
            for i in 0..sec.wf_count() {
                let name = sec.decode_name(sec.wf_name_id(i), &mut sink, &mut name_memo);
                wf_names.push((i as u32, name));
            }
            for i in 0..sec.structural_count() {
                let name = sec.decode_name(sec.structural_name_id(i), &mut sink, &mut name_memo);
                structural_names.push((i as u32, name));
            }
        }
        for (wf_idx, name) in wf_names {
            meta.env.push_lazy_wf(name, mapped_mod, wf_idx, index);
        }
        for (struct_idx, name) in structural_names {
            meta.env.push_lazy_structural(name, mapped_mod, struct_idx, index);
        }
    }
    let t1 = crate::instr::count_with_workers();
    meta.kernel_pending.clear();
    cx.e.restore_recursion(&output.recursion);
    crate::record_bin::decode_each(&mut cx.e, |e| &mut e.m.st.names, &records, |e, record| {
        if let crate::record::Record::FunIndInfo { name, fun_name, ref level_mask, ref params } = record {
            e.record_fun_ind_info(name, fun_name, level_mask.clone(), params);
        }
        e.m.install_entry(&record);
    }).expect("checkpoint records");
    let meta = &mut cx.e.m;
    crate::elab::lean_meta::drop_records(module);
    meta.entries_changed();
    let entries: Vec<_> = output.parser.as_array().expect("parser entries").iter()
        .map(|entry| crate::parse::state::entry_of(&mut meta.st.names, entry).expect("parser entry")).collect();
    let has_parser_entries = !entries.is_empty();
    cx.export.add(module.into(), Module { imports: output.imports, entries });
    if !has_parser_entries {
        cx.export.mark_empty_built(module);
    }
    if cx.reference.is_some() && !output.renames.is_empty() {
        cx.renamed.insert(index, output.renames.iter().map(|(stock, ours)| {
            (crate::info::name(&mut meta.st.names, stock), crate::info::name(&mut meta.st.names, ours))
        }).collect());
    }
    if warm_zygote {
        let warmed = cx.e.lean_meta_warm_module_keyed_decodes(module);
        if warmed {
            cx.e.m.root_kernels.close();
        }
        crate::elab::lean_meta::warm_restored_module_caches(&mut cx.e, module);
        crate::elab::lean_meta::on_zygote_restore(&cx.e, module, warmed);
    } else if crate::elab::lean_meta::is_precompiled_module(module) {
        crate::elab::lean_meta::warm_restored_module_caches(&mut cx.e, module);
    }
    [delta(t1, t0), 0, delta(crate::instr::count_with_workers(), t1)]
}

impl Stripe {
    /// Install published module `k` from its checkpoint `row` into `held`, restoring it from its artifact when it is built
    /// or stood in and `held` has every module of the build it imports.
    pub(super) fn install(&self, cx: &mut Cx, layout: &Layout, k: usize, row: &Value, held: &mut Held) -> Install {
        self.install_checked(cx, layout, k, row, held, Verify::Alloc, None, false, true, false).0
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn install_checked(&self, cx: &mut Cx, layout: &Layout, k: usize, row: &Value, held: &mut Held, verify: Verify<'_>, cache_store: Option<&Path>, defer_kernel: bool, warm_zygote: bool, allow_repack: bool) -> (Install, Option<crate::artifact::Hash>) {
        let m = &layout.names[k];
        assert_eq!(row["module"], m.as_str(), "checkpoint at build index {k}");
        let imports = || layout.imports[k].iter().map(|&(j, _)| j).filter(|&j| j >= layout.deps);
        if row.get("artifact").is_none() || !imports().all(|j| held.present[j]) { return (Install::Left, None); }
        let Some(repacked) = self.restore_with_repack(cx, k, m, row, verify, cache_store, defer_kernel, warm_zygote, allow_repack) else { return (Install::Stale, None); };
        (Self::finish_install(cx, layout, k, m, row, held), repacked)
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn install_prefetched(&self, cx: &mut Cx, layout: &Layout, k: usize, row: &Value, hash: &crate::artifact::Hash, prefetched: PrefetchedArtifact, held: &mut Held, from_user_cache: bool, defer_kernel: bool, warm_zygote: bool, allow_repack: bool) -> (Install, Option<crate::artifact::Hash>) {
        let m = &layout.names[k];
        assert_eq!(row["module"], m.as_str(), "checkpoint at build index {k}");
        let imports = || layout.imports[k].iter().map(|&(j, _)| j).filter(|&j| j >= layout.deps);
        if !imports().all(|j| held.present[j]) { return (Install::Left, None); }
        let warmup = RestoreWarmup::for_install(warm_zygote, from_user_cache, row);
        let Some(repacked) = self.restore_prefetched(cx, k, m, hash, prefetched, from_user_cache, defer_kernel, warmup, allow_repack) else { return (Install::Stale, None); };
        (Self::finish_install(cx, layout, k, m, row, held), repacked)
    }

    pub(super) fn install_repack_only(&self, cx: &mut Cx, layout: &Layout, k: usize, row: &Value, hash: &crate::artifact::Hash, prefetched: PrefetchedRepack, from_user_cache: bool, defer_kernel: bool) -> Option<u32> {
        let m = &layout.names[k];
        assert_eq!(row["module"], m.as_str(), "checkpoint at build index {k}");
        let ([ingest, kernel, rest], mapped_mod) = install_repack_only_artifact(cx, k, m, hash, prefetched, from_user_cache, defer_kernel)?;
        let [n, i, kn, r] = self.restores.get();
        self.restores.set([n + 1, i + ingest, kn + kernel, r + rest]);
        Some(mapped_mod)
    }

    pub(super) fn upgrade_repack_settled(&self, cx: &mut Cx, layout: &Layout, k: usize, row: &Value, mapped_mod: u32, prefetched: PrefetchedArtifact, held: &mut Held, warm_zygote: bool) -> Install {
        let m = &layout.names[k];
        assert_eq!(row["module"], m.as_str(), "checkpoint at build index {k}");
        let imports = || layout.imports[k].iter().map(|&(j, _)| j).filter(|&j| j >= layout.deps);
        if !imports().all(|j| held.present[j]) { return Install::Left; }
        let [ingest, kernel, rest] = finish_elaborator_restore(cx, m, mapped_mod, prefetched, warm_zygote);
        let [n, i, kn, r] = self.restores.get();
        self.restores.set([n, i + ingest, kn + kernel, r + rest]);
        Self::finish_install(cx, layout, k, m, row, held)
    }

    fn finish_install(cx: &mut Cx, layout: &Layout, k: usize, m: &str, row: &Value, held: &mut Held) -> Install {
        held.present[k] = true;
        held.on_stand_ins[k] = layout.imports[k].iter().any(|&(j, _)| held.on_stand_ins[j]) || row["onStandIns"] == true || row["standIn"] == true
            || row["olean"] == true;
        held.stand_in[k] = row["standIn"] == true || row["olean"] == true;
        if let Some(reference) = &mut cx.reference { reference.drop_module(m, layout.stock[k]); }
        cx.e.reset();
        Install::Installed
    }

    /// Withdraw module `k`'s checkpoint, which is not this build's, and release its claim, so that any lane builds and
    /// publishes it again: the lane that claimed it takes back its claims only when forked again, and other lanes would
    /// wait for it meanwhile.
    fn unpublish(&self, k: usize) {
        fs::remove_dir_all(self.dir.join(k.to_string())).expect("withdraw a stale checkpoint");
        match fs::remove_file(self.dir.join(format!("claim-{k}"))) {
            Err(e) if e.kind() != std::io::ErrorKind::NotFound => panic!("release module {k}'s claim: {e}"),
            _ => {}
        }
    }

    pub(super) fn report_restores(&self) {
        let [n, ingest, kernel, rest] = self.restores.get();
        let [ingest, kernel, rest] = [ingest, kernel, rest].map(|x| x as f64 / 1e9);
        eprintln!("restored {n} modules: ingest {ingest:.3} G, kernel {kernel:.3} G, metadata {rest:.3} G instructions");
    }

    /// Publish module `k`'s status row, which names its artifact when it is built.
    pub(super) fn publish(&self, k: usize, row: &Value) { publish(&self.dir, k, row) }

    /// Atomically replace an already-published module `k`'s status row (e.g., after kernel-only repack updates its
    /// artifact hash and clears `ifaceHit`).
    pub(super) fn replace_published(&self, k: usize, row: &Value) {
        let dir = self.dir.join(k.to_string());
        if !dir.is_dir() {
            publish(&self.dir, k, row);
            return;
        }
        let tmp = dir.join(format!(".status.{}.tmp", std::process::id()));
        output::write(&tmp, format!("{row}\n"));
        fs::rename(&tmp, dir.join("status.json")).required("replace", || dir.join("status.json"));
    }

    pub(super) fn index(&self) -> usize { self.index }
}

/// What [`Stripe::install`] made of a published module.
#[derive(PartialEq)]
pub(super) enum Install {
    Installed,
    /// Not installed: it has no artifact (it failed), or an import of the build is not held; its importers build it again.
    Left,
    /// Its artifact is not the one this build makes of it (its header or manifest is another build's): its checkpoint is
    /// a stale one, left by a build of other inputs.
    Stale,
}

/// The modules of a build a process holds, by build index: whether each is in its environment (ours or its stand-in), and
/// whether its import closure holds a stand-in.
pub(super) struct Held {
    pub(super) present: Vec<bool>,
    pub(super) on_stand_ins: Vec<bool>,
    /// Whether the module is itself a stand-in: of a stock reference's export or converted from stock's `.olean`.
    pub(super) stand_in: Vec<bool>,
}

impl Held {
    pub(super) fn new(n: usize) -> Self { Held { present: vec![false; n], on_stand_ins: vec![false; n], stand_in: vec![false; n] } }
}

/// The lanes' parent, between the processes it forks for the lanes' modules: it installs each published module that a
/// module still unpublished imports, once, so that the processes forked after inherit it, and claims for each process
/// it forks the ready module of highest priority among those whose imports it installed.
/// What the zygote takes modules from the user's cache with: the cache, the key and artifacts of the set the build is
/// over, the plan's Lake settings by module, and whether it takes only leap's own builds (`--no-olean`:
/// [`super::user_cache::leap_built`]).
pub(super) struct CacheInputs<'a> {
    pub(super) cache: &'a super::user_cache::UserCache,
    pub(super) base: crate::artifact::Hash,
    pub(super) set_hashes: &'a [crate::artifact::Hash],
    pub(super) set_digests: &'a [super::interface::ModuleDigests],
    pub(super) settings: &'a super::driver::Settings,
    pub(super) native_keys: &'a std::collections::HashMap<String, String>,
    pub(super) leap_only: bool,
    pub(super) preferred_stand_ins: &'a rustc_hash::FxHashMap<String, crate::artifact::Hash>,
}

pub(super) struct Zygote<'a> {
    cx: &'a mut Cx,
    layout: &'a Layout,
    stripe: Stripe,
    lane: Lane,
    held: &'a mut Held,
    /// The published modules it installed or found it cannot install, which a lane then builds again. A published
    /// module whose imports are all held but whose artifact is another build's is withdrawn instead (unpublished, not
    /// settled), so that one lane builds it again for all; one with an import still unsettled waits for it.
    settled: Vec<bool>,
    /// Its restores, units of the build's trace (`zygote.jsonl` of the lanes' root).
    trace: Option<fs::File>,
    /// The kernel workers it forked.
    kernels: usize,
    /// The lanes' root, where its kernel images are written ([`Zygote::restage_kernel`]), and how many it wrote.
    root: std::path::PathBuf,
    restages: usize,
    /// Restaged flat simp files written by [`Zygote::restage_simp`] and the last file written (unlinked on next restage).
    simp_restages: usize,
    last_simp_file: Option<std::path::PathBuf>,
    /// Restaged flat instance-trie files written by [`Zygote::restage_inst`] and the last file written.
    inst_restages: usize,
    last_inst_file: Option<std::path::PathBuf>,
    installed_count: usize,
    /// The modules whose processes' learned functions it took.
    learned: rustc_hash::FxHashSet<String>,
    /// Facts already absorbed from the lanes, persisted for subsequent language server sessions.
    persisted_learned: lean_rt::learned::LearnedSet,
    constant_demand: crate::env::ConstantDemand,
    /// Reported names since the last `release_ir_pages` sweep in `absorb_learned`.
    learned_since_ir_release: usize,
    /// The modules whose processes' parser reports it read.
    parser_reports: rustc_hash::FxHashSet<String>,
    /// The module each lane's process builds, the modules whose processes ended since [`Zygote::absorb`] took what
    /// they learned, and whether it took the whole learned directory yet.
    lane_modules: Vec<Vec<usize>>,
    olean_sizes: Vec<u64>,
    ended: Vec<usize>,
    absorbed_directory: bool,
    /// The modules the user's cache lacks, counted, and the lane's changes and that count at the last install.
    uncached_count: usize,
    install_stamp: (u64, usize),
    /// The user's cache, which a plan's build takes modules from ([`Zygote::publish_cached`]), the modules it looked up
    /// there and the cache lacks, and the published modules' artifacts it read from their checkpoints.
    cache: Option<CacheInputs<'a>>,
    uncached: Vec<bool>,
    /// The selected modules the user's cache has no entry of under any key (`UserCache::has_module`): built whatever
    /// their imports' artifacts, so their imports are installed as they publish, not once the module is ready.
    unrecorded: Vec<bool>,
    /// The module keys of the selected modules, for the cache's lookups.
    module_keys: Vec<Option<crate::artifact::Hash>>,
    /// Canonicalized workspace root reused across cache lookups without repeating `canonicalize`.
    canon_ws: std::path::PathBuf,
    /// Cached `(norm_src, real_src)` pairs per module index, avoiding repeated `canonicalize` syscalls.
    source_paths: Vec<Option<(std::path::PathBuf, std::path::PathBuf)>>,
    published: Vec<Option<Option<crate::artifact::Hash>>>,
    /// Live progress stream (`progress.jsonl` in the build's output directory), written as modules publish.
    progress: fs::File,
    reported: Vec<bool>,
    /// Modules whose checkpoint came from outside this run's lanes (pre-existing checkpoint or user cache) and must be verified.
    needs_verify: Vec<bool>,
    /// Modules published from `UserCache` in this run (imported from `cache.store()` via `import_cached_section`).
    cached_from_user: Vec<bool>,
    /// Cached status rows published in this process, avoiding disk round-trips in `Zygote::install`.
    published_rows: Vec<Option<Value>>,
    /// Whether `info` has received installs since the last `prepare_for_fork`.
    info_dirty: bool,
    /// In-flight asynchronous kernel image write (`StartWriteImage` running on a worker thread).
    pending_kernel_restage: Option<PendingKernelRestage>,
    /// In-flight asynchronous workspace-prefix dependency kernel image write (`ws-snapshots/`).
    pending_dep_write: Option<super::driver::DetachedDepKernelWrite>,
    /// In-flight asynchronous `simp-restage` helper child.
    pending_simp_restage: Option<PendingFileRestage>,
    /// In-flight asynchronous `inst-restage` helper child.
    pending_inst_restage: Option<PendingFileRestage>,
    /// Target for publishing the exact `0..dep_end` dependency kernel image once all dependencies publish.
    dep_kernel_cache: Option<DepKernelCache>,
    /// Whether the `0..dep_end` dependency boundary has already been captured (or permanently skipped).
    dep_kernel_boundary_done: bool,
    /// Pre-existing checkpoint kernel digests deferred until `init_kernel_image` loads the initial image.
    deferred_preexisting: Vec<(u32, crate::artifact::Hash)>,
    /// Pending capture of the cached workspace-prefix kernel image once all prefix modules are settled.
    ws_kernel_capture: Option<WsKernelCapture>,
    /// Recovery metadata to fall back to the dependency kernel image if a preinstalled workspace module fails verification.
    ws_kernel_fallback: Option<WsKernelFallback>,
    /// On-demand built dependency kernel image lease if a preselected workspace kernel image fell back.
    fallback_dep_lease: Option<super::driver::DependencyImage>,
    /// Precomputed `UserCache` wave lookups from pre-layout workspace kernel selection, consumed once by `publish_cached`.
    precomputed_hits: Option<Vec<Option<Option<PrecomputedHit>>>>,
    /// Per-module interface digests of published modules (in build order).
    module_digests: Vec<Option<super::interface::ModuleDigests>>,
    /// Published modules taken from `UserCache` via an interface-key hit (may need kernel-only repack on install).
    iface_hit: Vec<bool>,
    /// The interface key used to fetch each `iface_hit` module (for publishing its repacked exact-key entry).
    iface_keys: Vec<Option<crate::artifact::Hash>>,
    /// Modules settled for kernel repacking only (verified, `meta.env` constants + `cx.artifacts` + kernel
    /// imported, while elaborator-only state is deferred unless a source-built module later needs them).
    repack_settled: Vec<Option<RepackSettled>>,
    /// When set (`LEAP_EXACT_SET=1`, used by LSP dependency builds), every selected target requires exact manifests.
    exact_all: bool,
    /// Per-module downward-closed mask of modules that must end the build with exact (non-`ifaceHit`) manifests
    /// (all selected targets under `LEAP_EXACT_SET=1`, or executable target closures under `LEAP_EXACT_TARGETS`).
    exact_required: Vec<bool>,
    /// Per-module kernel-equivalent baseline artifact substitutes (`V_0` for exact-hit `V_1`) used only for
    /// restoring into the zygote/kernel when all downstream unpublished modules are `module` files without
    /// `import all`, keeping `status.jsonl` at `V_1`.
    baseline_overrides: Vec<Option<crate::artifact::Hash>>,
    /// `iface_hit` modules whose `.oleap` manifests match `baseline_overrides` end-to-end (eligible for
    /// `ws_kernel_image` reuse without kernel-only repacking).
    baseline_consistent: Vec<bool>,
    /// In-flight non-blocking kernel-repack sessions running in parallel inside `kernel-worker`.
    in_flight_repacks: rustc_hash::FxHashMap<usize, InFlightRepack>,
    /// Number of currently running source/olean lane processes (for sizing repack concurrency and thread count).
    active_lanes: usize,
    /// `kernel_replayed.len()` at the last `publish_frozen` triggered for a repack wave.
    last_frozen_replayed: usize,
    /// Cumulative parallel repack stats: `(count, sum_ms, max_ms, dispatch_ms)`.
    repack_stats: (usize, u64, u64, u64),
    /// Multi-lane zygote warm-up deferred (`Some(defer_dep_parsers)`) while at most one unpublished module is
    /// ready to elaborate (avoiding upfront parser/extension/image-cache warming when early-cutoff eliminates
    /// downstream work).
    deferred_multi_lane_warm: Option<bool>,
    /// Cached transitive stand-in provenance (`olean`/`standIn`/`onStandIns`) for published modules.
    published_on_stand_ins: Vec<Option<bool>>,
}

#[derive(Clone)]
struct RepackSettled {
    store: PathBuf,
    hash: crate::artifact::Hash,
    mapped_mod: u32,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum BatchMode {
    Full,
    UpgradeElab,
    RepackOnly,
}

struct BatchItem {
    k: usize,
    mode: BatchMode,
    row: Value,
    hash: Option<crate::artifact::Hash>,
    store: PathBuf,
    from_user_cache: bool,
    needs_verify: bool,
}

struct InFlightRepack {
    old_hash: crate::artifact::Hash,
    row: Value,
    prefetched: PrefetchedForRepack,
    warm_zygote: bool,
    started_at: std::time::Instant,
    session: crate::kernel::worker::RepackSession,
}

struct PendingRepack {
    k: usize,
    old_hash: crate::artifact::Hash,
    row: Value,
    prefetched: PrefetchedForRepack,
    warm_zygote: bool,
}

pub(super) struct DepKernelCache {
    pub(super) base_hashes: Vec<crate::artifact::Hash>,
    pub(super) toolchain_len: usize,
    pub(super) cache_source: std::path::PathBuf,
    pub(super) dep_end: usize,
}

pub(super) const WS_MANIFEST_FILE: &str = "ws-manifest.bin";
pub(super) const WS_MANIFEST_VERSION: u32 = 3;

#[derive(Clone, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub(super) struct WsKernelManifestEntry {
    pub(super) index: u32,
    pub(super) name: String,
    pub(super) artifact: crate::artifact::Hash,
    pub(super) kernel_hash: crate::artifact::Hash,
}

#[derive(Clone, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub(super) struct WsKernelManifest {
    pub(super) version: u32,
    pub(super) dep_count: usize,
    pub(super) dep_sections_hash: crate::artifact::Hash,
    /// The base's identity: its modules' artifact hashes in order ([`super::deps::DependencySet::key_of`]), which bind
    /// what its kernel sections alone do not (module data, import flags, partial axioms).
    pub(super) base_artifacts: crate::artifact::Hash,
    pub(super) modules: Vec<WsKernelManifestEntry>,
}

pub(super) struct PreselectedWsKernel {
    pub(super) cache_key: String,
    pub(super) dir: PathBuf,
    pub(super) lease_file: fs::File,
    pub(super) sections: Vec<(u32, crate::artifact::Hash)>,
    pub(super) manifest: WsKernelManifest,
}

impl PreselectedWsKernel {
    pub(super) fn manifest_entries(&self) -> Vec<(u32, String)> {
        self.manifest.modules.iter().map(|e| (e.index, e.name.clone())).collect()
    }
}

pub(super) struct PrecomputedHit {
    pub(super) entry: super::user_cache::Entry,
    pub(super) from_iface: bool,
    pub(super) iface_key: Option<crate::artifact::Hash>,
    pub(super) digests: super::interface::ModuleDigests,
}

pub(super) struct PrecomputedUserCache {
    pub(super) module_keys: Vec<Option<crate::artifact::Hash>>,
    pub(super) unrecorded: Vec<bool>,
    pub(super) hits: Vec<Option<Option<PrecomputedHit>>>,
    pub(super) baseline_overrides: Vec<Option<crate::artifact::Hash>>,
    pub(super) baseline_consistent: Vec<bool>,
    pub(super) canon_ws: std::path::PathBuf,
    pub(super) source_paths: Vec<Option<(std::path::PathBuf, std::path::PathBuf)>>,
}

impl PrecomputedUserCache {
    pub(super) fn remap(&mut self, old_to_new: &[Option<usize>], new_len: usize) {
        let mut module_keys = vec![None; new_len];
        let mut unrecorded = vec![false; new_len];
        let mut hits: Vec<Option<Option<PrecomputedHit>>> = (0..new_len).map(|_| None).collect();
        let mut baseline_overrides = vec![None; new_len];
        let mut baseline_consistent = vec![false; new_len];
        let mut source_paths: Vec<Option<(std::path::PathBuf, std::path::PathBuf)>> = vec![None; new_len];
        for (old_k, &new_k) in old_to_new.iter().enumerate() {
            let Some(new_k) = new_k else { continue };
            module_keys[new_k] = self.module_keys[old_k];
            unrecorded[new_k] = self.unrecorded[old_k];
            hits[new_k] = self.hits[old_k].take();
            baseline_overrides[new_k] = self.baseline_overrides[old_k];
            baseline_consistent[new_k] = self.baseline_consistent[old_k];
            source_paths[new_k] = self.source_paths[old_k].take();
        }
        self.module_keys = module_keys;
        self.unrecorded = unrecorded;
        self.hits = hits;
        self.baseline_overrides = baseline_overrides;
        self.baseline_consistent = baseline_consistent;
        self.source_paths = source_paths;
    }
}

struct WsKernelCapture {
    cache_source: std::path::PathBuf,
    /// Selected workspace indices (all >= `layout.dep_end`) whose settlement triggers image capture.
    target_indices: Vec<usize>,
    /// Membership set of `target_indices` for O(1) defer checks during `Zygote::install`.
    target_set: rustc_hash::FxHashSet<usize>,
    /// Preexisting manifest entries from a loaded workspace kernel image (preserving unselected placeholder metadata
    /// if a partial-prefix hit later triggers a larger capture).
    base_entries: Vec<WsKernelManifestEntry>,
    /// True when the build already loaded an existing workspace kernel image (only recapture on large deltas).
    from_ws_image: bool,
    /// True when `target_indices` are already-cached prefix hits (never publish a captured image containing
    /// non-target modules outside `base_entries`).
    cached_prefix_only: bool,
    /// While true, hold off installing non-target modules (e.g. newly edited modules finishing in parallel lanes)
    /// until `target_indices` settle so the captured workspace kernel image never embeds an edited module.
    defer_non_targets: bool,
    started: bool,
}

impl WsKernelCapture {
    /// A cold workspace capture covers the imported modules, leaving only the last
    /// leaves to build. Keep compacting while a substantial batch could still use it.
    fn near_final_capture(&self, remaining: usize) -> bool {
        !self.started && !self.cached_prefix_only && self.target_indices.len() >= 256
            && remaining < MIN_WS_KERNEL_IMAGE_MODULES
    }

    fn new(
        cache_source: std::path::PathBuf,
        target_indices: Vec<usize>,
        base_entries: Vec<WsKernelManifestEntry>,
        from_ws_image: bool,
        cached_prefix_only: bool,
    ) -> Self {
        let target_set = target_indices.iter().copied().collect();
        Self {
            cache_source,
            target_indices,
            target_set,
            base_entries,
            from_ws_image,
            cached_prefix_only,
            defer_non_targets: cached_prefix_only,
            started: false,
        }
    }
}

/// Dependency kernel image backing a preselected workspace kernel image (either already leased on disk, or built
/// on demand only if the workspace kernel image fails to load or fails mid-install verification).
pub(super) enum WsFallbackDep {
    Ready {
        path: std::path::PathBuf,
        sections: Vec<(u32, crate::artifact::Hash)>,
    },
    BuildOnDemand {
        source: std::path::PathBuf,
        key: String,
        placed: Vec<crate::kernel::worker::SectionAt>,
        expected_sections: Vec<(u32, crate::artifact::Hash)>,
        manifest_meta: Option<super::driver::DepManifestMeta>,
        dep_partial_axioms_len: usize,
    },
}

impl WsFallbackDep {
    fn expected_sections(&self) -> &[(u32, crate::artifact::Hash)] {
        match self {
            Self::Ready { sections, .. } => sections,
            Self::BuildOnDemand { expected_sections, .. } => expected_sections,
        }
    }
}

struct WsKernelFallback {
    dep: WsFallbackDep,
    prefix_order: Vec<(usize, crate::artifact::Hash, bool)>,
}

enum KernelCacheTarget {
    Dep {
        cache_source: std::path::PathBuf,
        cache_key: String,
        manifest: Option<WsKernelManifest>,
    },
    Workspace {
        cache_source: std::path::PathBuf,
        cache_key: String,
        dep_end: usize,
        prefix_artifacts: Vec<(usize, crate::artifact::Hash)>,
        manifest: WsKernelManifest,
    },
}

struct PendingKernelRestage {
    number: usize,
    worker_pid: u32,
    image: std::path::PathBuf,
    replayed_bytes: u64,
    snapshot_sections: Vec<(u32, crate::artifact::Hash)>,
    snapshot_replayed_len: usize,
    start: (u64, u64),
    cache_target: Option<KernelCacheTarget>,
    swap_worker: bool,
    ws_staging: Option<super::cache::WsKernelStaging>,
}

pub(super) fn staged_tmp_path(dest: &Path, worker_pid: u32) -> PathBuf {
    let mut s = dest.as_os_str().to_os_string();
    s.push(format!(".{worker_pid}.tmp"));
    PathBuf::from(s)
}

impl PendingKernelRestage {
    fn progress(&self) -> super::driver::ImageWrite<'_> {
        super::driver::ImageWrite { image: &self.image, worker_pid: self.worker_pid }
    }

    fn cleanup(&self) {
        let _ = fs::remove_file(staged_tmp_path(&self.image, self.worker_pid));
        let _ = fs::remove_file(self.image.with_extension("err"));
        let _ = fs::remove_file(&self.image);
    }
}

/// Keep the staging directory and its lease alive until the writer finishes or the kernel exits.
pub(super) struct DetachedKernelRestage(PendingKernelRestage);

impl DetachedKernelRestage {
    pub(super) fn finish_workspace(
        self,
        kernel: &mut Option<crate::kernel::worker::BuildKernel>,
        artifacts: &super::artifacts::Artifacts,
        out: &Path,
    ) -> Option<Self> {
        let pending = &self.0;
        // A temporary write or a stalled dependency write only needs cleanup after shutdown.
        let Some(KernelCacheTarget::Workspace { cache_source, cache_key, dep_end, prefix_artifacts, manifest }) = &pending.cache_target else {
            return Some(self);
        };
        if !pending.progress().wait(kernel, out) {
            return Some(self);
        }
        let err_path = pending.image.with_extension("err");
        if pending.image.exists() {
            if !output::skip_cache_writes()
                && validate_ws_sections_for_capture(&pending.snapshot_sections, *dep_end, prefix_artifacts, manifest, artifacts)
            {
                if let Err(e) = publish_ws_kernel_image_file(cache_source, cache_key, &pending.image, &pending.snapshot_sections, manifest) {
                    output::cache_failure(&super::cache::ws_kernel_root(cache_source).join(cache_key), e);
                }
            }
        } else if err_path.exists() {
            let msg = fs::read_to_string(&err_path).unwrap_or_else(|_| "unknown error".into());
            output::cache_failure(&pending.image, msg);
        }
        None
    }
}

impl Drop for DetachedKernelRestage {
    fn drop(&mut self) {
        self.0.cleanup();
    }
}

struct PendingFileRestage {
    number: usize,
    path: std::path::PathBuf,
    flushed: usize,
    pid: libc::pid_t,
    pidfd: std::os::fd::OwnedFd,
    start: (u64, u64),
}

impl Drop for Zygote<'_> {
    fn drop(&mut self) {
        self.stop_file_restages();
        if let Some(k) = self.pending_kernel_restage.take() {
            k.cleanup();
        }
    }
}

impl<'a> Zygote<'a> {
    /// Append the structure census of the zygote's state to `path`, after `installs` installs.
    pub(super) fn census(&self, path: &std::path::Path, installs: usize) {
        super::census::append(path, &self.cx.e.m, &self.cx.ps, "zygote", &installs.to_string());
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn new(cx: &'a mut Cx, layout: &'a Layout, selected: &[bool], lanes: &super::recovery::Lanes,
                      held: &'a mut Held, cache: Option<CacheInputs<'a>>, dep_kernel_cache: Option<DepKernelCache>,
                      defer_kernel_init: bool, precomputed: Option<PrecomputedUserCache>) -> Self {
        let stripe = Stripe::lane(lanes.checkpoints.clone(), 0, lanes.count);
        withdraw_stale(&stripe, cx, layout, selected);
        let (_, lane) = stripe.plan(layout, selected, &held.present);
        let trace = crate::instr::enabled().then(|| fs::File::create(lanes.root.join("zygote.jsonl")).required("open", || lanes.root.join("zygote.jsonl")));
        let progress = fs::File::options().create(true).write(true).append(true)
            .open(cx.out.join("progress.jsonl")).required("open", || cx.out.join("progress.jsonl"));
        let n = layout.names.len();
        let needs_verify: Vec<bool> = (0..n).map(|k| lane.is_published(k)).collect();
        // Register kernel section digests of checkpoints already present on disk before any lane forks.
        let mut preexisting = Vec::new();
        let art_store = stripe.artifacts();
        for k in layout.deps..n {
            if !lane.is_published(k) { continue; }
            if let Some(row) = stripe.load(k, false)
                && let Some(hex) = row["artifact"].as_str()
                && let Ok(hash) = crate::artifact::of_hex(hex)
                && let Ok(art) = Artifact::open(&art_store, &hash)
                && let Ok((_, _, k_hash)) = art.place(Section::Kernel)
            {
                preexisting.push((k as u32, k_hash));
            }
        }
        let deferred_preexisting = if defer_kernel_init {
            preexisting
        } else {
            if !preexisting.is_empty()
                && let Some(kernel) = cx.e.m.kernel.as_mut()
            {
                let mapped: Vec<(u32, crate::artifact::Hash)> = preexisting
                    .into_iter()
                    .map(|(k, h)| (cx.e.m.root_kernels.sources.image_index(k), h))
                    .collect();
                kernel.allow_preexisting(mapped).expect("register preexisting checkpoint sections");
            }
            Vec::new()
        };
        let (module_keys, unrecorded, precomputed_hits, baseline_overrides, baseline_consistent, canon_ws, source_paths) = if let Some(pre) = precomputed {
            debug_assert_eq!(pre.module_keys.len(), n);
            (pre.module_keys, pre.unrecorded, Some(pre.hits), pre.baseline_overrides, pre.baseline_consistent, pre.canon_ws, pre.source_paths)
        } else {
            let to_key: Vec<usize> = (layout.deps..n).filter(|&k| cache.is_some() && selected[k]).collect();
            let keys = super::par::map(&to_key, |&k| {
                let c = cache.as_ref().expect("the user's cache");
                let settings = c.settings.get(&layout.names[k]).map_or("", |raw| raw.get());
                let native_key = c.native_keys.get(&layout.names[k]).map(String::as_str);
                let key = super::driver::module_cache_key(layout, &c.base, k, settings, native_key);
                (key, c.cache.has_module(&key))
            });
            let (mut module_keys, mut unrecorded) = (vec![None; n], vec![false; n]);
            for (&k, (key, recorded)) in to_key.iter().zip(keys) {
                module_keys[k] = Some(key);
                unrecorded[k] = !recorded;
            }
            let canon_ws = if cache.is_some() {
                super::user_cache::canonical_path(&std::env::current_dir().unwrap_or_default())
            } else {
                std::path::PathBuf::new()
            };
            (module_keys, unrecorded, None, vec![None; n], vec![false; n], canon_ws, vec![None; n])
        };
        let mut module_digests = vec![None; n];
        if let Some(c) = &cache {
            for (j, &d) in c.set_digests.iter().take(layout.deps).enumerate() {
                module_digests[j] = Some(d);
            }
        }
        let (exact_all, exact_required) = exact_required_mask(layout, selected);
        let last_frozen_replayed = cx.e.m.kernel_replayed.len();
        Zygote { cx, layout, stripe, lane, held, settled: vec![false; n], repack_settled: vec![None; n], trace, kernels: 0, root: lanes.root.clone(), restages: 0,
            simp_restages: 0, last_simp_file: None, inst_restages: 0, last_inst_file: None, installed_count: 0,
            learned: Default::default(), constant_demand: Default::default(), persisted_learned: Default::default(), learned_since_ir_release: 0, cache,
            uncached: vec![false; n], unrecorded, module_keys, canon_ws, source_paths, published: vec![None; n], parser_reports: Default::default(), lane_modules: vec![Vec::new(); lanes.count],
            olean_sizes: layout.oleans.iter().map(|o| o.as_ref().and_then(|p| fs::metadata(p).ok()).map_or(0, |m| m.len())).collect(),
            ended: Vec::new(), absorbed_directory: false, uncached_count: 0, install_stamp: (u64::MAX, 0), progress, reported: vec![false; n], needs_verify,
            cached_from_user: vec![false; n], published_rows: vec![None; n], info_dirty: true,
            pending_kernel_restage: None, pending_dep_write: None, pending_simp_restage: None, pending_inst_restage: None,
            dep_kernel_cache, dep_kernel_boundary_done: false,
            deferred_preexisting, ws_kernel_capture: None, ws_kernel_fallback: None, fallback_dep_lease: None, precomputed_hits,
            module_digests, iface_hit: vec![false; n], iface_keys: vec![None; n],
            exact_all, exact_required,
            baseline_overrides, baseline_consistent,
            in_flight_repacks: Default::default(), active_lanes: 0, last_frozen_replayed, repack_stats: (0, 0, 0, 0),
            deferred_multi_lane_warm: None,
            published_on_stand_ins: vec![None; n] }
    }

    /// Close this zygote's file descriptors in a forked lane and leak its inherited heap collections so dropping
    /// them does not touch or CoW-dirty inherited zygote pages.
    pub(super) fn forget_in_lane(mut self) {
        // Close this zygote's file descriptors in the forked lane without running `Drop` (which would kill helpers)
        // and leak its inherited heap collections so dropping them does not CoW-dirty inherited zygote pages.
        for (_, r) in self.in_flight_repacks.drain() {
            r.session.abandon_in_child();
        }
        let _ = self.trace.take();
        let _ = self.lane.watch.take();
        if let Some(h) = self.pending_simp_restage.take() {
            drop(h.pidfd);
            std::mem::forget(h.path);
        }
        if let Some(h) = self.pending_inst_restage.take() {
            drop(h.pidfd);
            std::mem::forget(h.path);
        }
        if let Some(k) = self.pending_kernel_restage.take() {
            std::mem::forget(k);
        }
        if let Some(d) = self.pending_dep_write.take() {
            std::mem::forget(d);
        }
        self.deferred_multi_lane_warm = None;
        let mut this = std::mem::ManuallyDrop::new(self);
        // Replace `progress` with `/dev/null`? Even simpler: leave `progress` closed via fd? No, ManuallyDrop leaks the
        // struct cleanly; `progress` is append-only and never written by lanes.
        let _ = &mut this;
    }

    /// How many selected modules remain unpublished (still needing elaboration or conversion).
    pub(super) fn remaining_unpublished(&self) -> usize {
        (self.layout.deps..self.layout.names.len())
            .filter(|&k| self.lane.selected[k] && !self.lane.is_published(k))
            .count()
    }

    /// How many selected unpublished, unclaimed modules currently have all of their imports published.
    pub(super) fn ready_unpublished_count(&self) -> usize {
        count_ready_unpublished(
            self.layout.deps,
            self.layout.names.len(),
            &self.lane.selected,
            &self.lane.local,
            &self.lane.published,
            &self.lane.claimed,
            &self.lane.unpublished_imports,
        )
    }

    /// How many selected unpublished, unclaimed modules currently have all of their imports published and
    /// settled in the zygote (ready to be forked for elaboration right now).
    pub(super) fn ready_settled_unpublished_count(&self) -> usize {
        count_ready_settled_unpublished(
            self.layout.deps,
            self.layout.names.len(),
            &self.lane.selected,
            &self.lane.local,
            &self.lane.published,
            &self.lane.claimed,
            &self.lane.imports,
            &self.settled,
        )
    }

    /// Whether multi-lane zygote warm-up should be deferred until more than one unpublished module is
    /// actually ready to elaborate. On cached builds with a single-module bottleneck (such as a proof edit
    /// to a widely-imported module whose downstream importers may all cut off on interface match), warming
    /// parser decodes, scoped extensions, and image caches upfront wastes time and memory if the downstream
    /// DAG never elaborates.
    pub(super) fn should_defer_multi_lane_warm(&self) -> bool {
        self.cache.is_some() && self.ready_unpublished_count() <= 1
    }

    /// Record multi-lane warm-up parameters to run lazily if the build fans out to >1 ready modules.
    pub(super) fn arm_deferred_multi_lane_warm(&mut self, defer_dep_parsers: bool) {
        self.deferred_multi_lane_warm = Some(defer_dep_parsers);
    }

    /// Run deferred multi-lane warm-up once more than one unpublished module has all of its imports
    /// published and settled and no exact repack is in flight.
    pub(super) fn maybe_run_deferred_multi_lane_warm(&mut self) -> bool {
        if self.deferred_multi_lane_warm.is_none()
            || self.has_pending_exact_repack()
            || self.ready_settled_unpublished_count() <= 1
        {
            return false;
        }
        let defer_dep_parsers = self.deferred_multi_lane_warm.take().expect("checked above");
        let Some(settings) = self.cache.as_ref().map(|c| c.settings) else {
            return false;
        };
        if defer_dep_parsers {
            self.compile_dependency_parsers();
        }
        self.warm_for_multi_lane(settings);
        self.build_image_caches();
        true
    }

    /// Whether the remaining unpublished selected modules form a non-empty dependency chain
    /// (so at most one module can ever be ready at a time).
    pub(super) fn is_remaining_chain(&self) -> bool {
        let chain: Vec<usize> = (self.layout.deps..self.layout.names.len())
            .filter(|&k| self.lane.selected[k] && !self.lane.is_published(k))
            .collect();
        is_dependency_chain(&chain, &self.lane.imports)
    }

    /// Prepare to execute the sole remaining unpublished module directly in-process without forking a lane or kernel.
    /// Returns `Some(k)` if exactly one unpublished selected module remains and all of its project imports are installed.
    pub(super) fn prepare_single_in_process(&mut self) -> Option<usize> {
        if self.remaining_unpublished() != 1 || self.has_pending_exact_repack() {
            return None;
        }
        self.emit_progress();
        self.install(&mut || false);
        if self.remaining_unpublished() != 1 || self.has_pending_exact_repack() {
            return None;
        }
        let only_k = (self.layout.deps..self.layout.names.len())
            .find(|&k| self.lane.selected[k] && !self.lane.is_published(k))?;
        if self.lane.imports[only_k].iter().any(|&j| j >= self.layout.deps && !self.held.present[j]) {
            return None;
        }
        self.flush_deferred_workspace_kernel();
        Some(only_k)
    }

    /// Collect the closed topological prefix of published workspace modules needed by at least one unpublished
    /// or repack-required selected module, in ascending build index order.
    fn cached_workspace_prefix(&mut self) -> Vec<(usize, crate::artifact::Hash, bool)> {
        let n = self.layout.names.len();
        let mut needed = vec![false; n];
        for d in (self.layout.deps..n).rev() {
            let to_build = !self.lane.is_published(d)
                || (self.exact_required[d] && self.lane.is_published(d) && self.iface_hit[d]);
            if self.lane.selected[d] && (needed[d] || to_build) {
                for &j in &self.lane.imports[d] {
                    needed[j] = true;
                }
            }
        }
        let mut in_prefix = vec![false; n];
        let mut prefix = Vec::new();
        for k in self.layout.deps..n {
            if !needed[k]
                || !self.lane.is_published(k)
                || (self.iface_hit[k] && !self.baseline_consistent[k] && self.baseline_overrides[k].is_none())
            {
                continue;
            }
            if self.lane.imports[k].iter().any(|&j| j >= self.layout.deps && !in_prefix[j]) {
                continue;
            }
            let Some(art_hash) = self.baseline_overrides[k].or_else(|| self.published_artifact(k)) else { continue };
            in_prefix[k] = true;
            prefix.push((k, art_hash, self.cached_from_user[k] || self.baseline_overrides[k].is_some()));
        }
        prefix
    }

    fn has_reachable_ws_preinstalled(&self) -> bool {
        has_reachable_ws_preinstalled_with(
            self.layout.deps,
            self.layout.names.len(),
            &self.cx.e.m.ws_kernel_preinstalled,
            &self.lane.selected,
            &self.lane.imports,
            |k| self.lane.is_published(k),
            |k| self.is_kernel_settled(k),
            |k| (self.exact_required[k] && self.lane.is_published(k) && self.iface_hit[k])
                || self.in_flight_repacks.contains_key(&k),
        )
    }

    /// Hand an in-flight background dependency kernel image write (`ws-snapshots/`) to `Zygote` so `poll_restages`
    /// publishes it as soon as the kernel worker finishes writing and coordinates it with subsequent restages/captures.
    pub(super) fn set_pending_dep_write(&mut self, write: Option<super::driver::DetachedDepKernelWrite>) {
        self.pending_dep_write = write;
    }

    /// Transfer any still-pending background dependency kernel image write back out of `Zygote`.
    pub(super) fn take_pending_dep_write(&mut self) -> Option<super::driver::DetachedDepKernelWrite> {
        self.pending_dep_write.take()
    }

    /// Publish at successful shutdown, retaining a stalled write until after worker shutdown.
    pub(super) fn finish_pending_dep_write(&mut self) -> Option<super::driver::DetachedDepKernelWrite> {
        self.pending_dep_write
            .take()
            .and_then(|dep_write| dep_write.finish_bounded(&mut self.cx.e.m.kernel, &self.cx.out))
    }

    /// Transfer any on-demand fallback dependency image lease out of `Zygote` so the caller keeps it alive
    /// through single-module in-process execution or shutdown.
    pub(super) fn take_fallback_dep_lease(&mut self) -> Option<super::driver::DependencyImage> {
        self.fallback_dep_lease.take()
    }

    /// Arm background workspace-prefix kernel image capture when a workspace-prefix dependency set (`ws-sets/`)
    /// already initialized the base kernel image early, so subsequent edits over the same `ws-set` can map the
    /// remaining cached workspace modules directly from `ws-kernels/`.
    pub(super) fn arm_ws_kernel_capture(&mut self, cache_source: &Path) {
        if self.dep_kernel_cache.is_some() || self.ws_kernel_capture.is_some() {
            return;
        }
        let ws_prefix = self.cached_workspace_prefix();
        if ws_prefix.len() < MIN_WS_KERNEL_IMAGE_MODULES {
            return;
        }
        let target_indices: Vec<usize> = ws_prefix.iter().map(|&(k, _, _)| k).collect();
        self.ws_kernel_capture = Some(WsKernelCapture::new(
            cache_source.to_path_buf(),
            target_indices,
            Vec::new(),
            false,
            true,
        ));
    }

    fn materialize_fallback_dep(&mut self, dep: WsFallbackDep) -> (std::path::PathBuf, Vec<(u32, crate::artifact::Hash)>) {
        match dep {
            WsFallbackDep::Ready { path, sections } => (path, sections),
            WsFallbackDep::BuildOnDemand {
                source,
                key,
                placed,
                manifest_meta,
                dep_partial_axioms_len,
                ..
            } => {
                let modules = self.cx.e.m.modules.as_ref().expect("the build's modules");
                let dep_img = super::driver::build_dep_kernel_image_from_placed(
                    &self.cx.artifacts,
                    modules,
                    &source,
                    &key,
                    &placed,
                    manifest_meta,
                    Some(dep_partial_axioms_len),
                );
                let path = dep_img.lease.path.join("kernel.image");
                let sections = dep_img.sections.clone();
                self.fallback_dep_lease = Some(dep_img);
                (path, sections)
            }
        }
    }

    /// Initialize the zygote's kernel worker from a cached workspace-prefix kernel image when available
    /// (including a preselected superset or partial-prefix image), falling back to the dependency kernel image
    /// and scheduling a background workspace-prefix image capture when appropriate.
    pub(super) fn init_kernel_image(
        &mut self,
        fallback_dep: WsFallbackDep,
        ws_kernel_source: Option<&Path>,
        preselected: Option<PreselectedWsKernel>,
    ) -> Option<fs::File> {
        if let Some(cache_source) = ws_kernel_source {
            super::cache::sweep_ws_kernel_staging(cache_source);
        }
        let ws_prefix = if ws_kernel_source.is_some() && self.dep_kernel_cache.is_none() {
            self.cached_workspace_prefix()
        } else {
            Vec::new()
        };

        let had_preselected = preselected.is_some();
        // 1. Try preselected reusable workspace kernel image (superset or partial prefix aligned with `self.layout`).
        if let Some(cache_source) = ws_kernel_source
            && let Some(pre) = preselected
            && self.dep_kernel_cache.is_none()
            && validate_ws_manifest_against_sections(&pre.manifest, &pre.sections, fallback_dep.expected_sections())
            && ws_prefix.len() >= MIN_WS_KERNEL_IMAGE_MODULES
        {
            let ws_root = super::cache::ws_kernel_root(cache_source);
            let ws_img_path = pre.dir.join("kernel.image");
            let load_res = {
                let kernel = self.cx.e.m.kernel.as_mut().expect("the build's kernel");
                if kernel.has_pending_bootstrap() {
                    kernel.await_bootstrap_image()
                } else {
                    let hidden = self.cx.e.m.root_kernels.sources.image_hidden(self.cx.artifacts.unexposed_defs(), &pre.sections);
                    kernel.load_bootstrap_image(&ws_img_path, pre.sections.clone(), hidden)
                }
            };
            match load_res {
                Ok(()) => {
                    super::cache::touch_lease(&ws_root, &pre.cache_key);
                    self.cx.e.m.root_kernels.sources.image = Some((ws_img_path, pre.sections.clone()));
                    self.cx.e.m.root_kernels.sources.partial_axioms = self.cx.artifacts.partial_axioms().to_vec();
                    self.cx.e.m.root_kernels.sources.unexposed_defs = self.cx.artifacts.unexposed_defs().clone();
                    self.cx.e.m.root_kernels.sources.trust_log = self.cx.e.m.kernel.as_ref()
                        .and_then(|k| k.trust_log_path().map(std::path::Path::to_path_buf));
                    let dep_len = fallback_dep.expected_sections().len();
                    let (in_ws_image, preinstalled) = select_preinstalled_ws_kernel_entries(
                        &pre.sections[dep_len..],
                        &pre.manifest.modules,
                        &self.lane.selected,
                        |k| self.baseline_overrides[k].or_else(|| self.published[k].flatten()),
                        |k| self.cached_from_user[k] || self.baseline_overrides[k].is_some(),
                    );
                    let mut preinstalled_order = Vec::with_capacity(preinstalled.len());
                    for (k, k_hash, art_hash, from_user_cache) in preinstalled {
                        self.cx.artifacts.set_kernel(k, k_hash);
                        self.cx.e.m.ws_kernel_preinstalled.insert(k as u32);
                        preinstalled_order.push((k, art_hash, from_user_cache));
                    }
                    let mods: Vec<(u32, String)> = (self.layout.deps..self.layout.names.len())
                        .filter(|&k| self.lane.selected[k] && !in_ws_image.contains(&(k as u32)))
                        .map(|k| (k as u32, self.layout.names[k].clone()))
                        .collect();
                    if !mods.is_empty() {
                        self.cx.e.m.kernel.as_mut().expect("the build's kernel")
                            .register_modules(&mods).expect("register the build's modules");
                        self.cx.e.m.root_kernels.sources.registered.extend(mods);
                    }
                    let preexisting_all = std::mem::take(&mut self.deferred_preexisting);
                    if !preexisting_all.is_empty() {
                        self.cx.e.m.kernel.as_mut().expect("the build's kernel")
                            .allow_preexisting(preexisting_all).expect("register preexisting checkpoint sections");
                    }
                    let preinstalled_prefix_count = ws_prefix.iter()
                        .filter(|&&(k, _, _)| in_ws_image.contains(&(k as u32)))
                        .count();
                    let delta_count = ws_prefix.len().saturating_sub(preinstalled_prefix_count);
                    if delta_count >= MIN_WS_KERNEL_IMAGE_MODULES {
                        let target_indices: Vec<usize> = ws_prefix.iter().map(|&(k, _, _)| k).collect();
                        self.ws_kernel_capture = Some(WsKernelCapture::new(
                            cache_source.to_path_buf(),
                            target_indices,
                            pre.manifest.modules,
                            true,
                            true,
                        ));
                    }
                    self.ws_kernel_fallback = Some(WsKernelFallback {
                        dep: fallback_dep,
                        prefix_order: preinstalled_order,
                    });
                    return Some(pre.lease_file);
                }
                Err(e) => {
                    eprintln!("workspace kernel image load skipped: {e}");
                }
            }
        }

        // If an optimistic async preselected ws-kernel load was started earlier but not consumed above, drain it
        // cleanly before issuing another bootstrap image load.
        if had_preselected
            && let Some(kernel) = self.cx.e.m.kernel.as_mut()
            && kernel.has_pending_bootstrap()
        {
            let _ = kernel.await_bootstrap_image();
        }
        // 2. Exact-key lookup fallback (e.g. legacy images written without `ws-manifest.bin`).
        if let Some(cache_source) = ws_kernel_source
            && self.dep_kernel_cache.is_none()
            && ws_prefix.len() >= MIN_WS_KERNEL_IMAGE_MODULES
        {
            let key_items: Vec<(usize, &str, crate::artifact::Hash)> = ws_prefix.iter()
                .map(|&(k, h, _)| (k, self.layout.names[k].as_str(), h))
                .collect();
            let dep_secs = fallback_dep.expected_sections();
            let base_artifacts = self.base_artifacts(dep_secs.len());
            let cache_key = base_artifacts.map(|base| ws_kernel_image_key(dep_secs, &base, &key_items));
            let prefix_indices: Vec<usize> = ws_prefix.iter().map(|&(k, _, _)| k).collect();
            let ws_root = super::cache::ws_kernel_root(cache_source);
            if let Some(cache_key) = cache_key
                && let Some((dir, lease_file)) = super::cache::try_lease_existing(&ws_root, &cache_key)
                && let Ok(sec_bytes) = fs::read(dir.join(super::driver::KERNEL_SECTIONS_FILE))
                && let Some(ws_sections) = super::driver::decode_kernel_sections(&sec_bytes)
                && validate_ws_sections_structure(&ws_sections, dep_secs, &prefix_indices)
            {
                let ws_img_path = dir.join("kernel.image");
                let hidden = self.cx.e.m.root_kernels.sources.image_hidden(self.cx.artifacts.unexposed_defs(), &ws_sections);
                let kernel = self.cx.e.m.kernel.as_mut().expect("the build's kernel");
                if kernel.has_pending_bootstrap() {
                    let _ = kernel.await_bootstrap_image();
                }
                let load_res = kernel.load_bootstrap_image(&ws_img_path, ws_sections.clone(), hidden);
                match load_res {
                    Ok(()) => {
                        super::cache::touch_lease(&ws_root, &cache_key);
                        self.cx.e.m.root_kernels.sources.image = Some((ws_img_path, ws_sections.clone()));
                        self.cx.e.m.root_kernels.sources.partial_axioms = self.cx.artifacts.partial_axioms().to_vec();
                        self.cx.e.m.root_kernels.sources.unexposed_defs = self.cx.artifacts.unexposed_defs().clone();
                        self.cx.e.m.root_kernels.sources.trust_log = self.cx.e.m.kernel.as_ref()
                            .and_then(|k| k.trust_log_path().map(std::path::Path::to_path_buf));
                        let mut in_ws_image = rustc_hash::FxHashSet::default();
                        for &(idx, k_hash) in &ws_sections[dep_secs.len()..] {
                            in_ws_image.insert(idx);
                            self.cx.artifacts.set_kernel(idx as usize, k_hash);
                            self.cx.e.m.ws_kernel_preinstalled.insert(idx);
                        }
                        let mods: Vec<(u32, String)> = (self.layout.deps..self.layout.names.len())
                            .filter(|&k| self.lane.selected[k] && !in_ws_image.contains(&(k as u32)))
                            .map(|k| (k as u32, self.layout.names[k].clone()))
                            .collect();
                        if !mods.is_empty() {
                            self.cx.e.m.kernel.as_mut().expect("the build's kernel")
                                .register_modules(&mods).expect("register the build's modules");
                            self.cx.e.m.root_kernels.sources.registered.extend(mods);
                        }
                        let preexisting_all = std::mem::take(&mut self.deferred_preexisting);
                        if !preexisting_all.is_empty() {
                            self.cx.e.m.kernel.as_mut().expect("the build's kernel")
                                .allow_preexisting(preexisting_all).expect("register preexisting checkpoint sections");
                        }
                        self.ws_kernel_fallback = Some(WsKernelFallback {
                            dep: fallback_dep,
                            prefix_order: ws_prefix,
                        });
                        return Some(lease_file);
                    }
                    Err(e) => {
                        eprintln!("workspace kernel image load skipped: {e}");
                    }
                }
            }
            self.ws_kernel_capture = Some(WsKernelCapture::new(
                cache_source.to_path_buf(),
                prefix_indices,
                Vec::new(),
                false,
                true,
            ));
        } else if let Some(cache_source) = ws_kernel_source {
            // 3. Cold / initial build (including combined dep+workspace first use): capture the shared workspace
            // prefix (every selected workspace module imported by another selected module) once settled, overlapping
            // the image write with leaf target elaboration.
            let target_indices: Vec<usize> = (self.layout.dep_end..self.layout.names.len())
                .filter(|&k| self.lane.selected[k] && self.lane.importers[k].iter().any(|&d| self.lane.selected[d]))
                .collect();
            if target_indices.len() >= MIN_WS_KERNEL_IMAGE_MODULES {
                self.ws_kernel_capture = Some(WsKernelCapture::new(
                    cache_source.to_path_buf(),
                    target_indices,
                    Vec::new(),
                    false,
                    false,
                ));
            }
        }
        let (dep_path, dep_secs) = self.materialize_fallback_dep(fallback_dep);
        super::driver::install_dependencies_from_path(self.cx, &dep_path, dep_secs);
        if let Some(kernel) = self.cx.e.m.kernel.as_mut() {
            let mods: Vec<(u32, String)> = (self.layout.deps..self.layout.names.len())
                .filter(|&k| self.lane.selected[k])
                .map(|k| (self.cx.e.m.root_kernels.sources.image_index(k as u32), self.layout.names[k].clone()))
                .collect();
            kernel.register_modules(&mods).expect("register the build's modules");
            self.cx.e.m.root_kernels.sources.registered.extend(mods);
            let preexisting: Vec<(u32, crate::artifact::Hash)> = std::mem::take(&mut self.deferred_preexisting)
                .into_iter()
                .map(|(k, h)| (self.cx.e.m.root_kernels.sources.image_index(k), h))
                .collect();
            if !preexisting.is_empty() {
                kernel.allow_preexisting(preexisting).expect("register preexisting checkpoint sections");
            }
        }
        None
    }

    /// Fail closed if a module preinstalled from a workspace-prefix kernel image fails header/manifest/hash
    /// verification: reload the clean dependency kernel image and replay all already-settled prefix and
    /// non-prefix modules in topological order. Preexisting checkpoints were already allowed before any fork.
    fn fallback_from_ws_kernel_image(&mut self) {
        let Some(fb) = self.ws_kernel_fallback.take() else { return };
        self.cx.e.m.ws_kernel_preinstalled.clear();
        self.ws_kernel_capture = None;
        if let Some(pending) = self.pending_kernel_restage.take() {
            if let Some(kernel) = self.cx.e.m.kernel.as_mut()
                && kernel.worker_pid() == Some(pending.worker_pid)
                && kernel.alive()
            {
                let _ = kernel.await_restage(&pending.image);
            }
            pending.cleanup();
        }
        let prior_replayed = std::mem::take(&mut self.cx.e.m.kernel_replayed);
        if self.cx.e.m.kernel.is_none() {
            return;
        }
        let (dep_image_path, dep_sections) = self.materialize_fallback_dep(fb.dep);
        let Some(kernel) = self.cx.e.m.kernel.as_mut() else { return };
        let hidden = self.cx.e.m.root_kernels.sources.image_hidden(self.cx.artifacts.unexposed_defs(), &dep_sections);
        kernel.load_bootstrap_image(&dep_image_path, dep_sections.clone(), hidden)
            .unwrap_or_else(|e| panic!("falling back to dependency kernel image: {e}"));
        let mods: Vec<(u32, String)> = (self.layout.deps..self.layout.names.len())
            .filter(|&k| self.lane.selected[k])
            .map(|k| (k as u32, self.layout.names[k].clone()))
            .collect();
        kernel.register_modules(&mods).expect("register the build's modules on fallback");
        self.cx.e.m.root_kernels.sources.image = Some((dep_image_path, dep_sections));
        self.cx.e.m.root_kernels.sources.registered = mods;
        self.cx.e.m.root_kernels.sources.imported.clear();
        let kernel_settled: Vec<bool> = (0..self.settled.len()).map(|j| self.is_kernel_settled(j)).collect();
        let (settled_prefix, unsettled_prefix) = partition_ws_fallback_prefix(&fb.prefix_order, &kernel_settled);
        for j in unsettled_prefix {
            self.cx.artifacts.clear_kernel(j);
        }
        let stripe_store = self.stripe.artifacts();
        for (j, art_hash, from_user_cache) in settled_prefix {
            let m = &self.layout.names[j];
            let store = if from_user_cache {
                self.cache.as_ref().expect("user cache").cache.store().to_path_buf()
            } else {
                stripe_store.clone()
            };
            let artifact = Artifact::open(&store, &art_hash).unwrap_or_else(|e| panic!("{m}: {e}"));
            let (offset, len, k_hash) = artifact.place(Section::Kernel).unwrap_or_else(|e| panic!("{m}: {e}"));
            let at = crate::kernel::worker::SectionAt { path: artifact.path.clone(), offset: offset as u64, len: len as u64, hash: k_hash };
            let modules = self.cx.e.m.modules.as_ref().expect("the build's modules");
            let native = self.cx.artifacts.native(j, modules);
            self.cx.e.m.with_live_kernel(|kernel| {
                if from_user_cache {
                    kernel.import_cached_section_async(native.clone(), at.clone())
                } else {
                    kernel.import_section_async(native.clone(), at.clone())
                }
            }).expect("fallback imports use the kernel")
                .unwrap_or_else(|e| panic!("{m}: fallback kernel import: {e}"));
            self.cx.e.m.kernel_replayed.push((native.index, at.clone(), from_user_cache));
            self.cx.e.m.root_kernels.sources.imported.push((crate::kernel::worker::NativeModule { partial_axioms: Vec::new(), ..native }, at, from_user_cache));
            self.cx.artifacts.set_kernel(j, k_hash);
        }
        // Replay any non-prefix modules settled since startup (e.g. root modules built in round 0) after the
        // downward-closed settled prefix, preserving their exact replay order.
        for (index, at, from_user_cache) in prior_replayed {
            let native = self.cx.artifacts.native(index as usize, self.cx.e.m.modules.as_ref().expect("the build's modules"));
            let name = native.name.clone();
            self.cx.e.m.with_live_kernel(|kernel| {
                if from_user_cache {
                    kernel.import_cached_section_async(native.clone(), at.clone())
                } else {
                    kernel.import_section_async(native.clone(), at.clone())
                }
            }).expect("fallback non-prefix imports use the kernel")
                .unwrap_or_else(|e| panic!("{name}: fallback non-prefix kernel import: {e}"));
            self.cx.e.m.kernel_replayed.push((native.index, at.clone(), from_user_cache));
            self.cx.e.m.root_kernels.sources.imported.push((crate::kernel::worker::NativeModule { partial_axioms: Vec::new(), ..native }, at, from_user_cache));
        }
    }

    /// Compile all dependency parser entries once in the zygote so every forked lane shares them.
    pub(super) fn compile_dependency_parsers(&mut self) {
        let boot = self.cx.parser_boot.as_deref().map(|(ex, env)| (ex, env));
        let mut src = crate::parse::parsers::Src::new(&mut self.cx.e, boot);
        self.cx.ps.compile_modules(&mut src, &self.cx.export);
    }

    /// Pre-warm shared settings, keyed declaration decodes, scoped extension prefixes, and instance table
    /// before forking multiple lanes. Scoped strictly to unpublished modules so cached prefixes pay nothing.
    pub(super) fn warm_for_multi_lane(&mut self, settings: &super::driver::Settings) {
        let unpublished: Vec<u32> = (self.layout.deps..self.layout.names.len())
            .filter(|&k| self.lane.selected[k] && !self.lane.is_published(k))
            .map(|k| k as u32)
            .collect();
        if unpublished.is_empty() {
            return;
        }
        let mut counts: rustc_hash::FxHashMap<Option<&str>, usize> = rustc_hash::FxHashMap::default();
        for &k in &unpublished {
            let s = settings.get(&self.layout.names[k as usize]).map(|raw| raw.get());
            *counts.entry(s).or_default() += 1;
        }
        if let Some((&common, _)) = counts.iter().max_by_key(|&(_, &c)| c) {
            crate::elab::lean_meta::warm_import_settings(&mut self.cx.e, common);
        }
        let mut entered_target = None;
        for target in crate::elab::lean_meta::shared_image_cover_targets(&self.cx.e, &unpublished) {
            if entered_target != Some(target) {
                let mod_name = self.cx.e.m.modules.as_ref().expect("the build's modules").name(target);
                super::driver::enter_module_name(self.cx, mod_name);
                entered_target = Some(target);
                self.cx.e.lean_meta_warm_image_keyed_decodes();
                self.cx.e.lean_meta_warm_source_map_base();
            }
        }
        for (ext_name, target, layer) in crate::elab::lean_meta::scoped_prefixes(&self.cx.e, &unpublished) {
            if entered_target != Some(target) {
                let mod_name = self.cx.e.m.modules.as_ref().expect("the build's modules").name(target);
                super::driver::enter_module_name(self.cx, mod_name);
                entered_target = Some(target);
                self.cx.e.lean_meta_warm_image_keyed_decodes();
                self.cx.e.lean_meta_warm_source_map_base();
            }
            self.cx.e.lean_meta_warm_scoped_prefix(ext_name, layer);
        }
        if entered_target.is_some() {
            self.cx.e.lean_meta_warm_scoped_setups();
            crate::elab::lean_meta::warm_unmodified_export_empty(&mut self.cx.e);
            if let Ok(aliases) = crate::elab::lean_meta::parser::registered_aliases(&mut self.cx.e) {
                self.cx.ps.import_aliases(aliases);
            }
            crate::elab::lean_meta::on_zygote_restore(&self.cx.e, "", true);
            self.cx.e.m.root_kernels.close();
        }
        if self.pending_inst_restage.is_none() {
            self.restage_inst_sync();
        }
    }

    /// Verify fork invariants, freeze import layers, and release clean startup/image pages
    /// before forking lanes.
    pub(super) fn finish_before_fork(&mut self) {
        // Every lane writing a manifest needs the same topological order. Compute it once in the
        // parent so the lanes inherit it instead of sorting the entire workspace in each process.
        self.cx.artifacts.ensure_order();
        crate::elab::lean_meta::assert_initializers_pending(&mut self.cx.e);
        // Resolving primitives reads their names from the IR images. Do it before the
        // snapshot and release so those pages need not be inherited by every lane.
        crate::elab::lean_meta::freeze_import_layers();
        super::startup_files::snapshot_before_release();
        crate::elab::lean_meta::release_startup_pages(&mut self.cx.e);
        crate::elab::lean_meta::release_image_pages(&mut self.cx.e);
        self.cx.e.m.env.release_mapped_pages();
    }

    /// Build shared image entry tables and warm previously used native module tables before forking multiple lanes,
    /// then release clean dependency `Section::Ir`, `Section::Entries`, and `Section::Constants` pages so only pages
    /// lanes actually touch stay mapped.
    pub(super) fn build_image_caches(&mut self) {
        crate::elab::lean_meta::build_image_caches(&mut self.cx.e);
        if self.lane_modules.len() > 1 {
            crate::elab::lean_meta::warm_native_tables(&mut self.cx.e);
        }
        self.finish_before_fork();
    }

    /// Append any newly published module status rows to `out/progress.jsonl` so `leap build` streams progress live.
    pub(super) fn emit_progress(&mut self) {
        let newly = std::mem::take(&mut self.lane.newly_published);
        if newly.is_empty() {
            return;
        }
        let mut buf = Vec::new();
        for k in newly {
            if !self.lane.selected[k] || self.reported[k] || !self.lane.is_published(k) { continue; }
            let loaded;
            let row = if let Some(cached_row) = self.published_rows[k].as_ref() {
                cached_row
            } else {
                let Some(r) = self.stripe.load(k, false) else { continue };
                loaded = r;
                &loaded
            };
            self.reported[k] = true;
            serde_json::to_writer(&mut buf, row).expect("serialize progress row");
            buf.push(b'\n');
        }
        if !buf.is_empty() {
            std::io::Write::write_all(&mut self.progress, &buf).required("write", || self.cx.out.join("progress.jsonl"));
            let _ = std::io::Write::flush(&mut self.progress);
        }
    }

    /// Emit a lightweight phase progress row (`{"phase": ..., "done": ..., "total": ...}`) to `progress.jsonl`
    /// during long non-elaboration phases so the CLI can report progress instead of appearing stalled.
    fn emit_phase_progress(&mut self, phase: &str, done: usize, total: usize) {
        let line = format!("{{\"phase\":\"{phase}\",\"done\":{done},\"total\":{total}}}\n");
        std::io::Write::write_all(&mut self.progress, line.as_bytes())
            .required("write", || self.cx.out.join("progress.jsonl"));
        let _ = std::io::Write::flush(&mut self.progress);
    }

    /// Pre-compile a restored module's parser entries in the zygote for subsequent forked lanes,
    /// skipping visibility/meta setup entirely for the vast majority of modules that define no parsers.
    fn warm_restored_parsers(&mut self, m: &str) {
        if !self.cx.export.has_module(m)
            || self.cx.export.module_entries_empty(m)
            || self.cx.ps.has_compiled_module(m)
        {
            return;
        }
        self.cx.e.m.ensure_restore_visibility();
        super::driver::enter_module_lean_meta(self.cx);
        let boot = self.cx.parser_boot.as_deref().map(|(ex, env)| (ex, env));
        let mut src = crate::parse::parsers::Src::new(&mut self.cx.e, boot);
        self.cx.ps.compile_module(&mut src, &self.cx.export, m);
    }

    /// The identity of modules `0..n`, the base a kernel image is over ([`base_identity`]).
    fn base_artifacts(&mut self, n: usize) -> Option<crate::artifact::Hash> {
        let (deps, set_hashes) = (self.layout.deps, self.cache.as_ref().map(|c| c.set_hashes));
        base_identity(n, deps, set_hashes, |j| self.built_artifact(j))
    }

    /// The artifact of published module `j`, from its checkpoint: none for one without (a module that failed).
    fn published_artifact(&mut self, j: usize) -> Option<crate::artifact::Hash> {
        if j < self.layout.deps {
            return self.cache.as_ref().map(|c| c.set_hashes[j]);
        }
        self.built_artifact(j)
    }

    /// The artifact of module `j`, which this build built (`j` past the set's), from its checkpoint.
    fn built_artifact(&mut self, j: usize) -> Option<crate::artifact::Hash> {
        if let Some(hash) = self.published[j] { return hash; }
        let row = self.stripe.load(j, false).expect("a published module's checkpoint");
        let hash = row["artifact"].as_str().map(|hex| crate::artifact::of_hex(hex).expect("an artifact hash"));
        self.published[j] = Some(hash);
        if let Some(h) = hash {
            self.ensure_published_digests(j, h, Some(&row));
        }
        hash
    }

    /// Ensure `self.module_digests[j]` is populated for published module `j` (recursively over published imports).
    fn ensure_published_digests(&mut self, j: usize, hash: crate::artifact::Hash, row: Option<&Value>) -> Option<super::interface::ModuleDigests> {
        if let Some(md) = self.module_digests[j] {
            return Some(md);
        }
        if j < self.layout.deps {
            let md = self.cache.as_ref()?.set_digests[j];
            self.module_digests[j] = Some(md);
            return Some(md);
        }
        let self_d = if j < self.layout.dep_end {
            super::interface::SelfDigests::opaque(hash)
        } else {
            row
                .and_then(|r| r.get("selfDigests"))
                .and_then(|v| serde_json::from_value::<super::interface::SelfDigests>(v.clone()).ok())
                .or_else(|| {
                    let row = self.stripe.load(j, false)?;
                    row.get("selfDigests").and_then(|v| serde_json::from_value(v.clone()).ok())
                })
                .or_else(|| {
                    let art = Artifact::open(&self.stripe.artifacts(), &hash).ok()?;
                    let data: ModuleData = crate::json::from_slice_deep(art.section(Section::Module).ok()?).ok()?;
                    data.self_digests
                })
                .unwrap_or_else(|| super::interface::SelfDigests::opaque(hash))
        };
        let mut edges = Vec::with_capacity(self.layout.imports[j].len());
        for i in 0..self.layout.imports[j].len() {
            let dep_idx = self.layout.imports[j][i].0;
            let dep_hash = self.published_artifact(dep_idx)?;
            let dep_md = self.ensure_published_digests(dep_idx, dep_hash, None)?;
            edges.push((i, dep_md));
        }
        let (_, trans_d) = super::interface::compute_import_and_trans(
            self.layout.module[j],
            edges.into_iter().map(|(i, dep_md)| {
                let (dep_idx, ref flags) = self.layout.imports[j][i];
                (
                    super::interface::ImportEdge {
                        module: &self.layout.names[dep_idx],
                        public: flags.contains('p'),
                        all: flags.contains('a'),
                        meta: flags.contains('m'),
                    },
                    dep_md,
                )
            }),
        );
        let md = super::interface::ModuleDigests { self_d, trans_d };
        self.module_digests[j] = Some(md);
        Some(md)
    }

    fn published_digests(&mut self, j: usize) -> Option<super::interface::ModuleDigests> {
        if let Some(md) = self.module_digests[j] {
            return Some(md);
        }
        let h = self.published_artifact(j)?;
        self.ensure_published_digests(j, h, None)
    }

    fn is_kernel_settled(&self, k: usize) -> bool {
        self.settled[k] || self.repack_settled[k].is_some()
    }

    fn has_pending_exact_repack(&self) -> bool {
        (self.layout.deps..self.layout.names.len())
            .any(|k| self.exact_required[k] && self.lane.selected[k] && self.lane.is_published(k) && self.iface_hit[k])
    }

    fn on_repacked(&mut self, k: usize, old_hash: crate::artifact::Hash, new_hash: crate::artifact::Hash, row: &Value) -> Value {
        let on_override = self.cx.artifacts.on_baseline_override(k);
        debug_assert!(!on_override || !self.exact_required[k], "exact_required module cannot depend on a baseline override");
        self.published[k] = Some(Some(new_hash));
        self.iface_hit[k] = on_override;
        self.cached_from_user[k] = false;
        let updated = repacked_status_row(row, &new_hash, on_override);
        self.stripe.replace_published(k, &updated);
        if !on_override
            && let (Some(c), Some(module), Some(iface_key)) = (&self.cache, self.module_keys[k], self.iface_keys[k])
        {
            let exact_key = super::driver::cache_key(self.layout, &module, c.set_hashes, k, |j| self.cx.artifacts.artifact(j));
            if let Some(exact_key) = exact_key {
                let workspace = std::env::current_dir().unwrap_or_default();
                c.cache.record_repacked(
                    &module,
                    &exact_key,
                    &iface_key,
                    &old_hash,
                    &new_hash,
                    &self.layout.files[k],
                    &workspace,
                    &self.cx.artifacts.dir,
                    c.leap_only,
                );
            }
        }
        updated
    }

    fn clear_iface_hit_if_exact(&mut self, k: usize, row: &Value) -> Value {
        if self.iface_hit[k] && !self.cx.artifacts.on_baseline_override(k) {
            self.iface_hit[k] = false;
            let mut updated = row.clone();
            if let Some(obj) = updated.as_object_mut() {
                obj.remove("ifaceHit");
            }
            self.stripe.replace_published(k, &updated);
            return updated;
        }
        row.clone()
    }

    fn ensure_source_paths(&mut self, indices: &[usize]) {
        let missing: Vec<usize> = indices
            .iter()
            .copied()
            .filter(|&k| self.source_paths[k].is_none())
            .collect();
        if missing.is_empty() {
            return;
        }
        let raw: Vec<&Path> = missing.iter().map(|&k| self.layout.files[k].as_path()).collect();
        let resolved = super::user_cache::canonicalize_sources(&raw);
        for (k, pair) in missing.into_iter().zip(resolved) {
            self.source_paths[k] = Some(pair);
        }
    }

    fn published_module_on_stand_ins(&mut self, j: usize) -> bool {
        let deps = self.layout.deps;
        let imports = &self.layout.imports;
        let dep_on_stand_ins = &self.held.on_stand_ins;
        let published_rows = &self.published_rows;
        let stripe = &self.stripe;
        module_on_stand_ins_with(deps, imports, dep_on_stand_ins, &mut self.published_on_stand_ins, j, &mut |idx| {
            published_rows[idx].clone().or_else(|| stripe.load(idx, false))
        })
    }

    fn publish_hit_batch(&mut self, batch: Vec<(usize, PrecomputedHit)>) {
        if batch.is_empty() {
            return;
        }
        let stand_ins: Vec<bool> = {
            let c = self.cache.as_ref().expect("the user's cache");
            if batch.len() >= 4 && batch.iter().any(|(_, hit)| hit.entry.stand_in.is_none()) {
                super::par::map(&batch, |(_, hit)| super::user_cache::stand_in(c.cache, &hit.entry))
            } else {
                batch.iter().map(|(_, hit)| super::user_cache::stand_in(c.cache, &hit.entry)).collect()
            }
        };
        let mut items: Vec<(usize, PrecomputedHit, bool, bool)> = Vec::with_capacity(batch.len());
        for ((k, hit), is_stand_in) in batch.into_iter().zip(stand_ins) {
            let upstream = (0..self.layout.imports[k].len()).any(|i| {
                let j = self.layout.imports[k][i].0;
                self.published_module_on_stand_ins(j)
            });
            self.published_on_stand_ins[k] = Some(upstream || is_stand_in);
            items.push((k, hit, is_stand_in, upstream));
        }
        let c = self.cache.as_ref().expect("the user's cache");
        let layout = self.layout;
        let out = &self.cx.out;
        let stripe_artifacts = self.stripe.artifacts();
        let stripe_dir = &self.stripe.dir;
        let make_row = |&(k, ref hit, is_stand_in, upstream): &(usize, PrecomputedHit, bool, bool)| -> (Value, std::path::PathBuf) {
            c.cache.fetch(&hit.entry.artifact, &stripe_artifacts);
            let m = &layout.names[k];
            if !hit.entry.messages.is_empty() {
                let file = out.join(format!("{m}.messages"));
                super::driver::write_messages(&file, &hit.entry.messages);
            }
            let mut row = serde_json::json!({
                "module": m,
                "status": "built",
                "artifact": crate::artifact::hex(&hit.entry.artifact),
                "cached": true,
                "onStandIns": upstream,
                "selfDigests": serde_json::to_value(hit.digests.self_d).expect("selfDigests"),
            });
            if hit.from_iface { row["ifaceHit"] = serde_json::json!(true); }
            if is_stand_in { row["olean"] = serde_json::json!(true); }
            let staging = stage_publish(stripe_dir, k, &row);
            (row, staging)
        };
        let staged: Vec<(Value, std::path::PathBuf)> = if items.len() >= 4 {
            super::par::map(&items, make_row)
        } else {
            items.iter().map(make_row).collect()
        };
        // Rename staged checkpoints into place in strict topological `batch` order so an interruption
        // can never leave a dependent module published before its imports in a resumable store.
        for ((k, hit, _, _), (row, staging)) in items.into_iter().zip(staged) {
            commit_staged_publish(&self.stripe.dir, k, &staging);
            // A plan's build stands nothing in but the conversions of stock's `.olean` files the cache kept.
            self.needs_verify[k] = true;
            self.cached_from_user[k] = true;
            self.iface_hit[k] = hit.from_iface;
            self.iface_keys[k] = hit.iface_key;
            self.module_digests[k] = Some(hit.digests);
            self.published[k] = Some(Some(hit.entry.artifact));
            self.published_rows[k] = Some(row);
            self.lane.set_published(k);
        }
    }

    /// Publish the modules the user's cache has among those ready (unpublished, unclaimed, their imports published), as
    /// a lane that took one from the cache would: its artifact in the store, its messages and its row, keyed by its
    /// imports' published artifacts, none of them installed. Only the modules to build then fork a lane; those the
    /// cache lacks it marks, so that [`Zygote::install`] installs their imports. Whether it published or marked any.
    pub(super) fn publish_cached(&mut self) -> bool {
        if self.cache.is_none() { return false; }
        let mut changed = false;
        let mut allow_speculative_bulk = true;
        loop {
            let mut ready: Vec<usize> = std::mem::take(&mut self.lane.newly_ready).into_iter()
                .filter(|&k| self.lane.selected[k] && !self.uncached[k] && !self.lane.is_published(k) && !self.lane.is_claimed(k)
                    && self.lane.unpublished_imports[k] == 0)
                .collect();
            ready.sort_unstable();
            ready.dedup();
            if ready.is_empty() {
                self.precomputed_hits = None;
                if let Some(c) = &self.cache
                    && c.cache.stamps_loaded()
                {
                    c.cache.flush_and_release_stamps();
                    crate::elab::return_freed_memory();
                }
                return changed;
            }
            if let Some(mut pre) = self.precomputed_hits.take() {
                let mut queue: std::collections::VecDeque<usize> = ready.into_iter().collect();
                let mut tentative_unpub: rustc_hash::FxHashMap<usize, u32> = Default::default();
                let mut hits_batch: Vec<(usize, PrecomputedHit)> = Vec::new();
                let mut misses: Vec<usize> = Vec::new();
                let mut unevaluated: Vec<usize> = Vec::new();
                while let Some(k) = queue.pop_front() {
                    match pre[k].take() {
                        Some(Some(hit)) => {
                            hits_batch.push((k, hit));
                            for &d in &self.lane.importers[k] {
                                if !self.lane.selected[d] || self.uncached[d] || self.lane.is_published(d) || self.lane.is_claimed(d) {
                                    continue;
                                }
                                let rem = tentative_unpub.entry(d).or_insert(self.lane.unpublished_imports[d]);
                                *rem = rem.saturating_sub(1);
                                if *rem == 0 {
                                    queue.push_back(d);
                                }
                            }
                        }
                        Some(None) => misses.push(k),
                        None => unevaluated.push(k),
                    }
                }
                if !hits_batch.is_empty() || !misses.is_empty() {
                    changed = true;
                }
                self.publish_hit_batch(hits_batch);
                for k in misses {
                    self.uncached[k] = true;
                    self.uncached_count += 1;
                }
                self.lane.newly_ready.extend(unevaluated);
                continue;
            }
            if allow_speculative_bulk {
                // Bulk 3-phase lookup across the entire ready-reachable DAG:
                // 1) Topological index walk (`read_candidate`, no file hashing),
                // 2) Parallel validation (`validate_candidate_ref`),
                // 3) Parallel artifact fetch + checkpoint publish.
                // Any validation failure cascades invalidation and falls back to exact wave-by-wave lookup.
                let unpub_selected: Vec<usize> = (self.layout.deps..self.layout.names.len())
                    .filter(|&k| self.lane.selected[k] && !self.uncached[k] && !self.lane.is_published(k) && !self.lane.is_claimed(k) && self.source_paths[k].is_none())
                    .collect();
                if !unpub_selected.is_empty() {
                    self.ensure_source_paths(&unpub_selected);
                }
                let mut queue: std::collections::VecDeque<usize> = ready.into_iter().collect();
                let mut tentative_unpub: rustc_hash::FxHashMap<usize, u32> = Default::default();
                let mut tentative_art: rustc_hash::FxHashMap<usize, crate::artifact::Hash> = Default::default();
                let mut tentative_digests: rustc_hash::FxHashMap<usize, super::interface::ModuleDigests> = Default::default();
                let mut tentative_iface: rustc_hash::FxHashMap<usize, bool> = Default::default();
                let mut candidates: Vec<(usize, super::user_cache::CandidateEntry, bool, Option<crate::artifact::Hash>, super::interface::ModuleDigests)> = Vec::new();
                let mut misses: Vec<usize> = Vec::new();
                while let Some(k) = queue.pop_front() {
                    let mut imp_info: Vec<(usize, Option<crate::artifact::Hash>, Option<super::interface::ModuleDigests>, bool)> =
                        Vec::with_capacity(self.layout.imports[k].len());
                    for i in 0..self.layout.imports[k].len() {
                        let j = self.layout.imports[k][i].0;
                        if let Some(&art) = tentative_art.get(&j) {
                            let md = tentative_digests.get(&j).copied();
                            let iface = tentative_iface.get(&j).copied().unwrap_or(false);
                            imp_info.push((j, Some(art), md, iface));
                        } else {
                            let art = self.published_artifact(j);
                            let md = self.published_digests(j);
                            let iface = self.iface_hit[j];
                            imp_info.push((j, art, md, iface));
                        }
                    }
                    let c = self.cache.as_ref().expect("the user's cache");
                    let layout = self.layout;
                    let module = self.module_keys[k].as_ref().expect("a selected module's module key");
                    let (norm_src, real_src) = self.source_paths[k].as_ref().expect("source path resolved");
                    let canon_ws = &self.canon_ws;
                    let artifact = |j| imp_info.iter().find(|&&(i, _, _, _)| i == j).and_then(|&(_, hash, _, _)| hash);
                    let dep_iface = imp_info.iter().any(|&(_, _, _, iface)| iface);
                    let reject_stand_in = c.native_keys.get(&layout.names[k]).is_some_and(|nk| nk.starts_with("u:"))
                        && layout.oleans[k].is_none();
                    let pref = (!reject_stand_in)
                        .then(|| c.preferred_stand_ins.get(&layout.names[k]))
                        .flatten();
                    let try_read = |key: &crate::artifact::Hash| -> Option<super::user_cache::CandidateEntry> {
                        let cand = c.cache.read_candidate(key, norm_src, real_src, canon_ws, c.leap_only, pref)?;
                        if reject_stand_in && (cand.from_stand_in || super::user_cache::stand_in_artifact(c.cache, &cand.artifact)) {
                            return None;
                        }
                        Some(cand)
                    };
                    let trans_info = layout.imports[k].iter().map(|(j, flags)| {
                        let dep_md = imp_info.iter().find(|&&(i, _, _, _)| i == *j).and_then(|&(_, _, md, _)| md)?;
                        Some((
                            super::interface::ImportEdge {
                                module: &layout.names[*j],
                                public: flags.contains('p'),
                                all: flags.contains('a'),
                                meta: flags.contains('m'),
                            },
                            dep_md,
                        ))
                    }).collect::<Option<Vec<_>>>().map(|edges| super::interface::compute_import_and_trans(layout.module[k], edges));
                    let exact = if dep_iface {
                        None
                    } else {
                        super::driver::cache_key(layout, module, c.set_hashes, k, artifact)
                            .and_then(|key| try_read(&key))
                    };
                    let found = if let Some(cand) = exact {
                        let ik = trans_info.as_ref().map(|(trace, _)| super::user_cache::UserCache::interface_key(module, layout.module[k], trace));
                        Some((cand, false, ik))
                    } else if let Some((trace, _)) = trans_info.as_ref() {
                        let ik = super::user_cache::UserCache::interface_key(module, layout.module[k], trace);
                        try_read(&ik).map(|cand| (cand, true, Some(ik)))
                    } else {
                        None
                    };
                    if let Some((cand, from_iface, iface_key)) = found {
                        let self_d = if k < layout.dep_end {
                            super::interface::SelfDigests::opaque(cand.artifact)
                        } else {
                            cand.self_digests.unwrap_or_else(|| super::interface::SelfDigests::opaque(cand.artifact))
                        };
                        let trans_d = trans_info.map(|(_, t)| t).unwrap_or(super::interface::TransDigests {
                            pub_hash: [0; 32], meta_hash: [0; 32], all_hash: [0; 32], legacy_hash: [0; 32],
                        });
                        let digests = super::interface::ModuleDigests { self_d, trans_d };
                        tentative_art.insert(k, cand.artifact);
                        tentative_digests.insert(k, digests);
                        tentative_iface.insert(k, from_iface);
                        candidates.push((k, cand, from_iface, iface_key, digests));
                        for &d in &self.lane.importers[k] {
                            if !self.lane.selected[d] || self.uncached[d] || self.lane.is_published(d) || self.lane.is_claimed(d) {
                                continue;
                            }
                            let rem = tentative_unpub.entry(d).or_insert(self.lane.unpublished_imports[d]);
                            *rem = rem.saturating_sub(1);
                            if *rem == 0 {
                                queue.push_back(d);
                            }
                        }
                    } else {
                        misses.push(k);
                    }
                }
                let validated: Vec<Option<super::user_cache::Entry>> = if candidates.is_empty() {
                    Vec::new()
                } else {
                    let c = self.cache.as_ref().expect("the user's cache");
                    if candidates.iter().any(|(_, cand, ..)| cand.needs_file_stamps())
                        && c.cache.has_index_entries()
                    {
                        c.cache.preload_stamps(&self.canon_ws);
                    }
                    let canon_ws = &self.canon_ws;
                    if candidates.len() >= 4 {
                        super::par::map(&candidates, |(_, cand, ..)| c.cache.validate_candidate_ref(cand, canon_ws))
                    } else {
                        candidates.iter().map(|(_, cand, ..)| c.cache.validate_candidate_ref(cand, canon_ws)).collect()
                    }
                };
                let mut invalidated: rustc_hash::FxHashSet<usize> = Default::default();
                let mut valid_hits: Vec<(usize, PrecomputedHit)> = Vec::with_capacity(candidates.len());
                for ((k, _, from_iface, iface_key, digests), entry_opt) in candidates.into_iter().zip(validated) {
                    let dep_invalid = self.layout.imports[k].iter().any(|&(j, _)| invalidated.contains(&j));
                    if dep_invalid || entry_opt.is_none() {
                        invalidated.insert(k);
                    } else {
                        valid_hits.push((k, PrecomputedHit { entry: entry_opt.unwrap(), from_iface, iface_key, digests }));
                    }
                }
                if !valid_hits.is_empty() {
                    changed = true;
                }
                self.publish_hit_batch(valid_hits);
                let mut deferred_misses: Vec<usize> = Vec::new();
                for k in misses {
                    if self.layout.imports[k].iter().any(|&(j, _)| invalidated.contains(&j)) {
                        deferred_misses.push(k);
                    } else {
                        changed = true;
                        self.uncached[k] = true;
                        self.uncached_count += 1;
                    }
                }
                if !invalidated.is_empty() {
                    allow_speculative_bulk = false;
                    for k in invalidated.into_iter().chain(deferred_misses) {
                        if self.lane.selected[k]
                            && !self.uncached[k]
                            && !self.lane.is_published(k)
                            && !self.lane.is_claimed(k)
                            && self.lane.unpublished_imports[k] == 0
                        {
                            self.lane.newly_ready.push(k);
                        }
                    }
                }
                continue;
            }
            // Fallback wave-by-wave lookup when any speculative candidate failed validation.
            self.ensure_source_paths(&ready);
            let imports: Vec<Vec<(usize, Option<crate::artifact::Hash>, Option<super::interface::ModuleDigests>, bool)>> = ready.iter()
                .map(|&k| self.layout.imports[k].iter().map(|&(j, _)| (j, self.published_artifact(j), self.published_digests(j), self.iface_hit[j])).collect()).collect();
            let (c, layout) = (self.cache.as_ref().expect("the user's cache"), self.layout);
            if !c.cache.stamps_loaded() && ready.len() >= 8 && c.cache.has_index_entries() {
                c.cache.preload_stamps(&self.canon_ws);
            }
            let module_keys = &self.module_keys;
            let source_paths = &self.source_paths;
            let canon_ws = &self.canon_ws;
            let lookup_one = |k: usize, imports: &[(usize, Option<crate::artifact::Hash>, Option<super::interface::ModuleDigests>, bool)]| {
                let module = module_keys[k].as_ref().expect("a selected module's module key");
                let (norm_src, real_src) = source_paths[k].as_ref().expect("source path resolved");
                let artifact = |j| imports.iter().find(|&&(i, _, _, _)| i == j).and_then(|&(_, hash, _, _)| hash);
                let dep_iface = imports.iter().any(|&(_, _, _, iface)| iface);
                let reject_stand_in = c.native_keys.get(&layout.names[k]).is_some_and(|nk| nk.starts_with("u:"))
                    && layout.oleans[k].is_none();
                let pref = (!reject_stand_in)
                    .then(|| c.preferred_stand_ins.get(&layout.names[k]))
                    .flatten();
                let try_lookup = |key: &crate::artifact::Hash| -> Option<super::user_cache::Entry> {
                    c.cache.lookup_in_precomputed(key, norm_src, real_src, canon_ws, c.leap_only, pref)
                        .filter(|entry| !(reject_stand_in && super::user_cache::stand_in(c.cache, entry)))
                };
                let trans_info = layout.imports[k].iter().map(|(j, flags)| {
                    let dep_md = imports.iter().find(|&&(i, _, _, _)| i == *j).and_then(|&(_, _, md, _)| md)?;
                    Some((
                        super::interface::ImportEdge {
                            module: &layout.names[*j],
                            public: flags.contains('p'),
                            all: flags.contains('a'),
                            meta: flags.contains('m'),
                        },
                        dep_md,
                    ))
                }).collect::<Option<Vec<_>>>().map(|edges| super::interface::compute_import_and_trans(layout.module[k], edges));
                let exact = if dep_iface {
                    None
                } else {
                    super::driver::cache_key(layout, module, c.set_hashes, k, artifact)
                        .and_then(|key| try_lookup(&key))
                };
                let (entry, from_iface, iface_key) = if let Some(e) = exact {
                    let ik = trans_info.as_ref().map(|(trace, _)| super::user_cache::UserCache::interface_key(module, layout.module[k], trace));
                    (e, false, ik)
                } else {
                    let (trace, _) = trans_info.as_ref()?;
                    let ik = super::user_cache::UserCache::interface_key(module, layout.module[k], trace);
                    let e = try_lookup(&ik)?;
                    (e, true, Some(ik))
                };
                let self_d = if k < layout.dep_end {
                    super::interface::SelfDigests::opaque(entry.artifact)
                } else {
                    entry.self_digests.unwrap_or_else(|| super::interface::SelfDigests::opaque(entry.artifact))
                };
                let trans_d = trans_info.map(|(_, t)| t).unwrap_or(super::interface::TransDigests {
                    pub_hash: [0; 32], meta_hash: [0; 32], all_hash: [0; 32], legacy_hash: [0; 32],
                });
                Some(PrecomputedHit { entry, from_iface, iface_key, digests: super::interface::ModuleDigests { self_d, trans_d } })
            };
            let entries: Vec<Option<PrecomputedHit>> = if ready.len() < 4 {
                ready.iter().zip(&imports).map(|(&k, imp)| lookup_one(k, imp)).collect()
            } else {
                super::par::map(&ready.iter().zip(&imports).collect::<Vec<_>>(), |&(&k, imp)| lookup_one(k, imp))
            };
            let mut hits_batch = Vec::new();
            for (k, hit) in ready.into_iter().zip(entries) {
                changed = true;
                if let Some(h) = hit {
                    hits_batch.push((k, h));
                } else {
                    self.uncached[k] = true;
                    self.uncached_count += 1;
                }
            }
            self.publish_hit_batch(hits_batch);
        }
    }

    /// Withdraw a published module whose restore/repack returned `Install::Stale`, marking `k` uncached so
    /// `publish_cached` does not re-publish the same stale entry, and cascade-withdrawing any unsettled published
    /// importers so they re-evaluate against `k`'s rebuilt artifact and digests.
    fn withdraw_stale_install(&mut self, k: usize) {
        self.ws_kernel_capture = None;
        if !self.uncached[k] {
            self.uncached[k] = true;
            self.uncached_count += 1;
        }
        let mut queue = std::collections::VecDeque::new();
        let mut seen = rustc_hash::FxHashSet::default();
        queue.push_back(k);
        seen.insert(k);
        while let Some(m) = queue.pop_front() {
            if self.cx.e.m.ws_kernel_preinstalled.contains(&(m as u32)) {
                self.fallback_from_ws_kernel_image();
            }
            for &d in &self.lane.importers[m] {
                if self.lane.is_published(d) && !self.is_kernel_settled(d) && seen.insert(d) {
                    queue.push_back(d);
                }
            }
            self.baseline_overrides[m] = None;
            self.baseline_consistent[m] = false;
            self.iface_hit[m] = false;
            self.iface_keys[m] = None;
            self.module_digests[m] = None;
            self.cached_from_user[m] = false;
            self.needs_verify[m] = false;
            self.published[m] = None;
            self.published_rows[m] = None;
            self.published_on_stand_ins[m] = None;
            if self.stripe.published(m) {
                self.stripe.unpublish(m);
            }
            self.lane.withdraw(m);
        }
    }

    /// Check whether a prefetched `iface_hit` module is stale (`None`), needs async kernel repacking (`Some(true)`),
    /// or can be installed directly without repacking (`Some(false)`).
    fn classify_async_repack(&self, k: usize, prefetched: &PrefetchedForRepack) -> Option<bool> {
        let m = &self.layout.names[k];
        let artifact = prefetched.artifact();
        if prefetched.verified() {
            if artifact.header != self.cx.artifacts.header(k, artifact.header.origin) {
                return None;
            }
            if !self.cx.artifacts.manifest_matches(k, artifact).unwrap_or_else(|e| panic!("{m}: {e}")) {
                if !self.iface_hit[k] || self.baseline_overrides[k].is_some() || self.cx.e.m.kernel.is_none() {
                    return None;
                }
                if prefetched.visibility()["unknown"].as_array().is_some_and(|names| !names.is_empty()) {
                    return None;
                }
                if self.cx.e.m.ws_kernel_preinstalled.contains(&(k as u32)) {
                    return None;
                }
                let is_stand_in = artifact.header.origin == crate::artifact::Origin::StandIn;
                if is_stand_in && !validate_stand_in_artifact_visibility(&self.cx.e.m, m, artifact, prefetched.visibility(), self.cx.reference.is_some()) {
                    return None;
                }
                return Some(true);
            }
        }
        Some(false)
    }

    /// Collect transitive kernel imports of `modules` in `kernel_replayed[frozen_count..] ∪ kernel_deferred`,
    /// preserving topological import order. The frozen prefix is downward-closed under imports, so the
    /// search only needs to visit modules outside that prefix, including deferred workspace sections.
    fn extra_imports_for(&self, modules: &[usize], frozen_count: usize) -> Vec<(crate::kernel::worker::NativeModule, crate::kernel::worker::SectionAt, bool)> {
        let tail = &self.cx.e.m.kernel_replayed[frozen_count.min(self.cx.e.m.kernel_replayed.len())..];
        let deferred = &self.cx.e.m.kernel_deferred;
        if (tail.is_empty() && deferred.is_empty()) || modules.is_empty() {
            return Vec::new();
        }
        let extra_set: rustc_hash::FxHashSet<usize> = tail.iter().chain(deferred.iter())
            .map(|&(index, _, _)| index as usize)
            .collect();
        let mut needed = rustc_hash::FxHashSet::default();
        let mut stack: Vec<usize> = modules.iter()
            .flat_map(|&mk| self.lane.imports[mk].iter().copied())
            .filter(|j| extra_set.contains(j))
            .collect();
        while let Some(j) = stack.pop() {
            if needed.insert(j as u32) {
                for &dep in &self.lane.imports[j] {
                    if extra_set.contains(&dep) && !needed.contains(&(dep as u32)) {
                        stack.push(dep);
                    }
                }
            }
        }
        if needed.is_empty() {
            return Vec::new();
        }
        tail.iter().chain(deferred).filter(|(index, _, _)| needed.contains(index))
            .map(|section| self.cx.artifacts.replay_section(self.cx.e.m.modules.as_ref().expect("the build's modules"), section)).collect()
    }

    /// Launch a wave of independent `needs_repack` modules concurrently on forked kernel-worker sessions.
    fn dispatch_repacks(&mut self, wave: Vec<PendingRepack>) {
        if wave.is_empty() {
            return;
        }
        // A repack writes the artifact again from its sections: a partial artifact's, once completed.
        let wave: Vec<PendingRepack> = wave.into_iter().map(|mut item| {
            item.prefetched = item.prefetched.into_whole();
            item
        }).collect();
        let t0 = std::time::Instant::now();
        self.flush_deferred_workspace_kernel();
        let _ = self.cx.e.m.with_live_kernel(|_| Ok(()));
        // Amortize a single `publish_frozen` across multi-module waves when new imports were replayed since the last freeze.
        self.maybe_publish_frozen(if wave.len() >= 2 { 1 } else { 16 });
        let cores = std::thread::available_parallelism().map_or(1, |n| n.get());
        let total_demand = self.active_lanes + self.in_flight_repacks.len() + wave.len();
        let threads = if total_demand <= 4 {
            (cores / total_demand.max(1)).clamp(1, 8)
        } else {
            1
        };

        struct Prepared {
            sock_name: String,
            extra_imports: Vec<(crate::kernel::worker::NativeModule, crate::kernel::worker::SectionAt, bool)>,
            native: crate::kernel::worker::NativeModule,
            provenance: crate::kernel::worker::Provenance,
            skip_indices: rustc_hash::FxHashSet<u32>,
        }
        let mut prepared = Vec::with_capacity(wave.len());
        for item in &wave {
            let k = item.k;
            let module = &self.layout.names[k];
            let artifact = item.prefetched.artifact();
            let is_stand_in = artifact.header.origin == crate::artifact::Origin::StandIn;
            let skip_indices = find_adopted_const_indices(&mut self.cx.e.m, module, artifact, is_stand_in);
            let native = self.cx.artifacts.native(k, self.cx.e.m.modules.as_ref().expect("the build's modules"));
            let provenance = if is_stand_in {
                crate::kernel::worker::Provenance::StandIn
            } else {
                crate::kernel::worker::Provenance::Source
            };
            self.kernels += 1;
            let sock_name = format!("leap-repack-{}-{k}-{}", std::process::id(), self.kernels);
            let (_ep, frozen_count) = self.cx.e.m.with_live_kernel(|kernel| kernel.fork_async(&sock_name, threads))
                .expect("repack uses live kernel")
                .unwrap_or_else(|e| panic!("{module}: open kernel repack session: {e}"));
            let extra_imports = self.extra_imports_for(&[k], frozen_count);
            prepared.push(Prepared { sock_name, extra_imports, native, provenance, skip_indices });
        }

        let results: Vec<Result<crate::kernel::worker::RepackSession, String>> = if wave.len() == 1 {
            let p = prepared.into_iter().next().unwrap();
            let bytes = wave[0].prefetched.artifact().section_lazy(Section::Constants)
                .unwrap_or_else(|e| panic!("{}: {e}", self.layout.names[wave[0].k]));
            let packet = encode_repack_packet(bytes, &p.skip_indices);
            vec![crate::kernel::worker::BuildKernel::start_repack_session(&p.sock_name, &p.extra_imports, p.native, packet, p.provenance)]
        } else {
            let workers = cores.min(8).min(wave.len());
            let mut out: Vec<Option<Result<crate::kernel::worker::RepackSession, String>>> = (0..wave.len()).map(|_| None).collect();
            let next = std::sync::atomic::AtomicUsize::new(0);
            let out_mutex = std::sync::Mutex::new(&mut out);
            let wave_ref = &wave;
            let prep_ref = &prepared;
            let names_ref = &self.layout.names;
            std::thread::scope(|s| {
                let mut handles = Vec::with_capacity(workers);
                for _ in 0..workers {
                    let next = &next;
                    let out_mutex = &out_mutex;
                    handles.push(s.spawn(move || loop {
                        let i = next.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                        if i >= wave_ref.len() {
                            return;
                        }
                        let p = &prep_ref[i];
                        let bytes = wave_ref[i].prefetched.artifact().section_lazy(Section::Constants)
                            .unwrap_or_else(|e| panic!("{}: {e}", names_ref[wave_ref[i].k]));
                        let packet = encode_repack_packet(bytes, &p.skip_indices);
                        let res = crate::kernel::worker::BuildKernel::start_repack_session(
                            &p.sock_name, &p.extra_imports, p.native.clone(), packet, p.provenance,
                        );
                        out_mutex.lock().unwrap()[i] = Some(res);
                    }));
                }
                for h in handles {
                    h.join().unwrap_or_else(|p| std::panic::resume_unwind(p));
                }
            });
            out.into_iter().map(|r| r.expect("repack dispatch slot")).collect()
        };

        let started_at = std::time::Instant::now();
        self.repack_stats.3 += t0.elapsed().as_millis() as u64;
        for (item, res) in wave.into_iter().zip(results) {
            match res {
                Ok(session) => {
                    self.in_flight_repacks.insert(item.k, InFlightRepack {
                        old_hash: item.old_hash,
                        row: item.row,
                        prefetched: item.prefetched,
                        warm_zygote: item.warm_zygote,
                        started_at,
                        session,
                    });
                }
                Err(err) => {
                    eprintln!("{}: kernel repack failed, rebuilding from source: {err}", self.layout.names[item.k]);
                    self.withdraw_stale_install(item.k);
                }
            }
        }
    }

    /// Complete any in-flight parallel kernel repacks whose sessions have finished checking, installing their
    /// repacked artifacts lazily into the zygote and unlocking downstream modules immediately.
    pub(super) fn poll_repacks(&mut self) -> bool {
        if self.in_flight_repacks.is_empty() {
            return false;
        }
        let mut ready_ks: Vec<usize> = self.in_flight_repacks.iter()
            .filter(|(_, r)| r.session.is_ready())
            .map(|(&k, _)| k)
            .collect();
        if ready_ks.is_empty() {
            return false;
        }
        ready_ks.sort_unstable();
        let installed_before = self.installed_count;
        let mut installed_elab = false;
        let mut installed_kernel = false;
        for k in ready_ks {
            let item = self.in_flight_repacks.remove(&k).expect("ready repack");
            let m = self.layout.names[k].clone();
            let elapsed_ms = item.started_at.elapsed().as_millis() as u64;
            match item.session.finish() {
                Ok((new_kernel_hash, new_kernel_bytes)) => {
                    let new_hash = {
                        let art = item.prefetched.artifact();
                        let header = self.cx.artifacts.header(k, art.header.origin);
                        let new_manifest = self.cx.artifacts.manifest_refs(k);
                        let mut sections: Vec<(Section, &[u8])> = vec![
                            (Section::Constants, art.section(Section::Constants).unwrap_or_else(|e| panic!("{m}: {e}"))),
                            (Section::Records, art.section(Section::Records).unwrap_or_else(|e| panic!("{m}: {e}"))),
                            (Section::Module, art.section(Section::Module).unwrap_or_else(|e| panic!("{m}: {e}"))),
                            (Section::Kernel, &new_kernel_bytes),
                        ];
                        for sec_kind in [Section::Entries, Section::ColdEntries, Section::Ir] {
                            if let Ok(bytes) = art.section(sec_kind) {
                                sections.push((sec_kind, bytes));
                            }
                        }
                        crate::artifact::store_refs(&self.cx.artifacts.dir, &header, &new_manifest, &sections)
                            .unwrap_or_else(|e| output::fatal(format_args!("store repacked artifact for {m} in {}", self.cx.artifacts.dir.display()), e))
                    };
                    let new_artifact = Artifact::open(&self.cx.artifacts.dir, &new_hash)
                        .unwrap_or_else(|e| panic!("{m}: opening repacked artifact: {e}"));
                    let (_, _, stored_k_hash) = new_artifact.place(Section::Kernel).unwrap_or_else(|e| panic!("{m}: {e}"));
                    debug_assert_eq!(stored_k_hash, new_kernel_hash);

                    let start = (crate::instr::count_with_workers(), crate::instr::cycles_with_workers());
                    let defer_kernel = self.defer_workspace_kernel() && k >= self.layout.dep_end;
                    let all_imports_held = self.lane.imports[k].iter().all(|&j| j < self.layout.deps || self.held.present[j]);
                    match item.prefetched {
                        PrefetchedForRepack::Full(mut pf) if all_imports_held => {
                            pf.artifact = new_artifact;
                            pf.verified = false;
                            let (install, _) = self.stripe.install_prefetched(
                                self.cx, self.layout, k, &item.row, &new_hash, pf, self.held,
                                false, defer_kernel, item.warm_zygote, false,
                            );
                            if install == Install::Stale {
                                self.withdraw_stale_install(k);
                                continue;
                            }
                            let _ = self.on_repacked(k, item.old_hash, new_hash, &item.row);
                            if install == Install::Installed {
                                if item.warm_zygote {
                                    self.warm_restored_parsers(&m);
                                }
                                if let Some(trace) = &mut self.trace {
                                    let unit = serde_json::json!({"unit": format!("{m}/restore"), "module": m, "stage": "restore",
                                        "instructions": delta(crate::instr::count_with_workers(), start.0), "cycles": delta(crate::instr::cycles_with_workers(), start.1),
                                        "after": [format!("{m}/write")], "resource": "zygote"});
                                    std::io::Write::write_all(trace, output::trace_line(unit).as_bytes()).required("write", || self.root.join("zygote.jsonl"));
                                }
                                installed_elab = true;
                                self.installed_count += 1;
                                self.info_dirty = true;
                            }
                            self.settled[k] = true;
                            if !defer_kernel && install == Install::Installed {
                                self.note_non_target_kernel_install(k);
                            }
                        }
                        other => {
                            let rpf = match other {
                                PrefetchedForRepack::RepackOnly(mut r) => {
                                    r.artifact = new_artifact;
                                    r.verified = false;
                                    r
                                }
                                PrefetchedForRepack::Full(p) => PrefetchedRepack {
                                    artifact: new_artifact,
                                    verified: false,
                                    output: RepackModuleData {
                                        visibility: p.output.visibility,
                                        partial_axioms: p.output.partial_axioms,
                                        self_digests: p.output.self_digests,
                                    },
                                },
                            };
                            let Some(mapped_mod) = self.stripe.install_repack_only(
                                self.cx, self.layout, k, &item.row, &new_hash, rpf, false, defer_kernel,
                            ) else {
                                self.withdraw_stale_install(k);
                                continue;
                            };
                            let updated = self.on_repacked(k, item.old_hash, new_hash, &item.row);
                            self.published_rows[k] = Some(updated);
                            self.repack_settled[k] = Some(RepackSettled {
                                store: self.cx.artifacts.dir.clone(),
                                hash: new_hash,
                                mapped_mod,
                            });
                            installed_kernel = true;
                            if !defer_kernel {
                                self.note_non_target_kernel_install(k);
                            }
                        }
                    }
                    self.repack_stats.0 += 1;
                    self.repack_stats.1 += elapsed_ms;
                    self.repack_stats.2 = self.repack_stats.2.max(elapsed_ms);
                }
                Err(err) => {
                    eprintln!("{m}: kernel repack failed, rebuilding from source: {err}");
                    self.withdraw_stale_install(k);
                }
            }
        }
        self.install_stamp = (u64::MAX, 0);
        let remaining = self.remaining_unpublished();
        self.finish_install_housekeeping(installed_elab, installed_kernel, installed_before, false, remaining, false);
        true
    }

    pub(super) fn has_in_flight_repacks(&self) -> bool {
        !self.in_flight_repacks.is_empty()
    }

    pub(super) fn repack_fds(&self) -> Vec<std::os::fd::RawFd> {
        self.in_flight_repacks.values().map(|r| r.session.fd()).collect()
    }

    pub(super) fn set_active_lanes(&mut self, active: usize) {
        self.active_lanes = active;
    }

    fn note_non_target_kernel_install(&mut self, k: usize) {
        if let Some(cap) = self.ws_kernel_capture.as_mut()
            && !cap.started
            && cap.cached_prefix_only
            && !cap.target_set.contains(&k)
            && !cap.base_entries.iter().any(|e| e.index == k as u32)
        {
            cap.started = true;
            cap.defer_non_targets = false;
        }
    }

    fn finish_install_housekeeping(&mut self, installed_elab: bool, installed_kernel: bool, installed_before: usize, paused: bool, remaining: usize, needed_targets_ready: bool) {
        if self.ws_kernel_fallback.is_some() && !self.has_reachable_ws_preinstalled() {
            self.ws_kernel_fallback = None;
        }
        // The restored terms stay in the file the lanes map; their pages are the page cache's.
        let mut restaged_heap = self.poll_restages();
        if !paused && self.in_flight_repacks.is_empty() {
            self.try_capture_dep_boundary();
            self.try_capture_ws_kernel_image_inner(false, needed_targets_ready);
        }
        if installed_elab || installed_kernel {
            self.cx.e.m.st.ex.release_file_pages();
            self.restage_kernel(remaining);
            if remaining > 0 && !paused {
                self.maybe_publish_frozen(16);
            }
        }
        self.cx.artifacts.clear_dep_vis();
        if installed_elab && remaining > 1 {
            restaged_heap |= self.restage_simp();
            restaged_heap |= self.restage_inst();
        }
        if self.info_dirty {
            self.cx.e.m.info.prepare_for_fork(&self.cx.e.m.st.names);
            self.info_dirty = false;
        }
        if installed_elab && self.installed_count / 64 > installed_before / 64 {
            crate::elab::lean_meta::release_image_pages(&mut self.cx.e);
            self.cx.e.m.st.ex.release_file_pages();
            self.cx.e.m.env.release_mapped_pages();
        }
        if installed_elab && self.installed_count / 200 > installed_before / 200 {
            // Only named parsers need their token and syntax information across forks.
            self.cx.ps.g.retain_decl_infos();
            if !restaged_heap {
                crate::elab::return_freed_memory();
            }
        }
        if installed_elab && std::env::var_os("LEAP_ZYGOTE_MEM_STATS").is_some()
            && self.installed_count / 100 > installed_before / 100
        {
            let anon_kib = fs::read_to_string("/proc/self/status").ok()
                .and_then(|s| s.lines().find_map(|l| l.strip_prefix("RssAnon:")?.split_whitespace().next()?.parse::<u64>().ok()))
                .unwrap_or(0);
            let closures = self.cx.e.m.modules.as_ref().map_or(0, |m| m.closures_len());
            let renamed: usize = self.cx.renamed.values().map(Vec::len).sum();
            let (export_mods, export_entries) = self.cx.export.module_stats();
            eprintln!(
                "[zygote-mem] installed={} RssAnon={} MiB | {} | env_consts={} mapped_mods={} names={} closures={} renamed={} export_mods={}({}) learned={} parsers={}",
                self.installed_count, anon_kib / 1024, self.cx.e.m.info.mem_stats(),
                self.cx.e.m.env.len(), self.cx.e.m.env.mapped_count(), self.cx.e.m.st.names.len(),
                closures, renamed, export_mods, export_entries,
                self.learned.len(), self.parser_reports.len(),
            );
        }
    }

    fn install_batch_item(
        &mut self,
        item: BatchItem,
        prefetched: Option<PrefetchedForRepack>,
        warm_zygote: bool,
        repack_wave: &mut Vec<PendingRepack>,
        installed_elab: &mut bool,
        installed_kernel: &mut bool,
    ) -> bool {
        let k = item.k;
        if !self.lane.is_published(k) {
            return false;
        }
        match item.mode {
            BatchMode::UpgradeElab => {
                if self.lane.imports[k].iter().any(|&j| !self.settled[j]) {
                    self.published_rows[k] = Some(item.row);
                    return false;
                }
                let Some(rs) = self.repack_settled[k].take() else {
                    return false;
                };
                let Some(PrefetchedForRepack::Full(pf)) = prefetched else {
                    self.repack_settled[k] = Some(rs);
                    self.published_rows[k] = Some(item.row);
                    return false;
                };
                let start = (crate::instr::count_with_workers(), crate::instr::cycles_with_workers());
                let install = self.stripe.upgrade_repack_settled(
                    self.cx, self.layout, k, &item.row, rs.mapped_mod, pf, self.held, warm_zygote,
                );
                if install == Install::Installed {
                    let m = self.layout.names[k].clone();
                    if warm_zygote {
                        self.warm_restored_parsers(&m);
                    }
                    if let Some(trace) = &mut self.trace {
                        let unit = serde_json::json!({"unit": format!("{m}/restore"), "module": m, "stage": "restore",
                            "instructions": delta(crate::instr::count_with_workers(), start.0), "cycles": delta(crate::instr::cycles_with_workers(), start.1),
                            "after": [format!("{m}/write")], "resource": "zygote"});
                        std::io::Write::write_all(trace, output::trace_line(unit).as_bytes()).required("write", || self.root.join("zygote.jsonl"));
                    }
                    *installed_elab = true;
                    self.installed_count += 1;
                    self.info_dirty = true;
                    self.settled[k] = true;
                    true
                } else {
                    self.repack_settled[k] = Some(rs);
                    self.published_rows[k] = Some(item.row);
                    false
                }
            }
            BatchMode::RepackOnly => {
                if self.lane.imports[k].iter().any(|&j| !self.is_kernel_settled(j)) {
                    self.published_rows[k] = Some(item.row);
                    return false;
                }
                let Some(hash) = item.hash else {
                    // Failed module (no artifact): settle as Install::Left without withdrawing, matching BatchMode::Full.
                    self.settled[k] = true;
                    return false;
                };
                let defer_kernel = self.defer_workspace_kernel() && k >= self.layout.dep_end;
                let Some(pf) = prefetched else {
                    self.withdraw_stale_install(k);
                    return false;
                };
                if self.iface_hit[k] && self.baseline_overrides[k].is_none() && self.cx.e.m.kernel.is_some() {
                    match self.classify_async_repack(k, &pf) {
                        None => {
                            self.withdraw_stale_install(k);
                            return false;
                        }
                        Some(true) => {
                            repack_wave.push(PendingRepack { k, old_hash: hash, row: item.row, prefetched: pf, warm_zygote });
                            return false;
                        }
                        Some(false) => {}
                    }
                }
                let PrefetchedForRepack::RepackOnly(rpf) = pf else {
                    unreachable!("RepackOnly batch item always prefetches RepackOnly");
                };
                let Some(mapped_mod) = self.stripe.install_repack_only(
                    self.cx, self.layout, k, &item.row, &hash, rpf, item.from_user_cache, defer_kernel,
                ) else {
                    self.withdraw_stale_install(k);
                    return false;
                };
                let updated = self.clear_iface_hit_if_exact(k, &item.row);
                self.published_rows[k] = Some(updated);
                self.repack_settled[k] = Some(RepackSettled { store: item.store, hash, mapped_mod });
                *installed_kernel = true;
                if !defer_kernel {
                    self.note_non_target_kernel_install(k);
                }
                true
            }
            BatchMode::Full => {
                if self.lane.imports[k].iter().any(|&j| !self.settled[j]) {
                    self.published_rows[k] = Some(item.row);
                    return false;
                }
                let start = (crate::instr::count_with_workers(), crate::instr::cycles_with_workers());
                let defer_kernel = self.defer_workspace_kernel() && k >= self.layout.dep_end;
                if self.iface_hit[k] && self.baseline_overrides[k].is_none() && self.cx.e.m.kernel.is_some()
                    && let Some(hash) = item.hash
                {
                    let Some(pf) = prefetched else {
                        self.withdraw_stale_install(k);
                        return false;
                    };
                    match self.classify_async_repack(k, &pf) {
                        None => {
                            self.withdraw_stale_install(k);
                            return false;
                        }
                        Some(true) => {
                            repack_wave.push(PendingRepack { k, old_hash: hash, row: item.row, prefetched: pf, warm_zygote });
                            return false;
                        }
                        Some(false) => {
                            let PrefetchedForRepack::Full(full_pf) = pf else {
                                unreachable!("Full batch item always prefetches Full");
                            };
                            let (install, repacked) = self.stripe.install_prefetched(
                                self.cx, self.layout, k, &item.row, &hash, full_pf, self.held,
                                item.from_user_cache, defer_kernel, warm_zygote, false,
                            );
                            if install == Install::Stale {
                                self.withdraw_stale_install(k);
                                return false;
                            }
                            if let Some(new_hash) = repacked {
                                let _ = self.on_repacked(k, hash, new_hash, &item.row);
                            } else if install == Install::Installed {
                                let _ = self.clear_iface_hit_if_exact(k, &item.row);
                            }
                            if install == Install::Installed {
                                let m = self.layout.names[k].clone();
                                if warm_zygote {
                                    self.warm_restored_parsers(&m);
                                }
                                if let Some(trace) = &mut self.trace {
                                    let unit = serde_json::json!({"unit": format!("{m}/restore"), "module": m, "stage": "restore",
                                        "instructions": delta(crate::instr::count_with_workers(), start.0), "cycles": delta(crate::instr::cycles_with_workers(), start.1),
                                        "after": [format!("{m}/write")], "resource": "zygote"});
                                    std::io::Write::write_all(trace, output::trace_line(unit).as_bytes()).required("write", || self.root.join("zygote.jsonl"));
                                }
                                *installed_elab = true;
                                self.installed_count += 1;
                                self.info_dirty = true;
                            }
                            self.settled[k] = true;
                            if !defer_kernel && install == Install::Installed {
                                self.note_non_target_kernel_install(k);
                            }
                            return install == Install::Installed;
                        }
                    }
                }
                let (install, repacked) = match (item.hash, prefetched) {
                    (Some(hash), Some(PrefetchedForRepack::Full(full_pf))) => {
                        self.stripe.install_prefetched(self.cx, self.layout, k, &item.row, &hash, full_pf, self.held, item.from_user_cache, defer_kernel, warm_zygote, self.iface_hit[k])
                    }
                    _ => (Install::Left, None),
                };
                if install == Install::Stale {
                    self.withdraw_stale_install(k);
                    return false;
                }
                if install == Install::Installed && self.baseline_overrides[k].is_some() {
                    self.cx.artifacts.set_baseline_override(k);
                }
                if let (Some(old_hash), Some(new_hash)) = (item.hash, repacked) {
                    let _ = self.on_repacked(k, old_hash, new_hash, &item.row);
                } else if install == Install::Installed {
                    let _ = self.clear_iface_hit_if_exact(k, &item.row);
                }
                if install == Install::Installed {
                    let m = self.layout.names[k].clone();
                    if warm_zygote {
                        self.warm_restored_parsers(&m);
                    }
                    if let Some(trace) = &mut self.trace {
                        let unit = serde_json::json!({"unit": format!("{m}/restore"), "module": m, "stage": "restore",
                            "instructions": delta(crate::instr::count_with_workers(), start.0), "cycles": delta(crate::instr::cycles_with_workers(), start.1),
                            "after": [format!("{m}/write")], "resource": "zygote"});
                        std::io::Write::write_all(trace, output::trace_line(unit).as_bytes()).required("write", || self.root.join("zygote.jsonl"));
                    }
                    *installed_elab = true;
                    self.installed_count += 1;
                    self.info_dirty = true;
                }
                self.settled[k] = true;
                if !defer_kernel && install == Install::Installed {
                    self.note_non_target_kernel_install(k);
                }
                install == Install::Installed
            }
        }
    }

    /// Install the modules published since, in build order, that a module still unpublished imports, directly or not.
    /// Once a lane's module is published, its process is about to end and its lane to fork again: install stops after
    /// the module it restored then, and the next pass goes on from there, so that no lane waits for a pass of restores.
    pub(super) fn install(&mut self, leaving_reaped: &mut dyn FnMut() -> bool) -> bool {
        self.poll_repacks();
        // Nothing turned published, unpublished or missing from the user's cache since the last pass: nothing new to install.
        let exact_repack = self.has_pending_exact_repack();
        let stamp = (self.lane.changes, self.uncached_count);
        if !exact_repack && stamp == self.install_stamp { return false; }
        self.install_stamp = stamp;
        let remaining = self.remaining_unpublished();
        if remaining == 0 && !exact_repack {
            return false;
        }
        let n = self.layout.names.len();
        let has_cache = self.cache.is_some();
        let mut needed_elab = vec![false; n];
        let mut needed_repack = vec![false; n];
        let mut may_be_needed = vec![false; n];
        for d in (self.layout.deps..n).rev() {
            if !self.lane.selected[d] {
                continue;
            }
            let to_elab = !self.lane.is_published(d) && (!has_cache || self.uncached[d] || self.unrecorded[d]);
            if needed_elab[d] || to_elab {
                for &j in &self.lane.imports[d] {
                    needed_elab[j] = true;
                }
            }
            if may_be_needed[d] || !self.lane.is_published(d) {
                for &j in &self.lane.imports[d] {
                    may_be_needed[j] = true;
                }
            }
            let to_repack = self.exact_required[d] && self.lane.is_published(d) && self.iface_hit[d];
            if to_repack {
                needed_repack[d] = true;
            }
            if needed_repack[d] {
                for &j in &self.lane.imports[d] {
                    needed_repack[j] = true;
                }
            }
        }
        let remaining_source = (self.layout.deps..n)
            .filter(|&k| self.lane.selected[k] && !self.lane.is_published(k) && self.layout.oleans[k].is_none())
            .count();
        let warm_zygote = remaining_source > 1 && !self.is_remaining_chain();
        let installed_before = self.installed_count;
        let mut installed_elab = false;
        let mut installed_kernel = false;
        let mut paused = false;
        let cores = std::thread::available_parallelism().map_or(1, |n| n.get());
        let max_repacks = if available_memory() < ADMISSION_MARGIN {
            2
        } else {
            cores.saturating_sub(self.active_lanes / 2).clamp(2, cores.max(2))
        };
        let mut repack_slots = max_repacks.saturating_sub(self.in_flight_repacks.len());
        let mut deferred_repack = false;
        let mut deferred_for_ws_capture = false;
        // Collect ready published modules in topological order for this pass so verification and section
        // parsing can be pipelined across a bounded worker pool ahead of the serial install loop.
        let mut planned_full = self.settled.clone();
        let mut planned_repack: Vec<bool> = (0..n).map(|j| self.is_kernel_settled(j)).collect();
        // When capturing a cached workspace prefix, hold off installing non-target modules (e.g. newly built
        // edited modules) until the cached prefix settles and triggers `StartWriteImage`, so the captured image
        // never embeds an edited module that would block reuse on the next edit. Never hold non-targets behind
        // an in-flight background dependency kernel image write.
        let hold_non_targets = !output::skip_cache_writes() && should_hold_non_targets_for_ws_capture(
            &mut self.ws_kernel_capture,
            self.pending_dep_write.is_some(),
            |k| self.lane.is_published(k),
            |k| needed_elab[k] || needed_repack[k],
            |k| may_be_needed[k],
            |k| planned_repack[k],
            MIN_WS_KERNEL_IMAGE_MODULES,
        );
        let mut batch: Vec<BatchItem> = Vec::new();
        let mut skipped_published: Vec<usize> = Vec::new();
        for k in self.layout.deps..n {
            if self.settled[k] || !self.lane.is_published(k) || self.in_flight_repacks.contains_key(&k) { continue; }
            let mode = if self.repack_settled[k].is_some() {
                if !needed_elab[k] { continue; }
                BatchMode::UpgradeElab
            } else if needed_elab[k] || (needed_repack[k] && (self.baseline_overrides[k].is_some() || self.cx.e.m.kernel.is_none())) {
                BatchMode::Full
            } else if needed_repack[k] {
                BatchMode::RepackOnly
            } else {
                continue;
            };
            if hold_non_targets
                && mode != BatchMode::UpgradeElab
                && self.ws_kernel_capture.as_ref().is_some_and(|c| !c.target_set.contains(&k))
            {
                deferred_for_ws_capture = true;
                continue;
            }
            let imports_ready = match mode {
                BatchMode::Full | BatchMode::UpgradeElab => self.lane.imports[k].iter().all(|&j| planned_full[j]),
                BatchMode::RepackOnly => self.lane.imports[k].iter().all(|&j| planned_repack[j]),
            };
            if !imports_ready {
                if self.lane.imports[k].iter().all(|&j| self.lane.is_published(j)) {
                    skipped_published.push(k);
                }
                continue;
            }
            let likely_repack = mode != BatchMode::UpgradeElab
                && self.iface_hit[k]
                && self.baseline_overrides[k].is_none()
                && !self.baseline_consistent[k]
                && self.cx.e.m.kernel.is_some();
            if likely_repack {
                if repack_slots == 0 {
                    deferred_repack = true;
                    continue;
                }
                repack_slots -= 1;
            }
            let row = self.published_rows[k].take()
                .unwrap_or_else(|| self.stripe.load(k, false).expect("a published module's checkpoint"));
            let (hash, store, from_user_cache, needs_verify) = if mode == BatchMode::UpgradeElab {
                let rs = self.repack_settled[k].as_ref().expect("repack_settled");
                (Some(rs.hash), rs.store.clone(), false, false)
            } else {
                let hash = self.baseline_overrides[k].or_else(|| {
                    row.get("artifact").and_then(|v| v.as_str()).map(|hex| crate::artifact::of_hex(hex).expect("an artifact hash"))
                });
                let from_user_cache = self.cached_from_user[k] || self.baseline_overrides[k].is_some();
                let store = if from_user_cache {
                    self.cache.as_ref().expect("user cache").cache.store().to_path_buf()
                } else {
                    self.cx.artifacts.dir.clone()
                };
                (hash, store, from_user_cache, self.needs_verify[k] || self.baseline_overrides[k].is_some())
            };
            if !likely_repack {
                match mode {
                    BatchMode::Full | BatchMode::UpgradeElab => {
                        planned_full[k] = true;
                        planned_repack[k] = true;
                    }
                    BatchMode::RepackOnly => {
                        planned_repack[k] = true;
                    }
                }
            }
            batch.push(BatchItem { k, mode, row, hash, store, from_user_cache, needs_verify });
        }

        let empty_held_batch = hold_non_targets && batch.is_empty();
        if empty_held_batch
            && let Some(cap) = self.ws_kernel_capture.as_mut()
        {
            cap.defer_non_targets = false;
        }
        let mut repack_wave: Vec<PendingRepack> = Vec::new();
        if batch.len() < 4 {
            let mut verify_buf: Option<Vec<u8>> = None;
            let mut iter = batch.into_iter();
            while let Some(item) = iter.next() {
                let prefetched = item.hash.map(|hash| {
                    let verify = if item.needs_verify {
                        Verify::WithBuf(verify_buf.get_or_insert_with(|| vec![0u8; crate::artifact::VERIFY_BUF]).as_mut_slice())
                    } else {
                        Verify::Skip
                    };
                    match item.mode {
                        BatchMode::RepackOnly => PrefetchedForRepack::RepackOnly(
                            prefetch_repack_artifact(&item.store, &self.layout.names[item.k], &hash, verify),
                        ),
                        BatchMode::Full | BatchMode::UpgradeElab => PrefetchedForRepack::Full(
                            prefetch_artifact(&item.store, &self.layout.names[item.k], &hash, verify),
                        ),
                    }
                });
                let did_install = self.install_batch_item(
                    item, prefetched, warm_zygote, &mut repack_wave, &mut installed_elab, &mut installed_kernel,
                );
                if did_install && (leaving_reaped() || self.a_lane_finished()) {
                    self.install_stamp = (u64::MAX, 0);
                    paused = true;
                    for rem in iter {
                        if self.lane.is_published(rem.k) {
                            self.published_rows[rem.k] = Some(rem.row);
                        }
                    }
                    break;
                }
            }
        } else {
            // Bounded-buffer parallel full cryptographic verification + section prefetch.
            let window: usize = if remaining_source <= 1 { 4 } else { 8 };
            let workers = std::thread::available_parallelism().map_or(4, |n| n.get()).min(window).min(batch.len());
            let total = batch.len();
            let slots: Vec<Option<Option<PrefetchedForRepack>>> = (0..window).map(|_| None).collect();
            struct Shared {
                next_produce: usize,
                next_consume: usize,
                cancel: bool,
                slots: Vec<Option<Option<PrefetchedForRepack>>>,
            }
            let shared = std::sync::Mutex::new(Shared { next_produce: 0, next_consume: 0, cancel: false, slots });
            let cv = std::sync::Condvar::new();
            let batch_ref = &batch;
            let names_ref = &self.layout.names;

            std::thread::scope(|s| {
                let mut handles = Vec::with_capacity(workers);
                for _ in 0..workers {
                    let shared = &shared;
                    let cv = &cv;
                    handles.push(s.spawn(move || {
                        let mut buf = vec![0u8; crate::artifact::VERIFY_BUF];
                        loop {
                            let idx = {
                                let mut g = shared.lock().unwrap();
                                loop {
                                    if g.cancel || g.next_produce >= total {
                                        return;
                                    }
                                    if g.next_produce - g.next_consume < window {
                                        let i = g.next_produce;
                                        g.next_produce += 1;
                                        break i;
                                    }
                                    g = cv.wait(g).unwrap();
                                }
                            };
                            let item = &batch_ref[idx];
                            let prefetched = item.hash.map(|hash| {
                                let verify = if item.needs_verify {
                                    Verify::WithBuf(&mut buf)
                                } else {
                                    Verify::Skip
                                };
                                match item.mode {
                                    BatchMode::RepackOnly => PrefetchedForRepack::RepackOnly(
                                        prefetch_repack_artifact(&item.store, &names_ref[item.k], &hash, verify),
                                    ),
                                    BatchMode::Full | BatchMode::UpgradeElab => PrefetchedForRepack::Full(
                                        prefetch_artifact(&item.store, &names_ref[item.k], &hash, verify),
                                    ),
                                }
                            });
                            let mut g = shared.lock().unwrap();
                            if g.cancel {
                                return;
                            }
                            g.slots[idx % window] = Some(prefetched);
                            cv.notify_all();
                        }
                    }));
                }

                let phase_start = std::time::Instant::now();
                let mut last_phase_report = phase_start;
                for (idx, item) in batch.iter().enumerate() {
                    let prefetched = {
                        let mut g = shared.lock().unwrap();
                        loop {
                            if let Some(val) = g.slots[idx % window].take() {
                                g.next_consume = idx + 1;
                                cv.notify_all();
                                break val;
                            }
                            g = cv.wait(g).unwrap();
                        }
                    };
                    let owned = BatchItem {
                        k: item.k,
                        mode: item.mode,
                        row: item.row.clone(),
                        hash: item.hash,
                        store: item.store.clone(),
                        from_user_cache: item.from_user_cache,
                        needs_verify: item.needs_verify,
                    };
                    let did_install = self.install_batch_item(
                        owned, prefetched, warm_zygote, &mut repack_wave, &mut installed_elab, &mut installed_kernel,
                    );
                    if (idx + 1) & 15 == 0
                        && last_phase_report.elapsed() >= std::time::Duration::from_secs(2)
                    {
                        last_phase_report = std::time::Instant::now();
                        self.emit_phase_progress("restore", idx + 1, total);
                    }
                    if did_install && (leaving_reaped() || self.a_lane_finished()) {
                        self.install_stamp = (u64::MAX, 0);
                        paused = true;
                        let mut g = shared.lock().unwrap();
                        g.cancel = true;
                        for slot in &mut g.slots { *slot = None; }
                        cv.notify_all();
                        for rem in &batch[idx + 1..] {
                            if self.lane.is_published(rem.k) {
                                self.published_rows[rem.k] = Some(rem.row.clone());
                            }
                        }
                        break;
                    }
                }
                for h in handles {
                    h.join().unwrap_or_else(|p| std::panic::resume_unwind(p));
                }
            });
        }
        if !repack_wave.is_empty() {
            self.dispatch_repacks(repack_wave);
        }
        let newly_installable = skipped_published.iter().any(|&k| {
            self.lane.is_published(k)
                && if needed_elab[k] {
                    !self.settled[k] && self.lane.imports[k].iter().all(|&j| self.settled[j])
                } else {
                    !self.is_kernel_settled(k) && self.lane.imports[k].iter().all(|&j| self.is_kernel_settled(j))
                }
        });
        let withdrew = (self.lane.changes, self.uncached_count) != stamp;
        let deferred_ready = deferred_repack && self.in_flight_repacks.is_empty();
        if deferred_repack || newly_installable || withdrew || deferred_for_ws_capture {
            self.install_stamp = (u64::MAX, 0);
        }
        let needed_targets_ready = deferred_for_ws_capture
            && self.ws_kernel_capture.as_ref().is_some_and(|c| {
                !c.started
                    && c.cached_prefix_only
                    && !c.target_indices.iter().any(|&k| (needed_elab[k] || needed_repack[k]) && !self.is_kernel_settled(k))
            });
        self.finish_install_housekeeping(installed_elab, installed_kernel, installed_before, paused, remaining, needed_targets_ready);
        let ws_capture_unblocked = deferred_for_ws_capture
            && (empty_held_batch
                || self.ws_kernel_capture.as_ref().is_none_or(|c| {
                    c.started
                        || !c.defer_non_targets
                        || !c.target_indices.iter().any(|&k| (needed_elab[k] || needed_repack[k]) && !self.is_kernel_settled(k))
                }));
        paused || newly_installable || withdrew || deferred_ready || ws_capture_unblocked
    }

    /// Whether a retired predecessor kernel worker is still alive (draining lingering sessions).
    pub(super) fn has_retired_kernel(&mut self) -> bool {
        self.cx.e.m.kernel.as_mut().is_some_and(|k| k.has_retired_alive())
    }

    /// Poll any in-flight asynchronous restages (`kernel`, `simp`, `inst`) and swap completed files into the zygote
    /// without blocking lane dispatch. Returns `true` if `return_freed_memory()` was already called.
    pub(super) fn poll_restages(&mut self) -> bool {
        let mut reclaimed = false;
        if let Some(res) = self.cx.e.m.with_live_kernel(|kernel| kernel.drain_ready()) {
            res.unwrap_or_else(|e| panic!("zygote kernel import failed: {e}"));
        }
        if self.pending_dep_write.as_ref().is_some_and(|w| w.progress().is_done(&mut self.cx.e.m.kernel)) {
            let dep_write = self.pending_dep_write.take().unwrap();
            dep_write.finish(&mut self.cx.e.m.kernel);
        }
        if let Some(pending) = &self.pending_kernel_restage {
            let current_pid = self.cx.e.m.kernel.as_ref().and_then(|k| k.worker_pid());
            let err_path = pending.image.with_extension("err");
            if current_pid != Some(pending.worker_pid) {
                let pending = self.pending_kernel_restage.take().unwrap();
                pending.cleanup();
            } else if err_path.exists() {
                output::check();
                let pending = self.pending_kernel_restage.take().unwrap();
                let msg = fs::read_to_string(&err_path).unwrap_or_else(|_| "unknown error".into());
                pending.cleanup();
                if !output::skip_cache_writes() { output::cache_failure(&pending.image, msg); }
            } else if pending.image.exists() {
                let pending = self.pending_kernel_restage.take().unwrap();
                match &pending.cache_target {
                    _ if output::skip_cache_writes() => {}
                    Some(KernelCacheTarget::Dep { cache_source, cache_key, manifest }) => {
                        if validate_dep_sections(&pending.snapshot_sections, self.layout.dep_end, &self.cx.artifacts) {
                            if let Err(e) = publish_kernel_image_file(cache_source, cache_key, &pending.image, &pending.snapshot_sections, manifest.as_ref()) {
                                output::cache_failure(&super::cache::cache_root(cache_source).join(cache_key), e);
                            }
                        } else {
                            eprintln!("dependency kernel image skipped: boundary snapshot did not match 0..{}", self.layout.dep_end);
                        }
                    }
                    Some(KernelCacheTarget::Workspace { cache_source, cache_key, dep_end, prefix_artifacts, manifest }) => {
                        if validate_ws_sections_for_capture(&pending.snapshot_sections, *dep_end, prefix_artifacts, manifest, &self.cx.artifacts) {
                            if let Err(e) = publish_ws_kernel_image_file(cache_source, cache_key, &pending.image, &pending.snapshot_sections, manifest) {
                                output::cache_failure(&super::cache::ws_kernel_root(cache_source).join(cache_key), e);
                            }
                        } else {
                            eprintln!("workspace kernel image skipped: snapshot did not match cached prefix");
                        }
                    }
                    None => {}
                }
                if pending.swap_worker {
                    let modules = self.cx.e.m.modules.as_ref().expect("the build's modules");
                    let mapped_tail: Vec<_> = self.cx.e.m.kernel_replayed[pending.snapshot_replayed_len..].iter()
                        .map(|section| {
                            let (native, at, cached) = self.cx.artifacts.replay_section(modules, section);
                            (self.cx.e.m.root_kernels.sources.image_module(native), at, cached)
                        })
                        .collect();
                    let hidden = self.cx.e.m.root_kernels.sources.image_hidden(self.cx.artifacts.unexposed_defs(), &pending.snapshot_sections);
                    let res = self.cx.e.m.kernel.as_mut()
                        .expect("live kernel worker during restage")
                        .restage(&pending.image, pending.snapshot_sections.clone(), &mapped_tail, &hidden);
                    match res {
                        Ok(()) => {
                            self.cx.e.m.kernel_replayed.drain(..pending.snapshot_replayed_len);
                            self.ws_kernel_fallback = None;
                            if let Some(trace) = &mut self.trace {
                                let unit = serde_json::json!({"unit": format!("kernel-restage-{}", pending.number), "module": null, "stage": "restore",
                                    "instructions": delta(crate::instr::count_with_workers(), pending.start.0), "cycles": delta(crate::instr::cycles_with_workers(), pending.start.1),
                                    "after": [], "resource": "zygote"});
                                std::io::Write::write_all(trace, output::trace_line(unit).as_bytes()).required("write", || self.root.join("zygote.jsonl"));
                            }
                            eprintln!("kernel restage {}: {} MiB of sections replayed since the last image", pending.number, pending.replayed_bytes >> 20);
                        }
                        Err(e) => eprintln!("kernel restage {} skipped: {e}", pending.number),
                    }
                }
                pending.cleanup();
            }
        }
        if let Some(pending) = &self.pending_simp_restage
            && let Ok(Some(status)) = leap_sys::process::try_wait(pending.pid)
        {
            let pending = self.pending_simp_restage.take().unwrap();
            if libc::WIFEXITED(status) && libc::WEXITSTATUS(status) == 0 && pending.path.exists() {
                self.cx.e.m.info.finish_async_restage_simp(&pending.path);
                crate::elab::return_freed_memory();
                reclaimed = true;
                if let Some(old) = self.last_simp_file.replace(pending.path) {
                    let _ = fs::remove_file(old);
                }
                if let Some(trace) = &mut self.trace {
                    let unit = serde_json::json!({"unit": format!("simp-restage-{}", pending.number), "module": null, "stage": "restore",
                        "instructions": delta(crate::instr::count_with_workers(), pending.start.0), "cycles": delta(crate::instr::cycles_with_workers(), pending.start.1),
                        "after": [], "resource": "zygote"});
                    std::io::Write::write_all(trace, output::trace_line(unit).as_bytes()).required("write", || self.root.join("zygote.jsonl"));
                }
                eprintln!("simp restage {}: flushed {} added simp theorems to flat file", pending.number, pending.flushed);
            } else {
                output::check();
                self.cx.e.m.info.abort_async_restage_simp();
                let _ = fs::remove_file(pending.path.with_extension("tmp"));
                let _ = fs::remove_file(&pending.path);
                eprintln!("simp restage {} skipped: helper exited with status {status:#x}", pending.number);
            }
        }
        if let Some(pending) = &self.pending_inst_restage
            && let Ok(Some(status)) = leap_sys::process::try_wait(pending.pid)
        {
            let pending = self.pending_inst_restage.take().unwrap();
            if libc::WIFEXITED(status) && libc::WEXITSTATUS(status) == 0 && pending.path.exists() {
                self.cx.e.m.info.finish_async_restage_inst(&pending.path);
                self.cx.e.m.initialize_instance_view();
                self.cx.e.reset();
                crate::elab::return_freed_memory();
                reclaimed = true;
                if let Some(old) = self.last_inst_file.replace(pending.path) {
                    let _ = fs::remove_file(old);
                }
                if let Some(trace) = &mut self.trace {
                    let unit = serde_json::json!({"unit": format!("inst-restage-{}", pending.number), "module": null, "stage": "restore",
                        "instructions": delta(crate::instr::count_with_workers(), pending.start.0), "cycles": delta(crate::instr::cycles_with_workers(), pending.start.1),
                        "after": [], "resource": "zygote"});
                    std::io::Write::write_all(trace, output::trace_line(unit).as_bytes()).required("write", || self.root.join("zygote.jsonl"));
                }
                eprintln!("inst restage {}: flushed {} overlay instance-trie nodes to flat file", pending.number, pending.flushed);
            } else {
                output::check();
                self.cx.e.m.info.abort_async_restage_inst();
                let _ = fs::remove_file(pending.path.with_extension("tmp"));
                let _ = fs::remove_file(&pending.path);
                eprintln!("inst restage {} skipped: helper exited with status {status:#x}", pending.number);
            }
        }
        self.try_capture_dep_boundary();
        self.try_capture_ws_kernel_image();
        reclaimed
    }

    /// File descriptors of running async restage helper children, so the supervisor's `poll()` wakes when one exits.
    pub(super) fn restage_pidfds(&self) -> [Option<std::os::fd::RawFd>; 2] {
        use std::os::fd::AsRawFd;
        [
            self.pending_simp_restage.as_ref().map(|h| h.pidfd.as_raw_fd()),
            self.pending_inst_restage.as_ref().map(|h| h.pidfd.as_raw_fd()),
        ]
    }

    /// Synchronous initial `inst_trie` restage before the first lane fork.
    fn restage_inst_sync(&mut self) -> bool {
        if output::skip_cache_writes() { return false; }
        let added = self.cx.e.m.info.added_inst_trie_nodes();
        if added < inst_restage_threshold() { return false; }
        self.inst_restages += 1;
        let path = self.root.join(format!("inst-{}.bin", self.inst_restages));
        let start = (crate::instr::count_with_workers(), crate::instr::cycles_with_workers());
        match self.cx.e.m.info.restage_inst(&path) {
            Ok(flushed) => {
                self.cx.e.m.initialize_instance_view();
                self.cx.e.reset();
                crate::elab::return_freed_memory();
                if let Some(old) = self.last_inst_file.replace(path) {
                    let _ = fs::remove_file(old);
                }
                if let Some(trace) = &mut self.trace {
                    let unit = serde_json::json!({"unit": format!("inst-restage-{}", self.inst_restages), "module": null, "stage": "restore",
                        "instructions": delta(crate::instr::count_with_workers(), start.0), "cycles": delta(crate::instr::cycles_with_workers(), start.1),
                        "after": [], "resource": "zygote"});
                    std::io::Write::write_all(trace, output::trace_line(unit).as_bytes()).required("write", || self.root.join("zygote.jsonl"));
                }
                eprintln!("inst restage {}: flushed {} overlay instance-trie nodes to flat file", self.inst_restages, flushed);
                true
            }
            Err(e) => { output::cache_failure(&path, e); false }
        }
    }

    /// Whether any asynchronous restage (`kernel`, `simp`, or `inst`) is already running.
    /// Keeping at most one restage in flight bounds temporary anon + file memory spikes during peak lane concurrency.
    fn any_restage_in_flight(&self) -> bool {
        self.pending_kernel_restage.is_some()
            || self.pending_dep_write.is_some()
            || self.pending_simp_restage.is_some()
            || self.pending_inst_restage.is_some()
    }

    /// Start an asynchronous helper child to merge `simp_sets` + `simp_data` into `simp-N.bin` off the dispatch path.
    fn restage_simp(&mut self) -> bool {
        if output::skip_cache_writes() || self.any_restage_in_flight() { return false; }
        if self.ws_kernel_capture.as_ref().is_some_and(|c| !c.started && c.defer_non_targets) { return false; }
        let added = self.cx.e.m.info.added_simp_thms();
        if added < simp_restage_threshold() { return false; }
        self.simp_restages += 1;
        let number = self.simp_restages;
        let path = self.root.join(format!("simp-{number}.bin"));
        let start = (crate::instr::count_with_workers(), crate::instr::cycles_with_workers());
        self.cx.e.m.info.begin_async_restage_simp();
        super::startup_files::assert_no_background_prefetch("simp-restage");
        match leap_sys::process::fork_child_pidfd("simp-restage") {
            Ok(None) => {
                crate::kernel::worker::allocator_after_fork();
                crate::build::recovery::yield_to_zygote();
                let code = match self.cx.e.m.info.write_restage_simp(&path) {
                    Ok(_) => 0,
                    Err(e) => { output::cache_failure(&path, e); 1 }
                };
                leap_sys::process::exit_now(code);
            }
            Ok(Some((pid, pidfd))) => {
                self.pending_simp_restage = Some(PendingFileRestage { number, path, flushed: added, pid, pidfd, start });
                false
            }
            Err(e) => {
                self.cx.e.m.info.abort_async_restage_simp();
                eprintln!("simp restage {number} skipped: fork helper: {e}");
                false
            }
        }
    }

    /// Start an asynchronous helper child to merge `inst_trie` into `inst-N.bin` off the dispatch path.
    fn restage_inst(&mut self) -> bool {
        if output::skip_cache_writes() || self.any_restage_in_flight() { return false; }
        if self.ws_kernel_capture.as_ref().is_some_and(|c| !c.started && c.defer_non_targets) { return false; }
        let added = self.cx.e.m.info.added_inst_trie_nodes();
        if added < inst_restage_threshold() { return false; }
        self.inst_restages += 1;
        let number = self.inst_restages;
        let path = self.root.join(format!("inst-{number}.bin"));
        let start = (crate::instr::count_with_workers(), crate::instr::cycles_with_workers());
        self.cx.e.m.info.begin_async_restage_inst();
        super::startup_files::assert_no_background_prefetch("inst-restage");
        match leap_sys::process::fork_child_pidfd("inst-restage") {
            Ok(None) => {
                crate::kernel::worker::allocator_after_fork();
                crate::build::recovery::yield_to_zygote();
                let code = match self.cx.e.m.info.write_restage_inst(&path) {
                    Ok(_) => 0,
                    Err(e) => { output::cache_failure(&path, e); 1 }
                };
                leap_sys::process::exit_now(code);
            }
            Ok(Some((pid, pidfd))) => {
                self.pending_inst_restage = Some(PendingFileRestage { number, path, flushed: added, pid, pidfd, start });
                false
            }
            Err(e) => {
                self.cx.e.m.info.abort_async_restage_inst();
                eprintln!("inst restage {number} skipped: fork helper: {e}");
                false
            }
        }
    }

    /// Kick off an asynchronous kernel image write inside the base kernel worker once `replayed >= threshold`
    /// and no earlier retired kernel worker is still alive (keeping peak kernel memory bounded).
    fn restage_kernel(&mut self, remaining: usize) {
        if output::skip_cache_writes() || self.any_restage_in_flight() { return; }
        if self.has_reachable_ws_preinstalled() { return; }
        if self.ws_kernel_capture.as_ref().is_some_and(|c| !c.started && c.defer_non_targets) { return; }
        if self.defer_workspace_kernel() && self.all_deps_published() { return; }
        // A temporary image this close to final capture is unlikely to serve a lane.
        // Leave the worker's replayed delta in place for the reusable image instead.
        if !self.exact_all && self.ws_kernel_capture.as_ref().is_some_and(|c| c.near_final_capture(remaining))
            && std::env::var_os("LEAP_KERNEL_RESTAGE_BYTES").is_none()
        {
            return;
        }
        let Some(threshold) = restage_threshold(remaining) else { return };
        let Some(kernel) = self.cx.e.m.kernel.as_mut() else { return };
        if kernel.has_retired_alive() { return; }
        let replayed = kernel.replayed_since_image();
        if replayed < threshold { return; }
        self.restages += 1;
        let number = self.restages;
        let image = self.root.join(format!("kernel-{number}.image"));
        let start = (crate::instr::count_with_workers(), crate::instr::cycles_with_workers());
        let Some(worker_pid) = kernel.worker_pid() else { return };
        let snapshot_replayed_len = self.cx.e.m.kernel_replayed.len();
        match kernel.start_restage(&image) {
            Ok(snapshot_sections) => {
                self.pending_kernel_restage = Some(PendingKernelRestage {
                    number,
                    worker_pid,
                    image,
                    replayed_bytes: replayed,
                    snapshot_sections,
                    snapshot_replayed_len,
                    start,
                    cache_target: None,
                    swap_worker: true,
                    ws_staging: None,
                });
            }
            Err(e) => eprintln!("kernel restage {number} skipped: {e}"),
        }
    }

    /// Read the parser declarations the processes that finished since read ([`save_parser_report`]), so that the
    /// processes forked next inherit them instead of each reading them again.
    fn absorb_parser_reports(&mut self, files: &[PathBuf]) {
        let mut read = 0;
        for path in files {
            let Some(m) = path.file_stem().and_then(|s| s.to_str()).filter(|_| path.extension().is_some_and(|x| x == "parsers")) else { continue };
            if !self.parser_reports.insert(m.to_string()) { continue; }
            let report = fs::read_to_string(path).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
            let boot = self.cx.parser_boot.as_deref().map(|(ex, env)| (ex, env));
            let mut src = crate::parse::parsers::Src::new(&mut self.cx.e, boot);
            read += self.cx.ps.read_reported(&mut src, &report);
        }
        if read > 0 { eprintln!("[learned] {read} parser declarations read"); }
    }

    /// Take what the processes that finished since learned about the runtime's functions, so that the processes forked
    /// next inherit their declarations and prepared code instead of each resolving and preparing them again.
    fn absorb_learned(&mut self, files: &[PathBuf]) {
        let mut modules = Vec::new();
        let (mut learned, mut slots, mut tables) = (Vec::new(), Vec::new(), Vec::new());
        for path in files {
            let Some(m) = path.file_stem().and_then(|s| s.to_str()).filter(|_| path.extension().is_some_and(|x| x == "bin")) else { continue };
            if self.learned.contains(m) { continue; }
            let bytes = fs::read(path).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
            let (rows, resolved, init_tables, misses): crate::elab::lean_meta::Learned = bincode::deserialize(&bytes).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
            learned.extend(rows);
            slots.extend(resolved);
            tables.extend(init_tables);
            self.constant_demand.absorb(&self.cx.e.m.env, misses);
            self.learned.insert(m.to_string());
            modules.push(m.to_string());
        }
        if modules.is_empty() { return; }
        let start = (crate::instr::count_with_workers(), crate::instr::cycles_with_workers());
        // Even a duplicate probes the mapped function directory and its signature's name.
        self.learned_since_ir_release += learned.len();
        crate::elab::lean_meta::retain_new_learned(&mut self.persisted_learned, &mut learned);
        let (added, prepared, resolved, tables_added) =
            crate::elab::lean_meta::absorb_learned(&mut self.cx.e, &learned, &slots, &tables);
        if self.learned_since_ir_release >= 64 {
            self.learned_since_ir_release = 0;
            crate::elab::lean_meta::release_ir_pages(&mut self.cx.e);
        }
        if added > 0 || prepared > 0 || resolved > 0 || tables_added > 0 {
            if let Some(trace) = &mut self.trace {
                let unit = serde_json::json!({"unit": format!("learned-{}", self.learned.len()), "module": null, "stage": "restore",
                    "instructions": delta(crate::instr::count_with_workers(), start.0), "cycles": delta(crate::instr::cycles_with_workers(), start.1),
                    "after": modules.iter().map(|m| format!("{m}/write")).collect::<Vec<_>>(), "resource": "zygote"});
                std::io::Write::write_all(trace, output::trace_line(unit).as_bytes()).required("write", || self.root.join("zygote.jsonl"));
            }
            eprintln!("[learned] {} modules' processes: {added} declarations, {prepared} functions prepared, {resolved} slots resolved, {tables_added} tables initialized", modules.len());
        }
    }

    fn defer_workspace_kernel(&self) -> bool {
        self.dep_kernel_cache.is_some() && !self.dep_kernel_boundary_done
    }

    fn all_deps_published(&self) -> bool {
        let Some(cfg) = &self.dep_kernel_cache else { return false };
        (self.layout.deps..cfg.dep_end).all(|k| self.lane.is_published(k))
    }

    fn flush_deferred_workspace_kernel(&mut self) {
        flush_deferred_kernel_in(&mut self.cx.e.m, &self.cx.artifacts);
    }

    /// Install any dependency modules in `layout.deps..dep_end` not yet present in the zygote's kernel worker
    /// (verified against the build's headers/manifests when `needs_verify` is set), keeping the zygote kernel
    /// purely within `0..dep_end`.
    fn install_missing_dep_sections(
        &mut self,
        dep_end: usize,
        dep_hashes: &[crate::artifact::Hash],
        async_import: bool,
    ) -> Result<(), String> {
        let installed: rustc_hash::FxHashSet<u32> = self.cx.e.m.kernel.as_ref()
            .expect("zygote kernel").installed_sections().iter().map(|&(k, _)| k).collect();
        if installed.iter().any(|&idx| (idx as usize) >= dep_end) {
            return Err("workspace kernel section already installed before dependency boundary".into());
        }
        #[derive(serde::Deserialize)]
        struct LeafModuleMeta {
            #[serde(default)]
            partial_axioms: Vec<serde_json::Value>,
            #[serde(default)]
            visibility: serde_json::Value,
        }
        let store = self.stripe.artifacts();
        let missing: Vec<(usize, crate::artifact::Hash, PathBuf, bool, bool)> = (self.layout.deps..dep_end)
            .filter(|&k| !installed.contains(&(k as u32)))
            .map(|k| {
                let hash = dep_hashes[k - self.layout.deps];
                let from_cache = self.cached_from_user[k] && self.cache.is_some();
                let art_store = if from_cache {
                    self.cache.as_ref().unwrap().cache.store().to_path_buf()
                } else {
                    store.clone()
                };
                let need_verify = self.needs_verify[k] && !self.is_kernel_settled(k);
                (k, hash, art_store, from_cache, need_verify)
            })
            .collect();
        if missing.is_empty() {
            return Ok(());
        }

        let load_one = |m: &str, art_store: &Path, hash: &crate::artifact::Hash, need_verify: bool, buf: &mut Vec<u8>| -> Result<(Artifact, LeafModuleMeta, Vec<crate::kernel::worker::WireName>), String> {
            let artifact = Artifact::open(art_store, hash).map_err(|e| format!("{m}: {e}"))?;
            if need_verify {
                if buf.is_empty() {
                    buf.resize(crate::artifact::VERIFY_BUF, 0);
                }
                super::partial::verify_with_buf(&artifact, buf).map_err(|e| format!("{m}: {e}"))?;
            }
            let mod_sec = artifact.section(Section::Module).map_err(|e| format!("{m}: {e}"))?;
            let meta: LeafModuleMeta = crate::json::from_slice_deep(mod_sec).map_err(|e| format!("{m}: {e}"))?;
            if meta.visibility["unknown"].as_array().is_some_and(|names| !names.is_empty()) {
                return Err(format!("{m}: unknown visibility entries"));
            }
            let defs = super::artifacts::artifact_unexposed(&artifact, &meta.visibility).map_err(|e| format!("{m}: {e}"))?;
            Ok((artifact, meta, defs))
        };

        let consume_one = |this: &mut Self, k: usize, hash: crate::artifact::Hash, from_cache: bool, need_verify: bool, loaded: Result<(Artifact, LeafModuleMeta, Vec<crate::kernel::worker::WireName>), String>| -> Result<(), String> {
            let m = &this.layout.names[k];
            let (artifact, meta, defs) = loaded?;
            if need_verify {
                if artifact.header != this.cx.artifacts.header(k, artifact.header.origin) {
                    return Err(format!("{m}: stale artifact header"));
                }
                if !this.cx.artifacts.manifest_matches(k, &artifact).map_err(|e| format!("{m}: {e}"))? {
                    return Err(format!("{m}: stale artifact manifest"));
                }
                // Verified against this build's exact header and manifest; avoid re-reading and re-hashing in `Zygote::install`.
                this.needs_verify[k] = false;
            }
            if this.cx.artifacts.artifact(k).is_none() {
                this.cx.artifacts.set(k, hash, artifact.header.origin);
            }
            if this.cx.artifacts.kernel_hash(k).is_none() {
                let prev_pa = this.cx.artifacts.partial_axioms().len();
                this.cx.artifacts.record_partial_axioms_json(k, &mut this.cx.e.m.st.names, &meta.partial_axioms);
                this.cx.artifacts.record_unexposed_defs_list(k, defs);
                if this.cx.e.m.root_kernels.sources.partial_axioms.len() == prev_pa {
                    this.cx.e.m.root_kernels.sources.partial_axioms
                        .extend_from_slice(&this.cx.artifacts.partial_axioms()[prev_pa..]);
                } else {
                    this.cx.e.m.root_kernels.sources.partial_axioms = this.cx.artifacts.partial_axioms().to_vec();
                }
                this.cx.e.m.root_kernels.sources.unexposed_defs = this.cx.artifacts.unexposed_defs().clone();
            }
            let (offset, len, kernel_hash) = artifact.place(Section::Kernel).map_err(|e| format!("{m}: {e}"))?;
            let at = crate::kernel::worker::SectionAt {
                path: artifact.path.clone(), offset: offset as u64, len: len as u64, hash: kernel_hash,
            };
            let modules = this.cx.e.m.modules.as_ref().expect("the build's modules");
            let native = this.cx.artifacts.native(k, modules);
            let mapped = this.cx.e.m.root_kernels.sources.image_module(native.clone());
            this.cx.e.m.with_live_kernel(|kernel| {
                match (async_import, from_cache) {
                    (true, true) => kernel.import_cached_section_async(mapped.clone(), at.clone()),
                    (true, false) => kernel.import_section_async(mapped.clone(), at.clone()),
                    (false, true) => kernel.import_cached_section(mapped.clone(), at.clone()),
                    (false, false) => kernel.import_section(mapped.clone(), at.clone()),
                }
            })
                .expect("zygote kernel")
                .map_err(|e| format!("{m}: {e}"))?;
            this.cx.e.m.kernel_replayed.push((native.index, at.clone(), from_cache));
            this.cx.e.m.root_kernels.sources.imported.push((crate::kernel::worker::NativeModule { partial_axioms: Vec::new(), ..native }, at, from_cache));
            if !this.is_kernel_settled(k) {
                this.cx.e.m.kernel_preinstalled.insert(k as u32);
            }
            this.cx.artifacts.set_kernel(k, kernel_hash);
            Ok(())
        };

        let total = missing.len();
        let mut last_phase_report = std::time::Instant::now();
        if total < 4 {
            let mut buf = Vec::new();
            for &(k, hash, ref art_store, from_cache, need_verify) in &missing {
                let loaded = load_one(&self.layout.names[k], art_store, &hash, need_verify, &mut buf);
                consume_one(self, k, hash, from_cache, need_verify, loaded)?;
            }
            return Ok(());
        }

        let window: usize = 8;
        let workers = std::thread::available_parallelism().map_or(4, |n| n.get()).min(window).min(total);
        type DepSlot = Result<(Artifact, LeafModuleMeta, Vec<crate::kernel::worker::WireName>), String>;
        struct Shared {
            next_produce: usize,
            next_consume: usize,
            cancel: bool,
            slots: Vec<Option<DepSlot>>,
        }
        let shared = std::sync::Mutex::new(Shared {
            next_produce: 0,
            next_consume: 0,
            cancel: false,
            slots: (0..window).map(|_| None).collect(),
        });
        let cv = std::sync::Condvar::new();
        let names_ref = &self.layout.names;
        let missing_ref = &missing;
        let mut first_err: Option<String> = None;
        std::thread::scope(|s| {
            let mut handles = Vec::with_capacity(workers);
            for _ in 0..workers {
                let shared = &shared;
                let cv = &cv;
                handles.push(s.spawn(move || {
                    let mut buf = Vec::new();
                    loop {
                        let idx = {
                            let mut g = shared.lock().unwrap();
                            loop {
                                if g.cancel || g.next_produce >= total {
                                    return;
                                }
                                if g.next_produce - g.next_consume < window {
                                    let i = g.next_produce;
                                    g.next_produce += 1;
                                    break i;
                                }
                                g = cv.wait(g).unwrap();
                            }
                        };
                        let &(k, hash, ref art_store, _, need_verify) = &missing_ref[idx];
                        let loaded = load_one(&names_ref[k], art_store, &hash, need_verify, &mut buf);
                        let mut g = shared.lock().unwrap();
                        if g.cancel {
                            return;
                        }
                        g.slots[idx % window] = Some(loaded);
                        cv.notify_all();
                    }
                }));
            }

            for (idx, &(k, hash, _, from_cache, need_verify)) in missing.iter().enumerate() {
                let loaded = {
                    let mut g = shared.lock().unwrap();
                    loop {
                        if let Some(val) = g.slots[idx % window].take() {
                            g.next_consume = idx + 1;
                            cv.notify_all();
                            break val;
                        }
                        g = cv.wait(g).unwrap();
                    }
                };
                if let Err(e) = consume_one(self, k, hash, from_cache, need_verify, loaded) {
                    first_err = Some(e);
                    let mut g = shared.lock().unwrap();
                    g.cancel = true;
                    for slot in &mut g.slots { *slot = None; }
                    cv.notify_all();
                    break;
                }
                if (idx + 1) & 15 == 0
                    && last_phase_report.elapsed() >= std::time::Duration::from_secs(2)
                {
                    last_phase_report = std::time::Instant::now();
                    self.emit_phase_progress("dep-kernel", idx + 1, total);
                }
            }
            for h in handles {
                h.join().unwrap_or_else(|p| std::panic::resume_unwind(p));
            }
        });
        if let Some(e) = first_err {
            return Err(e);
        }
        Ok(())
    }

    /// Once every dependency in `layout.deps..dep_end` is published while workspace targets remain,
    /// asynchronously restage the exact `0..dep_end` dependency kernel image for cache publication
    /// and flush any deferred workspace sections into the zygote kernel immediately after the snapshot point.
    fn try_capture_dep_boundary(&mut self) {
        if self.dep_kernel_boundary_done || self.dep_kernel_cache.is_none() || self.cx.e.m.kernel.is_none() {
            return;
        }
        if output::skip_cache_writes() {
            self.dep_kernel_boundary_done = true;
            self.flush_deferred_workspace_kernel();
            return;
        }
        // Pure dependency builds (nothing left to build once deps finish) use the synchronous shutdown path.
        if self.remaining_unpublished() == 0 {
            return;
        }
        if self.any_restage_in_flight() {
            return;
        }
        if self.cx.e.m.kernel.as_mut().is_some_and(|k| k.has_retired_alive()) {
            return;
        }
        let dep_end = self.dep_kernel_cache.as_ref().unwrap().dep_end;
        if !(self.layout.deps..dep_end).all(|k| self.lane.is_published(k)) {
            return;
        }
        let mut dep_hashes = Vec::with_capacity(dep_end - self.layout.deps);
        for k in self.layout.deps..dep_end {
            let Some(hash) = self.published_artifact(k) else {
                self.dep_kernel_boundary_done = true;
                self.flush_deferred_workspace_kernel();
                return;
            };
            dep_hashes.push(hash);
        }
        let (cache_source, cache_key) = {
            let cfg = self.dep_kernel_cache.as_ref().unwrap();
            let set_key = super::deps::DependencySet::key_of(cfg.base_hashes.iter().chain(dep_hashes.iter()));
            (cfg.cache_source.clone(), KernelImageKeys::dependencies().key(&set_key))
        };
        if super::cache::snapshot_complete(&super::cache::cache_root(&cache_source).join(&cache_key), &cache_key) {
            if self.ws_kernel_capture.is_some()
                && let Err(e) = self.install_missing_dep_sections(dep_end, &dep_hashes, true)
            {
                eprintln!("workspace kernel dep boundary prep skipped: {e}");
                self.ws_kernel_capture = None;
            }
            self.dep_kernel_boundary_done = true;
            self.flush_deferred_workspace_kernel();
            return;
        }
        if let Err(e) = self.install_missing_dep_sections(dep_end, &dep_hashes, true) {
            eprintln!("dependency kernel image boundary skipped: {e}");
            self.dep_kernel_boundary_done = true;
            self.flush_deferred_workspace_kernel();
            return;
        }
        let valid = self.cx.e.m.kernel.as_ref()
            .is_some_and(|k| validate_dep_sections(k.installed_sections(), dep_end, &self.cx.artifacts));
        if !valid {
            eprintln!("dependency kernel image boundary skipped: installed sections do not match 0..{dep_end}");
            self.dep_kernel_boundary_done = true;
            self.flush_deferred_workspace_kernel();
            return;
        }
        let replayed = self.cx.e.m.kernel.as_ref().unwrap().replayed_since_image();
        let Some(worker_pid) = self.cx.e.m.kernel.as_ref().and_then(|k| k.worker_pid()) else {
            self.dep_kernel_boundary_done = true;
            self.flush_deferred_workspace_kernel();
            return;
        };
        self.restages += 1;
        let number = self.restages;
        let image = self.root.join(format!("kernel-{number}.image"));
        let start = (crate::instr::count_with_workers(), crate::instr::cycles_with_workers());
        let swap_worker = self.remaining_unpublished() > 1 && !self.has_reachable_ws_preinstalled();
        let snapshot_replayed_len = self.cx.e.m.kernel_replayed.len();
        let manifest = {
            let installed = self.cx.e.m.kernel.as_ref().unwrap().installed_sections();
            let cfg = self.dep_kernel_cache.as_ref().unwrap();
            build_dep_kernel_manifest_for_range(
                installed,
                cfg.toolchain_len,
                self.layout.deps,
                dep_end,
                &self.layout.names,
                &cfg.base_hashes,
                &dep_hashes,
                &self.cx.artifacts,
            )
        };
        match self.cx.e.m.kernel.as_mut().unwrap().start_restage(&image) {
            Ok(snapshot_sections) => {
                self.pending_kernel_restage = Some(PendingKernelRestage {
                    number,
                    worker_pid,
                    image,
                    replayed_bytes: replayed,
                    snapshot_sections,
                    snapshot_replayed_len,
                    start,
                    cache_target: Some(KernelCacheTarget::Dep { cache_source, cache_key, manifest }),
                    swap_worker,
                    ws_staging: None,
                });
            }
            Err(e) => eprintln!("dependency kernel image boundary restage skipped: {e}"),
        }
        self.dep_kernel_boundary_done = true;
        self.flush_deferred_workspace_kernel();
    }

    /// Once every module in the target workspace prefix is settled in the zygote's kernel worker,
    /// asynchronously write the prefix's `kernel.image` + `ws-manifest.bin` on a worker thread so subsequent builds
    /// and sibling targets map it directly.
    fn try_capture_ws_kernel_image(&mut self) {
        self.try_capture_ws_kernel_image_inner(false, false);
    }

    fn try_capture_ws_kernel_image_inner(&mut self, at_shutdown: bool, needed_targets_ready: bool) {
        if output::skip_cache_writes() {
            self.ws_kernel_capture = None;
            return;
        }
        if self.cx.e.m.kernel.is_none()
            || self.pending_kernel_restage.is_some()
            || self.pending_simp_restage.is_some()
            || self.pending_inst_restage.is_some()
        {
            return;
        }
        if !at_shutdown && self.dep_kernel_cache.is_some() && !self.dep_kernel_boundary_done {
            return;
        }
        // A retiring worker only limits concurrent lane dispatch and worker swaps.
        // At shutdown the current worker writes its own snapshot without a swap.
        if !ws_capture_worker_ready(at_shutdown, || self.cx.e.m.kernel.as_mut().unwrap().has_retired_alive()) {
            return;
        }
        if self.pending_dep_write.as_ref().is_some_and(|w| w.progress().is_done(&mut self.cx.e.m.kernel)) {
            let dep_write = self.pending_dep_write.take().unwrap();
            dep_write.finish(&mut self.cx.e.m.kernel);
        }
        if defer_ws_capture_for_pending_dep_write(self.pending_dep_write.is_some(), &mut self.ws_kernel_capture) {
            return;
        }
        let Some(capture) = self.ws_kernel_capture.as_ref() else { return };
        if capture.started {
            return;
        }
        if !at_shutdown && !needed_targets_ready && !capture.target_indices.iter().all(|&k| self.is_kernel_settled(k)) {
            return;
        }
        let dep_end = self.layout.dep_end;
        let replayed = self.cx.e.m.kernel.as_ref().unwrap().replayed_since_image();
        let from_ws_image = capture.from_ws_image;
        let strict_target_only = capture.cached_prefix_only;
        let cache_source = capture.cache_source.clone();
        let base_entries = capture.base_entries.clone();
        // Only write a ~0.5–1 GiB workspace kernel image when the replayed delta itself is substantial
        // (avoiding multi-second writes for small 16–64-module incremental prefixes like LSP dep builds).
        if from_ws_image && replayed < (32 << 20) {
            self.ws_kernel_capture.as_mut().unwrap().started = true;
            return;
        }
        let installed: Vec<(u32, crate::artifact::Hash)> =
            self.cx.e.m.kernel.as_ref().unwrap().installed_sections().to_vec();
        if installed.len() < dep_end + MIN_WS_KERNEL_IMAGE_MODULES {
            return;
        }
        let ws_len = installed.len() - dep_end;
        if (at_shutdown && self.exact_all) || ws_len < 128 || (!from_ws_image && ws_len < 256 && replayed < (32 << 20)) {
            self.ws_kernel_capture.as_mut().unwrap().started = true;
            return;
        }
        let dep_sections = &installed[..dep_end];
        if !validate_dep_sections_with(dep_sections, dep_end, |i| self.cx.artifacts.kernel_hash(i)) {
            return;
        }
        let mut by_idx: rustc_hash::FxHashMap<u32, WsKernelManifestEntry> =
            rustc_hash::FxHashMap::with_capacity_and_hasher(ws_len, Default::default());
        for e in base_entries {
            by_idx.insert(e.index, e);
        }
        if strict_target_only {
            let target_set = &self.ws_kernel_capture.as_ref().unwrap().target_set;
            if installed[dep_end..].iter().any(|&(idx, _)| !by_idx.contains_key(&idx) && !target_set.contains(&(idx as usize))) {
                self.ws_kernel_capture.as_mut().unwrap().started = true;
                return;
            }
        }
        let mut prefix_artifacts = Vec::with_capacity(ws_len);
        for &(idx, k_hash) in &installed[dep_end..] {
            let k = idx as usize;
            if let Some(existing) = by_idx.get(&idx) {
                if existing.kernel_hash != k_hash {
                    return;
                }
                continue;
            }
            if k < dep_end || k >= self.layout.names.len() {
                return;
            }
            let Some(art_hash) = self.baseline_overrides[k].or_else(|| self.published_artifact(k)) else {
                return;
            };
            if self.cx.artifacts.kernel_hash(k) != Some(k_hash) {
                return;
            }
            prefix_artifacts.push((k, art_hash));
            by_idx.insert(idx, WsKernelManifestEntry {
                index: idx,
                name: self.layout.names[k].clone(),
                artifact: art_hash,
                kernel_hash: k_hash,
            });
        }
        if by_idx.len() != ws_len {
            return;
        }
        let mut manifest_modules: Vec<WsKernelManifestEntry> = by_idx.into_values().collect();
        manifest_modules.sort_unstable_by_key(|e| e.index);
        let Some(base_artifacts) = self.base_artifacts(dep_end) else { return };
        let manifest = WsKernelManifest {
            version: WS_MANIFEST_VERSION,
            dep_count: dep_end,
            dep_sections_hash: hash_dep_sections(dep_sections),
            base_artifacts,
            modules: manifest_modules,
        };
        if !validate_ws_sections_for_capture(&installed, dep_end, &prefix_artifacts, &manifest, &self.cx.artifacts) {
            return;
        }
        self.ws_kernel_capture.as_mut().unwrap().started = true;
        let key_items: Vec<(usize, &str, crate::artifact::Hash)> = manifest.modules.iter()
            .map(|e| (e.index as usize, e.name.as_str(), e.artifact))
            .collect();
        let cache_key = ws_kernel_image_key(dep_sections, &base_artifacts, &key_items);
        let ws_root = super::cache::ws_kernel_root(&cache_source);
        if super::cache::snapshot_complete(&ws_root.join(&cache_key), &cache_key) {
            return;
        }
        let Some(worker_pid) = self.cx.e.m.kernel.as_ref().and_then(|k| k.worker_pid()) else {
            return;
        };
        let staging = match super::cache::WsKernelStaging::create(&cache_source) {
            Ok(s) => s,
            Err(e) => {
                output::cache_failure(&ws_root.join(".staging"), e);
                return;
            }
        };
        self.restages += 1;
        let number = self.restages;
        // Stage inside `ws_root/.staging/` on the same filesystem so publication hard-links without copying gigabytes
        // and abandoned staging directories are swept safely on later builds.
        let image = staging.dir.join(format!("kernel-{number}.image"));
        let start = (crate::instr::count_with_workers(), crate::instr::cycles_with_workers());
        let swap_worker = should_swap_worker_on_ws_capture(
            !self.has_reachable_ws_preinstalled(),
            self.remaining_unpublished(),
            replayed,
        );
        let snapshot_replayed_len = self.cx.e.m.kernel_replayed.len();
        match self.cx.e.m.kernel.as_mut().unwrap().start_restage(&image) {
            Ok(snapshot_sections) => {
                self.pending_kernel_restage = Some(PendingKernelRestage {
                    number,
                    worker_pid,
                    image,
                    replayed_bytes: replayed,
                    snapshot_sections,
                    snapshot_replayed_len,
                    start,
                    cache_target: Some(KernelCacheTarget::Workspace {
                        cache_source,
                        cache_key,
                        dep_end,
                        prefix_artifacts,
                        manifest,
                    }),
                    swap_worker,
                    ws_staging: Some(staging),
                });
            }
            Err(e) => eprintln!("workspace kernel image restage skipped: {e}"),
        }
    }

    /// Wait for an in-flight dependency-boundary `StartWriteImage` at build shutdown and publish it directly
    /// without spawning a replacement kernel worker.
    fn finish_pending_dep_kernel_restage(&mut self) -> bool {
        let Some(pending) = &self.pending_kernel_restage else { return false };
        let Some(KernelCacheTarget::Dep { cache_source, cache_key, manifest }) = &pending.cache_target else { return false };
        if !pending.progress().wait(&mut self.cx.e.m.kernel, &self.cx.out) {
            return true;
        }
        let err_path = pending.image.with_extension("err");
        if pending.image.exists() {
            if !output::skip_cache_writes() && validate_dep_sections(&pending.snapshot_sections, self.layout.dep_end, &self.cx.artifacts) {
                if let Err(e) = publish_kernel_image_file(cache_source, cache_key, &pending.image, &pending.snapshot_sections, manifest.as_ref()) {
                    output::cache_failure(&super::cache::cache_root(cache_source).join(cache_key), e);
                }
            }
        } else if err_path.exists() {
            let msg = fs::read_to_string(&err_path).unwrap_or_else(|_| "unknown error".into());
            output::cache_failure(&pending.image, msg);
        }
        self.pending_kernel_restage.take().unwrap().cleanup();
        true
    }

    /// The caller can overlap a workspace write with single-module elaboration. Any
    /// unfinished write stays with the caller across zygote teardown.
    pub(super) fn detach_kernel_restage(&mut self, allow_capture: bool) -> Option<DetachedKernelRestage> {
        if allow_capture && self.pending_kernel_restage.is_none() {
            self.try_capture_ws_kernel_image_inner(true, false);
        }
        self.pending_kernel_restage.take().map(DetachedKernelRestage)
    }

    fn stop_file_restages(&mut self) {
        for helper in [self.pending_simp_restage.take(), self.pending_inst_restage.take()].into_iter().flatten() {
            leap_sys::process::kill_and_reap(helper.pid);
            let _ = fs::remove_file(helper.path.with_extension("tmp"));
            let _ = fs::remove_file(&helper.path);
        }
    }

    /// Once the last lane has exited, the zygote will never use another compacted table
    /// or switch kernel workers. Free the writer for a final workspace capture without
    /// promoting a temporary restage that can omit the last modules.
    pub(super) fn prepare_final_capture(&mut self) {
        if output::skip_cache_writes() || self.exact_all || self.ws_kernel_capture.as_ref().is_none_or(|c| c.started) {
            return;
        }
        self.stop_file_restages();
        if let Some(p) = &self.pending_kernel_restage
            && p.cache_target.is_none()
        {
            if p.progress().wait(&mut self.cx.e.m.kernel, &self.cx.out) && p.image.exists() {
                self.pending_kernel_restage.take().unwrap().cleanup();
            }
        }
    }

    /// When this build completed a contiguous canonical-order dependency set (`layout.deps..dep_end`),
    /// finish any in-flight boundary capture or synchronously publish its `kernel.image` + `sections.bin`
    /// under the resulting dependency set's cache key so subsequent builds map it directly.
    pub(super) fn save_dependency_kernel_image(
        &mut self,
        set_hashes: &[crate::artifact::Hash],
        toolchain_len: usize,
        cache_source: &Path,
        dep_end: usize,
    ) {
        if self.finish_pending_dep_kernel_restage() || self.dep_kernel_boundary_done || output::skip_cache_writes() {
            return;
        }
        if dep_end <= self.layout.deps || self.cx.e.m.kernel.is_none() { return; }
        if !(self.layout.deps..dep_end).all(|k| self.lane.selected[k]) {
            return;
        }
        let mut dep_hashes = Vec::with_capacity(dep_end - self.layout.deps);
        for k in self.layout.deps..dep_end {
            if !self.lane.is_published(k) { return; }
            let Some(hash) = self.published_artifact(k) else { return };
            dep_hashes.push(hash);
        }
        let set_key = super::deps::DependencySet::key_of(
            set_hashes[..self.layout.deps].iter().chain(dep_hashes.iter()),
        );
        let key = KernelImageKeys::dependencies().key(&set_key);
        if super::cache::snapshot_complete(&super::cache::cache_root(cache_source).join(&key), &key) {
            return;
        }
        if let Err(e) = self.install_missing_dep_sections(dep_end, &dep_hashes, false) {
            eprintln!("dependency kernel image skipped: {e}");
            return;
        }
        if !validate_dep_sections(self.cx.e.m.kernel.as_ref().unwrap().installed_sections(), dep_end, &self.cx.artifacts) {
            eprintln!("dependency kernel image skipped: installed sections do not match 0..{dep_end}");
            return;
        }
        let dep_manifest = {
            let installed = self.cx.e.m.kernel.as_ref().unwrap().installed_sections();
            build_dep_kernel_manifest_for_range(
                installed,
                toolchain_len,
                self.layout.deps,
                dep_end,
                &self.layout.names,
                set_hashes,
                &dep_hashes,
                &self.cx.artifacts,
            )
        };
        let manifest_bytes = dep_manifest.as_ref().and_then(|m| bincode::serialize(m).ok());
        let result = super::cache::Lease::try_acquire(cache_source, &key).and_then(|mut lease| {
            lease.try_prepare_snapshot(|staging| {
                let kernel = self.cx.e.m.kernel.as_mut().expect("zygote kernel");
                let sections = super::driver::encode_kernel_sections_pairs(kernel.installed_sections());
                kernel.write_image(&staging.join("kernel.image")).map_err(std::io::Error::other)?;
                fs::write(staging.join(super::driver::KERNEL_SECTIONS_FILE), sections)?;
                if let Some(bytes) = manifest_bytes { fs::write(staging.join(WS_MANIFEST_FILE), bytes)?; }
                Ok(())
            })?;
            lease.try_published()
        });
        if let Err(e) = result { output::cache_failure(&super::cache::cache_root(cache_source).join(&key), e); }
    }

    /// Persist the union of functions learned by this build's lanes for `set_key` so `lsp-template`
    /// over the same dependency set pre-resolves them before its first fork.
    pub(super) fn save_persisted_learned(&self, set_key: &str) {
        if !output::skip_cache_writes() { crate::elab::lean_meta::save_learned_set(set_key, &self.persisted_learned); }
    }

    /// Take what the processes that ended learned (their functions and parser reports), so that the processes forked
    /// next inherit it instead of each resolving it again: the whole learned directory the first time, then the files
    /// of the modules whose processes ended since ([`Zygote::lane_ended`]). The lanes' shared state is then ready for
    /// the next fork.
    pub(super) fn absorb(&mut self) {
        if !self.absorbed_directory || !self.ended.is_empty() {
            let dir = self.stripe.learned_dir();
            let files: Vec<PathBuf> = if self.absorbed_directory {
                std::mem::take(&mut self.ended).into_iter()
                    .flat_map(|k| ["bin", "parsers"].map(|x| dir.join(format!("{}.{x}", self.layout.names[k]))))
                    .filter(|p| p.is_file()).collect()
            } else {
                self.absorbed_directory = true;
                self.ended.clear();
                fs::read_dir(&dir).map_or_else(|_| Vec::new(), |files| files.map(|f| f.expect("a learned file").path()).collect())
            };
            if !files.is_empty() && self.remaining_unpublished() > 1 {
                self.absorb_learned(&files);
                self.absorb_parser_reports(&files);
            }
        }
        if self.info_dirty {
            self.cx.e.m.info.prepare_for_fork(&self.cx.e.m.st.names);
            self.info_dirty = false;
        }
    }

    /// Lane `lane`'s process ended: what it learned about its last built module, [`Zygote::absorb`] takes.
    pub(super) fn lane_ended(&mut self, lane: usize) {
        if let Some(&k) = self.lane_modules[lane].iter().rev().find(|&&k| self.lane.is_published(k))
            .or_else(|| self.lane_modules[lane].last())
        {
            self.ended.push(k);
        }
    }

    /// Lane `lane` builds no module now: it is free for the next claim.
    pub(super) fn lane_free(&mut self, lane: usize) {
        self.lane_modules[lane].clear();
    }

    /// The modules lane `lane` was claimed for, in the order its process builds them.
    pub(super) fn modules_of(&self, lane: usize) -> &[usize] {
        &self.lane_modules[lane]
    }

    /// Whether a lane's process published every module of its batch since: it is about to end.
    fn a_lane_finished(&mut self) -> bool {
        self.lane.drain(&self.stripe);
        self.lane_modules.iter().any(|ms| !ms.is_empty() && ms.iter().all(|&k| self.lane.is_published(k)))
    }

    /// Whether module `k` has been published, draining watch events and checking the checkpoint directory directly.
    pub(super) fn is_published(&mut self, k: usize) -> bool {
        self.lane.drain(&self.stripe);
        if self.lane.is_published(k) { return true; }
        if self.stripe.published(k) {
            self.lane.set_published(k);
            return true;
        }
        false
    }

    /// Release an unpublished module `k`'s claim so a later attempt can build it.
    pub(super) fn unclaim_module(&mut self, k: usize) {
        self.stripe.unclaim(k);
        self.lane.claimed[k] = false;
        if !self.lane.is_published(k) && self.lane.unpublished_imports[k] == 0 {
            self.lane.newly_ready.push(k);
        }
    }

    /// Release all unpublished claims held by lane `lane` and clear `lane`'s assignment.
    pub(super) fn unclaim_all(&mut self, lane: usize) -> Vec<usize> {
        let ms = std::mem::take(&mut self.lane_modules[lane]);
        let mut released = Vec::new();
        for k in ms {
            if !self.is_published(k) {
                self.unclaim_module(k);
                released.push(k);
            }
        }
        released
    }

    /// Narrow lane `lane`'s assignment to a single module `k` (for single-module replay after a mid-batch fault).
    pub(super) fn retain_single_module(&mut self, lane: usize, k: usize) {
        self.lane_modules[lane].clear();
        self.lane_modules[lane].push(k);
    }

    /// Precomputed size in bytes of module `k`'s stock `.olean` file on disk, or 0 if unavailable.
    pub(super) fn olean_size(&self, k: usize) -> u64 {
        self.olean_sizes.get(k).copied().unwrap_or(0)
    }

    /// Claim for lane `lane` a ready `.olean` module whose `.olean` file size is at most `max_bytes`.
    pub(super) fn claim_olean_within(&mut self, lane: usize, max_bytes: u64, skip: impl Fn(usize) -> bool) -> bool {
        let oleans = &self.layout.oleans;
        let sizes = &self.olean_sizes;
        let prefer_dep_end = if self.defer_workspace_kernel()
            && self.lane_modules.iter().flatten().any(|&k| k >= self.layout.dep_end)
        {
            self.layout.dep_end
        } else {
            0
        };
        loop {
            let settled = &self.settled;
            let Some(k) = self.lane.best_filtered(
                &self.stripe,
                |j| settled[j],
                |k| skip(k) || oleans.get(k).is_none_or(Option::is_none) || sizes.get(k).copied().unwrap_or(0) > max_bytes,
                prefer_dep_end,
            ).0 else {
                return false;
            };
            self.lane.claimed[k] = true;
            if self.stripe.claim_for(k, lane) {
                self.lane_modules[lane].clear();
                self.lane_modules[lane].push(k);
                return true;
            }
        }
    }

    /// Claim for lane `lane` the ready module of highest priority whose imports are settled and not skipped: false when
    /// there is none.
    pub(super) fn claim(&mut self, lane: usize, skip: impl Fn(usize) -> bool) -> bool {
        let prefer_dep_end = if self.defer_workspace_kernel()
            && self.lane_modules.iter().flatten().any(|&k| k >= self.layout.dep_end)
        {
            self.layout.dep_end
        } else {
            0
        };
        loop {
            let settled = &self.settled;
            let Some(k) = self.lane.best_filtered(&self.stripe, |j| settled[j], &skip, prefer_dep_end).0 else { return false };
            // Claimed either way: by `lane`, or by another lane first.
            self.lane.claimed[k] = true;
            if self.stripe.claim_for(k, lane) {
                self.lane_modules[lane].clear();
                self.lane_modules[lane].push(k);
                return true;
            }
        }
    }

    /// Claim module `k` specifically for lane `lane` if it is still unpublished, unclaimed, and its imports are settled.
    pub(super) fn claim_specific(&mut self, lane: usize, k: usize) -> bool {
        self.lane.drain(&self.stripe);
        if !self.lane.selected[k] || self.lane.local[k] || self.lane.is_published(k) || self.lane.is_claimed(k) {
            return false;
        }
        if !self.lane.imports[k].iter().all(|&j| self.lane.is_published(j) && self.settled[j]) {
            return false;
        }
        self.lane.claimed[k] = true;
        if self.stripe.claim_for(k, lane) {
            self.lane_modules[lane].clear();
            self.lane_modules[lane].push(k);
            true
        } else {
            false
        }
    }

    /// Wait for an in-flight kernel restage when `LEAP_KERNEL_RESTAGE_BYTES` explicitly requests restaging so tests
    /// that lower the threshold fork importers from the restaged worker.
    fn wait_pending_kernel_restage(&mut self) {
        while let Some(pending) = &self.pending_kernel_restage {
            output::check();
            if output::skip_cache_writes() { break; }
            let err_path = pending.image.with_extension("err");
            let alive = self.cx.e.m.kernel.as_mut()
                .is_some_and(|k| k.worker_pid() == Some(pending.worker_pid) && k.alive());
            if pending.image.exists() || err_path.exists() || !alive {
                break;
            }
            std::thread::sleep(Duration::from_millis(5));
        }
        self.poll_restages();
    }

    /// Whether module `k` has an up-to-date stock `.olean` candidate to convert instead of elaborating from source.
    pub(super) fn has_olean(&self, k: usize) -> bool {
        self.layout.oleans.get(k).is_some_and(Option::is_some)
    }

    pub(super) fn claim_olean(&mut self, lane: usize, skip: impl Fn(usize) -> bool) -> bool {
        let oleans = &self.layout.oleans;
        let prefer_dep_end = if self.defer_workspace_kernel()
            && self.lane_modules.iter().flatten().any(|&k| k >= self.layout.dep_end)
        {
            self.layout.dep_end
        } else {
            0
        };
        loop {
            let settled = &self.settled;
            let Some(k) = self.lane.best_filtered(&self.stripe, |j| settled[j], |k| skip(k) || oleans.get(k).is_none_or(Option::is_none), prefer_dep_end).0 else { return false };
            self.lane.claimed[k] = true;
            if self.stripe.claim_for(k, lane) {
                self.lane_modules[lane].clear();
                self.lane_modules[lane].push(k);
                return true;
            }
        }
    }

    /// Extend a lane's newly claimed `.olean` module with up to `max_count - 1` additional mutually independent ready
    /// `.olean` modules whose imports are already settled, staying within `max_bytes` total `.olean` size so small
    /// modules amortize `fork()` / `fork_kernel()` / `thaw()` without bloating lane memory.
    pub(super) fn extend_olean_batch(
        &mut self,
        lane: usize,
        max_count: usize,
        max_item_bytes: u64,
        max_total_bytes: u64,
        skip: impl Fn(usize) -> bool,
    ) {
        if max_count <= 1 || self.lane_modules[lane].len() != 1 {
            return;
        }
        let first = self.lane_modules[lane][0];
        if !self.has_olean(first) || skip(first) {
            return;
        }
        let first_bytes = self.olean_size(first);
        if first_bytes > max_item_bytes || first_bytes >= max_total_bytes {
            return;
        }
        let mut total_bytes = first_bytes;
        let oleans = &self.layout.oleans;
        let sizes = &self.olean_sizes;
        let prefer_dep_end = if self.defer_workspace_kernel()
            && self.lane_modules.iter().flatten().any(|&k| k >= self.layout.dep_end)
        {
            self.layout.dep_end
        } else {
            0
        };
        while self.lane_modules[lane].len() < max_count {
            let settled = &self.settled;
            let cap = max_item_bytes.min(max_total_bytes.saturating_sub(total_bytes));
            if cap == 0 { break; }
            let Some(k) = self.lane.best_filtered(
                &self.stripe,
                |j| settled[j],
                |k| skip(k) || oleans.get(k).is_none_or(Option::is_none) || sizes.get(k).copied().unwrap_or(u64::MAX) > cap,
                prefer_dep_end,
            ).0 else {
                break;
            };
            self.lane.claimed[k] = true;
            if self.stripe.claim_for(k, lane) {
                total_bytes = total_bytes.saturating_add(sizes[k]);
                self.lane_modules[lane].push(k);
            }
        }
    }

    /// How many selected unpublished unclaimed modules currently have all imports settled and are not skipped.
    pub(super) fn ready_count(&self, skip: impl Fn(usize) -> bool) -> usize {
        (self.layout.deps..self.layout.names.len())
            .filter(|&k| {
                self.lane.selected[k]
                    && !self.lane.local[k]
                    && !self.lane.is_published(k)
                    && !self.lane.is_claimed(k)
                    && !skip(k)
                    && self.lane.imports[k].iter().all(|&j| self.settled[j])
            })
            .count()
    }

    /// Publish a fresh `LATEST_FROZEN` snapshot in the kernel worker once at least `min_delta` new
    /// imports have been replayed since the previous freeze, so bulk installs pay a single freeze
    /// instead of freezing every 32 modules inside the worker.
    fn maybe_publish_frozen(&mut self, min_delta: usize) {
        let replayed = self.cx.e.m.kernel_replayed.len();
        if replayed < self.last_frozen_replayed {
            self.last_frozen_replayed = 0;
        }
        if replayed.saturating_sub(self.last_frozen_replayed) >= min_delta
            && self.cx.e.m.with_live_kernel(|k| k.publish_frozen()).is_some_and(|r| r.is_ok())
        {
            self.last_frozen_replayed = self.cx.e.m.kernel_replayed.len();
        }
    }

    pub(super) fn fork_kernel(&mut self, lane: usize, threads: usize) -> Result<Option<(String, crate::kernel::worker::EndpointId)>, String> {
        // Each checker owns a separate term store. On short source files the batches
        // are small, so budget one store per 32 KiB of input, up to the idle cores.
        // Converting an olean checks whole batches independently of its source size.
        let threads = if threads > 1 && let &[k] = self.lane_modules[lane].as_slice()
            && !self.has_olean(k) && let Ok(file) = fs::metadata(&self.layout.files[k])
        {
            threads.min(file.len().div_ceil(32 << 10).max(1) as usize)
        } else {
            threads
        };
        if self.pending_kernel_restage.is_some() && std::env::var_os("LEAP_KERNEL_RESTAGE_BYTES").is_some() {
            self.wait_pending_kernel_restage();
        }
        self.maybe_publish_frozen(16);
        self.cx.e.m.kernel_lane_extra.clear();
        self.kernels += 1;
        let name = format!("leap-kernel-{}-{lane}-{}", std::process::id(), self.kernels);
        let Some(forked) = self.cx.e.m.with_live_kernel(|kernel| kernel.fork_async(&name, threads)) else { return Ok(None) };
        let (session, frozen_count) = forked.map_err(|e| format!("open a kernel session for lane {lane}: {e}"))?;
        self.cx.e.m.kernel_lane_extra = self.extra_imports_for(&self.lane_modules[lane], frozen_count);
        Ok(Some((name, session)))
    }

    pub(super) fn clear_kernel_lane_extra(&mut self) {
        self.cx.e.m.kernel_lane_extra.clear();
    }

    /// Whether every module of the build is published (and, under `LEAP_EXACT_SET=1`, repacked to exact manifests).
    pub(super) fn done(&mut self) -> bool {
        self.in_flight_repacks.is_empty()
            && !self.has_pending_exact_repack()
            && (self.layout.deps..self.layout.names.len()).all(|k| !self.lane.selected[k] || self.lane.is_published(k))
    }

    /// The checkpoint directory's watch, readable when a lane claims or publishes a module; [`Zygote::drain`] discards its events.
    pub(super) fn watch(&self) -> std::os::fd::RawFd { std::os::fd::AsRawFd::as_raw_fd(&self.lane.watch.as_ref().expect("zygote watch").0) }

    pub(super) fn drain(&mut self) { self.lane.drain(&self.stripe) }
    pub(super) fn report_restores(&self) {
        self.stripe.report_restores();
        let (n, sum_ms, max_ms, dispatch_ms) = self.repack_stats;
        if n > 0 {
            eprintln!(
                "repacked {n} modules in parallel: sum {:.2}s, max {:.2}s, dispatch {:.2}s",
                sum_ms as f64 / 1e3, max_ms as f64 / 1e3, dispatch_ms as f64 / 1e3,
            );
        }
    }
}

fn find_adopted_const_indices(
    meta: &mut crate::meta::Meta,
    module: &str,
    artifact: &Artifact,
    is_stand_in: bool,
) -> rustc_hash::FxHashSet<u32> {
    let sec = super::const_section::ConstSection::parse(
        artifact.section_lazy(Section::Constants).unwrap_or_else(|e| panic!("{module}: {e}")),
    ).unwrap_or_else(|e| panic!("{module}: parse constants: {e}"));
    let mut name_memo = super::const_section::DecodeMemo::default();
    let mut candidates = Vec::new();
    {
        let empty = FxHashMap::default();
        let mut sink = super::const_section::MutStoreSink { st: &mut meta.st, persist: false, renamed: &empty };
        for i in 0..sec.const_count() {
            let (name_id, _) = sec.const_name_and_lparams(i);
            let name = sec.decode_name(name_id, &mut sink, &mut name_memo);
            if meta.env.index_of(name).is_some() {
                candidates.push((i as u32, name));
            }
        }
    }
    if candidates.is_empty() {
        return Default::default();
    }
    let mod_name = crate::meta::discr::parse_name(&mut meta.st.names, module);
    let (index, loaded, visible) = {
        let modules = meta.modules.as_mut().expect("the build's modules");
        let index = modules.index(mod_name).expect("the project module");
        (index, modules.loaded(index), modules.visible(index))
    };
    let mut skip = rustc_hash::FxHashSet::default();
    let mut decode_memo = super::const_section::DecodeMemo::default();
    for (const_idx, name) in candidates {
        let Some(existing) = meta.loaded_copy_in(index, &loaded, &visible, name) else {
            continue;
        };
        if is_stand_in {
            skip.insert(const_idx);
        } else {
            let c = {
                let empty = FxHashMap::default();
                let mut sink = super::const_section::MutStoreSink { st: &mut meta.st, persist: false, renamed: &empty };
                sec.decode_const(const_idx as usize, None, &mut sink, &mut decode_memo)
            };
            if meta.can_adopt_const_at_in(Some(index), Some(&loaded), existing, &c) {
                skip.insert(const_idx);
            }
        }
    }
    skip
}

fn encode_repack_packet(const_bytes: &[u8], skip_indices: &rustc_hash::FxHashSet<u32>) -> Option<Vec<u8>> {
    let sec = super::const_section::ConstSection::parse(const_bytes).expect("parse constants for repack");
    let count = sec.const_count();
    if count == 0 || skip_indices.len() == count {
        return None;
    }
    let mut local_st = crate::env::Store::empty();
    let mut memo = super::const_section::DecodeMemo::default();
    let empty_renamed = FxHashMap::default();
    let mut safe = Vec::with_capacity(count.saturating_sub(skip_indices.len()));
    let mut unsafe_defs = Vec::new();
    {
        let mut sink = super::const_section::MutStoreSink { st: &mut local_st, persist: false, renamed: &empty_renamed };
        for i in 0..count {
            if skip_indices.contains(&(i as u32)) {
                continue;
            }
            let c = sec.decode_const(i, None, &mut sink, &mut memo);
            if c.unsafe_ {
                unsafe_defs.push(c);
            } else {
                safe.push(c);
            }
        }
    }
    safe.extend(unsafe_defs);
    if safe.is_empty() {
        return None;
    }
    let refs: Vec<&crate::env::Const> = safe.iter().collect();
    let empty_env = crate::env::Env::new(Vec::new());
    let (packet, _) = super::write::Writer::transport_ordered_in(&local_st, &empty_env, &refs);
    Some(packet)
}

/// Withdraw the checkpoints of the store that are not this build's, before any lane starts, so that the lanes build those
/// modules again, each once, and the build reports no result of other inputs: a checkpoint whose artifact is missing, or
/// whose header or manifest is not the one this build makes of the module given the artifacts of its imports' checkpoints,
/// or that imports a module withdrawn. A checkpoint without an artifact (a module that failed) stays; so does one whose
/// closure holds one, which nothing here can judge.
fn withdraw_stale(stripe: &Stripe, cx: &Cx, layout: &Layout, selected: &[bool]) {
    withdraw_stale_with(stripe, &cx.artifacts, layout, selected);
}

fn withdraw_stale_with(stripe: &Stripe, artifacts: &super::artifacts::Artifacts, layout: &Layout, selected: &[bool]) {
    let n = layout.names.len();
    let mut valid: Vec<Option<(crate::artifact::Hash, bool)>> = vec![None; n];
    let mut withdrawn = vec![false; n];
    let mut published_failed = vec![false; n];
    let mut has_withdrawn_in_closure = vec![false; n];
    let mut has_absent_in_closure = vec![false; n];
    // Why each withdrawn checkpoint is not this build's, by reason, and the first module of each reason.
    let mut reasons: std::collections::BTreeMap<&'static str, (usize, String)> = Default::default();
    let mut verify_buf: Option<Vec<u8>> = None;
    for k in layout.deps..n {
        if !selected[k] { continue; }
        let dep_withdrawn = layout.imports[k].iter().any(|&(j, _)| {
            j >= layout.deps && (withdrawn[j] || has_withdrawn_in_closure[j])
        });
        let dep_absent = layout.imports[k].iter().any(|&(j, _)| {
            j >= layout.deps && ((valid[j].is_none() && !published_failed[j] && !withdrawn[j]) || has_absent_in_closure[j])
        });
        has_withdrawn_in_closure[k] = dep_withdrawn;
        has_absent_in_closure[k] = dep_absent;
        if !stripe.published(k) { continue; }
        let row = stripe.load(k, false).expect("a published module's checkpoint");
        let Some(hex) = row["artifact"].as_str() else {
            published_failed[k] = true;
            continue;
        };
        let hash = crate::artifact::of_hex(hex).expect("an artifact hash");
        let manifest = artifacts.manifest_of(k, |j| valid[j]);
        let stale: Result<bool, &'static str> = if dep_withdrawn {
            Err("imports a module withdrawn")
        } else if dep_absent {
            Err("imports a module not published")
        } else {
            match (&manifest, Artifact::open(&artifacts.dir, &hash)) {
                (Err(j), _) if withdrawn[*j] => Err("imports a module withdrawn"),
                (Err(j), _) if !published_failed[*j] => Err("imports a module not published"),
                (_, Err(_)) => Err("no artifact in the store"),
                (manifest, Ok(artifact)) => {
                    let expected = artifacts.header(k, artifact.header.origin);
                    let buf = verify_buf.get_or_insert_with(|| vec![0u8; crate::artifact::VERIFY_BUF]);
                    if super::partial::verify_with_buf(&artifact, buf).is_err() { Err("artifact does not verify") }
                    else if artifact.header.module != expected.module { Err("header: another module") }
                    else if artifact.header.base != expected.base { Err("header: another dependency set (base)") }
                    else if artifact.header.direct != expected.direct { Err("header: other direct imports") }
                    else if manifest.as_ref().is_ok_and(|m| artifact.manifest().map_or(true, |a| a != *m)) { Err("manifest: other import artifacts") }
                    else { Ok(artifact.header.origin == crate::artifact::Origin::StandIn) }
                }
            }
        };
        match stale {
            Ok(stand_in) => valid[k] = Some((hash, stand_in)),
            Err(reason) => {
                stripe.unpublish(k);
                withdrawn[k] = true;
                let entry = reasons.entry(reason).or_insert_with(|| (0, layout.names[k].clone()));
                entry.0 += 1;
            }
        }
    }
    let count: usize = reasons.values().map(|(c, _)| c).sum();
    if count > 0 {
        let why: Vec<String> = reasons.iter().map(|(r, (c, first))| format!("{c} {r} (first {first})")).collect();
        eprintln!("withdrew {count} checkpoints of another build's modules: {}", why.join(", "));
    }
}

/// The working-set memory budget assumed per lane when sizing initial lane count and reserving headroom for newly
/// forked lanes before their private pages materialize in `memory.current`.
pub(super) const LANE_MEMORY: u64 = 1536 << 20;

fn published(dir: &Path, k: usize) -> bool { dir.join(k.to_string()).join("status.json").is_file() }

/// Stage module `k`'s status row into a unique hidden directory under `dir` without making it visible yet.
fn stage_publish(dir: &Path, k: usize, row: &Value) -> PathBuf {
    static STAGED: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
    let n = STAGED.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    let staging = dir.join(format!(".{k}.{}.{n}", std::process::id()));
    if staging.exists() { fs::remove_dir_all(&staging).required("discard", || staging.clone()); }
    fs::create_dir(&staging).unwrap_or_else(|e| output::fatal(format_args!("stage module checkpoint {}", staging.display()), e));
    if let Err(e) = fs::write(staging.join("status.json"), format!("{row}\n")) {
        let _ = fs::remove_dir_all(&staging);
        output::fatal(format_args!("write checkpoint status {}", staging.display()), e);
    }
    staging
}

/// Atomically rename a staged checkpoint directory into `dir/k`, dropping it if another publisher won.
fn commit_staged_publish(dir: &Path, k: usize, staging: &Path) {
    match fs::rename(staging, dir.join(k.to_string())) {
        Ok(()) => {}
        Err(e) if matches!(e.kind(), std::io::ErrorKind::DirectoryNotEmpty | std::io::ErrorKind::AlreadyExists) => {
            fs::remove_dir_all(staging).required("drop", || staging.to_path_buf());
        }
        Err(e) => output::fatal(format_args!("publish module checkpoint {}", dir.join(k.to_string()).display()), e),
    }
}

/// Publish module `k`'s status row in the checkpoints `dir`: staged under a name of this publisher's own, then renamed
/// into place. A module another publisher made first keeps that checkpoint, and this one's is dropped.
fn publish(dir: &Path, k: usize, row: &Value) {
    let staging = stage_publish(dir, k, row);
    commit_staged_publish(dir, k, &staging);
}

/// Once every lane of a build ended: publish `row(name)` for each selected module (by build index) that no lane
/// published, so that the build has a status row for every module.
pub(super) fn publish_unbuilt(dir: &Path, names: &[String], selected: &[bool], row: impl Fn(&str) -> Value) {
    for (k, name) in names.iter().enumerate() {
        if selected[k] && !published(dir, k) { publish(dir, k, &row(name)); }
    }
}

/// The memory a lane needs to start a module (see [`admits`]): a build near its memory limit holds lanes back rather than
/// have the kernel kill one.
const ADMISSION_MARGIN: u64 = LANE_MEMORY;
/// How often a lane held back for memory looks again.
const ADMISSION_POLL: Duration = Duration::from_millis(250);
/// How long a lane other than lane 0 stays held back, with at most one other lane building, before it retires and gives
/// its memory back: memory that stays short without the modules of several lanes in flight is the lanes' retained
/// memory, and the build goes on in fewer lanes.
const RETIRE_AFTER: Duration = Duration::from_secs(30);

/// What a lane does about the next module it could start, by the build's memory.
enum Admission { Start, Wait, Retire }

/// Parse the cgroup v2 relative path (`0::/...`) from `/proc/self/cgroup`.
fn cgroup_v2_rel(proc_cgroup: &str) -> Option<&str> {
    proc_cgroup.lines().find_map(|l| l.strip_prefix("0::"))
}

/// The calling process's cgroup v2 directory under `/sys/fs/cgroup`, if available.
pub(super) fn self_cgroup_v2_dir() -> Option<PathBuf> {
    let cgroup = fs::read_to_string("/proc/self/cgroup").ok()?;
    let rel = cgroup_v2_rel(&cgroup)?;
    Some(Path::new("/sys/fs/cgroup").join(rel.trim_start_matches('/')))
}

/// Tighten `available` by every bounded cgroup v2 directory from `dir` up to and including `root` (which may itself
/// carry `memory.max`/`memory.high` inside a cgroup namespace `0::/`), respecting both `memory.max` and `memory.high`
/// and crediting reclaimable `inactive_file` pages bounded by `memory.current`.
fn cgroup_available_in(mut dir: PathBuf, root: &Path, mut available: u64) -> u64 {
    loop {
        let read = |f: &str| fs::read_to_string(dir.join(f)).ok();
        let parse_limit = |f: &str| read(f).and_then(|s| s.trim().parse::<u64>().ok());
        let limit = match (parse_limit("memory.max"), parse_limit("memory.high")) {
            (Some(a), Some(b)) => Some(a.min(b)),
            (a, b) => a.or(b),
        };
        if let (Some(limit), Some(current)) = (limit, parse_limit("memory.current")) {
            let inactive_file = read("memory.stat")
                .and_then(|stat| stat.lines().find_map(|l| l.strip_prefix("inactive_file ")?.parse::<u64>().ok()))
                .unwrap_or(0)
                .min(current);
            available = available.min(limit.saturating_add(inactive_file).saturating_sub(current));
        }
        if dir == root || !dir.starts_with(root) || !dir.pop() { return available; }
    }
}

/// Tighten `limit` by every bounded cgroup v2 directory's `memory.max`/`memory.high` from `dir` up to `root`.
fn cgroup_limit_in(mut dir: PathBuf, root: &Path, mut limit: u64) -> u64 {
    loop {
        let parse_limit = |f: &str| fs::read_to_string(dir.join(f)).ok().and_then(|s| s.trim().parse::<u64>().ok());
        if let Some(m) = parse_limit("memory.max") { limit = limit.min(m); }
        if let Some(h) = parse_limit("memory.high") { limit = limit.min(h); }
        if dir == root || !dir.starts_with(root) || !dir.pop() { return limit; }
    }
}

/// The total memory budget of this machine or cgroup: `MemTotal`, bounded by any enclosing cgroup v2 limit.
pub(super) fn total_memory() -> u64 {
    let meminfo = fs::read_to_string("/proc/meminfo").expect("read /proc/meminfo");
    let total = meminfo.lines().find_map(|l| l.strip_prefix("MemTotal:")?.split_whitespace().next()?.parse::<u64>().ok())
        .expect("MemTotal") * 1024;
    match self_cgroup_v2_dir() {
        Some(dir) => cgroup_limit_in(dir, Path::new("/sys/fs/cgroup"), total),
        None => total,
    }
}

/// The memory the build can still take: the system's available memory, within the limit of each cgroup it runs in (its
/// headroom there counts the inactive file pages, which the kernel reclaims first).
pub(super) fn available_memory() -> u64 {
    let meminfo = fs::read_to_string("/proc/meminfo").expect("read /proc/meminfo");
    let available = meminfo.lines().find_map(|l| l.strip_prefix("MemAvailable:")?.split_whitespace().next()?.parse::<u64>().ok())
        .expect("MemAvailable") * 1024;
    match self_cgroup_v2_dir() {
        Some(dir) => cgroup_available_in(dir, Path::new("/sys/fs/cgroup"), available),
        None => available,
    }
}

/// Whether lane `index` starts a module, with `available` memory, the lanes `gone` and the other lanes `building` one:
/// with [`ADMISSION_MARGIN`] available; with less, only the first lane not gone and only while no other lane builds,
/// so that the build goes on one module at a time whatever its memory. A lane holds no unpublished claim while it
/// waits, and the first lane not gone always runs (its supervisor forks it again after a crash, and marks it gone when
/// it ends for good, which makes the next lane the first).
fn admits(index: usize, available: u64, gone: &[bool], building: &std::collections::BTreeSet<usize>) -> bool {
    available >= ADMISSION_MARGIN || building.is_empty() && (0..gone.len()).find(|&i| !gone[i]) == Some(index)
}

/// One lane's share of a build with others: it claims the ready module with the longest remaining import path, then
/// restores the imports it lacks from their checkpoints and builds it. Lanes share nothing but the checkpoint directory.
pub(super) struct Lane {
    selected: Vec<bool>,
    /// Each module's source size plus its heaviest chain of importers'.
    priority: Vec<u64>,
    /// Each module's selected importers, and how many of each module's imports are unpublished.
    importers: Vec<Vec<usize>>,
    unpublished_imports: Vec<u32>,
    /// The modules published since the zygote last took them ([`Zygote::emit_progress`]), and those whose imports all
    /// turned published, or that turned unclaimed, since it last took them ([`Zygote::publish_cached`]): what changed,
    /// so that the zygote's passes look at that, not at every module.
    newly_published: Vec<usize>,
    newly_ready: Vec<usize>,
    /// How many times a module turned published or unpublished: [`Zygote::install`] has nothing new to install while
    /// it stays the same.
    changes: u64,
    /// The modules this lane builds.
    pub(super) owned: Vec<bool>,
    /// The modules this lane holds or has queued, built or restored.
    local: Vec<bool>,
    queue: std::collections::VecDeque<usize>,
    deps: usize,
    imports: Vec<Vec<usize>>,
    /// Modules known published or claimed: both only ever become true.
    published: Vec<bool>,
    claimed: Vec<bool>,
    /// Wakes the lane when another lane claims or publishes a module.
    watch: Option<Watch>,
    /// The lanes known gone: those only ever become gone.
    gone: Vec<bool>,
    /// Whether a lane went since the claims were last read again.
    released: bool,
    /// Whether the lane is held back for memory, which it reported.
    held: bool,
    /// Since when it is held back with at most one other lane building.
    starved: Option<std::time::Instant>,
}

/// An inotify watch on the checkpoint directory for created claims and published modules.
struct Watch(fs::File);

impl Watch {
    fn new(dir: &Path) -> Self {
        let file = leap_sys::fs::watch_dir_created(dir)
            .unwrap_or_else(|e| panic!("watch {}: {e}", dir.display()));
        Watch(file)
    }

    /// Take the events so far, passing `seen` the name of each entry created or moved into the directory; false when
    /// the kernel dropped some (its queue overflowed), so that only a scan of the directory sees them all.
    fn drain(&self, mut seen: impl FnMut(&[u8])) -> bool {
        use std::io::Read;
        let mut buf = [0u8; 4096];
        let mut complete = true;
        loop {
            let n = match (&self.0).read(&mut buf) {
                Ok(n) if n > 0 => n,
                _ => return complete,
            };
            let mut at = 0;
            while at < n {
                // `struct inotify_event`: wd, mask, cookie, len, then `len` bytes of NUL-padded name.
                let mask = u32::from_ne_bytes(buf[at + 4..at + 8].try_into().unwrap());
                let len = u32::from_ne_bytes(buf[at + 12..at + 16].try_into().unwrap()) as usize;
                let name = &buf[at + 16..at + 16 + len];
                if mask & libc::IN_Q_OVERFLOW != 0 { complete = false; }
                seen(&name[..name.iter().position(|&b| b == 0).unwrap_or(len)]);
                at += 16 + len;
            }
        }
    }

    /// Block until an event arrives after the last drain, or `timeout` passes.
    fn wait(&self, timeout: Option<Duration>) {
        let fd = std::os::fd::AsRawFd::as_raw_fd(&self.0);
        let timeout = timeout.map_or(-1, |t| t.as_millis() as libc::c_int);
        while let Err(err) = leap_sys::process::poll_read(fd, timeout) {
            assert_eq!(err.kind(), std::io::ErrorKind::Interrupted, "poll checkpoint watch: {err}");
        }
    }
}

impl Lane {
    fn new(stripe: &Stripe, layout: &Layout, selected: &[bool], held: &[bool]) -> Self {
        let n = layout.names.len();
        let imports: Vec<Vec<usize>> = layout.imports.iter().map(|is| is.iter().map(|&(j, _)| j).filter(|&j| j >= layout.deps).collect()).collect();
        let mut importers = vec![Vec::new(); n];
        for k in layout.deps..n {
            if selected[k] { for &j in &imports[k] { importers[j].push(k); } }
        }
        let mut priority = vec![0u64; n];
        for k in (layout.deps..n).rev() {
            if !selected[k] { continue; }
            let weight = fs::metadata(&layout.files[k]).map_or(1, |m| m.len().max(1));
            priority[k] = weight + importers[k].iter().map(|&d| priority[d]).max().unwrap_or(0);
        }
        let unpublished_imports = imports.iter().map(|is| is.len() as u32).collect();
        let mut lane = Lane { selected: selected.to_vec(), priority, importers, unpublished_imports, newly_published: Vec::new(),
            newly_ready: Vec::new(), changes: 0, owned: vec![false; n], local: held.to_vec(),
            queue: Default::default(), deps: layout.deps, imports, published: vec![false; n], claimed: vec![false; n],
            watch: Some(Watch::new(&stripe.dir)), gone: vec![false; stripe.count], released: false, held: false, starved: None };
        lane.scan(stripe);
        lane.newly_ready = (layout.deps..n).filter(|&k| lane.unpublished_imports[k] == 0).collect();
        // A restarted lane takes back the modules it claimed and has not published.
        for k in layout.deps..n {
            if selected[k] && !lane.published[k] && lane.claimed[k] && stripe.claimed_by(k) == Some(stripe.index) { lane.enqueue(k); }
        }
        lane
    }

    /// Queue `k` to build after the imports this lane does not hold yet, in build order.
    fn enqueue(&mut self, k: usize) {
        let mut need = Vec::new();
        let mut todo = self.imports[k].clone();
        while let Some(j) = todo.pop() {
            if self.local[j] { continue; }
            self.local[j] = true;
            need.push(j);
            todo.extend(self.imports[j].iter().copied());
        }
        need.sort_unstable();
        self.queue.extend(need);
        self.owned[k] = true;
        self.local[k] = true;
        self.queue.push_back(k);
    }

    /// The next module to restore or build, waiting for other lanes' checkpoints; none once every module is published, or
    /// when the lane retires for want of memory. A lane forked by the build's [`Zygote`] builds only the module the
    /// zygote claimed for it.
    pub(super) fn next(&mut self, stripe: &Stripe) -> Option<usize> {
        loop {
            if let Some(k) = self.queue.pop_front() { return Some(k); }
            if super::recovery::in_lane() || self.watch.is_none() { return None; }
            self.drain(stripe);
            match self.best(stripe, |_| true, 0) {
                (Some(k), _) => match self.admission(stripe) {
                    Admission::Start => if stripe.claim(k) { self.enqueue(k) } else { self.claimed[k] = true },
                    Admission::Wait => self.watch.as_ref().expect("lane watch").wait(Some(ADMISSION_POLL)),
                    // A lane holds no unpublished claim here: what it built, the others restore.
                    Admission::Retire => {
                        eprintln!("lane {} retires: the build's memory stayed short for {} s with at most one other lane building",
                            stripe.index, RETIRE_AFTER.as_secs());
                        stripe.mark_gone();
                        return None;
                    }
                },
                (None, true) => self.watch.as_ref().expect("lane watch").wait(None),
                (None, false) => return None,
            }
        }
    }

    /// The ready module of highest priority: selected, neither held, published nor claimed, with its imports published and
    /// `settled`; and whether any selected module this lane does not hold is unpublished. When `prefer_dep_end > 0`,
    /// ready modules `< prefer_dep_end` are preferred over `>= prefer_dep_end` without leaving lanes idle.
    fn best(&mut self, stripe: &Stripe, settled: impl Fn(usize) -> bool, prefer_dep_end: usize) -> (Option<usize>, bool) {
        self.best_filtered(stripe, settled, |_| false, prefer_dep_end)
    }

    fn best_filtered(&mut self, stripe: &Stripe, settled: impl Fn(usize) -> bool, skip: impl Fn(usize) -> bool, prefer_dep_end: usize) -> (Option<usize>, bool) {
        // A lane gone releases its claims, then marks itself gone: what this lane knew claimed may be free again.
        if self.released {
            self.released = false;
            self.claimed.fill(false);
            self.scan(stripe);
            self.newly_ready.extend((self.deps..self.selected.len()).filter(|&k| self.unpublished_imports[k] == 0));
        }
        let mut best: Option<usize> = None;
        let mut unfinished = false;
        for k in self.deps..self.selected.len() {
            if !self.selected[k] || self.local[k] || self.is_published(k) { continue; }
            unfinished = true;
            if self.is_claimed(k) || skip(k) || !(0..self.imports[k].len()).all(|i| {
                let j = self.imports[k][i];
                self.is_published(j) && settled(j)
            }) { continue; }
            if best.is_none_or(|b| (k < prefer_dep_end, self.priority[k]) > (b < prefer_dep_end, self.priority[b])) {
                best = Some(k);
            }
        }
        (best, unfinished)
    }

    /// Whether the lane starts a module ([`admits`]), waits, or retires after [`RETIRE_AFTER`] held back with at most
    /// one other lane building, unless it is the first lane not gone, which never retires.
    fn admission(&mut self, stripe: &Stripe) -> Admission {
        let available = available_memory();
        let mut building: std::collections::BTreeSet<usize> = (self.deps..self.selected.len())
            .filter(|&j| self.selected[j] && !self.is_published(j) && self.is_claimed(j))
            .filter_map(|j| stripe.claimed_by(j)).collect();
        building.retain(|&i| i != stripe.index && !self.gone[i]);
        if admits(stripe.index, available, &self.gone, &building) {
            self.held = false;
            self.starved = None;
            return Admission::Start;
        }
        if !self.held {
            eprintln!("lane {} holds back: {:.2} GiB of memory available", stripe.index, available as f64 / f64::from(1 << 30));
            self.held = true;
        }
        if building.len() > 1 {
            self.starved = None;
            return Admission::Wait;
        }
        let since = *self.starved.get_or_insert_with(std::time::Instant::now);
        let first = (0..stripe.count).find(|&i| !self.gone[i]);
        if first != Some(stripe.index) && since.elapsed() >= RETIRE_AFTER { Admission::Retire } else { Admission::Wait }
    }

    /// Module `k`'s checkpoint was withdrawn: it is unpublished and unclaimed again.
    fn withdraw(&mut self, k: usize) {
        if self.published[k] {
            self.published[k] = false;
            self.changes += 1;
            for &d in &self.importers[k] { self.unpublished_imports[d] += 1; }
        }
        self.claimed[k] = false;
        if self.unpublished_imports[k] == 0 { self.newly_ready.push(k); }
    }

    /// Module `k` is published: its importers wait for one import fewer.
    fn set_published(&mut self, k: usize) {
        if self.published[k] { return; }
        self.published[k] = true;
        self.changes += 1;
        self.newly_published.push(k);
        for i in 0..self.importers[k].len() {
            let d = self.importers[k][i];
            self.unpublished_imports[d] -= 1;
            if self.unpublished_imports[d] == 0 { self.newly_ready.push(d); }
        }
    }

    /// Learn the checkpoints, claims and gone lanes made since the last drain, from the watch's events: a scan of every
    /// module's checkpoint would stat each unpublished module, as many times as modules are published.
    fn drain(&mut self, stripe: &Stripe) {
        let mut names = Vec::new();
        if !self.watch.as_ref().expect("lane watch").drain(|name| names.push(name.to_vec())) { return self.scan(stripe); }
        for name in names { self.note(stripe, &name); }
    }

    /// Learn every checkpoint, claim and gone lane in the checkpoint directory.
    fn scan(&mut self, stripe: &Stripe) {
        use std::os::unix::ffi::OsStrExt;
        for e in fs::read_dir(&stripe.dir).expect("the checkpoint directory").flatten() {
            self.note(stripe, e.file_name().as_bytes());
        }
    }

    /// Learn from the checkpoint directory's entry `name`: a module's checkpoint (`K`), its claim (`claim-K`) or a lane
    /// gone (`gone-I`). Queued watch events can outlive a withdrawal or unclaim, so confirm on-disk presence before
    /// flipping an unpublished module or unclaimed slot back to true.
    fn note(&mut self, stripe: &Stripe, name: &[u8]) {
        let number = |s: &[u8]| std::str::from_utf8(s).ok()?.parse::<usize>().ok();
        if let Some(k) = number(name) && k < self.published.len() {
            if !self.published[k] && stripe.published(k) {
                self.set_published(k);
            }
        } else if let Some(k) = name.strip_prefix(b"claim-").and_then(number) && k < self.claimed.len() {
            if !self.claimed[k] && stripe.dir.join(format!("claim-{k}")).is_file() {
                self.claimed[k] = true;
            }
        } else if let Some(i) = name.strip_prefix(b"gone-").and_then(number) && i < self.gone.len() && !self.gone[i] {
            self.gone[i] = true;
            self.released = true;
        }
    }

    /// Publish module `k`'s checkpoint `row`: published for this lane from now on, before its watch reports it.
    fn publish(&mut self, stripe: &Stripe, k: usize, row: &Value) {
        stripe.publish(k, row);
        self.set_published(k);
    }

    fn is_published(&self, k: usize) -> bool { self.published[k] }

    fn is_claimed(&self, k: usize) -> bool { self.claimed[k] }
}

fn validate_dep_sections_with(
    sections: &[(u32, crate::artifact::Hash)],
    dep_end: usize,
    kernel_hash: impl Fn(usize) -> Option<crate::artifact::Hash>,
) -> bool {
    if sections.len() != dep_end {
        return false;
    }
    let mut seen = vec![false; dep_end];
    for &(idx, hash) in sections {
        let i = idx as usize;
        if i >= dep_end || std::mem::replace(&mut seen[i], true) {
            return false;
        }
        if kernel_hash(i) != Some(hash) {
            return false;
        }
    }
    true
}

fn validate_dep_sections(
    sections: &[(u32, crate::artifact::Hash)],
    dep_end: usize,
    artifacts: &super::artifacts::Artifacts,
) -> bool {
    validate_dep_sections_with(sections, dep_end, |i| artifacts.kernel_hash(i))
}

/// The identity of modules `0..n`, the base a kernel image is over: their artifacts' hashes in order, as
/// [`super::deps::DependencySet::key_of`] makes it. The first `deps` are the set's, whose hashes `set_hashes` are (the
/// environment holds no artifact of them); the others this build built, whose artifact `built` gives. None when one has
/// none.
fn base_identity(n: usize, deps: usize, set_hashes: Option<&[crate::artifact::Hash]>,
    mut built: impl FnMut(usize) -> Option<crate::artifact::Hash>) -> Option<crate::artifact::Hash>
{
    let mut h = blake3::Hasher::new();
    for k in 0..n {
        let artifact = if k < deps { set_hashes?.get(k).copied()? } else { built(k)? };
        h.update(&artifact);
    }
    Some(*h.finalize().as_bytes())
}

/// Minimum number of cached workspace modules before caching a workspace-prefix kernel image.
const MIN_WS_KERNEL_IMAGE_MODULES: usize = 16;

/// The key of the workspace kernel image over the base whose kernel sections are `dep_sections` and whose artifacts'
/// identity is `base_artifacts`, of the workspace modules `prefix` (slot, name, artifact).
fn ws_kernel_image_key(
    dep_sections: &[(u32, crate::artifact::Hash)],
    base_artifacts: &crate::artifact::Hash,
    prefix: &[(usize, &str, crate::artifact::Hash)],
) -> String {
    let mut h = blake3::Hasher::new();
    h.update(b"leap-ws-kernel-image-v2\0");
    h.update(&(dep_sections.len() as u64).to_le_bytes());
    for &(idx, hash) in dep_sections {
        h.update(&idx.to_le_bytes());
        h.update(&hash);
    }
    h.update(base_artifacts);
    h.update(&(prefix.len() as u64).to_le_bytes());
    for &(k, name, hash) in prefix {
        h.update(&(k as u32).to_le_bytes());
        h.update(&(name.len() as u64).to_le_bytes());
        h.update(name.as_bytes());
        h.update(&hash);
    }
    KernelImageKeys::workspace().key(h.finalize().as_bytes())
}

fn validate_ws_sections_structure(
    sections: &[(u32, crate::artifact::Hash)],
    dep_sections: &[(u32, crate::artifact::Hash)],
    prefix_indices: &[usize],
) -> bool {
    if sections.len() != dep_sections.len() + prefix_indices.len() {
        return false;
    }
    if &sections[..dep_sections.len()] != dep_sections {
        return false;
    }
    let mut expected: rustc_hash::FxHashSet<u32> = prefix_indices.iter().map(|&k| k as u32).collect();
    if expected.len() != prefix_indices.len() {
        return false;
    }
    for &(idx, _) in &sections[dep_sections.len()..] {
        if !expected.remove(&idx) {
            return false;
        }
    }
    expected.is_empty()
}

fn partition_ws_fallback_prefix(
    prefix_order: &[(usize, crate::artifact::Hash, bool)],
    settled: &[bool],
) -> (Vec<(usize, crate::artifact::Hash, bool)>, Vec<usize>) {
    let mut replay = Vec::new();
    let mut clear = Vec::new();
    for &(j, art_hash, from_user_cache) in prefix_order {
        if settled[j] {
            replay.push((j, art_hash, from_user_cache));
        } else {
            clear.push(j);
        }
    }
    (replay, clear)
}

fn validate_ws_sections_with(
    sections: &[(u32, crate::artifact::Hash)],
    dep_count: usize,
    prefix_artifacts: &[(usize, crate::artifact::Hash)],
    kernel_hash: impl Fn(usize) -> Option<crate::artifact::Hash>,
    artifact_hash: impl Fn(usize) -> Option<crate::artifact::Hash>,
) -> bool {
    if sections.len() != dep_count + prefix_artifacts.len() {
        return false;
    }
    if !validate_dep_sections_with(&sections[..dep_count], dep_count, &kernel_hash) {
        return false;
    }
    let mut expected: rustc_hash::FxHashMap<u32, crate::artifact::Hash> =
        rustc_hash::FxHashMap::with_capacity_and_hasher(prefix_artifacts.len(), Default::default());
    for &(k, art_hash) in prefix_artifacts {
        if expected.insert(k as u32, art_hash).is_some() {
            return false;
        }
    }
    for &(idx, hash) in &sections[dep_count..] {
        let Some(expected_art) = expected.remove(&idx) else {
            return false;
        };
        if kernel_hash(idx as usize) != Some(hash) || artifact_hash(idx as usize) != Some(expected_art) {
            return false;
        }
    }
    expected.is_empty()
}

fn validate_ws_sections(
    sections: &[(u32, crate::artifact::Hash)],
    dep_count: usize,
    prefix_artifacts: &[(usize, crate::artifact::Hash)],
    artifacts: &super::artifacts::Artifacts,
) -> bool {
    validate_ws_sections_with(sections, dep_count, prefix_artifacts, |i| artifacts.kernel_hash(i), |i| artifacts.artifact(i))
}

fn publish_kernel_image_with_lease(
    mut lease: super::cache::Lease,
    image: &Path,
    sections: &[(u32, crate::artifact::Hash)],
    manifest: Option<&WsKernelManifest>,
) -> std::io::Result<()> {
    lease.try_prepare_snapshot(|staging| {
        let dst = staging.join("kernel.image");
        match fs::hard_link(image, &dst) {
            Ok(()) => {}
            Err(e) if matches!(e.kind(), std::io::ErrorKind::StorageFull | std::io::ErrorKind::QuotaExceeded) => return Err(e),
            Err(_) => { fs::copy(image, &dst)?; }
        }
        fs::write(staging.join(super::driver::KERNEL_SECTIONS_FILE), super::driver::encode_kernel_sections_pairs(sections))?;
        if let Some(manifest) = manifest {
            let bytes = bincode::serialize(manifest).map_err(std::io::Error::other)?;
            fs::write(staging.join(WS_MANIFEST_FILE), bytes)?;
        }
        Ok(())
    })?;
    lease.try_published()
}

pub(super) fn hash_dep_sections(dep_sections: &[(u32, crate::artifact::Hash)]) -> crate::artifact::Hash {
    let mut sorted: Vec<(u32, crate::artifact::Hash)> = dep_sections.to_vec();
    sorted.sort_unstable_by_key(|&(idx, _)| idx);
    let mut h = blake3::Hasher::new();
    h.update(b"leap-dep-sections-v1\0");
    h.update(&(sorted.len() as u64).to_le_bytes());
    for (idx, hash) in sorted {
        h.update(&idx.to_le_bytes());
        h.update(&hash);
    }
    *h.finalize().as_bytes()
}

fn same_dep_section_set(a: &[(u32, crate::artifact::Hash)], b: &[(u32, crate::artifact::Hash)]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    if a == b {
        return true;
    }
    let mut sa: Vec<(u32, crate::artifact::Hash)> = a.to_vec();
    let mut sb: Vec<(u32, crate::artifact::Hash)> = b.to_vec();
    sa.sort_unstable_by_key(|&(idx, _)| idx);
    sb.sort_unstable_by_key(|&(idx, _)| idx);
    sa == sb
}

fn validate_ws_manifest_against_sections(
    manifest: &WsKernelManifest,
    sections: &[(u32, crate::artifact::Hash)],
    dep_sections: &[(u32, crate::artifact::Hash)],
) -> bool {
    if manifest.version != WS_MANIFEST_VERSION
        || manifest.dep_count != dep_sections.len()
        || manifest.dep_sections_hash != hash_dep_sections(dep_sections)
        || sections.len() != dep_sections.len() + manifest.modules.len()
        || !same_dep_section_set(&sections[..dep_sections.len()], dep_sections)
    {
        return false;
    }
    let dep_count = dep_sections.len();
    let ws_len = manifest.modules.len();
    for (i, e) in manifest.modules.iter().enumerate() {
        if (e.index as usize) < dep_count {
            return false;
        }
        if i > 0 && e.index <= manifest.modules[i - 1].index {
            return false;
        }
    }
    let mut seen = vec![false; ws_len];
    for &(idx, k_hash) in &sections[dep_count..] {
        let Ok(pos) = manifest.modules.binary_search_by_key(&idx, |e| e.index) else { return false };
        if seen[pos] || manifest.modules[pos].kernel_hash != k_hash {
            return false;
        }
        seen[pos] = true;
    }
    true
}

fn validate_ws_sections_for_capture(
    sections: &[(u32, crate::artifact::Hash)],
    dep_end: usize,
    prefix_artifacts: &[(usize, crate::artifact::Hash)],
    manifest: &WsKernelManifest,
    artifacts: &super::artifacts::Artifacts,
) -> bool {
    if sections.len() < dep_end || !validate_dep_sections_with(&sections[..dep_end], dep_end, |i| artifacts.kernel_hash(i)) {
        return false;
    }
    if !validate_ws_manifest_against_sections(manifest, sections, &sections[..dep_end]) {
        return false;
    }
    for &(k, art_hash) in prefix_artifacts {
        let Ok(pos) = manifest.modules.binary_search_by_key(&(k as u32), |e| e.index) else { return false };
        let entry = &manifest.modules[pos];
        if entry.artifact != art_hash
            || artifacts.artifact(k) != Some(art_hash)
            || artifacts.kernel_hash(k) != Some(entry.kernel_hash)
        {
            return false;
        }
    }
    true
}

pub(super) fn has_ws_kernel_candidates(cache_source: &Path) -> bool {
    let keys = KernelImageKeys::workspace();
    let ws_root = super::cache::ws_kernel_root(cache_source);
    let Ok(rd) = fs::read_dir(&ws_root) else { return false };
    for entry in rd.flatten() {
        if entry.file_type().is_ok_and(|t| t.is_dir())
            && entry.file_name().to_str().is_some_and(|n| keys.matches(n))
        {
            return true;
        }
    }
    false
}

/// Precompute `UserCache` module keys and wave lookups for all selected workspace modules in `layout`
/// (returning results that `Zygote::new` and `Zygote::publish_cached` consume without duplicate hashing/I/O).
pub(super) fn precompute_user_cache(
    layout: &Layout,
    selected: &[bool],
    c: &CacheInputs<'_>,
) -> PrecomputedUserCache {
    let n = layout.names.len();
    let to_key: Vec<usize> = (layout.deps..n).filter(|&k| selected[k]).collect();
    let keys = super::par::map(&to_key, |&k| {
        let settings = c.settings.get(&layout.names[k]).map_or("", |raw| raw.get());
        let native_key = c.native_keys.get(&layout.names[k]).map(String::as_str);
        let key = super::driver::module_cache_key(layout, &c.base, k, settings, native_key);
        (key, c.cache.has_module(&key))
    });
    let mut module_keys = vec![None; n];
    let mut unrecorded = vec![false; n];
    for (&k, (key, recorded)) in to_key.iter().zip(keys) {
        module_keys[k] = Some(key);
        unrecorded[k] = !recorded;
    }
    let workspace = std::env::current_dir().unwrap_or_default();
    let canon_ws = super::user_cache::canonical_path(&workspace);
    let raw_paths: Vec<&Path> = to_key.iter().map(|&k| layout.files[k].as_path()).collect();
    let resolved_paths = super::user_cache::canonicalize_sources(&raw_paths);
    let mut source_paths: Vec<Option<(std::path::PathBuf, std::path::PathBuf)>> = vec![None; n];
    for (&k, pair) in to_key.iter().zip(resolved_paths) {
        source_paths[k] = Some(pair);
    }

    let mut importers: Vec<Vec<usize>> = vec![Vec::new(); n];
    let mut remaining_deps: Vec<usize> = vec![0; n];
    let mut queue: std::collections::VecDeque<usize> = std::collections::VecDeque::new();
    for k in layout.deps..n {
        if !selected[k] { continue; }
        let mut cnt = 0usize;
        for &(j, _) in &layout.imports[k] {
            if j >= layout.deps && selected[j] {
                importers[j].push(k);
                cnt += 1;
            }
        }
        remaining_deps[k] = cnt;
        if cnt == 0 {
            queue.push_back(k);
        }
    }
    let mut hits: Vec<Option<Option<PrecomputedHit>>> = (0..n).map(|_| None).collect();
    let mut resolved_art: Vec<Option<crate::artifact::Hash>> = vec![None; n];
    let mut resolved_digests: Vec<Option<super::interface::ModuleDigests>> = vec![None; n];
    let mut resolved_iface: Vec<bool> = vec![false; n];
    for (j, &d) in c.set_digests.iter().take(layout.deps).enumerate() {
        resolved_digests[j] = Some(d);
    }

    // Phase 1: topological candidate walk (index metadata only, no file hashing).
    let mut candidates: Vec<(usize, super::user_cache::CandidateEntry, bool, Option<crate::artifact::Hash>, super::interface::ModuleDigests)> = Vec::new();
    let mut misses: Vec<usize> = Vec::new();
    while let Some(k) = queue.pop_front() {
        let module = module_keys[k].as_ref().expect("a selected module's module key");
        let (norm_src, real_src) = source_paths[k].as_ref().expect("source path resolved");
        let artifact = |j| resolved_art[j];
        let dep_iface = layout.imports[k].iter().any(|&(j, _)| resolved_iface[j]);
        let reject_stand_in = c.native_keys.get(&layout.names[k]).is_some_and(|nk| nk.starts_with("u:"))
            && layout.oleans[k].is_none();
        let pref = (!reject_stand_in)
            .then(|| c.preferred_stand_ins.get(&layout.names[k]))
            .flatten();
        let try_read = |key: &crate::artifact::Hash| -> Option<super::user_cache::CandidateEntry> {
            let cand = c.cache.read_candidate(key, norm_src, real_src, &canon_ws, c.leap_only, pref)?;
            if reject_stand_in && (cand.from_stand_in || super::user_cache::stand_in_artifact(c.cache, &cand.artifact)) {
                return None;
            }
            Some(cand)
        };
        let trans_info = layout.imports[k].iter().map(|(j, flags)| {
            let dep_md = resolved_digests[*j]?;
            Some((
                super::interface::ImportEdge {
                    module: &layout.names[*j],
                    public: flags.contains('p'),
                    all: flags.contains('a'),
                    meta: flags.contains('m'),
                },
                dep_md,
            ))
        }).collect::<Option<Vec<_>>>().map(|edges| super::interface::compute_import_and_trans(layout.module[k], edges));
        // Never accept an exact-key hit when any direct import is an un-repacked interface hit.
        let exact = if dep_iface {
            None
        } else {
            super::driver::cache_key(layout, module, c.set_hashes, k, artifact)
                .and_then(|key| try_read(&key))
        };
        let found = if let Some(cand) = exact {
            let ik = trans_info.as_ref().map(|(trace, _)| super::user_cache::UserCache::interface_key(module, layout.module[k], trace));
            Some((cand, false, ik))
        } else if let Some((trace, _)) = trans_info.as_ref() {
            let ik = super::user_cache::UserCache::interface_key(module, layout.module[k], trace);
            try_read(&ik).map(|cand| (cand, true, Some(ik)))
        } else {
            None
        };
        if let Some((cand, from_iface, iface_key)) = found {
            let self_d = if k < layout.dep_end {
                super::interface::SelfDigests::opaque(cand.artifact)
            } else {
                cand.self_digests.unwrap_or_else(|| super::interface::SelfDigests::opaque(cand.artifact))
            };
            let trans_d = trans_info.map(|(_, t)| t).unwrap_or(super::interface::TransDigests {
                pub_hash: [0; 32], meta_hash: [0; 32], all_hash: [0; 32], legacy_hash: [0; 32],
            });
            let digests = super::interface::ModuleDigests { self_d, trans_d };
            resolved_art[k] = Some(cand.artifact);
            resolved_digests[k] = Some(digests);
            resolved_iface[k] = from_iface;
            candidates.push((k, cand, from_iface, iface_key, digests));
            for &d in &importers[k] {
                remaining_deps[d] -= 1;
                if remaining_deps[d] == 0 {
                    queue.push_back(d);
                }
            }
        } else {
            misses.push(k);
        }
    }

    // Phase 2: validate all candidate entries in parallel, loading file stamps only when needed.
    let validated: Vec<Option<super::user_cache::Entry>> = if candidates.is_empty() {
        Vec::new()
    } else {
        if candidates.iter().any(|(_, cand, ..)| cand.needs_file_stamps()) && c.cache.has_index_entries() {
            c.cache.preload_stamps(&canon_ws);
        }
        if candidates.len() >= 4 {
            super::par::map(&candidates, |(_, cand, ..)| c.cache.validate_candidate_ref(cand, &canon_ws))
        } else {
            candidates.iter().map(|(_, cand, ..)| c.cache.validate_candidate_ref(cand, &canon_ws)).collect()
        }
    };

    // Phase 3: commit validated hits and cascade-invalidate any failed candidates.
    let mut invalidated = vec![false; n];
    let mut any_invalidated = false;
    let mut invalidated_order = Vec::new();
    for ((k, _, from_iface, iface_key, digests), entry_opt) in candidates.into_iter().zip(validated) {
        if layout.imports[k].iter().any(|&(j, _)| invalidated[j]) || entry_opt.is_none() {
            invalidated[k] = true;
            any_invalidated = true;
            resolved_art[k] = None;
            resolved_digests[k] = None;
            resolved_iface[k] = false;
            invalidated_order.push(k);
        } else {
            hits[k] = Some(Some(PrecomputedHit { entry: entry_opt.unwrap(), from_iface, iface_key, digests }));
        }
    }
    for k in misses {
        if layout.imports[k].iter().any(|&(j, _)| invalidated[j]) {
            invalidated[k] = true;
            invalidated_order.push(k);
        } else {
            hits[k] = Some(None);
        }
    }

    // Phase 4: rare fallback for any invalidated candidates and their full selected downstream closure.
    if any_invalidated {
        let mut cursor = 0usize;
        while cursor < invalidated_order.len() {
            let k = invalidated_order[cursor];
            cursor += 1;
            for &d in &importers[k] {
                if !invalidated[d] {
                    invalidated[d] = true;
                    invalidated_order.push(d);
                }
            }
        }
        let mut rem_inv: Vec<usize> = vec![0; n];
        let mut ready: Vec<usize> = Vec::new();
        for &k in &invalidated_order {
            let mut cnt = 0usize;
            for &(j, _) in &layout.imports[k] {
                if j >= layout.deps && selected[j] && resolved_art[j].is_none() {
                    cnt += 1;
                }
            }
            rem_inv[k] = cnt;
            if cnt == 0 {
                ready.push(k);
            }
        }
        while !ready.is_empty() {
            let wave = std::mem::take(&mut ready);
            let entries = super::par::map(&wave, |&k| {
                let module = module_keys[k].as_ref().expect("a selected module's module key");
                let (norm_src, real_src) = source_paths[k].as_ref().expect("source path resolved");
                let artifact = |j| resolved_art[j];
                let dep_iface = layout.imports[k].iter().any(|&(j, _)| resolved_iface[j]);
                let reject_stand_in = c.native_keys.get(&layout.names[k]).is_some_and(|nk| nk.starts_with("u:"))
                    && layout.oleans[k].is_none();
                let pref = (!reject_stand_in)
                    .then(|| c.preferred_stand_ins.get(&layout.names[k]))
                    .flatten();
                let try_lookup = |key: &crate::artifact::Hash| -> Option<super::user_cache::Entry> {
                    c.cache.lookup_in_precomputed(key, norm_src, real_src, &canon_ws, c.leap_only, pref)
                        .filter(|entry| !(reject_stand_in && super::user_cache::stand_in(c.cache, entry)))
                };
                let trans_info = layout.imports[k].iter().map(|(j, flags)| {
                    let dep_md = resolved_digests[*j]?;
                    Some((
                        super::interface::ImportEdge {
                            module: &layout.names[*j],
                            public: flags.contains('p'),
                            all: flags.contains('a'),
                            meta: flags.contains('m'),
                        },
                        dep_md,
                    ))
                }).collect::<Option<Vec<_>>>().map(|edges| super::interface::compute_import_and_trans(layout.module[k], edges));
                let exact = if dep_iface {
                    None
                } else {
                    super::driver::cache_key(layout, module, c.set_hashes, k, artifact)
                        .and_then(|key| try_lookup(&key))
                };
                let (entry, from_iface, iface_key) = if let Some(e) = exact {
                    let ik = trans_info.as_ref().map(|(trace, _)| super::user_cache::UserCache::interface_key(module, layout.module[k], trace));
                    (e, false, ik)
                } else {
                    let (trace, _) = trans_info.as_ref()?;
                    let ik = super::user_cache::UserCache::interface_key(module, layout.module[k], trace);
                    let e = try_lookup(&ik)?;
                    (e, true, Some(ik))
                };
                let self_d = if k < layout.dep_end {
                    super::interface::SelfDigests::opaque(entry.artifact)
                } else {
                    entry.self_digests.unwrap_or_else(|| super::interface::SelfDigests::opaque(entry.artifact))
                };
                let trans_d = trans_info.map(|(_, t)| t).unwrap_or(super::interface::TransDigests {
                    pub_hash: [0; 32], meta_hash: [0; 32], all_hash: [0; 32], legacy_hash: [0; 32],
                });
                Some(PrecomputedHit { entry, from_iface, iface_key, digests: super::interface::ModuleDigests { self_d, trans_d } })
            });
            for (k, hit) in wave.into_iter().zip(entries) {
                if let Some(ref h) = hit {
                    resolved_art[k] = Some(h.entry.artifact);
                    resolved_digests[k] = Some(h.digests);
                    resolved_iface[k] = h.from_iface;
                    for &d in &importers[k] {
                        if invalidated[d] {
                            rem_inv[d] -= 1;
                            if rem_inv[d] == 0 {
                                ready.push(d);
                            }
                        }
                    }
                }
                hits[k] = Some(hit);
            }
        }
    }
    if c.cache.stamps_loaded() {
        c.cache.flush_and_release_stamps();
    }
    let (baseline_overrides, baseline_consistent) = resolve_kernel_baseline(layout, selected, c, &hits);
    crate::elab::return_freed_memory();
    PrecomputedUserCache { module_keys, unrecorded, hits, baseline_overrides, baseline_consistent, canon_ws, source_paths }
}

fn exact_required_mask(layout: &Layout, selected: &[bool]) -> (bool, Vec<bool>) {
    let exact_all = std::env::var_os("LEAP_EXACT_SET").is_some_and(|v| v == "1");
    let targets = (!exact_all)
        .then(|| std::env::var("LEAP_EXACT_TARGETS").ok())
        .flatten()
        .and_then(|raw| serde_json::from_str::<Vec<String>>(&raw).ok());
    exact_required_mask_from(layout, selected, exact_all, targets.as_deref())
}

fn exact_required_mask_from(
    layout: &Layout,
    selected: &[bool],
    exact_all: bool,
    targets: Option<&[String]>,
) -> (bool, Vec<bool>) {
    let n = layout.names.len();
    if exact_all {
        let mask = (0..n).map(|k| k >= layout.deps && selected[k]).collect();
        return (true, mask);
    }
    let mut mask = vec![false; n];
    let Some(targets) = targets else {
        return (false, mask);
    };
    if targets.is_empty() {
        return (false, mask);
    }
    let roots: rustc_hash::FxHashSet<&str> = targets.iter().map(String::as_str).collect();
    for k in layout.deps..n {
        if selected[k] && roots.contains(layout.names[k].as_str()) {
            mask[k] = true;
        }
    }
    for d in (layout.deps..n).rev() {
        if !mask[d] {
            continue;
        }
        for &(j, _) in &layout.imports[d] {
            if j >= layout.deps && selected[j] {
                mask[j] = true;
            }
        }
    }
    (false, mask)
}

fn repacked_status_row(row: &Value, new_hash: &crate::artifact::Hash, on_baseline_override: bool) -> Value {
    let mut updated = row.clone();
    updated["artifact"] = serde_json::json!(crate::artifact::hex(new_hash));
    if on_baseline_override {
        updated["ifaceHit"] = serde_json::json!(true);
    } else if let Some(obj) = updated.as_object_mut() {
        obj.remove("ifaceHit");
    }
    updated
}

/// When a private edit changed a `module` file `k` (`V_0 -> V_1`) without changing `pub_hash` or `kernel_pub_hash`,
/// downstream `iface_hit` modules still carry consistent manifests over `V_0`. If every unpublished module that
/// transitively imports `k` is a `module` file without `import all` reaching `k` (and `k` is not required to hold
/// an exact manifest via `LEAP_EXACT_SET=1` or `LEAP_EXACT_TARGETS`), substitute `V_0` as `k`'s kernel/restore
/// baseline so all downstream `iface_hit` modules and any cached `ws_kernel_image` match without kernel-only repacking.
fn resolve_kernel_baseline(
    layout: &Layout,
    selected: &[bool],
    c: &CacheInputs<'_>,
    hits: &[Option<Option<PrecomputedHit>>],
) -> (Vec<Option<crate::artifact::Hash>>, Vec<bool>) {
    let (exact_all, exact_required) = exact_required_mask(layout, selected);
    resolve_kernel_baseline_with(layout, selected, c, hits, exact_all, exact_required)
}

fn resolve_kernel_baseline_with(
    layout: &Layout,
    selected: &[bool],
    c: &CacheInputs<'_>,
    hits: &[Option<Option<PrecomputedHit>>],
    exact_all: bool,
    exact_required: Vec<bool>,
) -> (Vec<Option<crate::artifact::Hash>>, Vec<bool>) {
    let n = layout.names.len();
    let empty = || (vec![None; n], vec![false; n]);
    if exact_all {
        return empty();
    }
    let mut needed = vec![false; n];
    let mut non_mod_reach = exact_required;
    let mut any_unpublished = false;
    for u in layout.deps..n {
        if !selected[u] || hits[u].as_ref().and_then(|o| o.as_ref()).is_some() {
            continue;
        }
        any_unpublished = true;
        let u_non_mod = !layout.module[u];
        for (j, flags) in &layout.imports[u] {
            needed[*j] = true;
            if u_non_mod || flags.contains('a') {
                non_mod_reach[*j] = true;
            }
        }
    }
    if !any_unpublished {
        return empty();
    }
    for d in (layout.deps..n).rev() {
        if !needed[d] {
            continue;
        }
        for (j, flags) in &layout.imports[d] {
            needed[*j] = true;
            if non_mod_reach[d] || flags.contains('a') {
                non_mod_reach[*j] = true;
            }
        }
    }
    let iface_needed: Vec<usize> = (layout.dep_end..n)
        .filter(|&k| needed[k] && hits[k].as_ref().and_then(|o| o.as_ref()).is_some_and(|h| h.from_iface))
        .collect();
    if iface_needed.is_empty() {
        return empty();
    }
    let store = c.cache.store();
    let manifests_vec: Vec<Option<Vec<crate::artifact::Import>>> = super::par::map(&iface_needed, |&k| {
        let art_hash = hits[k].as_ref()?.as_ref()?.entry.artifact;
        let art = Artifact::open(store, &art_hash).ok()?;
        art.manifest().ok()
    });
    let mut iface_manifests: rustc_hash::FxHashMap<usize, Vec<crate::artifact::Import>> =
        rustc_hash::FxHashMap::with_capacity_and_hasher(iface_needed.len(), Default::default());
    for (&k, m) in iface_needed.iter().zip(manifests_vec) {
        if let Some(m) = m {
            iface_manifests.insert(k, m);
        }
    }

    // Collect candidate baseline hash `V_0` referenced by `iface_needed` direct importers for each exact-hit boundary.
    let mut candidate_v0: Vec<Option<Option<crate::artifact::Hash>>> = vec![None; n];
    for (&d, manifest) in &iface_manifests {
        for &(j, _) in &layout.imports[d] {
            if j < layout.dep_end || !needed[j] || non_mod_reach[j] {
                continue;
            }
            let Some(Some(hj)) = hits[j].as_ref() else { continue };
            if hj.from_iface {
                continue;
            }
            let Some(v0) = manifest.iter().find(|imp| imp.module == layout.names[j]).map(|imp| imp.hash) else {
                continue;
            };
            if v0 == hj.entry.artifact {
                continue;
            }
            match candidate_v0[j] {
                None => candidate_v0[j] = Some(Some(v0)),
                Some(Some(prev)) if prev == v0 => {}
                _ => candidate_v0[j] = Some(None),
            }
        }
    }

    let mut effective_art: Vec<Option<crate::artifact::Hash>> = vec![None; n];
    let mut name_to_effective: rustc_hash::FxHashMap<&str, crate::artifact::Hash> =
        rustc_hash::FxHashMap::with_capacity_and_hasher(n, Default::default());
    for (j, &h) in c.set_hashes.iter().take(layout.deps).enumerate() {
        effective_art[j] = Some(h);
        name_to_effective.insert(layout.names[j].as_str(), h);
    }
    let mut baseline_overrides = vec![None; n];
    let mut baseline_consistent = vec![false; n];
    let mut any_consistent = false;

    for k in layout.deps..n {
        if !needed[k] {
            continue;
        }
        let Some(Some(hk)) = hits[k].as_ref() else { continue };
        if !hk.from_iface {
            let mut chosen = hk.entry.artifact;
            if let Some(Some(v0)) = candidate_v0[k]
                && let Ok(v0_art) = Artifact::open(store, &v0)
                && let Ok(mod_bytes) = v0_art.section(Section::Module)
                && let Ok(data) = crate::json::from_slice_deep::<ModuleData>(mod_bytes)
                && let Some(v0_self) = data.self_digests
                && v0_self.pub_hash == hk.digests.self_d.pub_hash
                && v0_self.meta_hash == hk.digests.self_d.meta_hash
                && v0_self.kernel_pub_hash == hk.digests.self_d.kernel_pub_hash
                && v0_art.header.module == layout.names[k]
                && v0_art.header.direct.len() == layout.imports[k].len()
                && v0_art.header.direct.iter().zip(&layout.imports[k]).all(|(d, (j, flags))| {
                    d.module == layout.names[*j]
                        && d.public == flags.contains('p')
                        && d.all == flags.contains('a')
                        && d.meta == flags.contains('m')
                })
                && v0_art.manifest().is_ok_and(|m| {
                    m.iter().all(|imp| imp.module == layout.names[k] || name_to_effective.get(imp.module.as_str()) == Some(&imp.hash))
                })
            {
                baseline_overrides[k] = Some(v0);
                chosen = v0;
            }
            effective_art[k] = Some(chosen);
            name_to_effective.insert(layout.names[k].as_str(), chosen);
        } else if let Some(manifest) = iface_manifests.get(&k)
            && layout.imports[k].iter().all(|&(j, _)| effective_art[j].is_some())
            && manifest.iter().all(|imp| imp.module == layout.names[k] || name_to_effective.get(imp.module.as_str()) == Some(&imp.hash))
        {
            baseline_consistent[k] = true;
            any_consistent = true;
            effective_art[k] = Some(hk.entry.artifact);
            name_to_effective.insert(layout.names[k].as_str(), hk.entry.artifact);
        }
    }

    if !any_consistent {
        return empty();
    }
    (baseline_overrides, baseline_consistent)
}

/// Scan `ws_kernel_root(cache_source)` for a cached workspace kernel image compatible with `dep_sections` and the
/// current build's selected cached modules (superset or partial prefix), returning the highest-coverage eligible
/// image with its lease held.
///
/// Soundness invariant: `leap-kernel` forbids re-registering any module name already committed in an image, so an
/// image is eligible only if every image module that is selected in this build is a `UserCache` hit whose artifact
/// hash matches the image's manifest entry. Image modules not selected in this build are invisible to all selected
/// modules (`enter_module_view` isolates visibility to transitive imports).
pub(super) fn select_reusable_ws_kernel(
    cache_source: &Path,
    dep_sections: &[(u32, crate::artifact::Hash)],
    base_artifacts: &crate::artifact::Hash,
    layout: &Layout,
    selected: &[bool],
    precomputed: &PrecomputedUserCache,
) -> Option<PreselectedWsKernel> {
    let mut selected_by_name: rustc_hash::FxHashMap<&str, Option<crate::artifact::Hash>> =
        rustc_hash::FxHashMap::default();
    let mut cached_needed_count = 0usize;
    let mut uncached_selected = false;
    for k in layout.deps..layout.names.len() {
        if !selected[k] { continue; }
        let art = precomputed.baseline_overrides[k].or_else(|| {
            precomputed.hits[k].as_ref().and_then(|o| o.as_ref())
                .filter(|h| !h.from_iface || precomputed.baseline_consistent[k])
                .map(|h| h.entry.artifact)
        });
        if art.is_some() {
            cached_needed_count += 1;
        } else {
            uncached_selected = true;
        }
        selected_by_name.insert(layout.names[k].as_str(), art);
    }
    if !uncached_selected || cached_needed_count < MIN_WS_KERNEL_IMAGE_MODULES {
        return None;
    }
    find_ws_kernel(cache_source, dep_sections, base_artifacts, &selected_by_name, MIN_WS_KERNEL_IMAGE_MODULES)
}

/// A full hit lets the CLI pack a single edit's entire common prefix or
/// leave a multi-module plan intact for the lane scheduler.
pub(crate) fn covers_workspace_hits(
    base: super::deps::SetView<'_>,
    hits: &[(&str, &super::user_cache::Entry)],
    misses: &rustc_hash::FxHashSet<&str>,
) -> bool {
    let source = crate::elab::lean_meta::cache_dir();
    let base_key = base.key();
    let Some(sections) = super::driver::try_read_dep_kernel_sections(&base_key, base.len(), &source) else { return false };
    let selected = hits.iter().map(|&(name, e)| (name, Some(e.artifact)))
        .chain(misses.iter().map(|&name| (name, None))).collect();
    find_ws_kernel(&source, &sections, &base_key, &selected, hits.len()).is_some()
}

pub(super) fn build_dep_kernel_manifest(
    dep_count: usize,
    dep_sections: &[(u32, crate::artifact::Hash)],
    base_artifacts: &crate::artifact::Hash,
    modules: impl Iterator<Item = (u32, String, crate::artifact::Hash, crate::artifact::Hash)>,
) -> WsKernelManifest {
    WsKernelManifest {
        version: WS_MANIFEST_VERSION,
        dep_count,
        dep_sections_hash: hash_dep_sections(dep_sections),
        base_artifacts: *base_artifacts,
        modules: modules
            .map(|(index, name, artifact, kernel_hash)| WsKernelManifestEntry { index, name, artifact, kernel_hash })
            .collect(),
    }
}

/// Build and validate a dependency-set kernel manifest covering all non-toolchain modules (`toolchain_len..dep_end`),
/// including both pre-existing dependencies from a layered base set (`toolchain_len..layout_deps`) and newly built
/// dependencies (`layout_deps..dep_end`).
fn build_dep_kernel_manifest_for_range(
    installed: &[(u32, crate::artifact::Hash)],
    toolchain_len: usize,
    layout_deps: usize,
    dep_end: usize,
    names: &[String],
    base_hashes: &[crate::artifact::Hash],
    dep_hashes: &[crate::artifact::Hash],
    artifacts: &super::artifacts::Artifacts,
) -> Option<WsKernelManifest> {
    build_dep_kernel_manifest_with(
        installed,
        toolchain_len,
        layout_deps,
        dep_end,
        names,
        base_hashes,
        dep_hashes,
        |k| artifacts.kernel_hash(k),
    )
}

#[allow(clippy::too_many_arguments)]
fn build_dep_kernel_manifest_with(
    installed: &[(u32, crate::artifact::Hash)],
    toolchain_len: usize,
    layout_deps: usize,
    dep_end: usize,
    names: &[String],
    base_hashes: &[crate::artifact::Hash],
    dep_hashes: &[crate::artifact::Hash],
    kernel_hash: impl Fn(usize) -> Option<crate::artifact::Hash>,
) -> Option<WsKernelManifest> {
    if installed.len() != dep_end
        || toolchain_len == 0
        || toolchain_len > layout_deps
        || dep_end <= layout_deps
        || names.len() < dep_end
        || base_hashes.len() < layout_deps
        || dep_hashes.len() < dep_end - layout_deps
    {
        return None;
    }
    let manifest = build_dep_kernel_manifest(
        toolchain_len,
        &installed[..toolchain_len],
        &super::deps::DependencySet::key_of(&base_hashes[..toolchain_len]),
        (toolchain_len..dep_end).filter_map(|k| {
            let art_hash = if k < layout_deps { base_hashes[k] } else { dep_hashes[k - layout_deps] };
            let k_hash = kernel_hash(k)?;
            Some((k as u32, names[k].clone(), art_hash, k_hash))
        }),
    );
    if manifest.modules.len() != dep_end - toolchain_len {
        return None;
    }
    validate_ws_manifest_against_sections(&manifest, installed, &installed[..toolchain_len])
        .then_some(manifest)
}

/// A short tail is cheaper to replay than to capture. Require a whole image for small
/// closures and at least one capture's worth of hits when projecting a larger one.
pub(super) fn workspace_projection_min_matches(count: usize) -> usize {
    count.saturating_sub(MIN_WS_KERNEL_IMAGE_MODULES - 1).max(MIN_WS_KERNEL_IMAGE_MODULES).min(count)
}

/// A cached workspace kernel image over the base whose kernel sections are `dep_sections` and whose artifacts' identity is
/// `base_artifacts` ([`super::deps::DependencySet::key_of`]), covering the selected modules `selected_by_name`.
pub(super) fn find_ws_kernel(
    cache_source: &Path,
    dep_sections: &[(u32, crate::artifact::Hash)],
    base_artifacts: &crate::artifact::Hash,
    selected_by_name: &rustc_hash::FxHashMap<&str, Option<crate::artifact::Hash>>,
    min_matches: usize,
) -> Option<PreselectedWsKernel> {
    find_covering_kernel_in(
        &super::cache::ws_kernel_root(cache_source),
        KernelImageKeys::workspace(),
        dep_sections,
        base_artifacts,
        selected_by_name,
        min_matches,
        None,
    )
}

/// The dependency sets whose derived files a get took ([`super::dependency_cache::DownloadedSet`]), read once the
/// candidate images are leased: an image a reader sees was published after the record of any downloaded set it was made
/// over.
pub(super) type DownloadedSets<'a> = &'a dyn Fn() -> Result<Vec<super::dependency_cache::DownloadedSet>, String>;

/// [`find_ws_kernel`] for a dependency set's kernel image over the toolchain, of those whose sets start with a set of
/// `downloaded` only one the workspace may take ([`authorizes`]); none when they do not read. A workspace image needs no
/// such check: its key binds its whole base set, which holds a module of each package whose derived files it was made
/// over.
pub(super) fn find_dep_kernel(
    cache_source: &Path,
    dep_sections: &[(u32, crate::artifact::Hash)],
    base_artifacts: &crate::artifact::Hash,
    selected_by_name: &rustc_hash::FxHashMap<&str, Option<crate::artifact::Hash>>,
    min_matches: usize,
    downloaded: DownloadedSets,
) -> Option<PreselectedWsKernel> {
    find_covering_kernel_in(
        &super::cache::cache_root(cache_source),
        KernelImageKeys::dependencies(),
        dep_sections,
        base_artifacts,
        selected_by_name,
        min_matches,
        Some(downloaded),
    )
}

fn find_covering_kernel_in(
    root: &Path,
    keys: KernelImageKeys,
    dep_sections: &[(u32, crate::artifact::Hash)],
    base_artifacts: &crate::artifact::Hash,
    selected_by_name: &rustc_hash::FxHashMap<&str, Option<crate::artifact::Hash>>,
    min_matches: usize,
    downloaded: Option<DownloadedSets>,
) -> Option<PreselectedWsKernel> {
    let rd = fs::read_dir(root).ok()?;
    let dep_hash = hash_dep_sections(dep_sections);
    // Each eligible image, leased, before the downloaded sets are read.
    let mut candidates: Vec<((usize, std::cmp::Reverse<usize>, std::time::SystemTime), PreselectedWsKernel)> = Vec::new();
    for entry in rd.flatten() {
        if !entry.file_type().is_ok_and(|t| t.is_dir()) { continue; }
        let Some(key) = entry.file_name().to_str().filter(|n| keys.matches(n)).map(str::to_owned) else {
            continue;
        };
        let Some((dir, lease_file)) = super::cache::try_lease_existing(root, &key) else {
            continue;
        };
        let Ok(manifest_bytes) = fs::read(dir.join(WS_MANIFEST_FILE)) else { continue };
        let Ok(manifest) = bincode::deserialize::<WsKernelManifest>(&manifest_bytes) else { continue };
        if manifest.version != WS_MANIFEST_VERSION
            || manifest.dep_count != dep_sections.len()
            || manifest.dep_sections_hash != dep_hash
            || manifest.base_artifacts != *base_artifacts
        {
            continue;
        }
        let mut matched = 0usize;
        let mut eligible = true;
        for m in &manifest.modules {
            if let Some(&opt_art) = selected_by_name.get(m.name.as_str()) {
                if opt_art == Some(m.artifact) {
                    matched += 1;
                } else {
                    eligible = false;
                    break;
                }
            }
        }
        if !eligible || matched < min_matches {
            continue;
        }
        let Ok(sec_bytes) = fs::read(dir.join(super::driver::KERNEL_SECTIONS_FILE)) else { continue };
        let Some(sections) = super::driver::decode_kernel_sections(&sec_bytes) else { continue };
        if !validate_ws_manifest_against_sections(&manifest, &sections, dep_sections) {
            continue;
        }
        let mtime = lease_file.metadata().and_then(|m| m.modified()).unwrap_or(std::time::UNIX_EPOCH);
        let score = (matched, std::cmp::Reverse(manifest.modules.len()), mtime);
        candidates.push((score, PreselectedWsKernel { cache_key: key, dir, lease_file, sections, manifest }));
    }
    if candidates.is_empty() { return None; }
    let downloaded = match downloaded {
        Some(read) => read().ok()?,
        None => Vec::new(),
    };
    candidates.into_iter()
        .filter(|(_, pre)| authorizes(&pre.manifest, selected_by_name, &downloaded))
        .max_by(|(a, _), (b, _)| a.cmp(b))
        .map(|(_, pre)| pre)
}

/// Whether an image of the manifest `manifest` may serve a workspace that selects `selected_by_name`: for each set of
/// `downloaded` its set starts with, the workspace selects a module of that set's top package with its artifact. An
/// image made over a downloaded image or snapshot holds what the top package's build derived, as the downloaded image
/// does; one made over none is the build's own.
fn authorizes(
    manifest: &WsKernelManifest,
    selected_by_name: &rustc_hash::FxHashMap<&str, Option<crate::artifact::Hash>>,
    downloaded: &[super::dependency_cache::DownloadedSet],
) -> bool {
    if downloaded.is_empty() { return true; }
    // The manifest's modules are in slot order ([`validate_ws_manifest_against_sections`]).
    let selected: rustc_hash::FxHashSet<crate::artifact::Hash> = manifest.modules.iter()
        .filter(|m| selected_by_name.get(m.name.as_str()) == Some(&Some(m.artifact)))
        .map(|m| m.artifact).collect();
    downloaded.iter()
        .filter(|set| set.toolchain_artifacts == manifest.base_artifacts && set.modules.len() <= manifest.modules.len()
            && manifest.modules.iter().zip(&set.modules).all(|(m, a)| m.artifact == *a))
        .all(|set| set.authority.iter().any(|a| selected.contains(a)))
}

/// Select the best cached workspace-prefix kernel image in `cache_source` for an LSP session with
/// transitive workspace imports `extra` over dependency sections `dep_sections`.
/// Eligible images must match `dep_sections` and match the exact artifact hash of every module in `extra`
/// that appears in the image manifest. Images that also contain the target module remain eligible because
/// `LspSession::enter` leaves that old image slot unselected (invisible to the live target's imports) and
/// registers the live target slot under a distinct synthetic kernel module name.
pub(super) fn select_reusable_ws_kernel_for_lsp(
    cache_source: &Path,
    dep_sections: &[(u32, crate::artifact::Hash)],
    base_artifacts: &crate::artifact::Hash,
    extra: &[super::deps::Module],
) -> Option<PreselectedWsKernel> {
    if extra.len() < MIN_WS_KERNEL_IMAGE_MODULES {
        return None;
    }
    let extra_by_name = extra.iter().map(|m| (m.header.module.as_str(), Some(m.hash))).collect();
    find_ws_kernel(cache_source, dep_sections, base_artifacts, &extra_by_name, MIN_WS_KERNEL_IMAGE_MODULES)
}

fn publish_ws_kernel_image_file(
    cache_source: &Path,
    cache_key: &str,
    image: &Path,
    sections: &[(u32, crate::artifact::Hash)],
    manifest: &WsKernelManifest,
) -> std::io::Result<()> {
    publish_kernel_image_with_lease(super::cache::Lease::try_acquire_ws_kernel(cache_source, cache_key)?, image, sections, Some(manifest))
}

fn publish_kernel_image_file(
    cache_source: &Path,
    cache_key: &str,
    image: &Path,
    sections: &[(u32, crate::artifact::Hash)],
    manifest: Option<&WsKernelManifest>,
) -> std::io::Result<()> {
    publish_kernel_image_with_lease(super::cache::Lease::try_acquire(cache_source, cache_key)?, image, sections, manifest)
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn only_fresh_parallel_installs_prepare_import_views() {
        use RestoreWarmup as Warm;
        let fresh = serde_json::json!({"module":"A","status":"built"});
        let hit = serde_json::json!({"module":"A","status":"built","cached":true});
        assert!(Warm::for_install(true, false, &fresh) == Warm::Source);
        assert!(Warm::for_install(true, true, &fresh) == Warm::Caches);
        assert!(Warm::for_install(true, false, &hit) == Warm::Caches);
        assert!(Warm::for_install(false, false, &fresh) == Warm::None);
        assert!(Warm::for_install(false, true, &hit) == Warm::None);
    }

    #[test]
    fn replay_keeps_import_digests_and_only_visible_partial_axioms() {
        use crate::kernel::worker::{Component, SectionAt};
        let layout = Layout {
            deps: 0, dep_end: 0,
            names: ["Public", "Private", "Client", "Other"].map(String::from).to_vec(),
            imports: vec![vec![], vec![], vec![(1, "a"), (0, "")], vec![]],
            stock: vec![0; 4], files: vec![PathBuf::new(); 4], module: vec![true; 4],
            unbuildable: Default::default(), sourceless: vec![false; 4], oleans: vec![None; 4],
        };
        let set = super::super::deps::DependencySet { dir: PathBuf::new(), modules: vec![], layers: None, lossy_modules: vec![], reader_lease: None };
        let mut modules = crate::modules::Modules::empty();
        let mut names = crate::name::Names::new();
        for (k, name) in layout.names.iter().enumerate() {
            let imports: Vec<_> = layout.imports[k].iter().map(|(i, flags)| (*i as u32, false, flags.contains('a'), false)).collect();
            modules.add_module(names.of(name), &imports, true);
        }
        let axiom = |index| (index, vec![Component::Str(format!("ax{index}"))]);
        let mut artifacts = super::super::artifacts::Artifacts::new(PathBuf::new(), &set, &layout, vec![axiom(0), axiom(1)], Default::default());
        artifacts.set_kernel(0, [10; 32]);
        artifacts.set_kernel(1, [11; 32]);
        let original = artifacts.native(2, &modules);
        let at = SectionAt { path: "client".into(), offset: 3, len: 7, hash: [12; 32] };
        let saved = (original.index, at, true);
        artifacts.record_partial_axioms_json(3, &mut names, &[serde_json::json!(["unrelated"])]);
        let (replayed, at, cached) = artifacts.replay_section(&modules, &saved);
        assert_eq!(replayed, original);
        assert_eq!(replayed.partial_axioms, vec![axiom(0)]);
        assert_eq!(replayed.imports, vec![(1, [11; 32]), (0, [10; 32])]);
        assert_eq!((at.offset, at.len, at.hash, cached), (3, 7, [12; 32], true));
    }

    #[test]
    fn lane_best_prefer_dep_end_respects_critical_path_when_zero_and_prefers_deps_when_set() {
        let dir = std::env::temp_dir().join(format!("leap-lane-prefer-{}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();
        let stripe = Stripe::lane(dir.clone(), 0, 2);
        let layout = Layout {
            deps: 1,
            dep_end: 3,
            names: ["Base", "DepA", "DepB", "WsA", "WsB"].map(String::from).to_vec(),
            imports: vec![vec![], vec![(0, "")], vec![(1, "")], vec![(0, "")], vec![(3, "")]],
            stock: vec![0; 5],
            files: vec![PathBuf::new(); 5],
            module: vec![false; 5],
            unbuildable: Default::default(),
            sourceless: vec![false; 5],
            oleans: vec![None; 5],
        };
        let selected = vec![true; 5];
        let held = vec![true, false, false, false, false];
        let mut lane = Lane::new(&stripe, &layout, &selected, &held);
        lane.priority[3] = 10_000;
        lane.priority[1] = 10;
        // With prefer_dep_end == 0 (no workspace lane running), highest-priority workspace WsA wins.
        assert_eq!(lane.best(&stripe, |j| j == 0, 0).0, Some(3));
        // With prefer_dep_end == 3 (a workspace lane already running), ready dep DepA wins.
        assert_eq!(lane.best(&stripe, |j| j == 0, 3).0, Some(1));
        // Once DepA is claimed, WsA is still returned immediately (no idle lane).
        lane.claimed[1] = true;
        assert_eq!(lane.best(&stripe, |j| j == 0, 3).0, Some(3));
        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn validate_dep_sections_checks_exact_boundary() {
        let h0 = [0x10u8; 32];
        let h1 = [0x20u8; 32];
        let h2 = [0x30u8; 32];
        let hashes = [Some(h0), Some(h1), Some(h2)];
        let lookup = |i: usize| hashes.get(i).copied().flatten();
        // Exact 0..2 in arbitrary permutation passes.
        assert!(validate_dep_sections_with(&[(1, h1), (0, h0)], 2, lookup));
        // Missing dependency fails.
        assert!(!validate_dep_sections_with(&[(0, h0)], 2, lookup));
        // Workspace index >= dep_end fails.
        assert!(!validate_dep_sections_with(&[(0, h0), (2, h2)], 2, lookup));
        // Duplicate index fails.
        assert!(!validate_dep_sections_with(&[(0, h0), (0, h0)], 2, lookup));
        // Wrong hash fails.
        assert!(!validate_dep_sections_with(&[(0, h0), (1, [0x99u8; 32])], 2, lookup));
    }

    #[test]
    fn publish_kernel_image_file_publishes_complete_snapshot_via_hard_link() {
        let dir = std::env::temp_dir().join(format!("leap-pub-kimg-{}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();
        let export_src = dir.join("export");
        fs::create_dir_all(&export_src).unwrap();
        let src_img = dir.join("kernel-1.image");
        fs::write(&src_img, b"fake-kernel-image-bytes").unwrap();
        let sections = vec![(0u32, [0x11u8; 32]), (1u32, [0x22u8; 32])];
        let key = KernelImageKeys::dependencies().key(&[0x01; 32]);
        let root = super::super::cache::cache_root(&export_src);
        let _ = fs::remove_dir_all(&root);
        publish_kernel_image_file(&export_src, &key, &src_img, &sections, None).unwrap();
        fs::remove_file(&src_img).unwrap();
        let snap_dir = root.join(&key);
        assert!(super::super::cache::snapshot_complete(&snap_dir, &key));
        assert_eq!(fs::read(snap_dir.join("kernel.image")).unwrap(), b"fake-kernel-image-bytes");
        assert_eq!(fs::read(snap_dir.join(super::super::driver::KERNEL_SECTIONS_FILE)).unwrap(), super::super::driver::encode_kernel_sections_pairs(&sections));
        let _ = fs::remove_dir_all(&root);
        let _ = fs::remove_dir_all(&dir);
    }

    fn other_image_version(key: &str) -> String {
        let (stem, version) = key.rsplit_once('-').unwrap();
        let mut digest = crate::artifact::of_hex(version).unwrap();
        digest[0] ^= 1;
        format!("{stem}-{}", crate::artifact::hex(&digest))
    }

    #[test]
    fn find_dep_kernel_projects_covering_superset_and_rejects_unbuilt_conflict() {
        let none = || -> Result<Vec<super::super::dependency_cache::DownloadedSet>, String> { Ok(Vec::new()) };
        let dir = std::env::temp_dir().join(format!("leap-dep-kernel-proj-{}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();
        let export_src = dir.join("export");
        fs::create_dir_all(&export_src).unwrap();
        let src_img = dir.join("mathlib.image");
        fs::write(&src_img, b"fake-mathlib-kernel-image").unwrap();

        let tc_sections = vec![(0u32, [0x01u8; 32]), (1u32, [0x02u8; 32])];
        let mut all_sections = tc_sections.clone();
        // Simulate arbitrary parallel lane replay order for 3 Mathlib modules at indices 2, 3, 4.
        all_sections.push((4, [0x44u8; 32]));
        all_sections.push((2, [0x22u8; 32]));
        all_sections.push((3, [0x33u8; 32]));
        // The toolchain's artifacts, whose identity the image binds beside their kernel sections.
        let tc_artifacts = [[0x0au8; 32], [0x0bu8; 32]];
        let tc_key = super::super::deps::DependencySet::key_of(&tc_artifacts);
        let manifest = build_dep_kernel_manifest(
            tc_sections.len(),
            &tc_sections,
            &tc_key,
            [
                (2u32, "Mathlib.A".to_string(), [0xa2u8; 32], [0x22u8; 32]),
                (3u32, "Mathlib.B".to_string(), [0xa3u8; 32], [0x33u8; 32]),
                (4u32, "Mathlib.C".to_string(), [0xa4u8; 32], [0x44u8; 32]),
            ]
            .into_iter(),
        );
        let key = KernelImageKeys::dependencies().key(&[0x0d; 32]);
        let root = super::super::cache::cache_root(&export_src);
        let _ = fs::remove_dir_all(&root);
        let foreign = other_image_version(&key);
        publish_kernel_image_file(&export_src, &foreign, &src_img, &all_sections, Some(&manifest)).unwrap();

        // Subset {Mathlib.A, Mathlib.C} + unbuilt project module App.Main matches the covering image.
        let mut wanted = rustc_hash::FxHashMap::default();
        wanted.insert("Mathlib.A", Some([0xa2u8; 32]));
        wanted.insert("Mathlib.C", Some([0xa4u8; 32]));
        wanted.insert("App.Main", None);
        assert!(find_dep_kernel(&export_src, &tc_sections, &tc_key, &wanted, 2, &none).is_none());
        publish_kernel_image_file(&export_src, &key, &src_img, &all_sections, Some(&manifest)).unwrap();
        let found = find_dep_kernel(&export_src, &tc_sections, &tc_key, &wanted, 2, &none)
            .expect("covering dependency kernel image must match subset");
        // A toolchain with the same kernel sections but other artifacts (other module data or import flags) does not.
        assert!(find_dep_kernel(&export_src, &tc_sections, &[0xeeu8; 32], &wanted, 2, &none).is_none());
        assert_eq!(found.cache_key, key);
        assert_eq!(found.manifest.modules.len(), 3);

        // Unbuilt module colliding with an image module name must disqualify the image.
        wanted.insert("Mathlib.B", None);
        assert!(find_dep_kernel(&export_src, &tc_sections, &tc_key, &wanted, 2, &none).is_none());

        // Mismatched artifact hash must disqualify the image.
        wanted.remove("Mathlib.B");
        wanted.insert("Mathlib.A", Some([0xffu8; 32]));
        assert!(find_dep_kernel(&export_src, &tc_sections, &tc_key, &wanted, 2, &none).is_none());

        let _ = fs::remove_dir_all(&root);
        let _ = fs::remove_dir_all(&dir);
    }

    /// An image of a set that starts with one whose derived files a get took from Dep's manifest, the downloaded image or
    /// one made over it with another module, serves a projection only to a workspace that selects a module of Dep's; an
    /// image of a set that does not start with it serves any workspace.
    #[test]
    fn a_downloaded_dep_kernel_projects_for_its_package_alone() {
        let none = || -> Result<Vec<super::super::dependency_cache::DownloadedSet>, String> { Ok(Vec::new()) };
        let dir = std::env::temp_dir().join(format!("leap-dep-kernel-authority-{}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        let src_img = dir.join("image");
        fs::create_dir_all(&dir).unwrap();
        fs::write(&src_img, b"fake-kernel-image").unwrap();
        let tc_sections = vec![(0u32, [0x01u8; 32])];
        let tc_key = super::super::deps::DependencySet::key_of(&[[0x0au8; 32]]);
        // The modules: Base (0xa1), Dep (0xa2) and Z (0xa3), at the slots after the toolchain's.
        let modules = [("Base", 0xa1u8, 0x22u8), ("Dep", 0xa2, 0x33), ("Z", 0xa3, 0x44)];
        // A cache holding an image of the first `n` modules alone.
        let cache = |name: &str, n: usize| {
            let export_src = dir.join(name).join("export");
            fs::create_dir_all(&export_src).unwrap();
            let _ = fs::remove_dir_all(super::super::cache::cache_root(&export_src));
            let sections: Vec<_> = tc_sections.iter().copied().chain((0..n).map(|k| (k as u32 + 1, [modules[k].2; 32]))).collect();
            let manifest = build_dep_kernel_manifest(1, &tc_sections, &tc_key,
                (0..n).map(|k| (k as u32 + 1, modules[k].0.to_string(), [modules[k].1; 32], [modules[k].2; 32])));
            let key = KernelImageKeys::dependencies().key(&[n as u8; 32]);
            publish_kernel_image_file(&export_src, &key, &src_img, &sections, Some(&manifest)).unwrap();
            export_src
        };
        let wanted = |names: &[usize]| -> rustc_hash::FxHashMap<&'static str, Option<crate::artifact::Hash>> {
            names.iter().map(|&k| (modules[k].0, Some([modules[k].1; 32]))).collect()
        };
        let downloaded = [super::super::dependency_cache::DownloadedSet {
            toolchain_artifacts: tc_key, modules: vec![[0xa1; 32], [0xa2; 32]], authority: vec![[0xa2; 32]],
        }];
        let read = || Ok(downloaded.to_vec());
        let found = |src: &Path, names: &[usize]| find_dep_kernel(src, &tc_sections, &tc_key, &wanted(names), names.len(), &read).is_some();
        let downloaded_image = cache("downloaded", 2);
        let extended = cache("extended", 3);
        for (name, src) in [("downloaded", &downloaded_image), ("extended", &extended)] {
            assert!(find_dep_kernel(&src, &tc_sections, &tc_key, &wanted(&[0]), 1, &none).is_some(), "{name}: an image made here serves any workspace");
            assert!(!found(&src, &[0]), "{name}: Dep's image serves no workspace of Base alone");
            assert!(found(&src, &[0, 1]), "{name}: Dep's image serves a workspace of Dep");
        }
        let base_only = cache("base", 1);
        assert!(found(&base_only, &[0]), "an image of Base alone is the build's own");
        let other_toolchain = || Ok(vec![super::super::dependency_cache::DownloadedSet { toolchain_artifacts: [0xee; 32], ..downloaded[0].clone() }]);
        assert!(find_dep_kernel(&downloaded_image, &tc_sections, &tc_key, &wanted(&[0]), 1, &other_toolchain).is_some());
        // The downloaded sets are read with the candidate leased: a set a get records while the reader scans, before it
        // publishes its image, is one the reader reads.
        let lease = super::super::cache::cache_root(&downloaded_image).join(format!("{}.lease", KernelImageKeys::dependencies().key(&[2; 32])));
        let read_leased = || {
            let held = matches!(fs::File::open(&lease).unwrap().try_lock(), Err(fs::TryLockError::WouldBlock));
            assert!(held, "the candidate is leased while the downloaded sets are read");
            Ok(downloaded.to_vec())
        };
        assert!(find_dep_kernel(&downloaded_image, &tc_sections, &tc_key, &wanted(&[0]), 1, &read_leased).is_none());
        // Downloaded sets that do not read leave no image projectable.
        let unreadable = || Err("unreadable".to_string());
        assert!(find_dep_kernel(&base_only, &tc_sections, &tc_key, &wanted(&[0]), 1, &unreadable).is_none());
        for src in [&downloaded_image, &extended, &base_only] { let _ = fs::remove_dir_all(super::super::cache::cache_root(src)); }
        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn build_dep_kernel_manifest_for_range_handles_layered_dep_sets() {
        // Toolchain: 0..2, pre-existing partial dep set: 2..4, newly built deps: 4..6.
        let names: Vec<String> = ["Init", "Lean", "Batteries.A", "Aesop.B", "Mathlib.C", "Mathlib.D"]
            .into_iter()
            .map(String::from)
            .collect();
        let base_hashes = vec![[0x10; 32], [0x11; 32], [0x22; 32], [0x33; 32]];
        let dep_hashes = vec![[0x44; 32], [0x55; 32]];
        let k_hashes = vec![[0xa0; 32], [0xa1; 32], [0xa2; 32], [0xa3; 32], [0xa4; 32], [0xa5; 32]];
        // Newly built deps can be installed in parallel lane order (5 before 4).
        let installed = vec![
            (0, k_hashes[0]),
            (1, k_hashes[1]),
            (2, k_hashes[2]),
            (3, k_hashes[3]),
            (5, k_hashes[5]),
            (4, k_hashes[4]),
        ];
        let manifest = build_dep_kernel_manifest_with(
            &installed,
            2,
            4,
            6,
            &names,
            &base_hashes,
            &dep_hashes,
            |k| k_hashes.get(k).copied(),
        )
        .expect("layered dependency manifest should validate");
        assert_eq!(manifest.dep_count, 2);
        assert_eq!(manifest.modules.len(), 4);
        assert_eq!(manifest.modules[0].name, "Batteries.A");
        assert_eq!(manifest.modules[0].artifact, base_hashes[2]);
        assert_eq!(manifest.modules[2].name, "Mathlib.C");
        assert_eq!(manifest.modules[2].artifact, dep_hashes[0]);
        assert_eq!(manifest.modules[3].name, "Mathlib.D");
        assert_eq!(manifest.modules[3].artifact, dep_hashes[1]);

        // Reject if a non-toolchain section appears inside the toolchain prefix.
        let bad_prefix = vec![
            (0, k_hashes[0]),
            (2, k_hashes[2]),
            (1, k_hashes[1]),
            (3, k_hashes[3]),
            (4, k_hashes[4]),
            (5, k_hashes[5]),
        ];
        assert!(
            build_dep_kernel_manifest_with(
                &bad_prefix,
                2,
                4,
                6,
                &names,
                &base_hashes,
                &dep_hashes,
                |k| k_hashes.get(k).copied(),
            )
            .is_none()
        );
    }


    /// Two publishers of one module at once: both return, and one checkpoint stays, with no staging left.
    #[test]
    fn concurrent_publishers_of_a_module_leave_one_checkpoint() {
        let dir = std::env::temp_dir().join(format!("leap-publish-{}", std::process::id()));
        fs::create_dir_all(&dir).unwrap();
        for k in 0..64 {
            let barrier = std::sync::Arc::new(std::sync::Barrier::new(2));
            let threads: Vec<_> = (0..2).map(|i| {
                let (dir, barrier) = (dir.clone(), barrier.clone());
                std::thread::spawn(move || {
                    barrier.wait();
                    publish(&dir, k, &serde_json::json!({"module": format!("M{k}"), "publisher": i}));
                })
            }).collect();
            for t in threads { t.join().unwrap(); }
            assert!(published(&dir, k));
        }
        let left: Vec<_> = fs::read_dir(&dir).unwrap().flatten().filter(|e| e.file_name().to_string_lossy().starts_with('.')).collect();
        assert!(left.is_empty(), "staging left: {left:?}");
        fs::remove_dir_all(&dir).unwrap();
    }

    /// A lane's own checkpoint is published for it at once, before its watch's events are drained: a wave of cached
    /// modules published by the zygote is not found ready again.
    #[test]
    fn a_lane_sees_its_own_checkpoints_before_draining() {
        let dir = std::env::temp_dir().join(format!("leap-lane-{}", std::process::id()));
        fs::create_dir_all(&dir).unwrap();
        let stripe = Stripe::lane(dir.clone(), 0, 1);
        let n = 3;
        let layout = Layout { names: (0..n).map(|k| format!("M{k}")).collect(), imports: vec![Vec::new(); n], stock: vec![usize::MAX; n],
            files: vec![PathBuf::new(); n], module: vec![false; n], deps: 0, dep_end: 0, unbuildable: Default::default(), sourceless: vec![false; n], oleans: vec![None; n] };
        let mut lane = Lane::new(&stripe, &layout, &[true; 3], &[false; 3]);
        lane.publish(&stripe, 1, &serde_json::json!({"module": "M1"}));
        assert!(lane.is_published(1));
        assert!(!lane.is_published(2));
        // Another publisher of the same module meanwhile: dropped, the lane's checkpoint stays.
        publish(&dir, 1, &serde_json::json!({"module": "M1", "again": true}));
        lane.drain(&stripe);
        assert!(lane.is_published(1));
        assert_eq!(stripe.load(1, false).unwrap()["module"], "M1");
        assert!(stripe.load(1, false).unwrap().get("again").is_none());
        fs::remove_dir_all(&dir).unwrap();
    }

    /// Short of memory, the first lane not gone builds alone: when lane 0 ended for good, lane 1 takes over.
    #[test]
    fn the_first_lane_not_gone_builds_alone_short_of_memory() {
        let none = std::collections::BTreeSet::new();
        let low = ADMISSION_MARGIN - 1;
        assert!(admits(0, low, &[false, false, false], &none));
        assert!(!admits(1, low, &[false, false, false], &none));
        assert!(admits(1, low, &[true, false, false], &none));
        assert!(!admits(2, low, &[true, false, false], &none));
        assert!(!admits(1, low, &[true, false, false], &[2].into()));
        assert!(admits(2, ADMISSION_MARGIN, &[false, false, false], &[0, 1].into()));
    }

    /// A checkpoint withdrawn after its lane published it is free for any lane: the lane that built it does not take it
    /// back when forked again, and another lane claims it.
    #[test]
    fn a_withdrawn_checkpoint_is_free_for_any_lane() {
        let dir = std::env::temp_dir().join(format!("leap-withdraw-{}", std::process::id()));
        fs::create_dir_all(&dir).unwrap();
        let n = 2;
        let layout = Layout { names: (0..n).map(|k| format!("M{k}")).collect(), imports: vec![Vec::new(), vec![(0, "")]],
            stock: vec![usize::MAX; n], files: vec![PathBuf::new(); n], module: vec![false; n], deps: 0,
            unbuildable: Default::default(), sourceless: vec![false; n], oleans: vec![None; n], dep_end: 0 };
        let builder = Stripe::lane(dir.clone(), 0, 2);
        assert!(builder.claim(0));
        builder.publish(0, &serde_json::json!({"module": "M0"}));
        builder.unpublish(0);
        let again = Lane::new(&builder, &layout, &[true; 2], &[false; 2]);
        assert!(again.queue.is_empty(), "the builder takes back no withdrawn module");
        let other = Stripe::lane(dir.clone(), 1, 2);
        let mut lane = Lane::new(&other, &layout, &[true; 2], &[false; 2]);
        assert_eq!(lane.best(&other, |_| true, 0).0, Some(0));
        assert!(other.claim(0));
        fs::remove_dir_all(&dir).unwrap();
    }

    #[test]
    fn withdraw_stale_rejects_corrupt_header_manifest_eager_lazy_truncated_and_cascades_to_importers() {
        use crate::artifact::{DirectImport, Header, Import, Origin, Section, store};
        let dir = std::env::temp_dir().join(format!("leap-withdraw-verify-{}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();
        let stripe = Stripe::lane(dir.clone(), 0, 1);
        let store_dir = stripe.artifacts();
        // Modules: 0=Good, 1=BadHeader, 2=BadManifest, 3=BadEager, 4=BadLazy, 5=ImportsBadLazy, 6=Truncated
        let names = ["Good", "BadHeader", "BadManifest", "BadEager", "BadLazy", "ImportsBadLazy", "Truncated"].map(String::from).to_vec();
        let imports = vec![
            vec![],
            vec![],
            vec![(0, "")],
            vec![],
            vec![],
            vec![(4, "")],
            vec![],
        ];
        let n = names.len();
        let layout = Layout {
            names: names.clone(),
            imports,
            stock: vec![usize::MAX; n],
            files: vec![PathBuf::new(); n],
            module: vec![false; n],
            deps: 0,
            dep_end: 0,
            unbuildable: Default::default(),
            sourceless: vec![false; n],
            oleans: vec![None; n],
        };
        let empty_set = super::super::deps::DependencySet { dir: dir.clone(), modules: Vec::new(), layers: None, lossy_modules: Vec::new(), reader_lease: None };
        let artifacts = super::super::artifacts::Artifacts::new(store_dir.clone(), &empty_set, &layout, Vec::new(), Default::default());
        let base = empty_set.toolchain_key();

        let make_art = |module: &str, direct: Vec<DirectImport>, manifest: Vec<Import>| {
            let h = Header { module: module.into(), origin: Origin::Built, base, direct };
            let eager = b"{\"ok\":true}".to_vec();
            let lazy = vec![0xABu8; 8192];
            let sections: [(Section, &[u8]); 2] = [(Section::Module, &eager), (Section::Ir, &lazy)];
            store(&store_dir, &h, &manifest, &sections).unwrap()
        };

        let h0 = make_art("Good", vec![], vec![]);
        let h1 = make_art("BadHeader", vec![], vec![]);
        let h2 = make_art("BadManifest",
            vec![DirectImport { module: "Good".into(), public: false, all: false, meta: false }],
            vec![Import { module: "Good".into(), hash: h0, stand_in: false }]);
        let h3 = make_art("BadEager", vec![], vec![]);
        let h4 = make_art("BadLazy", vec![], vec![]);
        let h5 = make_art("ImportsBadLazy",
            vec![DirectImport { module: "BadLazy".into(), public: false, all: false, meta: false }],
            vec![Import { module: "BadLazy".into(), hash: h4, stand_in: false }]);
        let h6 = make_art("Truncated", vec![], vec![]);

        let corrupt_at = |hash: &crate::artifact::Hash, idx: usize| {
            let p = crate::artifact::path(&store_dir, hash);
            let mut b = fs::read(&p).unwrap();
            b[idx] ^= 1;
            fs::write(&p, &b).unwrap();
        };
        {
            let b1 = fs::read(crate::artifact::path(&store_dir, &h1)).unwrap();
            let pos = b1.windows(9).position(|w| w == b"BadHeader").unwrap();
            corrupt_at(&h1, pos);
        }
        {
            let b2 = fs::read(crate::artifact::path(&store_dir, &h2)).unwrap();
            let pos = b2.windows(32).position(|w| w == h0).unwrap();
            corrupt_at(&h2, pos);
        }
        {
            let a3 = Artifact::open(&store_dir, &h3).unwrap();
            let (off, _, _) = a3.place(Section::Module).unwrap();
            corrupt_at(&h3, off);
        }
        {
            let a4 = Artifact::open(&store_dir, &h4).unwrap();
            let (off, len, _) = a4.place(Section::Ir).unwrap();
            corrupt_at(&h4, off + len - 1);
        }
        {
            let p6 = crate::artifact::path(&store_dir, &h6);
            let b6 = fs::read(&p6).unwrap();
            fs::write(&p6, &b6[..b6.len() - 32]).unwrap();
        }

        for (k, h) in [h0, h1, h2, h3, h4, h5, h6].into_iter().enumerate() {
            stripe.publish(k, &serde_json::json!({"module": names[k], "status": "built", "artifact": crate::artifact::hex(&h)}));
        }

        withdraw_stale_with(&stripe, &artifacts, &layout, &vec![true; n]);

        assert!(stripe.published(0), "Good stays published");
        assert!(!stripe.published(1), "BadHeader must be withdrawn");
        assert!(!stripe.published(2), "BadManifest must be withdrawn");
        assert!(!stripe.published(3), "BadEager must be withdrawn");
        assert!(!stripe.published(4), "BadLazy (never-read Ir) must be withdrawn");
        assert!(!stripe.published(5), "ImportsBadLazy must cascade-withdraw");
        assert!(!stripe.published(6), "Truncated must be withdrawn");

        fs::remove_dir_all(&dir).unwrap();
    }

    /// A base's identity is its artifacts' in order: the set's for its slots, which the environment holds none of, and
    /// the build's for those it built; none when one has no artifact.
    #[test]
    fn a_base_is_its_set_and_built_artifacts_in_order() {
        let set = [[1u8; 32], [2; 32], [3; 32]];
        let built = |k: usize| match k { 3 => Some([4u8; 32]), 4 => Some([5; 32]), _ => panic!("slot {k} is the set's") };
        let all = [[1u8; 32], [2; 32], [3; 32], [4; 32], [5; 32]];
        assert_eq!(base_identity(5, 3, Some(&set), built), Some(super::super::deps::DependencySet::key_of(&all)));
        assert_eq!(base_identity(3, 3, Some(&set), built), Some(super::super::deps::DependencySet::key_of(&set)));
        assert_eq!(base_identity(5, 3, Some(&set), |k| (k == 3).then_some([4u8; 32])), None, "a built module without an artifact");
        assert_eq!(base_identity(2, 3, None, built), None, "no set's hashes");
    }

    #[test]
    fn ws_kernel_image_key_commits_to_deps_indices_names_and_hashes() {
        let d0 = [(0u32, [0x01u8; 32]), (1u32, [0x02u8; 32])];
        let h2 = [0x12u8; 32];
        let h3 = [0x13u8; 32];
        let base = [0x0b; 32];
        let k_base = ws_kernel_image_key(&d0, &base, &[(2, "Ws.A", h2), (3, "Ws.B", h3)]);
        assert!(KernelImageKeys::workspace().matches(&k_base));
        assert_eq!(k_base, ws_kernel_image_key(&d0, &base, &[(2, "Ws.A", h2), (3, "Ws.B", h3)]));
        // The same kernel sections over a base of other artifacts.
        assert_ne!(k_base, ws_kernel_image_key(&d0, &[0x0c; 32], &[(2, "Ws.A", h2), (3, "Ws.B", h3)]));
        // Changing dep hash, module index, module name, or artifact hash changes the key.
        assert_ne!(k_base, ws_kernel_image_key(&[(0, [0x99; 32]), (1, [0x02; 32])], &base, &[(2, "Ws.A", h2), (3, "Ws.B", h3)]));
        assert_ne!(k_base, ws_kernel_image_key(&d0, &base, &[(2, "Ws.A", h2), (4, "Ws.B", h3)]));
        assert_ne!(k_base, ws_kernel_image_key(&d0, &base, &[(2, "Ws.A", h2), (3, "Ws.C", h3)]));
        assert_ne!(k_base, ws_kernel_image_key(&d0, &base, &[(2, "Ws.A", h2), (3, "Ws.B", [0x99; 32])]));
    }

    #[test]
    fn validate_ws_sections_checks_exact_dep_prefix_and_workspace_set() {
        let h0 = [0x10u8; 32];
        let h1 = [0x20u8; 32];
        let h2 = [0x30u8; 32];
        let h3 = [0x40u8; 32];
        let a2 = [0xa2u8; 32];
        let a3 = [0xa3u8; 32];
        let deps = [(0u32, h0), (1u32, h1)];
        let full = [(0u32, h0), (1u32, h1), (2u32, h2), (3u32, h3)];
        let khashes = [Some(h0), Some(h1), Some(h2), Some(h3)];
        let ahashes = [None, None, Some(a2), Some(a3)];
        let klookup = |i: usize| khashes.get(i).copied().flatten();
        let alookup = |i: usize| ahashes.get(i).copied().flatten();
        let prefix = [(2usize, a2), (3usize, a3)];
        assert!(validate_ws_sections_structure(&full, &deps, &[2, 3]));
        assert!(validate_ws_sections_with(&full, 2, &prefix, klookup, alookup));
        // Wrong dep prefix order/hash fails structure check.
        assert!(!validate_ws_sections_structure(&[(1, h1), (0, h0), (2, h2), (3, h3)], &deps, &[2, 3]));
        // Extra or missing workspace module fails.
        assert!(!validate_ws_sections_structure(&full[..3], &deps, &[2, 3]));
        assert!(!validate_ws_sections_with(&full, 2, &[(2, a2)], klookup, alookup));
        // Duplicate workspace index fails.
        assert!(!validate_ws_sections_structure(&[(0, h0), (1, h1), (2, h2), (2, h2)], &deps, &[2, 3]));
        // Mismatched kernel section hash fails.
        assert!(!validate_ws_sections_with(&[(0, h0), (1, h1), (2, h2), (3, [0x99; 32])], 2, &prefix, klookup, alookup));
        // Stale withdrawal + rebuild producing a replacement artifact/section CANNOT publish under the original key.
        let h3_new = [0x41u8; 32];
        let a3_new = [0xb3u8; 32];
        let rebuilt_sections = [(0u32, h0), (1u32, h1), (2u32, h2), (3u32, h3_new)];
        let khashes_rebuilt = [Some(h0), Some(h1), Some(h2), Some(h3_new)];
        let ahashes_rebuilt = [None, None, Some(a2), Some(a3_new)];
        assert!(!validate_ws_sections_with(
            &rebuilt_sections,
            2,
            &prefix,
            |i| khashes_rebuilt.get(i).copied().flatten(),
            |i| ahashes_rebuilt.get(i).copied().flatten(),
        ));
    }

    #[test]
    fn partition_ws_fallback_prefix_splits_settled_and_unsettled_in_order() {
        let order = vec![(2, [0x22; 32], true), (3, [0x33; 32], false), (4, [0x44; 32], true), (5, [0x55; 32], true)];
        let settled = vec![true, true, true, true, false, false];
        let (replay, clear) = partition_ws_fallback_prefix(&order, &settled);
        assert_eq!(replay, vec![(2, [0x22; 32], true), (3, [0x33; 32], false)]);
        assert_eq!(clear, vec![4, 5]);
    }

    #[test]
    fn exact_required_mask_scopes_to_target_transitive_closure() {
        // 0: Dep (dep), 1: Shared, 2: ProofOnly (imports Shared), 3: LibRoot (imports ProofOnly),
        // 4: ExeHelper (imports Shared), 5: ExeRoot (imports ExeHelper).
        let names: Vec<String> = ["Dep", "Shared", "ProofOnly", "LibRoot", "ExeHelper", "ExeRoot"]
            .into_iter()
            .map(String::from)
            .collect();
        let imports = vec![
            vec![],
            vec![(0, "")],
            vec![(1, "")],
            vec![(2, "")],
            vec![(1, "")],
            vec![(4, "")],
        ];
        let n = names.len();
        let layout = Layout {
            names,
            imports,
            stock: vec![usize::MAX; n],
            files: vec![PathBuf::new(); n],
            module: vec![false; n],
            deps: 1,
            dep_end: 1,
            unbuildable: Default::default(),
            sourceless: vec![false; n],
            oleans: vec![None; n],
        };
        let selected = vec![true; n];

        let (all_none, mask_none) = exact_required_mask_from(&layout, &selected, false, None);
        assert!(!all_none);
        assert_eq!(mask_none, vec![false; n]);

        let targets = vec!["ExeRoot".to_string()];
        let (all_exe, mask_exe) = exact_required_mask_from(&layout, &selected, false, Some(&targets));
        assert!(!all_exe);
        // Dep (0) is outside deps..n; ProofOnly (2) and LibRoot (3) are NOT imported by ExeRoot (5).
        assert_eq!(mask_exe, vec![false, true, false, false, true, true]);

        let (all_set, mask_all) = exact_required_mask_from(&layout, &selected, true, None);
        assert!(all_set);
        assert_eq!(mask_all, vec![false, true, true, true, true, true]);
    }

    #[test]
    fn repack_module_data_ignores_elaborator_only_fields() {
        let json = serde_json::json!({
            "visibility": {"module": true, "absent": ["Foo.bar"], "axioms": []},
            "partial_axioms": [["Foo.ax", ["Init.propext"]]],
            "self_digests": null,
            "parser": [{"large": [1, 2, 3, 4, 5]}],
            "recursion": {"big": {"nested": true}},
            "imports": ["Init"],
            "renames": [["a", "b"]],
        });
        let bytes = serde_json::to_vec(&json).unwrap();
        let parsed: RepackModuleData = crate::json::from_slice_deep(&bytes).unwrap();
        assert_eq!(parsed.visibility["module"], true);
        assert_eq!(parsed.partial_axioms.len(), 1);
        assert!(parsed.self_digests.is_none());
    }

    #[test]
    fn mixed_exe_exact_and_library_baseline_keeps_iface_hit_on_repacked_diamond() {
        use crate::artifact::{DirectImport, Header, Import, Origin, Section, store};
        // Graph:
        //   0: A (module, private edit A0 -> A1)
        //   1: C (module, private edit C0 -> C1; imported by Exe -> exact_required)
        //   2: B (module, imports A; iface hit from A0 -> baseline_consistent)
        //   3: D (module, imports B, C; iface hit from A0, C0 -> must repack over B[A0] + C1)
        //   4: Exe (module, imports C; exact target)
        //   5: U (module, uncached; imports D)
        let dir = std::env::temp_dir().join(format!("leap-mixed-baseline-{}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();
        let cache = super::super::user_cache::UserCache::open_in(dir.join("cache"), None);
        let store_dir = cache.store().to_path_buf();
        let names: Vec<String> = ["A", "C", "B", "D", "Exe", "U"].into_iter().map(String::from).collect();
        let imports = vec![
            vec![],
            vec![],
            vec![(0, "p")],
            vec![(2, "p"), (1, "p")],
            vec![(1, "p")],
            vec![(3, "p")],
        ];
        let n = names.len();
        let layout = Layout {
            names: names.clone(),
            imports,
            stock: vec![usize::MAX; n],
            files: vec![PathBuf::new(); n],
            module: vec![true; n],
            deps: 0,
            dep_end: 0,
            unbuildable: Default::default(),
            sourceless: vec![false; n],
            oleans: vec![None; n],
        };
        let empty_set = super::super::deps::DependencySet {
            dir: dir.clone(),
            modules: Vec::new(),
            layers: None,
            lossy_modules: Vec::new(),
            reader_lease: None,
        };
        let base = empty_set.toolchain_key();
        let mk_self = |pub_tag: u8, priv_tag: u8| super::super::interface::SelfDigests {
            pub_hash: [pub_tag; 32],
            meta_hash: [pub_tag; 32],
            all_hash: [priv_tag; 32],
            kernel_pub_hash: [pub_tag; 32],
        };
        let write_art = |module: &str, direct: Vec<DirectImport>, manifest: Vec<Import>, sd: super::super::interface::SelfDigests| {
            let h = Header { module: module.into(), origin: Origin::Built, base, direct };
            let md = serde_json::json!({
                "imports": [],
                "parser": [],
                "recursion": null,
                "renames": [],
                "visibility": {"module": true},
                "partial_axioms": [],
                "self_digests": sd,
            });
            let mod_bytes = serde_json::to_vec(&md).unwrap();
            store(&store_dir, &h, &manifest, &[(Section::Module, &mod_bytes)]).unwrap()
        };
        let a0_sd = mk_self(0x10, 0x11);
        let a1_sd = mk_self(0x10, 0x12);
        let c0_sd = mk_self(0x20, 0x21);
        let c1_sd = mk_self(0x20, 0x22);
        let b_sd = mk_self(0x30, 0x31);
        let d_sd = mk_self(0x40, 0x41);
        let exe_sd = mk_self(0x50, 0x51);

        let a0 = write_art("A", vec![], vec![], a0_sd);
        let a1 = write_art("A", vec![], vec![], a1_sd);
        let c0 = write_art("C", vec![], vec![], c0_sd);
        let c1 = write_art("C", vec![], vec![], c1_sd);
        let b_art = write_art(
            "B",
            vec![DirectImport { module: "A".into(), public: true, all: false, meta: false }],
            vec![Import { module: "A".into(), hash: a0, stand_in: false }],
            b_sd,
        );
        let d_art = write_art(
            "D",
            vec![
                DirectImport { module: "B".into(), public: true, all: false, meta: false },
                DirectImport { module: "C".into(), public: true, all: false, meta: false },
            ],
            vec![
                Import { module: "A".into(), hash: a0, stand_in: false },
                Import { module: "B".into(), hash: b_art, stand_in: false },
                Import { module: "C".into(), hash: c0, stand_in: false },
            ],
            d_sd,
        );
        let exe_art = write_art(
            "Exe",
            vec![DirectImport { module: "C".into(), public: true, all: false, meta: false }],
            vec![Import { module: "C".into(), hash: c1, stand_in: false }],
            exe_sd,
        );

        let mk_hit = |artifact: crate::artifact::Hash, from_iface: bool, self_d: super::super::interface::SelfDigests| {
            Some(Some(PrecomputedHit {
                entry: super::super::user_cache::Entry {
                    artifact,
                    messages: String::new(),
                    reads: Vec::new(),
                    missing_reads: Vec::new(),
                    stock_files: Vec::new(),
                    path_dependent: false,
                    has_external_abs: false,
                    stand_in: None,
                    self_digests: Some(self_d),
                },
                from_iface,
                iface_key: None,
                digests: super::super::interface::ModuleDigests {
                    self_d,
                    trans_d: super::super::interface::TransDigests {
                        pub_hash: [0; 32],
                        meta_hash: [0; 32],
                        all_hash: [0; 32],
                        legacy_hash: [0; 32],
                    },
                },
            }))
        };
        let hits = vec![
            mk_hit(a1, false, a1_sd),
            mk_hit(c1, false, c1_sd),
            mk_hit(b_art, true, b_sd),
            mk_hit(d_art, true, d_sd),
            mk_hit(exe_art, false, exe_sd),
            Some(None), // U is uncached
        ];
        let selected = vec![true; n];
        let targets = vec!["Exe".to_string()];
        let (exact_all, exact_required) = exact_required_mask_from(&layout, &selected, false, Some(&targets));
        assert!(!exact_all);
        assert_eq!(exact_required, vec![false, true, false, false, true, false]);

        let settings = std::collections::HashMap::new();
        let native_keys = std::collections::HashMap::new();
        let preferred_stand_ins = rustc_hash::FxHashMap::default();
        let ci = CacheInputs {
            cache: &cache,
            base,
            set_hashes: &[],
            set_digests: &[],
            settings: &settings,
            native_keys: &native_keys,
            leap_only: false,
            preferred_stand_ins: &preferred_stand_ins,
        };
        let (overrides, consistent) = resolve_kernel_baseline_with(&layout, &selected, &ci, &hits, exact_all, exact_required);
        // A gets A0 override; C is exact_required so it gets NO override.
        assert_eq!(overrides[0], Some(a0));
        assert_eq!(overrides[1], None);
        // B matches A0; D depends on C0 != C1 so D is not baseline_consistent and must repack.
        assert!(consistent[2]);
        assert!(!consistent[3]);

        // Verify Artifacts propagates baseline_override from A -> B -> D, and repacked_status_row
        // preserves `ifaceHit: true` on D while stripping it when there is no baseline override.
        let mut artifacts = super::super::artifacts::Artifacts::new(store_dir.clone(), &empty_set, &layout, Vec::new(), Default::default());
        artifacts.set(0, a0, Origin::Built);
        artifacts.set_baseline_override(0);
        artifacts.set(1, c1, Origin::Built);
        artifacts.set(2, b_art, Origin::Built);
        assert!(artifacts.on_baseline_override(2));
        let d_repacked = [0x99u8; 32];
        artifacts.set(3, d_repacked, Origin::Built);
        assert!(artifacts.on_baseline_override(3));

        let orig_row = serde_json::json!({"module": "D", "status": "built", "artifact": crate::artifact::hex(&d_art), "ifaceHit": true});
        let kept = repacked_status_row(&orig_row, &d_repacked, artifacts.on_baseline_override(3));
        assert_eq!(kept["ifaceHit"], true);
        assert_eq!(kept["artifact"], crate::artifact::hex(&d_repacked));

        let exact_row = repacked_status_row(&orig_row, &d_repacked, false);
        assert!(exact_row.get("ifaceHit").is_none());

        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn publish_ws_kernel_image_isolated_from_dep_cache_root() {
        let dir = std::env::temp_dir().join(format!("leap-pub-wskimg-{}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();
        let export_src = dir.join("export");
        fs::create_dir_all(&export_src).unwrap();
        let ws_root = super::super::cache::ws_kernel_root(&export_src);
        let dep_root = super::super::cache::cache_root(&export_src);
        assert_ne!(ws_root, dep_root, "workspace kernel images must not share retention root with dependency snapshots");
        let _ = fs::remove_dir_all(&ws_root);
        let src_img = dir.join("ws-1.image");
        fs::write(&src_img, b"fake-ws-kernel-image-bytes").unwrap();
        let sections = vec![(0u32, [0x11u8; 32]), (1u32, [0x22u8; 32])];
        let manifest = WsKernelManifest {
            version: WS_MANIFEST_VERSION,
            dep_count: 1,
            dep_sections_hash: hash_dep_sections(&sections[..1]),
            base_artifacts: [0x01; 32],
            modules: vec![WsKernelManifestEntry {
                index: 1,
                name: "Ws.A".into(),
                artifact: [0xaa; 32],
                kernel_hash: [0x22; 32],
            }],
        };
        let key = ws_kernel_image_key(&sections[..1], &[0x01; 32], &[(1, "Ws.A", [0xaa; 32])]);
        publish_ws_kernel_image_file(&export_src, &key, &src_img, &sections, &manifest).unwrap();
        fs::remove_file(&src_img).unwrap();
        let (snap_dir, _lease) = super::super::cache::try_lease_existing(&ws_root, &key).expect("leased ws kernel image");
        assert_eq!(fs::read(snap_dir.join("kernel.image")).unwrap(), b"fake-ws-kernel-image-bytes");
        assert_eq!(fs::read(snap_dir.join(super::super::driver::KERNEL_SECTIONS_FILE)).unwrap(), super::super::driver::encode_kernel_sections_pairs(&sections));
        let loaded_manifest: WsKernelManifest = bincode::deserialize(&fs::read(snap_dir.join(WS_MANIFEST_FILE)).unwrap()).unwrap();
        assert_eq!(loaded_manifest, manifest);
        let _ = fs::remove_dir_all(&ws_root);
        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn select_reusable_ws_kernel_handles_superset_partial_and_conflict() {
        let dir = std::env::temp_dir().join(format!("leap-sel-wskimg-{}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();
        let export_src = dir.join("export");
        fs::create_dir_all(&export_src).unwrap();
        let ws_root = super::super::cache::ws_kernel_root(&export_src);
        let _ = fs::remove_dir_all(&ws_root);

        let dep_sections = vec![(0u32, [0x01u8; 32]), (1u32, [0x02u8; 32])];
        let base_artifacts = [0x0bu8; 32];
        let n_shared = MIN_WS_KERNEL_IMAGE_MODULES;
        // Build a cached superset image containing: Extra (idx 2), Shared0..Shared15 (idx 3..19), Extra2 (idx 19).
        let mut ws_entries = Vec::new();
        let mut sections = dep_sections.clone();
        let make_hash = |b: u8| [b; 32];
        ws_entries.push(WsKernelManifestEntry { index: 2, name: "Extra0".into(), artifact: make_hash(0xe0), kernel_hash: make_hash(0xd0) });
        for i in 0..n_shared {
            ws_entries.push(WsKernelManifestEntry {
                index: (3 + i) as u32,
                name: format!("Shared{i}"),
                artifact: make_hash(0x10 + i as u8),
                kernel_hash: make_hash(0x50 + i as u8),
            });
        }
        ws_entries.push(WsKernelManifestEntry {
            index: (3 + n_shared) as u32,
            name: "Extra1".into(),
            artifact: make_hash(0xe1),
            kernel_hash: make_hash(0xd1),
        });
        // Put sections in non-ascending replay order (simulating parallel lane completion).
        for e in ws_entries.iter().rev() {
            sections.push((e.index, e.kernel_hash));
        }
        let manifest = WsKernelManifest {
            version: WS_MANIFEST_VERSION,
            dep_count: 2,
            dep_sections_hash: hash_dep_sections(&dep_sections),
            base_artifacts,
            modules: ws_entries.clone(),
        };
        let src_img = dir.join("ws.image");
        fs::write(&src_img, b"fake-img").unwrap();
        let key = ws_kernel_image_key(&dep_sections, &base_artifacts, &[]);
        let foreign = other_image_version(&key);
        publish_ws_kernel_image_file(&export_src, &foreign, &src_img, &sections, &manifest).unwrap();
        assert!(!has_ws_kernel_candidates(&export_src));

        // Sibling layout: Dep0, Dep1, Shared0..Shared15, SiblingTarget (note indices shifted by -1 vs image!).
        let mut names = vec!["Dep0".into(), "Dep1".into()];
        let mut imports = vec![vec![], vec![]];
        for i in 0..n_shared {
            names.push(format!("Shared{i}"));
            imports.push(if i == 0 { vec![(0, "")] } else { vec![(2 + i - 1, "")] });
        }
        names.push("SiblingTarget".into());
        imports.push(vec![(2 + n_shared - 1, "")]);
        let n = names.len();
        let layout = Layout {
            deps: 2,
            dep_end: 2,
            names,
            imports,
            stock: vec![usize::MAX; n],
            files: vec![PathBuf::new(); n],
            module: vec![false; n],
            unbuildable: Default::default(),
            sourceless: vec![false; n],
            oleans: vec![None; n],
        };
        let selected = layout.closure(&["SiblingTarget".into()]);
        let mk_entry = |h: crate::artifact::Hash| super::super::user_cache::Entry {
            artifact: h,
            messages: String::new(),
            reads: Vec::new(),
            missing_reads: Vec::new(),
            stock_files: Vec::new(),
            path_dependent: false,
            has_external_abs: false,
            stand_in: None,
            self_digests: None,
        };
        let mk_hit = |art| PrecomputedHit {
            entry: mk_entry(art),
            from_iface: false,
            iface_key: None,
            digests: super::super::interface::ModuleDigests {
                self_d: super::super::interface::SelfDigests::opaque(art),
                trans_d: super::super::interface::TransDigests { pub_hash: [0; 32], meta_hash: [0; 32], all_hash: [0; 32], legacy_hash: [0; 32] },
            },
        };
        let mk_hits = |override_0: Option<Option<crate::artifact::Hash>>| {
            let mut hits: Vec<Option<Option<PrecomputedHit>>> = (0..n).map(|_| None).collect();
            for i in 0..n_shared {
                hits[2 + i] = Some(Some(mk_hit(make_hash(0x10 + i as u8))));
            }
            if let Some(ov) = override_0 {
                hits[2] = Some(ov.map(mk_hit));
            }
            hits[2 + n_shared] = Some(None); // SiblingTarget uncached
            PrecomputedUserCache {
                module_keys: vec![None; n],
                unrecorded: vec![false; n],
                hits,
                baseline_overrides: vec![None; n],
                baseline_consistent: vec![false; n],
                canon_ws: std::path::PathBuf::new(),
                source_paths: vec![None; n],
            }
        };
        // 1. Superset hit succeeds even with non-ascending sections.bin replay order and shifted indices.
        let pre = mk_hits(None);
        assert!(select_reusable_ws_kernel(&export_src, &dep_sections, &base_artifacts, &layout, &selected, &pre).is_none());
        publish_ws_kernel_image_file(&export_src, &key, &src_img, &sections, &manifest).unwrap();
        assert!(has_ws_kernel_candidates(&export_src));
        let chosen = select_reusable_ws_kernel(&export_src, &dep_sections, &base_artifacts, &layout, &selected, &pre)
            .expect("sibling should reuse superset ws kernel image");
        // A base with the same kernel sections but other artifacts does not.
        assert!(select_reusable_ws_kernel(&export_src, &dep_sections, &[0xee; 32], &layout, &selected, &pre).is_none());
        assert_eq!(chosen.cache_key, key);
        assert_eq!(chosen.manifest.modules.len(), n_shared + 2);

        // The CLI requires full coverage. The worker
        // can still reuse a partial image and replay the missing artifacts.
        let mut wanted: rustc_hash::FxHashMap<_, _> = layout.names[2..2 + n_shared].iter().enumerate()
            .map(|(i, name)| (name.as_str(), Some(make_hash(0x10 + i as u8)))).collect();
        wanted.insert("SiblingTarget", None);
        assert!(find_ws_kernel(&export_src, &dep_sections, &base_artifacts, &wanted, n_shared).is_some());
        wanted.insert("AnotherImport", Some(make_hash(0xaa)));
        assert!(find_ws_kernel(&export_src, &dep_sections, &base_artifacts, &wanted, n_shared + 1).is_none());
        let needed = workspace_projection_min_matches(n_shared + 1);
        assert!(find_ws_kernel(&export_src, &dep_sections, &base_artifacts, &wanted, needed).is_some());
        assert_eq!(workspace_projection_min_matches(8), 8);
        assert!(workspace_projection_min_matches(2 * n_shared) > n_shared);
        wanted.insert("Extra0", None);
        assert!(find_ws_kernel(&export_src, &dep_sections, &base_artifacts, &wanted, n_shared).is_none());

        // 2. Edited shared dependency (uncached) disqualifies image.
        let pre_edited = mk_hits(Some(None));
        assert!(select_reusable_ws_kernel(&export_src, &dep_sections, &base_artifacts, &layout, &selected, &pre_edited).is_none());

        // 3. Shared dependency with different cached artifact hash disqualifies image.
        let pre_stale = mk_hits(Some(Some(make_hash(0xff))));
        assert!(select_reusable_ws_kernel(&export_src, &dep_sections, &base_artifacts, &layout, &selected, &pre_stale).is_none());

        let _ = fs::remove_dir_all(&ws_root);
        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn cgroup_v2_rel_parses_single_and_mixed_cgroup_files() {
        assert_eq!(cgroup_v2_rel("0::/user.slice/user-1000.slice/session-1.scope\n"), Some("/user.slice/user-1000.slice/session-1.scope"));
        assert_eq!(cgroup_v2_rel("1:name=systemd:/foo\n0::/app.slice/run.scope\n"), Some("/app.slice/run.scope"));
        assert_eq!(cgroup_v2_rel("1:memory:/legacy\n"), None);
    }

    #[test]
    fn cgroup_available_respects_tightest_ancestor_max_high_and_clamps_reclaimable() {
        let root = std::env::temp_dir().join(format!("leap-cgroup-avail-{}", std::process::id()));
        let _ = fs::remove_dir_all(&root);
        let user_slice = root.join("user.slice/user-1000.slice");
        let leaf = user_slice.join("session-1.scope");
        fs::create_dir_all(&leaf).unwrap();

        let gib = 1u64 << 30;
        // Unbounded cgroup returns host MemAvailable unchanged.
        fs::write(user_slice.join("memory.max"), "max\n").unwrap();
        fs::write(user_slice.join("memory.high"), "max\n").unwrap();
        fs::write(user_slice.join("memory.current"), format!("{}\n", 2 * gib)).unwrap();
        assert_eq!(cgroup_available_in(leaf.clone(), &root, 30 * gib), 30 * gib);

        // Ancestor memory.max tighter than host MemAvailable, crediting inactive_file.
        fs::write(user_slice.join("memory.max"), format!("{}\n", 12 * gib)).unwrap();
        fs::write(user_slice.join("memory.current"), format!("{}\n", 5 * gib)).unwrap();
        fs::write(user_slice.join("memory.stat"), format!("anon {}\ninactive_file {}\n", 4 * gib, gib)).unwrap();
        assert_eq!(cgroup_available_in(leaf.clone(), &root, 30 * gib), 8 * gib);

        // memory.high tighter than memory.max also bounds available memory.
        fs::write(user_slice.join("memory.high"), format!("{}\n", 10 * gib)).unwrap();
        assert_eq!(cgroup_available_in(leaf.clone(), &root, 30 * gib), 6 * gib);

        // Racy inactive_file > current is clamped so headroom never exceeds the cgroup limit.
        fs::write(user_slice.join("memory.high"), "max\n").unwrap();
        fs::write(user_slice.join("memory.current"), format!("{}\n", gib)).unwrap();
        fs::write(user_slice.join("memory.stat"), format!("inactive_file {}\n", 4 * gib)).unwrap();
        assert_eq!(cgroup_available_in(leaf.clone(), &root, 30 * gib), 12 * gib);

        // Tighter leaf limit wins over ancestor.
        fs::write(leaf.join("memory.max"), format!("{}\n", 4 * gib)).unwrap();
        fs::write(leaf.join("memory.current"), format!("{}\n", gib)).unwrap();
        fs::write(leaf.join("memory.stat"), "inactive_file 0\n").unwrap();
        assert_eq!(cgroup_available_in(leaf.clone(), &root, 30 * gib), 3 * gib);

        let _ = fs::remove_dir_all(&root);
    }

    #[test]
    fn cgroup_available_inspects_bounded_root_for_nested_and_root_only_paths() {
        let root = std::env::temp_dir().join(format!("leap-cgroup-root-{}", std::process::id()));
        let _ = fs::remove_dir_all(&root);
        let nested = root.join("user.slice/session-1.scope");
        fs::create_dir_all(&nested).unwrap();

        let gib = 1u64 << 30;
        // Root-only cgroup namespace path (`0::/` resolves to `root` itself).
        assert_eq!(cgroup_v2_rel("0::/\n").map(|rel| root.join(rel.trim_start_matches('/'))), Some(root.clone()));
        fs::write(root.join("memory.max"), format!("{}\n", 8 * gib)).unwrap();
        fs::write(root.join("memory.high"), "max\n").unwrap();
        fs::write(root.join("memory.current"), format!("{}\n", 3 * gib)).unwrap();
        fs::write(root.join("memory.stat"), format!("inactive_file {}\n", gib)).unwrap();
        assert_eq!(cgroup_available_in(root.clone(), &root, 30 * gib), 6 * gib);

        // Tighter root memory.high bounds both root-only and nested paths when children are unbounded/looser.
        fs::write(nested.join("memory.max"), "max\n").unwrap();
        fs::write(nested.join("memory.current"), format!("{}\n", 2 * gib)).unwrap();
        fs::write(root.join("memory.high"), format!("{}\n", 6 * gib)).unwrap();
        assert_eq!(cgroup_available_in(root.clone(), &root, 30 * gib), 4 * gib);
        assert_eq!(cgroup_available_in(nested.clone(), &root, 30 * gib), 4 * gib);

        // Tighter nested limit still overrides a looser bounded root.
        fs::write(nested.join("memory.max"), format!("{}\n", 3 * gib)).unwrap();
        fs::write(nested.join("memory.stat"), "inactive_file 0\n").unwrap();
        assert_eq!(cgroup_available_in(nested.clone(), &root, 30 * gib), gib);

        let _ = fs::remove_dir_all(&root);
    }

    #[test]
    fn stripe_unclaim_releases_claim_for_reclaim_by_another_lane() {
        let dir = std::env::temp_dir().join(format!("leap-unclaim-{}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();
        let stripe0 = Stripe::lane(dir.clone(), 0, 2);
        let stripe1 = Stripe::lane(dir.clone(), 1, 2);
        assert!(stripe0.claim_for(3, 0));
        assert!(!stripe1.claim_for(3, 1));
        assert_eq!(stripe0.claimed_by(3), Some(0));
        stripe0.unclaim(3);
        assert_eq!(stripe0.claimed_by(3), None);
        assert!(stripe1.claim_for(3, 1));
        assert_eq!(stripe1.claimed_by(3), Some(1));
        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn lane_drain_does_not_resurrect_withdrawn_checkpoint_or_claim() {
        let dir = std::env::temp_dir().join(format!("leap-withdraw-drain-{}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();
        let n = 2;
        let layout = Layout {
            names: (0..n).map(|k| format!("M{k}")).collect(),
            imports: vec![Vec::new(), vec![(0, "")]],
            stock: vec![usize::MAX; n],
            files: vec![PathBuf::new(); n],
            module: vec![false; n],
            deps: 0,
            dep_end: 0,
            unbuildable: Default::default(),
            sourceless: vec![false; n],
            oleans: vec![None; n],
        };
        let stripe = Stripe::lane(dir.clone(), 0, 1);
        let mut lane = Lane::new(&stripe, &layout, &[true; 2], &[false; 2]);

        // Publish (queues inotify `IN_MOVED_TO` for "0"), then withdraw before draining the watch.
        lane.publish(&stripe, 0, &serde_json::json!({"module": "M0"}));
        assert!(lane.is_published(0));
        assert_eq!(lane.unpublished_imports[1], 0);
        stripe.unpublish(0);
        lane.withdraw(0);
        assert!(!lane.is_published(0));
        assert_eq!(lane.unpublished_imports[1], 1);

        // Draining the queued event must not resurrect the withdrawn checkpoint.
        lane.drain(&stripe);
        assert!(!lane.is_published(0));
        assert_eq!(lane.unpublished_imports[1], 1);
        assert!(stripe.load(0, false).is_none());

        // Same for a claim created and unclaimed before draining the watch.
        assert!(stripe.claim(0));
        stripe.unclaim(0);
        lane.drain(&stripe);
        assert!(!lane.is_claimed(0));

        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn cgroup_limit_in_bounds_nested_limits() {
        let root = std::env::temp_dir().join(format!("leap-cgroup-limit-{}", std::process::id()));
        let _ = fs::remove_dir_all(&root);
        let parent = root.join("slice");
        let child = parent.join("unit");
        fs::create_dir_all(&child).unwrap();
        let gib = 1u64 << 30;
        // Unbounded ("max") leaves host MemTotal intact.
        fs::write(parent.join("memory.max"), "max\n").unwrap();
        fs::write(child.join("memory.max"), "max\n").unwrap();
        assert_eq!(cgroup_limit_in(child.clone(), &root, 64 * gib), 64 * gib);
        // Enclosing memory.max and child memory.high both tighten the limit.
        fs::write(parent.join("memory.max"), format!("{}\n", 32 * gib)).unwrap();
        assert_eq!(cgroup_limit_in(child.clone(), &root, 64 * gib), 32 * gib);
        fs::write(child.join("memory.high"), format!("{}\n", 24 * gib)).unwrap();
        assert_eq!(cgroup_limit_in(child.clone(), &root, 64 * gib), 24 * gib);
        let _ = fs::remove_dir_all(&root);
    }
}

/// Leave the parser report of the process that built `module` (`Parsers::report`) in `dir` for its zygote.
pub(super) fn save_parser_report(dir: &Path, module: &str, report: &str) {
    if report.is_empty() { return; }
    let (path, tmp) = (dir.join(format!("{module}.parsers")), dir.join(format!("{module}.parsers.tmp")));
    if let Err(e) = fs::create_dir_all(dir).and_then(|_| fs::write(&tmp, report)).and_then(|_| fs::rename(&tmp, &path)) {
        let _ = fs::remove_file(tmp);
        output::cache_failure(&path, e);
    }
}

/// The bytes of kernel sections a zygote's kernel worker replays before it restages ([`Zygote::restage_kernel`]):
/// `LEAP_KERNEL_RESTAGE_BYTES`, which `bench/restage-check.sh` and the fixture build tests set small to restage every few
/// modules, or by default 128 MiB when more than one module remains unpublished.
fn restage_threshold(remaining: usize) -> Option<u64> {
    if let Ok(v) = std::env::var("LEAP_KERNEL_RESTAGE_BYTES") {
        Some(v.parse().expect("LEAP_KERNEL_RESTAGE_BYTES is a number of bytes"))
    } else if remaining > 1 {
        Some(32 << 20)
    } else {
        None
    }
}

/// The number of in-memory simp theorems the zygote accumulates before restaging them to a flat mapped file
/// ([`Zygote::restage_simp`]): `LEAP_SIMP_RESTAGE_THMS`, or by default 4,000.
fn simp_restage_threshold() -> usize {
    std::env::var("LEAP_SIMP_RESTAGE_THMS").map_or(4_000, |v| v.parse().expect("LEAP_SIMP_RESTAGE_THMS is a number"))
}

/// The number of in-memory instance-trie overlay nodes the zygote accumulates before restaging them to a flat mapped
/// file ([`Zygote::restage_inst`]): `LEAP_INST_RESTAGE_NODES`, or by default 15,000.
fn inst_restage_threshold() -> usize {
    std::env::var("LEAP_INST_RESTAGE_NODES").map_or(15_000, |v| v.parse().expect("LEAP_INST_RESTAGE_NODES is a number"))
}

/// Pure read-only lookup mirroring `crate::meta::discr::parse_name` without interning.
fn find_module_name(names: &crate::name::Names, s: &str) -> Option<Name> {
    let mut n = Name::ANON;
    let mut cur = String::new();
    let mut esc = false;
    let mut escaped_comp = false;
    let find_comp = |names: &crate::name::Names, pre: Name, comp: &str, escaped: bool| -> Option<Name> {
        if !escaped && let Ok(k) = comp.parse::<u64>() {
            names.find(pre, crate::name::Part::Num(k))
        } else {
            names.find_str(pre, comp)
        }
    };
    for ch in s.chars() {
        match ch {
            '«' => {
                esc = true;
                escaped_comp = true;
            }
            '»' => esc = false,
            '.' if !esc => {
                n = find_comp(names, n, &cur, escaped_comp)?;
                cur.clear();
                escaped_comp = false;
            }
            c => cur.push(c),
        }
    }
    if !cur.is_empty() || escaped_comp {
        n = find_comp(names, n, &cur, escaped_comp)?;
    }
    Some(n)
}

/// Pure read-only lookup mirroring `crate::info::name` without interning.
fn find_json_name(names: &crate::name::Names, v: &serde_json::Value) -> Option<Name> {
    let mut n = Name::ANON;
    for c in v.as_array()? {
        n = match c {
            serde_json::Value::String(s) => names.find_str(n, s)?,
            c => names.find(n, crate::name::Part::Num(c.as_u64()?))?,
        };
    }
    Some(n)
}

/// Pre-validate an `Origin::StandIn` artifact's constants BEFORE mutating `meta`, `lean_meta`,
/// `cx.artifacts`, or the kernel. Rejects stale/mismatched stand-in artifacts cleanly (`false` -> `None`).
pub(crate) fn validate_stand_in_artifact(
    meta: &crate::meta::Meta,
    module: &str,
    artifact: &Artifact,
    output: &ModuleData,
    lossy_incoming: bool,
) -> bool {
    validate_stand_in_artifact_visibility(meta, module, artifact, &output.visibility, lossy_incoming)
}

fn validate_stand_in_artifact_visibility(
    meta: &crate::meta::Meta,
    module: &str,
    artifact: &Artifact,
    visibility: &Value,
    lossy_incoming: bool,
) -> bool {
    let Some(modules) = meta.modules.as_ref() else { return false };
    let Some(mod_name) = find_module_name(&meta.st.names, module) else { return false };
    let Some(m) = modules.index(mod_name) else { return false };
    // The adoption check reads the theorems' proofs: a partial artifact's, once completed.
    let completed;
    let artifact = if artifact.is_partial() {
        let path = super::partial::whole_or_exit(&artifact.path, &artifact.hash);
        completed = Artifact::remap(&path, &artifact.hash, &artifact.header, artifact.directory()).unwrap_or_else(|e| panic!("{module}: {e}"));
        &completed
    } else {
        artifact
    };
    let Ok(bytes) = artifact.section_lazy(Section::Constants) else { return false };
    let Ok(sec) = super::const_section::ConstSection::parse(bytes) else { return false };
    let loaded = modules.loaded(m);
    let visible = modules.visible(m);
    let mut seen_ids = rustc_hash::FxHashSet::with_capacity_and_hasher(sec.const_count(), Default::default());
    let mut seen_names = rustc_hash::FxHashSet::default();
    let mut seen_spellings = rustc_hash::FxHashSet::default();
    let mut forms: Option<FxHashMap<Name, Exported>> = None;
    let mut memo = super::const_section::DecodeMemo::default();
    let mut sink = super::const_section::SharedStoreSink { st: &meta.st };
    for ci in 0..sec.const_count() {
        let (name_id, _) = sec.const_name_and_lparams(ci);
        if !seen_ids.insert(name_id) {
            return false;
        }
        if let Some(name) = sec.find_name(name_id, &meta.st.names) {
            if !seen_names.insert(name) {
                return false;
            }
            if meta.loaded_copy_in(m, &loaded, &visible, name).is_none() {
                continue;
            }
            let forms_map = forms.get_or_insert_with(|| {
                let mut map = FxHashMap::default();
                for (key, form) in [("absent", Exported::Absent), ("axioms", Exported::Axiom)] {
                    for n in visibility[key].as_array().into_iter().flatten() {
                        if let Some(nm) = find_json_name(&meta.st.names, n) {
                            map.insert(nm, form);
                        }
                    }
                }
                map
            });
            let form = forms_map.get(&name).copied().unwrap_or(Exported::AsIs);
            let c = sec.decode_const(ci, None, &mut sink, &mut memo);
            match meta.check_stand_in_adoption(m, &loaded, &visible, &c, form, true, lossy_incoming) {
                Ok(Some(_)) => {}
                Ok(None) | Err(_) => return false,
            }
        } else {
            // Even for brand-new names not yet interned, reject duplicate spellings across distinct `name_id`s.
            let key = sec.name_key(name_id);
            if !seen_spellings.insert(key) {
                return false;
            }
        }
    }
    true
}

#[cfg(test)]
mod stand_in_validation_tests {
    use super::*;
    use crate::artifact::{Header, Origin};
    use crate::env::{Block, Const, Env, Hints, Kind, Store};
    use crate::meta::Meta;
    use crate::modules::Modules;

    #[test]
    fn validate_stand_in_artifact_accepts_valid_and_rejects_stale_before_mutation() {
        let dir = std::env::temp_dir().join(format!("leap-standin-validate-{}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();

        let mut meta = Meta::new(Store::empty(), Env::new(Vec::new()), Default::default());
        let one_lv = meta.st.lv.of_nat(1);
        let type0 = meta.st.sort(one_lv);
        let prop = meta.st.prop();

        let base_m = meta.st.names.of("Base");
        let origin_m = meta.st.names.of("Origin");
        let target_m = meta.st.names.of("Target");

        let mut modules = Modules::empty();
        let base_id = modules.add_module(base_m, &[], true);
        let origin_id = modules.add_module(origin_m, &[(base_id, true, false, false)], true);
        modules.add_module(target_m, &[(base_id, true, false, false), (origin_id, true, false, false)], true);
        meta.modules = Some(modules);

        let my_prop_n = meta.st.names.of("Base.MyProp");
        let my_nat_n = meta.st.names.of("Base.MyNat");
        let zero_n = meta.st.names.of("Base.zero");
        let one_n = meta.st.names.of("Base.one");
        let pf1_n = meta.st.names.of("Base.pf1");
        let pf2_n = meta.st.names.of("Base.pf2");
        let my_prop = meta.st.cnst(my_prop_n, &[]);
        let my_nat = meta.st.cnst(my_nat_n, &[]);
        let zero = meta.st.cnst(zero_n, &[]);
        let one = meta.st.cnst(one_n, &[]);
        let pf1 = meta.st.cnst(pf1_n, &[]);
        let pf2 = meta.st.cnst(pf2_n, &[]);

        meta.enter_module(base_m);
        for (name, ty) in [
            (my_prop_n, prop),
            (my_nat_n, type0),
            (zero_n, my_nat),
            (one_n, my_nat),
            (pf1_n, my_prop),
            (pf2_n, my_prop),
        ] {
            meta.add_const(Const { name, lparams: vec![], ty, kind: Kind::Axiom, unsafe_: false }, Exported::AsIs);
        }

        let dup_def_n = meta.st.names.of("Origin.dup_def");
        let dup_thm_n = meta.st.names.of("Origin.dup_thm");
        let prop_ax_n = meta.st.names.of("Origin.prop_ax");
        let nat_ax_n = meta.st.names.of("Origin.nat_ax");
        let fresh_n = meta.st.names.of("Target.fresh");

        let c_def_zero = Const {
            name: dup_def_n,
            lparams: vec![],
            ty: my_nat,
            kind: Kind::Def { value: zero, hints: Hints::Abbrev, all: Block::Alone, partial: false },
            unsafe_: false,
        };
        let c_def_one = Const {
            name: dup_def_n,
            lparams: vec![],
            ty: my_nat,
            kind: Kind::Def { value: one, hints: Hints::Abbrev, all: Block::Alone, partial: false },
            unsafe_: false,
        };
        let c_thm_pf1 = Const {
            name: dup_thm_n,
            lparams: vec![],
            ty: my_prop,
            kind: Kind::Thm { value: pf1.into(), all: Block::Alone },
            unsafe_: false,
        };
        let c_thm_pf2 = Const {
            name: dup_thm_n,
            lparams: vec![],
            ty: my_prop,
            kind: Kind::Thm { value: pf2.into(), all: Block::Alone },
            unsafe_: false,
        };
        let c_prop_ax = Const { name: prop_ax_n, lparams: vec![], ty: my_prop, kind: Kind::Axiom, unsafe_: false };
        let c_nat_ax = Const { name: nat_ax_n, lparams: vec![], ty: my_nat, kind: Kind::Axiom, unsafe_: false };
        let c_fresh = Const { name: fresh_n, lparams: vec![], ty: my_nat, kind: Kind::Axiom, unsafe_: false };

        meta.enter_module(origin_m);
        meta.add_const(c_def_zero.clone(), Exported::AsIs);
        meta.add_const(c_thm_pf1.clone(), Exported::Axiom);
        meta.add_const(c_prop_ax.clone(), Exported::AsIs);
        meta.add_const(c_nat_ax.clone(), Exported::AsIs);

        let build_artifact = |cs: &[&Const], visibility: Value| -> (Artifact, ModuleData) {
            let const_bytes = super::super::const_section::write(&meta.st, cs, &meta.env);
            let data = ModuleData {
                imports: Vec::new(),
                parser: serde_json::json!([]),
                visibility,
                renames: Vec::new(),
                recursion: serde_json::json!({}),
                partial_axioms: Vec::new(),
                entries_immutable: None,
                ir_immutable: None,
                ir_exts: None,
                ir_decls: None,
                cold_entries_immutable: None,
                cold_entries_exts: None,
                self_digests: None,
            };
            let mod_bytes = serde_json::to_vec(&data).unwrap();
            let header = Header {
                module: "Target".into(),
                origin: Origin::StandIn,
                base: [0u8; 32],
                direct: Vec::new(),
            };
            let hash = crate::artifact::store(
                &dir,
                &header,
                &[],
                &[
                    (Section::Constants, &const_bytes),
                    (Section::Module, &mod_bytes),
                    (Section::Records, b""),
                    (Section::Kernel, b""),
                ],
            )
            .unwrap();
            (Artifact::open(&dir, &hash).unwrap(), data)
        };

        let env_len_before = meta.env.len();
        let gen_before = meta.environment_generation;
        let current_before = meta.modules.as_ref().unwrap().current;

        // 1. Valid stand-in artifact (installed `c_thm_pf1` with `axioms` visibility + matching `c_def_zero` + fresh const).
        let (art_ok, data_ok) = build_artifact(
            &[&c_fresh, &c_def_zero, &c_thm_pf1],
            serde_json::json!({"module": true, "absent": [], "axioms": [["Origin", "dup_thm"]]}),
        );
        assert!(validate_stand_in_artifact(&meta, "Target", &art_ok, &data_ok, false));

        // 2. Stale/mismatched stand-in artifacts MUST ALL return `false` before any mutation:
        // (a) Unchecked different theorem proof `pf2` serialized instead of installed `pf1`.
        let (art_bad_pf, data_bad_pf) = build_artifact(
            &[&c_thm_pf2],
            serde_json::json!({"module": true, "absent": [], "axioms": [["Origin", "dup_thm"]]}),
        );
        assert!(!validate_stand_in_artifact(&meta, "Target", &art_bad_pf, &data_bad_pf, false));

        // (b) Mismatched definition body `one != zero`.
        let (art_bad_def, data_bad_def) = build_artifact(
            &[&c_def_one],
            serde_json::json!({"module": true, "absent": [], "axioms": []}),
        );
        assert!(!validate_stand_in_artifact(&meta, "Target", &art_bad_def, &data_bad_def, false));

        // (c) Reverse directional `(Thm, Axiom)` over `prop_ax`.
        let c_thm_over_ax = Const {
            name: prop_ax_n,
            lparams: vec![],
            ty: my_prop,
            kind: Kind::Thm { value: pf1.into(), all: Block::Alone },
            unsafe_: false,
        };
        let (art_rev_dir, data_rev_dir) = build_artifact(
            &[&c_thm_over_ax],
            serde_json::json!({"module": true, "absent": [], "axioms": [["Origin", "prop_ax"]]}),
        );
        assert!(!validate_stand_in_artifact(&meta, "Target", &art_rev_dir, &data_rev_dir, false));

        // (d) General non-Prop `(Axiom, Axiom)` over `nat_ax`.
        let (art_non_prop, data_non_prop) = build_artifact(
            &[&c_nat_ax],
            serde_json::json!({"module": true, "absent": [], "axioms": []}),
        );
        assert!(!validate_stand_in_artifact(&meta, "Target", &art_non_prop, &data_non_prop, false));

        // (e) Stale weaker-export `(Axiom, Thm)` missing `axioms` visibility (would expose `dup_thm` body as `AsIs`).
        let c_ax_for_thm = Const { name: dup_thm_n, lparams: vec![], ty: my_prop, kind: Kind::Axiom, unsafe_: false };
        let (art_expose, data_expose) = build_artifact(
            &[&c_ax_for_thm],
            serde_json::json!({"module": true, "absent": [], "axioms": []}),
        );
        assert!(!validate_stand_in_artifact(&meta, "Target", &art_expose, &data_expose, false));

        // (f) Duplicate constant name within `Section::Constants`.
        let (art_dup, data_dup) = build_artifact(
            &[&c_fresh, &c_fresh],
            serde_json::json!({"module": true, "absent": [], "axioms": []}),
        );
        assert!(!validate_stand_in_artifact(&meta, "Target", &art_dup, &data_dup, false));

        // Confirm zero mutation to `meta` across all checks.
        assert_eq!(meta.env.len(), env_len_before);
        assert_eq!(meta.environment_generation, gen_before);
        assert_eq!(meta.modules.as_ref().unwrap().current, current_before);

        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn is_dependency_chain_recognizes_linear_chains_only() {
        // Empty set is not a chain.
        let imports: Vec<Vec<usize>> = vec![vec![], vec![0], vec![1]];
        assert!(!is_dependency_chain(&[], &imports));
        // Singleton module is always a chain.
        assert!(is_dependency_chain(&[1], &imports));
        // Two- and three-module strict chains (including with extra transitive edges).
        assert!(is_dependency_chain(&[0, 1], &imports));
        assert!(is_dependency_chain(&[0, 1, 2], &imports));
        let with_shortcut = vec![vec![], vec![0], vec![0, 1]];
        assert!(is_dependency_chain(&[0, 1, 2], &with_shortcut));
        // Two independent modules (width 2): not a chain.
        let indep = vec![vec![], vec![]];
        assert!(!is_dependency_chain(&[0, 1], &indep));
        // Diamond A -> {B, C} -> D: B and C can build concurrently.
        let diamond = vec![vec![], vec![0], vec![0], vec![1, 2]];
        assert!(!is_dependency_chain(&[0, 1, 2, 3], &diamond));
        // Fork A -> {B, C} where A is already published, leaving {B, C}: not a chain.
        assert!(!is_dependency_chain(&[1, 2], &diamond));
        // If only {A, B, D} remain (C already published), A -> B -> D IS a chain.
        assert!(is_dependency_chain(&[0, 1, 3], &diamond));
    }

    #[test]
    fn deferred_multi_lane_warm_tracks_ready_and_settled_counts() {
        // Graph: 0 (dep), 1 (edited low module), 2 and 3 import 1 (downstream fan-out).
        let deps = 1;
        let n = 4;
        let selected = vec![true; n];
        let local = vec![false; n];
        let mut published = vec![true, false, false, false];
        let claimed = vec![false; n];
        let mut unpublished_imports = vec![0u32, 0, 1, 1];
        let imports = vec![vec![], vec![], vec![1], vec![1]];
        let mut settled = vec![true, false, false, false];

        // At startup (low-proof / low-iface bottleneck): only module 1 is ready -> defer warm-up.
        assert_eq!(
            count_ready_unpublished(deps, n, &selected, &local, &published, &claimed, &unpublished_imports),
            1
        );
        // Before module 1 settles, neither 2 nor 3 is settled-ready.
        assert_eq!(
            count_ready_settled_unpublished(deps, n, &selected, &local, &published, &claimed, &imports, &settled),
            1
        );

        // Module 1 publishes, unlocking 2 and 3 in `round == 0` BEFORE `install()` settles module 1:
        // settled-ready count must still be 0 so we don't warm before `publish_cached()` checks early-cutoff.
        published[1] = true;
        unpublished_imports[2] = 0;
        unpublished_imports[3] = 0;
        assert_eq!(
            count_ready_unpublished(deps, n, &selected, &local, &published, &claimed, &unpublished_imports),
            2
        );
        assert_eq!(
            count_ready_settled_unpublished(deps, n, &selected, &local, &published, &claimed, &imports, &settled),
            0
        );

        // After `install()` settles module 1 and `publish_cached()` misses on 2 and 3 (low-iface):
        // settled-ready count is 2 -> triggers deferred multi-lane warm-up before forking wave 2.
        settled[1] = true;
        assert_eq!(
            count_ready_settled_unpublished(deps, n, &selected, &local, &published, &claimed, &imports, &settled),
            2
        );

        // If early-cutoff published 2 and 3 (low-proof), settled-ready count drops to 0.
        published[2] = true;
        published[3] = true;
        assert_eq!(
            count_ready_settled_unpublished(deps, n, &selected, &local, &published, &claimed, &imports, &settled),
            0
        );
    }

    #[test]
    fn ws_capture_defers_non_targets_until_prefix_settles_and_cancels_on_withdrawal() {
        let mut cap = Some(WsKernelCapture::new(
            PathBuf::from("/tmp/cache"),
            vec![2, 3],
            Vec::new(),
            false,
            true,
        ));
        // While targets are only reachable from an upstream unpublished module (not yet `is_needed`),
        // do not hold non-targets yet and keep `defer_non_targets` armed for when they become needed.
        assert!(!should_hold_non_targets_for_ws_capture(
            &mut cap,
            false,
            |k| matches!(k, 2 | 3),
            |_| false,
            |k| matches!(k, 2 | 3),
            |_| false,
            2,
        ));
        assert!(cap.as_ref().is_some_and(|c| c.defer_non_targets && c.target_indices == vec![2, 3]));
        // Once targets become needed and at least one is unsettled, hold non-targets.
        assert!(should_hold_non_targets_for_ws_capture(
            &mut cap,
            false,
            |k| matches!(k, 2 | 3),
            |k| matches!(k, 2 | 3),
            |k| matches!(k, 2 | 3),
            |k| k == 2,
            2,
        ));
        assert!(cap.is_some());
        // Once all needed targets are kernel-settled, stop holding non-targets.
        assert!(!should_hold_non_targets_for_ws_capture(
            &mut cap,
            false,
            |k| matches!(k, 2 | 3),
            |k| matches!(k, 2 | 3),
            |k| matches!(k, 2 | 3),
            |k| matches!(k, 2 | 3),
            2,
        ));
        assert!(cap.is_some());
        // If a target becomes neither needed nor reachable from any unpublished module, prune it;
        // dropping below `min_targets` disables deferral without dropping capture.
        assert!(!should_hold_non_targets_for_ws_capture(
            &mut cap,
            false,
            |k| matches!(k, 2 | 3),
            |k| k == 2,
            |k| k == 2,
            |_| false,
            2,
        ));
        assert!(cap.as_ref().is_some_and(|c| !c.defer_non_targets && c.target_indices == vec![2]));
        // If a target withdraws (unpublished), cancel capture cleanly.
        let mut cap2 = Some(WsKernelCapture::new(
            PathBuf::from("/tmp/cache"),
            vec![2, 3],
            Vec::new(),
            false,
            true,
        ));
        assert!(!should_hold_non_targets_for_ws_capture(
            &mut cap2,
            false,
            |k| k == 2,
            |_| true,
            |_| true,
            |_| false,
            2,
        ));
        assert!(cap2.is_none());
    }

    #[test]
    fn ws_capture_defers_without_holding_non_targets_while_dep_write_is_pending() {
        let mut cap = Some(WsKernelCapture::new(
            PathBuf::from("/tmp/cache"),
            vec![2, 3],
            Vec::new(),
            false,
            true,
        ));
        // While a background dependency kernel write is still running, never hold non-target installs.
        assert!(!should_hold_non_targets_for_ws_capture(
            &mut cap,
            true,
            |k| matches!(k, 2 | 3),
            |k| matches!(k, 2 | 3),
            |k| matches!(k, 2 | 3),
            |k| k == 2,
            2,
        ));
        // A competing workspace capture attempt defers (returns true) without marking `started = true`
        // and clears `defer_non_targets` so lane dispatch is never stalled behind the dep write.
        assert!(defer_ws_capture_for_pending_dep_write(true, &mut cap));
        assert!(cap.as_ref().is_some_and(|c| !c.started && !c.defer_non_targets));
        // Once the dep write finishes, workspace capture is no longer deferred.
        assert!(!defer_ws_capture_for_pending_dep_write(false, &mut cap));
    }

    #[test]
    fn ws_capture_reserves_the_last_restage_only_for_a_large_cold_prefix() {
        let mut cap = WsKernelCapture::new(PathBuf::new(), (0..256).collect(), Vec::new(), false, false);
        assert!(cap.near_final_capture(11));
        assert!(!cap.near_final_capture(MIN_WS_KERNEL_IMAGE_MODULES));
        cap.cached_prefix_only = true;
        assert!(!cap.near_final_capture(11));
        cap.cached_prefix_only = false;
        cap.started = true;
        assert!(!cap.near_final_capture(11));
        cap.started = false;
        cap.target_indices.pop();
        assert!(!cap.near_final_capture(11));
    }

    #[test]
    fn ws_capture_waits_for_retirement_only_during_dispatch() {
        assert!(!ws_capture_worker_ready(false, || true));
        assert!(ws_capture_worker_ready(false, || false));
        assert!(ws_capture_worker_ready(true, || panic!("final capture does not swap workers")));
    }

    #[test]
    fn ws_capture_refuses_worker_swap_while_preinstalled_modules_remain_unverified() {
        let large_replayed = 256 << 20;
        // Partial-image capture with unverified preinstalled modules still pending must never swap workers
        // (and drain `kernel_replayed`), so a delayed stale preinstalled module still falls back intact.
        assert!(!should_swap_worker_on_ws_capture(false, 4, large_replayed));
        assert!(!should_swap_worker_on_ws_capture(false, 2, large_replayed));
        // Once all preinstalled modules are verified (or none existed), swapping obeys `restage_threshold`.
        assert!(should_swap_worker_on_ws_capture(true, 4, large_replayed));
        assert!(!should_swap_worker_on_ws_capture(true, 1, large_replayed));
        assert!(!should_swap_worker_on_ws_capture(true, 4, 1 << 20));
    }

    #[test]
    fn precompute_user_cache_invalidated_exact_falls_back_to_interface_and_cascades() {
        let root = std::env::temp_dir().join(format!("leap-precompute-inv-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        let ws = root.join("ws");
        let build = root.join("build");
        std::fs::create_dir_all(&ws).unwrap();
        std::fs::create_dir_all(&build).unwrap();
        let cache = super::super::user_cache::UserCache::open_in(root.join("cache"), None);

        let file_a = ws.join("A.lean");
        let file_b = ws.join("B.lean");
        let file_c = ws.join("C.lean");
        let read_stale = ws.join("stale.txt");
        std::fs::write(&file_a, "module\ndef a := 1\n").unwrap();
        std::fs::write(&file_b, "module\nimport A\ndef b := 2\n").unwrap();
        std::fs::write(&file_c, "module\nimport B\ndef c := 3\n").unwrap();
        std::fs::write(&read_stale, "v1").unwrap();

        let mk_art = |tag: &[u8]| {
            let h = *blake3::hash(tag).as_bytes();
            let p = crate::artifact::path(&build, &h);
            std::fs::create_dir_all(p.parent().unwrap()).unwrap();
            std::fs::write(&p, tag).unwrap();
            h
        };
        let art_a_stale = mk_art(b"art-a-stale");
        let art_a_iface = mk_art(b"art-a-iface");
        let art_b = mk_art(b"art-b");
        let art_c = mk_art(b"art-c");

        let layout = Layout {
            deps: 0,
            dep_end: 0,
            names: ["A", "B", "C"].map(String::from).to_vec(),
            imports: vec![vec![], vec![(0, "p")], vec![(1, "p")]],
            stock: vec![0; 3],
            files: vec![file_a.clone(), file_b.clone(), file_c.clone()],
            module: vec![true; 3],
            unbuildable: Default::default(),
            sourceless: vec![false; 3],
            oleans: vec![None; 3],
        };
        let base = [7u8; 32];
        let settings = std::collections::HashMap::new();
        let native_keys = std::collections::HashMap::new();
        let mk_a = super::super::driver::module_cache_key(&layout, &base, 0, "", None);
        let mk_b = super::super::driver::module_cache_key(&layout, &base, 1, "", None);
        let mk_c = super::super::driver::module_cache_key(&layout, &base, 2, "", None);

        let exact_a = super::super::user_cache::UserCache::key(&mk_a, &[]);
        let (trace_a, trans_a) = super::super::interface::compute_import_and_trans(true, std::iter::empty::<(super::super::interface::ImportEdge<'_>, super::super::interface::ModuleDigests)>());
        let ik_a = super::super::user_cache::UserCache::interface_key(&mk_a, true, &trace_a);
        let sd_a_stale = super::super::interface::SelfDigests { pub_hash: [11; 32], kernel_pub_hash: [11; 32], meta_hash: [12; 32], all_hash: [13; 32] };
        let sd_a_iface = super::super::interface::SelfDigests { pub_hash: [21; 32], kernel_pub_hash: [21; 32], meta_hash: [22; 32], all_hash: [23; 32] };
        let md_a_iface = super::super::interface::ModuleDigests { self_d: sd_a_iface, trans_d: trans_a };

        // Record stale exact entry for A (depends on `read_stale`), and a distinct valid interface entry for A.
        let obs_stale = lean_rt::prims::io::ObservedRead {
            raw: read_stale.clone(),
            abs: read_stale.clone(),
            source_relative: true,
            redirected_from: None,
        };
        assert!(cache.record_with_interface(
            &mk_a, &exact_a, None, Some(sd_a_stale), &art_a_stale, "",
            &[obs_stale], &file_a, &ws, None, &build,
            super::super::user_cache::Scope::Portable,
        ));
        assert!(cache.record_with_interface(
            &mk_a, &ik_a, None, Some(sd_a_iface), &art_a_iface, "",
            &[], &file_a, &ws, None, &build,
            super::super::user_cache::Scope::Portable,
        ));
        // Now mutate `read_stale` so A's exact candidate fails Phase 2 validation and must fall back to `ik_a`.
        std::fs::write(&read_stale, "v2").unwrap();

        // B hits ONLY on A's interface digest (misses against A's stale exact digest in Phase 1).
        let (trace_b, trans_b) = super::super::interface::compute_import_and_trans(
            true,
            [(super::super::interface::ImportEdge { module: "A", public: true, all: false, meta: false }, md_a_iface)],
        );
        let ik_b = super::super::user_cache::UserCache::interface_key(&mk_b, true, &trace_b);
        let sd_b = super::super::interface::SelfDigests { pub_hash: [31; 32], kernel_pub_hash: [31; 32], meta_hash: [32; 32], all_hash: [33; 32] };
        let md_b = super::super::interface::ModuleDigests { self_d: sd_b, trans_d: trans_b };
        assert!(cache.record_with_interface(
            &mk_b, &ik_b, None, Some(sd_b), &art_b, "",
            &[], &file_b, &ws, None, &build,
            super::super::user_cache::Scope::Portable,
        ));

        // C imports B (not visited in Phase 1 because B missed in Phase 1) and must still resolve in Phase 4!
        let (trace_c, _) = super::super::interface::compute_import_and_trans(
            true,
            [(super::super::interface::ImportEdge { module: "B", public: true, all: false, meta: false }, md_b)],
        );
        let ik_c = super::super::user_cache::UserCache::interface_key(&mk_c, true, &trace_c);
        let sd_c = super::super::interface::SelfDigests { pub_hash: [41; 32], kernel_pub_hash: [41; 32], meta_hash: [42; 32], all_hash: [43; 32] };
        assert!(cache.record_with_interface(
            &mk_c, &ik_c, None, Some(sd_c), &art_c, "",
            &[], &file_c, &ws, None, &build,
            super::super::user_cache::Scope::Portable,
        ));

        let preferred_stand_ins = rustc_hash::FxHashMap::default();
        let ci = CacheInputs {
            cache: &cache,
            base,
            set_hashes: &[],
            set_digests: &[],
            settings: &settings,
            native_keys: &native_keys,
            leap_only: false,
            preferred_stand_ins: &preferred_stand_ins,
        };
        let pre = precompute_user_cache(&layout, &[true, true, true], &ci);
        let hit_a = pre.hits[0].as_ref().and_then(|o| o.as_ref()).expect("A should fall back to interface hit");
        let hit_b = pre.hits[1].as_ref().and_then(|o| o.as_ref()).expect("B should resolve over A's interface hit");
        let hit_c = pre.hits[2].as_ref().and_then(|o| o.as_ref()).expect("C should resolve in Phase 4 cascade");
        assert_eq!(hit_a.entry.artifact, art_a_iface);
        assert!(hit_a.from_iface);
        assert_eq!(hit_b.entry.artifact, art_b);
        assert!(hit_b.from_iface);
        assert_eq!(hit_c.entry.artifact, art_c);
        assert!(hit_c.from_iface);

        let _ = std::fs::remove_dir_all(&root);
    }

    #[test]
    fn precompute_user_cache_preserves_preferred_stand_in_and_falls_back_when_stale() {
        let root = std::env::temp_dir().join(format!("leap-precompute-standin-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        let ws = std::env::current_dir().unwrap();
        let src_dir = root.join("src");
        let build = root.join("build");
        std::fs::create_dir_all(&src_dir).unwrap();
        std::fs::create_dir_all(&build).unwrap();
        let cache = super::super::user_cache::UserCache::open_in(root.join("cache"), None);

        let file_a = src_dir.join("A.lean");
        let file_b = src_dir.join("B.lean");
        let olean_a = src_dir.join("A.olean");
        std::fs::write(&file_a, "def a := 1\n").unwrap();
        std::fs::write(&file_b, "import A\ndef b := 2\n").unwrap();
        std::fs::write(&olean_a, b"stock-olean-a").unwrap();
        let olean_hash = *blake3::hash(b"stock-olean-a").as_bytes();

        let mk_art = |module: &str, origin: crate::artifact::Origin, tag: &[u8]| {
            let hdr = crate::artifact::Header { module: module.into(), origin, base: [7u8; 32], direct: Vec::new() };
            crate::artifact::store(&build, &hdr, &[], &[(crate::artifact::Section::Constants, tag)]).unwrap()
        };
        let art_a_si = mk_art("A", crate::artifact::Origin::StandIn, b"a-standin");
        let art_a_src = mk_art("A", crate::artifact::Origin::Built, b"a-source");
        let art_b_on_si = mk_art("B", crate::artifact::Origin::Built, b"b-on-si");
        let art_b_on_src = mk_art("B", crate::artifact::Origin::Built, b"b-on-src");

        let layout = Layout {
            deps: 0,
            dep_end: 0,
            names: ["A", "B"].map(String::from).to_vec(),
            imports: vec![vec![], vec![(0, "p")]],
            stock: vec![0; 2],
            files: vec![file_a.clone(), file_b.clone()],
            module: vec![false; 2],
            unbuildable: Default::default(),
            sourceless: vec![false; 2],
            oleans: vec![None; 2],
        };
        let base = [7u8; 32];
        let settings = std::collections::HashMap::new();
        let native_keys = std::collections::HashMap::new();
        let mk_a = super::super::driver::module_cache_key(&layout, &base, 0, "", None);
        let mk_b = super::super::driver::module_cache_key(&layout, &base, 1, "", None);
        let key_a = super::super::user_cache::UserCache::key(&mk_a, &[]);
        let key_b_on_si = super::super::user_cache::UserCache::key(&mk_b, &[art_a_si]);
        let key_b_on_src = super::super::user_cache::UserCache::key(&mk_b, &[art_a_src]);

        // Workspace A converted A from stock `.olean` and built B over it; Workspace B later built A & B from source.
        assert!(cache.record_stand_in(&mk_a, &key_a, &art_a_si, "", &file_a, &ws, &[(olean_a.clone(), olean_hash)], &build));
        assert!(cache.record(&mk_b, &key_b_on_si, &art_b_on_si, "", &[], &file_b, &ws, &build, false));
        assert!(cache.record(&mk_a, &key_a, &art_a_src, "", &[], &file_a, &ws, &build, false));
        assert!(cache.record(&mk_b, &key_b_on_src, &art_b_on_src, "", &[], &file_b, &ws, &build, false));

        // 1) With A's prior stand-in preference, A keeps `art_a_si` and B keeps `art_b_on_si`.
        let mut preferred = rustc_hash::FxHashMap::default();
        preferred.insert("A".to_string(), art_a_si);
        let ci = CacheInputs {
            cache: &cache,
            base,
            set_hashes: &[],
            set_digests: &[],
            settings: &settings,
            native_keys: &native_keys,
            leap_only: false,
            preferred_stand_ins: &preferred,
        };
        let pre = precompute_user_cache(&layout, &[true, true], &ci);
        assert_eq!(pre.hits[0].as_ref().unwrap().as_ref().unwrap().entry.artifact, art_a_si);
        assert_eq!(pre.hits[1].as_ref().unwrap().as_ref().unwrap().entry.artifact, art_b_on_si);

        // 2) Unverified native (`u:` native key with `oleans[0] = None`) suppresses the stand-in preference so
        // the portable source build is still served instead of being masked and dropped; once Lake verifies the
        // `.olean` (`oleans[0] = Some(...)`), the preference takes effect again.
        let mut unverified_native_keys = std::collections::HashMap::new();
        unverified_native_keys.insert("A".to_string(), "u:deadbeef".to_string());
        let mk_a_nat = super::super::driver::module_cache_key(&layout, &base, 0, "", Some("u:deadbeef"));
        let key_a_nat = super::super::user_cache::UserCache::key(&mk_a_nat, &[]);
        assert!(cache.record_stand_in(&mk_a_nat, &key_a_nat, &art_a_si, "", &file_a, &ws, &[(olean_a.clone(), olean_hash)], &build));
        assert!(cache.record(&mk_a_nat, &key_a_nat, &art_a_src, "", &[], &file_a, &ws, &build, false));
        let ci_reject = CacheInputs {
            cache: &cache,
            base,
            set_hashes: &[],
            set_digests: &[],
            settings: &settings,
            native_keys: &unverified_native_keys,
            leap_only: false,
            preferred_stand_ins: &preferred,
        };
        let pre_reject = precompute_user_cache(&layout, &[true, true], &ci_reject);
        assert_eq!(pre_reject.hits[0].as_ref().unwrap().as_ref().unwrap().entry.artifact, art_a_src);
        assert_eq!(pre_reject.hits[1].as_ref().unwrap().as_ref().unwrap().entry.artifact, art_b_on_src);

        let mut layout_verified_olean = layout.clone();
        layout_verified_olean.oleans[0] = Some(olean_a.clone());
        let pre_verified = precompute_user_cache(&layout_verified_olean, &[true, true], &ci_reject);
        assert_eq!(pre_verified.hits[0].as_ref().unwrap().as_ref().unwrap().entry.artifact, art_a_si);
        assert_eq!(pre_verified.hits[1].as_ref().unwrap().as_ref().unwrap().entry.artifact, art_b_on_si);

        // 3) Mutating A's stock `.olean` makes Phase 2 reject `art_a_si` and Phase 4 fall back to `art_a_src` + `art_b_on_src`.
        std::fs::write(&olean_a, b"stock-olean-a-stale").unwrap();
        let pre_stale = precompute_user_cache(&layout, &[true, true], &ci);
        assert_eq!(pre_stale.hits[0].as_ref().unwrap().as_ref().unwrap().entry.artifact, art_a_src);
        assert_eq!(pre_stale.hits[1].as_ref().unwrap().as_ref().unwrap().entry.artifact, art_b_on_src);

        let _ = std::fs::remove_dir_all(&root);
    }

    #[test]
    fn withdraw_stale_withdraws_orphan_with_missing_import_but_preserves_published_failure() {
        let root = std::env::temp_dir().join(format!("leap-withdraw-orphan-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        let ckpts = root.join("checkpoints");
        let store = ckpts.join("artifacts");
        fs::create_dir_all(&store).unwrap();
        let stripe = Stripe::lane(ckpts.clone(), 0, 1);

        let layout = Layout {
            deps: 0,
            dep_end: 0,
            names: ["A", "B", "F", "G", "Z", "MixedAbsent", "W", "MixedWithdrawn"].map(String::from).to_vec(),
            imports: vec![
                vec![],
                vec![(0, "p")],
                vec![],
                vec![(2, "p")],
                vec![],
                vec![(4, "p"), (2, "p")], // imports [Z (absent), F (failed)] -> canonical visits F before Z
                vec![],
                vec![(6, "p"), (2, "p")], // imports [W (withdrawn), F (failed)] -> canonical visits F before W
            ],
            stock: vec![0; 8],
            files: vec![PathBuf::new(); 8],
            module: vec![true; 8],
            unbuildable: Default::default(),
            sourceless: vec![false; 8],
            oleans: vec![None; 8],
        };
        let set = super::super::deps::DependencySet {
            dir: PathBuf::new(),
            modules: vec![],
            layers: None,
            lossy_modules: vec![],
            reader_lease: None,
        };
        let artifacts = super::super::artifacts::Artifacts::new(store.clone(), &set, &layout, vec![], Default::default());
        let write_art = |k: usize, manifest: &[(String, crate::artifact::Hash, bool)]| {
            let header = artifacts.header(k, crate::artifact::Origin::Built);
            let m: Vec<crate::artifact::Import> = manifest
                .iter()
                .map(|(name, hash, stand_in)| crate::artifact::Import {
                    module: name.clone(),
                    hash: *hash,
                    stand_in: *stand_in,
                })
                .collect();
            let body = b"{}";
            let sections: [(Section, &[u8]); 1] = [(Section::Module, body)];
            crate::artifact::store(&store, &header, &m, &sections)
                .expect("write test artifact")
        };

        // Case 1: B is published with a valid artifact, but its import A is absent (simulating interrupted publish).
        let fake_a = [0xaa; 32];
        let hash_b = write_art(1, &[("A".into(), fake_a, false)]);
        stripe.publish(1, &serde_json::json!({"module": "B", "status": "built", "artifact": crate::artifact::hex(&hash_b)}));

        // Case 2: F is a published failure (no artifact), and G imports F alone.
        stripe.publish(2, &serde_json::json!({"module": "F", "status": "failed"}));
        let fake_f = [0xff; 32];
        let hash_g = write_art(3, &[("F".into(), fake_f, false)]);
        stripe.publish(3, &serde_json::json!({"module": "G", "status": "built", "artifact": crate::artifact::hex(&hash_g)}));

        // Case 3: MixedAbsent imports [Z (absent), F (published failure)]; canonical order visits F before Z.
        let fake_z = [0xbb; 32];
        let hash_ma = write_art(5, &[("F".into(), fake_f, false), ("Z".into(), fake_z, false)]);
        stripe.publish(5, &serde_json::json!({"module": "MixedAbsent", "status": "built", "artifact": crate::artifact::hex(&hash_ma)}));

        // Case 4: MixedWithdrawn imports [W (withdrawn due to missing artifact), F (published failure)].
        let missing_w = [0xcc; 32];
        stripe.publish(6, &serde_json::json!({"module": "W", "status": "built", "artifact": crate::artifact::hex(&missing_w)}));
        let hash_mw = write_art(7, &[("F".into(), fake_f, false), ("W".into(), missing_w, false)]);
        stripe.publish(7, &serde_json::json!({"module": "MixedWithdrawn", "status": "built", "artifact": crate::artifact::hex(&hash_mw)}));

        withdraw_stale_with(&stripe, &artifacts, &layout, &[true; 8]);
        assert!(!stripe.published(1), "orphan B with absent import A must be withdrawn");
        assert!(stripe.published(2), "published failure F must be preserved");
        assert!(stripe.published(3), "checkpoint G importing published failure F alone must be preserved");
        assert!(!stripe.published(5), "MixedAbsent importing [Z (absent), F (failed)] must be withdrawn");
        assert!(!stripe.published(6), "W with missing artifact must be withdrawn");
        assert!(!stripe.published(7), "MixedWithdrawn importing [W (withdrawn), F (failed)] must be withdrawn");

        let _ = fs::remove_dir_all(&root);
    }

    #[test]
    fn ws_capture_defers_staging_cleanup_until_the_writer_stops() {
        let dir = std::env::temp_dir().join(format!("leap-pending-restage-clean-{}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();
        let worker_pid = 10_000_042u32;
        let image = dir.join("kernel-4.image");
        let nested_image_tmp = staged_tmp_path(&image, worker_pid);
        let err_file = image.with_extension("err");
        for p in [&image, &nested_image_tmp, &err_file] {
            fs::write(p, b"staging").unwrap();
        }
        let pending = PendingKernelRestage {
            number: 4,
            worker_pid,
            image: image.clone(),
            replayed_bytes: 0,
            snapshot_sections: Vec::new(),
            snapshot_replayed_len: 0,
            start: (0, 0),
            cache_target: None,
            swap_worker: false,
            ws_staging: None,
        };
        let guard = DetachedKernelRestage(pending);
        assert!(nested_image_tmp.exists());
        drop(guard);
        for p in [&image, &nested_image_tmp, &err_file] {
            assert!(!p.exists(), "cleanup must remove {}", p.display());
        }
        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn select_preinstalled_ws_kernel_entries_tracks_all_selected_image_modules() {
        // Superset image contains: 1=UnselectedExtra, 2=PrefixMod, 3=RepackDep, 4=CachedLeaf.
        // Only 2..=4 are selected; 3 and 4 are outside `ws_prefix`, yet all selected image entries
        // must be marked preinstalled so `Zygote::install` never re-imports them into the kernel.
        let ws_sections = vec![
            (1u32, [0x11; 32]),
            (2u32, [0x22; 32]),
            (3u32, [0x33; 32]),
            (4u32, [0x44; 32]),
        ];
        let manifest_modules = vec![
            WsKernelManifestEntry { index: 1, name: "Extra".into(), artifact: [0xa1; 32], kernel_hash: [0x11; 32] },
            WsKernelManifestEntry { index: 2, name: "Prefix".into(), artifact: [0xa2; 32], kernel_hash: [0x22; 32] },
            WsKernelManifestEntry { index: 3, name: "RepackDep".into(), artifact: [0xa3; 32], kernel_hash: [0x33; 32] },
            WsKernelManifestEntry { index: 4, name: "CachedLeaf".into(), artifact: [0xa4; 32], kernel_hash: [0x44; 32] },
        ];
        let selected = vec![false, false, true, true, true, true];
        let (in_ws_image, preinstalled) = select_preinstalled_ws_kernel_entries(
            &ws_sections,
            &manifest_modules,
            &selected,
            |k| match k {
                2 => Some([0xa2; 32]),
                3 => Some([0xa3; 32]),
                _ => None, // falls back to manifest artifact hash
            },
            |k| k != 3, // e.g. 3 came from checkpoint store rather than user cache
        );
        assert_eq!(in_ws_image, [1u32, 2, 3, 4].into_iter().collect());
        assert_eq!(
            preinstalled,
            vec![
                (2, [0x22; 32], [0xa2; 32], true),
                (3, [0x33; 32], [0xa3; 32], false),
                (4, [0x44; 32], [0xa4; 32], true),
            ]
        );
    }

    #[test]
    fn has_reachable_ws_preinstalled_ignores_isolated_leaves_but_tracks_repack_and_withdraw_diamonds() {
        // 0: Dep
        // 1: PreA (imports 0)
        // 2: PreB (imports 0)
        // 3: Mid (imports 1)
        // 4: Edited (unpublished, imports 3)
        // 5: DiamondLeaf (published, imports 3 and 2)
        // 6: IsolatedLeaf (published, imports 0)
        // 7: RepackTarget (published, needs_repack_root, imports 8)
        // 8: RepackDep (published, imports 0)
        let deps = 1;
        let n = 9;
        let selected = vec![false, true, true, true, true, true, true, true, true];
        let imports = vec![
            vec![],
            vec![0],
            vec![0],
            vec![1],
            vec![3],
            vec![3, 2],
            vec![0],
            vec![8],
            vec![0],
        ];
        let is_published = |k: usize| k != 4;
        let needs_repack_root = |k: usize| k == 7;

        // An isolated cached leaf left in `ws_kernel_preinstalled` is unreachable and must not block restaging.
        let isolated: rustc_hash::FxHashSet<u32> = [6u32].into_iter().collect();
        assert!(!has_reachable_ws_preinstalled_with(
            deps, n, &isolated, &selected, &imports, is_published, |_| false, needs_repack_root,
        ));

        // A preinstalled import of an exact-required repack target IS reachable until settled.
        let repack_dep: rustc_hash::FxHashSet<u32> = [8u32].into_iter().collect();
        assert!(has_reachable_ws_preinstalled_with(
            deps, n, &repack_dep, &selected, &imports, is_published, |_| false, needs_repack_root,
        ));

        // `PreB` (2) is imported by `DiamondLeaf` (5), which also imports unsettled `Mid` (3) needed by
        // unpublished `Edited` (4): while `Mid` is unsettled, `DiamondLeaf` can still be withdrawn and expose `PreB`.
        let pre_b: rustc_hash::FxHashSet<u32> = [2u32].into_iter().collect();
        assert!(has_reachable_ws_preinstalled_with(
            deps, n, &pre_b, &selected, &imports, is_published, |_| false, needs_repack_root,
        ));
        // Once `PreA` (1) and `Mid` (3) have settled in the kernel, `DiamondLeaf` can no longer withdraw, so `PreB`
        // is unreachable and restaging/worker swap can proceed.
        assert!(!has_reachable_ws_preinstalled_with(
            deps, n, &pre_b, &selected, &imports, is_published, |k| k == 1 || k == 3, needs_repack_root,
        ));
    }

    #[test]
    fn module_on_stand_ins_propagates_from_ws_set_batch_and_lane_checkpoints() {
        // Indices 0..2 are deps (0 = clean dep, 1 = ws-set stand-in).
        // Indices 2..8 are workspace modules:
        //   2 = Clean (imports 0)
        //   3 = WsSetImporter (imports 1)
        //   4 = LaneStandIn (published by a lane with olean=true, imports 0)
        //   5 = LaneImporter (cached hit importing 4)
        //   6 = TransitiveImporter (cached hit importing 5)
        //   7 = StandInOnStandIn (cached hit with olean=true importing 4)
        let deps = 2;
        let imports: Vec<Vec<(usize, &'static str)>> = vec![
            vec![],
            vec![],
            vec![(0, "")],
            vec![(1, "")],
            vec![(0, "")],
            vec![(4, "")],
            vec![(5, "")],
            vec![(4, "")],
        ];
        let dep_on_stand_ins = vec![false, true];
        let mut memo = vec![None; imports.len()];
        let mut rows: Vec<Option<Value>> = vec![None; imports.len()];
        rows[4] = Some(serde_json::json!({"module": "LaneStandIn", "status": "built", "olean": true, "onStandIns": false}));

        let mut compute = |k: usize, is_stand_in: bool, memo: &mut [Option<bool>], rows: &[Option<Value>]| -> bool {
            let upstream = imports[k].iter().any(|&(j, _)| {
                module_on_stand_ins_with(deps, &imports, &dep_on_stand_ins, memo, j, &mut |idx| rows[idx].clone())
            });
            memo[k] = Some(upstream || is_stand_in);
            upstream
        };

        assert!(!compute(2, false, &mut memo, &rows), "clean module stays off stand-ins");
        assert!(compute(3, false, &mut memo, &rows), "ws-set stand-in propagates to cached importer");
        assert!(compute(5, false, &mut memo, &rows), "lane-published olean module propagates to cached importer");
        assert!(compute(6, false, &mut memo, &rows), "transitive cached importer stays on stand-ins");
        assert!(compute(7, true, &mut memo, &rows), "stand-in importing stand-in gets upstream=true");

        // Simulating withdrawal and clean source rebuild of module 4 clears provenance for 4..=6.
        rows[4] = Some(serde_json::json!({"module": "LaneStandIn", "status": "built", "onStandIns": false}));
        memo[4] = None;
        memo[5] = None;
        memo[6] = None;
        assert!(!compute(5, false, &mut memo, &rows));
        assert!(!compute(6, false, &mut memo, &rows));
    }

    #[test]
    fn flush_deferred_kernel_revives_dead_worker_with_user_cache_and_no_double_import() {
        use crate::env::{Const, Env, Kind, Store};
        use crate::kernel::worker::{BuildKernel, NativeModule, Provenance, SectionAt};

        let exe = std::env::current_exe().unwrap();
        let Some(bin) = exe.ancestors().map(|d| d.join("leap-elab")).find(|p| p.is_file()) else {
            return;
        };
        let pid = std::process::id();
        let dir = std::env::temp_dir().join(format!("leap-flush-deferred-revive-{pid}"));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();

        let cache_artifacts = crate::elab::lean_meta::cache_dir().join("artifacts");
        std::fs::create_dir_all(&cache_artifacts).unwrap();
        let cache_m2 = cache_artifacts.join(format!(".test-deferred-m2-{pid}.sec"));
        let cache_m3 = cache_artifacts.join(format!(".test-deferred-m3-{pid}.sec"));
        struct Cleanup(Vec<PathBuf>, PathBuf);
        impl Drop for Cleanup {
            fn drop(&mut self) {
                for p in &self.0 { let _ = fs::remove_file(p); }
                let _ = fs::remove_dir_all(&self.1);
            }
        }
        let _cleanup = Cleanup(vec![cache_m2.clone(), cache_m3.clone()], dir.clone());

        let mut st = Store::empty();
        let prop = st.prop();
        let a_n = st.names.of("A");
        let b_n = st.names.of("B");
        let c_n = st.names.of("C");
        let d_n = st.names.of("D");
        let c_a = Const { name: a_n, lparams: vec![], ty: prop, kind: Kind::Axiom, unsafe_: false };
        let c_b = Const { name: b_n, lparams: vec![], ty: st.cnst(a_n, &[]), kind: Kind::Axiom, unsafe_: false };
        let c_c = Const { name: c_n, lparams: vec![], ty: st.cnst(a_n, &[]), kind: Kind::Axiom, unsafe_: false };
        let c_d = Const { name: d_n, lparams: vec![], ty: st.cnst(a_n, &[]), kind: Kind::Axiom, unsafe_: false };
        let env = Env::new(Vec::new());

        let mut prod = BuildKernel::start_bin(&bin).unwrap();
        prod.register_modules(&[(0, "M0".into()), (1, "M1".into()), (2, "M2".into()), (3, "M3".into())]).unwrap();
        let m0 = NativeModule { index: 0, name: "M0".into(), imports: Vec::new(), partial_axioms: Vec::new(), expose_all: true, expose_private_of: Vec::new(), unexposed_defs: Default::default() };
        prod.begin_module(m0).unwrap();
        prod.check(&st, &env, &[&c_a]).unwrap();
        let (h0, _sec0) = prod.commit_module(Provenance::Source).unwrap();
        let boot_img = dir.join("boot.image");
        prod.write_image(&boot_img).unwrap();

        let m1 = NativeModule { index: 1, name: "M1".into(), imports: vec![(0, h0)], partial_axioms: Vec::new(), expose_all: true, expose_private_of: Vec::new(), unexposed_defs: Default::default() };
        prod.begin_module(m1.clone()).unwrap();
        prod.check(&st, &env, &[&c_b]).unwrap();
        let (h1, sec1) = prod.commit_module(Provenance::Source).unwrap();

        let m2 = NativeModule { index: 2, name: "M2".into(), imports: vec![(0, h0), (1, h1)], partial_axioms: Vec::new(), expose_all: true, expose_private_of: Vec::new(), unexposed_defs: Default::default() };
        prod.begin_module(m2.clone()).unwrap();
        prod.check(&st, &env, &[&c_c]).unwrap();
        let (h2, sec2) = prod.commit_module(Provenance::Source).unwrap();

        let m3 = NativeModule { index: 3, name: "M3".into(), imports: vec![(0, h0), (1, h1), (2, h2)], partial_axioms: Vec::new(), expose_all: true, expose_private_of: Vec::new(), unexposed_defs: Default::default() };
        prod.begin_module(m3.clone()).unwrap();
        prod.check(&st, &env, &[&c_d]).unwrap();
        let (h3, sec3) = prod.commit_module(Provenance::Source).unwrap();
        drop(prod);

        let build_m1 = dir.join("m1.sec");
        fs::write(&build_m1, &sec1).unwrap();
        fs::write(&cache_m2, &sec2).unwrap();
        fs::write(&cache_m3, &sec3).unwrap();

        let at1 = SectionAt { path: build_m1, offset: 0, len: sec1.len() as u64, hash: h1 };
        let at2 = SectionAt { path: cache_m2, offset: 0, len: sec2.len() as u64, hash: h2 };
        let at3 = SectionAt { path: cache_m3, offset: 0, len: sec3.len() as u64, hash: h3 };

        let names: Vec<String> = vec!["M0".into(), "M1".into(), "M2".into(), "M3".into()];
        let imports = vec![
            vec![],
            vec![(0, "")],
            vec![(0, ""), (1, "")],
            vec![(0, ""), (1, ""), (2, "")],
        ];
        let layout = Layout {
            names: names.clone(),
            imports,
            stock: vec![usize::MAX; 4],
            files: vec![PathBuf::new(); 4],
            module: vec![false; 4],
            deps: 0,
            dep_end: 0,
            unbuildable: Default::default(),
            sourceless: vec![false; 4],
            oleans: vec![None; 4],
        };
        let empty_set = super::super::deps::DependencySet { dir: dir.clone(), modules: Vec::new(), layers: None, lossy_modules: Vec::new(), reader_lease: None };
        let mut artifacts = super::super::artifacts::Artifacts::new(dir.clone(), &empty_set, &layout, Vec::new(), Default::default());
        artifacts.set_kernel(0, h0);
        artifacts.set_kernel(1, h1);
        artifacts.set_kernel(2, h2);
        artifacts.set_kernel(3, h3);

        let mut base = BuildKernel::start_bin(&bin).unwrap();
        base.load_bootstrap_image(&boot_img, vec![(0, h0)], vec![]).unwrap();
        base.register_modules(&[(1, "M1".into()), (2, "M2".into()), (3, "M3".into())]).unwrap();
        base.begin_module(m1.clone()).unwrap();
        base.check(&st, &env, &[&c_b]).unwrap();
        let (h1_live, _) = base.commit_module(Provenance::Source).unwrap();
        assert_eq!(h1_live, h1);
        let trust_log = base.trust_log_path().map(Path::to_path_buf);

        let mut modules = crate::modules::Modules::empty();
        let m0_n = st.names.of("M0");
        let m1_n = st.names.of("M1");
        let m2_n = st.names.of("M2");
        let m3_n = st.names.of("M3");
        modules.add_module(m0_n, &[], false);
        modules.add_module(m1_n, &[(0, true, false, false)], false);
        modules.add_module(m2_n, &[(0, true, false, false), (1, true, false, false)], false);
        modules.add_module(m3_n, &[(0, true, false, false), (1, true, false, false), (2, true, false, false)], false);

        let mut meta = crate::meta::Meta::new(st, env, crate::info::Info::default());
        meta.modules = Some(modules);
        meta.root_kernels.sources.image = Some((boot_img, vec![(0, h0)]));
        meta.root_kernels.sources.registered = vec![(1, "M1".into()), (2, "M2".into()), (3, "M3".into())];
        meta.root_kernels.sources.trust_log = trust_log;
        meta.root_kernels.sources.imported.push((m1, at1.clone(), false));
        meta.root_kernels.sources.imported.push((m2, at2.clone(), true));
        meta.root_kernels.sources.imported.push((m3, at3.clone(), true));
        meta.kernel_replayed.push((1, at1, false));
        meta.kernel_deferred.push_back((2, at2, true));
        meta.kernel_deferred.push_back((3, at3, true));
        let dead_pid = base.worker_pid().unwrap();
        meta.kernel = Some(base);

        // Kill the kernel worker right before flushing deferred user-cache sections: `flush_deferred_kernel_in`
        // must revive the worker with M1 only, then install M2 and M3 once each via ImportCachedSection.
        let _ = std::process::Command::new("kill").args(["-9", &dead_pid.to_string()]).status();
        let deadline = std::time::Instant::now() + std::time::Duration::from_secs(5);
        while std::time::Instant::now() < deadline && meta.kernel.as_mut().unwrap().alive() {
            std::thread::sleep(std::time::Duration::from_millis(10));
        }
        assert!(!meta.kernel.as_mut().unwrap().alive());

        flush_deferred_kernel_in(&mut meta, &artifacts);
        assert!(meta.kernel_deferred.is_empty());
        assert_eq!(meta.kernel_replayed.iter().map(|&(i, _, c)| (i, c)).collect::<Vec<_>>(), vec![(1, false), (2, true), (3, true)]);
        let k = meta.kernel.as_mut().unwrap();
        k.flush_imports().unwrap();
        assert!(k.declared(&meta.st, b_n));
        assert!(k.declared(&meta.st, c_n));
        assert!(k.declared(&meta.st, d_n));
    }
}

fn row_is_or_on_stand_ins(row: &Value) -> bool {
    row["onStandIns"] == true || row["standIn"] == true || row["olean"] == true
}

/// Whether published module `j` is itself a stand-in (`olean`/`standIn`) or transitively imports one,
/// memoizing into `memo` (`0..deps` comes from `dep_on_stand_ins`; `deps..` comes from `load_row`).
fn module_on_stand_ins_with(
    deps: usize,
    imports: &[Vec<(usize, &'static str)>],
    dep_on_stand_ins: &[bool],
    memo: &mut [Option<bool>],
    j: usize,
    load_row: &mut impl FnMut(usize) -> Option<Value>,
) -> bool {
    if j < deps {
        return dep_on_stand_ins[j];
    }
    if let Some(v) = memo[j] {
        return v;
    }
    let own = load_row(j).is_some_and(|row| row_is_or_on_stand_ins(&row));
    let mut v = own;
    if !v {
        for &(imp, _) in &imports[j] {
            if module_on_stand_ins_with(deps, imports, dep_on_stand_ins, memo, imp, load_row) {
                v = true;
                break;
            }
        }
    }
    memo[j] = Some(v);
    v
}

fn ws_capture_worker_ready(at_shutdown: bool, retiring: impl FnOnce() -> bool) -> bool {
    at_shutdown || !retiring()
}

/// Whether an asynchronous workspace-prefix image capture may swap the live kernel worker (draining
/// `kernel_replayed`): forbidden while any preinstalled workspace modules remain unverified, because a
/// delayed verification failure must still be able to replay every settled delta module on fallback.
fn should_swap_worker_on_ws_capture(preinstalled_empty: bool, remaining_unpublished: usize, replayed_bytes: u64) -> bool {
    preinstalled_empty && restage_threshold(remaining_unpublished).is_some_and(|t| replayed_bytes >= t)
}

/// While a background dependency kernel image write is still running, skip starting a competing
/// workspace-prefix kernel capture (leaving `pending_dep_write` intact for polling and bounded shutdown
/// and `started = false` so capture can still run once the dep write finishes) and clear `defer_non_targets`
/// so non-target installs are never held behind the dep write.
fn defer_ws_capture_for_pending_dep_write(
    dep_write_pending: bool,
    cap: &mut Option<WsKernelCapture>,
) -> bool {
    if !dep_write_pending {
        return false;
    }
    if let Some(c) = cap.as_mut() {
        c.defer_non_targets = false;
    }
    true
}

/// Whether `Zygote::install` should temporarily hold non-target modules until a cached-prefix
/// `WsKernelCapture` settles, canceling capture if a target withdraws, pruning targets that are no longer
/// needed or reachable from any unpublished module, and keeping deferral armed while targets are still
/// reachable from an unpublished downstream module whose own cache lookup is pending.
fn should_hold_non_targets_for_ws_capture(
    cap: &mut Option<WsKernelCapture>,
    dep_write_pending: bool,
    is_published: impl Fn(usize) -> bool,
    is_needed: impl Fn(usize) -> bool,
    may_be_needed: impl Fn(usize) -> bool,
    is_kernel_settled: impl Fn(usize) -> bool,
    min_targets: usize,
) -> bool {
    let Some(c) = cap.as_ref() else { return false };
    if c.started || !c.defer_non_targets || dep_write_pending {
        return false;
    }
    if c.target_indices.iter().any(|&k| !is_published(k)) {
        *cap = None;
        return false;
    }
    let c = cap.as_mut().unwrap();
    c.target_indices.retain(|&k| is_needed(k) || may_be_needed(k));
    if c.target_indices.len() < min_targets {
        c.defer_non_targets = false;
        return false;
    }
    c.target_indices.iter().any(|&k| is_needed(k) && !is_kernel_settled(k))
}

/// Whether `chain` (in topological order of `imports`) forms a non-empty strict dependency chain
/// (`chain[i]` directly imports `chain[i - 1]` for every `i > 0`), so at most one module in `chain`
/// can ever be ready at a time.
fn is_dependency_chain(chain: &[usize], imports: &[Vec<usize>]) -> bool {
    !chain.is_empty() && chain.windows(2).all(|w| imports[w[1]].contains(&w[0]))
}

fn count_ready_unpublished(
    deps: usize,
    n: usize,
    selected: &[bool],
    local: &[bool],
    published: &[bool],
    claimed: &[bool],
    unpublished_imports: &[u32],
) -> usize {
    (deps..n)
        .filter(|&k| selected[k] && !local[k] && !published[k] && !claimed[k] && unpublished_imports[k] == 0)
        .count()
}

#[allow(clippy::too_many_arguments)]
fn count_ready_settled_unpublished(
    deps: usize,
    n: usize,
    selected: &[bool],
    local: &[bool],
    published: &[bool],
    claimed: &[bool],
    imports: &[Vec<usize>],
    settled: &[bool],
) -> usize {
    (deps..n)
        .filter(|&k| {
            selected[k]
                && !local[k]
                && !published[k]
                && !claimed[k]
                && imports[k].iter().all(|&j| published[j] && settled[j])
        })
        .count()
}

/// Partition a preselected workspace kernel image's workspace sections (`sections[dep_len..]`) into:
/// - `in_ws_image`: every workspace module index already entered in the loaded kernel image (selected or not,
///   so `register_modules` skips all of them), and
/// - `preinstalled`: every selected workspace module in `sections[dep_len..]` in image topological order,
///   carrying `(index, kernel_hash, artifact_hash, from_user_cache)`.
///
/// Every selected module in `sections[dep_len..]` must be marked in `ws_kernel_preinstalled` (not only those
/// in `cached_workspace_prefix`), because `leap-kernel` forbids re-importing any module already entered in the
/// image if a baseline override, repack, or stale-install withdrawal causes `Zygote::install` to visit it.
fn select_preinstalled_ws_kernel_entries(
    ws_sections: &[(u32, crate::artifact::Hash)],
    manifest_modules: &[WsKernelManifestEntry],
    selected: &[bool],
    artifact_of: impl Fn(usize) -> Option<crate::artifact::Hash>,
    from_user_cache: impl Fn(usize) -> bool,
) -> (
    rustc_hash::FxHashSet<u32>,
    Vec<(usize, crate::artifact::Hash, crate::artifact::Hash, bool)>,
) {
    let manifest_art: rustc_hash::FxHashMap<u32, crate::artifact::Hash> = manifest_modules
        .iter()
        .map(|e| (e.index, e.artifact))
        .collect();
    let mut in_ws_image = rustc_hash::FxHashSet::with_capacity_and_hasher(ws_sections.len(), Default::default());
    let mut preinstalled = Vec::new();
    for &(idx, k_hash) in ws_sections {
        in_ws_image.insert(idx);
        let k = idx as usize;
        if selected.get(k).copied().unwrap_or(false) {
            let art_hash = artifact_of(k)
                .or_else(|| manifest_art.get(&idx).copied())
                .expect("preselected ws-kernel module artifact hash");
            preinstalled.push((k, k_hash, art_hash, from_user_cache(k)));
        }
    }
    (in_ws_image, preinstalled)
}

/// Whether any unverified module still in `ws_kernel_preinstalled` remains reachable from an unpublished module,
/// an exact-required repack target, an in-flight repack, or a cached module that could still be withdrawn if an
/// unsettled import fails verification. Unreachable cached leaves left in `ws_kernel_preinstalled` can never be
/// visited by `Zygote::install` and must not block kernel restaging or worker swaps.
#[allow(clippy::too_many_arguments)]
fn has_reachable_ws_preinstalled_with(
    deps: usize,
    n: usize,
    ws_kernel_preinstalled: &rustc_hash::FxHashSet<u32>,
    selected: &[bool],
    imports: &[Vec<usize>],
    is_published: impl Fn(usize) -> bool,
    is_kernel_settled: impl Fn(usize) -> bool,
    needs_repack_root: impl Fn(usize) -> bool,
) -> bool {
    if ws_kernel_preinstalled.is_empty() {
        return false;
    }
    let mut withdrawable = vec![false; n];
    let mut reachable = vec![false; n];
    let mut changed = false;
    for k in deps..n {
        if selected[k] && (!is_published(k) || needs_repack_root(k)) {
            withdrawable[k] = true;
            changed = true;
        }
    }
    while changed {
        changed = false;
        for d in (deps..n).rev() {
            if withdrawable[d] || reachable[d] {
                for &j in &imports[d] {
                    if j >= deps && !reachable[j] {
                        reachable[j] = true;
                        changed = true;
                    }
                }
            }
        }
        for k in deps..n {
            if selected[k]
                && !withdrawable[k]
                && ((reachable[k] && !is_kernel_settled(k))
                    || imports[k].iter().any(|&j| j >= deps && withdrawable[j]))
            {
                withdrawable[k] = true;
                changed = true;
            }
        }
    }
    ws_kernel_preinstalled.iter().any(|&idx| {
        let k = idx as usize;
        reachable.get(k).copied().unwrap_or(false) || withdrawable.get(k).copied().unwrap_or(false)
    })
}
