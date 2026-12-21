//! A Lake build plan, assembled from `LakeOptions meta` (leap/lean-meta/LakeOptions.lean) and parallel header scans:
//! the targets, and the workspace modules they take in import order, each with its source file, package, header and
//! effective options.
use serde::{Deserialize, Serialize};
use serde_json::value::RawValue;
use std::path::{Path, PathBuf};

#[derive(Deserialize, Serialize, Clone)]
pub struct Plan {
    /// The workspace's root package.
    pub root: Option<String>,
    pub targets: Vec<Target>,
    pub modules: Vec<Module>,
    /// The environment Lake runs the workspace's programs in (`Workspace.augmentedEnvVars`): each variable with its
    /// value, or none to unset it.
    pub env: Vec<(String, Option<String>)>,
    /// The libraries of the planned modules that take more than their modules: targets they need built first (`needs`,
    /// `extraDepTargets`) or objects their modules' native code links (`moreLinkObjs`, `moreLinkLibs`, `extern_lib`).
    pub natives: Vec<Natives>,
    /// Leap's own builds alone (`leap build --no-olean`): no module from stock's `.olean` of it, and of the user's cache
    /// no stand-in and nothing built over one.
    #[serde(default, rename = "leapOnly")]
    pub leap_only: bool,
    /// Reuse cached artifacts and convert existing up-to-date stock `.olean` files only (`leap build --olean-only`):
    /// modules without a cache hit or usable stock `.olean` are not elaborated from source.
    #[serde(default, rename = "oleanOnly")]
    pub olean_only: bool,
    /// Custom Lake `target` declarations requested directly (e.g. `leap build auditModules`).
    #[serde(default, rename = "customTargets")]
    pub custom_targets: Vec<CustomTarget>,
    /// The modules the requested targets build without their IR: module targets requested as `M:olean` or
    /// `M:elabArts`, library targets' `elabArts`, and `lake lean`'s file, whose setup alone Lake builds. Lake runs
    /// no `irArts` job for them unless a module it builds imports them.
    #[serde(default)]
    pub elab_only_targets: Vec<String>,
    /// Resolved native library mappings for this build invocation, embedded directly into a per-invocation plan file
    /// so child builds never race on a shared `natives.json` and `--olean-only` builds never panic when natives are
    /// absent or stale.
    #[serde(default, skip_serializing_if = "Option::is_none", rename = "nativeFiles")]
    pub native_files: Option<Vec<NativeFile>>,
    /// Lake's `ws.leanOptions` (`ws.root.leanOptions`) for files outside declared libraries (`lake lean`).
    #[serde(default, skip_serializing_if = "Option::is_none", rename = "rootLeanOptions")]
    pub root_lean_options: Option<Box<RawValue>>,
    /// Lake's `ws.leanArgs` (`ws.root.moreLeanArgs`) for files outside declared libraries (`lake lean`).
    #[serde(default, skip_serializing_if = "Vec::is_empty", rename = "rootLeanArgs")]
    pub root_lean_args: Vec<String>,
    /// Lake's `ws.root.moreGlobalServerArgs` (passed by `lake serve` to `lean --server`).
    #[serde(default, skip_serializing_if = "Vec::is_empty", rename = "moreGlobalServerArgs")]
    pub more_global_server_args: Vec<String>,
    /// Lake's `ws.serverOptions` (`ws.root.moreServerOptions`) for files outside declared libs.
    #[serde(default, skip_serializing_if = "Option::is_none", rename = "rootServerOptions")]
    pub root_server_options: Option<Box<RawValue>>,
    /// BLAKE3 digest of the serialized `plan.json` bytes this plan was loaded from or written to.
    /// Cleared whenever the plan is mutated in place so fast dependency-memo lookups never observe stale hashes.
    #[serde(skip)]
    pub(crate) source_hash: Option<crate::artifact::Hash>,
}

/// One library's linked native inputs, persisted in `.lake/leap/natives.json` and embedded in a build's plan.
#[derive(Deserialize, Serialize, Clone, Debug, PartialEq, Eq)]
pub struct NativeFile {
    #[serde(default)]
    pub package: String,
    #[serde(default)]
    pub library: String,
    pub modules: Vec<String>,
    pub file: Option<PathBuf>,
    /// Content hash (BLAKE3 hex) of the exact link inputs linked into `file` (empty when `file` is `None`).
    #[serde(default, skip_serializing_if = "String::is_empty")]
    pub hash: String,
    /// Link inputs (`objects` and `libraries`) with their file stamps when `file` was linked, so stale mappings
    /// (deleted `.so` or modified/removed `.o`/`.a`/`.so` inputs) are rejected.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub inputs: Vec<NativeInput>,
}

/// One link input of a [`NativeFile`] with its file stamp at link time.
#[derive(Deserialize, Serialize, Clone, Debug, PartialEq, Eq)]
pub struct NativeInput {
    pub path: PathBuf,
    pub len: u64,
    pub modified: i64,
    pub dev: u64,
    pub ino: u64,
}

impl NativeFile {
    /// Whether this native mapping carries package/library identity, any linked shared library still exists on disk
    /// with a non-empty content hash and recorded inputs, and every recorded link input still exists with the same stamp.
    pub fn is_fresh(&self) -> bool {
        if self.package.is_empty() || self.library.is_empty() {
            return false;
        }
        if let Some(ref file) = self.file {
            if !file.is_file() || self.inputs.is_empty() || self.hash.is_empty() {
                return false;
            }
        } else if !self.inputs.is_empty() {
            return false;
        }
        self.inputs.iter().all(|inp| {
            super::plan_cache::stamp(&inp.path)
                .is_some_and(|s| s.matches(inp.len, inp.modified, inp.dev, inp.ino))
        })
    }

    /// Whether this mapping's recorded link inputs have the exact ordered path list `expected`.
    pub fn matches_input_paths(&self, expected: &[PathBuf]) -> bool {
        self.inputs.len() == expected.len()
            && self.inputs.iter().zip(expected).all(|(inp, exp)| inp.path == *exp)
    }
}

/// Verified native libraries and derived per-module native cache keys resolved once for a build invocation.
#[derive(Default)]
pub struct ResolvedNatives {
    pub files: std::collections::HashMap<String, PathBuf>,
    pub unverified_modules: rustc_hash::FxHashSet<String>,
    pub fingerprints: std::collections::HashMap<String, String>,
}

/// A custom Lake `target` declaration ([`Plan::custom_targets`]).
#[derive(Deserialize, Serialize, Debug, Clone, PartialEq, Eq)]
pub struct CustomTarget {
    pub package: String,
    pub target: String,
}

/// Self-contained leaf package configuration for running `LakeOptions pkg-natives`
/// without loading unrelated workspace packages.
#[derive(Deserialize, Serialize, Clone, Debug, PartialEq, Eq)]
#[serde(rename_all = "camelCase")]
pub struct StandaloneNativePkg {
    pub dir: PathBuf,
    pub rel_config_file: String,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub lake_opts: Vec<(String, String)>,
}

/// A library that takes more than its modules ([`Plan::natives`]), with its planned modules.
#[derive(Deserialize, Serialize, Clone)]
pub struct Natives {
    pub package: String,
    pub library: String,
    pub modules: Vec<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub standalone: Option<StandaloneNativePkg>,
}

/// A target as Lake's command line resolves its name.
#[derive(Deserialize, Serialize, Clone)]
pub struct Target {
    pub target: String,
    pub modules: Vec<String>,
    pub exe: Option<Exe>,
}

/// An executable target: its root module and its file's path (relative to the workspace, as Lake writes it).
#[derive(Deserialize, Serialize, Clone, Debug, PartialEq, Eq)]
pub struct Exe {
    pub root: String,
    pub file: PathBuf,
}

#[derive(Deserialize, Serialize, Clone)]
pub struct Module {
    pub name: String,
    pub file: PathBuf,
    pub package: Option<String>,
    /// Whether the module is a module of the module system (`module` in its header).
    pub module: bool,
    /// Its header's imports (Lean's `HeaderSyntax.imports`), the toolchain's included.
    pub imports: Vec<Import>,
    pub settings: Box<RawValue>,
    pub precompile: bool,
    /// Lake-level warnings for this module (e.g. importing a `requiresModuleSystem` package without `module`).
    #[serde(default)]
    pub warnings: Vec<String>,
    /// Its `.olean` of stock's build, when Lake's build would take it as it is: the command line adds it to the plan
    /// (`cli`'s stock check) unless the build uses leap's own artifacts alone.
    #[serde(default)]
    pub olean: Option<PathBuf>,
    /// Lake's `mod.leanArgs` (`buildType.leanArgs ++ pkg.moreLeanArgs ++ lib.moreLeanArgs`).
    #[serde(default, skip_serializing_if = "Vec::is_empty", rename = "leanArgs")]
    pub lean_args: Vec<String>,
    /// Lake's `mod.weakLeanArgs` (`pkg.weakLeanArgs ++ lib.weakLeanArgs`).
    #[serde(default, skip_serializing_if = "Vec::is_empty", rename = "weakLeanArgs")]
    pub weak_lean_args: Vec<String>,
    /// Lake's `mod.serverOptions` (`leanOptions ++ moreServerOptions`) when distinct from `settings`.
    #[serde(default, skip_serializing_if = "Option::is_none", rename = "serverOptions")]
    pub server_options: Option<Box<RawValue>>,
    /// Set on the target module of `leap lean` when `weakLeanArgs` `-D`s were stripped to match stock `lake lean`
    /// (`prepareLeanCommand` passes `mod.leanArgs` only), or on `rawLean` invocations: prevents reusing a
    /// `weakLeanArgs`-built / default stock `.olean` or polluting `dependency_set`.
    #[serde(default, skip_serializing_if = "std::ops::Not::not", rename = "skipStockOlean")]
    pub skip_stock_olean: bool,
    /// Raw CLI `-D name=value` overrides passed to `leap lean` / `lake env lean` / `lean` for this module,
    /// in command-line order. Kept empty on normal plans; when non-empty, every entry is validated against
    /// Lean's option registry and hashed into [`Plan::settings`] so default and overridden cache keys stay disjoint.
    #[serde(default, rename = "cliDefines", skip_serializing_if = "Vec::is_empty")]
    pub cli_defines: Vec<(String, String)>,
    /// Whether this module is elaborated under raw `lean` / `lake env lean` semantics without Lake's
    /// `--setup` options, package, or precompile flag.
    #[serde(default, rename = "rawLean", skip_serializing_if = "is_false")]
    pub raw_lean: bool,
    /// Whether this module's settings match Lake's `Workspace.findModuleBySrc?` winner for `self.file`
    /// (i.e. a single-file `leap lean FILE` lookup can safely reuse this plan entry without mis-selecting
    /// an executable's or shadowed library's options).
    #[serde(default, rename = "bySrcOwner", skip_serializing_if = "is_false")]
    pub by_src_owner: bool,
}

fn is_false(b: &bool) -> bool {
    !*b
}

impl Module {
    /// Whether this module has an ad-hoc CLI invocation override (`rawLean`, `-D`, or stripped `weakLeanArgs`)
    /// that must stay isolated from default workspace builds, stock `.olean` reuse, and shared dependency sets.
    pub fn is_ad_hoc_override(&self) -> bool {
        self.raw_lean || !self.cli_defines.is_empty() || self.skip_stock_olean
    }
}

const PLAN_BIN_MAGIC: &[u8; 8] = b"LPBN0002";
const RUN_PLAN_BIN_MAGIC: &[u8; 8] = b"LPRN0002";

/// Extra metadata carried alongside a per-invocation run plan (`LPRN0002`) so trimmed workspace run plans
/// preserve precomputed native keys and precompiled dependency module names without shipping full dependency rows.
#[derive(Default)]
pub struct RunPlanMeta {
    pub native_keys: Option<std::collections::HashMap<String, String>>,
    pub precompiled_deps: Vec<String>,
}

#[derive(Deserialize, Serialize)]
struct StandaloneNativePkgBin {
    dir: PathBuf,
    rel_config_file: String,
    lake_opts: Vec<(String, String)>,
}

#[derive(Deserialize, Serialize)]
struct NativesBin {
    package: String,
    library: String,
    modules: Vec<String>,
    standalone: Option<StandaloneNativePkgBin>,
}

#[derive(Deserialize, Serialize)]
struct NativeFileBin {
    package: String,
    library: String,
    modules: Vec<String>,
    file: Option<PathBuf>,
    hash: String,
    inputs: Vec<NativeInput>,
}

#[derive(Deserialize, Serialize)]
pub(crate) struct PlanBin {
    root: Option<String>,
    targets: Vec<Target>,
    modules: Vec<ModuleBin>,
    env: Vec<(String, Option<String>)>,
    natives: Vec<NativesBin>,
    leap_only: bool,
    olean_only: bool,
    custom_targets: Vec<CustomTarget>,
    #[serde(default)]
    elab_only_targets: Vec<String>,
    native_files: Option<Vec<NativeFileBin>>,
    root_lean_options: Option<String>,
    root_lean_args: Vec<String>,
    more_global_server_args: Vec<String>,
    root_server_options: Option<String>,
}

#[derive(Deserialize, Serialize)]
struct ModuleBin {
    name: String,
    file: PathBuf,
    package: Option<String>,
    module: bool,
    imports: Vec<Import>,
    settings: String,
    precompile: bool,
    warnings: Vec<String>,
    olean: Option<PathBuf>,
    lean_args: Vec<String>,
    weak_lean_args: Vec<String>,
    server_options: Option<String>,
    skip_stock_olean: bool,
    cli_defines: Vec<(String, String)>,
    raw_lean: bool,
    by_src_owner: bool,
}

impl PlanBin {
    pub(crate) fn from_plan(plan: &Plan) -> Self {
        PlanBin {
            root: plan.root.clone(),
            targets: plan.targets.clone(),
            modules: plan
                .modules
                .iter()
                .map(|m| ModuleBin {
                    name: m.name.clone(),
                    file: m.file.clone(),
                    package: m.package.clone(),
                    module: m.module,
                    imports: m.imports.clone(),
                    settings: m.settings.get().to_owned(),
                    precompile: m.precompile,
                    warnings: m.warnings.clone(),
                    olean: m.olean.clone(),
                    lean_args: m.lean_args.clone(),
                    weak_lean_args: m.weak_lean_args.clone(),
                    server_options: m.server_options.as_ref().map(|r| r.get().to_owned()),
                    skip_stock_olean: m.skip_stock_olean,
                    cli_defines: m.cli_defines.clone(),
                    raw_lean: m.raw_lean,
                    by_src_owner: m.by_src_owner,
                })
                .collect(),
            env: plan.env.clone(),
            natives: plan
                .natives
                .iter()
                .map(|n| NativesBin {
                    package: n.package.clone(),
                    library: n.library.clone(),
                    modules: n.modules.clone(),
                    standalone: n.standalone.as_ref().map(|s| StandaloneNativePkgBin {
                        dir: s.dir.clone(),
                        rel_config_file: s.rel_config_file.clone(),
                        lake_opts: s.lake_opts.clone(),
                    }),
                })
                .collect(),
            leap_only: plan.leap_only,
            olean_only: plan.olean_only,
            custom_targets: plan.custom_targets.clone(),
            elab_only_targets: plan.elab_only_targets.clone(),
            native_files: plan.native_files.as_ref().map(|rows| {
                rows.iter()
                    .map(|r| NativeFileBin {
                        package: r.package.clone(),
                        library: r.library.clone(),
                        modules: r.modules.clone(),
                        file: r.file.clone(),
                        hash: r.hash.clone(),
                        inputs: r.inputs.clone(),
                    })
                    .collect()
            }),
            root_lean_options: plan.root_lean_options.as_ref().map(|r| r.get().to_owned()),
            root_lean_args: plan.root_lean_args.clone(),
            more_global_server_args: plan.more_global_server_args.clone(),
            root_server_options: plan.root_server_options.as_ref().map(|r| r.get().to_owned()),
        }
    }

    pub(crate) fn into_plan(self) -> Result<Plan, serde_json::Error> {
        let mut modules = Vec::with_capacity(self.modules.len());
        for m in self.modules {
            let settings = RawValue::from_string(m.settings)?;
            let server_options = m.server_options.map(RawValue::from_string).transpose()?;
            modules.push(Module {
                name: m.name,
                file: m.file,
                package: m.package,
                module: m.module,
                imports: m.imports,
                settings,
                precompile: m.precompile,
                warnings: m.warnings,
                olean: m.olean,
                lean_args: m.lean_args,
                weak_lean_args: m.weak_lean_args,
                server_options,
                skip_stock_olean: m.skip_stock_olean,
                cli_defines: m.cli_defines,
                raw_lean: m.raw_lean,
                by_src_owner: m.by_src_owner,
            });
        }
        Ok(Plan {
            root: self.root,
            targets: self.targets,
            modules,
            env: self.env,
            natives: self
                .natives
                .into_iter()
                .map(|n| Natives {
                    package: n.package,
                    library: n.library,
                    modules: n.modules,
                    standalone: n.standalone.map(|s| StandaloneNativePkg {
                        dir: s.dir,
                        rel_config_file: s.rel_config_file,
                        lake_opts: s.lake_opts,
                    }),
                })
                .collect(),
            leap_only: self.leap_only,
            olean_only: self.olean_only,
            custom_targets: self.custom_targets,
            elab_only_targets: self.elab_only_targets,
            native_files: self.native_files.map(|rows| {
                rows.into_iter()
                    .map(|r| NativeFile {
                        package: r.package,
                        library: r.library,
                        modules: r.modules,
                        file: r.file,
                        hash: r.hash,
                        inputs: r.inputs,
                    })
                    .collect()
            }),
            root_lean_options: self.root_lean_options.map(RawValue::from_string).transpose()?,
            root_lean_args: self.root_lean_args,
            more_global_server_args: self.more_global_server_args,
            root_server_options: self.root_server_options.map(RawValue::from_string).transpose()?,
            source_hash: None,
        })
    }
}

/// Lean's `Import`.
#[derive(Deserialize, Serialize, Debug, Clone)]
#[serde(rename_all = "camelCase")]
pub struct Import {
    pub module: String,
    pub import_all: bool,
    pub is_exported: bool,
    pub is_meta: bool,
}

impl Import {
    /// The import's flags as `imports.txt` writes them: `p` public, `a` import all, `m` meta.
    pub fn flags(&self) -> &'static str {
        super::deps::import_flags_str(self.is_exported, self.import_all, self.is_meta)
    }
}

#[derive(Hash, PartialEq, Eq)]
pub(crate) struct SettingsMemoKey<'a> {
    raw_lean: bool,
    precompile: bool,
    sync_root: bool,
    package: Option<&'a str>,
    settings: &'a str,
    weak_lean_args: &'a [String],
    lean_args: &'a [String],
    cli_defines: &'a [(String, String)],
}

impl Plan {
    /// Match each library in [`Plan::natives`] against `rows`, keeping only fresh rows whose `(package, library)`
    /// matches and whose linked `.so`, content hash, and input stamps still hold. Each returned [`NativeFile`] carries
    /// the current plan's `modules` list rather than any stale module list from an earlier build.
    pub fn match_native_rows(&self, rows: &[NativeFile]) -> (Vec<NativeFile>, rustc_hash::FxHashSet<(String, String)>) {
        let mut matched = Vec::new();
        let mut verified = rustc_hash::FxHashSet::default();
        for n in &self.natives {
            if let Some(row) = rows.iter().find(|r| r.package == n.package && r.library == n.library && r.is_fresh()) {
                verified.insert((n.package.clone(), n.library.clone()));
                matched.push(NativeFile {
                    package: n.package.clone(),
                    library: n.library.clone(),
                    modules: n.modules.clone(),
                    file: row.file.clone(),
                    hash: row.hash.clone(),
                    inputs: row.inputs.clone(),
                });
            }
        }
        (matched, verified)
    }

    /// Modules belonging to any library in [`Plan::natives`] whose `(package, library)` is not in `verified`.
    /// Excluding these from `precompiled` when natives have not been built prevents `dlopen(RTLD_NOW)` from aborting
    /// on unresolved native C symbols under `--olean-only` / LSP `dependencyBuildMode: "never"`.
    pub fn unverified_native_modules(&self, verified: &rustc_hash::FxHashSet<(String, String)>) -> rustc_hash::FxHashSet<String> {
        let mut out = rustc_hash::FxHashSet::default();
        for n in &self.natives {
            if !verified.contains(&(n.package.clone(), n.library.clone())) {
                for m in &n.modules {
                    out.insert(m.clone());
                }
            }
        }
        out
    }

    /// Per-module transitive native fingerprint for `UserCache::module_key_with_natives`. A module whose transitive
    /// import closure (including itself) touches no library in [`Plan::natives`] is omitted (pure-Lean modules keep
    /// their exact base `UserCache::module_key`). Modules reaching any native library get a deterministic BLAKE3 hex
    /// over every reachable `(package, library, state)` where `state` is `"hash:<hex>"`, `"none"`, or `"unverified"`.
    pub fn native_fingerprints(
        &self,
        rows: &[NativeFile],
        verified: &rustc_hash::FxHashSet<(String, String)>,
    ) -> std::collections::HashMap<String, String> {
        if self.natives.is_empty() || self.modules.is_empty() {
            return Default::default();
        }
        let mut row_map: rustc_hash::FxHashMap<(&str, &str), &NativeFile> = Default::default();
        for r in rows {
            row_map.insert((r.package.as_str(), r.library.as_str()), r);
        }
        let mut unique_libs: Vec<(&str, &str)> = self
            .natives
            .iter()
            .map(|n| (n.package.as_str(), n.library.as_str()))
            .collect();
        unique_libs.sort_unstable();
        unique_libs.dedup();

        let lib_index: rustc_hash::FxHashMap<(&str, &str), usize> = unique_libs
            .iter()
            .enumerate()
            .map(|(i, &k)| (k, i))
            .collect();
        let lib_states: Vec<(&str, &str, String, bool)> = unique_libs
            .iter()
            .map(|&(pkg, lib)| {
                let is_verified = verified.contains(&(pkg.to_owned(), lib.to_owned()));
                let (state, unverified) = if is_verified {
                    match row_map.get(&(pkg, lib)) {
                        Some(r) if r.file.is_some() => (format!("hash:{}", r.hash), false),
                        Some(_) => (String::from("none"), false),
                        None => (String::from("unverified"), true),
                    }
                } else {
                    (String::from("unverified"), true)
                };
                (pkg, lib, state, unverified)
            })
            .collect();

        let n_mods = self.modules.len();
        let words = unique_libs.len().div_ceil(64);
        let mod_idx: rustc_hash::FxHashMap<&str, usize> = self
            .modules
            .iter()
            .enumerate()
            .map(|(i, m)| (m.name.as_str(), i))
            .collect();
        let mut bits = vec![0u64; n_mods * words];
        for n in &self.natives {
            let bit = lib_index[&(n.package.as_str(), n.library.as_str())];
            let (w, mask) = (bit / 64, 1u64 << (bit % 64));
            for m in &n.modules {
                if let Some(&idx) = mod_idx.get(m.as_str()) {
                    bits[idx * words + w] |= mask;
                }
            }
        }

        // Single iterative post-order DFS over the module graph: O(V + E * ceil(N/64)), handling diamonds,
        // arbitrary module orders, and defensive cycles without quadratic per-module traversals.
        let mut state = vec![0u8; n_mods]; // 0 = unvisited, 1 = on stack, 2 = done
        let mut stack: Vec<(usize, usize)> = Vec::new();
        for start in 0..n_mods {
            if state[start] != 0 {
                continue;
            }
            state[start] = 1;
            stack.push((start, 0));
            while let Some((u, edge)) = stack.last_mut() {
                let u_idx = *u;
                let imports = &self.modules[u_idx].imports;
                if *edge < imports.len() {
                    let imp_name = imports[*edge].module.as_str();
                    *edge += 1;
                    if let Some(&v) = mod_idx.get(imp_name) {
                        if state[v] == 0 {
                            state[v] = 1;
                            stack.push((v, 0));
                        } else if state[v] == 2 {
                            let (dst, src) = (u_idx * words, v * words);
                            for w in 0..words {
                                bits[dst + w] |= bits[src + w];
                            }
                        }
                    }
                } else {
                    state[u_idx] = 2;
                    stack.pop();
                    if let Some(&(parent, _)) = stack.last() {
                        let (dst, src) = (parent * words, u_idx * words);
                        for w in 0..words {
                            bits[dst + w] |= bits[src + w];
                        }
                    }
                }
            }
        }

        // Memoize hashes by exact bitset so long chains sharing the same native closure hash once.
        let mut hash_cache: rustc_hash::FxHashMap<&[u64], String> = Default::default();
        let mut out = std::collections::HashMap::new();
        for (idx, m) in self.modules.iter().enumerate() {
            let slice = &bits[idx * words..(idx + 1) * words];
            if slice.iter().all(|&w| w == 0) {
                continue;
            }
            let fp = hash_cache
                .entry(slice)
                .or_insert_with(|| {
                    let mut h = blake3::Hasher::new_derive_key("leap module natives v1");
                    let mut any_unverified = false;
                    for (w_idx, &word) in slice.iter().enumerate() {
                        let mut rem = word;
                        while rem != 0 {
                            let tz = rem.trailing_zeros() as usize;
                            let bit = w_idx * 64 + tz;
                            let (pkg, lib, ref st, unv) = lib_states[bit];
                            if unv {
                                any_unverified = true;
                            }
                            for part in [pkg.as_bytes(), lib.as_bytes(), st.as_bytes()] {
                                h.update(&(part.len() as u64).to_le_bytes());
                                h.update(part);
                            }
                            rem &= rem - 1;
                        }
                    }
                    let prefix = if any_unverified { "u:" } else { "v:" };
                    format!("{prefix}{}", h.finalize().to_hex())
                })
                .clone();
            out.insert(m.name.clone(), fp);
        }
        out
    }

    /// Resolve and verify this plan's native libraries once for a child build at `path`.
    /// Under [`Plan::olean_only`], missing or stale native mappings never panic and their libraries' modules are
    /// reported in [`ResolvedNatives::unverified_modules`]. In normal mode (`!olean_only`), any missing or stale
    /// native mapping fails closed instead of silently dropping native files while leaving `precompile` enabled.
    pub fn resolve_natives_for_run(&self, path: &Path) -> ResolvedNatives {
        self.resolve_natives_for_run_with(path, None)
    }

    pub fn resolve_natives_for_run_with(
        &self,
        path: &Path,
        precomputed_fingerprints: Option<std::collections::HashMap<String, String>>,
    ) -> ResolvedNatives {
        if self.natives.is_empty() {
            return ResolvedNatives::default();
        }
        let source_rows: Option<Vec<NativeFile>> = if let Some(ref rows) = self.native_files {
            Some(rows.clone())
        } else {
            let file = path.with_file_name("natives.json");
            if self.olean_only {
                std::fs::read_to_string(&file).ok().and_then(|t| serde_json::from_str(&t).ok())
            } else {
                let text = std::fs::read_to_string(&file)
                    .unwrap_or_else(|e| panic!("{}: {e}", file.display()));
                let rows: Vec<NativeFile> = serde_json::from_str(&text)
                    .unwrap_or_else(|e| panic!("{}: {e}", file.display()));
                Some(rows)
            }
        };
        let (matched, verified) = match source_rows {
            Some(ref rows) => self.match_native_rows(rows),
            None => (Vec::new(), Default::default()),
        };
        let unverified_modules = self.unverified_native_modules(&verified);
        if !self.olean_only && !unverified_modules.is_empty() {
            let missing: Vec<String> = self
                .natives
                .iter()
                .filter(|n| !verified.contains(&(n.package.clone(), n.library.clone())))
                .map(|n| format!("{} {}", n.package, n.library))
                .collect();
            panic!(
                "{}: missing or stale native library mapping(s) in normal build: {}",
                path.display(),
                missing.join(", ")
            );
        }
        let fingerprints = precomputed_fingerprints
            .unwrap_or_else(|| self.native_fingerprints(&matched, &verified));
        let files = matched
            .into_iter()
            .filter_map(|r| Some((r.modules, r.file?)))
            .flat_map(|(modules, file)| modules.into_iter().map(move |m| (m, file.clone())))
            .collect();
        ResolvedNatives { files, unverified_modules, fingerprints }
    }

    pub fn load(path: &Path) -> Plan {
        Self::load_for_run(path).0
    }

    /// Load a build plan file (per-invocation `LPRN0002` with optional precomputed native keys and trimmed
    /// precompiled dependency names, `LPBN0002` binary plan, or JSON plan).
    pub fn load_for_run(path: &Path) -> (Plan, RunPlanMeta) {
        let text = std::fs::read(path).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
        if let Some(decoded) = Self::from_run_bin(&text) {
            return decoded;
        }
        if let Some(plan) = Self::from_bin(&text) {
            return (plan, RunPlanMeta::default());
        }
        let plan = serde_json::from_slice(&text).unwrap_or_else(|e| panic!("{}: a Lake build plan: {e}", path.display()));
        (plan, RunPlanMeta::default())
    }

    /// Names of all precompiled modules in this plan, including any omitted from a trimmed run plan (`extra`).
    pub fn precompiled_modules(&self, extra: &[String]) -> Vec<String> {
        self.modules
            .iter()
            .filter(|m| m.precompile)
            .map(|m| m.name.clone())
            .chain(extra.iter().cloned())
            .collect()
    }

    /// Encode this plan in a compact binary format (`LPBN0002`) for fast internal cache and daemon IPC reads.
    pub fn to_bin(&self) -> Vec<u8> {
        let bin = PlanBin::from_plan(self);
        let body = bincode::serialize(&bin).expect("serialize binary build plan");
        let mut out = Vec::with_capacity(PLAN_BIN_MAGIC.len() + body.len());
        out.extend_from_slice(PLAN_BIN_MAGIC);
        out.extend_from_slice(&body);
        out
    }

    /// Encode a per-invocation run plan (`LPRN0002`), optionally carrying precomputed transitive native
    /// fingerprints for the kept modules and the names of precompiled dependency modules omitted by trimming.
    pub fn to_run_bin(
        &self,
        native_keys: Option<&std::collections::HashMap<String, String>>,
        precompiled_deps: &[String],
    ) -> Vec<u8> {
        let bin = PlanBin::from_plan(self);
        let keys: Option<Vec<(String, String)>> = native_keys.map(|m| {
            m.iter().map(|(k, v)| (k.clone(), v.clone())).collect()
        });
        let body = bincode::serialize(&(bin, keys, precompiled_deps)).expect("serialize binary run plan");
        let mut out = Vec::with_capacity(RUN_PLAN_BIN_MAGIC.len() + body.len());
        out.extend_from_slice(RUN_PLAN_BIN_MAGIC);
        out.extend_from_slice(&body);
        out
    }

    /// Decode a plan previously encoded by [`Plan::to_bin`], returning `None` if `bytes` is not in that format.
    pub fn from_bin(bytes: &[u8]) -> Option<Plan> {
        let body = bytes.strip_prefix(PLAN_BIN_MAGIC)?;
        let bin: PlanBin = bincode::deserialize(body).ok()?;
        bin.into_plan().ok()
    }

    /// Decode a per-invocation run plan previously encoded by [`Plan::to_run_bin`].
    pub fn from_run_bin(bytes: &[u8]) -> Option<(Plan, RunPlanMeta)> {
        let body = bytes.strip_prefix(RUN_PLAN_BIN_MAGIC)?;
        let (bin, keys, precompiled_deps): (PlanBin, Option<Vec<(String, String)>>, Vec<String>) =
            bincode::deserialize(body).ok()?;
        let plan = bin.into_plan().ok()?;
        let native_keys = keys.map(|v| v.into_iter().collect());
        Some((plan, RunPlanMeta { native_keys, precompiled_deps }))
    }

    /// The modules of the workspace's other packages in plan order (without canonical topological sorting),
    /// excluding any module with ad-hoc CLI overrides (`rawLean` or `-D`) and anything transitively importing one.
    pub(crate) fn dependencies_unordered(&self) -> Vec<&Module> {
        if !self.modules.iter().any(|m| m.is_ad_hoc_override()) {
            self.modules.iter().filter(|m| m.package != self.root).collect()
        } else {
            let mut tainted: rustc_hash::FxHashSet<&str> = rustc_hash::FxHashSet::default();
            for m in &self.modules {
                if m.is_ad_hoc_override() || m.imports.iter().any(|i| tainted.contains(i.module.as_str())) {
                    tainted.insert(m.name.as_str());
                }
            }
            self.modules
                .iter()
                .filter(|m| m.package != self.root && !tainted.contains(m.name.as_str()))
                .collect()
        }
    }

    /// The modules of the workspace's other packages in canonical topological order, excluding any module with
    /// ad-hoc CLI overrides (`rawLean` or `-D`) and anything transitively importing one, so overridden
    /// targets under `.lake/packages` never enter or pollute the shared dependency set and sibling targets
    /// sharing the same dependency closure produce identical `dependency-set.json` memos.
    pub fn dependencies(&self) -> Vec<&Module> {
        canonical(self.dependencies_unordered())
    }

    /// The dependency modules `roots` and those they import, transitively, as [`Plan::dependencies`] has them, in its
    /// order of those alone: the dependencies of a workspace whose own modules import `roots`. None when a root is not one
    /// of the plan's dependency modules.
    pub fn closure(&self, roots: &[String]) -> Option<Vec<&Module>> {
        let deps = self.dependencies();
        let by_name: rustc_hash::FxHashMap<&str, &Module> = deps.iter().map(|m| (m.name.as_str(), *m)).collect();
        let mut todo = roots.iter().map(|r| by_name.get(r.as_str()).copied()).collect::<Option<Vec<_>>>()?;
        let mut seen: rustc_hash::FxHashSet<&str> = rustc_hash::FxHashSet::default();
        let mut closure = Vec::new();
        while let Some(m) = todo.pop() {
            if !seen.insert(m.name.as_str()) { continue; }
            closure.push(m);
            todo.extend(m.imports.iter().filter_map(|i| by_name.get(i.module.as_str()).copied()));
        }
        Some(canonical(closure))
    }

    /// Compute a single module's Lake settings JSON row (matching [`Self::settings`]), memoized by its
    /// effective settings tuple in `memo` so workspaces with thousands of modules sharing package defaults
    /// build each distinct JSON row once.
    fn module_settings_raw<'a, 'b>(
        &'a self,
        m: &'a Module,
        sync: bool,
        memo: &'b mut rustc_hash::FxHashMap<SettingsMemoKey<'a>, Box<RawValue>>,
    ) -> &'b RawValue {
        let sync_root = sync && !m.raw_lean && m.package == self.root;
        let key = SettingsMemoKey {
            raw_lean: m.raw_lean,
            precompile: m.precompile,
            sync_root,
            package: m.package.as_deref(),
            settings: m.settings.get(),
            weak_lean_args: m.weak_lean_args.as_slice(),
            lean_args: m.lean_args.as_slice(),
            cli_defines: m.cli_defines.as_slice(),
        };
        memo.entry(key).or_insert_with(|| {
            let row = if m.raw_lean {
                let val = if m.cli_defines.is_empty() {
                    serde_json::json!({
                        "settings": [],
                        "package": serde_json::Value::Null,
                        "precompile": false,
                        "rawLean": true,
                    })
                } else {
                    serde_json::json!({
                        "settings": [],
                        "package": serde_json::Value::Null,
                        "precompile": false,
                        "rawLean": true,
                        "cliDefines": &m.cli_defines,
                    })
                };
                RawValue::from_string(val.to_string()).expect("a module's settings")
            } else {
                let defines = if m.weak_lean_args.is_empty() && m.lean_args.is_empty() {
                    Ok(m.cli_defines.clone())
                } else {
                    let mut combined = Vec::with_capacity(m.weak_lean_args.len() + m.lean_args.len());
                    combined.extend_from_slice(&m.weak_lean_args);
                    combined.extend_from_slice(&m.lean_args);
                    extract_lean_arg_defines(&combined, true).map(|mut defs| {
                        defs.extend(m.cli_defines.iter().cloned());
                        defs
                    })
                };
                settings_row_json(&m.settings, m.package.as_deref(), m.precompile, defines)
            };
            if sync_root { synchronous(Some(&row)) } else { row }
        })
    }

    /// Visit each module in `modules` with its computed Lake settings JSON string without building a
    /// per-module `HashMap<String, Box<RawValue>>`, memoizing identical settings tuples across modules.
    pub(crate) fn for_each_settings<'a>(&'a self, modules: &[&'a Module], mut visit: impl FnMut(&'a Module, &str)) {
        let sync = synchronous_pass();
        let mut memo: rustc_hash::FxHashMap<SettingsMemoKey<'a>, Box<RawValue>> = Default::default();
        for &m in modules {
            let row = self.module_settings_raw(m, sync, &mut memo);
            visit(m, row.get());
        }
    }

    /// Each module's Lake settings, as the meta layer reads a module's (`lean_meta::begin_module`): its options, its
    /// package, whether Lake precompiles it, and any `-D` defines extracted from `mod.weakLeanArgs ++ mod.leanArgs`
    /// (`Lake/Build/Module.lean:1107`); in the heartbeat report's synchronous pass ([`synchronous`]) the root package's
    /// with `Elab.async` false.
    pub fn settings(&self) -> std::collections::HashMap<String, Box<RawValue>> {
        self.settings_filtered(|_| true)
    }

    /// Like [`Plan::settings`], restricted to modules matching `keep` so builds with large
    /// already-built dependency sets skip JSON-encoding settings for modules they will never build.
    pub fn settings_for(&self, names: &rustc_hash::FxHashSet<&str>) -> std::collections::HashMap<String, Box<RawValue>> {
        self.settings_filtered(|m| names.contains(m.name.as_str()))
    }

    fn settings_filtered(&self, mut keep: impl FnMut(&Module) -> bool) -> std::collections::HashMap<String, Box<RawValue>> {
        let sync = synchronous_pass();
        let mut memo: rustc_hash::FxHashMap<SettingsMemoKey<'_>, Box<RawValue>> = Default::default();
        self.modules.iter().filter(|m| keep(m)).map(|m| {
            let row = self.module_settings_raw(m, sync, &mut memo).to_owned();
            (m.name.clone(), row)
        }).collect()
    }

    /// Effective language-server settings for a declared module (`setupEditedModule` + `Lake/CLI/Serve.lean:95`):
    /// `mod.serverOptions` (`leanOptions ++ moreServerOptions`) merged over `ws.root.moreGlobalServerArgs` `-D`s,
    /// without `mod.leanArgs` or `mod.weakLeanArgs`.
    pub fn server_settings(&self, module: &str) -> Option<Box<RawValue>> {
        let m = self.modules.iter().find(|m| m.name == module)?;
        let opts = m.server_options.as_deref().unwrap_or(&m.settings);
        let defines = extract_lean_arg_defines(&self.more_global_server_args, false);
        Some(settings_row_json(opts, m.package.as_deref(), m.precompile, defines))
    }

    /// Effective language-server settings for a workspace file outside declared libraries (`setupExternalModule` +
    /// `Lake/CLI/Serve.lean:95`): `ws.serverOptions` merged over `ws.root.moreGlobalServerArgs` `-D`s.
    pub fn external_server_settings(&self) -> Option<Box<RawValue>> {
        let defines = extract_lean_arg_defines(&self.more_global_server_args, false);
        let has_defines = !matches!(&defines, Ok(v) if v.is_empty());
        let has_opts = self.root_server_options.as_deref().is_some_and(|raw| raw.get() != "[]");
        if !has_defines && !has_opts {
            return None;
        }
        let empty = RawValue::from_string("[]".to_owned()).expect("empty JSON array");
        let opts = self.root_server_options.as_deref().unwrap_or(&empty);
        Some(settings_row_json(opts, None, false, defines))
    }

    /// Match stock `lake lean` (`Lake/Build/Module.lean:1733`, `prepareLeanCommand`) for the target module: pass
    /// `mod.leanArgs` without `mod.weakLeanArgs` (while keeping `weakLeanArgs` on imported dependencies).
    /// Returns `true` iff `weakLeanArgs` contained `-D` options (or a malformed `-D`), in which case `skip_stock_olean`
    /// is also set on the target module so it is elaborated cleanly rather than reusing a `weakLeanArgs` `.olean`.
    pub fn strip_target_weak_lean_args(&mut self, module: &str) -> bool {
        let Some(m) = self.modules.iter_mut().find(|m| m.name == module) else {
            return false;
        };
        if m.weak_lean_args.is_empty() {
            return false;
        }
        let had_defines = !matches!(extract_lean_arg_defines(&m.weak_lean_args, true), Ok(ref v) if v.is_empty());
        m.weak_lean_args.clear();
        if had_defines {
            m.skip_stock_olean = true;
        }
        self.source_hash = None;
        had_defines
    }
}

/// Extract `-D name=value` defines from a Lean CLI argv list (`moreLeanArgs`, `weakLeanArgs`, `moreGlobalServerArgs`)
/// following Lean 4.36's `getopt_long` flag arities (`Lean/Shell.lean`):
/// - Handles `-Dname=val`, `-D` + `name=val`, and clustered short options like `-qDname=val`.
/// - Skips required arguments of other Lean flags (`-R`, `-o`, `-j`, `--root`, etc.) so `-R -Dfoo=bar` is not misparsed.
/// - Stops scanning at `--`.
/// - Reports stock's `"invalid -D parameter, argument must contain '='"` on `-D` without `=` (and on a trailing `-D`
///   when `trailing_missing_eq` is true, as `compileLeanModule` / `prepareLeanCommand` follow `args` with `<leanFile>`;
///   or `"argument missing for option '-D'"` when `trailing_missing_eq` is false, as in `lake serve`).
pub fn extract_lean_arg_defines(args: &[String], trailing_missing_eq: bool) -> Result<Vec<(String, String)>, String> {
    const MISSING_EQ: &str = "invalid -D parameter, argument must contain '='";
    const MISSING_ARG: &str = "argument missing for option '-D'";
    fn takes_long_arg(flag: &str) -> bool {
        matches!(
            flag,
            "--root"
                | "--o"
                | "--i"
                | "--c"
                | "--bc"
                | "--trust"
                | "--memory"
                | "--timeout"
                | "--threads"
                | "--tstack"
                | "--plugin"
                | "--load-dynlib"
                | "--setup"
                | "--error"
                | "--debug"
                | "--incr-save"
                | "--incr-load"
                | "--incr-header-save"
        )
    }
    fn is_no_arg_short(c: char) -> bool {
        matches!(c, 'h' | 'v' | 'V' | 'g' | 'q' | 'd' | 'O' | 'N' | 'J' | 'a' | 'x' | 'L' | 'S' | 'W' | 'P' | 'e')
    }
    fn is_other_arg_short(c: char) -> bool {
        matches!(c, 'R' | 'o' | 'i' | 'c' | 'b' | 't' | 'M' | 'T' | 'j' | 's' | 'p' | 'l' | 'u' | 'E' | 'B' | 'Y' | 'Z' | 'H')
    }
    let mut out = Vec::new();
    let mut i = 0;
    while i < args.len() {
        let arg = args[i].as_str();
        if arg == "--" {
            break;
        }
        if let Some(rest) = arg.strip_prefix("--") {
            if !rest.contains('=') && takes_long_arg(arg) {
                i += 1;
            }
            i += 1;
            continue;
        }
        if let Some(shorts) = arg.strip_prefix('-')
            && !shorts.is_empty()
        {
            let mut chars = shorts.char_indices();
            while let Some((pos, c)) = chars.next() {
                if c == 'D' {
                    let tail = &shorts[pos + c.len_utf8()..];
                    let raw = if !tail.is_empty() {
                        tail
                    } else if i + 1 < args.len() {
                        i += 1;
                        args[i].as_str()
                    } else {
                        return Err(if trailing_missing_eq { MISSING_EQ } else { MISSING_ARG }.to_owned());
                    };
                    let Some((name, value)) = raw.split_once('=') else {
                        return Err(MISSING_EQ.to_owned());
                    };
                    out.push((name.to_owned(), value.to_owned()));
                    break;
                } else if is_other_arg_short(c) {
                    let tail = &shorts[pos + c.len_utf8()..];
                    if tail.is_empty() {
                        i += 1;
                    }
                    break;
                } else if !is_no_arg_short(c) {
                    break;
                }
            }
        }
        i += 1;
    }
    Ok(out)
}

fn settings_row_json(
    settings: &RawValue,
    package: Option<&str>,
    precompile: bool,
    defines: Result<Vec<(String, String)>, String>,
) -> Box<RawValue> {
    let row = match defines {
        Ok(defs) if defs.is_empty() => serde_json::json!({
            "settings": settings,
            "package": package,
            "precompile": precompile,
        }),
        Ok(defs) => serde_json::json!({
            "settings": settings,
            "package": package,
            "precompile": precompile,
            "cliDefines": defs,
        }),
        Err(err) => serde_json::json!({
            "settings": settings,
            "package": package,
            "precompile": precompile,
            "cliDefineError": err,
        }),
    };
    RawValue::from_string(row.to_string()).expect("a module's settings")
}

/// Normalize a `LakeOptions options` JSON row (used by `build::options::resolve`) by folding its `weakLeanArgs` and
/// `leanArgs` `-D` entries into `cliDefines` / `cliDefineError`, matching [`Plan::settings`].
pub(crate) fn apply_lake_args_to_options_row(row: &mut serde_json::Value) {
    let Some(obj) = row.as_object_mut() else { return };
    let weak: Vec<String> = obj
        .remove("weakLeanArgs")
        .and_then(|v| serde_json::from_value(v).ok())
        .unwrap_or_default();
    let lean: Vec<String> = obj
        .remove("leanArgs")
        .and_then(|v| serde_json::from_value(v).ok())
        .unwrap_or_default();
    if weak.is_empty() && lean.is_empty() {
        return;
    }
    let mut combined = Vec::with_capacity(weak.len() + lean.len());
    combined.extend(weak);
    combined.extend(lean);
    match extract_lean_arg_defines(&combined, true) {
        Ok(defs) if defs.is_empty() => {}
        Ok(defs) => {
            obj.insert("cliDefines".into(), serde_json::json!(defs));
        }
        Err(err) => {
            obj.insert("cliDefineError".into(), serde_json::json!(err));
        }
    }
}

/// Record raw CLI `-D name=value` overrides on a single requested module, keeping Lake's `module.settings`
/// unmodified so the elaborator's `options::prepare_import` performs stock Lean 4.36's two-phase validation
/// (`Lean/Shell.lean:264-276`), exact-key setup merge (`Lean/Elab/Frontend.lean:306`), and `reparseOptions`.
pub fn apply_cli_defines(module: &mut Module, defines: &[(String, String)]) {
    if defines.is_empty() {
        return;
    }
    module.cli_defines = defines.to_vec();
}

/// Configure a single requested module for raw `lean` / `lake env lean` semantics: clear Lake's `--setup`
/// options, precompile flag, and Lake-level warnings while preserving `module.package` for plan/layout
/// classification (`Plan::settings` emits `"package": null` and `"rawLean": true`), and apply only explicit
/// CLI `-D` overrides.
pub fn apply_raw_lean(module: &mut Module, defines: &[(String, String)]) {
    module.raw_lean = true;
    module.settings = RawValue::from_string("[]".to_owned()).expect("empty settings");
    module.precompile = false;
    module.warnings.clear();
    module.lean_args.clear();
    module.weak_lean_args.clear();
    module.server_options = None;
    module.skip_stock_olean = true;
    module.cli_defines = defines.to_vec();
}

/// Whether this build is the heartbeat report's synchronous pass (`LEAP_ELAB_SYNC`; ideas/heartbeats.md, G2).
pub(crate) fn synchronous_pass() -> bool {
    std::env::var_os("LEAP_ELAB_SYNC").is_some()
}

/// A root module's Lake settings `row` (none: no Lake settings) as the synchronous pass elaborates it: `Elab.async` false
/// unless Lake sets it, so that a command's proofs and linters run inside the command, as on stock's side of the report
/// (`bench/heartbeats/stock-heartbeats.lean`). Its module key changes with its settings; other modules' do not.
pub(crate) fn synchronous(row: Option<&RawValue>) -> Box<RawValue> {
    let mut row: serde_json::Value = row.map_or_else(
        || serde_json::json!({"settings": [], "package": null, "precompile": false}),
        |raw| serde_json::from_str(raw.get()).expect("a module's Lake settings"));
    let list = row.get_mut("settings").and_then(|s| s.as_array_mut()).expect("a module's Lake settings list");
    if !list.iter().any(|s| s.get("name").and_then(|n| n.as_str()) == Some("Elab.async")) {
        list.push(serde_json::json!({"name": "Elab.async", "value": false, "frontend": true}));
    }
    serde_json::value::to_raw_value(&row).expect("a module's Lake settings")
}

/// Source diagnostics include the token expected by the full parser.
pub fn parse_imports(input: &str) -> Result<(bool, Vec<Import>), (usize, String)> {
    lake_imports(input).map_err(|(pos, msg)| {
        let msg = if msg == HEADER_EOI { "unexpected end of input; expected identifier" } else { msg };
        (pos, msg.to_owned())
    })
}

/// A module's header as Lake's build reads it (`Lean.parseImports'`, `Lean.Elab.ParseImportsFast`): whether it is a
/// module of the module system, and its imports, Init's first unless it says `prelude`; or the error at a byte position.
pub(crate) fn lake_imports(input: &str) -> Result<(bool, Vec<Import>), (usize, &'static str)> {
    parse_header(input, |parts, import_all, is_exported, is_meta| {
        use crate::parse::chars::{is_id_first, is_id_rest};
        let mut module = String::new();
        for &part in parts {
            if !module.is_empty() { module.push('.'); }
            let mut chars = part.chars();
            if chars.next().is_some_and(is_id_first) && chars.all(is_id_rest) {
                module.push_str(part);
            } else {
                module.push('«');
                module.push_str(part);
                module.push('»');
            }
        }
        Import { module, import_all, is_exported, is_meta }
    }).map(|(is_module, imports, _)| (is_module, imports))
}

const HEADER_EOI: &str = "unexpected end of input";

/// Equal length preserves end-of-input decisions. Only the prefix through the last
/// lookahead can affect a successful parse. Stop at the first differing 64-byte block.
pub(crate) fn same_header_input(a: &[u8], b: &[u8], examined: usize) -> bool {
    if a.len() != b.len() { return false; }
    if a.as_ptr() == b.as_ptr() { return true; }
    let (a, b) = (&a[..examined], &b[..examined]);
    let mismatch = a.chunks(64).zip(b.chunks(64)).position(|(x, y)| x != y);
    let bytes = mismatch.map_or(a.len(), |i| (64 * (i + 1)).min(a.len()));
    crate::units::blocks(crate::units::Path::Compare, bytes);
    mismatch.is_none()
}

/// Keep name components separate until the consumer chooses its representation. In particular
/// an escaped component can contain dots that are not module separators.
pub(crate) fn parse_header<'a, I>(
    input: &'a str, import: impl FnMut(&[&'a str], bool, bool, bool) -> I,
) -> Result<(bool, Vec<I>, usize), (usize, &'static str)> {
    let mut s = HeaderState {
        input, import, pos: 0, examined: 0, imports: Vec::new(), prefix: "", parts: smallvec::SmallVec::new(),
        bad_modifier: false, error: None, is_module: false, is_meta: false, is_exported: false, import_all: false,
    };
    s.whitespace();
    if s.error.is_none() { s.header(); }
    let bytes = s.examined.max(s.pos.saturating_add(1)).min(input.len());
    crate::units::blocks(crate::units::Path::Scan, bytes);
    match s.error {
        Some(e) => Err((s.pos, e)),
        None => Ok((s.is_module, s.imports, bytes)),
    }
}

/// `ParseImports.State`.
struct HeaderState<'a, F, I> {
    import: F,
    input: &'a str,
    pos: usize,
    // A successful parse ends with a failed keyword test or a recovered error.
    // Include each keyword lookahead and whitespace read before an atomic rewind.
    examined: usize,
    imports: Vec<I>,
    // The preceding import's namespace (including the trailing dot) and its decoded components.
    prefix: &'a str,
    parts: smallvec::SmallVec<[&'a str; 8]>,
    bad_modifier: bool,
    error: Option<&'static str>,
    is_module: bool,
    // The current import's modifiers, which `module_ident` consumes.
    is_meta: bool,
    is_exported: bool,
    import_all: bool,
}

impl<'a, F: FnMut(&[&'a str], bool, bool, bool) -> I, I> HeaderState<'a, F, I> {
    /// The character at byte position `i` (Lean's `String.Pos.Raw.get`: `default`, `'A'`, at the end).
    fn at(&self, i: usize) -> char {
        self.input[i..].chars().next().unwrap_or('A')
    }

    fn next_pos(&self, i: usize) -> usize {
        i + self.input[i..].chars().next().map_or(1, char::len_utf8)
    }

    fn at_end(&self, i: usize) -> bool {
        i >= self.input.len()
    }

    fn fail(&mut self, msg: &'static str) {
        self.error = Some(msg);
    }

    fn whitespace(&mut self) {
        loop {
            let i = self.pos;
            if self.at_end(i) { return; }
            let c = self.at(i);
            if c == '\t' {
                return self.fail("tabs are not allowed; please configure your editor to expand them");
            } else if crate::parse::chars::is_whitespace(c) {
                self.pos = self.next_pos(i);
            } else if c == '-' {
                let j = self.next_pos(i);
                if self.at(j) != '-' { return; }
                self.pos = self.next_pos(j);
                while !self.at_end(self.pos) && self.at(self.pos) != '\n' { self.pos = self.next_pos(self.pos); }
            } else if c == '/' {
                let j = self.next_pos(i);
                if self.at(j) != '-' { return; }
                let k = self.next_pos(j);
                // `/--` and `/-!`, doc comments, are tokens.
                if matches!(self.at(k), '-' | '!') { return; }
                // `whitespace` consumes the character it inspected for a doc comment as well.
                self.pos = self.next_pos(k);
                self.finish_comment_block();
                if self.error.is_some() { return; }
            } else {
                return;
            }
        }
    }

    fn finish_comment_block(&mut self) {
        let mut nesting = 1;
        loop {
            let i = self.pos;
            if self.at_end(i) { return self.fail("unterminated comment"); }
            let c = self.at(i);
            let i = self.next_pos(i);
            if c == '-' || c == '/' {
                if self.at_end(i) { return self.fail("unterminated comment"); }
                let d = self.at(i);
                if c == '-' && d == '/' {
                    self.pos = self.next_pos(i);
                    nesting -= 1;
                    if nesting == 0 { return; }
                    continue;
                }
                if c == '/' && d == '-' {
                    self.pos = self.next_pos(i);
                    nesting += 1;
                    continue;
                }
            }
            self.pos = i;
        }
    }

    /// `keywordCore k`: whether `k` follows, then consumed with the whitespace after it.
    fn keyword(&mut self, k: &str) -> bool {
        self.examined = self.examined.max(self.pos + k.len());
        if !self.input[self.pos..].starts_with(k) { return false; }
        self.pos += k.len();
        self.whitespace();
        true
    }

    /// The character following a dot in `isIdCont`.
    fn starts_component(&self, i: usize) -> bool {
        if self.at_end(i) { return false; }
        let c = self.at(i);
        crate::parse::chars::is_id_first(c) || c == crate::parse::chars::ID_BEGIN_ESCAPE
    }

    /// `moduleIdent`: a module name, the import of it with the modifiers read, and the whitespace after it.
    fn module_ident(&mut self) {
        use crate::parse::chars::{ID_BEGIN_ESCAPE, ID_END_ESCAPE, is_id_first, is_id_rest};
        // A byte-identical namespace has the same components, even with escapes. The last dot
        // belongs to the name only if another identifier follows it.
        let start = self.pos;
        if !self.prefix.is_empty() && self.input[start..].starts_with(self.prefix)
            && self.starts_component(start + self.prefix.len())
        {
            self.pos += self.prefix.len();
        } else {
            self.parts.clear();
        }
        loop {
            let i = self.pos;
            if self.at_end(i) { return self.fail(HEADER_EOI); }
            let c = self.at(i);
            if c == ID_BEGIN_ESCAPE {
                let start = self.next_pos(i);
                let Some(len) = self.input[start..].find(ID_END_ESCAPE) else {
                    self.pos = self.input.len();
                    return self.fail("unterminated identifier escape");
                };
                self.parts.push(&self.input[start..start + len]);
                self.pos = self.next_pos(start + len);
            } else if is_id_first(c) {
                let mut j = i + c.len_utf8();
                while let Some(&b) = self.input.as_bytes().get(j) {
                    if b.is_ascii_alphanumeric() {
                        j += 1;
                    } else if matches!(b, b'.' | b' ' | b'\n') {
                        break;
                    } else {
                        let c = self.at(j);
                        if !is_id_rest(c) { break; }
                        j += c.len_utf8();
                    }
                }
                self.parts.push(&self.input[i..j]);
                self.pos = j;
            } else {
                return self.fail("expected identifier");
            }
            if self.input.as_bytes().get(self.pos) != Some(&b'.') || !self.starts_component(self.pos + 1) {
                self.prefix = &self.input[start..i];
                break;
            }
            self.pos += 1;
        }
        self.imports.push((self.import)(&self.parts, self.import_all, self.is_exported, self.is_meta));
        self.parts.pop();
        self.whitespace();
        (self.is_meta, self.import_all, self.is_exported) = (false, false, !self.is_module);
    }

    /// A modifier keyword `k`, which only a module's imports may have.
    fn modifier(&mut self, k: &str) -> bool {
        let present = self.keyword(k);
        if present && !self.is_module { self.bad_modifier = true; }
        present
    }

    /// `ParseImports.main`.
    fn header(&mut self) {
        self.is_module = self.keyword("module");
        self.is_exported = !self.is_module;
        if self.error.is_some() { return; }
        let prelude = self.keyword("prelude");
        if self.error.is_some() { return; }
        if !prelude {
            for meta in [false, true] {
                self.imports.push((self.import)(&["Init"], false, true, meta));
            }
        }
        // `manyImports (atomic (public? meta? "import") >> all? >> moduleIdent)`.
        loop {
            let start = self.pos;
            let public = self.modifier("public");
            if public { self.is_exported = true; }
            let meta = self.error.is_none() && self.modifier("meta");
            if meta { self.is_meta = true; }
            if self.error.is_none() && !self.keyword("import") {
                if self.error.is_none() { self.fail("`import` expected"); }
            }
            if self.error.is_some() {
                // `atomic`: the modifiers' and keyword's failure leaves the position where it was.
                self.examined = self.examined.max(self.pos + 1);
                self.pos = start;
            } else {
                if self.modifier("all") { self.import_all = true; }
                if self.error.is_none() { self.module_ident(); }
            }
            if self.error.is_some() {
                if self.pos == start { self.error = None; self.bad_modifier = false; }
                return;
            }
            if self.bad_modifier {
                self.examined = self.examined.max(self.pos + 1);
                self.pos = start;
                self.bad_modifier = false;
                return self.fail("cannot use 'public', 'meta', or 'all' without 'module'");
            }
        }
    }
}

/// Where Lake's build of module `name` of source `file` puts its `.olean`: `.lake/build/lib/lean/M.olean` in its
/// package, the directory holding its source's package root (the source's directory less the module's path), or none for
/// a source that is not at its module's path.
pub fn lake_olean(name: &str, file: &Path) -> Option<PathBuf> {
    let parts: Vec<String> = name.split('.').map(|p| p.trim_start_matches('«').trim_end_matches('»').to_owned()).collect();
    let relative: PathBuf = parts.iter().collect();
    let mut root = file.to_path_buf();
    root.set_extension("");
    for part in parts.iter().rev() {
        if root.file_name()? != part.as_str() { return None; }
        root.pop();
    }
    let olean = relative.with_extension("olean");
    // The package root: the source root, or the nearest directory above it with a Lake configuration.
    let package = root.ancestors().find(|d| d.join("lakefile.lean").is_file() || d.join("lakefile.toml").is_file())?;
    Some(package.join(".lake/build/lib/lean").join(olean))
}

/// Whether the trace beside module `name`'s `.olean` (`olean`), of source `file`, records its source as it is now: the
/// input naming the source has its Lake hash (`verified::lake_hash` of its text, its line endings Lake's). A trace
/// naming no source (one `lake exe cache get` fetched records its outputs and dependency hash alone) is left to Lake's
/// check.
pub fn source_traced(name: &str, file: &Path, olean: &Path) -> bool {
    let Ok(text) = std::fs::read_to_string(olean.with_extension("trace")) else { return false };
    let Ok(trace) = serde_json::from_str::<serde_json::Value>(&text) else { return false };
    let relative: PathBuf = name.split('.').map(|p| p.trim_start_matches('«').trim_end_matches('»')).collect::<PathBuf>().with_extension("lean");
    fn recorded<'a>(v: &'a serde_json::Value, relative: &Path) -> Option<&'a str> {
        let serde_json::Value::Array(items) = v else { return None };
        if let [serde_json::Value::String(input), serde_json::Value::String(hash)] = items.as_slice()
            && Path::new(input).ends_with(relative)
        {
            return Some(hash);
        }
        items.iter().find_map(|item| recorded(item, relative))
    }
    let Some(hash) = recorded(&trace["inputs"], &relative) else { return true };
    let Ok(source) = std::fs::read(file) else { return false };
    let source = String::from_utf8_lossy(&source).replace("\r\n", "\n");
    hash == format!("{:016x}", lean_rt::verified::lake_hash(source.as_bytes()))
}

/// Slim workspace metadata emitted by `LakeOptions meta` so the driver can scan all module headers in parallel in Rust.
#[derive(Deserialize, Serialize, Clone)]
#[serde(rename_all = "camelCase")]
pub struct WorkspaceMeta {
    pub root: Option<String>,
    pub root_base_name: String,
    pub targets: Vec<Target>,
    pub seed_modules: Vec<SeedModuleMeta>,
    pub root_modules: Vec<String>,
    pub libs: Vec<LibMeta>,
    #[serde(default)]
    pub exes: Vec<ExeMeta>,
    #[serde(default)]
    pub packages: Vec<PkgMeta>,
    pub env: Vec<(String, Option<String>)>,
    #[serde(default)]
    pub custom_targets: Vec<CustomTarget>,
    #[serde(default)]
    pub elab_only_targets: Vec<String>,
    #[serde(default)]
    pub root_lean_options: Option<Box<RawValue>>,
    #[serde(default)]
    pub root_lean_args: Vec<String>,
    #[serde(default)]
    pub more_global_server_args: Vec<String>,
    #[serde(default)]
    pub root_server_options: Option<Box<RawValue>>,
    #[serde(default)]
    pub pkg_configs: Vec<super::toml_workspace::ExtractedPkgConfig>,
    #[serde(default)]
    pub kept_checked: bool,
    #[serde(default)]
    pub kept_text: Option<String>,
}

/// Target-independent workspace metadata persisted in `.lake/leap/workspace-meta` so switching to a sibling
/// `.lean` file or another named target resolves targets and scans headers directly in Rust without re-running
/// `LakeOptions meta`.
#[derive(Deserialize, Serialize, Clone)]
#[serde(rename_all = "camelCase")]
pub struct WorkspaceCatalog {
    pub root: Option<String>,
    pub root_base_name: String,
    pub libs: Vec<LibMeta>,
    pub exes: Vec<ExeMeta>,
    pub packages: Vec<PkgMeta>,
    pub env: Vec<(String, Option<String>)>,
    #[serde(default)]
    pub root_lean_options: Option<Box<RawValue>>,
    #[serde(default)]
    pub root_lean_args: Vec<String>,
    #[serde(default)]
    pub more_global_server_args: Vec<String>,
    #[serde(default)]
    pub root_server_options: Option<Box<RawValue>>,
}

impl WorkspaceMeta {
    pub fn to_catalog(&self) -> WorkspaceCatalog {
        WorkspaceCatalog {
            root: self.root.clone(),
            root_base_name: self.root_base_name.clone(),
            libs: self.libs.clone(),
            exes: self.exes.clone(),
            packages: self.packages.clone(),
            env: self.env.clone(),
            root_lean_options: self.root_lean_options.clone(),
            root_lean_args: self.root_lean_args.clone(),
            more_global_server_args: self.more_global_server_args.clone(),
            root_server_options: self.root_server_options.clone(),
        }
    }
}

/// A workspace executable target in `Workspace.findTargetModule?` search order (packages forward, `leanExes` reversed).
#[derive(Deserialize, Serialize, Clone)]
#[serde(rename_all = "camelCase")]
pub struct ExeMeta {
    pub pkg_base_name: String,
    pub pkg_key_name: String,
    pub name: String,
    pub file: PathBuf,
    pub root_src_stem: PathBuf,
    pub root: SeedModuleMeta,
}

/// Package-level target metadata in `ws.packages` order.
#[derive(Deserialize, Serialize, Clone)]
#[serde(rename_all = "camelCase")]
pub struct PkgMeta {
    pub base_name: String,
    pub key_name: String,
    #[serde(default)]
    pub default_targets: Vec<String>,
    #[serde(default)]
    pub custom_targets: Vec<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub standalone: Option<StandaloneNativePkg>,
}

/// Metadata for a target or root module resolved directly by Lake (`resolveTargets` / `rootModules`), covering both
/// library modules and executable roots.
#[derive(Deserialize, Serialize, Clone)]
#[serde(rename_all = "camelCase")]
pub struct SeedModuleMeta {
    pub name: String,
    pub file: PathBuf,
    pub rel_file: String,
    pub pkg_id: Option<String>,
    pub pkg_base_name: String,
    pub pkg_key_name: String,
    pub pkg_pretty_name: String,
    pub lib_name: String,
    pub settings: Box<RawValue>,
    #[serde(default)]
    pub lean_args: Vec<String>,
    #[serde(default)]
    pub weak_lean_args: Vec<String>,
    #[serde(default)]
    pub server_options: Option<Box<RawValue>>,
    pub precompile: bool,
    pub allow_non_modules: bool,
    pub requires_module_system: bool,
    pub has_natives: bool,
}

/// A workspace library in `Workspace.findModule?` search order (packages forward, each package's `leanLibs` reversed).
#[derive(Deserialize, Serialize, Clone)]
#[serde(rename_all = "camelCase")]
pub struct LibMeta {
    pub pkg_id: Option<String>,
    pub pkg_base_name: String,
    pub pkg_key_name: String,
    pub pkg_pretty_name: String,
    pub pkg_dir: String,
    pub name: String,
    pub src_dir: PathBuf,
    pub roots: Vec<String>,
    pub globs: Vec<GlobMeta>,
    pub settings: Box<RawValue>,
    #[serde(default)]
    pub lean_args: Vec<String>,
    #[serde(default)]
    pub weak_lean_args: Vec<String>,
    #[serde(default)]
    pub server_options: Option<Box<RawValue>>,
    pub precompile: bool,
    pub allow_non_modules: bool,
    pub requires_module_system: bool,
    pub has_natives: bool,
    /// The library's default facets build its modules' elaboration artifacts alone (`elabArts`), without their IR.
    pub elab_only_default: bool,
}

/// A Lake library module glob (`Lake.Glob`).
#[derive(Deserialize, Serialize, Clone)]
pub struct GlobMeta {
    pub kind: String,
    pub name: String,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum GlobKind {
    One,
    Submodules,
    AndSubmodules,
}

struct ParsedLib<'a> {
    lib: &'a LibMeta,
    roots: Vec<Vec<&'a str>>,
    globs: Vec<(GlobKind, Vec<&'a str>)>,
    /// Precomputed `clean_lexical_path(cwd, &lib.src_dir)` and its trailing-slash byte prefix when `cwd` is given.
    clean_src_dir: Option<PathBuf>,
    clean_src_prefix: Vec<u8>,
}

/// Split a Lean `Name.toString` into raw component strings (respecting `«...»` escapes so dots inside guillemets stay
/// intact, and stripping outer guillemets as `Lean.modToFilePath` and `Name.isPrefixOf` use the raw string).
fn split_lean_name(s: &str) -> Vec<&str> {
    if s.is_empty() || s == "[anonymous]" {
        return Vec::new();
    }
    let mut parts = Vec::new();
    let bytes = s.as_bytes();
    let mut i = 0;
    while i < bytes.len() {
        if s[i..].starts_with('«') {
            let start = i + '«'.len_utf8();
            if let Some(rel_end) = s[start..].find('»') {
                parts.push(&s[start..start + rel_end]);
                i = start + rel_end + '»'.len_utf8();
                if i < bytes.len() && bytes[i] == b'.' {
                    i += 1;
                }
            } else {
                parts.push(&s[i..]);
                break;
            }
        } else {
            let start = i;
            while i < bytes.len() && bytes[i] != b'.' {
                i += 1;
            }
            parts.push(&s[start..i]);
            if i < bytes.len() && bytes[i] == b'.' {
                i += 1;
            }
        }
    }
    parts
}

fn name_is_prefix_of(prefix: &[&str], name: &[&str]) -> bool {
    prefix.len() <= name.len() && &name[..prefix.len()] == prefix
}

fn glob_matches(kind: GlobKind, glob_parts: &[&str], mod_parts: &[&str]) -> bool {
    match kind {
        GlobKind::One => glob_parts == mod_parts,
        GlobKind::Submodules => name_is_prefix_of(glob_parts, mod_parts) && glob_parts != mod_parts,
        GlobKind::AndSubmodules => name_is_prefix_of(glob_parts, mod_parts),
    }
}

impl<'a> ParsedLib<'a> {
    fn new(lib: &'a LibMeta) -> Self {
        let roots = lib.roots.iter().map(|r| split_lean_name(r)).collect();
        let globs = lib.globs.iter().filter_map(|g| {
            let kind = match g.kind.as_str() {
                "one" => GlobKind::One,
                "submodules" => GlobKind::Submodules,
                "andSubmodules" => GlobKind::AndSubmodules,
                _ => return None,
            };
            Some((kind, split_lean_name(&g.name)))
        }).collect();
        Self { lib, roots, globs, clean_src_dir: None, clean_src_prefix: Vec::new() }
    }

    fn new_in(lib: &'a LibMeta, cwd: &Path) -> Self {
        let mut parsed = Self::new(lib);
        let clean = clean_lexical_path(cwd, &lib.src_dir);
        let bytes = clean.as_os_str().as_encoded_bytes();
        let mut prefix = Vec::with_capacity(bytes.len() + 1);
        prefix.extend_from_slice(bytes);
        if !prefix.is_empty() && *prefix.last().unwrap() != b'/' {
            prefix.push(b'/');
        }
        parsed.clean_src_dir = Some(clean);
        parsed.clean_src_prefix = prefix;
        parsed
    }

    /// `Lake.LeanLibConfig.isBuildableModule`.
    fn is_buildable_module(&self, mod_parts: &[&str]) -> bool {
        self.globs.iter().any(|(k, gp)| glob_matches(*k, gp, mod_parts))
            || self.roots.iter().any(|rp| {
                name_is_prefix_of(rp, mod_parts)
                    && self.globs.iter().any(|(k, gp)| glob_matches(*k, gp, rp))
            })
    }
}

/// Whether raw path bytes are a clean absolute POSIX path (no `//`, `/./`, or trailing `/.`) so byte-prefix
/// matching against a `clean_lexical_path` directory with trailing `/` matches `Path::strip_prefix` exactly.
fn is_clean_absolute_bytes(b: &[u8]) -> bool {
    !b.is_empty()
        && b[0] == b'/'
        && !b.windows(2).any(|w| w == b"//")
        && !b.windows(3).any(|w| w == b"/./")
        && !b.ends_with(b"/.")
}

/// Mirror `Workspace.findModuleBySrc?` over `parsed_libs` (already ordered `packages` forward, `pkg.leanLibs.reverse`):
/// returns the first library index and module components whose `srcDir` + buildable-module rule owns `abs_file`.
fn find_ws_lib_by_src<'a>(abs_file: &'a Path, parsed_libs: &[ParsedLib<'_>], cwd: &Path) -> Option<(usize, Vec<String>)> {
    if abs_file.extension() != Some(std::ffi::OsStr::new("lean")) {
        return None;
    }
    let abs_bytes = abs_file.as_os_str().as_encoded_bytes();
    let abs_clean = is_clean_absolute_bytes(abs_bytes);
    for (li, parsed) in parsed_libs.iter().enumerate() {
        if abs_clean && !parsed.clean_src_prefix.is_empty() && parsed.clean_src_prefix[0] == b'/' {
            let Some(rel_bytes) = abs_bytes.strip_prefix(parsed.clean_src_prefix.as_slice()) else {
                continue;
            };
            let Some(rel_str) = std::str::from_utf8(rel_bytes).ok() else { continue };
            let Some(stem) = rel_str.strip_suffix(".lean") else { continue };
            let mut part_refs: smallvec::SmallVec<[&str; 8]> = smallvec::SmallVec::new();
            let mut ok = true;
            for seg in stem.split('/') {
                if seg.is_empty() || seg == "." || seg == ".." {
                    ok = false;
                    break;
                }
                part_refs.push(seg);
            }
            if !ok || part_refs.is_empty() {
                continue;
            }
            if parsed.is_buildable_module(&part_refs) {
                return Some((li, part_refs.into_iter().map(str::to_owned).collect()));
            }
            continue;
        }
        let owned_src_dir;
        let src_dir: &Path = match &parsed.clean_src_dir {
            Some(d) => d.as_path(),
            None => {
                owned_src_dir = clean_lexical_path(cwd, &parsed.lib.src_dir);
                owned_src_dir.as_path()
            }
        };
        let Ok(rel) = abs_file.strip_prefix(src_dir) else { continue };
        let rel_no_ext = rel.with_extension("");
        let mut parts: Vec<String> = Vec::new();
        let mut ok = true;
        for c in rel_no_ext.components() {
            match c {
                std::path::Component::Normal(os) => match os.to_str() {
                    Some(s) => parts.push(s.to_owned()),
                    None => {
                        ok = false;
                        break;
                    }
                },
                _ => {
                    ok = false;
                    break;
                }
            }
        }
        if !ok || parts.is_empty() {
            continue;
        }
        let part_refs: Vec<&str> = parts.iter().map(String::as_str).collect();
        if parsed.is_buildable_module(&part_refs) {
            return Some((li, parts));
        }
    }
    None
}

/// `Lean.modToFilePath src_dir mod_name "lean"`.
fn mod_to_file_path(src_dir: &Path, mod_parts: &[&str]) -> PathBuf {
    let mut path = src_dir.to_path_buf();
    for (i, part) in mod_parts.iter().enumerate() {
        if i + 1 == mod_parts.len() {
            path.push(format!("{part}.lean"));
        } else {
            path.push(part);
        }
    }
    path
}

/// `Lake.relPathFrom root path`.
fn rel_path_from(root: &str, path: &Path) -> String {
    let s = path.to_string_lossy();
    if let Some(rest) = s.strip_prefix(root) {
        rest.strip_prefix('/').unwrap_or(rest).to_owned()
    } else {
        s.into_owned()
    }
}

pub(crate) fn line_col(input: &str, pos: usize) -> (usize, usize) {
    // FileMap.toPosition measures past-EOF offsets from the end of the source.
    if pos > input.len() { return (1 + input.bytes().filter(|&b| b == b'\n').count(), pos - input.len()); }
    let mut line = 1;
    let mut last_nl = 0;
    for (i, b) in input.as_bytes()[..pos].iter().enumerate() {
        if *b == b'\n' {
            line += 1;
            last_nl = i + 1;
        }
    }
    let col = input[last_nl..pos].chars().count();
    (line, col)
}

/// Clean `.` components and anchor relative paths against `base` without resolving symlinks.
fn clean_lexical_path(base: &Path, path: &Path) -> PathBuf {
    let joined = if path.is_absolute() { path.to_path_buf() } else { base.join(path) };
    let mut out = PathBuf::new();
    for comp in joined.components() {
        if !matches!(comp, std::path::Component::CurDir) {
            out.push(comp.as_os_str());
        }
    }
    out
}

#[derive(Clone, Copy)]
enum ModRef {
    Seed(usize),
    Lib(usize),
}

enum Scanned {
    Ok {
        file: PathBuf,
        is_module: bool,
        imports: Vec<Import>,
    },
    Err(String),
}

/// Resolve a full [`Plan`] from `LakeOptions meta` output by scanning all reachable `.lean` headers in parallel,
/// matching `LakeOptions`'s DFS import order, cycle detection, `requiresModuleSystem` warnings, `kept` root-import
/// retention, and `natives` library grouping. Returns the plan and every source file path read (for `plan_cache`).
/// Source files and exact observations captured while resolving a [`Plan`] from workspace metadata.
pub struct ScannedHeaders {
    pub(crate) taken: i64,
    pub(crate) files: Vec<PathBuf>,
    pub(crate) captured: super::plan_cache::CapturedObs,
}

/// Read `kept_path` (`.lake/leap/dependencies.txt`) once and capture its exact read + stat observation.
fn read_kept_captured(kept_path: &Path) -> (Vec<String>, PathBuf, super::plan_cache::CapturedRead, super::plan_cache::Kind) {
    let kept_abs = std::path::absolute(kept_path).unwrap_or_else(|_| kept_path.to_path_buf());
    let s1 = super::plan_cache::stamp(kept_path);
    let bytes_res = std::fs::read(kept_path);
    let s2 = super::plan_cache::stamp(kept_path);
    let cap_stamp = if s1 == s2 { s1 } else { None };
    let (names, content, stat_kind) = match bytes_res {
        Ok(bytes) => {
            let hash = blake3::hash(&bytes).to_hex().to_string();
            let names = std::str::from_utf8(&bytes)
                .map(|text| text.lines().map(str::to_owned).collect())
                .unwrap_or_default();
            (names, super::plan_cache::Content::Hash(hash), super::plan_cache::Kind::File)
        }
        Err(_) => {
            let k = super::plan_cache::path_kind(kept_path);
            (Vec::new(), super::plan_cache::Content::Kind(k), k)
        }
    };
    (names, kept_abs, super::plan_cache::CapturedRead { stamp: cap_stamp, content }, stat_kind)
}

pub fn resolve_from_meta(meta: WorkspaceMeta, kept_path: &Path, cwd: &Path) -> Result<(Plan, ScannedHeaders), String> {
    resolve_from_meta_with_kept(meta, kept_path, cwd, None, super::plan_cache::CapturedObs::default())
}

fn resolve_from_meta_with_kept(
    meta: WorkspaceMeta,
    kept_path: &Path,
    cwd: &Path,
    pre_kept: Option<(i64, Vec<String>, PathBuf, super::plan_cache::CapturedRead, super::plan_cache::Kind)>,
    mut captured: super::plan_cache::CapturedObs,
) -> Result<(Plan, ScannedHeaders), String> {
    use rustc_hash::{FxHashMap, FxHashSet};

    let seed_idx: FxHashMap<&str, usize> = meta.seed_modules.iter().enumerate()
        .map(|(i, s)| (s.name.as_str(), i))
        .collect();
    let parsed_libs: Vec<ParsedLib<'_>> = meta.libs.iter().map(|lib| ParsedLib::new_in(lib, cwd)).collect();
    let mut ws_cache: FxHashMap<String, Option<usize>> = FxHashMap::default();
    let mut find_ws_lib = |name: &str| -> Option<usize> {
        if let Some(&cached) = ws_cache.get(name) {
            return cached;
        }
        let parts = split_lean_name(name);
        let found = parsed_libs.iter().position(|lib| lib.is_buildable_module(&parts));
        ws_cache.insert(name.to_owned(), found);
        found
    };

    let file_of = |name: &str, mref: ModRef| -> PathBuf {
        match mref {
            ModRef::Seed(i) => meta.seed_modules[i].file.clone(),
            ModRef::Lib(i) => {
                let parts = split_lean_name(name);
                mod_to_file_path(&meta.libs[i].src_dir, &parts)
            }
        }
    };

    let (scan_started, kept_names, kept_abs, kept_cap, kept_stat) = match pre_kept {
        Some(k) => k,
        None if meta.kept_checked => {
            let t = super::plan_cache::now();
            let abs = std::path::absolute(kept_path).unwrap_or_else(|_| kept_path.to_path_buf());
            let (names, content, st) = match &meta.kept_text {
                Some(text) => {
                    let hash = blake3::hash(text.as_bytes()).to_hex().to_string();
                    let names = text.lines().map(str::to_owned).collect();
                    (names, super::plan_cache::Content::Hash(hash), super::plan_cache::Kind::File)
                }
                None => (
                    Vec::new(),
                    super::plan_cache::Content::Kind(super::plan_cache::Kind::Missing),
                    super::plan_cache::Kind::Missing,
                ),
            };
            (t, names, abs, super::plan_cache::CapturedRead { stamp: None, content }, st)
        }
        None => {
            let t = super::plan_cache::now();
            let (names, abs, cap, st) = read_kept_captured(kept_path);
            (t, names, abs, cap, st)
        }
    };
    captured.read.insert(kept_abs.clone(), kept_cap.clone());
    captured.read.insert(kept_path.to_path_buf(), kept_cap);
    captured.stat.insert(kept_abs, kept_stat);
    captured.stat.insert(kept_path.to_path_buf(), kept_stat);

    // Wave-parallel BFS over target modules (and root modules when `kept` is non-empty) to read and parse
    // every reachable `.lean` header across cores, preserving Lake's lexical `mod.leanFile` paths (workspace
    // and package roots are already resolved by Lake; individual file/directory symlinks are not resolved).
    let mut discovered: FxHashSet<String> = FxHashSet::default();
    let mut frontier: Vec<(String, PathBuf)> = Vec::new();
    let mut read_files: Vec<PathBuf> = Vec::new();
    let enqueue = |name: String, file: PathBuf, discovered: &mut FxHashSet<String>, frontier: &mut Vec<(String, PathBuf)>| {
        if discovered.insert(name.clone()) {
            frontier.push((name, file));
        }
    };

    for t in &meta.targets {
        for name in &t.modules {
            let mref = seed_idx.get(name.as_str()).map(|&i| ModRef::Seed(i))
                .or_else(|| find_ws_lib(name).map(ModRef::Lib));
            if let Some(mref) = mref {
                let file = file_of(name, mref);
                enqueue(name.clone(), file, &mut discovered, &mut frontier);
            }
        }
    }
    if !kept_names.is_empty() {
        for name in &meta.root_modules {
            let mref = seed_idx.get(name.as_str()).map(|&i| ModRef::Seed(i))
                .or_else(|| find_ws_lib(name).map(ModRef::Lib));
            if let Some(mref) = mref {
                let file = file_of(name, mref);
                enqueue(name.clone(), file, &mut discovered, &mut frontier);
            }
        }
    }

    let mut scanned: FxHashMap<String, Scanned> = FxHashMap::default();
    while !frontier.is_empty() {
        let batch = std::mem::take(&mut frontier);
        for (_, file) in &batch {
            read_files.push(clean_lexical_path(cwd, file));
        }
        let results: Vec<(String, PathBuf, super::plan_cache::CapturedRead, Scanned)> = super::par::map(&batch, |(name, file)| {
            let abs = clean_lexical_path(cwd, file);
            let s1 = super::plan_cache::stamp(&abs);
            let bytes_res = std::fs::read(&abs);
            let s2 = super::plan_cache::stamp(&abs);
            let cap_stamp = if s1 == s2 { s1 } else { None };
            let (content, res) = match bytes_res {
                Err(e) => (
                    super::plan_cache::Content::Kind(super::plan_cache::path_kind(&abs)),
                    Scanned::Err(format!("{}: {e}", file.display())),
                ),
                Ok(bytes) => {
                    let parsed = std::str::from_utf8(&bytes).map(lake_imports);
                    let content = super::plan_cache::Content::Header(format!("{parsed:?}"));
                    let scanned = match parsed {
                        Err(e) => Scanned::Err(format!("{}: {e}", file.display())),
                        Ok(Err((pos, msg))) => {
                            let text = std::str::from_utf8(&bytes).expect("valid utf8");
                            let (line, col) = line_col(text, pos);
                            Scanned::Err(format!("{}:{line}:{col}: {msg}", file.display()))
                        }
                        Ok(Ok((is_module, imports))) => Scanned::Ok { file: abs.clone(), is_module, imports },
                    };
                    (content, scanned)
                }
            };
            (name.clone(), abs, super::plan_cache::CapturedRead { stamp: cap_stamp, content }, res)
        });
        for (name, abs, cap, res) in results {
            captured.read.insert(abs, cap);
            if let Scanned::Ok { ref imports, .. } = res {
                for imp in imports {
                    if !discovered.contains(&imp.module)
                        && let Some(lib_i) = find_ws_lib(&imp.module)
                    {
                        let file = file_of(&imp.module, ModRef::Lib(lib_i));
                        enqueue(imp.module.clone(), file, &mut discovered, &mut frontier);
                    }
                }
            }
            scanned.insert(name, res);
        }
    }
    if !read_files.is_empty() {
        let refs: Vec<&PathBuf> = read_files.iter().collect();
        let reals = super::plan_cache::canonicalize_paths(&refs);
        for (abs, real) in read_files.iter().zip(reals) {
            captured.real.entry(abs.clone()).or_insert(real);
        }
    }

    // `rootImports`: external modules transitively imported by any root module (ignoring header errors).
    let mut imported: FxHashSet<String> = FxHashSet::default();
    if !kept_names.is_empty() {
        let mut seen: FxHashSet<String> = FxHashSet::default();
        let mut stack: Vec<(String, bool)> = meta.root_modules.iter().rev().map(|m| (m.clone(), true)).collect();
        while let Some((name, is_seed)) = stack.pop() {
            if !seen.insert(name.clone()) {
                continue;
            }
            let pkg_base = if is_seed && let Some(&si) = seed_idx.get(name.as_str()) {
                meta.seed_modules[si].pkg_base_name.as_str()
            } else if let Some(li) = find_ws_lib(&name) {
                meta.libs[li].pkg_base_name.as_str()
            } else {
                continue;
            };
            if pkg_base != meta.root_base_name {
                imported.insert(name.clone());
            }
            if let Some(Scanned::Ok { imports, .. }) = scanned.get(&name) {
                for imp in imports {
                    if !seen.contains(&imp.module) && find_ws_lib(&imp.module).is_some() {
                        stack.push((imp.module.clone(), false));
                    }
                }
            }
        }
    }

    // Deterministic DFS matching `LakeOptions.visit`: post-order emit, cycle check, Lake warnings.
    let mut done: FxHashSet<String> = FxHashSet::default();
    let mut rows: Vec<Module> = Vec::new();
    let mut row_natives: Vec<Option<(String, String)>> = Vec::new();

    #[allow(clippy::too_many_arguments)]
    fn visit(
        name: &str,
        is_seed: bool,
        meta: &WorkspaceMeta,
        parsed_libs: &[ParsedLib<'_>],
        cwd: &Path,
        seed_idx: &FxHashMap<&str, usize>,
        find_ws_lib: &mut dyn FnMut(&str) -> Option<usize>,
        scanned: &FxHashMap<String, Scanned>,
        visiting: &mut FxHashSet<String>,
        done: &mut FxHashSet<String>,
        rows: &mut Vec<Module>,
        row_natives: &mut Vec<Option<(String, String)>>,
    ) -> Result<(), String> {
        if done.contains(name) {
            return Ok(());
        }
        if visiting.contains(name) {
            return Err(format!("import cycle at {name}"));
        }
        let mref = if is_seed {
            seed_idx.get(name).map(|&i| ModRef::Seed(i))
                .or_else(|| find_ws_lib(name).map(ModRef::Lib))
        } else {
            find_ws_lib(name).map(ModRef::Lib)
        }.ok_or_else(|| format!("unknown module {name}"))?;

        let (file, is_module, imports) = match scanned.get(name) {
            Some(Scanned::Ok { file, is_module, imports }) => (file.clone(), *is_module, imports.clone()),
            Some(Scanned::Err(e)) => return Err(e.clone()),
            None => return Err(format!("missing header scan for {name}")),
        };

        let (pkg_id, pkg_key_name, rel_file, settings, lean_args, weak_lean_args, server_options, precompile, allow_non_modules) = match mref {
            ModRef::Seed(i) => {
                let s = &meta.seed_modules[i];
                let server_options = s.server_options.as_ref().filter(|so| so.get() != s.settings.get()).cloned();
                (
                    s.pkg_id.clone(),
                    s.pkg_key_name.as_str(),
                    s.rel_file.clone(),
                    s.settings.clone(),
                    s.lean_args.clone(),
                    s.weak_lean_args.clone(),
                    server_options,
                    s.precompile,
                    s.allow_non_modules,
                )
            }
            ModRef::Lib(i) => {
                let lib = &meta.libs[i];
                let parts = split_lean_name(name);
                let lean_file = mod_to_file_path(&lib.src_dir, &parts);
                let rel_file = rel_path_from(&lib.pkg_dir, &lean_file);
                let server_options = lib.server_options.as_ref().filter(|so| so.get() != lib.settings.get()).cloned();
                (
                    lib.pkg_id.clone(),
                    lib.pkg_key_name.as_str(),
                    rel_file,
                    lib.settings.clone(),
                    lib.lean_args.clone(),
                    lib.weak_lean_args.clone(),
                    server_options,
                    lib.precompile,
                    lib.allow_non_modules,
                )
            }
        };

        let by_src_owner = if let Some((owner_li, owner_parts)) = find_ws_lib_by_src(&file, parsed_libs, cwd) {
            let name_parts = split_lean_name(name);
            let owner_refs: Vec<&str> = owner_parts.iter().map(String::as_str).collect();
            if owner_refs == name_parts && find_ws_lib(name) == Some(owner_li) {
                match mref {
                    ModRef::Lib(li) => li == owner_li,
                    ModRef::Seed(si) => {
                        let s = &meta.seed_modules[si];
                        let lib = &meta.libs[owner_li];
                        s.pkg_base_name == lib.pkg_base_name
                            && s.lib_name == lib.name
                            && s.settings.get() == lib.settings.get()
                            && s.lean_args == lib.lean_args
                            && s.weak_lean_args == lib.weak_lean_args
                            && s.precompile == lib.precompile
                            && s.allow_non_modules == lib.allow_non_modules
                            && s.has_natives == lib.has_natives
                            && s.server_options.as_ref().map(|v| v.get())
                                == lib.server_options.as_ref().map(|v| v.get())
                    }
                }
            } else {
                false
            }
        } else {
            false
        };

        visiting.insert(name.to_owned());
        let mut warnings = Vec::new();
        for imp in &imports {
            if let Some(dep_li) = find_ws_lib(&imp.module) {
                let dep_lib = &meta.libs[dep_li];
                if !is_module && !allow_non_modules && dep_lib.requires_module_system {
                    let msg = if pkg_key_name == dep_lib.pkg_key_name {
                        format!("warning: {rel_file}: missing `module` header as required by the `requiresModuleSystem` option")
                    } else {
                        format!(
                            "warning: {rel_file}: imports `{}` from package `{}`, which is designed for use with the module system; consider adding `module` to the start of this file",
                            imp.module, dep_lib.pkg_pretty_name
                        )
                    };
                    warnings.push(msg);
                }
                visit(&imp.module, false, meta, parsed_libs, cwd, seed_idx, find_ws_lib, scanned, visiting, done, rows, row_natives)?;
            }
        }
        visiting.remove(name);
        done.insert(name.to_owned());
        let native_owner = match mref {
            ModRef::Seed(i) => {
                let s = &meta.seed_modules[i];
                if let Some(lib) = meta.libs.iter().find(|l| l.pkg_base_name == s.pkg_base_name && l.name == s.lib_name) {
                    lib.has_natives.then(|| (lib.pkg_base_name.clone(), lib.name.clone()))
                } else {
                    find_ws_lib(name).and_then(|li| {
                        let lib = &meta.libs[li];
                        lib.has_natives.then(|| (lib.pkg_base_name.clone(), lib.name.clone()))
                    })
                }
            }
            ModRef::Lib(i) => {
                let lib = &meta.libs[i];
                lib.has_natives.then(|| (lib.pkg_base_name.clone(), lib.name.clone()))
            }
        };
        row_natives.push(native_owner);
        rows.push(Module {
            name: name.to_owned(),
            file,
            package: pkg_id,
            module: is_module,
            imports,
            settings,
            precompile,
            warnings,
            olean: None,
            lean_args,
            weak_lean_args,
            server_options,
            skip_stock_olean: false,
            cli_defines: Vec::new(),
            raw_lean: false,
            by_src_owner,
        });
        Ok(())
    }

    let mut visiting: FxHashSet<String> = FxHashSet::default();
    for t in &meta.targets {
        for name in &t.modules {
            visit(name, true, &meta, &parsed_libs, cwd, &seed_idx, &mut find_ws_lib, &scanned, &mut visiting, &mut done, &mut rows, &mut row_natives)?;
        }
    }
    for name in &kept_names {
        let Some(li) = find_ws_lib(name) else { continue };
        if meta.libs[li].pkg_base_name == meta.root_base_name || !imported.contains(name) {
            continue;
        }
        let prev_len = rows.len();
        visiting.clear();
        if visit(name, false, &meta, &parsed_libs, cwd, &seed_idx, &mut find_ws_lib, &scanned, &mut visiting, &mut done, &mut rows, &mut row_natives).is_err() {
            for dropped in rows.drain(prev_len..) {
                done.remove(&dropped.name);
            }
            row_natives.drain(prev_len..);
        }
    }

    // Group planned modules whose library has native inputs (`hasNatives`).
    let standalone_by_pkg: FxHashMap<&str, StandaloneNativePkg> = meta
        .packages
        .iter()
        .filter_map(|p| p.standalone.as_ref().map(|s| (p.base_name.as_str(), s.clone())))
        .collect();
    let mut natives: Vec<Natives> = Vec::new();
    for (row, owner) in rows.iter().zip(row_natives.into_iter()) {
        let Some((package, library)) = owner else { continue };
        if let Some(entry) = natives.iter_mut().find(|n| n.package == package && n.library == library) {
            entry.modules.push(row.name.clone());
        } else {
            let standalone = standalone_by_pkg.get(package.as_str()).cloned();
            natives.push(Natives {
                package,
                library,
                modules: vec![row.name.clone()],
                standalone,
            });
        }
    }

    let plan = Plan {
        root: meta.root,
        targets: meta.targets,
        modules: rows,
        env: meta.env,
        natives,
        leap_only: false,
        olean_only: false,
        custom_targets: meta.custom_targets,
        elab_only_targets: meta.elab_only_targets,
        native_files: None,
        root_lean_options: meta.root_lean_options.filter(|o| o.get() != "[]"),
        root_lean_args: meta.root_lean_args,
        more_global_server_args: meta.more_global_server_args,
        root_server_options: meta.root_server_options.filter(|so| so.get() != "[]"),
        source_hash: None,
    };
    Ok((plan, ScannedHeaders { taken: scan_started, files: read_files, captured }))
}

/// Outcome of resolving CLI targets directly from a cached [`WorkspaceCatalog`].
pub enum CatalogResolve {
    Resolved {
        plan: Plan,
        plan_bytes: Vec<u8>,
        scanned: ScannedHeaders,
        listed_dirs: Vec<PathBuf>,
        checked_paths: Vec<PathBuf>,
        real_paths: Vec<PathBuf>,
    },
    UnknownTarget,
    Failed(String),
    Fallback,
}

/// Whether `s` is a plain ASCII Lean identifier component that `Lean.Name.toString` never wraps in `«...»`.
fn is_plain_ident(s: &str) -> bool {
    let mut chars = s.chars();
    let Some(first) = chars.next() else { return false };
    (first.is_ascii_alphabetic() || first == '_')
        && chars.all(|c| c.is_ascii_alphanumeric() || c == '_' || c == '\'')
}

/// Whether `s` is a plain dot-separated Lean module name (`A.B.C`) requiring no guillemet escaping.
fn is_plain_name(s: &str) -> bool {
    !s.is_empty() && s.split('.').all(is_plain_ident)
}

/// Join `path` onto `base` matching `Lake.joinRelative` without collapsing `.`, `..`, `//`, or trailing `/`.
/// Returns `None` if `base` or `path` contains `.` (other than `path == "."`), `..`, `//`, or a trailing `/`
/// so the caller falls back to `LakeOptions`, preserving exact Linux / `LakeOptions.resolveFileModule?` parity.
fn join_clean_path(base: &Path, path: &Path) -> Option<PathBuf> {
    let is_clean = |s: &str| {
        !s.is_empty()
            && !s.contains("//")
            && (s == "/" || !s.ends_with('/'))
            && !s.split('/').any(|seg| seg == "." || seg == "..")
    };
    let p = path.to_str()?;
    if path.is_absolute() {
        return is_clean(p).then(|| PathBuf::from(p));
    }
    let b = base.to_str()?;
    if !is_clean(b) {
        return None;
    }
    if p == "." {
        return Some(PathBuf::from(b));
    }
    if !is_clean(p) {
        return None;
    }
    if b == "/" {
        Some(PathBuf::from(format!("/{p}")))
    } else {
        Some(PathBuf::from(format!("{b}/{p}")))
    }
}

/// Walk `dir` matching `Lean.forEachModuleInDir`, appending discovered module names prefixed by `prefix` into `out`
/// and recording every directory listed in `listed_dirs` and every child stat in `checked_paths`.
/// Returns `Ok(true)` on success, `Ok(false)` if any filename component needs full Lean name escaping (caller should
/// fall back to `LakeOptions`), or `Err(())` if `dir` could not be read.
fn kind_of_metadata(m: &std::io::Result<std::fs::Metadata>) -> super::plan_cache::Kind {
    match m {
        Ok(m) if m.file_type().is_symlink() => super::plan_cache::Kind::Symlink,
        Ok(m) if m.is_file() => super::plan_cache::Kind::File,
        Ok(m) if m.is_dir() => super::plan_cache::Kind::Dir,
        Ok(_) => super::plan_cache::Kind::Other,
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => super::plan_cache::Kind::Missing,
        Err(_) => super::plan_cache::Kind::Other,
    }
}

fn walk_modules_in_dir(
    dir: &Path,
    prefix: &str,
    out: &mut Vec<String>,
    listed_dirs: &mut Vec<PathBuf>,
    captured: &mut super::plan_cache::CapturedObs,
    checked_paths: &mut Vec<PathBuf>,
) -> Result<bool, ()> {
    let rd = std::fs::read_dir(dir).map_err(|_| ())?;
    listed_dirs.push(dir.to_path_buf());
    let mut raw_names: Vec<std::ffi::OsString> = Vec::new();
    let mut entries: Vec<(String, PathBuf)> = Vec::new();
    for entry in rd {
        let entry = entry.map_err(|_| ())?;
        let raw = entry.file_name();
        let Some(name) = raw.to_str().map(str::to_owned) else { return Ok(false) };
        raw_names.push(raw);
        entries.push((name, entry.path()));
    }
    captured
        .listed
        .entry(dir.to_path_buf())
        .or_insert_with(|| Some(super::plan_cache::hash_dir_entries(&mut raw_names)));
    entries.sort_by(|a, b| a.0.cmp(&b.0));
    for (name, path) in entries {
        checked_paths.push(path.clone());
        let meta_res = std::fs::metadata(&path);
        let lmeta_res = std::fs::symlink_metadata(&path);
        captured.stat.entry(path.clone()).or_insert_with(|| kind_of_metadata(&meta_res));
        captured.lstat.entry(path.clone()).or_insert_with(|| kind_of_metadata(&lmeta_res));
        let Ok(meta) = meta_res else { continue };
        if meta.is_dir() {
            if !is_plain_ident(&name) {
                return Ok(false);
            }
            let next_prefix = if prefix.is_empty() { name } else { format!("{prefix}.{name}") };
            if !walk_modules_in_dir(&path, &next_prefix, out, listed_dirs, captured, checked_paths)? {
                return Ok(false);
            }
        } else if let Some(stem) = name.strip_suffix(".lean") {
            if !is_plain_ident(stem) {
                return Ok(false);
            }
            let full = if prefix.is_empty() { stem.to_owned() } else { format!("{prefix}.{stem}") };
            out.push(full);
        }
    }
    Ok(true)
}

/// Expand `lib.globs` matching `Lake.LeanLib.getModuleArray`. When `ignore_missing_dir` is true (as in
/// `LakeOptions.rootModules`), unreadable glob directories are skipped (after recording their stat in `checked_paths`);
/// otherwise they trigger `None` so the caller falls back to `LakeOptions`.
fn collect_lib_modules(
    lib: &LibMeta,
    cwd: &Path,
    ignore_missing_dir: bool,
    listed_dirs: &mut Vec<PathBuf>,
    captured: &mut super::plan_cache::CapturedObs,
    checked_paths: &mut Vec<PathBuf>,
) -> Option<Vec<String>> {
    let src_dir = join_clean_path(cwd, &lib.src_dir)?;
    let mut mods = Vec::new();
    for g in &lib.globs {
        match g.kind.as_str() {
            "one" => mods.push(g.name.clone()),
            "submodules" | "andSubmodules" => {
                if g.kind == "andSubmodules" {
                    mods.push(g.name.clone());
                }
                let parts = split_lean_name(&g.name);
                let mut dir = src_dir.clone();
                for part in &parts {
                    dir.push(part);
                }
                checked_paths.push(dir.clone());
                captured.stat.entry(dir.clone()).or_insert_with(|| kind_of_metadata(&std::fs::metadata(&dir)));
                captured.lstat.entry(dir.clone()).or_insert_with(|| kind_of_metadata(&std::fs::symlink_metadata(&dir)));
                match walk_modules_in_dir(&dir, &g.name, &mut mods, listed_dirs, captured, checked_paths) {
                    Ok(true) => {}
                    Ok(false) => return None,
                    Err(()) if ignore_missing_dir => {
                        listed_dirs.push(dir.clone());
                        captured.listed.entry(dir).or_insert(None);
                    }
                    Err(()) => return None,
                }
            }
            _ => return None,
        }
    }
    Some(mods)
}

/// Synthesize the exact `SeedModuleMeta` for `mod_name` belonging to library `lib`, matching `LakeOptions.seedModJ`.
/// The modules of the targets at `elab_only` (which build no IR) that no other target builds IR for.
fn elab_only_modules(targets: &[Target], elab_only: &[usize]) -> Vec<String> {
    let ir: rustc_hash::FxHashSet<&str> = targets
        .iter()
        .enumerate()
        .filter(|(i, _)| !elab_only.contains(i))
        .flat_map(|(_, t)| t.modules.iter().map(String::as_str))
        .collect();
    elab_only.iter().flat_map(|&i| &targets[i].modules).filter(|m| !ir.contains(m.as_str())).cloned().collect()
}

fn seed_from_lib(lib: &LibMeta, mod_name: &str) -> SeedModuleMeta {
    let parts = split_lean_name(mod_name);
    let file = mod_to_file_path(&lib.src_dir, &parts);
    let rel_file = rel_path_from(&lib.pkg_dir, &file);
    SeedModuleMeta {
        name: mod_name.to_owned(),
        file,
        rel_file,
        pkg_id: lib.pkg_id.clone(),
        pkg_base_name: lib.pkg_base_name.clone(),
        pkg_key_name: lib.pkg_key_name.clone(),
        pkg_pretty_name: lib.pkg_pretty_name.clone(),
        lib_name: lib.name.clone(),
        settings: lib.settings.clone(),
        lean_args: lib.lean_args.clone(),
        weak_lean_args: lib.weak_lean_args.clone(),
        server_options: lib.server_options.clone(),
        precompile: lib.precompile,
        allow_non_modules: lib.allow_non_modules,
        requires_module_system: lib.requires_module_system,
        has_natives: lib.has_natives,
    }
}

/// Match `Lake.Workspace.findModuleBySrc?` against `catalog`, returning `(mod_name, exact_seed)` for the matched
/// library or executable. Returns `Some(None)` if `path` is definitely outside every library/exe, `Some(Some(...))`
/// on a clean match, or `None` if an unusual component requires falling back to `LakeOptions`.
fn find_module_by_src<'a>(
    catalog: &'a WorkspaceCatalog,
    parsed_libs: &[ParsedLib<'a>],
    path: &Path,
    cwd: &Path,
) -> Option<Option<(String, SeedModuleMeta)>> {
    let path_clean = join_clean_path(cwd, path)?;
    let path_stem = path_clean.with_extension("");
    for pkg in &catalog.packages {
        // `Package.findModuleBySrc?`: `leanLibs.findSomeRev?` (already stored reversed in `catalog.libs`) then `leanExes.findSomeRev?`.
        for plib in parsed_libs.iter().filter(|l| l.lib.pkg_base_name == pkg.base_name) {
            let src_dir = join_clean_path(cwd, &plib.lib.src_dir)?;
            if let Ok(rel) = path_clean.strip_prefix(&src_dir) {
                let Some(rel_str) = rel.to_str() else { return None };
                let Some(without_ext) = rel_str.strip_suffix(".lean") else { continue };
                let parts: Vec<&str> = without_ext.split('/').filter(|s| !s.is_empty()).collect();
                if parts.is_empty() {
                    continue;
                }
                if !parts.iter().all(|c| is_plain_ident(c)) {
                    return None;
                }
                if plib.is_buildable_module(&parts) {
                    let mod_name = parts.join(".");
                    let seed = seed_from_lib(plib.lib, &mod_name);
                    return Some(Some((mod_name, seed)));
                }
            }
        }
        for exe in catalog.exes.iter().filter(|e| e.pkg_base_name == pkg.base_name) {
            let exe_stem = join_clean_path(cwd, &exe.root_src_stem)?;
            if path_stem == exe_stem {
                return Some(Some((exe.root.name.clone(), exe.root.clone())));
            }
        }
    }
    Some(None)
}

/// Resolve `LakeOptions.options` rows directly from `catalog` for `modules`, returning `None` if any
/// module is not found in `catalog` (so callers fall back to `LakeOptions`).
pub(crate) fn lake_options_from_catalog(
    catalog: &WorkspaceCatalog,
    modules: &[&str],
) -> Option<serde_json::Map<String, serde_json::Value>> {
    let parsed_libs: Vec<ParsedLib<'_>> = catalog.libs.iter().map(ParsedLib::new).collect();
    let mut rows = serde_json::Map::with_capacity(modules.len());
    for &mod_name in modules {
        let (_, seed) = find_target_module(catalog, &parsed_libs, mod_name)?;
        let settings: serde_json::Value = serde_json::from_str(seed.settings.get()).ok()?;
        let mut obj = serde_json::Map::new();
        obj.insert(String::from("settings"), settings);
        obj.insert(
            String::from("package"),
            match seed.pkg_id {
                Some(id) => serde_json::Value::String(id),
                None => serde_json::Value::Null,
            },
        );
        obj.insert(String::from("precompile"), serde_json::Value::Bool(seed.precompile));
        if !seed.lean_args.is_empty() {
            obj.insert(
                String::from("leanArgs"),
                serde_json::Value::Array(seed.lean_args.into_iter().map(serde_json::Value::String).collect()),
            );
        }
        if !seed.weak_lean_args.is_empty() {
            obj.insert(
                String::from("weakLeanArgs"),
                serde_json::Value::Array(seed.weak_lean_args.into_iter().map(serde_json::Value::String).collect()),
            );
        }
        rows.insert(mod_name.to_owned(), serde_json::Value::Object(obj));
    }
    Some(rows)
}

/// Match `Lake.Workspace.findTargetModule?` against `catalog`: per package in order, `leanExes` reversed then `leanLibs` reversed.
fn find_target_module<'a>(
    catalog: &'a WorkspaceCatalog,
    parsed_libs: &[ParsedLib<'a>],
    mod_name: &str,
) -> Option<(String, SeedModuleMeta)> {
    let parts = split_lean_name(mod_name);
    for pkg in &catalog.packages {
        if let Some(exe) = catalog.exes.iter().find(|e| e.pkg_base_name == pkg.base_name && e.root.name == mod_name) {
            return Some((exe.root.name.clone(), exe.root.clone()));
        }
        if let Some(plib) = parsed_libs.iter().find(|l| l.lib.pkg_base_name == pkg.base_name && l.is_buildable_module(&parts)) {
            return Some((mod_name.to_owned(), seed_from_lib(plib.lib, mod_name)));
        }
    }
    None
}

/// Resolve `targets` directly from a validated [`WorkspaceCatalog`] in pure Rust, returning `Fallback` for any
/// target syntax (facets `:`, `@pkg`, `pkg/target`, custom targets, non-ASCII escaped names, unknown bare names)
/// that should be handled authoritatively by `LakeOptions meta`.
pub fn resolve_targets_from_catalog(
    catalog: &WorkspaceCatalog,
    targets: &[String],
    kept_path: &Path,
    cwd: &Path,
) -> CatalogResolve {
    if catalog.packages.is_empty() {
        return CatalogResolve::Fallback;
    }
    let parsed_libs: Vec<ParsedLib<'_>> = catalog.libs.iter().map(ParsedLib::new).collect();
    let mut resolved_targets: Vec<Target> = Vec::new();
    // The library targets whose default facets build no IR (`elabArts` alone).
    let mut elab_only_libs: Vec<usize> = Vec::new();
    let mut seed_modules: Vec<SeedModuleMeta> = Vec::new();
    let mut seen_seeds: rustc_hash::FxHashSet<String> = rustc_hash::FxHashSet::default();
    let resolve_started = super::plan_cache::now();
    let (kept_names, kept_abs, kept_cap, kept_stat) = read_kept_captured(kept_path);
    let mut listed_dirs: Vec<PathBuf> = Vec::new();
    let mut captured = super::plan_cache::CapturedObs::default();
    let mut checked_paths: Vec<PathBuf> = Vec::new();
    let mut real_paths: Vec<PathBuf> = Vec::new();
    let push_seed = |seed: &SeedModuleMeta, seed_modules: &mut Vec<SeedModuleMeta>, seen_seeds: &mut rustc_hash::FxHashSet<String>| {
        if seen_seeds.insert(seed.name.clone()) {
            seed_modules.push(seed.clone());
        }
    };

    let is_no_targets = targets.len() == 1 && targets[0] == "--no-targets";
    if is_no_targets {
        // Empty targets & root_modules, matching `LakeOptions.workspaceMeta` for `--no-targets`.
    } else if targets.is_empty() {
        let Some(root_pkg) = catalog.packages.iter().find(|p| p.base_name == catalog.root_base_name) else {
            return CatalogResolve::Fallback;
        };
        for name in &root_pkg.default_targets {
            if let Some(exe) = catalog.exes.iter().find(|e| e.pkg_base_name == root_pkg.base_name && e.name == *name) {
                push_seed(&exe.root, &mut seed_modules, &mut seen_seeds);
                resolved_targets.push(Target {
                    target: exe.name.clone(),
                    modules: vec![exe.root.name.clone()],
                    exe: Some(Exe { root: exe.root.name.clone(), file: exe.file.clone() }),
                });
            } else if let Some(lib) = catalog.libs.iter().find(|l| l.pkg_base_name == root_pkg.base_name && l.name == *name) {
                let Some(mods) = collect_lib_modules(lib, cwd, false, &mut listed_dirs, &mut captured, &mut checked_paths) else {
                    return CatalogResolve::Fallback;
                };
                for m in &mods {
                    push_seed(&seed_from_lib(lib, m), &mut seed_modules, &mut seen_seeds);
                }
                if lib.elab_only_default {
                    elab_only_libs.push(resolved_targets.len());
                }
                resolved_targets.push(Target { target: lib.name.clone(), modules: mods, exe: None });
            } else if root_pkg.custom_targets.iter().any(|c| c == name) {
                return CatalogResolve::Fallback;
            } else if let Some(exe) = catalog.exes.iter().find(|e| e.pkg_base_name == root_pkg.base_name && e.root.name == *name) {
                push_seed(&exe.root, &mut seed_modules, &mut seen_seeds);
                resolved_targets.push(Target { target: name.clone(), modules: vec![exe.root.name.clone()], exe: None });
            } else if let Some(plib) = parsed_libs.iter().find(|l| l.lib.pkg_base_name == root_pkg.base_name && l.is_buildable_module(&split_lean_name(name))) {
                push_seed(&seed_from_lib(plib.lib, name), &mut seed_modules, &mut seen_seeds);
                resolved_targets.push(Target { target: name.clone(), modules: vec![name.clone()], exe: None });
            } else {
                return CatalogResolve::Fallback;
            }
        }
    } else {
        let Some(cwd_clean) = join_clean_path(cwd, Path::new(".")) else {
            return CatalogResolve::Fallback;
        };
        for spec in targets {
            if spec.is_empty() || spec.starts_with('@') {
                return CatalogResolve::Fallback;
            }
            if let Some(rest) = spec.strip_prefix('+') {
                if rest.contains(':') || !is_plain_name(rest) {
                    return CatalogResolve::Fallback;
                }
                if let Some((mod_name, seed)) = find_target_module(catalog, &parsed_libs, rest) {
                    push_seed(&seed, &mut seed_modules, &mut seen_seeds);
                    resolved_targets.push(Target { target: mod_name.clone(), modules: vec![mod_name], exe: None });
                    continue;
                }
                return CatalogResolve::UnknownTarget;
            }
            if spec == "." {
                return CatalogResolve::Fallback;
            }
            // Existing file path check, matching `LakeOptions.resolveSpec`: never collapse `.`, `..`, `//`, or
            // trailing `/` lexically before `stat`; fall back to `LakeOptions` so Linux/Lean semantics decide.
            let Some(lex_path) = join_clean_path(cwd, Path::new(spec)) else {
                return CatalogResolve::Fallback;
            };
            checked_paths.push(lex_path.clone());
            let lex_meta = std::fs::metadata(&lex_path);
            let lex_lmeta = std::fs::symlink_metadata(&lex_path);
            captured.stat.entry(lex_path.clone()).or_insert_with(|| kind_of_metadata(&lex_meta));
            captured.lstat.entry(lex_path.clone()).or_insert_with(|| kind_of_metadata(&lex_lmeta));
            if let Ok(meta) = lex_meta && !meta.is_dir() {
                match find_module_by_src(catalog, &parsed_libs, &lex_path, cwd) {
                    None => return CatalogResolve::Fallback,
                    Some(Some((mod_name, seed))) => {
                        push_seed(&seed, &mut seed_modules, &mut seen_seeds);
                        resolved_targets.push(Target { target: mod_name.clone(), modules: vec![mod_name], exe: None });
                        continue;
                    }
                    Some(None) => {
                        if !lex_path.starts_with(&cwd_clean)
                            && let Ok(canon) = std::fs::canonicalize(&lex_path)
                            && !canon.is_dir()
                        {
                            real_paths.push(lex_path.clone());
                            captured.real.entry(lex_path.clone()).or_insert_with(|| Some(canon.clone()));
                            checked_paths.push(canon.clone());
                            captured.stat.entry(canon.clone()).or_insert_with(|| kind_of_metadata(&std::fs::metadata(&canon)));
                            captured.lstat.entry(canon.clone()).or_insert_with(|| kind_of_metadata(&std::fs::symlink_metadata(&canon)));
                            match find_module_by_src(catalog, &parsed_libs, &canon, cwd) {
                                None => return CatalogResolve::Fallback,
                                Some(Some((mod_name, seed))) => {
                                    push_seed(&seed, &mut seed_modules, &mut seen_seeds);
                                    resolved_targets.push(Target { target: mod_name.clone(), modules: vec![mod_name], exe: None });
                                    continue;
                                }
                                Some(None) => {}
                            }
                        }
                        // File exists but is not part of any library/exe; if it has multiple path separators
                        // (e.g. an absolute scratch file path passed by `leap lean`), Lake also rejects it as
                        // `unknown target`, so return `UnknownTarget` without spawning `LakeOptions`.
                        if spec.matches('/').count() >= 2 && !spec.contains(':') {
                            return CatalogResolve::UnknownTarget;
                        }
                        return CatalogResolve::Fallback;
                    }
                }
            }
            if spec.contains('/') || spec.contains(':') || !is_plain_name(spec) {
                return CatalogResolve::Fallback;
            }
            // Bare target name in exact `resolveTargetInWs` precedence order:
            // exe -> lib -> custom target -> package -> module.
            if let Some(exe) = catalog.exes.iter().find(|e| e.name == *spec) {
                push_seed(&exe.root, &mut seed_modules, &mut seen_seeds);
                resolved_targets.push(Target {
                    target: exe.name.clone(),
                    modules: vec![exe.root.name.clone()],
                    exe: Some(Exe { root: exe.root.name.clone(), file: exe.file.clone() }),
                });
                continue;
            }
            if let Some(lib) = catalog.libs.iter().find(|l| l.name == *spec) {
                let Some(mods) = collect_lib_modules(lib, cwd, false, &mut listed_dirs, &mut captured, &mut checked_paths) else {
                    return CatalogResolve::Fallback;
                };
                for m in &mods {
                    push_seed(&seed_from_lib(lib, m), &mut seed_modules, &mut seen_seeds);
                }
                if lib.elab_only_default {
                    elab_only_libs.push(resolved_targets.len());
                }
                resolved_targets.push(Target { target: lib.name.clone(), modules: mods, exe: None });
                continue;
            }
            if catalog.packages.iter().any(|p| p.custom_targets.iter().any(|c| c == spec)) {
                return CatalogResolve::Fallback;
            }
            if catalog.packages.iter().any(|p| p.base_name == *spec || p.key_name == *spec) {
                return CatalogResolve::Fallback;
            }
            if let Some((mod_name, seed)) = find_target_module(catalog, &parsed_libs, spec) {
                push_seed(&seed, &mut seed_modules, &mut seen_seeds);
                resolved_targets.push(Target { target: mod_name.clone(), modules: vec![mod_name], exe: None });
                continue;
            }
            return CatalogResolve::Fallback;
        }
    }

    // Match `LakeOptions.workspaceMeta`: compute `rootModules` when `kept` (`dependencies.txt`) is non-empty.
    // Both `catalog.exes` and `catalog.libs` store per-package entries reversed (`findModule?` order); iterate
    // `.rev()` to match `LakeOptions.rootModules` (`ws.root.leanExes` forward, then `ws.root.leanLibs` forward).
    let mut root_modules: Vec<String> = Vec::new();
    let has_kept = !is_no_targets && kept_names.iter().any(|l| !l.is_empty());
    if has_kept {
        for exe in catalog.exes.iter().filter(|e| e.pkg_base_name == catalog.root_base_name).rev() {
            push_seed(&exe.root, &mut seed_modules, &mut seen_seeds);
            root_modules.push(exe.root.name.clone());
        }
        for lib in catalog.libs.iter().filter(|l| l.pkg_base_name == catalog.root_base_name).rev() {
            let Some(mods) = collect_lib_modules(lib, cwd, true, &mut listed_dirs, &mut captured, &mut checked_paths) else {
                return CatalogResolve::Fallback;
            };
            for m in &mods {
                push_seed(&seed_from_lib(lib, m), &mut seed_modules, &mut seen_seeds);
            }
            root_modules.extend(mods);
        }
    }

    let meta = WorkspaceMeta {
        elab_only_targets: elab_only_modules(&resolved_targets, &elab_only_libs),
        root: catalog.root.clone(),
        root_base_name: catalog.root_base_name.clone(),
        targets: resolved_targets,
        seed_modules,
        root_modules,
        libs: catalog.libs.clone(),
        exes: catalog.exes.clone(),
        packages: catalog.packages.clone(),
        env: catalog.env.clone(),
        custom_targets: Vec::new(),
        root_lean_options: catalog.root_lean_options.clone(),
        root_lean_args: catalog.root_lean_args.clone(),
        more_global_server_args: catalog.more_global_server_args.clone(),
        root_server_options: catalog.root_server_options.clone(),
        pkg_configs: Vec::new(),
        kept_checked: false,
        kept_text: None,
    };
    match resolve_from_meta_with_kept(meta, kept_path, cwd, Some((resolve_started, kept_names, kept_abs, kept_cap, kept_stat)), captured) {
        Ok((plan, scanned)) => {
            let plan_bytes = serde_json::to_vec(&plan).expect("serialize build plan");
            CatalogResolve::Resolved { plan, plan_bytes, scanned, listed_dirs, checked_paths, real_paths }
        }
        Err(msg) => CatalogResolve::Failed(msg),
    }
}

/// Dependency modules `deps` in canonical topological order ([`crate::artifact::canonical_order`]), of their imports among
/// them and their names: the same order whatever order they come in.
fn canonical(deps: Vec<&Module>) -> Vec<&Module> {
    if deps.len() <= 1 {
        return deps;
    }
    let index: rustc_hash::FxHashMap<&str, usize> = deps
        .iter()
        .enumerate()
        .map(|(k, m)| (m.name.as_str(), k))
        .collect();
    let ids: Vec<usize> = (0..deps.len()).collect();
    let order = crate::artifact::canonical_order(
        &ids,
        &|k| deps[k].imports.iter().filter_map(|i| index.get(i.module.as_str()).copied()).collect(),
        &|k| deps[k].name.clone(),
    );
    order.into_iter().map(|k| deps[k]).collect()
}

#[cfg(test)]
mod tests {
    use super::{lake_imports, line_col, parse_imports};

    fn imports(input: &str) -> (bool, Vec<(String, &'static str)>) {
        let (module, is) = parse_imports(input).unwrap_or_else(|e| panic!("{e:?}"));
        (module, is.iter().map(|i| (i.module.clone(), i.flags())).collect())
    }

    #[test]
    fn headers() {
        let init = || vec![("Init".to_owned(), "p"), ("Init".to_owned(), "pm")];
        let with = |more: &[(&str, &'static str)]| init().into_iter().chain(more.iter().map(|&(m, f)| (m.to_string(), f))).collect::<Vec<_>>();
        assert_eq!(imports("import Lean\nimport Lake.DSL\n\ndef x := 1"), (false, with(&[("Lean", "p"), ("Lake.DSL", "p")])));
        assert_eq!(imports("prelude\nimport Init.Core"), (false, vec![("Init.Core".into(), "p")]));
        assert_eq!(imports("module\n\npublic import A\nmeta import B.«c d»\nimport all C\npublic meta import «D»"),
            (true, with(&[("A", "p"), ("B.«c d»", "m"), ("C", "a"), ("D", "pm")])));
        assert_eq!(imports("/- a /- nested -/ comment -/ -- line\nimport A /-- doc -/ def f := 1"), (false, with(&[("A", "p")])));
        assert_eq!(imports("import A.«B.C».D\nimport A.«B.C».α\nimport A.«B.C».3"),
            (false, with(&[("A.«B.C».D", "p"), ("A.«B.C».α", "p"), ("A.«B.C»", "p")])));
        assert_eq!(imports("/-/-/ import A"), (false, with(&[("A", "p")])));
        assert_eq!(imports("/-! A module doc. -/\nimport A"), (false, init()));
        // A tab after `import` fails inside `atomic`, back where the import began: no import, the header ends there.
        assert_eq!(imports("import\tA"), (false, init()));
    }

    #[test]
    fn header_errors() {
        assert_eq!(parse_imports("public import A").unwrap_err().1, "cannot use 'public', 'meta', or 'all' without 'module'");
        assert_eq!(parse_imports("/- open").unwrap_err().1, "unterminated comment");
        assert_eq!(parse_imports("\timport A").unwrap_err().1, "tabs are not allowed; please configure your editor to expand them");
        assert_eq!(parse_imports("import").unwrap_err(), (6, "unexpected end of input; expected identifier".into()));
        assert_eq!(lake_imports("import").unwrap_err(), (6, "unexpected end of input"));
        assert_eq!(lake_imports("import Init /-").unwrap_err(), (15, "unterminated comment"));
        assert_eq!(line_col("import Init /-", 15), (1, 1));
        assert_eq!(parse_imports("/-").unwrap_err(), (3, "unterminated comment".into()));
        assert_eq!(parse_imports("import 1").unwrap_err().1, "expected identifier");
    }

    #[test]
    fn lake_olean() {
        let root = std::env::temp_dir().join(format!("leap-lake-olean-{}", std::process::id()));
        std::fs::create_dir_all(root.join("pkg/src/A")).unwrap();
        std::fs::write(root.join("pkg/lakefile.toml"), "").unwrap();
        assert_eq!(super::lake_olean("A.«B»", &root.join("pkg/src/A/B.lean")), Some(root.join("pkg/.lake/build/lib/lean/A/B.olean")));
        assert_eq!(super::lake_olean("A.C", &root.join("pkg/src/A/B.lean")), None);
        std::fs::remove_dir_all(&root).unwrap();
    }

    #[test]
    fn lean_name_and_globs() {
        use super::{GlobKind, glob_matches, mod_to_file_path, rel_path_from, split_lean_name};
        use std::path::Path;
        assert_eq!(split_lean_name("Mathlib.Data.Nat"), vec!["Mathlib", "Data", "Nat"]);
        assert_eq!(split_lean_name("B.«c.d».E"), vec!["B", "c.d", "E"]);
        assert_eq!(split_lean_name("[anonymous]"), Vec::<&str>::new());
        assert!(glob_matches(GlobKind::One, &["A", "B"], &["A", "B"]));
        assert!(!glob_matches(GlobKind::One, &["A"], &["A", "B"]));
        assert!(!glob_matches(GlobKind::Submodules, &["A"], &["A"]));
        assert!(glob_matches(GlobKind::Submodules, &["A"], &["A", "B"]));
        assert!(glob_matches(GlobKind::AndSubmodules, &["A"], &["A"]));
        assert!(glob_matches(GlobKind::AndSubmodules, &["A"], &["A", "B"]));
        assert_eq!(
            mod_to_file_path(Path::new("/src"), &["A", "b.c"]),
            Path::new("/src/A/b.c.lean")
        );
        assert_eq!(rel_path_from("/pkg", Path::new("/pkg/A/B.lean")), "A/B.lean");
    }

    #[test]
    fn resolve_meta_dfs_warnings_cycles_and_natives() {
        use super::{WorkspaceMeta, resolve_from_meta};
        let root = std::env::temp_dir().join(format!("leap-resolve-meta-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        std::fs::create_dir_all(root.join("dep/Dep")).unwrap();
        std::fs::create_dir_all(root.join("app/App")).unwrap();
        std::fs::write(root.join("dep/Dep/Base.lean"), "module\nprelude\ndef base := 1\n").unwrap();
        std::fs::write(root.join("app/App/Main.lean"), "import Dep.Base\ndef main := 0\n").unwrap();

        let meta_json = serde_json::json!({
            "root": "app",
            "rootBaseName": "app",
            "targets": [{"target": "App", "modules": ["App.Main"], "exe": null}],
            "seedModules": [{
                "name": "App.Main",
                "file": root.join("app/App/Main.lean"),
                "relFile": "App/Main.lean",
                "pkgId": "app",
                "pkgBaseName": "app",
                "pkgKeyName": "app",
                "pkgPrettyName": "app",
                "libName": "App",
                "settings": [],
                "precompile": false,
                "allowNonModules": false,
                "requiresModuleSystem": false,
                "hasNatives": false, "elabOnlyDefault": false
            }],
            "rootModules": [],
            "libs": [
                {
                    "pkgId": "app",
                    "pkgBaseName": "app",
                    "pkgKeyName": "app",
                    "pkgPrettyName": "app",
                    "pkgDir": root.join("app"),
                    "name": "App",
                    "srcDir": root.join("app"),
                    "roots": ["App"],
                    "globs": [{"kind": "andSubmodules", "name": "App"}],
                    "settings": [],
                    "precompile": false,
                    "allowNonModules": false,
                    "requiresModuleSystem": false,
                    "hasNatives": false, "elabOnlyDefault": false
                },
                {
                    "pkgId": "dep",
                    "pkgBaseName": "dep",
                    "pkgKeyName": "dep",
                    "pkgPrettyName": "dep",
                    "pkgDir": root.join("dep"),
                    "name": "Dep",
                    "srcDir": root.join("dep"),
                    "roots": ["Dep"],
                    "globs": [{"kind": "andSubmodules", "name": "Dep"}],
                    "settings": [],
                    "precompile": true,
                    "allowNonModules": false,
                    "requiresModuleSystem": true,
                    "hasNatives": true, "elabOnlyDefault": false
                }
            ],
            "env": [],
            "customTargets": []
        });
        let meta: WorkspaceMeta = serde_json::from_value(meta_json).unwrap();
        let (plan, scanned) = resolve_from_meta(meta, &root.join("missing.txt"), &root).unwrap();
        let read_files = scanned.files;
        let names: Vec<&str> = plan.modules.iter().map(|m| m.name.as_str()).collect();
        assert_eq!(names, vec!["Dep.Base", "App.Main"]);
        assert!(plan.modules[0].precompile);
        assert!(plan.modules[0].module);
        assert!(!plan.modules[1].module);
        assert_eq!(plan.modules[1].warnings.len(), 1);
        assert!(plan.modules[1].warnings[0].contains("imports `Dep.Base` from package `dep`"));
        assert_eq!(plan.natives.len(), 1);
        assert_eq!(plan.natives[0].package, "dep");
        assert_eq!(plan.natives[0].modules, vec!["Dep.Base"]);
        assert_eq!(read_files.len(), 2);

        // Cycle check.
        std::fs::write(root.join("dep/Dep/Base.lean"), "import App.Main\n").unwrap();
        let meta_cycle: WorkspaceMeta = serde_json::from_value(serde_json::json!({
            "root": "app",
            "rootBaseName": "app",
            "targets": [{"target": "App", "modules": ["App.Main"], "exe": null}],
            "seedModules": [],
            "rootModules": [],
            "libs": [
                {
                    "pkgId": "app", "pkgBaseName": "app", "pkgKeyName": "app", "pkgPrettyName": "app",
                    "pkgDir": root.join("app"), "name": "App", "srcDir": root.join("app"),
                    "roots": ["App"], "globs": [{"kind": "andSubmodules", "name": "App"}],
                    "settings": [], "precompile": false, "allowNonModules": false, "requiresModuleSystem": false, "hasNatives": false, "elabOnlyDefault": false
                },
                {
                    "pkgId": "dep", "pkgBaseName": "dep", "pkgKeyName": "dep", "pkgPrettyName": "dep",
                    "pkgDir": root.join("dep"), "name": "Dep", "srcDir": root.join("dep"),
                    "roots": ["Dep"], "globs": [{"kind": "andSubmodules", "name": "Dep"}],
                    "settings": [], "precompile": false, "allowNonModules": false, "requiresModuleSystem": false, "hasNatives": false, "elabOnlyDefault": false
                }
            ],
            "env": [],
            "customTargets": []
        })).unwrap();
        let err = resolve_from_meta(meta_cycle, &root.join("missing.txt"), &root).err().unwrap();
        assert_eq!(err, "import cycle at App.Main");

        std::fs::remove_dir_all(&root).unwrap();
    }

    /// Individual symlinked `.lean` files and symlinked subdirectories keep Lake's lexical `mod.leanFile` path
    /// (never canonicalizing to the symlink target), so `fileName`, relative `include_str`, and `lake_olean` match Lake.
    #[test]
    fn resolve_meta_preserves_file_and_subdir_symlinks() {
        use super::{WorkspaceMeta, lake_olean, resolve_from_meta};
        let root = std::env::temp_dir().join(format!("leap-resolve-meta-sym-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        let ws = root.join("ws");
        let shared = root.join("shared");
        let shared_sub = root.join("shared-sub");
        std::fs::create_dir_all(ws.join("Pkg")).unwrap();
        std::fs::create_dir_all(&shared).unwrap();
        std::fs::create_dir_all(&shared_sub).unwrap();
        std::fs::write(ws.join("lakefile.toml"), "name = \"ws\"\n").unwrap();
        std::fs::write(shared.join("Main.lean"), "import Sub.Helper\ndef main := helper\n").unwrap();
        std::fs::write(shared_sub.join("Helper.lean"), "def helper : Nat := 1\n").unwrap();
        std::os::unix::fs::symlink(shared.join("Main.lean"), ws.join("Pkg/Main.lean")).unwrap();
        std::os::unix::fs::symlink(&shared_sub, ws.join("Sub")).unwrap();

        let meta: WorkspaceMeta = serde_json::from_value(serde_json::json!({
            "root": "ws",
            "rootBaseName": "ws",
            "targets": [{"target": "Pkg", "modules": ["Pkg.Main"], "exe": null}],
            "seedModules": [{
                "name": "Pkg.Main",
                "file": ws.join("./Pkg/Main.lean"),
                "relFile": "Pkg/Main.lean",
                "pkgId": "ws",
                "pkgBaseName": "ws",
                "pkgKeyName": "ws",
                "pkgPrettyName": "ws",
                "libName": "Pkg",
                "settings": [],
                "precompile": false,
                "allowNonModules": false,
                "requiresModuleSystem": false,
                "hasNatives": false, "elabOnlyDefault": false
            }],
            "rootModules": [],
            "libs": [
                {
                    "pkgId": "ws", "pkgBaseName": "ws", "pkgKeyName": "ws", "pkgPrettyName": "ws",
                    "pkgDir": &ws, "name": "Pkg", "srcDir": &ws,
                    "roots": ["Pkg"], "globs": [{"kind": "andSubmodules", "name": "Pkg"}],
                    "settings": [], "precompile": false, "allowNonModules": false, "requiresModuleSystem": false, "hasNatives": false, "elabOnlyDefault": false
                },
                {
                    "pkgId": "ws", "pkgBaseName": "ws", "pkgKeyName": "ws", "pkgPrettyName": "ws",
                    "pkgDir": &ws, "name": "Sub", "srcDir": &ws,
                    "roots": ["Sub"], "globs": [{"kind": "andSubmodules", "name": "Sub"}],
                    "settings": [], "precompile": false, "allowNonModules": false, "requiresModuleSystem": false, "hasNatives": false, "elabOnlyDefault": false
                }
            ],
            "env": [],
            "customTargets": []
        })).unwrap();

        let (plan, scanned) = resolve_from_meta(meta, &ws.join("missing.txt"), &ws).unwrap();
        let read_files = scanned.files;
        let by_name: std::collections::HashMap<&str, &std::path::Path> =
            plan.modules.iter().map(|m| (m.name.as_str(), m.file.as_path())).collect();
        assert_eq!(by_name["Pkg.Main"], ws.join("Pkg/Main.lean"));
        assert_eq!(by_name["Sub.Helper"], ws.join("Sub/Helper.lean"));
        assert!(read_files.contains(&ws.join("Pkg/Main.lean")));
        assert!(read_files.contains(&ws.join("Sub/Helper.lean")));
        assert_eq!(
            lake_olean("Pkg.Main", by_name["Pkg.Main"]),
            Some(ws.join(".lake/build/lib/lean/Pkg/Main.olean")),
        );
        assert_eq!(
            lake_olean("Sub.Helper", by_name["Sub.Helper"]),
            Some(ws.join(".lake/build/lib/lean/Sub/Helper.olean")),
        );

        std::fs::remove_dir_all(&root).unwrap();
    }

    #[test]
    fn native_files_olean_only_and_stale_rejection() {
        use super::{Import, Module, NativeFile, NativeInput, Natives, Plan};
        let root = std::env::temp_dir().join(format!("leap-plan-natives-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        std::fs::create_dir_all(&root).unwrap();
        let plan_path = root.join("plan.json");
        let obj = root.join("add.o");
        let so = root.join("lib.so");
        std::fs::write(&obj, b"obj-v1").unwrap();
        std::fs::write(&so, b"so-v1").unwrap();
        let st = crate::build::plan_cache::stamp(&obj).unwrap();
        let (len, modified, dev, ino) = st.parts();
        let raw = serde_json::value::RawValue::from_string("[]".to_string()).unwrap();

        let mk_mod = |name: &str, imports: Vec<&str>, precompile: bool| Module {
            name: name.into(),
            file: root.join(format!("{name}.lean")),
            package: Some("r".into()),
            module: false,
            imports: imports
                .into_iter()
                .map(|m| Import { module: m.into(), import_all: false, is_exported: true, is_meta: false })
                .collect(),
            settings: raw.clone(),
            precompile,
            warnings: Vec::new(),
            olean: None,
            lean_args: Vec::new(),
            weak_lean_args: Vec::new(),
            server_options: None,
            skip_stock_olean: false,
            cli_defines: Vec::new(),
            raw_lean: false,
            by_src_owner: false,
        };

        // 1. olean_only with no natives.json must not panic, returns empty files, marks unverified,
        // and only assigns fingerprints to modules reaching NatLib (not NatPure).
        let mut plan = Plan {
            root: Some("r".into()),
            targets: Vec::new(),
            modules: vec![
                mk_mod("NatLib.Basic", vec![], true),
                mk_mod("NatLib", vec!["NatLib.Basic"], true),
                mk_mod("NatUse", vec!["NatLib"], false),
                mk_mod("NatPure", vec![], false),
            ],
            env: Vec::new(),
            natives: vec![Natives {
                package: "r".into(),
                library: "NatLib".into(),
                modules: vec!["NatLib.Basic".into(), "NatLib".into()],
                standalone: None,
            }],
            leap_only: false,
            olean_only: true,
            custom_targets: Vec::new(),
            elab_only_targets: Vec::new(),
            native_files: None,
            root_lean_options: None,
            root_lean_args: Vec::new(),
            more_global_server_args: Vec::new(),
            root_server_options: None,
            source_hash: None,
        };
        let r_unv = plan.resolve_natives_for_run(&plan_path);
        assert!(r_unv.files.is_empty());
        assert!(r_unv.unverified_modules.contains("NatLib.Basic"));
        assert!(r_unv.fingerprints.contains_key("NatUse"));
        assert!(!r_unv.fingerprints.contains_key("NatPure"), "pure module must keep base key");

        // 2. Normal mode with missing embedded native_files must fail closed (panic), never silently drop natives.
        plan.olean_only = false;
        plan.native_files = Some(Vec::new());
        assert!(std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            plan.resolve_natives_for_run(&plan_path)
        })).is_err());

        // 3. Unverified legacy row (missing package/library or missing hash/inputs) is rejected.
        let legacy_row = NativeFile {
            package: String::new(),
            library: String::new(),
            modules: vec!["NatLib.Basic".into()],
            file: Some(so.clone()),
            hash: String::new(),
            inputs: Vec::new(),
        };
        plan.olean_only = true;
        plan.native_files = Some(vec![legacy_row]);
        assert!(plan.resolve_natives_for_run(&plan_path).files.is_empty());

        // 4. Matching fresh row uses current plan.natives modules (not stale row.modules) and changes fingerprints with hash.
        let fresh_row = NativeFile {
            package: "r".into(),
            library: "NatLib".into(),
            modules: vec!["NatLib.StaleOnly".into()],
            file: Some(so.clone()),
            hash: "aaaa1111".into(),
            inputs: vec![NativeInput { path: obj.clone(), len, modified, dev, ino }],
        };
        let other_row = NativeFile {
            package: "other".into(),
            library: "OtherLib".into(),
            modules: vec!["Other".into()],
            file: Some(so.clone()),
            hash: "bbbb2222".into(),
            inputs: vec![NativeInput { path: obj.clone(), len, modified, dev, ino }],
        };
        plan.olean_only = false;
        plan.native_files = Some(vec![other_row, fresh_row.clone()]);
        let r1 = plan.resolve_natives_for_run(&plan_path);
        assert_eq!(r1.files.get("NatLib.Basic"), Some(&so));
        assert_eq!(r1.files.get("NatLib"), Some(&so));
        assert!(!r1.files.contains_key("NatLib.StaleOnly"), "stale module list must not be reused");
        assert!(!r1.files.contains_key("Other"), "unrelated library must not be loaded");
        assert!(r1.unverified_modules.is_empty());
        assert_ne!(r1.fingerprints.get("NatUse"), r_unv.fingerprints.get("NatUse"));
        assert!(!r1.fingerprints.contains_key("NatPure"));

        let mut fresh_row_v2 = fresh_row.clone();
        fresh_row_v2.hash = "cccc3333".into();
        plan.native_files = Some(vec![fresh_row_v2]);
        let r2 = plan.resolve_natives_for_run(&plan_path);
        assert_ne!(r1.fingerprints.get("NatUse"), r2.fingerprints.get("NatUse"), "native hash change must change importer key");

        // 5. Modifying input object invalidates the mapping: normal mode fails closed, olean_only rejects without panic.
        std::fs::write(&obj, b"obj-v2-changed-len").unwrap();
        assert!(std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            plan.resolve_natives_for_run(&plan_path)
        })).is_err());
        plan.olean_only = true;
        let r_stale = plan.resolve_natives_for_run(&plan_path);
        assert!(r_stale.files.is_empty());
        assert!(r_stale.unverified_modules.contains("NatLib.Basic"));

        // 6. Deleting linked .so invalidates the mapping.
        let st2 = crate::build::plan_cache::stamp(&obj).unwrap();
        let (len2, modified2, dev2, ino2) = st2.parts();
        plan.native_files = Some(vec![NativeFile {
            package: "r".into(),
            library: "NatLib".into(),
            modules: vec!["NatLib.Basic".into()],
            file: Some(so.clone()),
            hash: "dddd4444".into(),
            inputs: vec![NativeInput { path: obj.clone(), len: len2, modified: modified2, dev: dev2, ino: ino2 }],
        }]);
        assert_eq!(plan.resolve_natives_for_run(&plan_path).files.get("NatLib.Basic"), Some(&so));
        std::fs::remove_file(&so).unwrap();
        assert!(plan.resolve_natives_for_run(&plan_path).files.is_empty(), "deleted .so must invalidate mapping");

        std::fs::remove_dir_all(&root).unwrap();
    }

    #[test]
    fn native_fingerprints_transitive_diamond_pure_and_linear_scale() {
        use super::*;
        let mk_mod = |name: &str, imports: &[&str]| Module {
            name: name.into(),
            file: PathBuf::from(format!("/tmp/{name}.lean")),
            package: Some("r".into()),
            module: false,
            imports: imports.iter().map(|i| Import {
                module: (*i).into(),
                is_exported: true,
                import_all: false,
                is_meta: false,
            }).collect(),
            settings: serde_json::value::RawValue::from_string("[]".into()).unwrap(),
            precompile: false,
            warnings: Vec::new(),
            olean: None,
            lean_args: Vec::new(),
            weak_lean_args: Vec::new(),
            server_options: None,
            skip_stock_olean: false,
            cli_defines: Vec::new(),
            raw_lean: false,
            by_src_owner: false,
        };
        let mk_row = |lib: &str, hash: &str| NativeFile {
            package: "r".into(),
            library: lib.into(),
            modules: vec![lib.into()],
            file: Some(PathBuf::from(format!("/tmp/{lib}.so"))),
            hash: hash.into(),
            inputs: Vec::new(),
        };

        // Diamond: Top -> {Left, Right} -> Base, with Base + Left + Right owning native libs, plus an isolated pure branch.
        // Deliberately placed out of topological order to verify order-independence.
        let plan = Plan {
            root: Some("r".into()),
            targets: Vec::new(),
            modules: vec![
                mk_mod("Top", &["Left", "Right", "PureTop"]),
                mk_mod("Left", &["Base"]),
                mk_mod("Right", &["Base"]),
                mk_mod("Base", &[]),
                mk_mod("PureTop", &["PureLeaf"]),
                mk_mod("PureLeaf", &[]),
            ],
            env: Vec::new(),
            natives: vec![
                Natives { package: "r".into(), library: "Right".into(), modules: vec!["Right".into()], standalone: None },
                Natives { package: "r".into(), library: "Base".into(), modules: vec!["Base".into()], standalone: None },
                Natives { package: "r".into(), library: "Left".into(), modules: vec!["Left".into()], standalone: None },
            ],
            custom_targets: Vec::new(),
            elab_only_targets: Vec::new(),
            leap_only: false,
            olean_only: false,
            native_files: None,
            root_lean_options: None,
            root_lean_args: Vec::new(),
            more_global_server_args: Vec::new(),
            root_server_options: None,
            source_hash: None,
        };
        let rows = vec![mk_row("Base", "h_base_1"), mk_row("Left", "h_left_1"), mk_row("Right", "h_right_1")];
        let mut verified: rustc_hash::FxHashSet<(String, String)> = Default::default();
        verified.insert(("r".into(), "Base".into()));
        verified.insert(("r".into(), "Left".into()));
        // Leave Right unverified: Base & Left stay verified ("v:"), Right & Top become unverified ("u:").
        let fp_partial = plan.native_fingerprints(&rows, &verified);
        assert!(!fp_partial.contains_key("PureLeaf"), "pure leaf must be excluded");
        assert!(!fp_partial.contains_key("PureTop"), "pure branch must be excluded");
        assert!(fp_partial["Base"].starts_with("v:"));
        assert!(fp_partial["Left"].starts_with("v:"));
        assert!(fp_partial["Right"].starts_with("u:"));
        assert!(fp_partial["Top"].starts_with("u:"));
        assert_ne!(fp_partial["Left"], fp_partial["Base"]);
        assert_ne!(fp_partial["Top"], fp_partial["Right"]);

        // Verifying Right transitions both Right and Top to "v:" without changing Base/Left.
        verified.insert(("r".into(), "Right".into()));
        let fp_all = plan.native_fingerprints(&rows, &verified);
        assert_eq!(fp_all["Base"], fp_partial["Base"]);
        assert_eq!(fp_all["Left"], fp_partial["Left"]);
        assert!(fp_all["Right"].starts_with("v:"));
        assert!(fp_all["Top"].starts_with("v:"));

        // Changing Base's hash invalidates Base, Left, Right, and Top, while Pure stays absent.
        let rows_v2 = vec![mk_row("Base", "h_base_2"), mk_row("Left", "h_left_1"), mk_row("Right", "h_right_1")];
        let fp_v2 = plan.native_fingerprints(&rows_v2, &verified);
        for m in ["Base", "Left", "Right", "Top"] {
            assert_ne!(fp_v2[m], fp_all[m], "{m} must change when transitive native Base changes");
        }

        // Scale check: 2,000-module linear chain over 1 FFI library + 1,000-module pure chain must stay fast (non-quadratic).
        let mut big_mods = Vec::with_capacity(3000);
        big_mods.push(mk_mod("N0", &[]));
        for i in 1..2000 {
            let prev = format!("N{}", i - 1);
            big_mods.push(mk_mod(&format!("N{i}"), &[&prev]));
        }
        big_mods.push(mk_mod("P0", &[]));
        for i in 1..1000 {
            let prev = format!("P{}", i - 1);
            big_mods.push(mk_mod(&format!("P{i}"), &[&prev]));
        }
        let big_plan = Plan {
            root: Some("r".into()),
            targets: Vec::new(),
            modules: big_mods,
            env: Vec::new(),
            natives: vec![Natives { package: "r".into(), library: "N0".into(), modules: vec!["N0".into()], standalone: None }],
            custom_targets: Vec::new(),
            elab_only_targets: Vec::new(),
            leap_only: false,
            olean_only: false,
            native_files: None,
            root_lean_options: None,
            root_lean_args: Vec::new(),
            more_global_server_args: Vec::new(),
            root_server_options: None,
            source_hash: None,
        };
        let mut big_ver = rustc_hash::FxHashSet::default();
        big_ver.insert(("r".into(), "N0".into()));
        let big_rows = vec![mk_row("N0", "h_n0")];
        let t0 = std::time::Instant::now();
        let big_fp = big_plan.native_fingerprints(&big_rows, &big_ver);
        assert!(t0.elapsed() < std::time::Duration::from_secs(2), "native_fingerprints must be linear, took {:?}", t0.elapsed());
        assert_eq!(big_fp.len(), 2000);
        assert_eq!(big_fp["N0"], big_fp["N1999"]);
        assert!(!big_fp.contains_key("P0"));
        assert!(!big_fp.contains_key("P999"));
    }

    #[test]
    fn extract_lean_arg_defines_and_plan_settings_precedence() {
        use super::*;
        let s = |v: &[&str]| v.iter().map(|x| (*x).to_owned()).collect::<Vec<_>>();

        // Attached, split, clustered, non-D arg-taking flags, `--` stop, and `=` inside values.
        assert_eq!(
            extract_lean_arg_defines(
                &s(&[
                    "-j1",
                    "-R", "-Dignored=1",
                    "--root", "-DalsoIgnored=2",
                    "--root=-DstillIgnored=3",
                    "-DmaxHeartbeats=20000",
                    "-D", "weak.foo=a=b",
                    "-qDbar=true",
                    "-qD", "baz=",
                    "--",
                    "-DafterDashDash=99",
                ]),
                true,
            ),
            Ok(vec![
                ("maxHeartbeats".into(), "20000".into()),
                ("weak.foo".into(), "a=b".into()),
                ("bar".into(), "true".into()),
                ("baz".into(), "".into()),
            ]),
        );

        // Missing `=` and trailing `-D` errors match stock build/lean vs serve.
        assert_eq!(
            extract_lean_arg_defines(&s(&["-Dfoo"]), true),
            Err("invalid -D parameter, argument must contain '='".into()),
        );
        assert_eq!(
            extract_lean_arg_defines(&s(&["-D"]), true),
            Err("invalid -D parameter, argument must contain '='".into()),
        );
        assert_eq!(
            extract_lean_arg_defines(&s(&["-D"]), false),
            Err("argument missing for option '-D'".into()),
        );
        assert_eq!(extract_lean_arg_defines(&s(&["-j1", "-q", "--profile"]), true), Ok(vec![]));

        // Plan::settings(), Plan::server_settings(), and strip_target_weak_lean_args() scoping.
        let empty = RawValue::from_string("[]".into()).unwrap();
        let server_opts = RawValue::from_string(
            r#"[{"name":"pp.explicit","value":true,"frontend":true}]"#.into(),
        )
        .unwrap();
        let mut plan = Plan {
            root: Some("r".into()),
            targets: Vec::new(),
            modules: vec![
                Module {
                    name: "Dep".into(),
                    file: PathBuf::from("/tmp/Dep.lean"),
                    package: Some("dep".into()),
                    module: false,
                    imports: Vec::new(),
                    settings: empty.clone(),
                    precompile: false,
                    warnings: Vec::new(),
                    olean: None,
                    lean_args: s(&["-DmaxHeartbeats=88888"]),
                    weak_lean_args: s(&["-DmaxHeartbeats=11111"]),
                    server_options: None,
                    skip_stock_olean: false,
                    cli_defines: Vec::new(),
                    raw_lean: false,
                    by_src_owner: false,
                },
                Module {
                    name: "Root".into(),
                    file: PathBuf::from("/tmp/Root.lean"),
                    package: Some("r".into()),
                    module: false,
                    imports: Vec::new(),
                    settings: empty.clone(),
                    precompile: false,
                    warnings: Vec::new(),
                    olean: None,
                    lean_args: s(&["-D", "maxHeartbeats=44444"]),
                    weak_lean_args: s(&["-DmaxHeartbeats=33333"]),
                    server_options: Some(server_opts.clone()),
                    skip_stock_olean: false,
                    cli_defines: Vec::new(),
                    raw_lean: false,
                    by_src_owner: false,
                },
                Module {
                    name: "Plain".into(),
                    file: PathBuf::from("/tmp/Plain.lean"),
                    package: Some("r".into()),
                    module: false,
                    imports: Vec::new(),
                    settings: empty,
                    precompile: false,
                    warnings: Vec::new(),
                    olean: None,
                    lean_args: s(&["-j1"]),
                    weak_lean_args: Vec::new(),
                    server_options: None,
                    skip_stock_olean: false,
                    cli_defines: Vec::new(),
                    raw_lean: false,
                    by_src_owner: false,
                },
            ],
            env: Vec::new(),
            natives: Vec::new(),
            leap_only: false,
            olean_only: false,
            custom_targets: Vec::new(),
            elab_only_targets: Vec::new(),
            native_files: None,
            root_lean_options: Some(RawValue::from_string(
                r#"[{"name":"pp.proofs","value":true,"frontend":true}]"#.into(),
            ).unwrap()),
            root_lean_args: s(&["-DmaxHeartbeats=33333"]),
            more_global_server_args: s(&["-DmaxHeartbeats=15000"]),
            root_server_options: Some(server_opts),
            source_hash: None,
        };

        let settings = plan.settings();
        let dep_v: serde_json::Value = serde_json::from_str(settings["Dep"].get()).unwrap();
        assert_eq!(
            dep_v["cliDefines"],
            serde_json::json!([["maxHeartbeats", "11111"], ["maxHeartbeats", "88888"]]),
        );
        let root_v: serde_json::Value = serde_json::from_str(settings["Root"].get()).unwrap();
        assert_eq!(
            root_v["cliDefines"],
            serde_json::json!([["maxHeartbeats", "33333"], ["maxHeartbeats", "44444"]]),
        );
        // Non-`-D` flags produce byte-for-byte identical settings (no cliDefines key).
        let plain_v: serde_json::Value = serde_json::from_str(settings["Plain"].get()).unwrap();
        assert!(plain_v.get("cliDefines").is_none() && plain_v.get("cliDefineError").is_none());

        // Editor uses serverOptions + moreGlobalServerArgs, NOT leanArgs/weakLeanArgs.
        let srv_v: serde_json::Value = serde_json::from_str(plan.server_settings("Root").unwrap().get()).unwrap();
        assert_eq!(srv_v["cliDefines"], serde_json::json!([["maxHeartbeats", "15000"]]));
        assert_eq!(srv_v["settings"][0]["name"], "pp.explicit");

        // `leap lean` strips weak_lean_args only on the target module and marks skip_stock_olean.
        assert!(plan.strip_target_weak_lean_args("Root"));
        assert!(!plan.strip_target_weak_lean_args("Plain"));
        assert!(plan.modules[1].skip_stock_olean);
        assert!(!plan.modules[0].skip_stock_olean);
        let settings_after = plan.settings();
        let root_after: serde_json::Value = serde_json::from_str(settings_after["Root"].get()).unwrap();
        assert_eq!(root_after["cliDefines"], serde_json::json!([["maxHeartbeats", "44444"]]));
        let dep_after: serde_json::Value = serde_json::from_str(settings_after["Dep"].get()).unwrap();
        assert_eq!(
            dep_after["cliDefines"],
            serde_json::json!([["maxHeartbeats", "11111"], ["maxHeartbeats", "88888"]]),
        );

        // Explicit CLI `-D` appends after Lake's `lean_args` in `cliDefines`.
        apply_cli_defines(&mut plan.modules[1], &[("maxHeartbeats".into(), "99999".into())]);
        let settings_cli = plan.settings();
        let root_cli: serde_json::Value = serde_json::from_str(settings_cli["Root"].get()).unwrap();
        assert_eq!(
            root_cli["cliDefines"],
            serde_json::json!([["maxHeartbeats", "44444"], ["maxHeartbeats", "99999"]]),
        );

        // `resolve_from_meta` carries `rootLeanOptions` / `rootLeanArgs` and omits empty `"[]"`.
        let tmp = std::env::temp_dir().join(format!("leap-root-opts-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&tmp);
        std::fs::create_dir_all(&tmp).unwrap();
        let meta: WorkspaceMeta = serde_json::from_value(serde_json::json!({
            "root": "ws",
            "rootBaseName": "ws",
            "targets": [],
            "seedModules": [],
            "rootModules": [],
            "libs": [],
            "env": [],
            "customTargets": [],
            "rootLeanOptions": [{"name": "maxHeartbeats", "value": 20000, "frontend": true}],
            "rootLeanArgs": ["-Dpp.all=true"],
            "moreGlobalServerArgs": ["-Dpp.notation=false"],
            "rootServerOptions": []
        }))
        .unwrap();
        let (ws_plan, _) = resolve_from_meta(meta, &tmp.join("missing.txt"), &tmp).unwrap();
        let root_opts_v: serde_json::Value =
            serde_json::from_str(ws_plan.root_lean_options.as_deref().unwrap().get()).unwrap();
        assert_eq!(root_opts_v[0]["name"], "maxHeartbeats");
        assert_eq!(root_opts_v[0]["value"], 20000);
        assert_eq!(ws_plan.root_lean_args, vec!["-Dpp.all=true"]);
        assert!(ws_plan.root_server_options.is_none(), "empty [] rootServerOptions must normalize to None");
        let _ = std::fs::remove_dir_all(&tmp);
    }

    #[test]
    fn resolve_from_meta_marks_by_src_owner_only_when_matching_find_module_by_src() {
        use super::*;
        let tmp = std::env::temp_dir().join(format!("leap-by-src-owner-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&tmp);
        std::fs::create_dir_all(&tmp).unwrap();
        std::fs::write(tmp.join("LibOnly.lean"), "def a := 1\n").unwrap();
        std::fs::write(tmp.join("Shared.lean"), "def s := 1\n").unwrap();
        std::fs::write(tmp.join("ExeOnly.lean"), "def e := 1\n").unwrap();

        let meta: WorkspaceMeta = serde_json::from_value(serde_json::json!({
            "root": "ws",
            "rootBaseName": "ws",
            "targets": [
                {"target": "LibOnly", "modules": ["LibOnly"], "exe": null},
                {"target": "sharedexe", "modules": ["Shared"], "exe": {"root": "Shared", "file": tmp.join("sharedexe")}},
                {"target": "exeonly", "modules": ["ExeOnly"], "exe": {"root": "ExeOnly", "file": tmp.join("exeonly")}}
            ],
            "seedModules": [
                {
                    "name": "LibOnly",
                    "file": tmp.join("LibOnly.lean"),
                    "relFile": "LibOnly.lean",
                    "pkgId": "ws",
                    "pkgBaseName": "ws",
                    "pkgKeyName": "ws",
                    "pkgPrettyName": "ws",
                    "libName": "MainLib",
                    "settings": [{"name": "pp.all", "value": false, "frontend": true}],
                    "leanArgs": [],
                    "weakLeanArgs": [],
                    "precompile": false,
                    "allowNonModules": true,
                    "requiresModuleSystem": false,
                    "hasNatives": false, "elabOnlyDefault": false
                },
                {
                    "name": "Shared",
                    "file": tmp.join("Shared.lean"),
                    "relFile": "Shared.lean",
                    "pkgId": "ws",
                    "pkgBaseName": "ws",
                    "pkgKeyName": "ws",
                    "pkgPrettyName": "ws",
                    "libName": "sharedexe",
                    "settings": [{"name": "pp.all", "value": true, "frontend": true}],
                    "leanArgs": [],
                    "weakLeanArgs": [],
                    "precompile": false,
                    "allowNonModules": true,
                    "requiresModuleSystem": false,
                    "hasNatives": false, "elabOnlyDefault": false
                },
                {
                    "name": "ExeOnly",
                    "file": tmp.join("ExeOnly.lean"),
                    "relFile": "ExeOnly.lean",
                    "pkgId": "ws",
                    "pkgBaseName": "ws",
                    "pkgKeyName": "ws",
                    "pkgPrettyName": "ws",
                    "libName": "exeonly",
                    "settings": [],
                    "leanArgs": [],
                    "weakLeanArgs": [],
                    "precompile": false,
                    "allowNonModules": true,
                    "requiresModuleSystem": false,
                    "hasNatives": false, "elabOnlyDefault": false
                }
            ],
            "rootModules": [],
            "libs": [
                {
                    "pkgId": "ws",
                    "pkgBaseName": "ws",
                    "pkgKeyName": "ws",
                    "pkgPrettyName": "ws",
                    "pkgDir": tmp,
                    "name": "MainLib",
                    "srcDir": tmp,
                    "roots": ["LibOnly", "Shared"],
                    "globs": [{"kind": "one", "name": "LibOnly"}, {"kind": "one", "name": "Shared"}],
                    "settings": [{"name": "pp.all", "value": false, "frontend": true}],
                    "leanArgs": [],
                    "weakLeanArgs": [],
                    "precompile": false,
                    "allowNonModules": true,
                    "requiresModuleSystem": false,
                    "hasNatives": false, "elabOnlyDefault": false
                }
            ],
            "env": [],
            "customTargets": []
        }))
        .unwrap();

        let (plan, _) = resolve_from_meta(meta, &tmp.join("missing.txt"), &tmp).unwrap();
        let by_name: std::collections::HashMap<&str, &Module> = plan.modules.iter().map(|m| (m.name.as_str(), m)).collect();
        assert!(by_name["LibOnly"].by_src_owner, "normal library module matches findModuleBySrc?");
        assert!(!by_name["Shared"].by_src_owner, "exe seed sharing a file with a library must NOT match findModuleBySrc?");
        assert!(!by_name["ExeOnly"].by_src_owner, "exe-only seed without owning library must NOT match cross-target reuse");
        let _ = std::fs::remove_dir_all(&tmp);
    }

    #[test]
    fn workspace_catalog_resolves_siblings_targets_kept_and_falls_back_cleanly() {
        use super::{CatalogResolve, WorkspaceCatalog, resolve_targets_from_catalog};
        let tmp = std::env::temp_dir().join(format!("leap-catalog-test-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&tmp);
        std::fs::create_dir_all(tmp.join("src/App")).unwrap();
        std::fs::create_dir_all(tmp.join("dep/Dep")).unwrap();
        std::fs::write(tmp.join("dep/Dep/Base.lean"), "def depBase := 1\n").unwrap();
        std::fs::write(tmp.join("src/App/Common.lean"), "import Dep.Base\ndef c := depBase\n").unwrap();
        std::fs::write(tmp.join("src/App/ModA.lean"), "import App.Common\ndef a := c\n").unwrap();
        std::fs::write(tmp.join("src/App/ModB.lean"), "import App.Common\ndef b := c\n").unwrap();
        std::fs::write(tmp.join("src/Main.lean"), "import App.ModA\ndef main : IO Unit := pure ()\n").unwrap();
        std::fs::write(tmp.join("Scratch.lean"), "def s := 1\n").unwrap();

        let catalog: WorkspaceCatalog = serde_json::from_value(serde_json::json!({
            "root": "ws",
            "rootBaseName": "ws",
            "libs": [
                {
                    "pkgId": "ws",
                    "pkgBaseName": "ws",
                    "pkgKeyName": "ws",
                    "pkgPrettyName": "ws",
                    "pkgDir": tmp.display().to_string(),
                    "name": "App",
                    "srcDir": tmp.join("src").display().to_string(),
                    "roots": ["App"],
                    "globs": [{"kind": "submodules", "name": "App"}],
                    "settings": [],
                    "precompile": false,
                    "allowNonModules": true,
                    "requiresModuleSystem": false,
                    "hasNatives": true, "elabOnlyDefault": false
                },
                {
                    "pkgId": "dep",
                    "pkgBaseName": "dep",
                    "pkgKeyName": "dep",
                    "pkgPrettyName": "dep",
                    "pkgDir": tmp.join("dep").display().to_string(),
                    "name": "Dep",
                    "srcDir": tmp.join("dep").display().to_string(),
                    "roots": ["Dep"],
                    "globs": [{"kind": "submodules", "name": "Dep"}],
                    "settings": [],
                    "precompile": false,
                    "allowNonModules": true,
                    "requiresModuleSystem": false,
                    "hasNatives": false, "elabOnlyDefault": false
                }
            ],
            "exes": [
                {
                    "pkgBaseName": "ws",
                    "pkgKeyName": "ws",
                    "name": "app_cli",
                    "file": tmp.join(".lake/build/bin/app-cli").display().to_string(),
                    "rootSrcStem": tmp.join("src/Main").display().to_string(),
                    "root": {
                        "name": "Main",
                        "file": tmp.join("src/Main.lean").display().to_string(),
                        "relFile": "src/Main.lean",
                        "pkgId": "ws",
                        "pkgBaseName": "ws",
                        "pkgKeyName": "ws",
                        "pkgPrettyName": "ws",
                        "libName": "app_cli",
                        "settings": [],
                        "precompile": false,
                        "allowNonModules": true,
                        "requiresModuleSystem": false,
                        "hasNatives": false, "elabOnlyDefault": false
                    }
                }
            ],
            "packages": [
                {"baseName": "ws", "keyName": "ws", "defaultTargets": ["App"], "customTargets": ["auditModules"]},
                {"baseName": "dep", "keyName": "dep", "defaultTargets": ["Dep"], "customTargets": []}
            ],
            "env": [],
            "rootLeanOptions": [],
            "rootLeanArgs": [],
            "moreGlobalServerArgs": [],
            "rootServerOptions": []
        }))
        .unwrap();

        let kept = tmp.join("dependencies.txt");
        std::fs::write(&kept, "Dep.Base\n").unwrap();

        // 1. Sibling file path resolves directly with preserved natives and kept external deps.
        match resolve_targets_from_catalog(&catalog, &[tmp.join("src/App/ModB.lean").display().to_string()], &kept, &tmp) {
            CatalogResolve::Resolved { plan, listed_dirs, .. } => {
                assert_eq!(plan.targets.len(), 1);
                assert_eq!(plan.targets[0].modules, vec!["App.ModB"]);
                let names: Vec<&str> = plan.modules.iter().map(|m| m.name.as_str()).collect();
                assert_eq!(names, vec!["Dep.Base", "App.Common", "App.ModB"]);
                assert_eq!(plan.natives.len(), 1);
                assert_eq!(plan.natives[0].library, "App");
                assert!(!listed_dirs.is_empty(), "root_modules glob dir must be tracked for invalidation");
            }
            _ => panic!("expected sibling file resolution"),
        }

        // 2. Named module target resolves directly.
        match resolve_targets_from_catalog(&catalog, &[String::from("App.ModA")], &kept, &tmp) {
            CatalogResolve::Resolved { plan, .. } => {
                assert_eq!(plan.targets[0].modules, vec!["App.ModA"]);
            }
            _ => panic!("expected named module resolution"),
        }

        // 3. Executable target resolves with exe metadata.
        match resolve_targets_from_catalog(&catalog, &[String::from("app_cli")], &kept, &tmp) {
            CatalogResolve::Resolved { plan, .. } => {
                assert_eq!(plan.targets[0].exe.as_ref().unwrap().root, "Main");
            }
            _ => panic!("expected exe resolution"),
        }

        // 4. Scratch file outside declared libs returns UnknownTarget (matching Lake) without spawning resolver.
        assert!(matches!(
            resolve_targets_from_catalog(&catalog, &[tmp.join("Scratch.lean").display().to_string()], &kept, &tmp),
            CatalogResolve::UnknownTarget
        ));

        // 5. Facets (`:`), `@pkg`, custom targets, and unknown bare specs fall back cleanly to `LakeOptions`.
        for spec in ["App.ModA:olean", "+App.ModA:olean", "@ws/App", "auditModules", "app-cli", "NoSuchTarget"] {
            assert!(
                matches!(resolve_targets_from_catalog(&catalog, &[spec.to_owned()], &kept, &tmp), CatalogResolve::Fallback),
                "expected Fallback for `{spec}`"
            );
        }

        let _ = std::fs::remove_dir_all(&tmp);
    }

    #[test]
    fn workspace_catalog_preserves_exact_library_seed_and_root_exe_order_on_overlap() {
        use super::{CatalogResolve, WorkspaceCatalog, resolve_targets_from_catalog};
        let tmp = std::env::temp_dir().join(format!("leap-catalog-overlap-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&tmp);
        std::fs::create_dir_all(tmp.join("srcA/Foo")).unwrap();
        std::fs::create_dir_all(tmp.join("srcB/Foo")).unwrap();
        std::fs::create_dir_all(tmp.join("exe1")).unwrap();
        std::fs::create_dir_all(tmp.join("exe2")).unwrap();
        std::fs::create_dir_all(tmp.join("dep/Dep")).unwrap();

        std::fs::write(tmp.join("dep/Dep/Base.lean"), "def base := 0\n").unwrap();
        std::fs::write(tmp.join("srcA/Foo/Sibling.lean"), "def sibling := 0\n").unwrap();
        std::fs::write(tmp.join("srcA/Foo/Bar.lean"), "def fromA := 1\n").unwrap();
        std::fs::write(tmp.join("srcB/Foo/Bar.lean"), "import Dep.Base\ndef fromB := 2\n").unwrap();
        std::fs::write(tmp.join("exe1/SharedMain.lean"), "import Dep.Base\ndef main1 := 1\n").unwrap();
        std::fs::write(tmp.join("exe2/SharedMain.lean"), "def main2 := 2\n").unwrap();

        // In `lakefile.lean`: LibB declared first (lower priority), LibA declared second (higher priority);
        // exeFirst declared first, exeSecond declared second. `catalog.libs` and `catalog.exes` store each
        // package's entries reversed (matching `LakeOptions.workspaceMeta`).
        let catalog: WorkspaceCatalog = serde_json::from_value(serde_json::json!({
            "root": "ws",
            "rootBaseName": "ws",
            "libs": [
                {
                    "pkgId": "ws",
                    "pkgBaseName": "ws",
                    "pkgKeyName": "ws",
                    "pkgPrettyName": "ws",
                    "pkgDir": tmp.display().to_string(),
                    "name": "LibA",
                    "srcDir": tmp.join("srcA").display().to_string(),
                    "roots": ["Foo"],
                    "globs": [{"kind": "submodules", "name": "Foo"}],
                    "settings": [["autoImplicit", true]],
                    "leanArgs": ["-DA=1"],
                    "precompile": false,
                    "allowNonModules": true,
                    "requiresModuleSystem": false,
                    "hasNatives": false, "elabOnlyDefault": false
                },
                {
                    "pkgId": "ws",
                    "pkgBaseName": "ws",
                    "pkgKeyName": "ws",
                    "pkgPrettyName": "ws",
                    "pkgDir": tmp.display().to_string(),
                    "name": "LibB",
                    "srcDir": tmp.join("srcB").display().to_string(),
                    "roots": ["Foo"],
                    "globs": [{"kind": "submodules", "name": "Foo"}],
                    "settings": [["autoImplicit", false]],
                    "leanArgs": ["-DB=1"],
                    "precompile": false,
                    "allowNonModules": true,
                    "requiresModuleSystem": false,
                    "hasNatives": true, "elabOnlyDefault": false
                },
                {
                    "pkgId": "dep",
                    "pkgBaseName": "dep",
                    "pkgKeyName": "dep",
                    "pkgPrettyName": "dep",
                    "pkgDir": tmp.join("dep").display().to_string(),
                    "name": "Dep",
                    "srcDir": tmp.join("dep").display().to_string(),
                    "roots": ["Dep"],
                    "globs": [{"kind": "submodules", "name": "Dep"}],
                    "settings": [],
                    "precompile": false,
                    "allowNonModules": true,
                    "requiresModuleSystem": false,
                    "hasNatives": false, "elabOnlyDefault": false
                }
            ],
            "exes": [
                {
                    "pkgBaseName": "ws",
                    "pkgKeyName": "ws",
                    "name": "exeSecond",
                    "file": tmp.join(".lake/build/bin/exeSecond").display().to_string(),
                    "rootSrcStem": tmp.join("exe2/SharedMain").display().to_string(),
                    "root": {
                        "name": "SharedMain",
                        "file": tmp.join("exe2/SharedMain.lean").display().to_string(),
                        "relFile": "exe2/SharedMain.lean",
                        "pkgId": "ws",
                        "pkgBaseName": "ws",
                        "pkgKeyName": "ws",
                        "pkgPrettyName": "ws",
                        "libName": "exeSecond",
                        "settings": [["autoImplicit", true]],
                        "leanArgs": ["-DEXE=2"],
                        "precompile": false,
                        "allowNonModules": true,
                        "requiresModuleSystem": false,
                        "hasNatives": false, "elabOnlyDefault": false
                    }
                },
                {
                    "pkgBaseName": "ws",
                    "pkgKeyName": "ws",
                    "name": "exeFirst",
                    "file": tmp.join(".lake/build/bin/exeFirst").display().to_string(),
                    "rootSrcStem": tmp.join("exe1/SharedMain").display().to_string(),
                    "root": {
                        "name": "SharedMain",
                        "file": tmp.join("exe1/SharedMain.lean").display().to_string(),
                        "relFile": "exe1/SharedMain.lean",
                        "pkgId": "ws",
                        "pkgBaseName": "ws",
                        "pkgKeyName": "ws",
                        "pkgPrettyName": "ws",
                        "libName": "exeFirst",
                        "settings": [["autoImplicit", false]],
                        "leanArgs": ["-DEXE=1"],
                        "precompile": false,
                        "allowNonModules": true,
                        "requiresModuleSystem": false,
                        "hasNatives": false, "elabOnlyDefault": false
                    }
                }
            ],
            "packages": [
                {"baseName": "ws", "keyName": "ws", "defaultTargets": ["LibB"], "customTargets": []},
                {"baseName": "dep", "keyName": "dep", "defaultTargets": ["Dep"], "customTargets": []}
            ],
            "env": [],
            "rootLeanOptions": [],
            "rootLeanArgs": [],
            "moreGlobalServerArgs": [],
            "rootServerOptions": []
        }))
        .unwrap();

        let no_kept = tmp.join("no-dependencies.txt");
        let with_kept = tmp.join("dependencies.txt");
        std::fs::write(&with_kept, "Dep.Base\n").unwrap();

        for kept in [&no_kept, &with_kept] {
            // 1. Explicit lower-priority source file (`srcB/Foo/Bar.lean`) must pick `srcB/Foo/Bar.lean`,
            // LibB's options/args, and LibB's natives — never LibA!
            match resolve_targets_from_catalog(&catalog, &[tmp.join("srcB/Foo/Bar.lean").display().to_string()], kept, &tmp) {
                CatalogResolve::Resolved { plan, .. } => {
                    let bar = plan.modules.iter().find(|m| m.name == "Foo.Bar").expect("Foo.Bar");
                    assert_eq!(bar.file, tmp.join("srcB/Foo/Bar.lean"));
                    assert_eq!(bar.settings.get(), r#"[["autoImplicit",false]]"#);
                    assert_eq!(bar.lean_args, vec!["-DB=1"]);
                    assert!(plan.modules.iter().any(|m| m.name == "Dep.Base"), "srcB/Foo/Bar imports Dep.Base");
                    assert_eq!(plan.natives.len(), 1);
                    assert_eq!(plan.natives[0].library, "LibB");
                }
                _ => panic!("expected srcB/Foo/Bar.lean resolution"),
            }

            // 2. Explicit lower-priority library target (`LibB`) must pick `srcB/Foo/Bar.lean`, LibB options/args & natives.
            match resolve_targets_from_catalog(&catalog, &[String::from("LibB")], kept, &tmp) {
                CatalogResolve::Resolved { plan, .. } => {
                    let bar = plan.modules.iter().find(|m| m.name == "Foo.Bar").expect("Foo.Bar");
                    assert_eq!(bar.file, tmp.join("srcB/Foo/Bar.lean"));
                    assert_eq!(bar.settings.get(), r#"[["autoImplicit",false]]"#);
                    assert_eq!(bar.lean_args, vec!["-DB=1"]);
                    assert_eq!(plan.natives.len(), 1);
                    assert_eq!(plan.natives[0].library, "LibB");
                }
                _ => panic!("expected LibB resolution"),
            }

            // 3. Explicit higher-priority library target (`LibA`) must pick `srcA/Foo/Bar.lean`, LibA options/args & NO natives,
            // even with `dependencies.txt` where LibB comes earlier in `rootModules`.
            match resolve_targets_from_catalog(&catalog, &[String::from("LibA")], kept, &tmp) {
                CatalogResolve::Resolved { plan, .. } => {
                    let bar = plan.modules.iter().find(|m| m.name == "Foo.Bar").expect("Foo.Bar");
                    assert_eq!(bar.file, tmp.join("srcA/Foo/Bar.lean"));
                    assert_eq!(bar.settings.get(), r#"[["autoImplicit",true]]"#);
                    assert_eq!(bar.lean_args, vec!["-DA=1"]);
                    assert!(plan.natives.is_empty());
                }
                _ => panic!("expected LibA resolution"),
            }

            // 4. Plain / `+` ambiguous module name (`Foo.Bar` / `+Foo.Bar`) picks highest-priority LibA (matching Lake).
            for spec in ["Foo.Bar", "+Foo.Bar"] {
                match resolve_targets_from_catalog(&catalog, &[spec.to_owned()], kept, &tmp) {
                    CatalogResolve::Resolved { plan, .. } => {
                        let bar = plan.modules.iter().find(|m| m.name == "Foo.Bar").expect("Foo.Bar");
                        assert_eq!(bar.file, tmp.join("srcA/Foo/Bar.lean"));
                        assert_eq!(bar.settings.get(), r#"[["autoImplicit",true]]"#);
                        assert_eq!(bar.lean_args, vec!["-DA=1"]);
                    }
                    _ => panic!("expected {spec} resolution"),
                }
            }

            // 5. Default targets (`LibB`) must also seed LibB.
            match resolve_targets_from_catalog(&catalog, &[], kept, &tmp) {
                CatalogResolve::Resolved { plan, .. } => {
                    let bar = plan.modules.iter().find(|m| m.name == "Foo.Bar").expect("Foo.Bar");
                    assert_eq!(bar.file, tmp.join("srcB/Foo/Bar.lean"));
                    assert_eq!(bar.settings.get(), r#"[["autoImplicit",false]]"#);
                }
                _ => panic!("expected default target LibB resolution"),
            }
        }

        // 6. Root exe seed order with `dependencies.txt`: `exeFirst` (declared first in `ws.root.leanExes`,
        // imports `Dep.Base`) must be seeded before `exeSecond` (declared second, does NOT import `Dep.Base`).
        // Remove `srcB/Foo/Bar.lean`'s import of `Dep.Base` so `Dep.Base` is kept ONLY if `exeFirst` seeds `SharedMain`.
        std::fs::write(tmp.join("srcB/Foo/Bar.lean"), "def fromB := 2\n").unwrap();
        match resolve_targets_from_catalog(&catalog, &[tmp.join("srcA/Foo/Sibling.lean").display().to_string()], &with_kept, &tmp) {
            CatalogResolve::Resolved { plan, .. } => {
                assert!(
                    plan.modules.iter().any(|m| m.name == "Dep.Base"),
                    "exeFirst must seed SharedMain before exeSecond in rootModules so Dep.Base stays kept"
                );
            }
            _ => panic!("expected sibling resolution with root exe kept check"),
        }

        let _ = std::fs::remove_dir_all(&tmp);
    }

    #[test]
    fn catalog_preserves_path_and_symlink_parity() {
        use super::*;
        let tmp = std::env::temp_dir().join(format!("leap-catalog-parity-{}", std::process::id()));
        let ws = tmp.join("ws");
        let _ = std::fs::remove_dir_all(&tmp);
        std::fs::create_dir_all(ws.join("Lib")).unwrap();
        std::fs::create_dir_all(ws.join("real/deep")).unwrap();
        std::fs::create_dir_all(tmp.join("outside")).unwrap();
        std::fs::write(ws.join("Lib/Foo.lean"), "def foo := 1\n").unwrap();
        std::fs::write(tmp.join("outside/Target.lean"), "def sym := 2\n").unwrap();
        #[cfg(unix)]
        {
            std::os::unix::fs::symlink(ws.join("real/deep"), ws.join("link_dir")).unwrap();
            std::os::unix::fs::symlink(tmp.join("outside/Target.lean"), ws.join("Lib/Sym.lean")).unwrap();
            std::os::unix::fs::symlink(ws.join("Lib/Foo.lean"), ws.join("stray_link.lean")).unwrap();
            std::os::unix::fs::symlink(&ws, tmp.join("ws_link")).unwrap();
        }

        let catalog: WorkspaceCatalog = serde_json::from_value(serde_json::json!({
            "root": "pkg",
            "rootBaseName": "pkg",
            "libs": [{
                "pkgId": "pkg",
                "pkgBaseName": "pkg",
                "pkgKeyName": "pkg",
                "pkgPrettyName": "pkg",
                "pkgDir": ws.display().to_string(),
                "name": "Lib",
                "srcDir": ws.display().to_string(),
                "roots": ["Lib"],
                "globs": [{ "kind": "submodules", "name": "Lib" }],
                "settings": [],
                "leanArgs": [],
                "precompile": false,
                "allowNonModules": true,
                "requiresModuleSystem": false,
                "hasNatives": false, "elabOnlyDefault": false
            }],
            "exes": [],
            "packages": [{ "baseName": "pkg", "keyName": "pkg", "defaultTargets": ["Lib"], "customTargets": [] }],
            "env": [],
            "rootLeanOptions": [],
            "rootLeanArgs": [],
            "moreGlobalServerArgs": [],
            "rootServerOptions": []
        }))
        .unwrap();
        let no_kept = ws.join("no-dependencies.txt");

        // Clean relative path resolves through the catalog.
        assert!(matches!(
            resolve_targets_from_catalog(&catalog, &[String::from("Lib/Foo.lean")], &no_kept, &ws),
            CatalogResolve::Resolved { .. }
        ));

        // `.`, `..`, `//`, and trailing `/` must fall back to LakeOptions (matching Linux `FilePath.normalize`).
        for spec in [
            "./Lib/Foo.lean",
            "Lib/./Foo.lean",
            "Lib//Foo.lean",
            "Lib/Foo.lean/",
            "missing/../Lib/Foo.lean",
            "link_dir/../Lib/Foo.lean",
        ] {
            assert!(
                matches!(
                    resolve_targets_from_catalog(&catalog, &[String::from(spec)], &no_kept, &ws),
                    CatalogResolve::Fallback
                ),
                "expected Fallback for {spec}"
            );
        }

        #[cfg(unix)]
        {
            // Symlinked file inside library resolves lexically to `Lib.Sym`, not its outside target.
            match resolve_targets_from_catalog(&catalog, &[String::from("Lib/Sym.lean")], &no_kept, &ws) {
                CatalogResolve::Resolved { plan, .. } => {
                    assert_eq!(plan.targets[0].target, "Lib.Sym");
                    assert_eq!(plan.modules[0].file, ws.join("Lib/Sym.lean"));
                }
                _ => panic!("expected Lib/Sym.lean to resolve lexically to Lib.Sym"),
            }
            // Symlink inside workspace root outside every library must NOT canonicalize to `Lib.Foo`.
            assert!(matches!(
                resolve_targets_from_catalog(&catalog, &[String::from("stray_link.lean")], &no_kept, &ws),
                CatalogResolve::Fallback
            ));
            // Path through an external symlinked workspace root resolves via `canonicalize` and records `real_paths`.
            let ext_spec = tmp.join("ws_link/Lib/Foo.lean");
            match resolve_targets_from_catalog(&catalog, &[ext_spec.display().to_string()], &no_kept, &ws) {
                CatalogResolve::Resolved { plan, real_paths, .. } => {
                    assert_eq!(plan.targets[0].target, "Lib.Foo");
                    assert!(real_paths.contains(&ext_spec));
                }
                _ => panic!("expected external symlinked workspace path to resolve"),
            }
        }

        // A library whose `srcDir` contains `..` or `.` segments must also fall back.
        let mut dotdot_catalog = catalog.clone();
        dotdot_catalog.libs[0].src_dir = ws.join("real/../Lib");
        assert!(matches!(
            resolve_targets_from_catalog(&dotdot_catalog, &[String::from("Lib/Foo.lean")], &no_kept, &ws),
            CatalogResolve::Fallback
        ));

        let _ = std::fs::remove_dir_all(&tmp);
    }

    #[test]
    fn dependencies_order_is_canonical_across_input_orders() {
        use super::Plan;
        let mk_mod = |name: &str, pkg: &str, imps: &[&str]| {
            serde_json::json!({
                "name": name,
                "file": format!("{name}.lean"),
                "package": pkg,
                "module": false,
                "imports": imps.iter().map(|&m| serde_json::json!({
                    "module": m,
                    "isExported": false,
                    "importAll": false,
                    "isMeta": false,
                })).collect::<Vec<_>>(),
                "settings": [],
                "precompile": false,
            })
        };
        let make_plan = |mods: Vec<serde_json::Value>| -> Plan {
            serde_json::from_value(serde_json::json!({
                "root": "root",
                "targets": [],
                "modules": mods,
                "env": [],
                "natives": [],
            }))
            .expect("valid test plan")
        };
        let p1 = make_plan(vec![
            mk_mod("Dep.Z", "dep", &[]),
            mk_mod("Dep.A", "dep", &[]),
            mk_mod("Dep.M", "dep", &["Dep.Z"]),
            mk_mod("Root.One", "root", &["Dep.M", "Dep.A"]),
        ]);
        let p2 = make_plan(vec![
            mk_mod("Dep.A", "dep", &[]),
            mk_mod("Dep.Z", "dep", &[]),
            mk_mod("Dep.M", "dep", &["Dep.Z"]),
            mk_mod("Root.Two", "root", &["Dep.A", "Dep.M"]),
        ]);
        let d1: Vec<&str> = p1.dependencies().into_iter().map(|m| m.name.as_str()).collect();
        let d2: Vec<&str> = p2.dependencies().into_iter().map(|m| m.name.as_str()).collect();
        assert_eq!(d1, vec!["Dep.A", "Dep.Z", "Dep.M"]);
        assert_eq!(d1, d2);

        // Verify compact binary Plan round-trip preserves JSON equivalence, including NativeFiles
        // with empty hash/inputs (which serde `skip_serializing_if` would omit under positional bincode).
        let mut p1_with_natives = p1.clone();
        p1_with_natives.native_files = Some(vec![super::NativeFile {
            package: "pkg".into(),
            library: "lib".into(),
            modules: vec!["Dep.A".into()],
            file: None,
            hash: String::new(),
            inputs: Vec::new(),
        }]);
        // The CLI reloads the run plan to pack dependencies after a streamed build.
        let module = &mut p1_with_natives.modules[2];
        module.module = true;
        module.precompile = true;
        module.olean = Some("Dep/M.olean".into());
        module.warnings = vec!["module warning".into()];
        module.lean_args = vec!["-Dpp.universes=true".into()];
        module.weak_lean_args = vec!["-Dpp.all=true".into()];
        module.server_options = Some(serde_json::from_str(r#"[["pp.all", true]]"#).unwrap());
        module.skip_stock_olean = true;
        module.cli_defines = vec![("pp.proofs".into(), "false".into())];
        module.raw_lean = true;
        module.by_src_owner = true;
        let bin = p1_with_natives.to_bin();
        let rt = Plan::from_bin(&bin).expect("decode binary plan with empty native file fields");
        assert_eq!(
            serde_json::to_vec(&p1_with_natives).unwrap(),
            serde_json::to_vec(&rt).unwrap(),
            "binary plan round-trip must preserve all fields"
        );
    }

    #[test]
    fn resolve_targets_from_catalog_captures_headers_dirs_and_kept_for_snapshot_invalidation() {
        use super::{CatalogResolve, WorkspaceCatalog, resolve_targets_from_catalog};
        use crate::build::plan_cache;
        use lean_rt::prims::io::Observed;
        use std::collections::HashSet;

        let root = std::env::temp_dir().join(format!(
            "leap-plan-capture-test-{}",
            std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().as_nanos()
        ));
        let _ = std::fs::remove_dir_all(&root);
        std::fs::create_dir_all(root.join("App")).unwrap();
        std::fs::create_dir_all(root.join("dep/Dep")).unwrap();
        std::fs::write(root.join("App/Main.lean"), "import Dep.A\n").unwrap();
        std::fs::write(root.join("dep/Dep/A.lean"), "def a := 1\n").unwrap();
        std::fs::write(root.join("dep/Dep/B.lean"), "def b := 2\n").unwrap();
        std::fs::write(root.join("lakefile.toml"), "name = \"app\"\n").unwrap();

        let catalog: WorkspaceCatalog = serde_json::from_value(serde_json::json!({
            "root": "app",
            "rootBaseName": "app",
            "libs": [
                {
                    "name": "App", "pkgBaseName": "app", "pkgKeyName": "app", "pkgPrettyName": "app", "pkgId": "app",
                    "pkgDir": root.to_str().unwrap(), "srcDir": root.to_str().unwrap(),
                    "roots": ["App"],
                    "globs": [{"kind": "submodules", "name": "App"}],
                    "settings": [], "precompile": false, "allowNonModules": true,
                    "requiresModuleSystem": false, "hasNatives": false, "elabOnlyDefault": false
                },
                {
                    "name": "Dep", "pkgBaseName": "dep", "pkgKeyName": "dep", "pkgPrettyName": "dep", "pkgId": "dep",
                    "pkgDir": root.join("dep").to_str().unwrap(), "srcDir": root.join("dep").to_str().unwrap(),
                    "roots": ["Dep"],
                    "globs": [{"kind": "submodules", "name": "Dep"}],
                    "settings": [], "precompile": false, "allowNonModules": true,
                    "requiresModuleSystem": false, "hasNatives": false, "elabOnlyDefault": false
                }
            ],
            "exes": [],
            "packages": [
                {"keyName": "app", "baseName": "app", "defaultTargets": ["App"], "customTargets": []},
                {"keyName": "dep", "baseName": "dep", "defaultTargets": ["Dep"], "customTargets": []}
            ],
            "env": []
        }))
        .unwrap();

        let mut base_obs = Observed::default();
        base_obs.read.insert(root.join("lakefile.toml"));
        let base_snap = plan_cache::snapshot_value(&base_obs, &[]).unwrap();

        let kept = root.join(".lake/leap/dependencies.txt");
        std::fs::create_dir_all(kept.parent().unwrap()).unwrap();
        let CatalogResolve::Resolved {
            plan,
            plan_bytes,
            mut scanned,
            listed_dirs,
            checked_paths,
            real_paths,
        } = resolve_targets_from_catalog(&catalog, &[], &kept, &root)
        else {
            panic!("expected CatalogResolve::Resolved");
        };

        // Simulate concurrent edits after resolution and before snapshot persistence:
        // 1) App/Main.lean adds import Dep.B
        // 2) App/New.lean is added to the globbed App/ directory
        // 3) lakefile.toml changes
        std::fs::write(root.join("App/Main.lean"), "import Dep.A\nimport Dep.B\n").unwrap();
        std::fs::write(root.join("App/New.lean"), "def n := 3\n").unwrap();
        std::fs::write(root.join("lakefile.toml"), "name = \"app2\"\n").unwrap();

        let mut obs = base_obs.clone();
        obs.read.insert(kept.clone());
        obs.stat.insert(kept.clone());
        for f in &scanned.files {
            obs.read.insert(f.clone());
            obs.real.insert(f.clone());
        }
        for d in listed_dirs {
            obs.listed.insert(d);
        }
        for p in checked_paths {
            obs.stat.insert(p.clone());
            obs.lstat.insert(p);
        }
        for p in real_paths {
            obs.real.insert(p);
        }
        let source_set: HashSet<&std::path::Path> = plan
            .modules
            .iter()
            .map(|m| m.file.as_path())
            .chain(scanned.files.iter().map(std::path::PathBuf::as_path))
            .collect();
        let snap = plan_cache::snapshot_captured(
            &obs,
            &source_set,
            Some(scanned.taken),
            &mut scanned.captured,
            Some((&base_obs, &base_snap)),
            &[],
        )
        .unwrap();
        let entry = root.join(".lake/leap/plans/test-entry");
        let plan_hash = *blake3::hash(&plan_bytes).as_bytes();
        assert!(plan_cache::store_snapshot_in_context(&entry, None, &plan_bytes, &obs, &snap));

        // Writing dependencies.txt and refreshing must NOT absorb any of the 3 concurrent edits.
        std::fs::write(&kept, b"Dep.A\n").unwrap();
        plan_cache::refresh_file(&entry, &kept, b"Dep.A\n", Some(&plan_hash));
        assert!(plan_cache::lookup(&entry, &[]).is_none(), "concurrent edits must invalidate");

        // Revert all 3 edits one by one: lookup stays None until all 3 match.
        std::fs::write(root.join("App/Main.lean"), "import Dep.A\n").unwrap();
        assert!(plan_cache::lookup(&entry, &[]).is_none(), "App/New.lean and lakefile.toml still differ");
        std::fs::remove_file(root.join("App/New.lean")).unwrap();
        assert!(plan_cache::lookup(&entry, &[]).is_none(), "lakefile.toml still differs");
        std::fs::write(root.join("lakefile.toml"), "name = \"app\"\n").unwrap();
        assert!(plan_cache::lookup(&entry, &[]).is_some(), "clean state with refreshed dependencies.txt must hit");

        // Changing dependencies.txt content afterwards must invalidate.
        std::fs::write(&kept, b"Dep.A\nDep.B\n").unwrap();
        assert!(plan_cache::lookup(&entry, &[]).is_none(), "dependencies.txt content change must invalidate");

        let _ = std::fs::remove_dir_all(&root);
    }

    #[test]
    fn resolve_from_meta_uses_kept_text_without_absorbing_concurrent_dependencies_file() {
        use super::{WorkspaceMeta, resolve_from_meta};
        use crate::build::plan_cache;
        use lean_rt::prims::io::Observed;
        use std::collections::HashSet;

        let root = std::env::temp_dir().join(format!(
            "leap-meta-kept-race-{}",
            std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().as_nanos()
        ));
        let _ = std::fs::remove_dir_all(&root);
        std::fs::create_dir_all(root.join("App")).unwrap();
        std::fs::create_dir_all(root.join(".lake/leap")).unwrap();
        std::fs::write(root.join("App/Main.lean"), "def mainVal := 1\n").unwrap();
        let kept = root.join(".lake/leap/dependencies.txt");

        // LakeOptions saw dependencies.txt as missing (keptChecked = true, keptText = null) and emitted no rootModules.
        // Before Rust runs resolve_from_meta, a concurrent build creates dependencies.txt on disk!
        std::fs::write(&kept, b"SomeDep\n").unwrap();

        let meta: WorkspaceMeta = serde_json::from_value(serde_json::json!({
            "root": "app",
            "rootBaseName": "app",
            "targets": [],
            "seedModules": [{
                "name": "App.Main",
                "file": root.join("App/Main.lean").to_str().unwrap(),
                "relFile": "App/Main.lean",
                "pkgId": "app",
                "pkgBaseName": "app",
                "pkgKeyName": "app",
                "pkgPrettyName": "app",
                "libName": "App",
                "settings": [],
                "precompile": false,
                "allowNonModules": true,
                "requiresModuleSystem": false,
                "hasNatives": false,
                "elabOnlyDefault": false
            }],
            "rootModules": [],
            "libs": [{
                "name": "App", "pkgBaseName": "app", "pkgKeyName": "app", "pkgPrettyName": "app", "pkgId": "app",
                "pkgDir": root.to_str().unwrap(), "srcDir": root.to_str().unwrap(),
                "roots": ["App"],
                "globs": [{"kind": "submodules", "name": "App"}],
                "settings": [], "precompile": false, "allowNonModules": true,
                "requiresModuleSystem": false, "hasNatives": false, "elabOnlyDefault": false
            }],
            "exes": [],
            "packages": [{"keyName": "app", "baseName": "app", "defaultTargets": ["App"], "customTargets": []}],
            "env": [],
            "keptChecked": true,
            "keptText": null
        }))
        .unwrap();

        let (plan, mut scanned) = resolve_from_meta(meta, &kept, &root).unwrap();
        let plan_bytes = serde_json::to_vec(&plan).unwrap();
        let mut obs = Observed::default();
        obs.read.insert(kept.clone());
        obs.stat.insert(kept.clone());
        for f in &scanned.files {
            obs.read.insert(f.clone());
            obs.real.insert(f.clone());
        }
        let sources: HashSet<&std::path::Path> = plan
            .modules
            .iter()
            .map(|m| m.file.as_path())
            .chain(scanned.files.iter().map(std::path::PathBuf::as_path))
            .collect();
        let snap = plan_cache::snapshot_captured(
            &obs,
            &sources,
            Some(scanned.taken),
            &mut scanned.captured,
            None,
            &[],
        )
        .unwrap();
        let entry = root.join(".lake/leap/plans/test-kept-race");
        assert!(plan_cache::store_snapshot_in_context(&entry, None, &plan_bytes, &obs, &snap));

        // Snapshot recorded Missing for dependencies.txt (matching LakeOptions), so lookup against the concurrent file must miss!
        assert!(
            plan_cache::lookup(&entry, &[]).is_none(),
            "concurrent dependencies.txt creation between LakeOptions and resolve_from_meta must invalidate"
        );
        let _ = std::fs::remove_dir_all(&root);
    }

    #[test]
    fn plan_bin_round_trips_standalone_natives() {
        use super::{Natives, Plan, StandaloneNativePkg};
        use std::path::PathBuf;
        let s_empty = StandaloneNativePkg {
            dir: PathBuf::from("/tmp/pkg-a"),
            rel_config_file: "lakefile.lean".into(),
            lake_opts: Vec::new(),
        };
        let s_opts = StandaloneNativePkg {
            dir: PathBuf::from("/tmp/pkg-b"),
            rel_config_file: "lakefile.lean".into(),
            lake_opts: vec![("errorOnBuild".into(), "msg".into())],
        };
        let plan = Plan {
            root: Some("ws".into()),
            targets: Vec::new(),
            modules: Vec::new(),
            env: Vec::new(),
            natives: vec![
                Natives { package: "a".into(), library: "LA".into(), modules: vec!["A".into()], standalone: None },
                Natives { package: "b".into(), library: "LB".into(), modules: vec!["B".into()], standalone: Some(s_empty.clone()) },
                Natives { package: "c".into(), library: "LC".into(), modules: vec!["C".into()], standalone: Some(s_opts.clone()) },
            ],
            leap_only: false,
            olean_only: false,
            custom_targets: Vec::new(),
            elab_only_targets: Vec::new(),
            native_files: None,
            root_lean_options: None,
            root_lean_args: Vec::new(),
            more_global_server_args: Vec::new(),
            root_server_options: None,
            source_hash: None,
        };
        let decoded = Plan::from_bin(&plan.to_bin()).expect("Plan::from_bin must round-trip standalone natives");
        assert_eq!(decoded.natives.len(), 3);
        assert_eq!(decoded.natives[0].standalone, None);
        assert_eq!(decoded.natives[1].standalone, Some(s_empty));
        assert_eq!(decoded.natives[2].standalone, Some(s_opts));
    }

    #[test]
    fn run_plan_bin_preserves_precomputed_native_keys_and_settings_for_filters() {
        use super::{Import, Module, NativeFile, Natives, Plan};
        use serde_json::value::RawValue;
        use std::path::PathBuf;

        let raw = || RawValue::from_string("[]".into()).unwrap();
        let dep_mod = Module {
            name: "Dep.Native".into(),
            file: PathBuf::from("/tmp/Dep/Native.lean"),
            package: Some("dep".into()),
            module: false,
            imports: Vec::new(),
            settings: raw(),
            precompile: false,
            warnings: Vec::new(),
            olean: None,
            lean_args: Vec::new(),
            weak_lean_args: Vec::new(),
            server_options: None,
            skip_stock_olean: false,
            cli_defines: Vec::new(),
            raw_lean: false,
            by_src_owner: false,
        };
        let leaf_mod = Module {
            name: "Ws.Leaf".into(),
            file: PathBuf::from("/tmp/Ws/Leaf.lean"),
            package: Some("ws".into()),
            module: false,
            imports: vec![Import { module: "Dep.Native".into(), import_all: false, is_exported: true, is_meta: false }],
            settings: raw(),
            precompile: false,
            warnings: Vec::new(),
            olean: None,
            lean_args: Vec::new(),
            weak_lean_args: Vec::new(),
            server_options: None,
            skip_stock_olean: false,
            cli_defines: Vec::new(),
            raw_lean: false,
            by_src_owner: false,
        };
        let native_row = NativeFile {
            package: "dep".into(),
            library: "DepNative".into(),
            modules: vec!["Dep.Native".into()],
            file: None,
            hash: String::new(),
            inputs: Vec::new(),
        };
        let full = Plan {
            root: Some("ws".into()),
            targets: Vec::new(),
            modules: vec![dep_mod, leaf_mod.clone()],
            env: Vec::new(),
            natives: vec![Natives {
                package: "dep".into(),
                library: "DepNative".into(),
                modules: vec!["Dep.Native".into()],
                standalone: None,
            }],
            leap_only: false,
            olean_only: false,
            custom_targets: Vec::new(),
            elab_only_targets: Vec::new(),
            native_files: Some(vec![native_row]),
            root_lean_options: None,
            root_lean_args: Vec::new(),
            more_global_server_args: Vec::new(),
            root_server_options: None,
            source_hash: None,
        };
        let full_resolved = full.resolve_natives_for_run(std::path::Path::new("/tmp/full.bin"));
        assert!(full_resolved.fingerprints.contains_key("Ws.Leaf"));

        // Trimmed run plan drops `Dep.Native` (already in build_base) but carries `Ws.Leaf`'s precomputed key
        // and preserves `Dep.Native` in `precompiled_deps` when precompiled.
        let mut dep_pre = full.modules[0].clone();
        dep_pre.precompile = true;
        let mut full_pre = full.clone();
        full_pre.modules[0] = dep_pre;
        let mut trimmed = full_pre.clone();
        trimmed.modules = vec![leaf_mod];
        let kept_keys: std::collections::HashMap<String, String> = full_resolved
            .fingerprints
            .iter()
            .filter(|(k, _)| k.as_str() == "Ws.Leaf")
            .map(|(k, v)| (k.clone(), v.clone()))
            .collect();
        let precompiled_deps = vec!["Dep.Native".to_owned()];
        let bytes = trimmed.to_run_bin(Some(&kept_keys), &precompiled_deps);
        let (decoded, meta) = Plan::from_run_bin(&bytes).expect("decode LPRN0002");
        assert_eq!(decoded.modules.len(), 1);
        assert_eq!(decoded.precompiled_modules(&meta.precompiled_deps), vec!["Dep.Native".to_owned()]);
        assert_eq!(full_pre.precompiled_modules(&[]), vec!["Dep.Native".to_owned()]);
        let resolved = decoded.resolve_natives_for_run_with(std::path::Path::new("/tmp/trimmed.bin"), meta.native_keys);
        assert_eq!(resolved.fingerprints.get("Ws.Leaf"), full_resolved.fingerprints.get("Ws.Leaf"));

        // `settings_for` includes only requested buildable modules, independent of `precompiled_modules`.
        let keep: rustc_hash::FxHashSet<&str> = ["Ws.Leaf"].into_iter().collect();
        let filtered = full_pre.settings_for(&keep);
        assert_eq!(filtered.len(), 1);
        assert!(filtered.contains_key("Ws.Leaf"));
        assert!(!filtered.contains_key("Dep.Native"));
    }

    #[test]
    fn find_ws_lib_by_src_fast_prefix_matches_fallback() {
        use super::{GlobMeta, LibMeta, ParsedLib, find_ws_lib_by_src};
        use serde_json::value::RawValue;
        use std::path::{Path, PathBuf};

        let make_lib = |name: &str, src_dir: &str, root: &str| LibMeta {
            pkg_id: None,
            pkg_base_name: name.into(),
            pkg_key_name: name.into(),
            pkg_pretty_name: name.into(),
            pkg_dir: "/ws".into(),
            name: name.into(),
            src_dir: PathBuf::from(src_dir),
            roots: vec![root.into()],
            globs: vec![GlobMeta { kind: "andSubmodules".into(), name: root.into() }],
            settings: RawValue::from_string("[]".into()).unwrap(),
            lean_args: Vec::new(),
            weak_lean_args: Vec::new(),
            server_options: None,
            precompile: false,
            allow_non_modules: true,
            requires_module_system: false,
            has_natives: false,
            elab_only_default: false,
        };
        let cwd = Path::new("/ws");
        let libs = vec![
            make_lib("pkg", "/ws/pkg", "Pkg"),
            make_lib("pkg2", "pkg2/./src", "Pkg2"),
            make_lib("rootlib", "/", "RootMod"),
        ];
        let fast: Vec<ParsedLib<'_>> = libs.iter().map(|l| ParsedLib::new_in(l, cwd)).collect();
        let slow: Vec<ParsedLib<'_>> = libs.iter().map(ParsedLib::new).collect();
        for p in [
            "/ws/pkg/Pkg.lean",
            "/ws/pkg/Pkg/Sub/Mod.lean",
            "/ws/pkg2/src/Pkg2/A.lean",
            "/ws/pkg2/Pkg.lean",
            "/ws/pkg/.lean",
            "/ws/pkg/Pkg/../Pkg/A.lean",
            "/ws/pkg//Pkg/A.lean",
            "/ws/pkg/./Pkg/A.lean",
            "/RootMod/Top.lean",
            "/ws/pkg/Other.lean",
            "/ws/pkg/Pkg.txt",
        ] {
            let path = Path::new(p);
            assert_eq!(find_ws_lib_by_src(path, &fast, cwd), find_ws_lib_by_src(path, &slow, cwd), "path={p}");
        }
    }
}
