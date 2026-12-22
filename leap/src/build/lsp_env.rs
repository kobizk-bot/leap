//! Single-module incremental elaboration session for the LSP file worker (`leap-elab lsp-worker`).
//!
//! Reuses the file-build driver's dependency snapshot, kernel bootstrap image, parser tables,
//! and command elaboration loop, adding per-command `CommandSnapshot` checkpoints and
//! Option A kernel rollback (`rollback_module` + `begin_module` + prefix re-submit) so edits
//! re-elaborate only from the first changed command onward.
#![forbid(unsafe_code)]
use std::sync::Arc;
use super::artifacts::Artifacts;
use super::checkpoint;
use super::deps::DependencySet;
use super::driver::{
    self, CommandParser, Cx, Lent, SET_DATA, SET_PARTIAL_AXIOMS, SET_UNEXPOSED_DEFS, Stages, apply_parser_effects,
    deps_snapshot_with_progress, enter_module, install_dependencies, lean_exception, message,
    prepare_dependencies, submit_declarations, visible_renames,
};
use super::layout::Layout;
use super::plan;
use crate::artifact::Hash;
use crate::elab::app::CommandElabSnapshot;
use crate::elab::lean_meta::{self, FrontendLinterCheckpoint};
use crate::elab::log::{Message as LogMessage, Severity};
use crate::lsp::file_map::{FileMap, first_diff_pos};
use crate::lsp::protocol::{
    DiagnosticSeverity, LeanDiagnostic, LeanDiagnosticTag, Range,
};
use crate::name::Name;
use crate::parse::module::{Frontend, Mark as FileMark, Saved as FrontendSaved};
use crate::parse::parsers::{AliasInfo, Parsers, Src};
use crate::parse::state::{Entry as ParserEntry, Export as ParserExport};
use rustc_hash::{FxHashMap, FxHashSet};
use std::path::{Path, PathBuf};
use std::rc::Rc;

/// Inputs needed to initialize an incremental LSP session for one open Lean file.
#[derive(serde::Serialize, serde::Deserialize)]
pub(crate) struct SessionConfig {
    /// Dependency set directory containing the file's imports (`.lake/leap/set` or toolchain set).
    pub set_dir: PathBuf,
    /// Document URI (`file:///...` or `untitled:...`).
    pub uri: String,
    /// Absolute path of the open file (or synthetic path for untitled buffers).
    pub file_path: PathBuf,
    /// Lean module name for this file (e.g. `CompPoly.Fields.BabyBear.Basic` or `_untitled`).
    pub module_name: String,
    /// Resolved Lake module settings JSON (as `Plan::settings()` produces), if in a Lake workspace.
    pub settings: Option<String>,
    /// Native shared libraries for precompiled modules (`Plan::native_files`), if any.
    pub natives: std::collections::HashMap<String, PathBuf>,
    /// Precompiled module names from the Lake plan.
    pub precompiled: Vec<String>,
    /// Whether the LSP client supports `isSilent` diagnostics.
    pub silent_diagnostic_support: bool,
    /// Raw `InitializeParams` JSON forwarded from the client (for `LeapServer`).
    pub init_params_json: String,
    /// Whether the client advertises `initializationOptions.hasWidgets`.
    pub has_widgets: bool,
}

/// Events streamed by `LspSession::elaborate` back to the worker loop.
pub(crate) enum ElaborateEvent {
    Progress { start_byte: usize, end_byte: usize },
    Diagnostics { diagnostics: Vec<LeanDiagnostic>, is_incremental: bool },
    Fatal { diagnostics: Vec<LeanDiagnostic> },
}

/// Interactive work serviced cooperatively between commands during `LspSession::elaborate`.
pub(crate) enum CooperativeAction {
    Request { id: crate::lsp::jsonrpc::RequestId, method: String, params_json: String },
    RpcKeepAlive(String),
    RpcRelease(String),
}

/// Result of elaborating a document version.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum ElaborateOutcome {
    Done {
        reused_commands: usize,
        elaborated_commands: usize,
        kernel_resubmitted: usize,
    },
    Cancelled,
    /// The file's header (`module` / `prelude` / `import`s) changed; watchdog must restart the worker.
    HeaderChanged,
    /// A header or internal failure stopped this document version. Fatal diagnostics were emitted.
    Fatal,
}

/// `LEAP_LOG_STARTUP`: the wall time of an LSP startup phase on stderr.
pub(crate) fn lsp_phase(name: &str) {
    use std::sync::Mutex;
    static LAST: Mutex<Option<std::time::Instant>> = Mutex::new(None);
    if std::env::var_os("LEAP_LOG_STARTUP").is_none() { return; }
    let now = std::time::Instant::now();
    let mut last = LAST.lock().unwrap();
    let ms = last.map_or(0, |l| now.duration_since(l).as_millis());
    *last = Some(now);
    eprintln!("lsp phase {name}: {ms} ms");
}

/// Snapshot captured at a command boundary (index 0 = post-header, index i+1 = after command i).
struct CommandSnapshot {
    /// Byte offset where the command ended (including trailing whitespace: `fe.file.pos`).
    raw_end: usize,
    /// Byte offset where the command's last token ended (`stx.tail_pos()`), or `raw_end` for post-header.
    token_end: usize,
    elab: CommandElabSnapshot,
    linters: FrontendLinterCheckpoint,
    kernel: Option<crate::kernel::worker::KernelCommandCheckpoint>,
    fe_saved: FrontendSaved,
    file_mark: FileMark,
    parser_entries_len: usize,
    registered_parser_decls_len: usize,
    consts_len: usize,
    /// Diagnostics emitted by this command (or header diagnostics for snapshot 0).
    diagnostics: Vec<LeanDiagnostic>,
    /// The command's frozen input, shared by interactive queries and reference scans.
    snap_input: Option<lean_meta::EditorInput>,
    /// Cached `(Lsp.ModuleRefs × Server.Decls)` extracted from `snap_input` for incremental `collect_module_refs`.
    cached_refs: Option<lean_rt::obj::Obj>,
    /// Cached `Widget.InteractiveDiagnostic` objects for this command (preserves RPC identity across edits below).
    interactive_diags: Vec<lean_rt::obj::Obj>,
}

impl CommandSnapshot {
    fn input(&mut self, e: &mut crate::elab::Elab<crate::meta::Meta>) -> Option<lean_rt::obj::Obj> {
        self.snap_input.as_mut()?.read(e).ok()
    }
}

#[derive(Clone, PartialEq, Eq)]
struct ParsedHeaderKey {
    is_module: bool,
    imports: Vec<(String, bool, bool, bool)>,
}

impl ParsedHeaderKey {
    fn from_imports(is_module: bool, imports: &[plan::Import]) -> Self {
        Self {
            is_module,
            imports: imports
                .iter()
                .map(|i| (i.module.clone(), i.import_all, i.is_exported, i.is_meta))
                .collect(),
        }
    }
}

/// Long-lived incremental elaboration session inside one `lsp-worker` process.
pub(crate) struct LspSession {
    cx: Cx,
    fe: Lent<Frontend>,
    aliases: Arc<FxHashMap<Name, AliasInfo>>,
    native_module: crate::kernel::worker::NativeModule,
    consts: Vec<crate::env::Const>,
    parser_entries: Vec<(Option<Name>, ParserEntry)>,
    registered_parser_decls: Vec<Name>,
    snapshots: Vec<CommandSnapshot>,
    header_key: ParsedHeaderKey,
    header_end: usize,
    last_text: String,
    uri: String,
    module_name: String,
    doc_version: i64,
    file_path_str: String,
    silent_diagnostic_support: bool,
    has_widgets: bool,
    init_params_obj: Option<lean_rt::obj::Obj>,
    lean_file_map: Option<lean_rt::obj::Obj>,
    sticky_messages: Vec<String>,
    cached_doc: Option<lean_rt::obj::Obj>,
    /// Temporary working directory (persisted terms backing file), cleaned up on drop.
    work_dir: PathBuf,
    /// Where the template the session's worker was forked from takes what the worker learned.
    learned_dir: PathBuf,
    /// Shared reader lease on the workspace dependency set keeping restored artifacts unpruned while open.
    #[allow(dead_code)]
    set_reader_lease: Option<super::deps::SetLock>,
    /// Cache lease on a preloaded workspace-prefix kernel image when `LspSession::enter` reused one.
    #[allow(dead_code)]
    ws_kernel_lease: Option<std::fs::File>,
}

impl Drop for LspSession {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.work_dir);
    }
}

/// The layer of a set of layers `layers` a module at `target` (its place in the set, none for one it lacks) builds
/// over: the base layer (the dependency set the workspace's own modules were built over), or the toolchain's below it,
/// so that every module of a layer shares that layer's snapshot.
fn layer_split(layers: super::deps::Layers, target: Option<usize>) -> usize {
    if target.is_some_and(|i| i < layers.base) { layers.toolchain } else { layers.base }
}

/// The base of a file's session in its dependency set: what a template of workers over that set loads.
#[derive(Clone, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub(crate) enum BaseOf {
    /// The set's first modules, this many: the layer the file builds over ([`layer_split`]), which the set's modules
    /// after it were built over.
    Layer(usize),
    /// The set's modules but these: a file and the modules of the set that import it, when the set's modules after
    /// its layer were not all built over it (a set of several batches).
    Excluding(Vec<String>),
}

/// The base `of` of the dependency set `set`, and the set's modules after it (none for [`BaseOf::Excluding`]).
fn base_set(mut set: DependencySet, of: &BaseOf) -> (DependencySet, Vec<super::deps::Module>) {
    match of {
        BaseOf::Layer(prefix_len) => {
            let suffix = set.modules.split_off(*prefix_len);
            // The prefix is a layer over the toolchain's, whose layers below it stay.
            set.layers = set.layers.map(|l| super::deps::Layers { toolchain: l.toolchain, base: *prefix_len });
            (set, suffix)
        }
        BaseOf::Excluding(excluded) => {
            set.modules.retain(|m| !excluded.contains(&m.header.module));
            (set, Vec::new())
        }
    }
}

/// Partition `set` for the session of `target_module` importing `direct_imports`: its base ([`BaseOf`]), the strict
/// transitive import closure of `direct_imports` among the set's modules after the base (which the session restores),
/// and the others of them.
fn partition_dependency_set(
    set: DependencySet,
    target_module: &str,
    direct_imports: &[plan::Import],
) -> Result<(DependencySet, BaseOf, Vec<super::deps::Module>, Vec<super::deps::Module>), Vec<String>> {
    let all_index: FxHashMap<String, usize> = set
        .modules
        .iter()
        .enumerate()
        .map(|(i, m)| (m.header.module.clone(), i))
        .collect();

    let missing: Vec<String> = direct_imports.iter().filter(|i| !all_index.contains_key(&i.module)).map(|i| i.module.clone()).collect();
    if !missing.is_empty() {
        return Err(missing);
    }

    // The layer `target_module` builds over, which keeps all of the toolchain in `base` so builtin parser
    // initializers are always present and its snapshot is reused.
    let prefix_len = match set.layers {
        Some(layers) => layer_split(layers, all_index.get(target_module).copied()),
        None => all_index.get(target_module).copied().unwrap_or(set.modules.len()),
    };
    let prefix_hashes: FxHashMap<&str, Hash> = set.modules[..prefix_len].iter().map(|m| (m.header.module.as_str(), m.hash)).collect();
    let suffix = &set.modules[prefix_len..];

    // Collect the strict transitive import closure of `direct_imports` that lives in `suffix`.
    let suffix_map: FxHashMap<&str, usize> = suffix.iter().enumerate().map(|(i, m)| (m.header.module.as_str(), i)).collect();
    let mut needed = vec![false; suffix.len()];
    let mut stack: Vec<usize> = Vec::new();
    for imp in direct_imports {
        if let Some(&idx) = suffix_map.get(imp.module.as_str())
            && !needed[idx]
        {
            needed[idx] = true;
            stack.push(idx);
        }
    }
    while let Some(idx) = stack.pop() {
        for dep in &suffix[idx].header.direct {
            if let Some(&j) = suffix_map.get(dep.module.as_str())
                && !needed[j]
            {
                needed[j] = true;
                stack.push(j);
            }
        }
    }

    // If every needed module in `suffix` was built over the prefix (`deps::Module::built_over`), the session restores
    // them over the prefix, which every file of the workspace shares. Otherwise (e.g. multi-batch `.lake/leap/set`),
    // the base is all of the set but `target_module` and the modules that transitively import it.
    let compatible = suffix.iter().enumerate().all(|(i, m)| !needed[i] || m.built_over(&prefix_hashes));
    let of = if compatible {
        BaseOf::Layer(prefix_len)
    } else {
        let mut exclude: FxHashSet<String> = FxHashSet::default();
        exclude.insert(target_module.to_owned());
        for m in suffix {
            if exclude.contains(&m.header.module) || m.header.direct.iter().any(|d| exclude.contains(&d.module)) {
                exclude.insert(m.header.module.clone());
            }
        }
        let mut excluded: Vec<String> = exclude.into_iter().collect();
        excluded.sort();
        BaseOf::Excluding(excluded)
    };
    let (base, suffix) = base_set(set, &of);
    let (extra, rest): (Vec<_>, Vec<_>) = suffix.into_iter().enumerate().partition(|(i, _)| needed[*i]);
    Ok((base, of, extra.into_iter().map(|(_, m)| m).collect(), rest.into_iter().map(|(_, m)| m).collect()))
}

/// The fatal error of a file importing the modules `missing`, which its dependency set lacks.
fn unknown_imports(missing: Vec<String>) -> (usize, String) {
    let first = &missing[0];
    let path = first.replace('.', "/");
    (0, format!("unknown module prefix '{first}'\n\nNo directory '{path}' or file '{path}.olean' in the search path entries"))
}

/// Build a single-module `Layout` over `base` + `extra` + `target_module`.
fn build_session_layout(
    base: &DependencySet,
    extra: &[super::deps::Module],
    extra_is_module: &[bool],
    target_module: &str,
    target_file: &Path,
    is_module: bool,
    direct_imports: &[plan::Import],
) -> Result<Layout, String> {
    let mut names: Vec<String> = base.names().map(String::from).collect();
    let mut imports = base.imports();
    let deps = names.len();
    let mut stock = vec![usize::MAX; deps];
    let mut files = vec![PathBuf::new(); deps];
    let mut module_flags = vec![false; deps];
    let mut sourceless = vec![false; deps];
    let mut index: FxHashMap<&str, usize> =
        base.names().enumerate().map(|(k, n)| (n, k)).collect();

    for (m, &m_is_module) in extra.iter().zip(extra_is_module) {
        let mut own = Vec::with_capacity(m.header.direct.len());
        for d in &m.header.direct {
            let &j = index.get(d.module.as_str()).ok_or_else(|| {
                format!("{} imports {}, which is not in the dependency set", m.header.module, d.module)
            })?;
            own.push((j, super::deps::import_flags_str(d.public, d.all, d.meta)));
        }
        let k = names.len();
        index.insert(m.header.module.as_str(), k);
        names.push(m.header.module.clone());
        imports.push(own);
        stock.push(usize::MAX);
        files.push(PathBuf::new());
        module_flags.push(m_is_module);
        sourceless.push(false);
    }

    let mut target_imports = Vec::with_capacity(direct_imports.len());
    for imp in direct_imports {
        let &j = index.get(imp.module.as_str()).ok_or_else(|| {
            format!(
                "unknown module prefix '{}'\n\nNo directory '{}' or file '{}.olean' in the search path entries",
                imp.module,
                imp.module.replace('.', "/"),
                imp.module.replace('.', "/")
            )
        })?;
        target_imports.push((j, imp.flags()));
    }
    names.push(target_module.to_owned());
    imports.push(target_imports);
    stock.push(usize::MAX);
    files.push(target_file.to_path_buf());
    module_flags.push(is_module);
    sourceless.push(false);

    Ok(Layout {
        names,
        imports,
        stock,
        files,
        module: module_flags,
        deps,
        dep_end: deps,
        unbuildable: FxHashMap::default(),
        oleans: vec![None; sourceless.len()],
        sourceless,
    })
}

/// Convert leap `LogMessage`s to LSP `LeanDiagnostic`s matching stock Lean 4.35's `msgToInteractiveDiagnostic`.
pub(crate) fn messages_to_diagnostics(
    msgs: &[Rc<LogMessage>],
    file_map: &FileMap,
    silent_diagnostic_support: bool,
) -> Vec<LeanDiagnostic> {
    let mut out = Vec::with_capacity(msgs.len());
    for m in msgs {
        if m.reported {
            continue;
        }
        if m.silent && !silent_diagnostic_support {
            continue;
        }
        let low = file_map.lean_pos_to_lsp(m.line, m.column);
        let full_high = match m.end {
            Some((el, ec)) => file_map.lean_pos_to_lsp(el, ec),
            None => low,
        };
        let high = match m.end {
            Some((el, ec)) => {
                if !m.flags.keep_full_range && el > m.line {
                    file_map.lean_pos_to_lsp(m.line + 1, 0)
                } else {
                    file_map.lean_pos_to_lsp(el, ec)
                }
            }
            None => low,
        };
        let severity = match m.severity {
            Severity::Error => DiagnosticSeverity::Error as u8,
            Severity::Warning => DiagnosticSeverity::Warning as u8,
            Severity::Information => DiagnosticSeverity::Information as u8,
        };
        let mut tags = Vec::new();
        if m.flags.deprecated {
            tags.push(2u8); // DiagnosticTag.Deprecated
        } else if m.flags.unused_variable {
            tags.push(1u8); // DiagnosticTag.Unnecessary
        }
        let mut lean_tags = Vec::new();
        if m.flags.unsolved_goals {
            lean_tags.push(LeanDiagnosticTag::UnsolvedGoals as u8);
        } else if m.flags.goals_accomplished {
            lean_tags.push(LeanDiagnosticTag::GoalsAccomplished as u8);
        }
        out.push(LeanDiagnostic {
            range: Range { start: low, end: high },
            full_range: Some(Range { start: low, end: full_high }),
            severity: Some(severity),
            is_silent: m.silent.then_some(true),
            code: m.name.clone(),
            source: Some("Lean 4".into()),
            message: m.text().to_owned(),
            tags: (!tags.is_empty()).then_some(tags),
            lean_tags: (!lean_tags.is_empty()).then_some(lean_tags),
        });
    }
    out
}

/// Construct a fatal header diagnostic (e.g. header parse error or missing import).
pub(crate) fn fatal_header_diagnostic(file_map: &FileMap, byte_pos: usize, msg: String) -> LeanDiagnostic {
    let pos = if byte_pos > file_map.text().len() {
        let (line, col) = plan::line_col(file_map.text(), byte_pos);
        file_map.lean_pos_to_lsp(line, col)
    } else {
        file_map.utf8_to_lsp(byte_pos)
    };
    let range = Range { start: pos, end: pos };
    LeanDiagnostic {
        range,
        full_range: Some(range),
        severity: Some(DiagnosticSeverity::Error as u8),
        is_silent: None,
        code: None,
        source: Some("Lean 4".into()),
        message: msg,
        tags: None,
        lean_tags: None,
    }
}

/// Merge `Elab.inServer = true` into Lake's module settings JSON so `lean_meta::begin_module`
/// imports `module` files at the `.server` level and enables server-only diagnostics (`Goals accomplished!`).
/// Matches stock `Lean/Server/FileWorker.lean:435` (`Elab.inServer.set opts true` after `setup.options`).
fn with_in_server_setting(settings: Option<&str>) -> String {
    let entry = serde_json::json!({
        "name": "Elab.inServer",
        "value": true,
        "frontend": true,
    });
    if let Some(raw) = settings
        && let Ok(mut val) = serde_json::from_str::<serde_json::Value>(raw)
        && let Some(arr) = val.get_mut("settings").and_then(|v| v.as_array_mut())
    {
        arr.retain(|s| s.get("name").and_then(|n| n.as_str()) != Some("Elab.inServer"));
        arr.push(entry);
        return val.to_string();
    }
    serde_json::json!({
        "settings": [entry],
        "package": serde_json::Value::Null,
        "precompile": false,
    })
    .to_string()
}

/// What every file over one dependency set loads before its own modules: the set's snapshot, its modules, info views
/// and parser tables (cached by the set's key alone), the elaborator over them with the runtime of the roots `roots`
/// (and the server's `LeapServer`), and the kernel with the set's image. A file's session enters it
/// ([`LspSession::enter`]).
pub(crate) struct LspBase {
    cx: Cx,
    base_key: Hash,
    of: BaseOf,
    /// The base's working directory (the snapshot's link).
    work_dir: WorkDir,
    deps_lease: super::cache::Lease,
    kernel_lease: Option<driver::DependencyImage>,
    /// Shared reader lease on `set_dir` keeping base artifacts unpruned while template and forked workers run.
    #[allow(dead_code)]
    set_reader_lease: Option<super::deps::SetLock>,
}

/// What a template of file workers loads ([`LspBase::load`]): the base of a dependency set, the runtime's roots over
/// it and the modules sessions build over it, and the native code of the set's precompiled modules; files whose
/// sessions enter equal bases have equal specifications ([`LspSession::base_spec`]).
#[derive(Clone, Debug, serde::Serialize, serde::Deserialize)]
pub(crate) struct BaseSpec {
    pub(crate) set_dir: PathBuf,
    pub(crate) base: BaseOf,
    /// The base's identity ([`DependencySet::key`]): a base of other artifacts, also of the same size, is another
    /// template's.
    pub(crate) base_key: Hash,
    pub(crate) roots: Vec<String>,
    pub(crate) build_modules: Vec<String>,
    pub(crate) natives: std::collections::BTreeMap<String, PathBuf>,
    pub(crate) precompiled: Vec<String>,
}

impl LspBase {
    /// Load the base `spec` specifies.
    pub(crate) fn load(spec: BaseSpec, on_progress: &mut dyn FnMut(&str)) -> Result<Self, (usize, String)> {
        let BaseSpec { set_dir, base: of, base_key: spec_key, mut roots, build_modules, natives, precompiled } = spec;
        let set_reader_lease = super::deps::acquire_reader_lease(&set_dir);
        let set = DependencySet::load(&set_dir);
        // A set that changed since the specification, shorter than its base, is not split at the old length.
        if matches!(of, BaseOf::Layer(n) if n > set.modules.len()) {
            return Err((0, format!("{}: the dependency set changed while the file opened", set_dir.display())));
        }
        let (base, _) = base_set(set, &of);
        if base.key() != spec_key {
            return Err((0, format!("{}: the dependency set changed while the file opened", set_dir.display())));
        }
        let work_dir = std::env::temp_dir().join(format!("leap-lsp-base-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&work_dir);
        let work_dir = WorkDir(work_dir);
        let deps_dir = work_dir.0.join("deps");
        std::fs::create_dir_all(&deps_dir).map_err(|e| (0, format!("create worker dir: {e}")))?;

        if !natives.is_empty() {
            lean_meta::precompiled::set_natives(natives);
        }
        if !precompiled.is_empty() {
            lean_meta::precompiled::set_precompiled(precompiled);
        }

        let kernel_worker = crate::kernel::worker::BuildKernel::start_with_trusted_store(&set_dir.join("artifacts"));

        // Use the user's shared content-addressed snapshot cache (`~/.cache/leap/snapshots`, unless
        // `LEAP_BUILD_CACHE` overrides it) so `lake serve` reuses the dependency snapshot and kernel
        // bootstrap image already built by `leap build` instead of re-ingesting into `projects/`.
        let cache_source = crate::elab::lean_meta::cache_dir();
        let snap = deps_dir.join("snap");
        let deps_lease = deps_snapshot_with_progress(&base, &snap, &cache_source, on_progress)
            .map_err(|e| (0, format!("prepare dependency snapshot: {e}")))?;
        lsp_phase("open: dependency snapshot");
        let base_key = base.key();
        let partial_axioms = bincode::deserialize(
            // The snapshot's own data from the snapshot itself; `snap` may be a run's mirror of it.
            &std::fs::read(deps_lease.path.join(SET_PARTIAL_AXIOMS)).map_err(|e| (0, e.to_string()))?,
        )
        .map_err(|e| (0, e.to_string()))?;
        let unexposed_defs = bincode::deserialize(
            &std::fs::read(deps_lease.path.join(SET_UNEXPOSED_DEFS)).map_err(|e| (0, e.to_string()))?,
        )
        .map_err(|e| (0, e.to_string()))?;

        // Point `Artifacts::dir` at `set_dir/artifacts` so `checkpoint::restore_artifact` reads
        // root-package artifacts directly without copying them.
        let artifacts = Artifacts::new(
            set_dir.join("artifacts"),
            &base,
            &base_layout(&base),
            partial_axioms,
            unexposed_defs,
        );
        let set_data = super::deps::SetModuleData::read_bin(&deps_lease.path.join(SET_DATA))
            .map_err(|e| (0, e))?;

        let mut images: Vec<(String, lean_meta::DependencyImage)> = base
            .modules
            .iter()
            .zip(&set_data)
            .map(|(m, d)| {
                (
                    m.header.module.clone(),
                    lean_meta::DependencyImage {
                        path: m.path.clone(),
                        hash: m.hash,
                        header: m.header.clone(),
                        directory: m.directory.clone(),
                        is_module: d.is_module(),
                    },
                )
            })
            .collect();

        // Load `LeapServer` (cached 1-module adapter over the toolchain base) into `lean-rt`'s
        // function table so stock's hover/definition/goal/RPC handlers are initialized and callable
        // without altering the user file's Lean environment imports.
        let toolchain_base = std::env::var_os("LEAP_TOOLCHAIN")
            .map(PathBuf::from)
            .unwrap_or_else(crate::cli::toolchain_set);
        let server_set_dir = crate::cli::lsp_server_set_with_progress(&toolchain_base, on_progress)
            .map_err(|e| (0, e))?;
        let server_set = DependencySet::load(&server_set_dir);
        lsp_phase("open: server program set");
        if let Some(srv_mod) = server_set.modules.iter().find(|m| m.header.module == "LeapServer") {
            let a = srv_mod.open();
            let srv_data: super::deps::SetModuleData = crate::json::from_slice_deep(
                a.section(crate::artifact::Section::Module)
                    .map_err(|e| (0, format!("LeapServer module data: {e}")))?,
            )
            .map_err(|e| (0, format!("LeapServer module data json: {e}")))?;
            roots.push("LeapServer".into());
            images.push((
                "LeapServer".into(),
                lean_meta::DependencyImage {
                    path: srv_mod.path.clone(),
                    hash: srv_mod.hash,
                    header: srv_mod.header.clone(),
                    directory: srv_mod.directory.clone(),
                    is_module: srv_data.is_module(),
                },
            ));
        }

        // The server's own module initializes at startup with stock `lean`'s, outside the file's import closure.
        let startup = lean_meta::STOCK_STARTUP_ROOTS.iter().map(|r| r.to_string()).chain(["LeapServer".to_string()]).collect();
        lean_meta::set_build_imports(&roots, startup, &build_modules, images);

        let mut m = crate::load_with_artifacts(snap.to_str().expect("UTF-8 snap path"), &base.dir.join("artifacts"));
        lsp_phase("open: load snapshot");
        let set_renames: FxHashMap<u32, Vec<(Name, Name)>> =
            super::deps::renames(&set_data, &mut m.st.names)
                .into_iter()
                .enumerate()
                .filter(|(_, pairs)| !pairs.is_empty())
                .map(|(k, pairs)| (k as u32, pairs))
                .collect();
        let set_renamed = visible_renames(&set_renames, |_| true);
        let set_renamed_stock = super::driver::renamed_stock(&set_renames);
        let modules = crate::modules::Modules::load_cached(&snap, &mut m.st.names, &m.env);
        m.modules = Some(modules);
        m.info.cache_views(&snap);

        // Key cached parser export and parser tables by `base_key` alone so every open file in the
        // workspace shares them without per-file cache proliferation.
        // INVARIANT: both caches serialize a `NameDelta` relative to `m.st.names.len()`, so NO
        // per-file names (`layout.names[layout.deps..]`) may be interned into `m.st.names` until
        // both `plan_cache` and `parser_cache` have finished loading/saving.
        let first_export_name = m.st.names.len();
        let parse_path = base.dir.join(super::deps::BUILTIN_PARSER);
        let export_plan = bincode::serialize(&("plan-v1", base_key)).expect("lsp parser plan");
        let export_key = super::cache::parser_plan(&parse_path, &export_plan);
        let plan_cache = snap.join(format!("parser-plan-{export_key}.bin"));
        let mut pexport =
            crate::parse::cache::load_export(&plan_cache, &mut m.st.names).unwrap_or_else(|| {
                let mut export = ParserExport::load(
                    parse_path.to_str().expect("builtin parser path"),
                    &mut m.st.names,
                );
                let pairs: Vec<_> = set_renamed.iter().map(|(&a, &b)| (a, b)).collect();
                let builtin = export.take_builtin();
                export.set_builtin(super::equiv::RecordRenaming::new(&m.st.names, &pairs).apply(builtin));
                for (name, module) in base.parser_modules(&mut m.st.names) {
                    export.add(name, module);
                }
                crate::parse::cache::save_export(&plan_cache, &m.st.names, first_export_name, export)
            });
        pexport.omit_empty_dependencies(&base.names().map(String::from).collect::<Vec<_>>());

        // Load/save the base dependency parsers BEFORE `Elab::new` and before interning
        // per-file module names, keyed identically to `driver.rs` (`plan-base-v1`) with no per-file
        // runtime fingerprint so `leap build` and every open file over `base_key` share it.
        let first_base_parser_name = m.st.names.len();
        let base_parser_key = super::cache::base_parsers(&export_key, &pexport);
        let base_parser_cache = snap.join(format!("parsers-base-{base_parser_key}.bin"));
        let ps = crate::parse::cache::load(&base_parser_cache, &mut m.st).unwrap_or_else(|| {
            let mut tables = crate::parse::parsers::PlainStore {
                st: &mut m.st,
                env: &m.env,
                ns: &crate::parse::parsers::TopScope,
            };
            let mut src = Src::new(&mut tables, None);
            let mut ps = Parsers::new(&mut src, &pexport);
            ps.dependencies(&pexport);
            crate::parse::cache::save(&base_parser_cache, &m.st, first_base_parser_name, ps)
        });

        lsp_phase("open: parser caches");
        let mut e = crate::elab::Elab::new(m);
        for data in &set_data {
            e.restore_recursion(&data.recursion);
        }
        drop(set_data);

        let mut cx = Cx {
            e,
            ps: Lent::new(ps),
            parser_boot: None,
            export: pexport,
            unloaded: None,
            supervised: false,
            reference: None,
            set_renamed,
            set_renamed_stock,
            renamed: FxHashMap::default(),
            stock_ir_heads: FxHashMap::default(),
            stock_helpers: FxHashMap::default(),
            stock_oleans: FxHashMap::default(),
            stock_auxiliaries: FxHashMap::default(),
            out: work_dir.0.clone(),
            artifacts,
        };
        {
            let aliases = lean_meta::parser::registered_aliases(&mut cx.e)
                .map_err(|e| (0, format!("startup parser aliases: {e}")))?;
            cx.ps.import_aliases(aliases);
            // A bundled base can include parsers written in Lean. Only the graph and its
            // arguments are shared, so resolve its handles in this server's runtime.
            crate::parse::cache::bind(&mut cx.ps, &mut Src::new(&mut cx.e, None));
        }

        lsp_phase("open: elab setup");
        let kernel_lease = kernel_worker
            .is_ok()
            .then(|| prepare_dependencies(&mut cx, &base, &cache_source))
            .transpose().map_err(|e| (0, format!("prepare dependency kernel image: {e}")))?;
        cx.unloaded = match kernel_worker {
            Ok(kernel) => {
                cx.e.m.kernel = Some(kernel);
                None
            }
            Err(reason) => Some(reason),
        };
        if cx.e.m.kernel.is_some() {
            install_dependencies(&mut cx, kernel_lease.as_ref().expect("kernel image"));
        }
        lsp_phase("open: kernel dependencies");
        let base_key = base.key();
        drop(base);
        Ok(LspBase { cx, base_key, of, work_dir, deps_lease, kernel_lease, set_reader_lease })
    }
}

impl LspBase {
    /// Ready the base for forking workers, as the build's zygote readies itself for its lanes: the images' import
    /// caches built and the info indices finished, so that the workers inherit them instead of each building its own;
    /// then the clean pages of the images released, the memory the loading freed returned, and the file mappings noted.
    pub(crate) fn prepare_forks(&mut self) {
        let cx = &mut self.cx;
        lean_meta::freeze_import_layers();
        lean_meta::build_image_caches(&mut cx.e);
        cx.e.m.info.prepare_for_fork(&cx.e.m.st.names);
        {
            let key = crate::artifact::hex(&self.base_key);
            let persisted = lean_meta::load_persisted_learned(&key);
            if !persisted.is_empty() {
                let (_, prepared, _, _) = lean_meta::absorb_learned(&mut cx.e, &persisted, &[], &[]);
                if prepared > 0 {
                    lsp_phase("template: absorbed persisted learned");
                }
            }
        }
        if let Some(m) = cx.e.m.modules.as_mut() {
            m.clear_closures();
        }
        // Clear the snapshot active view before forking: every forked worker immediately
        // replaces these fields via `Info::module_view` -> `restore_view`, so keeping them
        // in the template leaves ~13 MiB of unused `im::HashMap` nodes resident in the
        // template after every worker frees them.
        {
            let info = &mut cx.e.m.info;
            info.red = Default::default();
            info.default_instances = Default::default();
            info.custom_eliminators = Default::default();
            info.ext_theorems = Default::default();
            info.congr_thms = Default::default();
            info.refl_lemmas = Default::default();
            info.monotone_lemmas = Default::default();
            info.unification_hints = Default::default();
            info.match_patterns = Default::default();
            info.coes = Default::default();
            info.aliases = Default::default();
            info.namespaces = Default::default();
            info.scoped_instances = Default::default();
            info.inst_view = Default::default();
            info.entry_rank = Default::default();
        }
        cx.artifacts.trim_for_template();
        lean_meta::release_image_pages(&mut cx.e);
        cx.e.m.env.release_mapped_pages();
        cx.e.m.st.ex.release_file_pages();
        lean_rt::obj::release_unused_small_objects();
        crate::elab::return_freed_memory();
        lsp_phase("template: prepared");
    }

    /// The directory the workers forked from this base leave what they learned in ([`LspBase::absorb_learned`]).
    pub(crate) fn learned_dir(&self) -> PathBuf {
        self.work_dir.0.join("learned")
    }

    /// Take what the workers forked so far learned (prepared code, resolved slots) and the base has not taken yet, as
    /// the build's zygote takes its lanes': the workers forked next inherit it instead of each preparing its own.
    pub(crate) fn absorb_learned(&mut self) {
        let Ok(files) = std::fs::read_dir(self.learned_dir()) else { return };
        let (mut learned, mut slots, mut tables) = (Vec::new(), Vec::new(), Vec::new());
        for file in files.flatten() {
            let path = file.path();
            if path.extension().is_none_or(|x| x != "bin") { continue; }
            let Ok(bytes) = std::fs::read(&path) else { continue };
            let _ = std::fs::remove_file(&path);
            let Ok((rows, resolved, init_tables, _)) = bincode::deserialize::<lean_meta::Learned>(&bytes) else { continue };
            learned.extend(rows);
            slots.extend(resolved);
            tables.extend(init_tables);
        }
        if learned.is_empty() && slots.is_empty() && tables.is_empty() { return; }
        let persisted: Vec<(Vec<u8>, bool)> = learned.iter().map(|(n, _, c)| (n.clone(), *c)).collect();
        let (_, prepared, _, _) = lean_meta::absorb_learned(&mut self.cx.e, &learned, &slots, &tables);
        if !persisted.is_empty() {
            lean_meta::merge_persisted_learned(&crate::artifact::hex(&self.base_key), &persisted);
        }
        drop((learned, slots, tables, persisted));
        if prepared > 0 {
            lean_meta::release_ir_pages(&mut self.cx.e);
        }
        lean_rt::obj::release_unused_small_objects();
        crate::elab::return_freed_memory();
    }

    /// Open a session of the base's kernel at the abstract socket `name`, for the worker about to be forked.
    pub(crate) fn fork_kernel(&mut self, name: &str) -> Result<(), String> {
        match self.cx.e.m.kernel.as_mut() {
            Some(kernel) => kernel.fork(name, 1).map(drop),
            None => Ok(()),
        }
    }

    /// In a worker forked from the base's template: layers of its own over the state it shares with the template, as a
    /// build's lane takes them, what it learns recorded ([`LspSession::save_learned`]), and the kernel session the
    /// template opened for it at `kernel` ([`LspBase::fork_kernel`]).
    pub(crate) fn after_fork(&mut self, kernel: &str) -> Result<(), String> {
        crate::instr::after_fork();
        lean_rt::obj::after_fork();
        crate::elab::allocator_after_fork();
        crate::env::after_fork();
        lean_meta::note_inherited_images();
        let cx = &mut self.cx;
        cx.e.m.info.layer_for_lane();
        cx.e.m.xcache.freeze_for_lane();
        cx.e.m.env.layer_for_lane();
        if let Some(m) = cx.e.m.modules.as_mut() {
            m.layer_for_lane();
        }
        cx.ps.layer_for_lane();
        lean_meta::layer_for_lane(&mut cx.e);
        lean_meta::begin_learning();
        // The template's kernel stays the template's: the worker takes the session it opened.
        if let Some(template_kernel) = cx.e.m.kernel.take() {
            std::mem::forget(template_kernel);
            cx.e.m.kernel = Some(crate::kernel::worker::BuildKernel::connect(kernel)?);
        }
        Ok(())
    }
}

/// A working directory of this process, removed with it.
pub(crate) struct WorkDir(PathBuf);

impl Drop for WorkDir {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

/// The layout of the base layer `base` alone, its modules all dependencies.
fn base_layout(base: &DependencySet) -> Layout {
    let names: Vec<String> = base.names().map(String::from).collect();
    let deps = names.len();
    Layout {
        imports: base.imports(),
        stock: vec![usize::MAX; deps],
        files: vec![PathBuf::new(); deps],
        module: vec![false; deps],
        deps,
        dep_end: deps,
        unbuildable: FxHashMap::default(),
        sourceless: vec![false; deps],
        oleans: vec![None; deps],
        names,
    }
}

/// The modules of `base` that the modules importing `imports` (each its direct imports' names) import from it, in
/// `base`'s order: the runtime's roots over it.
fn base_roots<'a>(base: &DependencySet, imports: impl IntoIterator<Item = impl IntoIterator<Item = &'a str>>) -> Vec<String> {
    let imported: FxHashSet<&str> = imports.into_iter().flatten().collect();
    base.names().filter(|n| imported.contains(n)).map(str::to_owned).collect()
}

impl LspSession {
    /// The base the session of `config`'s file, of text `text`, enters ([`LspSession::enter`]).
    pub(crate) fn base_spec(config: &SessionConfig, text: &str) -> Result<BaseSpec, (usize, String)> {
        let (_, direct_imports) = plan::parse_imports(text)?;
        let set = DependencySet::load(&config.set_dir);
        let (base, of, extra, rest) = partition_dependency_set(set, &config.module_name, &direct_imports).map_err(unknown_imports)?;
        // When `base` is a project dependency layer above the toolchain, compute roots from `base` itself
        // (all leaf modules in `base`) so the template specification depends only on `base` and never misses
        // when a workspace rebuild changes the subset of workspace modules in `ws.set()`.
        let roots = if matches!(of, BaseOf::Layer(n) if base.layers.is_some_and(|l| n > l.toolchain)) {
            let mut imported_in_base = vec![false; base.modules.len()];
            for imps in base.imports() {
                for (j, _) in imps {
                    if j < imported_in_base.len() {
                        imported_in_base[j] = true;
                    }
                }
            }
            base.modules
                .iter()
                .enumerate()
                .filter(|&(i, _)| !imported_in_base[i])
                .map(|(_, m)| m.header.module.clone())
                .collect()
        } else {
            let suffix = || extra.iter().chain(&rest);
            base_roots(
                &base,
                suffix()
                    .map(|m| m.header.direct.iter().map(|d| d.module.as_str()).collect::<Vec<_>>())
                    .chain([direct_imports.iter().map(|i| i.module.as_str()).collect()]),
            )
        };
        // `BUILD_MODULES` only excludes base/stock modules from extension entries when building modules
        // that overlap `base` (e.g. Lean core itself). Restricting it to names present in `base` keeps
        // it empty and invariant across workspace rebuilds for normal projects.
        let base_names: FxHashSet<&str> = base.names().collect();
        let mut build_modules: Vec<String> = extra
            .iter()
            .chain(&rest)
            .map(|m| m.header.module.as_str())
            .filter(|n| base_names.contains(n))
            .map(str::to_owned)
            .collect();
        build_modules.sort();
        Ok(BaseSpec {
            set_dir: config.set_dir.clone(),
            base: of,
            base_key: base.key(),
            roots,
            build_modules,
            natives: config.natives.iter().map(|(k, v)| (k.clone(), v.clone())).collect(),
            precompiled: config.precompiled.clone(),
        })
    }

    /// The session of the file `config` over `base`, which [`LspSession::base_spec`] of the file specifies, in a
    /// worker forked from the base's template: the template keeps the base's working directory and cache leases.
    pub(crate) fn enter(base: LspBase, config: SessionConfig, file_map: &FileMap) -> Result<Self, (usize, String)> {
        let text = file_map.text();
        let (is_module, direct_imports) = plan::parse_imports(text)?;
        let header_key = ParsedHeaderKey::from_imports(is_module, &direct_imports);
        lsp_phase("open: begin");
        let set_reader_lease = super::deps::acquire_reader_lease(&config.set_dir);
        let set = DependencySet::load(&config.set_dir);
        let (base_deps, of, extra, _) = partition_dependency_set(set, &config.module_name, &direct_imports).map_err(unknown_imports)?;
        let learned_dir = base.learned_dir();
        let dep_sections = base.kernel_lease.as_ref().map(|k| k.sections.clone());
        let LspBase { mut cx, base_key, of: base_of, work_dir, deps_lease, kernel_lease, set_reader_lease: base_reader_lease } = base;
        std::mem::forget((work_dir, deps_lease, kernel_lease, base_reader_lease));
        // The base the template loaded, whose kernel sections and artifacts the session takes, is the set's base now.
        if of != base_of || base_deps.key() != base_key {
            return Err((0, format!("{}: the dependency set changed while the file opened", config.set_dir.display())));
        }
        lean_meta::add_build_module(&config.module_name);
        lsp_phase("open: dependency set partition");
        // Read only `is_module` in parallel, dropping each `Artifact` immediately so we never hold
        // more than worker-count file descriptors open at once (`EMFILE` on >1000-module closures).
        let extra_is_module: Vec<bool> = super::par::map(&extra, |m| {
            let a = m.open();
            let data: super::deps::SetModuleData = crate::json::from_slice_deep(
                a.section(crate::artifact::Section::Module)
                    .unwrap_or_else(|e| panic!("{}: {e}", m.header.module)),
            )
            .expect("restored module data");
            data.is_module()
        });
        lsp_phase("open: extra module flags");
        let mut layout = build_session_layout(
            &base_deps,
            &extra,
            &extra_is_module,
            &config.module_name,
            &config.file_path,
            is_module,
            &direct_imports,
        )
        .map_err(|e| (0usize, e))?;
        let old_target_k = layout.names.len() - 1;
        let mut selected = vec![true; layout.names.len()];
        let mut ws_kernel_lease: Option<std::fs::File> = None;
        let mut in_ws_image: FxHashSet<u32> = FxHashSet::default();
        let mut extra_order: Vec<(usize, usize)> = (0..extra.len())
            .map(|idx| (layout.deps + idx, idx))
            .collect();
        let mut target_k = old_target_k;
        let mut target_kernel_name: Option<String> = None;
        let mut ws_kernel_sections: Option<Vec<(u32, crate::artifact::Hash)>> = None;
        let mut ws_kernel_dep_len = 0usize;

        if !extra.is_empty()
            && cx.e.m.kernel.is_some()
            && let Some(dep_sections) = dep_sections.as_deref()
        {
            let cache_source = crate::elab::lean_meta::cache_dir();
            if let Some(pre) = checkpoint::select_reusable_ws_kernel_for_lsp(
                &cache_source,
                dep_sections,
                &base_key,
                &extra,
            ) {
                let target_in_image = pre.manifest.modules.iter().any(|m| m.name == config.module_name);
                let live_kernel_name = target_in_image.then(|| format!("__leap_lsp_live__{}", config.module_name));
                let mut aligned_layout = layout.clone();
                if let Some(ref live_name) = live_kernel_name {
                    aligned_layout.names[old_target_k] = live_name.clone();
                }
                let mut aligned_selected = selected.clone();
                if let Some(old_to_new) = aligned_layout.align_to_ws_kernel(&pre.manifest_entries(), &mut aligned_selected) {
                    let ws_img_path = pre.dir.join("kernel.image");
                    let hidden = cx.e.m.root_kernels.sources.image_hidden(cx.artifacts.unexposed_defs(), &pre.sections);
                    if let Some(kernel) = cx.e.m.kernel.as_mut()
                        && kernel.load_bootstrap_image(&ws_img_path, pre.sections.clone(), hidden).is_ok()
                    {
                        let ws_root = super::cache::ws_kernel_root(&cache_source);
                        super::cache::touch_lease(&ws_root, &pre.cache_key);
                        cx.e.m.root_kernels.sources.image = Some((ws_img_path, pre.sections.clone()));
                        cx.e.m.root_kernels.sources.registered.clear();
                        let new_target_k = old_to_new[old_target_k].expect("remapped target index");
                        if live_kernel_name.is_some() {
                            for k in aligned_layout.deps..aligned_layout.names.len() {
                                if !aligned_selected[k] && aligned_layout.names[k] == config.module_name {
                                    aligned_layout.names[k] = format!("__leap_ws_placeholder_{k}");
                                }
                            }
                            aligned_layout.names[new_target_k] = config.module_name.clone();
                        }
                        layout = aligned_layout;
                        selected = aligned_selected;
                        ws_kernel_dep_len = dep_sections.len();
                        ws_kernel_sections = Some(pre.sections);
                        ws_kernel_lease = Some(pre.lease_file);
                        extra_order = (0..extra.len())
                            .map(|idx| (old_to_new[layout.deps + idx].expect("remapped extra index"), idx))
                            .collect();
                        extra_order.sort_unstable_by_key(|&(new_k, _)| new_k);
                        target_k = new_target_k;
                        target_kernel_name = live_kernel_name;
                        lsp_phase("open: ws kernel image");
                    }
                }
            }
        }

        let extended = cx.artifacts.extended(&base_deps, &layout);
        let old_artifacts = std::mem::replace(&mut cx.artifacts, extended);
        std::mem::forget(old_artifacts);
        if let Some(sections) = ws_kernel_sections {
            for &(idx, k_hash) in &sections[ws_kernel_dep_len..] {
                in_ws_image.insert(idx);
                if selected.get(idx as usize).copied().unwrap_or(false) {
                    cx.artifacts.set_kernel(idx as usize, k_hash);
                    cx.e.m.ws_kernel_preinstalled.insert(idx);
                }
            }
        }
        let work_dir = std::env::temp_dir().join(format!("leap-lsp-worker-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&work_dir);
        std::fs::create_dir_all(&work_dir).map_err(|e| (0, format!("create worker dir: {e}")))?;
        cx.out = work_dir.clone();

        // Only after all `base_key`-shared `NameDelta` caches are loaded/saved may we intern
        // per-file module names into `cx.e.m.st.names`.
        {
            let modules = cx.e.m.modules.as_mut().expect("session modules");
            for k in layout.deps..layout.names.len() {
                let name = crate::meta::discr::parse_name(&mut cx.e.m.st.names, &layout.names[k]);
                let imports: Vec<(u32, bool, bool, bool)> = layout.imports[k]
                    .iter()
                    .map(|(j, f)| (*j as u32, f.contains('p'), f.contains('a'), f.contains('m')))
                    .collect();
                modules.add_module(name, &imports, layout.module[k]);
            }
        }
        cx.e.m.info.plan_views(
            cx.e.m.modules.as_ref().expect("session modules"),
            std::iter::once(target_k as u32),
        );
        lean_meta::plan_imports(&cx.e, std::iter::once(target_k as u32));

        if let Some(kernel) = &mut cx.e.m.kernel {
            let mods: Vec<(u32, String)> = (layout.deps..layout.names.len())
                .filter(|&k| selected[k] && !in_ws_image.contains(&(k as u32)))
                .map(|k| {
                    let name = if k == target_k {
                        target_kernel_name.clone().unwrap_or_else(|| layout.names[k].clone())
                    } else {
                        layout.names[k].clone()
                    };
                    (k as u32, name)
                })
                .collect();
            if !mods.is_empty() {
                kernel
                    .register_modules(&mods)
                    .map_err(|e| (0, format!("register modules: {e}")))?;
                cx.e.m.root_kernels.sources.registered.extend(mods);
            }
        }

        lsp_phase("open: session modules");
        // Restore strict transitive root-package imports (if any) from `set_dir/artifacts` using a
        // bounded sliding-window prefetcher (keeps open FDs and memory bounded on 1000+-module closures).
        if !extra_order.is_empty() {
            const WINDOW: usize = 16;
            let workers = std::thread::available_parallelism()
                .map(|n| n.get().clamp(1, 4))
                .unwrap_or(2)
                .min(extra_order.len());
            let store = config.set_dir.join("artifacts");
            struct Shared {
                next_produce: usize,
                next_consume: usize,
                cancel: bool,
                slots: Vec<Option<checkpoint::PrefetchedArtifact>>,
            }
            let shared = std::sync::Mutex::new(Shared {
                next_produce: 0,
                next_consume: 0,
                cancel: false,
                slots: (0..WINDOW).map(|_| None).collect(),
            });
            let cv = std::sync::Condvar::new();
            let mut restore_err: Option<(usize, String)> = None;
            std::thread::scope(|s| {
                for _ in 0..workers {
                    let shared = &shared;
                    let cv = &cv;
                    let extra_ref = &extra;
                    let order_ref = &extra_order;
                    let store_ref = &store;
                    s.spawn(move || loop {
                        let pos = {
                            let mut g = shared.lock().unwrap();
                            loop {
                                if g.cancel || g.next_produce >= order_ref.len() {
                                    return;
                                }
                                if g.next_produce - g.next_consume < WINDOW {
                                    let i = g.next_produce;
                                    g.next_produce += 1;
                                    break i;
                                }
                                g = cv.wait(g).unwrap();
                            }
                        };
                        let m = &extra_ref[order_ref[pos].1];
                        let pf = checkpoint::prefetch_artifact(
                            store_ref,
                            &m.header.module,
                            &m.hash,
                            checkpoint::Verify::Skip,
                        );
                        let mut g = shared.lock().unwrap();
                        if g.cancel {
                            return;
                        }
                        g.slots[pos % WINDOW] = Some(pf);
                        cv.notify_all();
                    });
                }
                let log_startup = std::env::var_os("LEAP_LOG_STARTUP").is_some();
                let preinstalled_count = cx.e.m.ws_kernel_preinstalled.len();
                let mut r_timings = checkpoint::RestoreTimings::default();
                let mut wait_pf_ns = 0u128;
                let mut reset_ns = 0u128;
                for (pos, &(k, orig_idx)) in extra_order.iter().enumerate() {
                    let dep_mod = &extra[orig_idx];
                    let t_wait0 = log_startup.then(std::time::Instant::now);
                    let pf = {
                        let mut g = shared.lock().unwrap();
                        loop {
                            if let Some(val) = g.slots[pos % WINDOW].take() {
                                g.next_consume = pos + 1;
                                cv.notify_all();
                                break val;
                            }
                            g = cv.wait(g).unwrap();
                        }
                    };
                    if let Some(t0) = t_wait0 {
                        wait_pf_ns += t0.elapsed().as_nanos();
                    }
                    let t_arg = log_startup.then_some(&mut r_timings);
                    if checkpoint::restore_lsp_prefetched(&mut cx, k, &dep_mod.header.module, &dep_mod.hash, pf, t_arg).is_none() {
                        let mut g = shared.lock().unwrap();
                        g.cancel = true;
                        for slot in &mut g.slots {
                            *slot = None;
                        }
                        cv.notify_all();
                        restore_err = Some((
                            0,
                            format!(
                                "stale or incompatible artifact for imported module {}",
                                dep_mod.header.module
                            ),
                        ));
                        break;
                    }
                    let t_rst0 = log_startup.then(std::time::Instant::now);
                    cx.e.reset();
                    if let Some(t0) = t_rst0 {
                        reset_ns += t0.elapsed().as_nanos();
                    }
                }
                if log_startup {
                    eprintln!(
                        "lsp ws_imports summary: n={} preinstalled={} wait_pf={}ms entries={}ms consts={}ms kernel={}ms records={}ms reset={}ms",
                        extra_order.len(),
                        preinstalled_count,
                        wait_pf_ns / 1_000_000,
                        r_timings.entries_ns / 1_000_000,
                        r_timings.consts_ns / 1_000_000,
                        r_timings.kernel_ns / 1_000_000,
                        r_timings.records_ns / 1_000_000,
                        reset_ns / 1_000_000,
                    );
                }
            });
            if let Some(err) = restore_err {
                return Err(err);
            }
        }

        lsp_phase("open: workspace imports");
        cx.e.m.modules.as_mut().expect("session modules").clear_closures();

        // Enter the target module `M`.
        // Preserve symlinks on the open document path, matching Lean's `DocumentMeta.mkInputContext`
        // (`fileUriToPath? doc.uri`) so `getFileName` and relative `include_str` resolve at the lexical URI path.
        let file_path_str = config.file_path.to_string_lossy().into_owned();
        let mod_name = enter_module(&mut cx, &config.module_name);
        if let Some(reason) = cx.e.m.import_conflict() {
            return Err((0, reason));
        }
        lsp_phase("open: enter target module");

        let mut native_module = cx
            .artifacts
            .native(target_k, cx.e.m.modules.as_ref().expect("session modules"));
        if let Some(live_name) = target_kernel_name {
            native_module.name = live_name;
        }
        let kernel_cp0 = if let Some(kernel) = &mut cx.e.m.kernel {
            kernel
                .begin_module_async(native_module.clone())
                .map_err(|e| (0, format!("kernel begin_module: {e}")))?;
            Some(crate::kernel::worker::KernelCommandCheckpoint::empty(cx.e.m.env.len()))
        } else {
            None
        };
        lsp_phase("open: kernel begin_module");

        let (mut fe, header) = {
            let mut src = Src::new(&mut cx.e, None);
            Frontend::new(&cx.ps, &mut src, text)
        };
        let header_end = fe.file.pos as usize;
        cx.e.new_file(mod_name, header.to_syntax().has_atom("module"));
        cx.e.file_text = fe.file.src.clone();
        (*cx.e.file_lines).clone_from(&fe.file.lines);
        let server_settings = with_in_server_setting(config.settings.as_deref());
        lean_meta::begin_module(&mut cx.e, &file_path_str, text, Some(&server_settings))
            .map_err(|e| (0, e))?;

        let aliases = lean_meta::parser::registered_aliases(&mut cx.e).map_err(|e| (0, e))?;
        cx.ps.import_aliases(aliases);
        {
            let mut src = Src::new(&mut cx.e, None);
            fe.start(&mut cx.ps, &mut src, &cx.export);
        }
        for (key, value) in &cx.e.project_options {
            cx.e.m.project_opts.set(key, value);
        }
        cx.e.m.opts = cx.e.m.project_opts;

        lsp_phase("open: begin module and header");
        let init_params_obj = cx.e.lean_meta_lsp_parse_init_params(&config.init_params_json).ok();
        let lean_file_map = cx.e.lean_meta_lsp_mk_file_map(text).ok();
        let header = header_info(&mut cx.e, &mut fe, &header.to_syntax(), file_map, lean_file_map.as_ref(),
            config.silent_diagnostic_support, config.has_widgets);
        lsp_phase("open: header snapshot");
        let aliases = cx.ps.alias_info.clone();
        let snap0 = CommandSnapshot {
            raw_end: header_end,
            token_end: header_end,
            elab: cx.e.save_command_snapshot(),
            linters: lean_meta::save_frontend_linters(&mut cx.e),
            kernel: kernel_cp0,
            fe_saved: fe.save(),
            file_mark: fe.file.mark(),
            parser_entries_len: 0,
            registered_parser_decls_len: 0,
            consts_len: 0,
            diagnostics: header.diagnostics,
            snap_input: header.input,
            cached_refs: None,
            interactive_diags: header.interactive,
        };

        Ok(LspSession {
            cx,
            fe: Lent::new(fe),
            aliases,
            native_module,
            consts: Vec::new(),
            parser_entries: Vec::new(),
            registered_parser_decls: Vec::new(),
            snapshots: vec![snap0],
            header_key,
            header_end,
            last_text: text.to_owned(),
            uri: config.uri,
            module_name: config.module_name,
            doc_version: 0,
            file_path_str,
            silent_diagnostic_support: config.silent_diagnostic_support,
            has_widgets: config.has_widgets,
            init_params_obj,
            lean_file_map,
            sticky_messages: Vec::new(),
            cached_doc: None,
            work_dir,
            learned_dir,
            set_reader_lease,
            ws_kernel_lease,
        })
    }

    /// Leave what the session's worker learned so far for its template ([`LspBase::absorb_learned`]).
    pub(crate) fn save_learned(&self) {
        if let Err(e) = lean_meta::save_learned(&self.learned_dir, &std::process::id().to_string(), Vec::new()) {
            eprintln!("skip learned functions in {}: {e}", self.learned_dir.display());
        }
    }

    /// Roll back all elaborator, parser, linter, and kernel state to `snapshots[keep]`.
    /// If the checkpoint no longer identifies the checked prefix, resubmit the retained declarations.
    fn rollback_to(&mut self, keep: usize, new_text: &str, force_kernel_rollback: bool) -> Result<usize, String> {
        debug_assert!(keep < self.snapshots.len());
        let dropped_cmds = self.snapshots.len() - 1 > keep;
        self.snapshots.truncate(keep + 1);
        self.cached_doc = None;
        let snap = &self.snapshots[keep];

        self.cx.e.restore_command_snapshot(&snap.elab);
        self.cx.e.reset();
        lean_meta::restore_frontend_linters(&mut self.cx.e, &snap.linters);

        for decl in self.registered_parser_decls.drain(snap.registered_parser_decls_len..) {
            self.cx.ps.forget_decl(decl);
        }
        self.parser_entries.truncate(snap.parser_entries_len);
        self.fe.restore(&snap.fe_saved);
        self.fe.file.src = new_text.into();
        self.fe.file.lines = crate::parse::engine::line_starts(new_text);
        self.fe.file.rewind(snap.file_mark);
        self.fe.file.errors.clear();
        self.fe.file.unsupported.clear();

        self.cx.e.file_text = self.fe.file.src.clone();
        (*self.cx.e.file_lines).clone_from(&self.fe.file.lines);
        lean_meta::diagnostic_file(&mut self.cx.e, &self.file_path_str, new_text)?;

        let mut resubmitted = 0;
        let need_kernel = force_kernel_rollback || dropped_cmds || self.consts.len() > snap.consts_len;
        self.consts.truncate(snap.consts_len);
        if need_kernel && self.cx.e.m.kernel.is_some() {
            let own_refs: Vec<&crate::env::Const> =
                self.consts.iter().filter(|c| self.cx.e.m.is_own_const(c.name)).collect();
            let kernel = self.cx.e.m.kernel.as_mut().expect("checked kernel");
            // Cancellation can discard this function's result. A lost kernel
            // must restart the file worker even when there is no diagnostic.
            let fast_ok = match &snap.kernel {
                Some(cp) => kernel.rollback_to_command(cp).inspect_err(|reason| {
                    if !kernel.alive() { panic!("{reason}"); }
                })?,
                None => false,
            };
            if !fast_ok {
                kernel.rollback_module().unwrap_or_else(|reason| panic!("{reason}"));
                kernel.begin_module(self.native_module.clone()).map_err(|error| match error {
                    crate::kernel::worker::RequestError::Refused(reason) => reason,
                    crate::kernel::worker::RequestError::Irreversible(reason) => panic!("{reason}"),
                })?;
                if !own_refs.is_empty() {
                    kernel.submit(&self.cx.e.m.st, &self.cx.e.m.env, &own_refs)?;
                    kernel.finish()?;
                    let _ = kernel.take_refusals();
                    resubmitted = own_refs.len();
                }
                if let Ok(cp) = kernel.command_checkpoint(self.cx.e.m.env.len()) {
                    self.snapshots[keep].kernel = Some(cp);
                }
            }
        }
        Ok(resubmitted)
    }

    pub(crate) fn kernel_failure(&self) -> Option<&str> {
        self.cx.e.m.kernel.as_ref().and_then(|k| k.internal_failure())
    }

    /// Incrementally elaborate `file_map` from the first changed command onward, streaming
    /// progress and diagnostic events through `emit` and cooperatively servicing ready requests
    /// between commands via `poll_action` / `send_response`.
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn elaborate(
        &mut self,
        file_map: &FileMap,
        version: i64,
        is_initial: bool,
        is_cancelled: &dyn Fn() -> bool,
        mut emit: impl FnMut(ElaborateEvent),
        mut poll_action: impl FnMut(usize) -> Option<CooperativeAction>,
        mut send_response: impl FnMut(crate::lsp::jsonrpc::RequestId, Result<String, String>),
    ) -> ElaborateOutcome {
        let new_text = file_map.text();
        self.doc_version = version;
        if !is_initial || self.lean_file_map.is_none() {
            self.lean_file_map = self.cx.e.lean_meta_lsp_mk_file_map(new_text).ok();
        }
        self.cached_doc = None;

        // 1. Check header for changes or parse errors.
        match plan::parse_imports(new_text) {
            Err((pos, err_msg)) => {
                let diag = fatal_header_diagnostic(file_map, pos, err_msg);
                emit(ElaborateEvent::Fatal { diagnostics: vec![diag] });
                return ElaborateOutcome::Fatal;
            }
            Ok((is_module, imports)) => {
                let key = ParsedHeaderKey::from_imports(is_module, &imports);
                if key != self.header_key {
                    return ElaborateOutcome::HeaderChanged;
                }
            }
        }

        // 2. Determine how many leading command snapshots can be reused.
        let mut kernel_resubmitted = 0;
        let keep = if is_initial {
            0
        } else {
            let diff_pos = first_diff_pos(&self.last_text, new_text).unwrap_or(new_text.len());
            if diff_pos <= self.header_end {
                // Whitespace/comment change inside header (same imports): re-parse header cleanly
                // to update `header_end` and roll back to post-header snapshot 0.
                match self.rollback_to(0, new_text, false) {
                    Ok(n) => kernel_resubmitted = n,
                    Err(reason) => {
                        emit(ElaborateEvent::Fatal {
                            diagnostics: vec![fatal_header_diagnostic(file_map, 0, reason)],
                        });
                        return ElaborateOutcome::Fatal;
                    }
                }
                let mut src = Src::new(&mut self.cx.e, None);
                let (mut new_fe, header) = Frontend::new(&self.cx.ps, &mut src, new_text);
                let new_header_end = new_fe.file.pos as usize;
                new_fe.scopes.clone_from(&self.fe.scopes);
                new_fe.delimits_local.clone_from(&self.fe.delimits_local);
                new_fe.imports.clone_from(&self.fe.imports);
                *self.fe = new_fe;
                self.header_end = new_header_end;
                let header = header_info(&mut self.cx.e, &mut self.fe, &header.to_syntax(), file_map,
                    self.lean_file_map.as_ref(), self.silent_diagnostic_support, self.has_widgets);
                let snap = &mut self.snapshots[0];
                snap.raw_end = new_header_end;
                snap.token_end = new_header_end;
                snap.file_mark = self.fe.file.mark();
                snap.snap_input = header.input;
                snap.diagnostics = header.diagnostics;
                snap.interactive_diags = header.interactive;
                snap.cached_refs = None;
                0
            } else {
                // Keep all commands whose trailing whitespace ended strictly before `diff_pos`
                // (so appending comments/whitespace right at `raw_end` reparses that command's
                // trailing trivia cleanly instead of seeing raw comment text at `has_leading`).
                let mut keep = 0usize;
                for i in 1..self.snapshots.len() {
                    let s = &self.snapshots[i];
                    if s.raw_end < diff_pos && s.token_end < diff_pos {
                        keep = i;
                    } else {
                        break;
                    }
                }
                match self.rollback_to(keep, new_text, false) {
                    Ok(n) => kernel_resubmitted = n,
                    Err(reason) => {
                        emit(ElaborateEvent::Fatal {
                            diagnostics: vec![fatal_header_diagnostic(file_map, 0, reason)],
                        });
                        return ElaborateOutcome::Fatal;
                    }
                }
                keep
            }
        };

        // 3. Emit reused prefix diagnostics non-incrementally (`isIncremental: false`).
        let mut prefix_diags = Vec::new();
        for snap in &self.snapshots[..=keep] {
            prefix_diags.extend(snap.diagnostics.iter().cloned());
        }
        emit(ElaborateEvent::Diagnostics {
            diagnostics: prefix_diags,
            is_incremental: false,
        });

        let mut elaborated_commands = 0usize;
        let mut stages = Stages::default();
        let eof = new_text.len();
        let log_startup = std::env::var_os("LEAP_LOG_STARTUP").is_some();
        let (mut t_elab_ns, mut t_kern_ns, mut t_snap_input_ns, mut t_save_snap_ns) = (0u128, 0u128, 0u128, 0u128);
        const MAX_PENDING_IMPORT_LINTS: usize = 16;
        struct PendingKernel {
            snap_idx: usize,
            cmd_start: usize,
            env_len: usize,
            extra_names: Vec<crate::name::Name>,
            lint: Option<crate::elab::lean_meta::PendingCommandLint>,
        }
        // Kernel positions are captured with the editor snapshot. Releasing a command
        // advances diagnostics and the stateful linters only through the next boundary.
        let mut pending_kernel = super::completion::CommandQueue::<PendingKernel>::default();
        // Bounded queue of commands whose linters were deferred while the kernel worker was still loading
        // imports at startup. Flushed in command order as soon as imports finish, the bound is reached,
        // or a non-overlap-safe command arrives.
        let mut pending_import_lints: std::collections::VecDeque<PendingKernel> = std::collections::VecDeque::new();

        // The worker discards this session on a host failure. Answer a request already
        // taken from the queue before abandoning the document and its pending linters.
        let mut active_request = None;
        macro_rules! check_internal_failure {
            () => {
                if let Some(reason) = self.kernel_failure() {
                    if let Some(id) = active_request.take() {
                        send_response(id, Err(reason.to_owned()));
                    }
                    let diag = fatal_header_diagnostic(file_map, 0, reason.to_owned());
                    emit(ElaborateEvent::Fatal { diagnostics: vec![diag] });
                    return ElaborateOutcome::Fatal;
                }
            };
        }

        macro_rules! finish_pending_entry {
            ($pk:expr, $finish_ok:expr, $take_cp:expr, $linters_end:expr) => {{
                let PendingKernel { snap_idx, cmd_start: prev_cmd_start, env_len: prev_env_len, extra_names, lint } = $pk;
                if is_cancelled() {
                    pending_import_lints.clear();
                    self.cx.e.suppress_elab_errors = false;
                    let last_idx = snap_idx.saturating_sub(1);
                    let valid_end = self.snapshots[last_idx].raw_end.min(new_text.len());
                    let _ = self.rollback_to(last_idx, new_text, true);
                    self.last_text = new_text[..valid_end].to_owned();
                    return ElaborateOutcome::Cancelled;
                }
                let finish_ok: bool = $finish_ok;
                let mut refusal_msgs: Vec<Rc<LogMessage>> = Vec::new();
                let mut refusal_extra: Vec<LeanDiagnostic> = Vec::new();
                let consts_before = self.consts.len();
                let mut ran_deferred_lint = false;
                if let Some(pending_lint) = lint {
                    ran_deferred_lint = true;
                    let top_ref = pending_lint.frame.top_ref.clone();
                    let own_refusals = if finish_ok
                        && let Some(kernel) = &mut self.cx.e.m.kernel
                    {
                        kernel.take_refusals_of(&self.cx.e.m.st, &pending_lint.frame.all)
                    } else {
                        Vec::new()
                    };
                    let own_refusals = self.cx.e.filter_realized_kernel_refusals(own_refusals);
                    if !own_refusals.is_empty() {
                        self.cx.e.apply_refusal_fallbacks(&own_refusals, &mut self.consts);
                    }
                    match self.cx.e.run_deferred_lint(pending_lint, own_refusals, true) {
                        Ok((msgs, extra_errors)) => {
                            let (rendered, _) = self.cx.e.command_messages_from(msgs, extra_errors, &top_ref);
                            refusal_msgs.extend(rendered);
                        }
                        Err(x) => {
                            refusal_extra.push(fatal_header_diagnostic(file_map, prev_cmd_start, format!("{x:?}")));
                        }
                    }
                }
                if is_cancelled() {
                    pending_import_lints.clear();
                    self.cx.e.suppress_elab_errors = false;
                    let last_idx = snap_idx.saturating_sub(1);
                    let valid_end = self.snapshots[last_idx].raw_end.min(new_text.len());
                    let _ = self.rollback_to(last_idx, new_text, true);
                    self.last_text = new_text[..valid_end].to_owned();
                    return ElaborateOutcome::Cancelled;
                }
                check_internal_failure!();
                if !extra_names.is_empty() {
                    let rest_refusals = if finish_ok
                        && let Some(kernel) = &mut self.cx.e.m.kernel
                    {
                        kernel.take_refusals_of(&self.cx.e.m.st, &extra_names)
                    } else {
                        Vec::new()
                    };
                    if !rest_refusals.is_empty() {
                        refusal_msgs.extend(
                            self.cx
                                .e
                                .report_kernel_refusals_messages(rest_refusals, &mut self.consts),
                        );
                    }
                }
                let removed = consts_before.saturating_sub(self.consts.len());
                if removed > 0 {
                    for s in &mut self.snapshots[snap_idx..] {
                        s.consts_len = s.consts_len.saturating_sub(removed);
                    }
                }
                let end = ($linters_end).min(self.snapshots.len());
                if ran_deferred_lint {
                    let linters = lean_meta::save_frontend_linters(&mut self.cx.e);
                    for s in &mut self.snapshots[snap_idx..end] {
                        s.linters = linters.clone();
                    }
                }
                let cp = if $take_cp
                    && finish_ok
                    && let Some(kernel) = &mut self.cx.e.m.kernel
                {
                    kernel.command_checkpoint(prev_env_len).ok()
                } else {
                    None
                };
                if !refusal_msgs.is_empty() || !refusal_extra.is_empty() {
                    let mut diags = messages_to_diagnostics(&refusal_msgs, file_map, self.silent_diagnostic_support);
                    diags.extend(refusal_extra);
                    if !diags.is_empty() {
                        emit(ElaborateEvent::Diagnostics {
                            diagnostics: diags.clone(),
                            is_incremental: true,
                        });
                        self.snapshots[snap_idx].diagnostics.extend(diags);
                    }
                    if !refusal_msgs.is_empty()
                        && let Some(fm) = self.lean_file_map.as_ref()
                    {
                        let idiags = messages_to_interactive_diags(
                            &mut self.cx.e,
                            fm.borrow(),
                            &refusal_msgs,
                            file_map,
                            self.has_widgets,
                        );
                        self.snapshots[snap_idx].interactive_diags.extend(idiags);
                    }
                    self.cached_doc = None;
                }
                if let Some(cp) = cp {
                    for s in &mut self.snapshots[snap_idx..end] {
                        if s.kernel.is_none() {
                            s.kernel = Some(cp.clone());
                        }
                    }
                }
            }};
        }

        macro_rules! flush_import_lints {
            ($take_cp:expr) => {
                check_internal_failure!();
                if !pending_import_lints.is_empty() {
                    let t_k0 = log_startup.then(std::time::Instant::now);
                    let mut fatal_err: Option<String> = None;
                    if let Some(kernel) = self.cx.e.m.kernel.as_mut()
                        && kernel.has_pending_imports()
                        && let Err(err) = kernel.flush_imports()
                    {
                        fatal_err = Some(format!("kernel import flush: {err}"));
                    }
                    if fatal_err.is_none() && !self.cx.e.m.kernel_pending.is_empty() {
                        if let Err(reason) = submit_declarations(&mut self.cx.e.m, &self.cx.unloaded, &mut stages) {
                            fatal_err = Some(reason);
                        }
                    }
                    let mut finish_ok = false;
                    if fatal_err.is_none() {
                        if let Some(kernel) = &mut self.cx.e.m.kernel {
                            if let Err(reason) = kernel.finish() {
                                fatal_err = Some(reason);
                            } else {
                                finish_ok = true;
                            }
                        }
                    }
                    check_internal_failure!();
                    if let Some(reason) = fatal_err
                        && let Some(first) = pending_import_lints.front()
                    {
                        let diag = fatal_header_diagnostic(file_map, first.cmd_start, reason);
                        emit(ElaborateEvent::Diagnostics {
                            diagnostics: vec![diag.clone()],
                            is_incremental: true,
                        });
                        self.snapshots[first.snap_idx].diagnostics.push(diag);
                        self.cached_doc = None;
                    }
                    while let Some(pk) = pending_import_lints.pop_front() {
                        let is_last = pending_import_lints.is_empty();
                        let linters_end = pending_import_lints
                            .front()
                            .map_or(self.snapshots.len(), |next| next.snap_idx);
                        finish_pending_entry!(pk, finish_ok, $take_cp && is_last, linters_end);
                    }
                    if let Some(t0) = t_k0 {
                        t_kern_ns += t0.elapsed().as_nanos();
                    }
                }
            };
        }

        macro_rules! drain_pending_kernel {
            () => { drain_pending_kernel!(true) };
            ($barrier:expr) => {
                check_internal_failure!();
                while let Some((through, pk)) = pending_kernel.pop_due(self.cx.e.m.kernel.as_ref(), $barrier) {
                    let t_k0 = log_startup.then(std::time::Instant::now);
                    let mut finish_ok = false;
                    if let Some(kernel) = &mut self.cx.e.m.kernel {
                        if let Err(reason) = kernel.finish_through(through) {
                            check_internal_failure!();
                            let diag = fatal_header_diagnostic(file_map, pk.cmd_start, reason);
                            emit(ElaborateEvent::Diagnostics {
                                diagnostics: vec![diag.clone()],
                                is_incremental: true,
                            });
                            self.snapshots[pk.snap_idx].diagnostics.push(diag);
                            self.cached_doc = None;
                        } else {
                            finish_ok = true;
                        }
                    }
                    let end = pending_kernel.front().map_or(self.snapshots.len(), |next| next.snap_idx);
                    finish_pending_entry!(pk, finish_ok, false, end);
                    if let Some(t0) = t_k0 {
                        t_kern_ns += t0.elapsed().as_nanos();
                    }
                }
            };
        }

        macro_rules! earliest_unlinted_snap {
            () => {{
                let first_import = pending_import_lints.front().map(|p| p.snap_idx);
                let pk_snap = pending_kernel.front().map(|p| p.snap_idx);
                pending_import_lints.clear();
                pending_kernel.clear();
                match (first_import, pk_snap) {
                    (Some(a), Some(b)) => a.min(b).saturating_sub(1),
                    (Some(a), None) | (None, Some(a)) => a.saturating_sub(1),
                    (None, None) => self.snapshots.len() - 1,
                }
            }};
        }

        // 4. Parse & elaborate commands from `keep` onward.
        loop {
            if is_cancelled() {
                let last_idx = earliest_unlinted_snap!();
                let valid_end = self.snapshots[last_idx].raw_end.min(new_text.len());
                let _ = self.rollback_to(last_idx, new_text, true);
                self.last_text = new_text[..valid_end].to_owned();
                return ElaborateOutcome::Cancelled;
            }
            let heap_start = lean_rt::obj::small_object_reserved();
            let cmd_start = self.fe.file.pos as usize;
            emit(ElaborateEvent::Progress {
                start_byte: cmd_start,
                end_byte: eof,
            });

            self.fe.file.verso = self.cx.e.scope_option("doc.verso").as_deref() == Some("true");
            self.fe.file.verso_module =
                self.cx.e.scope_option("doc.verso.module").map(|v| v == "true");
            let stx = {
                let mut src = Src::new(&mut self.cx.e, None);
                self.fe.next_command(&mut self.cx.ps, &mut src)
            };
            let cmd_raw_end = self.fe.file.pos as usize;
            let cmd_token_end = stx
                .tail_info()
                .and_then(crate::parse::stx::Info::end)
                .map_or(cmd_raw_end, |p| p as usize);

            let mut cmd_msgs: Vec<Rc<LogMessage>> = Vec::new();
            let mut extra_diags: Vec<LeanDiagnostic> = Vec::new();

            if let Some((d, _)) = self.fe.file.unsupported.iter().next() {
                flush_import_lints!(true);
                drain_pending_kernel!();
                let mut reason =
                    format!("parser {} is not supported", self.cx.e.m.st.names.display(*d));
                if let Some((_, cause)) = self.cx.ps.failures.iter().rev().find(|(decl, _)| decl == d) {
                    reason.push_str(&format!(": {cause}"));
                }
                extra_diags.push(fatal_header_diagnostic(file_map, cmd_start, reason));
            }
            let parse_errors = std::mem::take(&mut self.fe.file.errors);
            if !parse_errors.is_empty() {
                flush_import_lints!(true);
                drain_pending_kernel!();
                for (pos, end, msg) in parse_errors {
                    let _ = self.cx.e.log_parse_error(pos, end, msg);
                }
            }
            let (parse_msgs, _) = self.cx.e.take_command_messages();
            cmd_msgs.extend(parse_msgs);

            if Frontend::is_eoi(&self.cx.ps, &stx) {
                flush_import_lints!(true);
                drain_pending_kernel!();
                self.cx.e.enter_top_level_command(&stx, &self.fe.file.src);
                let eoi = stx.to_syntax();
                let _ = self
                    .cx
                    .e
                    .elab_eoi(&eoi)
                    .and_then(|()| self.cx.e.lean_meta_frontend_linters(&eoi));
                let (eoi_msgs, _) = self.cx.e.take_command_messages();
                cmd_msgs.extend(eoi_msgs);
                if is_cancelled() {
                    let last_idx = earliest_unlinted_snap!();
                    let valid_end = self.snapshots[last_idx].raw_end.min(new_text.len());
                    let _ = self.rollback_to(last_idx, new_text, true);
                    self.last_text = new_text[..valid_end].to_owned();
                    return ElaborateOutcome::Cancelled;
                }
                if let Some(kernel) = self.cx.e.m.kernel.as_mut()
                    && kernel.has_pending_imports()
                {
                    let t_k0 = log_startup.then(std::time::Instant::now);
                    if let Err(err) = kernel.flush_imports() {
                        extra_diags.push(fatal_header_diagnostic(
                            file_map,
                            cmd_start,
                            format!("kernel import flush: {err}"),
                        ));
                    }
                    if let Some(t0) = t_k0 {
                        t_kern_ns += t0.elapsed().as_nanos();
                    }
                }
                if !self.cx.e.m.kernel_pending.is_empty() {
                    drain_pending_kernel!();
                    let t_k0 = log_startup.then(std::time::Instant::now);
                    let extra_names: Vec<crate::name::Name> = self.cx.e.m.kernel_pending.iter().copied().collect();
                    if let Err(reason) = submit_declarations(&mut self.cx.e.m, &self.cx.unloaded, &mut stages) {
                        extra_diags.push(fatal_header_diagnostic(file_map, cmd_start, reason));
                    } else if let Some(kernel) = self.cx.e.m.kernel.as_ref() {
                        let last_snap = self.snapshots.len().saturating_sub(1);
                        pending_kernel.push(Some(kernel), heap_start, PendingKernel {
                            snap_idx: last_snap,
                            cmd_start,
                            env_len: self.cx.e.m.env.len(),
                            extra_names,
                            lint: None,
                        });
                    }
                    if let Some(t0) = t_k0 {
                        t_kern_ns += t0.elapsed().as_nanos();
                    }
                }
                drain_pending_kernel!();
                // Drain any remaining unowned kernel refusals at end of file.
                if let Some(kernel) = &mut self.cx.e.m.kernel {
                    if let Err(reason) = kernel.finish() {
                        extra_diags.push(fatal_header_diagnostic(file_map, cmd_start, reason));
                    } else {
                        let stray = kernel.take_refusals();
                        if !stray.is_empty() {
                            let consts_before = self.consts.len();
                            cmd_msgs.extend(
                                self.cx
                                    .e
                                    .report_kernel_refusals_messages(stray, &mut self.consts),
                            );
                            let removed = consts_before.saturating_sub(self.consts.len());
                            if removed > 0
                                && let Some(last) = self.snapshots.last_mut()
                            {
                                last.consts_len = last.consts_len.saturating_sub(removed);
                            }
                        }
                    }
                }
                check_internal_failure!();
                let mut diags =
                    messages_to_diagnostics(&cmd_msgs, file_map, self.silent_diagnostic_support);
                diags.extend(extra_diags);
                if !diags.is_empty() {
                    emit(ElaborateEvent::Diagnostics {
                        diagnostics: diags,
                        is_incremental: true,
                    });
                }
                break;
            }

            if !pending_kernel.is_empty() || !pending_import_lints.is_empty() {
                let barrier = self.cx.e.lints_in_place() || !self.cx.e.is_overlap_safe_command(&stx);
                if barrier {
                    flush_import_lints!(true);
                } else if !pending_kernel.is_empty() && let Some(kernel) = &mut self.cx.e.m.kernel {
                    // A latched failure belongs to its command, reported by finish_through.
                    let _ = kernel.poll_checks();
                }
                drain_pending_kernel!(barrier);
            }

            let terminal = Frontend::is_terminal(&self.cx.ps, &stx);
            let top_ref = stx.to_syntax();
            let mut cmd_const_names: Vec<crate::name::Name> = Vec::new();
            let mut captured_lint: Option<crate::elab::lean_meta::PendingCommandLint> = None;
            self.cx.e.enter_top_level_command(&stx, &self.fe.file.src);
            self.cx.e.suppress_elab_errors = stx.has_missing()
                && self.cx.e.scope_option("showPartialSyntaxErrors").as_deref() != Some("true");

            let t_cmd_elab0 = log_startup.then(std::time::Instant::now);
            let mut cmd_info = None;
            // Whether the command's linters had the kernel check its declarations: the kernel moved on.
            let mut lint_checked = false;
            let cmd = crate::elab::command::HandlerCommand::Elaborate(stx.clone());
            let mut todo = std::collections::VecDeque::from([(
                cmd,
                self.fe.file.src.clone(),
                None::<crate::elab::command::HandlerScope>,
            )]);
            while let Some((cmd, text_rc, hscope)) = todo.pop_front() {
                self.cx.e.set_parser_view(crate::elab::syntax_cmds::elab_host::ParserView {
                    scope: self.fe.scope().clone(),
                    aliases: self.aliases.clone(),
                    src: text_rc.clone(),
                });
                self.cx.e.parser_frontend = Some(Box::new(CommandParser::new(
                    self.fe.take(),
                    self.cx.ps.take(),
                    std::mem::take(&mut self.parser_entries),
                    None,
                    self.aliases.clone(),
                    text_rc.clone(),
                )));
                self.cx.e.info_readers += 1;
                self.cx.e.defer_task_logs = true;
                let r = self.cx.e.run_handler_command(cmd, hscope, crate::elab::command::Schedule::Ordered);
                self.cx.e.defer_task_logs = false;
                self.cx.e.info_readers -= 1;
                let (fe_back, ps_back, entries_back) = self.cx.e.parser_frontend.take()
                    .expect("command parser")
                    .into_any().downcast::<CommandParser>().expect("command parser").into_parts();
                self.fe.put(fe_back);
                self.cx.ps.put(ps_back);
                self.parser_entries = entries_back;
                if is_cancelled() {
                    break;
                }
                let r = if todo.is_empty() && self.cx.e.effects.commands.is_empty() {
                    let uses = self.cx.e.record_used_syntax_kinds(&top_ref, &self.cx.ps.builtin.kinds);
                    r.and(uses)
                } else {
                    r
                };
                if let Err(x) = r.or_else(|x| match x.into_caught() {
                    Err(interrupt) if interrupt.kind() == crate::meta::RuntimeLimit::Interrupt => {
                        interrupt.report();
                        Ok(())
                    }
                    x => Err(x.map_or_else(crate::meta::Runtime::raise, crate::meta::Caught::raise)),
                }) {
                    if crate::stack::take_exceeded() {
                        extra_diags.push(fatal_header_diagnostic(
                            file_map,
                            cmd_start,
                            "maximum recursion depth has been reached".into(),
                        ));
                    } else {
                        let x = lean_exception(&mut self.cx.e, x);
                        let is_error_ex = x.is_error();
                        let fallback_text = is_error_ex.then(|| x.message().map(|m| self.cx.e.error_text(m).to_owned())).flatten();
                        let had_own_error = self.cx.e.own_error_count() > 0;
                        let logged = self.cx.e.with_ref(&top_ref, |e| e.log_command_exception(x));
                        if !self.cx.e.suppress_elab_errors && is_error_ex && (logged.is_err() || (!had_own_error && self.cx.e.own_error_count() == 0)) {
                            let reason = fallback_text.unwrap_or_else(|| "command failed".into());
                            let _ = self.cx.e.with_ref(&top_ref, |e| e.log_at(&top_ref, crate::elab::log::Severity::Error, reason.into()));
                        }
                    }
                }
                let last_handler = todo.is_empty() && self.cx.e.effects.commands.is_empty();
                // The command's task logs around its linters, as the file frontend reports them.
                if !last_handler && let Err(x) = self.cx.e.report_task_logs(0) {
                    let _ = self.cx.e.with_ref(&top_ref, |e| e.log_command_exception(x));
                }
                if last_handler {
                    let lint_in_place = self.cx.e.lints_in_place();
                    self.cx.e.complete_command_info(0, &top_ref);
                    let all: Vec<crate::name::Name> = cmd_const_names.iter().copied().chain(self.cx.e.effects.consts.iter().map(|c| c.name)).collect();
                    let can_defer = !lint_in_place
                        && !all.is_empty()
                        && !terminal
                        && self.cx.e.m.kernel.is_some();
                    let mut deferred = false;
                    if can_defer {
                        let pending = self.cx.e.command_info(&top_ref).and_then(|info| {
                            info.map(|info| self.cx.e.capture_pending_lint(&top_ref, all.clone(), info)).transpose()
                        });
                        match pending {
                            Ok(Some(lint)) => {
                                cmd_info = Some(lint.info.clone());
                                captured_lint = Some(lint);
                                deferred = true;
                            }
                            Ok(None) => {}
                            Err(x) => {
                                let _ = self.cx.e.with_ref(&top_ref, |e| e.log_command_exception(x));
                            }
                        }
                    }
                    if !deferred {
                        flush_import_lints!(false);
                        drain_pending_kernel!();
                        let mut kernel_ready = !self.cx.e.m.kernel.as_ref().is_some_and(|k| k.has_pending_imports());
                        let needs_kernel = !all.is_empty();
                        if !kernel_ready && needs_kernel {
                            if let Some(kernel) = self.cx.e.m.kernel.as_mut() {
                                match kernel.flush_imports() {
                                    Ok(()) => kernel_ready = true,
                                    Err(err) => extra_diags.push(fatal_header_diagnostic(
                                        file_map,
                                        cmd_start,
                                        format!("kernel import flush: {err}"),
                                    )),
                                }
                            }
                        }
                        check_internal_failure!();
                        let mut later = Vec::new();
                        let mut later_packed = false;
                        match super::driver::lint_command_sync(&mut self.cx.e, &self.cx.unloaded, &mut stages, lean_meta::LintInput::Recorded(&top_ref), &all, &mut self.consts, lint_in_place, kernel_ready, std::convert::identity) {
                            Ok(l) => {
                                lint_checked = l.waited;
                                later = l.later;
                                later_packed = l.later_packed;
                                match l.linted {
                                    Ok(info) => cmd_info = info,
                                    Err(x) => {
                                        let _ = self.cx.e.with_ref(&top_ref, |e| e.log_command_exception(x));
                                    }
                                }
                            }
                            Err(reason) => extra_diags.push(fatal_header_diagnostic(file_map, cmd_start, reason)),
                        }
                        check_internal_failure!();
                        let mut consts = std::mem::take(&mut self.cx.e.effects.consts);
                        self.cx.e.apply_refusal_fallbacks(&later, &mut self.consts);
                        let reported = if later_packed {
                            self.cx.e.apply_refusal_fallbacks(&later, &mut consts);
                            Ok(())
                        } else if lint_in_place {
                            self.cx.e.report_task_logs_with(0, later, &mut consts)
                        } else if later.is_empty() {
                            Ok(())
                        } else {
                            self.cx.e.report_kernel_refusals_in_command(later, &mut consts)
                        };
                        self.cx.e.effects.consts = consts;
                        if let Err(x) = reported {
                            let _ = self.cx.e.with_ref(&top_ref, |e| e.log_command_exception(x));
                        }
                        let (elab_msgs, _) = self.cx.e.take_command_messages();
                        cmd_msgs.extend(elab_msgs);
                    }
                }
                let _ = self.cx.e.add_no_index_records();
                let effects = self.cx.e.take_effects();
                for p in &effects.parser {
                    if let crate::elab::command::ParserEffect::Register(
                        ParserEntry::Parser { decl, .. },
                        ..,
                    ) = p
                    {
                        self.registered_parser_decls.push(*decl);
                    }
                }
                {
                    let mut src = Src::new(&mut self.cx.e, None);
                    if let Err(x) = apply_parser_effects(
                        &mut self.fe,
                        &mut self.cx.ps,
                        &mut src,
                        &mut self.parser_entries,
                        effects.parser,
                    ) {
                        extra_diags.push(fatal_header_diagnostic(file_map, cmd_start, x));
                    }
                }
                cmd_const_names.extend(effects.consts.iter().map(|c| c.name));
                self.consts.extend(effects.consts);
                self.cx.e.module_records.extend(effects.entries.into_records());
                let handler: std::sync::Arc<str> = "".into();
                for (at, (c, scope)) in effects.commands.into_iter().enumerate() {
                    todo.insert(at, (c, handler.clone(), Some(scope)));
                }
            }

            if is_cancelled() {
                drop(captured_lint);
                let _ = self.cx.e.take_command_messages();
                let last_idx = earliest_unlinted_snap!();
                let valid_end = self.snapshots[last_idx].raw_end.min(new_text.len());
                let _ = self.rollback_to(last_idx, new_text, true);
                self.last_text = new_text[..valid_end].to_owned();
                return ElaborateOutcome::Cancelled;
            }

            self.cx.e.suppress_elab_errors = false;
            self.cx.e.leave_top_level_command();

            if let Some(t0) = t_cmd_elab0 {
                t_elab_ns += t0.elapsed().as_nanos();
            }
            let imports_in_flight = if let Some(kernel) = self.cx.e.m.kernel.as_mut()
                && kernel.has_pending_imports()
            {
                match kernel.try_flush_imports() {
                    Ok(done) => !done,
                    Err(err) => {
                        extra_diags.push(fatal_header_diagnostic(
                            file_map,
                            cmd_start,
                            format!("kernel import flush: {err}"),
                        ));
                        false
                    }
                }
            } else {
                false
            };
            if !imports_in_flight && !pending_import_lints.is_empty() {
                flush_import_lints!(false);
            }
            let has_pending_decls = !imports_in_flight && !self.cx.e.m.kernel_pending.is_empty();
            let mut submission_failed = false;
            let t_cmd_kern0 = log_startup.then(std::time::Instant::now);
            let mut extra_names: Vec<crate::name::Name> = Vec::new();
            if !imports_in_flight {
                let submitted_names: Vec<crate::name::Name> = if has_pending_decls {
                    self.cx.e.m.kernel_pending.iter().copied().collect()
                } else {
                    Vec::new()
                };
                if let Some(ref lint) = captured_lint {
                    if !submitted_names.is_empty() {
                        let own_set: rustc_hash::FxHashSet<crate::name::Name> = lint.frame.all.iter().copied().collect();
                        extra_names = submitted_names.into_iter().filter(|n| !own_set.contains(n)).collect();
                    }
                } else {
                    extra_names = submitted_names;
                    if !lint_checked && !cmd_const_names.is_empty() {
                        let mut seen: rustc_hash::FxHashSet<crate::name::Name> = extra_names.iter().copied().collect();
                        for &n in &cmd_const_names {
                            if seen.insert(n) {
                                extra_names.push(n);
                            }
                        }
                    }
                }
                if has_pending_decls {
                    if let Err(reason) = submit_declarations(&mut self.cx.e.m, &self.cx.unloaded, &mut stages) {
                        submission_failed = true;
                        extra_diags.push(fatal_header_diagnostic(file_map, cmd_start, reason));
                    }
                }
            }

            check_internal_failure!();
            let mut cmd_diags =
                messages_to_diagnostics(&cmd_msgs, file_map, self.silent_diagnostic_support);
            cmd_diags.extend(extra_diags);
            if !cmd_diags.is_empty() {
                emit(ElaborateEvent::Diagnostics {
                    diagnostics: cmd_diags.clone(),
                    is_incremental: true,
                });
            }

            if let Some(t0) = t_cmd_kern0 {
                t_kern_ns += t0.elapsed().as_nanos();
            }
            let t_cmd_snap0 = log_startup.then(std::time::Instant::now);
            let snap_input = cmd_info
                .or_else(|| self.cx.e.unlinted_info(&top_ref, &[]))
                .and_then(|info| self.cx.e.editor_input(info, cmd_raw_end));
            let interactive_diags = self
                .lean_file_map
                .as_ref()
                .map(|fm| {
                    messages_to_interactive_diags(
                        &mut self.cx.e,
                        fm.borrow(),
                        &cmd_msgs,
                        file_map,
                        self.has_widgets,
                    )
                })
                .unwrap_or_default();

            if let Some(t0) = t_cmd_snap0 {
                t_snap_input_ns += t0.elapsed().as_nanos();
            }
            let t_cmd_save0 = log_startup.then(std::time::Instant::now);
            self.cx.e.reset();
            let env_len = self.cx.e.m.env.len();
            let kernel_cp = if imports_in_flight || !self.cx.e.m.kernel_pending.is_empty() {
                None
            } else {
                self.cx.e.m.kernel.as_ref().and_then(|k| k.command_checkpoint(env_len).ok())
            };
            let snap = CommandSnapshot {
                raw_end: cmd_raw_end,
                token_end: cmd_token_end,
                elab: self.cx.e.save_command_snapshot(),
                linters: lean_meta::save_frontend_linters(&mut self.cx.e),
                kernel: kernel_cp,
                fe_saved: self.fe.save(),
                file_mark: self.fe.file.mark(),
                parser_entries_len: self.parser_entries.len(),
                registered_parser_decls_len: self.registered_parser_decls.len(),
                consts_len: self.consts.len(),
                diagnostics: cmd_diags,
                snap_input,
                cached_refs: None,
                interactive_diags,
            };
            if let Some(t0) = t_cmd_save0 {
                t_save_snap_ns += t0.elapsed().as_nanos();
            }
            let new_snap_idx = self.snapshots.len();
            self.snapshots.push(snap);
            if imports_in_flight {
                if captured_lint.is_some() || (!lint_checked && !cmd_const_names.is_empty()) {
                    let import_extra = if captured_lint.is_some() { Vec::new() } else { cmd_const_names };
                    pending_import_lints.push_back(PendingKernel {
                        snap_idx: new_snap_idx,
                        cmd_start,
                        env_len,
                        extra_names: import_extra,
                        lint: captured_lint,
                    });
                    if pending_import_lints.len() >= MAX_PENDING_IMPORT_LINTS {
                        flush_import_lints!(true);
                    }
                }
            } else if captured_lint.is_some() || !extra_names.is_empty() {
                let entry = PendingKernel {
                    snap_idx: new_snap_idx, cmd_start, env_len, extra_names, lint: captured_lint,
                };
                if submission_failed {
                    // There is no receipt for the failed submission. The command
                    // already owns the diagnostic, but its linter must still run in order.
                    drain_pending_kernel!();
                    finish_pending_entry!(entry, false, false, self.snapshots.len());
                } else {
                    pending_kernel.push(self.cx.e.m.kernel.as_ref(), heap_start, entry);
                }
            }
            self.cached_doc = None;
            elaborated_commands += 1;

            if !is_cancelled() {
                while let Some(action) = poll_action(cmd_raw_end) {
                    match action {
                        CooperativeAction::RpcKeepAlive(p) => {
                            let _ = self.rpc_keep_alive(&p);
                        }
                        CooperativeAction::RpcRelease(p) => {
                            let _ = self.rpc_release(&p);
                        }
                        CooperativeAction::Request { id, method, params_json } => {
                            active_request = Some(id);
                            flush_import_lints!(true);
                            drain_pending_kernel!();
                            let res = self.dispatch_request(&method, &params_json);
                            check_internal_failure!();
                            send_response(active_request.take().unwrap(), res);
                        }
                    }
                    if is_cancelled() {
                        break;
                    }
                }
            }

            if terminal {
                flush_import_lints!(true);
                drain_pending_kernel!();
                break;
            }
        }
        drain_pending_kernel!();

        if log_startup {
            eprintln!(
                "lsp elab summary: reused={keep} cmds={elaborated_commands} resubmitted={kernel_resubmitted} elab={}ms kernel={}ms snap_input={}ms save_snap={}ms",
                t_elab_ns / 1_000_000,
                t_kern_ns / 1_000_000,
                t_snap_input_ns / 1_000_000,
                t_save_snap_ns / 1_000_000,
            );
        }
        self.last_text = new_text.to_owned();
        ElaborateOutcome::Done {
            reused_commands: keep,
            elaborated_commands,
            kernel_resubmitted,
        }
    }

    pub(crate) fn add_sticky_diagnostic(&mut self, msg: String) {
        self.sticky_messages.retain(|m| m != &msg);
        self.sticky_messages.push(msg);
        self.cached_doc = None;
    }

    fn ensure_document(&mut self) -> Result<(lean_rt::obj::Obj, lean_rt::obj::Obj), String> {
        let init = self.init_params_obj.clone().ok_or_else(|| "initParams unavailable".to_owned())?;
        if let Some(doc) = &self.cached_doc {
            return Ok((doc.clone(), init));
        }
        let fm = self.lean_file_map.clone().ok_or_else(|| "fileMap unavailable".to_owned())?;
        let header = self
            .snapshots
            .first_mut()
            .and_then(|s| s.input(&mut self.cx.e))
            .ok_or_else(|| "header snapshot unavailable".to_owned())?;
        let snaps: Vec<lean_rt::obj::Obj> = self.snapshots.iter_mut().skip(1).filter_map(|s| s.input(&mut self.cx.e)).collect();
        let diags: Vec<lean_rt::obj::Obj> = self.snapshots.iter().flat_map(|s| s.interactive_diags.iter().cloned()).collect();
        let sticky: Vec<lean_rt::obj::Obj> = self
            .sticky_messages
            .iter()
            .filter_map(|m| self.cx.e.lean_meta_lsp_mk_sticky_diag(fm.borrow(), m).ok())
            .collect();
        fn refs(v: &[lean_rt::obj::Obj]) -> Vec<lean_rt::obj::Ref<'_>> { v.iter().map(|o| o.borrow()).collect() }
        let doc = self.cx.e.lean_meta_lsp_build_document(
            &self.uri,
            &self.module_name,
            self.doc_version,
            fm.borrow(),
            header.borrow(),
            &refs(&snaps),
            &refs(&diags),
            &refs(&sticky),
        )?;
        self.cached_doc = Some(doc.clone());
        Ok((doc, init))
    }

    pub(crate) fn rpc_connect(&mut self) -> Result<String, String> {
        let init = self.init_params_obj.as_ref().ok_or_else(|| "initParams unavailable".to_owned())?;
        self.cx.e.lean_meta_lsp_rpc_connect(fresh_rpc_session_id(), init.borrow())
    }

    pub(crate) fn rpc_keep_alive(&mut self, params_json: &str) -> Result<(), String> {
        self.cx.e.lean_meta_lsp_rpc_keep_alive(params_json)
    }

    pub(crate) fn rpc_release(&mut self, params_json: &str) -> Result<(), String> {
        self.cx.e.lean_meta_lsp_rpc_release(params_json)
    }

    pub(crate) fn handle_hover(&mut self, params_json: &str) -> Result<String, String> {
        let (doc, init) = self.ensure_document()?;
        self.cx.e.lean_meta_lsp_hover(doc.borrow(), init.borrow(), params_json)
    }

    pub(crate) fn handle_definition(&mut self, kind: usize, params_json: &str) -> Result<String, String> {
        let (doc, init) = self.ensure_document()?;
        self.cx.e.lean_meta_lsp_definition(doc.borrow(), init.borrow(), kind, params_json)
    }

    pub(crate) fn handle_plain_goal(&mut self, params_json: &str) -> Result<String, String> {
        let (doc, init) = self.ensure_document()?;
        self.cx.e.lean_meta_lsp_plain_goal(doc.borrow(), init.borrow(), params_json)
    }

    pub(crate) fn handle_plain_term_goal(&mut self, params_json: &str) -> Result<String, String> {
        let (doc, init) = self.ensure_document()?;
        self.cx.e.lean_meta_lsp_plain_term_goal(doc.borrow(), init.borrow(), params_json)
    }

    pub(crate) fn handle_rpc_call(&mut self, params_json: &str) -> Result<String, String> {
        let (doc, init) = self.ensure_document()?;
        self.cx.e.lean_meta_lsp_rpc_call(doc.borrow(), init.borrow(), params_json)
    }

    pub(crate) fn handle_lean_request(&mut self, fn_name: &str, params_json: &str) -> Result<String, String> {
        lsp_phase("request: begin");
        let (doc, init) = self.ensure_document()?;
        lsp_phase("request: document");
        let out = self.cx.e.lean_meta_lsp_request(fn_name, doc.borrow(), init.borrow(), params_json);
        lsp_phase(fn_name);
        out
    }

    pub(crate) fn collect_module_refs(&mut self, is_cancelled: &dyn Fn() -> bool) -> Result<Option<String>, String> {
        let fm = self.lean_file_map.clone().ok_or_else(|| "fileMap unavailable".to_owned())?;
        let header = self
            .snapshots
            .first_mut()
            .and_then(|s| s.input(&mut self.cx.e))
            .ok_or_else(|| "header snapshot unavailable".to_owned())?;
        for i in 0..self.snapshots.len() {
            if is_cancelled() {
                return Ok(None);
            }
            if self.snapshots[i].cached_refs.is_none()
                && let Some(snap) = self.snapshots[i].input(&mut self.cx.e)
            {
                let refs = self.cx.e.lean_meta_lsp_collect_snap_refs(fm.borrow(), snap.borrow())?;
                self.snapshots[i].cached_refs = Some(refs);
            }
        }
        if is_cancelled() {
            return Ok(None);
        }
        let cached: Vec<lean_rt::obj::Obj> = self
            .snapshots
            .iter()
            .filter_map(|s| s.cached_refs.clone())
            .collect();
        let part_refs: Vec<lean_rt::obj::Ref<'_>> = cached.iter().map(|o| o.borrow()).collect();
        self.cx
            .e
            .lean_meta_lsp_encode_module_refs(self.doc_version, &self.module_name, header.borrow(), &part_refs)
            .map(Some)
    }

    pub(crate) fn dispatch_request(&mut self, method: &str, params_json: &str) -> Result<String, String> {
        match method {
            "$/lean/rpc/connect" => self.rpc_connect(),
            "textDocument/hover" => self.handle_hover(params_json),
            "textDocument/declaration" => self.handle_definition(0, params_json),
            "textDocument/definition" => self.handle_definition(1, params_json),
            "textDocument/typeDefinition" => self.handle_definition(2, params_json),
            "$/lean/plainGoal" => self.handle_plain_goal(params_json),
            "$/lean/plainTermGoal" => self.handle_plain_term_goal(params_json),
            "$/lean/rpc/call" => self.handle_rpc_call(params_json),
            "textDocument/completion" => self.handle_lean_request("LeapServer.handleCompletion", params_json),
            "completionItem/resolve" => self.handle_lean_request("LeapServer.handleCompletionItemResolve", params_json),
            "textDocument/documentHighlight" => self.handle_lean_request("LeapServer.handleDocumentHighlight", params_json),
            "textDocument/documentSymbol" => self.handle_lean_request("LeapServer.handleDocumentSymbol", params_json),
            "textDocument/foldingRange" => self.handle_lean_request("LeapServer.handleFoldingRange", params_json),
            "textDocument/signatureHelp" => self.handle_lean_request("LeapServer.handleSignatureHelp", params_json),
            "textDocument/semanticTokens/full" => self.handle_lean_request("LeapServer.handleSemanticTokensFull", params_json),
            "textDocument/semanticTokens/range" => self.handle_lean_request("LeapServer.handleSemanticTokensRange", params_json),
            "textDocument/inlayHint" => self.handle_lean_request("LeapServer.handleInlayHints", params_json),
            "textDocument/codeAction" => self.handle_lean_request("LeapServer.handleCodeAction", params_json),
            "codeAction/resolve" => self.handle_lean_request("LeapServer.handleCodeActionResolve", params_json),
            _ => Err(format!("No request handler found for '{method}'")),
        }
    }
}

fn collect_import_nodes(
    stx: &crate::syntax::Syntax,
    import_kind: Name,
    out: &mut Vec<crate::syntax::Syntax>,
) {
    if stx.kind() == import_kind {
        out.push(stx.clone());
        return;
    }
    for child in stx.args() {
        collect_import_nodes(child, import_kind, out);
    }
}

struct HeaderInfo {
    input: Option<lean_meta::EditorInput>,
    diagnostics: Vec<LeanDiagnostic>,
    interactive: Vec<lean_rt::obj::Obj>,
}

/// An unchanged import list preserves the environment. The header syntax,
/// messages and import locations all belong to the current source text.
fn header_info(
    e: &mut crate::elab::Elab<crate::meta::Meta>,
    fe: &mut Frontend,
    stx: &crate::syntax::Syntax,
    file_map: &FileMap,
    lean_file_map: Option<&lean_rt::obj::Obj>,
    silent_diagnostic_support: bool,
    has_widgets: bool,
) -> HeaderInfo {
    let mut diagnostics = Vec::new();
    for (pos, end, msg) in std::mem::take(&mut fe.file.errors) {
        let _ = e.log_parse_error(pos, end, msg);
    }
    if let Err(x) = e.lean_meta_header_checks(stx) {
        diagnostics.push(fatal_header_diagnostic(file_map, 0, message(e, x)));
    }
    let (messages, _) = e.take_command_messages();
    diagnostics.extend(messages_to_diagnostics(&messages, file_map, silent_diagnostic_support));
    let trees = build_header_info_trees(e, stx);
    let input = e.unlinted_info(stx, &trees)
        .and_then(|info| e.editor_input(info, fe.file.pos as usize));
    let interactive = lean_file_map.map(|fm| {
        messages_to_interactive_diags(e, fm.borrow(), &messages, file_map, has_widgets)
    }).unwrap_or_default();
    HeaderInfo { input, diagnostics, interactive }
}

/// Build `InfoTree` nodes for header `import` commands so `GoTo.locationLinksFromImport` resolves
/// go-to-definition on imported module names.
fn build_header_info_trees(
    e: &mut crate::elab::Elab<crate::meta::Meta>,
    header_stx: &crate::syntax::Syntax,
) -> Vec<crate::elab::info_tree::Tree> {
    use crate::elab::info_tree::{Context, Elaborator, Info, Tree};
    let import_kind = e.m.n("Lean.Parser.Module.import");
    let mut imports = Vec::new();
    collect_import_nodes(header_stx, import_kind, &mut imports);
    if imports.is_empty() {
        return Vec::new();
    }
    let import_elab = e.m.n("import");
    let children: Vec<Tree> = imports
        .into_iter()
        .map(|stx| {
            Tree::Node(
                Info::Command { elaborator: Elaborator::Decl(import_elab), stx },
                Vec::new(),
            )
        })
        .collect();
    let root = Tree::Context(
        Context::Command,
        Box::new(Tree::Node(
            Info::Command { elaborator: Elaborator::Anonymous, stx: header_stx.clone() },
            children,
        )),
    );
    vec![root]
}

fn messages_to_interactive_diags(
    e: &mut crate::elab::Elab<crate::meta::Meta>,
    lean_file_map: lean_rt::obj::Ref<'_>,
    msgs: &[Rc<LogMessage>],
    file_map: &FileMap,
    has_widgets: bool,
) -> Vec<lean_rt::obj::Obj> {
    let mut out = Vec::new();
    for m in msgs {
        if m.reported {
            continue;
        }
        let start_byte = file_map.lsp_to_utf8(file_map.lean_pos_to_lsp(m.line, m.column));
        let end_byte = m
            .end
            .map(|(el, ec)| file_map.lsp_to_utf8(file_map.lean_pos_to_lsp(el, ec)));
        match e.lean_meta_lsp_msg_to_interactive_diag(
            lean_file_map,
            m,
            start_byte,
            end_byte,
            has_widgets,
        ) {
            Ok(diag) => out.push(diag),
            Err(err) => {
                if crate::cli::is_verbose()
                    || std::env::var_os("LEAP_LSP_STATS").is_some()
                {
                    eprintln!("leap-lsp: msg_to_interactive_diag failed: {err}");
                }
            }
        }
    }
    out
}

/// Generate a non-zero, non-repeating 64-bit RPC session ID using OS entropy so session IDs
/// never collide across open files, Restart File, or Server Restart (matching stock
/// `RpcSession.new`, without altering `IO.getRandomBytes`'s determinism for file builds).
fn fresh_rpc_session_id() -> u64 {
    static COUNTER: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(1);
    let seq = COUNTER.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    let mut buf = [0u8; 8];
    let mut id = if std::fs::File::open("/dev/urandom")
        .and_then(|mut f| std::io::Read::read_exact(&mut f, &mut buf))
        .is_ok()
    {
        u64::from_le_bytes(buf)
    } else {
        let nanos = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .map_or(0, |d| d.as_nanos() as u64);
        nanos.wrapping_mul(0x9E37_79B9_7F4A_7C15)
            ^ ((std::process::id() as u64) << 32)
            ^ seq
    };
    if id == 0 {
        id = seq.max(1);
    }
    id
}

#[cfg(test)]
mod tests {
    use super::{fresh_rpc_session_id, layer_split};
    use crate::build::deps::Layers;

    #[test]
    fn header_error_beyond_eof_uses_lean_position() {
        let map = super::FileMap::new("import Init\n/-");
        let (pos, msg) = super::plan::parse_imports(map.text()).err().unwrap();
        let start = super::fatal_header_diagnostic(&map, pos, msg).range.start;
        assert_eq!((start.line, start.character), (1, 1));
    }

    #[test]
    fn fresh_rpc_session_ids_are_nonzero_and_distinct() {
        let a = fresh_rpc_session_id();
        let b = fresh_rpc_session_id();
        let c = fresh_rpc_session_id();
        assert_ne!(a, 0);
        assert_ne!(b, 0);
        assert_ne!(c, 0);
        assert_ne!(a, b);
        assert_ne!(b, c);
        assert_ne!(a, c);
    }

    /// A workspace set: the toolchain's 2 modules, Mathlib.Foo of the dependency set, then the root's Clean.First and
    /// Clean.Second.
    #[test]
    fn a_root_module_builds_over_the_dependency_layer_and_a_dependency_over_the_toolchain() {
        let layers = Layers { toolchain: 2, base: 3 };
        // The first root module still splits at the dependency layer, sharing its snapshot with the second.
        assert_eq!(layer_split(layers, Some(3)), 3);
        assert_eq!(layer_split(layers, Some(4)), 3);
        assert_eq!(layer_split(layers, Some(2)), 2);
        assert_eq!(layer_split(layers, None), 3);
    }
}
