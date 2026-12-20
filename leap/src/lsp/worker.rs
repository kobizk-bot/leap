//! Per-file LSP worker (`leap-elab lsp-worker`, and the worker a template forks for the file).
//!
//! Runs a dedicated reader thread that tracks the newest document version and answers
//! lightweight requests (`textDocument/documentColor`) immediately, while the main thread
//! owns the `LspSession` (incremental elaborator + command snapshots + kernel worker) and
//! cooperatively cancels stale elaborations whenever a newer `didChange` arrives.
#![forbid(unsafe_code)]
use crate::build::lsp_env::{
    CooperativeAction, ElaborateEvent, ElaborateOutcome, LspSession, SessionConfig,
    fatal_header_diagnostic,
};
use crate::lsp::file_map::FileMap;
use crate::lsp::jsonrpc::{self, ErrorCode, Message, RequestId};
use crate::lsp::protocol::*;
use serde_json::{Value, json};
use std::io::{self, BufReader, BufWriter};
use std::os::unix::net::UnixStream;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, AtomicI64, Ordering};
use std::sync::{Arc, Mutex, mpsc};
use std::thread;

#[derive(serde::Serialize, serde::Deserialize)]
pub(super) enum WorkerEvent {
    DidChange(DidChangeTextDocumentParams),
    WaitForDiagnostics { id: RequestId, version: i64 },
    StaleDependency,
    RpcKeepAlive(String),
    RpcRelease(String),
    Request { id: RequestId, method: String, params_json: String },
    Cancel(RequestId),
    Exit,
}

fn send_server_envelope(io_out: &WorkerIo, id: RequestId, raw: Result<String, String>) -> io::Result<()> {
    match raw {
        Ok(json_str) => match serde_json::from_str::<Value>(&json_str) {
            Ok(Value::Object(mut map)) => {
                if let Some(ok_val) = map.remove("ok") {
                    io_out.write_msg(&Message::response(id, ok_val))
                } else if let Some(Value::Object(err)) = map.remove("error") {
                    let code = err
                        .get("code")
                        .and_then(Value::as_i64)
                        .unwrap_or(ErrorCode::InternalError as i64) as i32;
                    let msg = err
                        .get("message")
                        .and_then(Value::as_str)
                        .unwrap_or("request error")
                        .to_owned();
                    io_out.write_msg(&Message::ResponseError { id, code, message: msg, data: None })
                } else {
                    io_out.write_msg(&Message::error(
                        id,
                        ErrorCode::InternalError,
                        format!("malformed server response: {json_str}"),
                    ))
                }
            }
            Ok(_) | Err(_) => io_out.write_msg(&Message::error(
                id,
                ErrorCode::InternalError,
                format!("invalid server response JSON: {json_str}"),
            )),
        },
        Err(e) => io_out.write_msg(&Message::error(id, ErrorCode::InternalError, e)),
    }
}

/// Check whether a queued interactive request can be answered cooperatively using snapshots
/// elaborated up to `elaborated_end` bytes (so queries above a slow tactic do not starve).
fn request_ready_at(method: &str, params_json: &str, file_map: &FileMap, elaborated_end: usize) -> bool {
    if method == "$/lean/rpc/connect" {
        return true;
    }
    if matches!(
        method,
        "textDocument/documentHighlight"
            | "textDocument/documentSymbol"
            | "textDocument/foldingRange"
            | "textDocument/semanticTokens/full"
            | "textDocument/semanticTokens/range"
            | "textDocument/inlayHint"
            | "textDocument/codeAction"
            | "codeAction/resolve"
            | "completionItem/resolve"
    ) {
        return false;
    }
    let Ok(val) = serde_json::from_str::<Value>(params_json) else {
        return false;
    };
    let Some(pos_val) = val.get("position") else {
        return false;
    };
    let Ok(pos) = serde_json::from_value::<Position>(pos_val.clone()) else {
        return false;
    };
    file_map.lsp_to_utf8(pos) < elaborated_end
}

/// Neutral LSP response when the file header failed to import/parse, so VS Code does not spam
/// `-32603 InternalError` popups on background editor queries while the user fixes imports.
fn empty_response_for_header_error(method: &str) -> Option<Value> {
    match method {
        "textDocument/documentSymbol"
        | "textDocument/foldingRange"
        | "textDocument/inlayHint"
        | "textDocument/codeAction"
        | "textDocument/documentHighlight"
        | "textDocument/references"
        | "textDocument/definition"
        | "textDocument/typeDefinition"
        | "textDocument/declaration"
        | "textDocument/completion" => Some(json!([])),
        "textDocument/semanticTokens/full" | "textDocument/semanticTokens/range" => {
            Some(json!({ "data": [] }))
        }
        "textDocument/hover"
        | "textDocument/signatureHelp"
        | "textDocument/prepareRename"
        | "textDocument/prepareCallHierarchy"
        | "$/lean/prepareModuleHierarchy"
        | "$/lean/plainGoal"
        | "$/lean/plainTermGoal" => Some(Value::Null),
        _ => None,
    }
}

fn dispatch_worker_request(
    session: Option<&mut LspSession>,
    io_out: &WorkerIo,
    id: RequestId,
    method: &str,
    params_json: &str,
) -> io::Result<()> {
    let Some(sess) = session else {
        if let Some(empty) = empty_response_for_header_error(method) {
            return io_out.write_msg(&Message::response(id, empty));
        }
        return io_out.write_msg(&Message::error(
            id,
            ErrorCode::InternalError,
            "File session unavailable.",
        ));
    };
    let raw = sess.dispatch_request(method, params_json);
    send_server_envelope(io_out, id, raw)
}

struct WorkerIo {
    out: Out,
    uri: String,
    incremental_diagnostic_support: bool,
    /// Sticky diagnostics (e.g. `$/lean/staleDependency`), preserved across edits until worker restart.
    sticky_diags: Vec<LeanDiagnostic>,
    /// Accumulated non-sticky diagnostics for the current version.
    accumulated_diags: Vec<LeanDiagnostic>,
}

impl WorkerIo {
    fn write_msg(&self, msg: &Message) -> io::Result<()> {
        let mut guard = self.out.lock().expect("stdout lock");
        jsonrpc::write_message(&mut *guard, msg)
    }

    fn emit_progress(&self, version: i64, processing: Vec<LeanFileProgressProcessingInfo>) -> io::Result<()> {
        let params = LeanFileProgressParams {
            text_document: VersionedTextDocumentIdentifier {
                uri: self.uri.clone(),
                version: Some(version),
            },
            processing,
        };
        self.write_msg(&Message::notification(
            "$/lean/fileProgress",
            serde_json::to_value(params).expect("serialize LeanFileProgressParams"),
        ))
    }

    fn emit_diagnostics(&mut self, version: i64, diagnostics: Vec<LeanDiagnostic>, incremental: bool) -> io::Result<()> {
        if !incremental {
            self.accumulated_diags = diagnostics.clone();
        } else {
            self.accumulated_diags.extend(diagnostics.iter().cloned());
        }
        let (payload, is_inc) = if self.incremental_diagnostic_support && incremental {
            (diagnostics, Some(true))
        } else {
            let mut full = self.sticky_diags.clone();
            full.extend(self.accumulated_diags.iter().cloned());
            (full, self.incremental_diagnostic_support.then_some(false))
        };
        let params = PublishDiagnosticsParams {
            uri: self.uri.clone(),
            version: Some(version),
            is_incremental: is_inc,
            diagnostics: payload,
        };
        self.write_msg(&Message::notification(
            "textDocument/publishDiagnostics",
            serde_json::to_value(params).expect("serialize PublishDiagnosticsParams"),
        ))
    }

    fn emit_setup_progress(&self, version: i64, file_map: &FileMap, message: &str) -> io::Result<()> {
        let diag = LeanDiagnostic {
            range: Range {
                start: Position { line: 0, character: 0 },
                end: Position { line: 1, character: 0 },
            },
            full_range: Some(Range {
                start: Position { line: 0, character: 0 },
                end: file_map.end_position(),
            }),
            severity: Some(DiagnosticSeverity::Information as u8),
            is_silent: None,
            code: None,
            source: Some("Lean 4".into()),
            message: message.to_owned(),
            tags: None,
            lean_tags: None,
        };
        let params = PublishDiagnosticsParams {
            uri: self.uri.clone(),
            version: Some(version),
            is_incremental: self.incremental_diagnostic_support.then_some(false),
            diagnostics: vec![diag],
        };
        self.write_msg(&Message::notification(
            "textDocument/publishDiagnostics",
            serde_json::to_value(params).expect("serialize setup progress diagnostic"),
        ))
    }

    fn emit_module_refs_json(&self, json_str: &str) -> io::Result<()> {
        if let Ok(val) = serde_json::from_str::<Value>(json_str) {
            return self.write_msg(&Message::notification("$/leap/moduleRefs", val));
        }
        Ok(())
    }

    fn emit_module_refs_failure(&self, version: i64, module: &str) -> io::Result<()> {
        self.write_msg(&Message::notification(
            "$/leap/moduleRefs",
            json!({
                "version": version,
                "module": module,
                "isSetupFailure": true,
                "directImports": [],
                "references": [],
                "decls": {}
            }),
        ))
    }

    fn append_sticky_diagnostic(&mut self, version: i64, diagnostic: LeanDiagnostic) -> io::Result<()> {
        self.sticky_diags.retain(|d| d.message != diagnostic.message);
        self.sticky_diags.push(diagnostic);
        let mut full = self.sticky_diags.clone();
        full.extend(self.accumulated_diags.iter().cloned());
        let params = PublishDiagnosticsParams {
            uri: self.uri.clone(),
            version: Some(version),
            is_incremental: self.incremental_diagnostic_support.then_some(false),
            diagnostics: full,
        };
        self.write_msg(&Message::notification(
            "textDocument/publishDiagnostics",
            serde_json::to_value(params).expect("serialize PublishDiagnosticsParams"),
        ))
    }
}

/// The worker's protocol output.
type Out = Arc<Mutex<BufWriter<Box<dyn io::Write + Send>>>>;

/// Read the protocol `input`: answer what needs no session at once, track the newest document version and
/// cancellation, and pass the rest to `tx`.
fn read_events(
    mut input: Box<dyn io::BufRead + Send>,
    tx: mpsc::Sender<WorkerEvent>,
    reader_latest: Arc<AtomicI64>,
    reader_exiting: Arc<AtomicBool>,
    reader_out: Out,
) {
    loop {
        let read = jsonrpc::read_message(&mut input);
        match read {
            Ok(Some(Message::Notification { method, params })) => match method.as_str() {
                "exit" => {
                    reader_exiting.store(true, Ordering::Release);
                    crate::lsp::set_cancelled(true);
                    let _ = tx.send(WorkerEvent::Exit);
                    break;
                }
                "textDocument/didChange" => {
                    if let Ok(change) = serde_json::from_value::<DidChangeTextDocumentParams>(params) {
                        let next_v = change
                            .text_document
                            .version
                            .unwrap_or_else(|| reader_latest.load(Ordering::Acquire) + 1);
                        reader_latest.store(next_v, Ordering::Release);
                        crate::lsp::set_cancelled(true);
                        if tx.send(WorkerEvent::DidChange(change)).is_err() {
                            break;
                        }
                    }
                }
                "$/cancelRequest" => {
                    if let Ok(cancel) = serde_json::from_value::<CancelParams>(params) {
                        let _ = tx.send(WorkerEvent::Cancel(cancel.id));
                    }
                }
                "$/lean/staleDependency" => {
                    let _ = tx.send(WorkerEvent::StaleDependency);
                }
                "$/lean/rpc/keepAlive" => {
                    let _ = tx.send(WorkerEvent::RpcKeepAlive(params.to_string()));
                }
                "$/lean/rpc/release" => {
                    let _ = tx.send(WorkerEvent::RpcRelease(params.to_string()));
                }
                "textDocument/didSave" => {}
                _ => {}
            },
            Ok(Some(Message::Request { id, method, params })) => match method.as_str() {
                "textDocument/documentColor" => {
                    let mut guard = reader_out.lock().expect("stdout lock");
                    let _ = jsonrpc::write_message(&mut *guard, &Message::response(id, Value::Array(Vec::new())));
                }
                "textDocument/waitForDiagnostics" => {
                    match serde_json::from_value::<WaitForDiagnosticsParams>(params) {
                        Ok(wait) => {
                            if tx.send(WorkerEvent::WaitForDiagnostics { id, version: wait.version }).is_err() {
                                break;
                            }
                        }
                        Err(e) => {
                            let mut guard = reader_out.lock().expect("stdout lock");
                            let _ = jsonrpc::write_message(
                                &mut *guard,
                                &Message::error(id, ErrorCode::InvalidParams, format!("invalid waitForDiagnostics params: {e}")),
                            );
                        }
                    }
                }
                "textDocument/hover"
                | "textDocument/definition"
                | "textDocument/declaration"
                | "textDocument/typeDefinition"
                | "textDocument/completion"
                | "completionItem/resolve"
                | "textDocument/documentHighlight"
                | "textDocument/documentSymbol"
                | "textDocument/foldingRange"
                | "textDocument/signatureHelp"
                | "textDocument/semanticTokens/full"
                | "textDocument/semanticTokens/range"
                | "textDocument/inlayHint"
                | "textDocument/codeAction"
                | "codeAction/resolve"
                | "$/lean/plainGoal"
                | "$/lean/plainTermGoal"
                | "$/lean/rpc/connect"
                | "$/lean/rpc/call" => {
                    if tx
                        .send(WorkerEvent::Request { id, method, params_json: params.to_string() })
                        .is_err()
                    {
                        break;
                    }
                }
                _ => {
                    let mut guard = reader_out.lock().expect("stdout lock");
                    let _ = jsonrpc::write_message(
                        &mut *guard,
                        &Message::error(id, ErrorCode::MethodNotFound, format!("No request handler found for '{method}'")),
                    );
                }
            },
            Ok(Some(_)) => {}
            Ok(None) | Err(_) => {
                reader_exiting.store(true, Ordering::Release);
                crate::lsp::set_cancelled(true);
                let _ = tx.send(WorkerEvent::Exit);
                break;
            }
        }
    }
}

/// What an `lsp-worker` hands the watchdog once its template is listening, before draining its stdin pipe and exiting.
#[derive(serde::Serialize, serde::Deserialize)]
pub(super) struct HandoffReady {
    pub(super) socket: String,
    pub(super) init: WorkerInitParams,
    pub(super) config: SessionConfig,
    pub(super) module_name: String,
    pub(super) emitted_setup_progress: bool,
}

/// The final events `lsp-worker` drained from its stdin pipe after the watchdog closed it for handoff.
#[derive(serde::Serialize, serde::Deserialize)]
pub(super) struct HandoffDrain {
    pub(super) latest_version: i64,
    pub(super) pending: Vec<WorkerEvent>,
}

/// What the watchdog hands the worker a template forked for its file: the session to open, the document at the
/// version it opens, and the events read meanwhile.
#[derive(serde::Serialize, serde::Deserialize)]
pub(super) struct Handoff {
    /// Where this worker leaves the message of a cache failure it ends on, for the watchdog (`build::partial::fatal`).
    pub(super) cache_failure: std::path::PathBuf,
    /// Where it records the artifact of that failure, which the watchdog evicts before it starts the file's worker again.
    pub(super) cache_evict: std::path::PathBuf,
    pub(super) init: WorkerInitParams,
    pub(super) config: SessionConfig,
    pub(super) module_name: String,
    pub(super) latest_version: i64,
    pub(super) pending: Vec<WorkerEvent>,
    pub(super) emitted_setup_progress: bool,
}

/// `lsp-worker`: the worker of a file. It resolves the file's workspace (and rebuilds stale dependencies when asked)
/// like stock's `FileWorker.lean:setupImports`, then hands the session over to a worker the template of its base
/// forks for it ([`super::template`]) and relays the protocol between the watchdog and that worker; a file whose
/// header fails, here or in the template, it serves itself, with no session.
pub fn run(_args: &[String]) -> i32 {
    let protocol_out: Out = match crate::lsp::take_protocol_stdout() {
        Ok(w) => Arc::new(Mutex::new(BufWriter::new(Box::new(w) as Box<dyn io::Write + Send>))),
        Err(e) => {
            eprintln!("leap-lsp-worker: failed to detach protocol stdout: {e}");
            return 1;
        }
    };
    let mut stdin = BufReader::new(io::stdin());

    let init: WorkerInitParams = match jsonrpc::read_message(&mut stdin) {
        Ok(Some(Message::Notification { method, params })) if method == "$/leap/workerInit" => {
            match serde_json::from_value(params) {
                Ok(p) => p,
                Err(e) => {
                    eprintln!("leap-lsp-worker: invalid workerInit params: {e}");
                    return 1;
                }
            }
        }
        Ok(None) => return 0,
        _ => return 1,
    };

    let latest_version = Arc::new(AtomicI64::new(init.version));
    let exiting = Arc::new(AtomicBool::new(false));
    let (tx, rx) = mpsc::channel::<WorkerEvent>();
    // Dedicated stdin reader thread so `didChange` preempts in-flight elaboration immediately
    // and `textDocument/documentColor` never blocks on elaboration.
    {
        let (latest, exiting, out) = (latest_version.clone(), exiting.clone(), protocol_out.clone());
        thread::spawn(move || read_events(Box::new(stdin), tx, latest, exiting, out));
    }

    let io_out = WorkerIo {
        out: protocol_out.clone(),
        uri: init.uri.clone(),
        incremental_diagnostic_support: init.incremental_diagnostic_support,
        sticky_diags: Vec::new(),
        accumulated_diags: Vec::new(),
    };
    let file_map = FileMap::new(&init.text);
    let version = init.version;

    // Resolve workspace setup (and rebuild stale dependencies when requested) inside the worker,
    // streaming progress diagnostics to the editor just like stock `FileWorker.lean:setupImports`.
    crate::build::lsp_env::lsp_phase("worker: start");
    let mut emitted_setup_progress = false;
    let setup = {
        let exiting_ref = &exiting;
        let is_cancelled = || exiting_ref.load(Ordering::Acquire);
        let mut on_progress = |line: &str| {
            emitted_setup_progress = true;
            let _ = io_out.emit_setup_progress(version, &file_map, line);
        };
        crate::cli::resolve_lsp_document_with_progress(
            &init.uri,
            &init.text,
            Path::new(&init.workspace_dir),
            init.lake_mode,
            init.dependency_build_mode,
            &mut on_progress,
            &is_cancelled,
        )
    };
    if exiting.load(Ordering::Acquire) {
        return 0;
    }

    crate::build::lsp_env::lsp_phase("worker: workspace setup");
    let toolchain_override = (!setup.toolchain_dir.as_os_str().is_empty()).then_some(setup.toolchain_dir.as_path());
    let src_search_override = (!setup.src_search_path.is_empty()).then_some(setup.src_search_path.clone());

    let setup_notif = WorkerSetupParams {
        uri: init.uri.clone(),
        module_name: setup.module_name.clone(),
        src_search_path: setup.src_search_path,
        import_closure: setup.import_closure,
        workspace_modules: setup.workspace_modules,
    };
    let _ = io_out.write_msg(&Message::notification(
        "$/leap/workerSetup",
        serde_json::to_value(setup_notif).expect("serialize WorkerSetupParams"),
    ));
    let module_name = setup.module_name;
    let failed = |io_out: &mut WorkerIo, pos: usize, err: String| {
        let diag = fatal_header_diagnostic(&file_map, pos, err);
        let _ = io_out.emit_diagnostics(version, vec![diag], false);
        let _ = io_out.emit_progress(
            version,
            vec![LeanFileProgressProcessingInfo {
                range: Range { start: Position { line: 0, character: 0 }, end: file_map.end_position() },
                kind: LeanFileProgressKind::FatalError as u8,
            }],
        );
        let _ = io_out.emit_module_refs_failure(version, &module_name);
    };
    let serve_failed = |mut io_out: WorkerIo, rx: mpsc::Receiver<WorkerEvent>, pos: usize, err: String| {
        failed(&mut io_out, pos, err);
        serve(Loop { io_out, file_map: FileMap::new(&init.text), version, processed_version: version, latest_version: latest_version.clone(),
            exiting: exiting.clone(), rx, module_name: module_name.clone() }, None)
    };
    if let Some(err) = setup.startup_error {
        return serve_failed(io_out, rx, 0, err);
    }
    let config = SessionConfig {
        set_dir: setup.set_dir,
        uri: init.uri.clone(),
        file_path: setup.file_path,
        module_name: module_name.clone(),
        settings: setup.module_settings,
        natives: setup.natives.iter().map(|(k, v)| (k.clone(), PathBuf::from(v))).collect(),
        precompiled: setup.precompiled,
        silent_diagnostic_support: init.silent_diagnostic_support,
        init_params_json: init.init_params_json.clone(),
        has_widgets: init.has_widgets,
    };
    let socket = LspSession::base_spec(&config, &init.text).and_then(|spec| {
        super::template::ensure(spec, toolchain_override, src_search_override.as_deref(), &mut || {
            emitted_setup_progress = true;
            let _ = io_out.emit_setup_progress(version, &file_map, "Loading the workspace's dependencies...");
        })
        .map_err(|e| (0, e))
    });
    let socket = match socket {
        Ok(socket) => socket,
        Err((pos, err)) => return serve_failed(io_out, rx, pos, err),
    };
    // Tell the watchdog the template is listening so it can close our stdin pipe, receive any drained
    // events, and connect directly to the template — letting this setup process exit immediately.
    let ready = HandoffReady { socket, init, config, module_name, emitted_setup_progress };
    if io_out.write_msg(&Message::notification(
        "$/leap/handoffReady",
        serde_json::to_value(ready).expect("serialize HandoffReady"),
    )).is_err() {
        return 1;
    }
    let mut pending = Vec::new();
    for event in rx {
        if matches!(event, WorkerEvent::Exit) {
            break;
        }
        pending.push(event);
    }
    let drain = HandoffDrain {
        latest_version: latest_version.load(Ordering::Acquire),
        pending,
    };
    let _ = io_out.write_msg(&Message::notification(
        "$/leap/handoffDrain",
        serde_json::to_value(drain).expect("serialize HandoffDrain"),
    ));
    0
}

/// The worker a template forked for a file over `base`, serving it on `stream` from its `lsp-worker`'s handoff.
pub(crate) fn run_forked(base: crate::build::lsp_env::LspBase, stream: UnixStream) -> i32 {
    let mut to_worker = stream.try_clone().expect("the worker's stream");
    if jsonrpc::write_message(&mut to_worker, &Message::notification("$/leap/forked", Value::Null)).is_err() {
        return 1;
    }
    let mut input = BufReader::new(stream.try_clone().expect("the worker's stream"));
    let handoff: Handoff = match jsonrpc::read_message(&mut input) {
        Ok(Some(Message::Notification { method, params })) if method == "$/leap/handoff" => match serde_json::from_value(params) {
            Ok(h) => h,
            Err(e) => {
                eprintln!("leap-lsp-worker: invalid handoff: {e}");
                return 1;
            }
        },
        _ => return 1,
    };
    let Handoff { cache_failure, cache_evict, init, config, module_name, latest_version, pending, emitted_setup_progress } = handoff;
    // This worker's, which the template forked it from does not share.
    crate::build::partial::report_failures_to(cache_failure, cache_evict);
    let protocol_out: Out = Arc::new(Mutex::new(BufWriter::new(Box::new(stream) as Box<dyn io::Write + Send>)));
    let latest_version = Arc::new(AtomicI64::new(latest_version));
    let exiting = Arc::new(AtomicBool::new(false));
    let (tx, rx) = mpsc::channel::<WorkerEvent>();
    for event in pending {
        let _ = tx.send(event);
    }
    {
        let (latest, exiting, out) = (latest_version.clone(), exiting.clone(), protocol_out.clone());
        thread::spawn(move || read_events(Box::new(input), tx, latest, exiting, out));
    }
    let mut io_out = WorkerIo {
        out: protocol_out,
        uri: init.uri.clone(),
        incremental_diagnostic_support: init.incremental_diagnostic_support,
        sticky_diags: Vec::new(),
        accumulated_diags: Vec::new(),
    };
    let file_map = FileMap::new(&init.text);
    let version = init.version;
    let mut processed_version: i64 = -1;
    let session = match LspSession::enter(base, config, &file_map) {
        Ok(s) => {
            // Clear any transient setup/build/snapshot progress diagnostics before elaboration
            // starts (matching stock `FileWorker.lean:406`).
            if emitted_setup_progress {
                let _ = io_out.emit_diagnostics(version, Vec::new(), false);
            }
            Some(s)
        }
        Err((pos, err)) => {
            let diag = fatal_header_diagnostic(&file_map, pos, err);
            let _ = io_out.emit_diagnostics(version, vec![diag], false);
            let _ = io_out.emit_progress(
                version,
                vec![LeanFileProgressProcessingInfo {
                    range: Range { start: Position { line: 0, character: 0 }, end: file_map.end_position() },
                    kind: LeanFileProgressKind::FatalError as u8,
                }],
            );
            let _ = io_out.emit_module_refs_failure(version, &module_name);
            processed_version = version;
            None
        }
    };
    serve(Loop { io_out, file_map, version, processed_version, latest_version, exiting, rx, module_name }, session)
}

/// What a worker's loop runs over: its protocol output, the document, and the events its reader passes it.
struct Loop {
    io_out: WorkerIo,
    file_map: FileMap,
    version: i64,
    processed_version: i64,
    latest_version: Arc<AtomicI64>,
    exiting: Arc<AtomicBool>,
    rx: mpsc::Receiver<WorkerEvent>,
    module_name: String,
}

/// The worker's loop over `session` (none for a file whose header failed): elaborate each new version, answer
/// requests, until the file closes or its header changes.
fn serve(l: Loop, mut session: Option<LspSession>) -> i32 {
    let Loop { mut io_out, mut file_map, mut version, mut processed_version, latest_version, exiting, rx, module_name } = l;
    let mut waiters: Vec<(RequestId, i64)> = Vec::new();
    let mut pending_requests: Vec<(RequestId, String, String)> = Vec::new();
    let mut deferred_events: Vec<WorkerEvent> = Vec::new();
    let stats_enabled = std::env::var_os("LEAP_LSP_STATS").is_some();
    // What the first version's elaboration learned goes to the template once.
    let mut learned_saved = false;

    let flush_waiters = |io_out: &WorkerIo, waiters: &mut Vec<(RequestId, i64)>, processed: i64| -> io::Result<()> {
        let mut remaining = Vec::new();
        for (id, target) in waiters.drain(..) {
            if target <= processed {
                io_out.write_msg(&Message::response(id, json!({})))?;
            } else {
                remaining.push((id, target));
            }
        }
        *waiters = remaining;
        Ok(())
    };

    crate::build::lsp_env::lsp_phase("worker: session open");
    let mut need_elaborate = session.is_some();
    let mut is_initial = true;

    loop {
        if need_elaborate {
            if latest_version.load(Ordering::Acquire) > version || exiting.load(Ordering::Acquire) {
                need_elaborate = false;
            } else {
                crate::lsp::set_cancelled(false);
                if latest_version.load(Ordering::Acquire) > version || exiting.load(Ordering::Acquire) {
                    crate::lsp::set_cancelled(true);
                    need_elaborate = false;
                }
            }
        }

        if need_elaborate {
            let outcome = if let Some(sess) = session.as_mut() {
                let my_version = version;
                let latest_ref = &latest_version;
                let exiting_ref = &exiting;
                let is_cancelled = || {
                    latest_ref.load(Ordering::Acquire) > my_version || exiting_ref.load(Ordering::Acquire)
                };
                let out_for_coop = io_out.out.clone();
                let mut coop_notifications: std::collections::VecDeque<CooperativeAction> =
                    std::collections::VecDeque::new();
                sess.elaborate(
                    &file_map,
                    my_version,
                    is_initial,
                    &is_cancelled,
                    |ev| match ev {
                        ElaborateEvent::Progress { start_byte, end_byte } => {
                            let range = Range {
                                start: file_map.utf8_to_lsp(start_byte),
                                end: file_map.utf8_to_lsp(end_byte),
                            };
                            let _ = io_out.emit_progress(
                                my_version,
                                vec![LeanFileProgressProcessingInfo {
                                    range,
                                    kind: LeanFileProgressKind::Processing as u8,
                                }],
                            );
                        }
                        ElaborateEvent::Diagnostics { diagnostics, is_incremental } => {
                            let _ = io_out.emit_diagnostics(my_version, diagnostics, is_incremental);
                        }
                        ElaborateEvent::Fatal { diagnostics } => {
                            let _ = io_out.emit_diagnostics(my_version, diagnostics, false);
                            let _ = io_out.emit_progress(
                                my_version,
                                vec![LeanFileProgressProcessingInfo {
                                    range: Range { start: Position { line: 0, character: 0 }, end: file_map.end_position() },
                                    kind: LeanFileProgressKind::FatalError as u8,
                                }],
                            );
                        }
                    },
                    |elaborated_end| {
                        while let Ok(ev) = rx.try_recv() {
                            match ev {
                                WorkerEvent::RpcKeepAlive(p) => {
                                    coop_notifications.push_back(CooperativeAction::RpcKeepAlive(p));
                                }
                                WorkerEvent::RpcRelease(p) => {
                                    coop_notifications.push_back(CooperativeAction::RpcRelease(p));
                                }
                                WorkerEvent::Request { id, method, params_json } => {
                                    pending_requests.push((id, method, params_json));
                                }
                                WorkerEvent::Cancel(cancel_id) => {
                                    if let Some(idx) = pending_requests.iter().position(|(id, _, _)| *id == cancel_id) {
                                        let (id, _, _) = pending_requests.remove(idx);
                                        let mut guard = out_for_coop.lock().expect("stdout lock");
                                        let _ = jsonrpc::write_message(
                                            &mut *guard,
                                            &Message::error(id, ErrorCode::RequestCancelled, ""),
                                        );
                                    } else {
                                        deferred_events.push(WorkerEvent::Cancel(cancel_id));
                                    }
                                }
                                other => deferred_events.push(other),
                            }
                        }
                        if let Some(act) = coop_notifications.pop_front() {
                            return Some(act);
                        }
                        if let Some(idx) = pending_requests
                            .iter()
                            .position(|(_, m, p)| request_ready_at(m, p, &file_map, elaborated_end))
                        {
                            let (id, method, params_json) = pending_requests.remove(idx);
                            return Some(CooperativeAction::Request { id, method, params_json });
                        }
                        None
                    },
                    |id, raw| {
                        let tmp = WorkerIo {
                            out: out_for_coop.clone(),
                            uri: String::new(),
                            incremental_diagnostic_support: false,
                            sticky_diags: Vec::new(),
                            accumulated_diags: Vec::new(),
                        };
                        let _ = send_server_envelope(&tmp, id, raw);
                    },
                )
            } else {
                ElaborateOutcome::HeaderChanged
            };

            // An import or BeginModule failure can leave the endpoint without a usable
            // module transaction. A fresh session on the next edit rebuilds the entire prefix.
            if session.as_ref().is_some_and(|s| s.kernel_failure().is_some()) {
                session = None;
            }
            let was_initial = is_initial;
            is_initial = false;
            need_elaborate = false;

            match outcome {
                ElaborateOutcome::Done { reused_commands, elaborated_commands, kernel_resubmitted } => {
                    if !learned_saved && let Some(sess) = session.as_ref() {
                        sess.save_learned();
                        learned_saved = true;
                    }
                    if stats_enabled {
                        eprintln!(
                            "leap-lsp-stats: uri={} version={} reused={} elaborated={} kernel_resubmitted={}",
                            io_out.uri, version, reused_commands, elaborated_commands, kernel_resubmitted
                        );
                    }
                    if io_out.emit_progress(version, Vec::new()).is_err() {
                        return 1;
                    }
                    processed_version = version;
                    if flush_waiters(&io_out, &mut waiters, processed_version).is_err() {
                        return 1;
                    }
                    for (id, method, params_json) in pending_requests.drain(..) {
                        if dispatch_worker_request(session.as_mut(), &io_out, id, &method, &params_json).is_err() {
                            return 1;
                        }
                    }
                    let refs_cancelled = || {
                        latest_version.load(Ordering::Acquire) > version || exiting.load(Ordering::Acquire)
                    };
                    if !refs_cancelled()
                        && let Some(sess) = session.as_mut()
                    {
                        match sess.collect_module_refs(&refs_cancelled) {
                            Ok(Some(refs_json)) => {
                                if io_out.emit_module_refs_json(&refs_json).is_err() {
                                    return 1;
                                }
                            }
                            Ok(None) => {}
                            Err(err) => {
                                if stats_enabled || crate::cli::is_verbose() {
                                    eprintln!("leap-lsp: collect_module_refs failed: {err}");
                                }
                                if io_out.emit_module_refs_failure(version, &module_name).is_err() {
                                    return 1;
                                }
                            }
                        }
                    }
                    if was_initial {
                        crate::elab::lean_meta::finish_run::<crate::meta::Meta>();
                    }
                    if !refs_cancelled() {
                        lean_rt::obj::release_unused_small_objects();
                        crate::elab::return_freed_memory();
                    }
                }
                ElaborateOutcome::Fatal => {
                    let _ = io_out.emit_module_refs_failure(version, &module_name);
                    processed_version = version;
                    if flush_waiters(&io_out, &mut waiters, processed_version).is_err() {
                        return 1;
                    }
                    for (id, method, params_json) in pending_requests.drain(..) {
                        if dispatch_worker_request(session.as_mut(), &io_out, id, &method, &params_json).is_err() {
                            return 1;
                        }
                    }
                    if was_initial {
                        crate::elab::lean_meta::finish_run::<crate::meta::Meta>();
                    }
                }
                ElaborateOutcome::HeaderChanged => {
                    let params = HeaderChangedParams {
                        uri: io_out.uri.clone(),
                        version,
                        text: file_map.text().to_owned(),
                    };
                    let _ = io_out.write_msg(&Message::notification(
                        "$/leap/headerChanged",
                        serde_json::to_value(params).expect("serialize HeaderChangedParams"),
                    ));
                    crate::elab::lean_meta::finish_run::<crate::meta::Meta>();
                    return 0;
                }
                ElaborateOutcome::Cancelled => {}
            }
        }

        // Drain any events deferred during cooperative elaboration; otherwise block for the next event.
        let mut events = if !deferred_events.is_empty() {
            std::mem::take(&mut deferred_events)
        } else {
            match rx.recv() {
                Ok(ev) => vec![ev],
                Err(_) => {
                    crate::elab::lean_meta::finish_run::<crate::meta::Meta>();
                    return 0;
                }
            }
        };
        while let Ok(ev) = rx.try_recv() {
            events.push(ev);
        }

        let mut restart_for_header = false;
        for ev in events {
            match ev {
                WorkerEvent::Exit => {
                    crate::elab::lean_meta::finish_run::<crate::meta::Meta>();
                    return 0;
                }
                WorkerEvent::DidChange(change) => {
                    if let Some(v) = change.text_document.version {
                        version = v;
                    }
                    if !change.content_changes.is_empty() {
                        file_map.apply_changes(&change.content_changes);
                        // Fail any queued document-dependent requests with ContentModified (-32801).
                        let mut keep_reqs = Vec::new();
                        for (id, method, params_json) in pending_requests.drain(..) {
                            if method == "$/lean/rpc/connect" {
                                keep_reqs.push((id, method, params_json));
                            } else {
                                let _ = io_out.write_msg(&Message::error(
                                    id,
                                    ErrorCode::ContentModified,
                                    "File changed.",
                                ));
                            }
                        }
                        pending_requests = keep_reqs;
                        if session.is_none() {
                            restart_for_header = true;
                        } else {
                            need_elaborate = true;
                        }
                    } else if version > processed_version && !need_elaborate && !restart_for_header {
                        processed_version = version;
                        let _ = flush_waiters(&io_out, &mut waiters, processed_version);
                    }
                }
                WorkerEvent::WaitForDiagnostics { id, version: target } => {
                    if target <= processed_version && !need_elaborate && !restart_for_header {
                        if io_out.write_msg(&Message::response(id, json!({}))).is_err() {
                            return 1;
                        }
                    } else {
                        waiters.push((id, target));
                    }
                }
                WorkerEvent::StaleDependency => {
                    let diag = LeanDiagnostic {
                        range: Range {
                            start: Position { line: 0, character: 0 },
                            end: Position { line: 1, character: 0 },
                        },
                        full_range: Some(Range {
                            start: Position { line: 0, character: 0 },
                            end: file_map.end_position(),
                        }),
                        severity: Some(DiagnosticSeverity::Information as u8),
                        is_silent: None,
                        code: None,
                        source: Some("Lean 4".into()),
                        message: STALE_DEPENDENCY_MESSAGE.to_owned(),
                        tags: None,
                        lean_tags: None,
                    };
                    if let Some(sess) = session.as_mut() {
                        sess.add_sticky_diagnostic(STALE_DEPENDENCY_MESSAGE.to_owned());
                    }
                    if io_out.append_sticky_diagnostic(version, diag).is_err() {
                        return 1;
                    }
                }
                WorkerEvent::RpcKeepAlive(params_json) => {
                    if let Some(sess) = session.as_mut() {
                        let _ = sess.rpc_keep_alive(&params_json);
                    }
                }
                WorkerEvent::RpcRelease(params_json) => {
                    if let Some(sess) = session.as_mut() {
                        let _ = sess.rpc_release(&params_json);
                    }
                }
                WorkerEvent::Request { id, method, params_json } => {
                    if method == "$/lean/rpc/connect"
                        || (!need_elaborate && !restart_for_header && processed_version >= version)
                    {
                        if dispatch_worker_request(session.as_mut(), &io_out, id, &method, &params_json).is_err() {
                            return 1;
                        }
                    } else {
                        pending_requests.push((id, method, params_json));
                    }
                }
                WorkerEvent::Cancel(cancel_id) => {
                    if let Some(idx) = waiters.iter().position(|(id, _)| *id == cancel_id) {
                        let (id, _) = waiters.remove(idx);
                        let _ = io_out.write_msg(&Message::error(id, ErrorCode::RequestCancelled, ""));
                    } else if let Some(idx) = pending_requests.iter().position(|(id, _, _)| *id == cancel_id) {
                        let (id, _, _) = pending_requests.remove(idx);
                        let _ = io_out.write_msg(&Message::error(id, ErrorCode::RequestCancelled, ""));
                    }
                }
            }
        }
        if restart_for_header {
            let params = HeaderChangedParams {
                uri: io_out.uri.clone(),
                version,
                text: file_map.text().to_owned(),
            };
            let _ = io_out.write_msg(&Message::notification(
                "$/leap/headerChanged",
                serde_json::to_value(params).expect("serialize HeaderChangedParams"),
            ));
            return 0;
        }
    }
}

#[cfg(test)]
mod tests {
    use super::empty_response_for_header_error;
    use serde_json::{Value, json};

    #[test]
    fn header_error_returns_neutral_responses_for_editor_queries() {
        assert_eq!(empty_response_for_header_error("textDocument/documentSymbol"), Some(json!([])));
        assert_eq!(empty_response_for_header_error("textDocument/codeAction"), Some(json!([])));
        assert_eq!(empty_response_for_header_error("textDocument/foldingRange"), Some(json!([])));
        assert_eq!(empty_response_for_header_error("textDocument/inlayHint"), Some(json!([])));
        assert_eq!(
            empty_response_for_header_error("textDocument/semanticTokens/full"),
            Some(json!({ "data": [] }))
        );
        assert_eq!(empty_response_for_header_error("textDocument/hover"), Some(Value::Null));
        assert_eq!(empty_response_for_header_error("$/lean/plainGoal"), Some(Value::Null));
        assert_eq!(empty_response_for_header_error("$/lean/rpc/call"), None);
    }
}
