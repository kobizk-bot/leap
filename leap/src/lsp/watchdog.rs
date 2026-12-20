//! LSP Watchdog / Coordinator process (`lean --server`, `lake serve`, `leap serve`).
//!
//! Owns the client stdio JSON-RPC stream, performs the `initialize`/`initialized` handshake,
//! resolves workspace plans & dependency sets, spawns and supervises one isolated
//! `leap-elab lsp-worker` child process per open file, handles header-change worker restarts,
//! routes notifications/requests/cancellations, and enforces clean LSP `shutdown`/`exit`.
#![forbid(unsafe_code)]
use crate::lsp::file_map::FileMap;
use crate::lsp::jsonrpc::{self, ErrorCode, Message, RequestId};
use crate::lsp::protocol::*;
use crate::lsp::refs::{
    CallHierarchyIncomingCallsParams, CallHierarchyOutgoingCallsParams,
    CallHierarchyPrepareParams, LeanModuleHierarchyImportedByParams,
    LeanModuleHierarchyImportsParams, LeanPrepareModuleHierarchyParams,
    ModuleRefsNotification, PrepareRenameParams, ReferenceIndex, ReferenceParams,
    RenameParams, WaitForILeansParams, WorkspaceSymbolParams,
};
use rustc_hash::{FxHashMap, FxHashSet};
use serde_json::{Value, json};
use std::fs::File;
use std::io::{self, BufReader, BufWriter};
use std::io::Write as _;
use std::os::unix::net::UnixStream;
use std::process::{Child, ChildStdin, Command, Stdio};
use std::sync::mpsc::{self, Receiver, Sender};
use std::thread;

enum Event {
    Client(io::Result<Option<Message>>),
    WorkerMsg { uri: String, generation: u64, reader_id: u64, msg: Message },
    WorkerEof { uri: String, generation: u64, reader_id: u64 },
    WorkerStream { uri: String, generation: u64, reader_id: u64, stream: UnixStream },
    TemplateFailed { uri: String, generation: u64, reader_id: u64, module_name: String, version: i64, message: String, socket: String },
    /// The whole workspace's modules, resolved in the background after the first worker's setup.
    WorkspaceModules(Vec<crate::lsp::refs::WorkspaceModuleInfo>),
}

enum WorkerSink {
    Pipe(BufWriter<ChildStdin>),
    Pending(Vec<Message>),
    Stream(BufWriter<UnixStream>),
    Closed,
}

struct WorkerHandle {
    uri: String,
    generation: u64,
    reader_id: u64,
    child: Option<Child>,
    sink: WorkerSink,
    pending_handoff: Option<super::worker::HandoffReady>,
    latest_version: i64,
    dependency_build_mode: DependencyBuildMode,
    /// The mode the client asked for, with which the worker starts again after a cache failure whose artifact the
    /// watchdog evicted: the module then builds from source.
    requested_build_mode: DependencyBuildMode,
    /// The document as the client last sent it, from which a crashed worker restarts.
    doc: FileMap,
    /// The process exited without being asked (`WorkerState.crashed`): only the next `didChange` restarts it.
    crashed: bool,
}

impl WorkerHandle {
    fn send(&mut self, msg: &Message) -> io::Result<()> {
        match &mut self.sink {
            WorkerSink::Pipe(w) => jsonrpc::write_message(w, msg),
            WorkerSink::Stream(s) => jsonrpc::write_message(s, msg),
            WorkerSink::Pending(q) => {
                q.push(msg.clone());
                Ok(())
            }
            WorkerSink::Closed => Ok(()),
        }
    }

    fn terminate(mut self) {
        let _ = self.send(&Message::notification("exit", Value::Null));
        self.sink = WorkerSink::Closed;
        for reader_id in 0..=self.reader_id {
            let _ = std::fs::remove_file(cache_failure_file(&self.uri, self.generation, reader_id));
            let _ = std::fs::remove_file(cache_evict_file(&self.uri, self.generation, reader_id));
        }
        if let Some(mut child) = self.child.take() {
            for _ in 0..20 {
                if let Ok(Some(_)) = child.try_wait() {
                    return;
                }
                thread::sleep(std::time::Duration::from_millis(10));
            }
            let _ = child.kill();
            let _ = child.wait();
        }
    }

    /// Terminate the worker process in the background so `didClose` / Restart File never stalls
    /// the watchdog event loop waiting for the old process to exit.
    fn terminate_async(self) {
        thread::spawn(move || self.terminate());
    }
}

struct PendingRequest {
    uri: String,
    method: String,
    params: Value,
}

/// Tracks transitive workspace imports per open document for stale-dependency notifications
/// (mirrors stock `Watchdog.ImportData`).
#[derive(Default)]
struct ImportData {
    imports_of: FxHashMap<String, FxHashSet<String>>,
    imported_by: FxHashMap<String, FxHashSet<String>>,
}

impl ImportData {
    fn update(&mut self, uri: &str, imports: Vec<String>) {
        self.erase(uri);
        let set: FxHashSet<String> = imports.into_iter().collect();
        for dep in &set {
            self.imported_by.entry(dep.clone()).or_default().insert(uri.to_owned());
        }
        if !set.is_empty() {
            self.imports_of.insert(uri.to_owned(), set);
        }
    }

    fn erase(&mut self, uri: &str) {
        if let Some(old) = self.imports_of.remove(uri) {
            for dep in old {
                if let Some(dependents) = self.imported_by.get_mut(&dep) {
                    dependents.remove(uri);
                    if dependents.is_empty() {
                        self.imported_by.remove(&dep);
                    }
                }
            }
        }
    }

    fn dependents_of(&self, dep_uri: &str) -> Vec<String> {
        let key = canonical_uri(dep_uri);
        self.imported_by
            .get(&key)
            .map(|s| s.iter().cloned().collect())
            .unwrap_or_default()
    }

    fn clear(&mut self) {
        self.imports_of.clear();
        self.imported_by.clear();
    }
}

struct Watchdog {
    out: BufWriter<File>,
    tx: Sender<Event>,
    workers: FxHashMap<String, WorkerHandle>,
    import_data: ImportData,
    refs: ReferenceIndex,
    pending_requests: FxHashMap<RequestId, PendingRequest>,
    pending_wait_for_ileans: Vec<(RequestId, String, i64)>,
    next_gen: u64,
    incremental_diagnostic_support: bool,
    silent_diagnostic_support: bool,
    has_widgets: bool,
    init_params_json: String,
    workspace_dir: String,
    lake_mode: bool,
    /// Whether the whole workspace's modules are being, or were, resolved for the reference index.
    workspace_modules_requested: bool,
    /// By open document, the artifacts of cache failures its workers ended on that the watchdog evicted, each once
    /// (`build::partial::evict_failed`), so that its restarts end.
    cache_retried: FxHashMap<String, std::collections::BTreeSet<String>>,
}

impl Watchdog {
    fn write_client(&mut self, msg: &Message) -> io::Result<()> {
        jsonrpc::write_message(&mut self.out, msg)
    }

    fn spawn_worker(
        &mut self,
        uri: String,
        version: i64,
        text: String,
        dependency_build_mode: DependencyBuildMode,
        preserve_waiters: bool,
    ) -> io::Result<()> {
        // The mode the client asked for when it opened the document, which a restart of its worker keeps.
        let requested_build_mode = self.workers.get(&uri).map_or(dependency_build_mode, |old| old.requested_build_mode);
        if let Some(old) = self.workers.remove(&uri) {
            if !preserve_waiters {
                self.fail_pending_for_uri(
                    &uri,
                    ErrorCode::ContentModified,
                    &format!("The file worker for {uri} has been restarted."),
                );
            }
            old.terminate_async();
        }
        let generation = self.next_gen;
        self.next_gen += 1;

        // Immediately advertise processing progress for the entire file (matching stock
        // `Watchdog.lean:startFileWorker`), so the editor shows activity at once while the worker
        // resolves workspace setup, rebuilds stale dependencies, or prepares a startup snapshot.
        let doc = FileMap::new(&text);
        let end_pos = doc.end_position();
        let init_progress = LeanFileProgressParams {
            text_document: VersionedTextDocumentIdentifier {
                uri: uri.clone(),
                version: Some(version),
            },
            processing: vec![LeanFileProgressProcessingInfo {
                range: Range { start: Position { line: 0, character: 0 }, end: end_pos },
                kind: LeanFileProgressKind::Processing as u8,
            }],
        };
        let _ = self.write_client(&Message::notification(
            "$/lean/fileProgress",
            serde_json::to_value(init_progress).expect("serialize LeanFileProgressParams"),
        ));

        let exe = std::env::current_exe()?;
        let mut cmd = Command::new(exe);
        cmd.arg("lsp-worker")
            .env(super::template::WATCHDOG, std::process::id().to_string())
            .env(crate::build::partial::FAILURE_VAR, cache_failure_file(&uri, generation, 0))
            .env(crate::build::partial::EVICT_VAR, cache_evict_file(&uri, generation, 0))
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::inherit());
        if crate::cli::is_verbose() {
            cmd.env("LEAP_VERBOSE", "1");
        }
        leap_sys::process::die_with_parent_cmd(&mut cmd);
        let mut child = cmd.spawn()?;

        let child_stdin = child.stdin.take().expect("piped worker stdin");
        let child_stdout = child.stdout.take().expect("piped worker stdout");
        let tx = self.tx.clone();
        let reader_uri = uri.clone();
        let reader_id = 0u64;
        thread::spawn(move || {
            let mut reader = BufReader::new(child_stdout);
            loop {
                match jsonrpc::read_message(&mut reader) {
                    Ok(Some(msg)) => {
                        if tx.send(Event::WorkerMsg { uri: reader_uri.clone(), generation, reader_id, msg }).is_err() {
                            break;
                        }
                    }
                    Ok(None) | Err(_) => {
                        let _ = tx.send(Event::WorkerEof { uri: reader_uri, generation, reader_id });
                        break;
                    }
                }
            }
        });

        let updated_build_mode = match dependency_build_mode {
            DependencyBuildMode::Once => DependencyBuildMode::Never,
            other => other,
        };
        let mut handle = WorkerHandle {
            uri: uri.clone(),
            generation,
            reader_id,
            child: Some(child),
            sink: WorkerSink::Pipe(BufWriter::new(child_stdin)),
            pending_handoff: None,
            latest_version: version,
            dependency_build_mode: updated_build_mode,
            requested_build_mode,
            doc,
            crashed: false,
        };
        let init_params = WorkerInitParams {
            uri: uri.clone(),
            version,
            text,
            workspace_dir: self.workspace_dir.clone(),
            lake_mode: self.lake_mode,
            dependency_build_mode,
            incremental_diagnostic_support: self.incremental_diagnostic_support,
            silent_diagnostic_support: self.silent_diagnostic_support,
            has_widgets: self.has_widgets,
            init_params_json: self.init_params_json.clone(),
        };
        let init_msg = Message::notification(
            "$/leap/workerInit",
            serde_json::to_value(init_params).expect("serialize WorkerInitParams"),
        );
        handle.send(&init_msg)?;

        // Re-forward preserved pending requests (e.g. `waitForDiagnostics` across a header-change restart).
        if preserve_waiters {
            let to_resend: Vec<(RequestId, String, Value)> = self
                .pending_requests
                .iter()
                .filter(|(_, req)| req.uri == uri)
                .map(|(id, req)| (id.clone(), req.method.clone(), req.params.clone()))
                .collect();
            for (id, method, params) in to_resend {
                let _ = handle.send(&Message::request(id, method, params));
            }
        }

        self.workers.insert(uri, handle);
        Ok(())
    }

    fn notify_stale_dependents(&mut self, changed_uri: &str) {
        let dependents = self.import_data.dependents_of(changed_uri);
        for dep_uri in dependents {
            if let Some(worker) = self.workers.get_mut(&dep_uri) {
                let params = LeanStaleDependencyParams {
                    stale_dependency: changed_uri.to_owned(),
                };
                let _ = worker.send(&Message::notification(
                    "$/lean/staleDependency",
                    serde_json::to_value(params).expect("serialize LeanStaleDependencyParams"),
                ));
            }
        }
    }

    fn fail_pending_for_uri(&mut self, uri: &str, code: ErrorCode, reason: &str) {
        let ids: Vec<RequestId> = self
            .pending_requests
            .iter()
            .filter_map(|(id, req)| (req.uri == uri).then(|| id.clone()))
            .collect();
        for id in ids {
            self.pending_requests.remove(&id);
            let _ = self.write_client(&Message::error(id, code, reason));
        }
        let mut keep = Vec::new();
        let drained: Vec<_> = self.pending_wait_for_ileans.drain(..).collect();
        for (id, req_uri, target) in drained {
            if req_uri == uri {
                let _ = self.write_client(&Message::error(id, code, reason));
            } else {
                keep.push((id, req_uri, target));
            }
        }
        self.pending_wait_for_ileans = keep;
    }

    fn flush_wait_for_ileans(&mut self, uri: &str, finalized: i64) -> io::Result<()> {
        let mut keep = Vec::new();
        let drained: Vec<_> = self.pending_wait_for_ileans.drain(..).collect();
        for (id, req_uri, target) in drained {
            if req_uri == uri && target <= finalized {
                self.write_client(&Message::response(id, json!({})))?;
            } else {
                keep.push((id, req_uri, target));
            }
        }
        self.pending_wait_for_ileans = keep;
        Ok(())
    }

    /// Start the worker of document `uri` again, on the document as it is now and in the mode the client asked for,
    /// after the watchdog evicted the artifact of the cache failure the worker ended on.
    fn restart_after_eviction(&mut self, uri: &str) {
        let Some(w) = self.workers.get(uri) else { return };
        let (version, text, mode) = (w.latest_version, w.doc.text().to_owned(), w.requested_build_mode);
        if let Err(e) = self.spawn_worker(uri.to_string(), version, text, mode, true) {
            eprintln!("leap-lsp: failed to restart the worker for {uri}: {e}");
        }
    }

    fn close_all_workers(&mut self) {
        let uris: Vec<String> = self.workers.keys().cloned().collect();
        for uri in &uris {
            self.fail_pending_for_uri(
                uri,
                ErrorCode::ContentModified,
                &format!("The file worker for {uri} has been terminated."),
            );
        }
        let workers: Vec<WorkerHandle> = self.workers.drain().map(|(_, w)| w).collect();
        for w in workers {
            w.terminate();
        }
        self.import_data.clear();
        self.refs.clear();
        self.pending_requests.clear();
        self.pending_wait_for_ileans.clear();
    }

    fn handle_client_notification(&mut self, method: String, params: Value) -> io::Result<bool> {
        match method.as_str() {
            "exit" => return Ok(true),
            "textDocument/didOpen" => {
                match serde_json::from_value::<DidOpenTextDocumentParams>(params) {
                    Ok(open) => {
                        let build_mode = open.dependency_build_mode.unwrap_or_default();
                        if let Err(e) = self.spawn_worker(
                            open.text_document.uri.clone(),
                            open.text_document.version,
                            open.text_document.text,
                            build_mode,
                            false,
                        ) {
                            eprintln!("leap-lsp: failed to start file worker for {}: {e}", open.text_document.uri);
                        }
                    }
                    Err(e) => eprintln!("leap-lsp: invalid didOpen params: {e}"),
                }
            }
            "textDocument/didChange" => {
                if let Ok(change) = serde_json::from_value::<DidChangeTextDocumentParams>(params.clone()) {
                    let uri = change.text_document.uri.clone();
                    let mut restart = None;
                    if let Some(worker) = self.workers.get_mut(&uri) {
                        worker.doc.apply_changes(&change.content_changes);
                        worker.latest_version = change.text_document.version.unwrap_or(worker.latest_version + 1);
                        if worker.crashed {
                            // Stock restarts a crashed worker on `didChange` only, on the document as it is now.
                            restart = Some((worker.latest_version, worker.doc.text().to_owned(), worker.dependency_build_mode));
                        } else {
                            let _ = worker.send(&Message::notification(method, params));
                        }
                    }
                    if let Some((version, text, build_mode)) = restart
                        && let Err(e) = self.spawn_worker(uri.clone(), version, text, build_mode, false)
                    {
                        eprintln!("leap-lsp: failed to restart crashed worker for {uri}: {e}");
                    }
                }
            }
            "textDocument/didSave" => {
                if let Some(uri) = extract_uri(&params).map(str::to_owned) {
                    if let Some(worker) = self.workers.get_mut(&uri) {
                        let _ = worker.send(&Message::notification(method, params));
                    }
                    self.notify_stale_dependents(&uri);
                }
            }
            "$/lean/rpc/keepAlive" | "$/lean/rpc/release" => {
                if let Some(uri) = extract_uri(&params).map(str::to_owned)
                    && let Some(worker) = self.workers.get_mut(&uri)
                {
                    let _ = worker.send(&Message::notification(method, params));
                }
            }
            "textDocument/didClose" => {
                if let Ok(close) = serde_json::from_value::<DidCloseTextDocumentParams>(params) {
                    let uri = close.text_document.uri;
                    self.cache_retried.remove(&uri);
                    self.import_data.erase(&uri);
                    self.refs.remove_worker(&uri);
                    let removed = self.workers.remove(&uri);
                    let closed_version = removed.as_ref().map(|w| w.latest_version);
                    if removed.is_some() {
                        // Match stock `Watchdog.lean:terminateFileWorker`: fail pending requests
                        // with `ContentModified` (-32801) rather than `WorkerExited` (-32901),
                        // so `lean4-infoview` retries cleanly instead of poisoning its RPC session.
                        self.fail_pending_for_uri(
                            &uri,
                            ErrorCode::ContentModified,
                            &format!("The file worker for {uri} has been terminated."),
                        );
                    }
                    let clear = PublishDiagnosticsParams {
                        uri,
                        version: closed_version,
                        is_incremental: self.incremental_diagnostic_support.then_some(false),
                        diagnostics: Vec::new(),
                    };
                    self.write_client(&Message::notification(
                        "textDocument/publishDiagnostics",
                        serde_json::to_value(clear).expect("serialize clear diagnostics"),
                    ))?;
                    if let Some(worker) = removed {
                        worker.terminate_async();
                    }
                }
            }
            "$/cancelRequest" => {
                if let Ok(cancel) = serde_json::from_value::<CancelParams>(params.clone()) {
                    if let Some(pos) = self.pending_wait_for_ileans.iter().position(|(id, _, _)| *id == cancel.id) {
                        let (id, _, _) = self.pending_wait_for_ileans.remove(pos);
                        let _ = self.write_client(&Message::error(id, ErrorCode::RequestCancelled, ""));
                    } else if let Some(uri) = self.pending_requests.get(&cancel.id).map(|r| r.uri.clone())
                        && let Some(worker) = self.workers.get_mut(&uri)
                    {
                        let _ = worker.send(&Message::notification(method, params));
                    }
                }
            }
            "workspace/didChangeWatchedFiles" => {
                if let Ok(watched) = serde_json::from_value::<DidChangeWatchedFilesParams>(params) {
                    for change in watched.changes {
                        if let Some(path) = uri_to_path(&change.uri)
                            && path.extension().and_then(|e| e.to_str()) == Some("lean")
                        {
                            self.notify_stale_dependents(&change.uri);
                        }
                    }
                }
            }
            "$/setTrace" => {}
            _ => {}
        }
        Ok(false)
    }

    fn handle_client_request(&mut self, id: RequestId, method: String, params: Value) -> io::Result<bool> {
        if method == "shutdown" {
            self.close_all_workers();
            self.write_client(&Message::response(id, Value::Null))?;
            return Ok(true);
        }
        match method.as_str() {
            "textDocument/references" => {
                match serde_json::from_value::<ReferenceParams>(params) {
                    Ok(p) => {
                        let res = self.refs.handle_references(p);
                        self.write_client(&Message::response(id, res))?;
                    }
                    Err(e) => {
                        self.write_client(&Message::error(id, ErrorCode::InvalidParams, e.to_string()))?;
                    }
                }
                return Ok(false);
            }
            "textDocument/prepareRename" => {
                match serde_json::from_value::<PrepareRenameParams>(params) {
                    Ok(p) => {
                        let res = self.refs.handle_prepare_rename(p);
                        self.write_client(&Message::response(id, res))?;
                    }
                    Err(e) => {
                        self.write_client(&Message::error(id, ErrorCode::InvalidParams, e.to_string()))?;
                    }
                }
                return Ok(false);
            }
            "textDocument/rename" => {
                match serde_json::from_value::<RenameParams>(params) {
                    Ok(p) => match self.refs.handle_rename(p) {
                        Ok(res) => self.write_client(&Message::response(id, res))?,
                        Err(msg) => self.write_client(&Message::error(id, ErrorCode::InternalError, msg))?,
                    },
                    Err(e) => {
                        self.write_client(&Message::error(id, ErrorCode::InvalidParams, e.to_string()))?;
                    }
                }
                return Ok(false);
            }
            "textDocument/prepareCallHierarchy" => {
                match serde_json::from_value::<CallHierarchyPrepareParams>(params) {
                    Ok(p) => {
                        let res = self.refs.handle_prepare_call_hierarchy(p);
                        self.write_client(&Message::response(id, res))?;
                    }
                    Err(e) => {
                        self.write_client(&Message::error(id, ErrorCode::InvalidParams, e.to_string()))?;
                    }
                }
                return Ok(false);
            }
            "callHierarchy/incomingCalls" => {
                match serde_json::from_value::<CallHierarchyIncomingCallsParams>(params) {
                    Ok(p) => {
                        let res = self.refs.handle_call_hierarchy_incoming(p);
                        self.write_client(&Message::response(id, res))?;
                    }
                    Err(e) => {
                        self.write_client(&Message::error(id, ErrorCode::InvalidParams, e.to_string()))?;
                    }
                }
                return Ok(false);
            }
            "callHierarchy/outgoingCalls" => {
                match serde_json::from_value::<CallHierarchyOutgoingCallsParams>(params) {
                    Ok(p) => {
                        let res = self.refs.handle_call_hierarchy_outgoing(p);
                        self.write_client(&Message::response(id, res))?;
                    }
                    Err(e) => {
                        self.write_client(&Message::error(id, ErrorCode::InvalidParams, e.to_string()))?;
                    }
                }
                return Ok(false);
            }
            "$/lean/prepareModuleHierarchy" => {
                match serde_json::from_value::<LeanPrepareModuleHierarchyParams>(params) {
                    Ok(p) => {
                        let res = self.refs.handle_prepare_module_hierarchy(p);
                        self.write_client(&Message::response(id, res))?;
                    }
                    Err(e) => {
                        self.write_client(&Message::error(id, ErrorCode::InvalidParams, e.to_string()))?;
                    }
                }
                return Ok(false);
            }
            "$/lean/moduleHierarchy/imports" => {
                match serde_json::from_value::<LeanModuleHierarchyImportsParams>(params) {
                    Ok(p) => {
                        let res = self.refs.handle_module_hierarchy_imports(p);
                        self.write_client(&Message::response(id, res))?;
                    }
                    Err(e) => {
                        self.write_client(&Message::error(id, ErrorCode::InvalidParams, e.to_string()))?;
                    }
                }
                return Ok(false);
            }
            "$/lean/moduleHierarchy/importedBy" => {
                match serde_json::from_value::<LeanModuleHierarchyImportedByParams>(params) {
                    Ok(p) => {
                        let res = self.refs.handle_module_hierarchy_imported_by(p);
                        self.write_client(&Message::response(id, res))?;
                    }
                    Err(e) => {
                        self.write_client(&Message::error(id, ErrorCode::InvalidParams, e.to_string()))?;
                    }
                }
                return Ok(false);
            }
            "workspace/symbol" => {
                match serde_json::from_value::<WorkspaceSymbolParams>(params) {
                    Ok(p) => {
                        let res = self.refs.handle_workspace_symbol(p);
                        self.write_client(&Message::response(id, res))?;
                    }
                    Err(e) => {
                        self.write_client(&Message::error(id, ErrorCode::InvalidParams, e.to_string()))?;
                    }
                }
                return Ok(false);
            }
            "$/lean/waitForILeans" => {
                let p = if params.is_null() {
                    WaitForILeansParams::default()
                } else {
                    match serde_json::from_value::<WaitForILeansParams>(params) {
                        Ok(p) => p,
                        Err(e) => {
                            self.write_client(&Message::error(id, ErrorCode::InvalidParams, e.to_string()))?;
                            return Ok(false);
                        }
                    }
                };
                match (p.uri, p.version) {
                    (Some(uri), Some(target)) => {
                        if !self.workers.contains_key(&uri) {
                            self.write_client(&Message::error(
                                id,
                                ErrorCode::ContentModified,
                                format!("Cannot process '$/lean/waitForILeans' request to closed file '{uri}'"),
                            ))?;
                        } else if self.refs.finalized_version(&uri).is_some_and(|v| v >= target) {
                            self.write_client(&Message::response(id, json!({})))?;
                        } else {
                            self.pending_wait_for_ileans.push((id, uri, target));
                        }
                    }
                    _ => {
                        self.write_client(&Message::response(id, json!({})))?;
                    }
                }
                return Ok(false);
            }
            _ => {}
        }
        if !is_supported_worker_request(&method) {
            self.write_client(&Message::error(
                id,
                ErrorCode::MethodNotFound,
                format!("No request handler found for '{method}'"),
            ))?;
            return Ok(false);
        }
        let Some(uri) = extract_uri(&params).map(str::to_owned) else {
            self.write_client(&Message::error(
                id,
                ErrorCode::InvalidParams,
                format!("Cannot determine document URI for '{method}'"),
            ))?;
            return Ok(false);
        };
        let Some(worker) = self.workers.get_mut(&uri) else {
            // Match stock `Watchdog.lean:forwardRequestToWorker`: clients (including VS Code and
            // infoview timers) can send requests right after `didClose` or before `didOpen`; reply
            // with `ContentModified` (-32801) so the client retries instead of showing an error.
            self.write_client(&Message::error(
                id,
                ErrorCode::ContentModified,
                format!("Cannot process request to closed file '{uri}'"),
            ))?;
            return Ok(false);
        };
        let crashed = worker.crashed;
        self.pending_requests.insert(
            id.clone(),
            PendingRequest { uri, method: method.clone(), params: params.clone() },
        );
        // A crashed worker's requests wait for the restart its next `didChange` makes, as stock queues them.
        if crashed {
            return Ok(false);
        }
        if let Err(e) = worker.send(&Message::request(id.clone(), method, params)) {
            self.pending_requests.remove(&id);
            self.write_client(&Message::error(
                id,
                ErrorCode::WorkerCrashed,
                format!("Failed to forward request to file worker: {e}"),
            ))?;
        }
        Ok(false)
    }
}

fn is_supported_worker_request(method: &str) -> bool {
    matches!(
        method,
        "textDocument/waitForDiagnostics"
            | "textDocument/documentColor"
            | "textDocument/hover"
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
            | "$/lean/rpc/call"
    )
}

/// Run the LSP watchdog/coordinator over stdio.
pub fn run(_args: &[String], lake_mode: bool) -> i32 {
    let mut stdout = match crate::lsp::take_protocol_stdout() {
        Ok(w) => w,
        Err(e) => {
            eprintln!("leap-lsp: failed to detach protocol stdout: {e}");
            return 1;
        }
    };
    let mut stdin = BufReader::new(io::stdin());

    // 1. Handshake: wait for `initialize`, rejecting other requests with ServerNotInitialized.
    let (init_params, init_params_json): (InitializeParams, String) = loop {
        match jsonrpc::read_message(&mut stdin) {
            Ok(Some(Message::Request { id, method, params })) => {
                if method == "initialize" {
                    let raw_json = params.to_string();
                    let parsed = serde_json::from_value::<InitializeParams>(params).unwrap_or_default();
                    let result = serde_json::to_value(m1_initialize_result()).expect("serialize InitializeResult");
                    if jsonrpc::write_message(&mut stdout, &Message::response(id, result)).is_err() {
                        return 1;
                    }
                    break (parsed, raw_json);
                }
                let _ = jsonrpc::write_message(
                    &mut stdout,
                    &Message::error(id, ErrorCode::ServerNotInitialized, "Server not initialized."),
                );
            }
            Ok(Some(Message::Notification { method, .. })) if method == "exit" => return 1,
            Ok(Some(_)) => {}
            Ok(None) | Err(_) => return 1,
        }
    };

    // 2. Wait for `initialized` notification.
    loop {
        match jsonrpc::read_message(&mut stdin) {
            Ok(Some(Message::Notification { method, .. })) if method == "initialized" => break,
            Ok(Some(Message::Notification { method, .. })) if method == "exit" => return 1,
            Ok(Some(Message::Request { id, method, .. })) if method == "shutdown" => {
                let _ = jsonrpc::write_message(&mut stdout, &Message::response(id, Value::Null));
                return run_post_shutdown(&mut stdin, &mut stdout);
            }
            Ok(Some(_)) => {}
            Ok(None) | Err(_) => return 1,
        }
    }

    // 3. Register `.lean` file watcher (matching stock's Watchdog.lean:1616).
    let register_req = Message::request(
        RequestId::Str("register_lean_watcher".into()),
        "client/registerCapability",
        json!({
            "registrations": [{
                "id": "lean_watcher",
                "method": "workspace/didChangeWatchedFiles",
                "registerOptions": {
                    "watchers": [{ "globPattern": "**/*.lean" }]
                }
            }]
        }),
    );
    if jsonrpc::write_message(&mut stdout, &register_req).is_err() {
        return 1;
    }

    let lean_caps = init_params.capabilities.lean.unwrap_or_default();
    let has_widgets = init_params
        .initialization_options
        .as_ref()
        .and_then(|v| v.get("hasWidgets"))
        .and_then(Value::as_bool)
        .unwrap_or(false);
    let workspace_dir = init_params
        .root_uri
        .as_deref()
        .and_then(uri_to_path)
        .map(|p| p.display().to_string())
        .or(init_params.root_path)
        .unwrap_or_else(|| {
            std::env::current_dir()
                .map(|p| p.display().to_string())
                .unwrap_or_default()
        });

    let (tx, rx): (Sender<Event>, Receiver<Event>) = mpsc::channel();
    let client_tx = tx.clone();
    thread::spawn(move || {
        loop {
            let msg = jsonrpc::read_message(&mut stdin);
            let done = matches!(&msg, Ok(None) | Err(_));
            if client_tx.send(Event::Client(msg)).is_err() || done {
                break;
            }
        }
    });

    let mut wd = Watchdog {
        out: stdout,
        tx,
        workers: FxHashMap::default(),
        import_data: ImportData::default(),
        refs: ReferenceIndex::default(),
        pending_requests: FxHashMap::default(),
        pending_wait_for_ileans: Vec::new(),
        next_gen: 1,
        incremental_diagnostic_support: lean_caps.incremental_diagnostic_support,
        silent_diagnostic_support: lean_caps.silent_diagnostic_support,
        has_widgets,
        init_params_json,
        workspace_dir,
        lake_mode,
        workspace_modules_requested: false,
        cache_retried: FxHashMap::default(),
    };

    let mut shutdown_requested = false;
    while let Ok(ev) = rx.recv() {
        match ev {
            Event::Client(Ok(Some(msg))) => {
                if shutdown_requested {
                    match msg {
                        Message::Notification { method, .. } if method == "exit" => return 0,
                        Message::Request { id, .. } => {
                            let _ = wd.write_client(&Message::error(
                                id,
                                ErrorCode::InvalidRequest,
                                "Request received after 'shutdown' request.",
                            ));
                        }
                        _ => {}
                    }
                    continue;
                }
                match msg {
                    Message::Notification { method, params } => {
                        match wd.handle_client_notification(method, params) {
                            Ok(true) => {
                                wd.close_all_workers();
                                return 1;
                            }
                            Ok(false) => {}
                            Err(_) => {
                                wd.close_all_workers();
                                return 1;
                            }
                        }
                    }
                    Message::Request { id, method, params } => {
                        match wd.handle_client_request(id, method, params) {
                            Ok(true) => shutdown_requested = true,
                            Ok(false) => {}
                            Err(_) => {
                                wd.close_all_workers();
                                return 1;
                            }
                        }
                    }
                    Message::Response { .. } | Message::ResponseError { .. } => {}
                }
            }
            Event::Client(Ok(None)) => {
                wd.close_all_workers();
                return if shutdown_requested { 0 } else { 1 };
            }
            Event::Client(Err(_)) => {
                wd.close_all_workers();
                return 1;
            }
            Event::WorkerMsg { uri, generation, reader_id, msg } => {
                let is_current = wd.workers.get(&uri).is_some_and(|w| w.generation == generation && w.reader_id == reader_id);
                if !is_current {
                    continue;
                }
                if let Message::Notification { ref method, ref params } = msg
                    && method == "$/leap/handoffReady"
                {
                    if let Ok(ready) = serde_json::from_value::<super::worker::HandoffReady>(params.clone())
                        && let Some(w) = wd.workers.get_mut(&uri)
                    {
                        w.pending_handoff = Some(ready);
                        // Closing ChildStdin tells `lsp-worker` to drain any in-flight messages and exit.
                        w.sink = WorkerSink::Pending(Vec::new());
                    }
                    continue;
                }
                if let Message::Notification { ref method, ref params } = msg
                    && method == "$/leap/handoffDrain"
                {
                    if let Ok(drain) = serde_json::from_value::<super::worker::HandoffDrain>(params.clone())
                        && let Some(w) = wd.workers.get_mut(&uri)
                        && let Some(ready) = w.pending_handoff.take()
                    {
                        if let Some(mut child) = w.child.take() {
                            thread::spawn(move || { let _ = child.wait(); });
                        }
                        w.reader_id += 1;
                        let new_reader_id = w.reader_id;
                        let tx = wd.tx.clone();
                        let reader_uri = uri.clone();
                        let socket = ready.socket;
                        let module_name = ready.module_name.clone();
                        let version = ready.init.version;
                        let handoff = super::worker::Handoff {
                            cache_failure: cache_failure_file(&uri, generation, new_reader_id),
                            cache_evict: cache_evict_file(&uri, generation, new_reader_id),
                            init: ready.init,
                            config: ready.config,
                            module_name: ready.module_name,
                            latest_version: drain.latest_version,
                            pending: drain.pending,
                            emitted_setup_progress: ready.emitted_setup_progress,
                        };
                        thread::spawn(move || {
                            let fail_ev = |message: String| {
                                let _ = tx.send(Event::TemplateFailed {
                                    uri: reader_uri.clone(),
                                    generation,
                                    reader_id: new_reader_id,
                                    module_name: module_name.clone(),
                                    version,
                                    message,
                                    socket: socket.clone(),
                                });
                            };
                            let mut stream = match UnixStream::connect_addr(&super::template::address(&socket)) {
                                Ok(s) => s,
                                Err(e) => { fail_ev(template_ended(&socket, format!("connect to the language server's template: {e}"))); return; }
                            };
                            if stream.write_all(&[super::template::CMD_FORK]).is_err() {
                                fail_ev(template_ended(&socket, "the language server's template ended".into()));
                                return;
                            }
                            let mut reader = BufReader::new(match stream.try_clone() {
                                Ok(s) => s,
                                Err(e) => { fail_ev(template_ended(&socket, e.to_string())); return; }
                            });
                            match jsonrpc::read_message(&mut reader) {
                                Ok(Some(Message::Notification { method, .. })) if method == "$/leap/forked" => {}
                                Ok(Some(Message::Notification { method, params })) if method == "$/leap/templateFailed" => {
                                    let err = params.get("message").and_then(Value::as_str)
                                        .unwrap_or("the language server's template failed").to_owned();
                                    fail_ev(err);
                                    return;
                                }
                                _ => { fail_ev(template_ended(&socket, "the language server's template ended".into())); return; }
                            }
                            let msg = Message::notification("$/leap/handoff", serde_json::to_value(handoff).expect("serialize Handoff"));
                            if jsonrpc::write_message(&mut stream, &msg).is_err() {
                                fail_ev(template_ended(&socket, "the language server's template ended".into()));
                                return;
                            }
                            if tx.send(Event::WorkerStream { uri: reader_uri.clone(), generation, reader_id: new_reader_id, stream }).is_err() {
                                return;
                            }
                            loop {
                                match jsonrpc::read_message(&mut reader) {
                                    Ok(Some(msg)) => {
                                        if tx.send(Event::WorkerMsg { uri: reader_uri.clone(), generation, reader_id: new_reader_id, msg }).is_err() {
                                            break;
                                        }
                                    }
                                    Ok(None) | Err(_) => {
                                        let _ = tx.send(Event::WorkerEof { uri: reader_uri, generation, reader_id: new_reader_id });
                                        break;
                                    }
                                }
                            }
                        });
                    }
                    continue;
                }
                if let Message::Notification { ref method, ref params } = msg
                    && method == "$/leap/workerSetup"
                {
                    if let Ok(setup) = serde_json::from_value::<WorkerSetupParams>(params.clone()) {
                        wd.refs.register_worker(
                            &setup.uri,
                            &setup.module_name,
                            &setup.src_search_path,
                            &setup.workspace_modules,
                        );
                        wd.import_data.update(&setup.uri, setup.import_closure);
                        // A worker resolves only its file's closure; the reference index learns the rest of the
                        // workspace once, off the open's path.
                        if !wd.workspace_modules_requested
                            && let Some(file) = crate::lsp::protocol::uri_to_path(&setup.uri)
                        {
                            wd.workspace_modules_requested = true;
                            let (tx, dir, lake_mode) = (wd.tx.clone(), std::path::PathBuf::from(&wd.workspace_dir), wd.lake_mode);
                            thread::spawn(move || {
                                let modules = crate::cli::lsp_workspace_modules(&file, &dir, lake_mode);
                                // The workspace's plan was parsed whole to list its modules; the watchdog then mostly
                                // waits, so its freed pages go back now.
                                crate::elab::return_freed_memory();
                                let _ = tx.send(Event::WorkspaceModules(modules));
                            });
                        }
                    }
                    continue;
                }
                if let Message::Notification { ref method, ref params } = msg
                    && method == "$/leap/headerChanged"
                {
                    if let Ok(hc) = serde_json::from_value::<HeaderChangedParams>(params.clone()) {
                        let build_mode = wd
                            .workers
                            .get(&uri)
                            .map_or(DependencyBuildMode::Never, |w| w.dependency_build_mode);
                        if let Err(e) = wd.spawn_worker(hc.uri, hc.version, hc.text, build_mode, true) {
                            eprintln!("leap-lsp: failed to restart worker on header change for {uri}: {e}");
                        }
                    }
                    continue;
                }
                if let Message::Notification { ref method, ref params } = msg
                    && method == "$/leap/moduleRefs"
                {
                    if let Ok(payload) = serde_json::from_value::<ModuleRefsNotification>(params.clone()) {
                        let ver = payload.version;
                        wd.refs.update_worker_refs(&uri, payload);
                        if wd.flush_wait_for_ileans(&uri, ver).is_err() {
                            wd.close_all_workers();
                            return 1;
                        }
                    }
                    continue;
                }
                match &msg {
                    Message::Response { id, .. } | Message::ResponseError { id, .. } => {
                        wd.pending_requests.remove(id);
                    }
                    _ => {}
                }
                if wd.write_client(&msg).is_err() {
                    wd.close_all_workers();
                    return 1;
                }
            }
            Event::WorkspaceModules(modules) => {
                wd.refs.add_workspace_modules(&modules);
            }
            Event::WorkerStream { uri, generation, reader_id, mut stream } => {
                if let Some(w) = wd.workers.get_mut(&uri).filter(|w| w.generation == generation && w.reader_id == reader_id) {
                    let queued = match std::mem::replace(&mut w.sink, WorkerSink::Stream(BufWriter::new(stream))) {
                        WorkerSink::Pending(q) => q,
                        _ => Vec::new(),
                    };
                    for m in queued {
                        let _ = w.send(&m);
                    }
                } else {
                    let _ = jsonrpc::write_message(&mut stream, &Message::notification("exit", Value::Null));
                }
            }
            Event::TemplateFailed { uri, generation, reader_id, module_name, version, message, socket } => {
                if !wd.workers.get(&uri).is_some_and(|w| w.generation == generation && w.reader_id == reader_id) { continue; }
                // A cache failure of the template's: its artifacts evicted, the file's worker starts again and builds
                // the modules from source. Each file the template served reads its failures, which a new template at
                // its socket forgets (`template::ensure`), against the file's own retries.
                let failures = crate::build::partial::read_failures(&super::template::evict_file(&socket), false).unwrap_or_default();
                let retried = wd.cache_retried.entry(uri.clone()).or_default();
                if crate::build::partial::evict_failures(&failures, retried, |line| eprintln!("leap-lsp: {line}")).is_ok() {
                    wd.restart_after_eviction(&uri);
                    continue;
                }
                if let Some(w) = wd.workers.get_mut(&uri).filter(|w| w.generation == generation && w.reader_id == reader_id) {
                    w.sink = WorkerSink::Closed;
                    w.crashed = true;
                    let diag = crate::build::lsp_env::fatal_header_diagnostic(&w.doc, 0, message);
                    let diag_params = PublishDiagnosticsParams {
                        uri: uri.clone(),
                        version: Some(version),
                        is_incremental: wd.incremental_diagnostic_support.then_some(false),
                        diagnostics: vec![diag],
                    };
                    let progress = LeanFileProgressParams {
                        text_document: VersionedTextDocumentIdentifier { uri: uri.clone(), version: Some(version) },
                        processing: vec![LeanFileProgressProcessingInfo {
                            range: Range { start: Position { line: 0, character: 0 }, end: w.doc.end_position() },
                            kind: LeanFileProgressKind::FatalError as u8,
                        }],
                    };
                    wd.refs.update_worker_refs(&uri, ModuleRefsNotification {
                        module: module_name,
                        version,
                        is_setup_failure: true,
                        direct_imports: Vec::new(),
                        references: Default::default(),
                        decls: Default::default(),
                    });
                    let _ = wd.flush_wait_for_ileans(&uri, version);
                    if wd.write_client(&Message::notification(
                        "textDocument/publishDiagnostics",
                        serde_json::to_value(diag_params).expect("serialize PublishDiagnosticsParams"),
                    )).is_err() || wd.write_client(&Message::notification(
                        "$/lean/fileProgress",
                        serde_json::to_value(progress).expect("serialize LeanFileProgressParams"),
                    )).is_err() {
                        wd.close_all_workers();
                        return 1;
                    }
                }
            }
            Event::WorkerEof { uri, generation, reader_id } => {
                if let Some(w) = wd.workers.get_mut(&uri).filter(|w| w.generation == generation && w.reader_id == reader_id && !w.crashed) {
                    // Stock's `WorkerEvent.crashed`: the pending requests fail, the file reports a fatal error from its
                    // start, and the worker restarts on the next edit.
                    let exit = w.child.as_mut().and_then(|c| c.wait().ok()).and_then(|s| s.code());
                    // A cache failure whose artifact the watchdog evicts is no failure of the file: its worker starts
                    // again, and builds the module from source.
                    if exit.is_none_or(|code| code == crate::build::partial::EXIT)
                        && crate::build::partial::evict_failed(&cache_evict_file(&uri, generation, reader_id), wd.cache_retried.entry(uri.clone()).or_default(), |line| eprintln!("leap-lsp: {line}")).is_ok()
                    {
                        let _ = std::fs::remove_file(cache_failure_file(&uri, generation, reader_id));
                        wd.restart_after_eviction(&uri);
                        continue;
                    }
                    w.crashed = true;
                    let progress = LeanFileProgressParams {
                        text_document: VersionedTextDocumentIdentifier { uri: uri.clone(), version: Some(w.latest_version) },
                        processing: vec![LeanFileProgressProcessingInfo {
                            range: Range { start: Position { line: 0, character: 0 }, end: w.doc.end_position() },
                            kind: LeanFileProgressKind::FatalError as u8,
                        }],
                    };
                    wd.refs.remove_worker(&uri);
                    // A cache failure is no crash: the file reports it, and the user's remedy, as its error.
                    let failure_file = cache_failure_file(&uri, generation, reader_id);
                    let cache_failure = std::fs::read_to_string(&failure_file).ok()
                        .filter(|_| exit.is_none_or(|code| code == crate::build::partial::EXIT))
                        .or_else(|| (exit == Some(crate::build::partial::EXIT)).then(|| {
                            "error: the leap cache: the file's worker ended on a cache failure; `leap cache get --full` downloads every artifact whole".to_string()
                        }));
                    let _ = std::fs::remove_file(&failure_file);
                    if let Some(message) = cache_failure {
                        let message = message.trim().strip_prefix("error: ").unwrap_or(message.trim()).to_owned();
                        let diag_params = PublishDiagnosticsParams {
                            uri: uri.clone(),
                            version: Some(w.latest_version),
                            is_incremental: wd.incremental_diagnostic_support.then_some(false),
                            diagnostics: vec![crate::build::lsp_env::fatal_header_diagnostic(&w.doc, 0, message.clone())],
                        };
                        wd.fail_pending_for_uri(&uri, ErrorCode::WorkerExited, &message);
                        if wd.write_client(&Message::notification(
                            "textDocument/publishDiagnostics",
                            serde_json::to_value(diag_params).expect("serialize PublishDiagnosticsParams"),
                        )).is_err() {
                            wd.close_all_workers();
                            return 1;
                        }
                    } else {
                        let (code, cause) = if exit == Some(1) {
                            (ErrorCode::WorkerExited, "see stderr for exception")
                        } else {
                            (ErrorCode::WorkerCrashed, "likely due to a stack overflow or a bug")
                        };
                        wd.fail_pending_for_uri(&uri, code, &format!("Server process for {uri} crashed, {cause}."));
                    }
                    if wd.write_client(&Message::notification(
                        "$/lean/fileProgress",
                        serde_json::to_value(progress).expect("serialize LeanFileProgressParams"),
                    )).is_err() {
                        wd.close_all_workers();
                        return 1;
                    }
                }
            }
        }
    }

    wd.close_all_workers();
    if shutdown_requested { 0 } else { 1 }
}

fn run_post_shutdown(stdin: &mut BufReader<io::Stdin>, stdout: &mut BufWriter<File>) -> i32 {
    loop {
        match jsonrpc::read_message(stdin) {
            Ok(Some(Message::Notification { method, .. })) if method == "exit" => return 0,
            Ok(Some(Message::Request { id, .. })) => {
                let _ = jsonrpc::write_message(
                    stdout,
                    &Message::error(
                        id,
                        ErrorCode::InvalidRequest,
                        "Request received after 'shutdown' request.",
                    ),
                );
            }
            Ok(Some(_)) => {}
            Ok(None) => return 0,
            Err(_) => return 1,
        }
    }
}

/// Where the worker of document `uri` of generation `generation`, started (`reader_id` 0) or forked, records the
/// artifact of the cache failure it ended on, which the watchdog evicts before it starts the worker again
/// (`build::partial::EVICT_VAR`).
fn cache_evict_file(uri: &str, generation: u64, reader_id: u64) -> std::path::PathBuf {
    cache_failure_file(uri, generation, reader_id).with_extension("cache-evict")
}

/// Why the template at socket `socket` failed a worker: its cache failure, when it ended on one, else `other`.
fn template_ended(socket: &str, other: String) -> String {
    super::template::cache_failure(socket).unwrap_or(other)
}

/// Where the worker of document `uri` of this watchdog, of generation `generation`, started (`reader_id` 0) or forked
/// by its template for it, leaves the message of the cache failure it ended on (`build::partial::fatal`).
fn cache_failure_file(uri: &str, generation: u64, reader_id: u64) -> std::path::PathBuf {
    let uri = &blake3::hash(uri.as_bytes()).to_hex()[..16];
    std::env::temp_dir().join(format!("leap-lsp-{}-{uri}-{generation}-{reader_id}.cache-failure", std::process::id()))
}

#[cfg(test)]
mod tests {
    use super::ImportData;

    #[test]
    fn import_data_tracks_and_erases_dependents() {
        let mut data = ImportData::default();
        let dep_a = "file:///nonexistent/ws/LibA.lean";
        let dep_b = "file:///nonexistent/ws/LibB.lean";
        let doc_1 = "file:///nonexistent/ws/Main1.lean";
        let doc_2 = "file:///nonexistent/ws/Main2.lean";

        data.update(doc_1, vec![dep_a.into(), dep_b.into()]);
        data.update(doc_2, vec![dep_a.into()]);

        let mut deps_a = data.dependents_of(dep_a);
        deps_a.sort();
        assert_eq!(deps_a, vec![doc_1, doc_2]);
        assert_eq!(data.dependents_of(dep_b), vec![doc_1]);

        data.update(doc_1, vec![dep_b.into()]);
        assert_eq!(data.dependents_of(dep_a), vec![doc_2]);

        data.erase(doc_1);
        assert!(data.dependents_of(dep_b).is_empty());
        assert_eq!(data.dependents_of(dep_a), vec![doc_2]);
    }
}
