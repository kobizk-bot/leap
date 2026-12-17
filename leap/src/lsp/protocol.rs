//! LSP and Lean 4.35 protocol data structures (`src/Lean/Data/Lsp/*.lean`).
#![allow(dead_code)]
use serde::{Deserialize, Serialize};
use serde_json::Value;
use std::path::PathBuf;

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Default, Serialize, Deserialize)]
pub struct Position {
    pub line: u32,
    pub character: u32,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Default, Serialize, Deserialize)]
pub struct Range {
    pub start: Position,
    pub end: Position,
}

#[derive(Clone, Debug, Default, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct LeanClientCapabilities {
    #[serde(default)]
    pub incremental_diagnostic_support: bool,
    #[serde(default)]
    pub silent_diagnostic_support: bool,
    #[serde(default)]
    pub rpc_wire_format: Option<String>,
}

#[derive(Clone, Debug, Default, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct ClientCapabilities {
    #[serde(default)]
    pub lean: Option<LeanClientCapabilities>,
}

#[derive(Clone, Debug, Default, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct InitializeParams {
    #[serde(default)]
    pub root_uri: Option<String>,
    #[serde(default)]
    pub root_path: Option<String>,
    #[serde(default)]
    pub capabilities: ClientCapabilities,
    #[serde(default)]
    pub initialization_options: Option<Value>,
}

#[derive(Clone, Debug, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct SaveOptions {
    pub include_text: bool,
}

#[derive(Clone, Debug, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct TextDocumentSyncOptions {
    pub open_close: bool,
    /// `2` = Incremental (`TextDocumentSyncKind.Incremental`).
    pub change: u8,
    pub will_save: bool,
    pub will_save_wait_until: bool,
    pub save: SaveOptions,
}

#[derive(Clone, Debug, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct ServerCapabilities {
    pub text_document_sync: TextDocumentSyncOptions,
    pub completion_provider: Value,
    pub hover_provider: bool,
    pub definition_provider: bool,
    pub declaration_provider: bool,
    pub type_definition_provider: bool,
    pub references_provider: bool,
    pub call_hierarchy_provider: bool,
    pub rename_provider: Value,
    pub workspace_symbol_provider: bool,
    pub document_highlight_provider: bool,
    pub document_symbol_provider: bool,
    pub folding_range_provider: bool,
    pub semantic_tokens_provider: Value,
    pub code_action_provider: Value,
    pub inlay_hint_provider: Value,
    pub signature_help_provider: Value,
    pub color_provider: Value,
    pub experimental: Value,
}

#[derive(Clone, Debug, Serialize)]
pub struct ServerInfo {
    pub name: String,
    pub version: String,
}

#[derive(Clone, Debug, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct InitializeResult {
    pub capabilities: ServerCapabilities,
    pub server_info: ServerInfo,
}

pub fn m1_initialize_result() -> InitializeResult {
    InitializeResult {
        capabilities: ServerCapabilities {
            text_document_sync: TextDocumentSyncOptions {
                open_close: true,
                change: 2,
                will_save: false,
                will_save_wait_until: false,
                save: SaveOptions { include_text: true },
            },
            completion_provider: serde_json::json!({
                "triggerCharacters": ["."],
                "resolveProvider": true
            }),
            hover_provider: true,
            definition_provider: true,
            declaration_provider: true,
            type_definition_provider: true,
            references_provider: true,
            call_hierarchy_provider: true,
            rename_provider: serde_json::json!({ "prepareProvider": true }),
            workspace_symbol_provider: true,
            document_highlight_provider: true,
            document_symbol_provider: true,
            folding_range_provider: true,
            semantic_tokens_provider: serde_json::json!({
                "legend": {
                    "tokenTypes": [
                        "keyword", "variable", "property", "function", "namespace", "type", "class",
                        "enum", "interface", "struct", "typeParameter", "parameter", "enumMember",
                        "event", "method", "macro", "modifier", "comment", "string", "number",
                        "regexp", "operator", "decorator", "leanSorryLike"
                    ],
                    "tokenModifiers": [
                        "declaration", "definition", "readonly", "static", "deprecated", "abstract",
                        "async", "modification", "documentation", "defaultLibrary"
                    ]
                },
                "full": true,
                "range": true
            }),
            code_action_provider: serde_json::json!({
                "resolveProvider": true,
                "codeActionKinds": ["quickfix", "refactor", "source.organizeImports"]
            }),
            inlay_hint_provider: serde_json::json!({
                "resolveProvider": false
            }),
            signature_help_provider: serde_json::json!({
                "triggerCharacters": [" "]
            }),
            color_provider: serde_json::json!({}),
            experimental: serde_json::json!({
                "moduleHierarchyProvider": {},
                "rpcProvider": {
                    "rpcWireFormat": "v1",
                    "highlightMatchesProvider": {}
                }
            }),
        },
        server_info: ServerInfo {
            name: "Lean 4 Server".into(),
            // Matches stock Lean 4.35.0; >= 0.2.0 disables vscode-lean4 legacy stale-dep scraping.
            version: "0.3.0".into(),
        },
    }
}

/// How a file's worker builds its out-of-date imports (`Lsp.DependencyBuildMode`); a `didOpen` without one is `Always`,
/// as stock's watchdog and file worker take it.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Default, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub enum DependencyBuildMode {
    #[default]
    Always,
    Once,
    Never,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct TextDocumentItem {
    pub uri: String,
    #[serde(default)]
    pub language_id: String,
    pub version: i64,
    pub text: String,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct DidOpenTextDocumentParams {
    pub text_document: TextDocumentItem,
    #[serde(default)]
    pub dependency_build_mode: Option<DependencyBuildMode>,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct VersionedTextDocumentIdentifier {
    pub uri: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub version: Option<i64>,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct TextDocumentIdentifier {
    pub uri: String,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct TextDocumentContentChangeEvent {
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub range: Option<Range>,
    pub text: String,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct DidChangeTextDocumentParams {
    pub text_document: VersionedTextDocumentIdentifier,
    pub content_changes: Vec<TextDocumentContentChangeEvent>,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct DidCloseTextDocumentParams {
    pub text_document: TextDocumentIdentifier,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct DidSaveTextDocumentParams {
    pub text_document: TextDocumentIdentifier,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub text: Option<String>,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct CancelParams {
    pub id: crate::lsp::jsonrpc::RequestId,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct WaitForDiagnosticsParams {
    pub uri: String,
    pub version: i64,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub enum DiagnosticSeverity {
    Error = 1,
    Warning = 2,
    Information = 3,
    Hint = 4,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub enum LeanDiagnosticTag {
    UnsolvedGoals = 1,
    GoalsAccomplished = 2,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct LeanDiagnostic {
    pub range: Range,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub full_range: Option<Range>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub severity: Option<u8>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub is_silent: Option<bool>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub code: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub source: Option<String>,
    pub message: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub tags: Option<Vec<u8>>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub lean_tags: Option<Vec<u8>>,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct PublishDiagnosticsParams {
    pub uri: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub version: Option<i64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub is_incremental: Option<bool>,
    pub diagnostics: Vec<LeanDiagnostic>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub enum LeanFileProgressKind {
    Processing = 1,
    FatalError = 2,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct LeanFileProgressProcessingInfo {
    pub range: Range,
    pub kind: u8,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct LeanFileProgressParams {
    pub text_document: VersionedTextDocumentIdentifier,
    pub processing: Vec<LeanFileProgressProcessingInfo>,
}

/// Internal watchdog -> file worker initialization notification (`$/leap/workerInit`).
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct WorkerInitParams {
    pub uri: String,
    pub version: i64,
    pub text: String,
    pub workspace_dir: String,
    pub lake_mode: bool,
    pub dependency_build_mode: DependencyBuildMode,
    pub incremental_diagnostic_support: bool,
    pub silent_diagnostic_support: bool,
    #[serde(default)]
    pub has_widgets: bool,
    #[serde(default)]
    pub init_params_json: String,
}

/// Internal file worker -> watchdog notification (`$/leap/workerSetup`) reporting resolved
/// workspace module metadata and transitive import closure once setup finishes.
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct WorkerSetupParams {
    pub uri: String,
    pub module_name: String,
    pub src_search_path: String,
    #[serde(default)]
    pub import_closure: Vec<String>,
    #[serde(default)]
    pub workspace_modules: Vec<crate::lsp::refs::WorkspaceModuleInfo>,
}

/// Internal file worker -> watchdog notification (`$/leap/headerChanged`) requesting a restart
/// because the file's `module` / `prelude` / `import` header changed.
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct HeaderChangedParams {
    pub uri: String,
    pub version: i64,
    pub text: String,
}

/// Watchdog -> file worker notification (`$/lean/staleDependency`).
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct LeanStaleDependencyParams {
    pub stale_dependency: String,
}

/// LSP `FileEvent` inside `workspace/didChangeWatchedFiles`.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct FileEvent {
    pub uri: String,
    #[serde(rename = "type")]
    pub kind: u8,
}

/// LSP `DidChangeWatchedFilesParams`.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct DidChangeWatchedFilesParams {
    pub changes: Vec<FileEvent>,
}

/// Exact stock Lean message for stale imported dependencies (`FileWorker.lean:handleStaleDependency`).
pub const STALE_DEPENDENCY_MESSAGE: &str =
    "Imports are out of date and should be rebuilt; use the \"Restart File\" command in your editor.";

/// Extract the target document URI from an LSP request's params, if any.
pub fn extract_uri(params: &Value) -> Option<&str> {
    if let Some(uri) = params.get("uri").and_then(Value::as_str) {
        return Some(uri);
    }
    if let Some(uri) = params.get("textDocument").and_then(|td| td.get("uri")).and_then(Value::as_str) {
        return Some(uri);
    }
    // `completionItem/resolve` serializes `ResolvableCompletionItemData` as `[uri, line, char, ...]`,
    // while `codeAction/resolve` nests `{ "params": { "textDocument": { "uri": ... } } }` in `data`.
    if let Some(data) = params.get("data") {
        if let Some(uri) = data.as_array().and_then(|arr| arr.first()).and_then(Value::as_str) {
            return Some(uri);
        }
        if let Some(uri) = data.get("uri").and_then(Value::as_str) {
            return Some(uri);
        }
        if let Some(uri) = data.get("params").and_then(extract_uri) {
            return Some(uri);
        }
    }
    None
}

/// Convert an absolute filesystem path to a `file://` URI (percent-encoding reserved bytes).
pub fn path_to_uri(path: &std::path::Path) -> String {
    let abs = std::path::absolute(path).unwrap_or_else(|_| path.to_path_buf());
    let s = abs.to_string_lossy();
    let mut out = String::with_capacity(7 + s.len());
    out.push_str("file://");
    for &b in s.as_bytes() {
        if b.is_ascii_alphanumeric() || matches!(b, b'/' | b'-' | b'_' | b'.' | b'~' | b':') {
            out.push(b as char);
        } else {
            use std::fmt::Write;
            let _ = write!(out, "%{b:02X}");
        }
    }
    out
}

/// Normalize a `file://` URI by canonicalizing its target filesystem path when possible.
pub fn canonical_uri(uri: &str) -> String {
    if let Some(p) = uri_to_path(uri) {
        let canon = p.canonicalize().unwrap_or(p);
        path_to_uri(&canon)
    } else {
        uri.to_owned()
    }
}

/// Convert a `file://` URI to a local filesystem path (percent-decoding UTF-8 bytes).
/// Returns `None` for non-`file://` URIs (e.g. `untitled:Untitled-1`).
pub fn uri_to_path(uri: &str) -> Option<PathBuf> {
    let rest = uri.strip_prefix("file://")?;
    let path_str = if let Some(after_localhost) = rest.strip_prefix("localhost/") {
        format!("/{after_localhost}")
    } else if rest.starts_with('/') {
        rest.to_owned()
    } else {
        return None;
    };
    let bytes = path_str.as_bytes();
    let mut out = Vec::with_capacity(bytes.len());
    let mut i = 0;
    while i < bytes.len() {
        if bytes[i] == b'%' && i + 2 < bytes.len() {
            let hi = (bytes[i + 1] as char).to_digit(16);
            let lo = (bytes[i + 2] as char).to_digit(16);
            if let (Some(h), Some(l)) = (hi, lo) {
                out.push(((h << 4) | l) as u8);
                i += 3;
                continue;
            }
        }
        out.push(bytes[i]);
        i += 1;
    }
    String::from_utf8(out).ok().map(PathBuf::from)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn uri_to_path_decodes_file_uris_and_skips_untitled() {
        assert_eq!(uri_to_path("file:///home/agent/Foo%20Bar/Baz.lean"), Some(PathBuf::from("/home/agent/Foo Bar/Baz.lean")));
        assert_eq!(uri_to_path("file://localhost/tmp/Test.lean"), Some(PathBuf::from("/tmp/Test.lean")));
        assert_eq!(uri_to_path("untitled:Untitled-1"), None);
    }

    #[test]
    fn path_to_uri_round_trips_spaces_and_unicode() {
        let p = PathBuf::from("/tmp/dir with space/αβγ.lean");
        let u = path_to_uri(&p);
        assert!(u.starts_with("file:///tmp/dir%20with%20space/"));
        assert_eq!(uri_to_path(&u), Some(p));
    }

    #[test]
    fn extract_uri_handles_completion_and_code_action_resolve() {
        let ci = serde_json::json!({ "label": "succ", "data": ["file:///tmp/A.lean", 3, 5] });
        assert_eq!(extract_uri(&ci), Some("file:///tmp/A.lean"));
        let ca = serde_json::json!({
            "title": "Add import",
            "data": { "params": { "textDocument": { "uri": "file:///tmp/B.lean" } } }
        });
        assert_eq!(extract_uri(&ca), Some("file:///tmp/B.lean"));
    }
}
