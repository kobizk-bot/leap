//! Watchdog reference index, fuzzy symbol matching, and reference-based LSP handlers
//! (`textDocument/references`, `textDocument/prepareRename`, `textDocument/rename`,
//! `textDocument/prepareCallHierarchy`, `callHierarchy/incomingCalls`,
//! `callHierarchy/outgoingCalls`, `$/lean/prepareModuleHierarchy`,
//! `$/lean/moduleHierarchy/imports`, `$/lean/moduleHierarchy/importedBy`, `workspace/symbol`).
//!
//! Mirrors stock Lean 4.35 (`Lean/Server/References.lean`, `Lean/Server/Watchdog.lean`,
//! `Lean/Data/FuzzyMatching.lean`) in native Rust without `.ilean` files.
use crate::lsp::protocol::*;
use rustc_hash::{FxHashMap, FxHashSet};
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

const SYMBOL_KIND_CONSTANT: u8 = 14;

/// A single explicit import statement (matching `Lean.Lsp.ImportInfo`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct RawImportInfo {
    pub module: String,
    pub is_private: bool,
    pub is_all: bool,
    pub is_meta: bool,
}

/// Workspace module metadata supplied by the Lake `Plan` for unopened modules.
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct WorkspaceModuleInfo {
    pub name: String,
    pub uri: String,
    pub direct_imports: Vec<RawImportInfo>,
}

/// Wire identifier inside `$/leap/moduleRefs` (matching `Lean.Lsp.RefIdent`).
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Deserialize)]
#[serde(tag = "kind")]
pub enum RefIdent {
    #[serde(rename = "c")]
    Const {
        #[serde(rename = "m")]
        module: String,
        #[serde(rename = "n")]
        name: String,
    },
    #[serde(rename = "f")]
    FVar {
        #[serde(rename = "m")]
        module: String,
        #[serde(rename = "i")]
        id: String,
    },
}

#[derive(Clone, Debug, PartialEq, Eq, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct WireRefLoc {
    pub start_line: u32,
    pub start_char: u32,
    pub end_line: u32,
    pub end_char: u32,
    #[serde(default)]
    pub parent_decl: Option<String>,
}

impl WireRefLoc {
    fn to_ref_loc(&self) -> RefLocation {
        RefLocation {
            range: Range {
                start: Position { line: self.start_line, character: self.start_char },
                end: Position { line: self.end_line, character: self.end_char },
            },
            parent_decl: self.parent_decl.clone().filter(|s| !s.is_empty()),
        }
    }
}

#[derive(Clone, Debug, Deserialize)]
pub struct WireRefEntry {
    pub ident: RefIdent,
    #[serde(default)]
    pub definition: Option<WireRefLoc>,
    #[serde(default)]
    pub usages: Vec<WireRefLoc>,
}

/// Internal worker -> watchdog notification payload (`$/leap/moduleRefs`).
#[derive(Clone, Debug, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct ModuleRefsNotification {
    pub version: i64,
    pub module: String,
    #[serde(default)]
    pub is_setup_failure: bool,
    #[serde(default)]
    pub direct_imports: Vec<RawImportInfo>,
    #[serde(default)]
    pub references: Vec<WireRefEntry>,
    #[serde(default)]
    pub decls: BTreeMap<String, [u32; 8]>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct RefLocation {
    range: Range,
    parent_decl: Option<String>,
}

#[derive(Clone, Debug)]
struct RefInfo {
    definition: Option<RefLocation>,
    usages: Vec<RefLocation>,
}

impl RefInfo {
    fn find_location(&self, pos: Position, include_stop: bool) -> Option<&RefLocation> {
        let contains = |r: Range| {
            r.start <= pos && if include_stop { pos <= r.end } else { pos < r.end }
        };
        if let Some(def) = &self.definition
            && contains(def.range)
        {
            return Some(def);
        }
        self.usages.iter().find(|loc| contains(loc.range))
    }

    fn contains(&self, pos: Position, include_stop: bool) -> bool {
        self.find_location(pos, include_stop).is_some()
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct DeclInfo {
    range: Range,
    selection_range: Range,
}

impl DeclInfo {
    fn from_wire(a: [u32; 8]) -> Self {
        Self {
            range: Range {
                start: Position { line: a[0], character: a[1] },
                end: Position { line: a[2], character: a[3] },
            },
            selection_range: Range {
                start: Position { line: a[4], character: a[5] },
                end: Position { line: a[6], character: a[7] },
            },
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
enum ImportMetaKind {
    NonMeta,
    Meta,
    Full,
}

impl ImportMetaKind {
    fn collapse(self, other: Self) -> Self {
        match (self, other) {
            (Self::Full, _) | (_, Self::Full) => Self::Full,
            (Self::NonMeta, Self::Meta) | (Self::Meta, Self::NonMeta) => Self::Full,
            (Self::Meta, Self::Meta) => Self::Meta,
            (Self::NonMeta, Self::NonMeta) => Self::NonMeta,
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct ModuleImport {
    module: String,
    uri: String,
    is_all: bool,
    is_private: bool,
    meta_kind: ImportMetaKind,
}

fn collapse_identical_imports(imports: &[ModuleImport]) -> Option<ModuleImport> {
    let mut acc = imports.first()?.clone();
    for imp in &imports[1..] {
        if acc.module != imp.module || acc.uri != imp.uri {
            return None;
        }
        acc.is_all = acc.is_all || imp.is_all;
        acc.is_private = acc.is_private && imp.is_private;
        acc.meta_kind = acc.meta_kind.collapse(imp.meta_kind);
    }
    Some(acc)
}

struct WorkerModuleRefs {
    uri: String,
    version: i64,
    is_setup_failure: bool,
    direct_imports: Vec<RawImportInfo>,
    refs: BTreeMap<RefIdent, RefInfo>,
    decls: BTreeMap<String, DeclInfo>,
}

#[derive(Clone, Debug)]
struct ParentDecl {
    name: String,
    range: Range,
    selection_range: Range,
}

#[derive(Clone, Debug)]
struct DocumentRefInfo {
    uri: String,
    range: Range,
    module: String,
    parent_info: Option<ParentDecl>,
}

/// Watchdog-side reference & module-hierarchy index.
#[derive(Default)]
pub struct ReferenceIndex {
    /// Open document URI -> Lean module name (`Watchdog.fileWorkerMods`).
    uri_to_module: FxHashMap<String, String>,
    /// Open file workers' live references, keyed by module name.
    workers: BTreeMap<String, WorkerModuleRefs>,
    /// Workspace modules learned from Lake `Plan`s, keyed by module name.
    workspace_modules: BTreeMap<String, WorkspaceModuleInfo>,
    /// Cached explicit imports parsed on demand from source files (e.g. Lean core modules).
    source_imports_cache: FxHashMap<String, Vec<RawImportInfo>>,
    /// Source search directories (workspace roots + toolchain `src/lean`), in search order.
    src_search_paths: Vec<PathBuf>,
    /// Latest finalized document version per open URI (for `$/lean/waitForILeans`).
    finalized_versions: FxHashMap<String, i64>,
}

impl ReferenceIndex {
    pub fn register_worker(
        &mut self,
        uri: &str,
        module_name: &str,
        src_search_path: &str,
        workspace_modules: &[WorkspaceModuleInfo],
    ) {
        self.add_src_search_path(src_search_path);
        self.add_workspace_modules(workspace_modules);
        if let Some(old_mod) = self.uri_to_module.insert(uri.to_owned(), module_name.to_owned())
            && old_mod != module_name
        {
            self.workers.remove(&old_mod);
        }
        self.finalized_versions.remove(uri);
    }

    /// Learn workspace modules from a Lake `Plan` (a worker's, or the whole workspace's).
    pub fn add_workspace_modules(&mut self, workspace_modules: &[WorkspaceModuleInfo]) {
        for wm in workspace_modules {
            self.workspace_modules.insert(wm.name.clone(), wm.clone());
        }
    }

    pub fn remove_worker(&mut self, uri: &str) {
        self.finalized_versions.remove(uri);
        if let Some(mod_name) = self.uri_to_module.remove(uri) {
            self.workers.remove(&mod_name);
        }
    }

    pub fn clear(&mut self) {
        self.uri_to_module.clear();
        self.workers.clear();
        self.finalized_versions.clear();
    }

    pub fn update_worker_refs(&mut self, uri: &str, payload: ModuleRefsNotification) {
        let mod_name = if !payload.module.is_empty() {
            payload.module
        } else if let Some(m) = self.uri_to_module.get(uri) {
            m.clone()
        } else {
            return;
        };
        if let Some(existing) = self.workers.get(&mod_name)
            && payload.version < existing.version
        {
            return;
        }
        let mut refs = BTreeMap::new();
        for entry in payload.references {
            let info = RefInfo {
                definition: entry.definition.map(|d| d.to_ref_loc()),
                usages: entry.usages.iter().map(WireRefLoc::to_ref_loc).collect(),
            };
            refs.insert(entry.ident, info);
        }
        let decls = payload
            .decls
            .into_iter()
            .map(|(k, v)| (k, DeclInfo::from_wire(v)))
            .collect();
        self.uri_to_module.insert(uri.to_owned(), mod_name.clone());
        self.workers.insert(
            mod_name,
            WorkerModuleRefs {
                uri: uri.to_owned(),
                version: payload.version,
                is_setup_failure: payload.is_setup_failure,
                direct_imports: payload.direct_imports,
                refs,
                decls,
            },
        );
        self.finalized_versions.insert(uri.to_owned(), payload.version);
    }

    pub fn finalized_version(&self, uri: &str) -> Option<i64> {
        self.finalized_versions.get(uri).copied()
    }

    pub fn has_open_worker(&self, uri: &str) -> bool {
        self.uri_to_module.contains_key(uri)
    }

    fn add_src_search_path(&mut self, path_list: &str) {
        for raw in path_list.split(':').filter(|s| !s.is_empty()) {
            let p = PathBuf::from(raw);
            if !self.src_search_paths.contains(&p) {
                self.src_search_paths.push(p);
            }
        }
    }

    fn module_for_uri(&self, uri: &str) -> Option<&str> {
        self.uri_to_module.get(uri).map(String::as_str)
    }

    fn document_uri_from_module(&self, mod_name: &str) -> Option<String> {
        if let Some(rest) = mod_name.strip_prefix("external:") {
            return Some(rest.to_owned());
        }
        if let Some(w) = self.workers.get(mod_name) {
            return Some(w.uri.clone());
        }
        if let Some(wm) = self.workspace_modules.get(mod_name) {
            return Some(wm.uri.clone());
        }
        let rel = format!("{}.lean", mod_name.replace('.', "/"));
        for dir in &self.src_search_paths {
            let candidate = dir.join(&rel);
            if candidate.is_file() {
                let canon = candidate.canonicalize().unwrap_or(candidate);
                return Some(path_to_uri(&canon));
            }
        }
        None
    }

    fn convert_import_infos(&self, infos: &[RawImportInfo]) -> Vec<ModuleImport> {
        infos
            .iter()
            .filter_map(|i| {
                let uri = self.document_uri_from_module(&i.module)?;
                Some(ModuleImport {
                    module: i.module.clone(),
                    uri,
                    is_all: i.is_all,
                    is_private: i.is_private,
                    meta_kind: if i.is_meta { ImportMetaKind::Meta } else { ImportMetaKind::NonMeta },
                })
            })
            .collect()
    }

    fn raw_direct_imports_for(&mut self, mod_name: &str) -> Vec<RawImportInfo> {
        if let Some(w) = self.workers.get(mod_name)
            && !w.is_setup_failure
        {
            return w.direct_imports.clone();
        }
        if let Some(wm) = self.workspace_modules.get(mod_name) {
            return wm.direct_imports.clone();
        }
        if let Some(cached) = self.source_imports_cache.get(mod_name) {
            return cached.clone();
        }
        let parsed = self
            .document_uri_from_module(mod_name)
            .and_then(|u| uri_to_path(&u))
            .and_then(|p| parse_explicit_imports_from_file(&p))
            .unwrap_or_default();
        self.source_imports_cache.insert(mod_name.to_owned(), parsed.clone());
        parsed
    }

    fn find_at(&self, module: &str, pos: Position, include_stop: bool) -> Vec<RefIdent> {
        let Some(w) = self.workers.get(module) else {
            return Vec::new();
        };
        if w.is_setup_failure {
            return Vec::new();
        }
        w.refs
            .iter()
            .filter_map(|(ident, info)| info.contains(pos, include_stop).then(|| ident.clone()))
            .collect()
    }

    fn find_range(&self, module: &str, pos: Position, include_stop: bool) -> Option<Range> {
        let w = self.workers.get(module)?;
        if w.is_setup_failure {
            return None;
        }
        for info in w.refs.values() {
            if let Some(loc) = info.find_location(pos, include_stop) {
                return Some(loc.range);
            }
        }
        None
    }

    fn all_refs_for<'a>(&'a self, ident: &RefIdent) -> Vec<(&'a str, &'a WorkerModuleRefs, &'a RefInfo)> {
        let mut out = Vec::new();
        match ident {
            RefIdent::Const { .. } => {
                for (mod_name, w) in &self.workers {
                    if w.is_setup_failure {
                        continue;
                    }
                    if let Some(info) = w.refs.get(ident) {
                        out.push((mod_name.as_str(), w, info));
                    }
                }
            }
            RefIdent::FVar { module, .. } => {
                if let Some((mod_name, w)) = self.workers.get_key_value(module)
                    && !w.is_setup_failure
                    && let Some(info) = w.refs.get(ident)
                {
                    out.push((mod_name.as_str(), w, info));
                }
            }
        }
        out
    }

    fn parent_decl_of(decls: &BTreeMap<String, DeclInfo>, parent_name: Option<&str>) -> Option<ParentDecl> {
        let name = parent_name?;
        let d = decls.get(name)?;
        Some(ParentDecl {
            name: name.to_owned(),
            range: d.range,
            selection_range: d.selection_range,
        })
    }

    fn referring_to(&self, ident: &RefIdent, include_definition: bool) -> Vec<DocumentRefInfo> {
        let mut out = Vec::new();
        for (module, w, info) in self.all_refs_for(ident) {
            if include_definition
                && let Some(loc) = &info.definition
            {
                out.push(DocumentRefInfo {
                    uri: w.uri.clone(),
                    range: loc.range,
                    module: module.to_owned(),
                    parent_info: Self::parent_decl_of(&w.decls, loc.parent_decl.as_deref()),
                });
            }
            for loc in &info.usages {
                out.push(DocumentRefInfo {
                    uri: w.uri.clone(),
                    range: loc.range,
                    module: module.to_owned(),
                    parent_info: Self::parent_decl_of(&w.decls, loc.parent_decl.as_deref()),
                });
            }
        }
        out
    }

    fn definition_of(&self, ident: &RefIdent) -> Option<DocumentRefInfo> {
        for (module, w, info) in self.all_refs_for(ident) {
            if let Some(loc) = &info.definition {
                return Some(DocumentRefInfo {
                    uri: w.uri.clone(),
                    range: loc.range,
                    module: module.to_owned(),
                    parent_info: Self::parent_decl_of(&w.decls, loc.parent_decl.as_deref()),
                });
            }
        }
        None
    }

    fn call_hierarchy_item_of(&self, ident: &RefIdent) -> Option<CallHierarchyItem> {
        let def = self.definition_of(ident)?;
        match ident {
            RefIdent::Const { module, name } => {
                let label = private_to_user_name(name);
                Some(CallHierarchyItem {
                    name: label,
                    kind: SYMBOL_KIND_CONSTANT,
                    uri: def.uri,
                    range: def.range,
                    selection_range: def.range,
                    data: Some(json!({ "module": module, "name": name })),
                })
            }
            RefIdent::FVar { .. } => {
                let parent = def.parent_info?;
                let label = private_to_user_name(&parent.name);
                Some(CallHierarchyItem {
                    name: label,
                    kind: SYMBOL_KIND_CONSTANT,
                    uri: def.uri,
                    range: parent.range,
                    selection_range: parent.selection_range,
                    data: Some(json!({ "module": def.module, "name": parent.name })),
                })
            }
        }
    }

    // -------------------------------------------------------------------------
    // Public LSP Request Handlers (mirroring stock `Watchdog.lean`)
    // -------------------------------------------------------------------------

    pub fn handle_references(&self, params: ReferenceParams) -> Value {
        let Some(module) = self.module_for_uri(&params.text_document.uri) else {
            return json!([]);
        };
        let mut locations = Vec::new();
        for ident in self.find_at(module, params.position, true) {
            for r in self.referring_to(&ident, params.context.include_declaration) {
                locations.push(Location { uri: r.uri, range: r.range });
            }
        }
        serde_json::to_value(locations).expect("serialize Locations")
    }

    pub fn handle_prepare_rename(&self, params: PrepareRenameParams) -> Value {
        let Some(module) = self.module_for_uri(&params.text_document.uri) else {
            return Value::Null;
        };
        match self.find_range(module, params.position, true) {
            Some(range) => serde_json::to_value(range).expect("serialize Range"),
            None => Value::Null,
        }
    }

    pub fn handle_rename(&self, params: RenameParams) -> Result<Value, String> {
        if !is_valid_lean_name(&params.new_name) {
            return Err(format!("Can't rename: `{}` is not an identifier", params.new_name));
        }
        let Some(module) = self.module_for_uri(&params.text_document.uri) else {
            return Ok(json!({ "changes": {} }));
        };
        let mut by_uri: BTreeMap<String, BTreeMap<Position, Position>> = BTreeMap::new();
        for ident in self.find_at(module, params.position, true) {
            for r in self.referring_to(&ident, true) {
                by_uri
                    .entry(r.uri)
                    .or_default()
                    .insert(r.range.start, r.range.end);
            }
        }
        let mut changes: BTreeMap<String, Vec<TextEdit>> = BTreeMap::new();
        for (uri, ranges) in by_uri {
            let mut last = Position { line: 0, character: 0 };
            let mut edits = Vec::new();
            for (start, end) in ranges {
                if last <= start {
                    edits.push(TextEdit {
                        range: Range { start, end },
                        new_text: params.new_name.clone(),
                    });
                    last = end;
                }
            }
            changes.insert(uri, edits);
        }
        Ok(json!({ "changes": changes }))
    }

    pub fn handle_prepare_call_hierarchy(&self, params: CallHierarchyPrepareParams) -> Value {
        let Some(module) = self.module_for_uri(&params.text_document.uri) else {
            return json!([]);
        };
        let mut items: Vec<CallHierarchyItem> = self
            .find_at(module, params.position, true)
            .into_iter()
            .filter_map(|ident| self.call_hierarchy_item_of(&ident))
            .collect();
        items.sort_by(|a, b| a.name.cmp(&b.name));
        serde_json::to_value(items).expect("serialize CallHierarchyItem[]")
    }

    pub fn handle_call_hierarchy_incoming(&self, params: CallHierarchyIncomingCallsParams) -> Value {
        let Some(item_data) = params
            .item
            .data
            .as_ref()
            .and_then(|d| serde_json::from_value::<CallHierarchyItemData>(d.clone()).ok())
        else {
            return json!([]);
        };
        let ident = RefIdent::Const { module: item_data.module, name: item_data.name };
        let mut grouped: Vec<(CallHierarchyItem, Vec<Range>)> = Vec::new();
        for r in self.referring_to(&ident, false) {
            let (parent_name, parent_range, parent_sel) = match r.parent_info {
                Some(p) => (p.name, p.range, p.selection_range),
                None => ("[anonymous]".to_owned(), r.range, r.range),
            };
            let label = private_to_user_name(&parent_name);
            let from = CallHierarchyItem {
                name: label,
                kind: SYMBOL_KIND_CONSTANT,
                uri: r.uri,
                range: parent_range,
                selection_range: parent_sel,
                data: Some(json!({ "module": r.module, "name": parent_name })),
            };
            if let Some((_, ranges)) = grouped.iter_mut().find(|(k, _)| *k == from) {
                ranges.push(r.range);
            } else {
                grouped.push((from, vec![r.range]));
            }
        }
        grouped.sort_by(|(a, _), (b, _)| a.name.cmp(&b.name));
        let calls: Vec<CallHierarchyIncomingCall> = grouped
            .into_iter()
            .map(|(from, from_ranges)| CallHierarchyIncomingCall { from, from_ranges })
            .collect();
        serde_json::to_value(calls).expect("serialize CallHierarchyIncomingCall[]")
    }

    pub fn handle_call_hierarchy_outgoing(&self, params: CallHierarchyOutgoingCallsParams) -> Value {
        let Some(item_data) = params
            .item
            .data
            .as_ref()
            .and_then(|d| serde_json::from_value::<CallHierarchyItemData>(d.clone()).ok())
        else {
            return json!([]);
        };
        let Some(w) = self.workers.get(&item_data.module) else {
            return json!([]);
        };
        if w.is_setup_failure {
            return json!([]);
        }
        let mut grouped: Vec<(CallHierarchyItem, Vec<Range>)> = Vec::new();
        for (ident, info) in &w.refs {
            let outgoing_ranges: Vec<Range> = info
                .usages
                .iter()
                .filter(|u| u.parent_decl.as_deref() == Some(item_data.name.as_str()))
                .map(|u| u.range)
                .collect();
            if outgoing_ranges.is_empty() {
                continue;
            }
            let Some(target) = self.call_hierarchy_item_of(ident) else {
                continue;
            };
            if target.name == params.item.name {
                continue;
            }
            if let Some((_, ranges)) = grouped.iter_mut().find(|(k, _)| *k == target) {
                ranges.extend(outgoing_ranges);
            } else {
                grouped.push((target, outgoing_ranges));
            }
        }
        grouped.sort_by(|(a, _), (b, _)| a.name.cmp(&b.name));
        let calls: Vec<CallHierarchyOutgoingCall> = grouped
            .into_iter()
            .map(|(to, from_ranges)| CallHierarchyOutgoingCall { to, from_ranges })
            .collect();
        serde_json::to_value(calls).expect("serialize CallHierarchyOutgoingCall[]")
    }

    pub fn handle_prepare_module_hierarchy(&self, params: LeanPrepareModuleHierarchyParams) -> Value {
        let uri = params.text_document.uri;
        let Some(module) = self.module_for_uri(&uri) else {
            return Value::Null;
        };
        serde_json::to_value(LeanModule {
            name: module.to_owned(),
            uri,
            data: None,
        })
        .expect("serialize LeanModule")
    }

    pub fn handle_module_hierarchy_imports(&mut self, params: LeanModuleHierarchyImportsParams) -> Value {
        let raw_imports = self.raw_direct_imports_for(&params.module.name);
        let converted = self.convert_import_infos(&raw_imports);
        let mut by_mod: BTreeMap<String, Vec<ModuleImport>> = BTreeMap::new();
        for imp in converted {
            by_mod.entry(imp.module.clone()).or_default().push(imp);
        }
        let mut out: Vec<LeanImport> = by_mod
            .into_values()
            .filter_map(|group| collapse_identical_imports(&group))
            .map(|i| LeanImport {
                module: LeanModule { name: i.module, uri: i.uri, data: None },
                kind: LeanImportKind {
                    is_private: i.is_private,
                    is_all: i.is_all,
                    meta_kind: i.meta_kind,
                },
            })
            .collect();
        out.sort_by(|a, b| a.module.name.cmp(&b.module.name));
        serde_json::to_value(out).expect("serialize LeanImport[]")
    }

    pub fn handle_module_hierarchy_imported_by(&self, params: LeanModuleHierarchyImportedByParams) -> Value {
        let target = params.module.name.as_str();
        let mut seen: FxHashSet<String> = FxHashSet::default();
        let mut out: Vec<LeanImport> = Vec::new();

        // Active workers take precedence over workspace Plan entries.
        for (mod_name, w) in &self.workers {
            if w.is_setup_failure {
                continue;
            }
            seen.insert(mod_name.clone());
            let matching: Vec<ModuleImport> = self
                .convert_import_infos(&w.direct_imports)
                .into_iter()
                .filter(|i| i.module == target)
                .collect();
            if let Some(collapsed) = collapse_identical_imports(&matching) {
                out.push(LeanImport {
                    module: LeanModule { name: mod_name.clone(), uri: w.uri.clone(), data: None },
                    kind: LeanImportKind {
                        is_private: collapsed.is_private,
                        is_all: collapsed.is_all,
                        meta_kind: collapsed.meta_kind,
                    },
                });
            }
        }
        for (mod_name, wm) in &self.workspace_modules {
            if seen.contains(mod_name) {
                continue;
            }
            let matching: Vec<ModuleImport> = self
                .convert_import_infos(&wm.direct_imports)
                .into_iter()
                .filter(|i| i.module == target)
                .collect();
            if let Some(collapsed) = collapse_identical_imports(&matching) {
                out.push(LeanImport {
                    module: LeanModule { name: mod_name.clone(), uri: wm.uri.clone(), data: None },
                    kind: LeanImportKind {
                        is_private: collapsed.is_private,
                        is_all: collapsed.is_all,
                        meta_kind: collapsed.meta_kind,
                    },
                });
            }
        }
        out.sort_by(|a, b| a.module.name.cmp(&b.module.name));
        serde_json::to_value(out).expect("serialize LeanImport[]")
    }

    pub fn handle_workspace_symbol(&self, params: WorkspaceSymbolParams) -> Value {
        if params.query.is_empty() {
            return json!([]);
        }
        let mut matched: Vec<(String, f64, Location)> = Vec::new();
        for w in self.workers.values() {
            if w.is_setup_failure {
                continue;
            }
            for (ident, info) in &w.refs {
                let (RefIdent::Const { name, .. }, Some(loc)) = (ident, &info.definition) else {
                    continue;
                };
                let user = private_to_user_name(name);
                if let Some(score) = fuzzy_match_score_with_threshold(&params.query, &user, 0.1) {
                    matched.push((user, score, Location { uri: w.uri.clone(), range: loc.range }));
                }
            }
        }
        matched.sort_by(|(n1, s1, _), (n2, s2, _)| {
            if s1 == s2 {
                n1.len().cmp(&n2.len()).then_with(|| n1.cmp(n2))
            } else {
                s2.total_cmp(s1)
            }
        });
        matched.truncate(1000);
        let symbols: Vec<SymbolInformation> = matched
            .into_iter()
            .map(|(name, _, location)| SymbolInformation {
                name,
                kind: SYMBOL_KIND_CONSTANT,
                tags: Vec::new(),
                location,
            })
            .collect();
        serde_json::to_value(symbols).expect("serialize SymbolInformation[]")
    }
}

// =============================================================================
// LSP Request/Response Types
// =============================================================================

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct Location {
    pub uri: String,
    pub range: Range,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct TextEdit {
    pub range: Range,
    pub new_text: String,
}

#[derive(Clone, Debug, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct ReferenceContext {
    #[serde(default)]
    pub include_declaration: bool,
}

#[derive(Clone, Debug, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct ReferenceParams {
    pub text_document: TextDocumentIdentifier,
    pub position: Position,
    pub context: ReferenceContext,
}

#[derive(Clone, Debug, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct PrepareRenameParams {
    pub text_document: TextDocumentIdentifier,
    pub position: Position,
}

#[derive(Clone, Debug, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct RenameParams {
    pub text_document: TextDocumentIdentifier,
    pub position: Position,
    pub new_name: String,
}

#[derive(Clone, Debug, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct CallHierarchyPrepareParams {
    pub text_document: TextDocumentIdentifier,
    pub position: Position,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct CallHierarchyItem {
    pub name: String,
    pub kind: u8,
    pub uri: String,
    pub range: Range,
    pub selection_range: Range,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub data: Option<Value>,
}

#[derive(Clone, Debug, Deserialize)]
struct CallHierarchyItemData {
    module: String,
    name: String,
}

#[derive(Clone, Debug, Deserialize)]
pub struct CallHierarchyIncomingCallsParams {
    pub item: CallHierarchyItem,
}

#[derive(Clone, Debug, Serialize)]
#[serde(rename_all = "camelCase")]
struct CallHierarchyIncomingCall {
    from: CallHierarchyItem,
    from_ranges: Vec<Range>,
}

#[derive(Clone, Debug, Deserialize)]
pub struct CallHierarchyOutgoingCallsParams {
    pub item: CallHierarchyItem,
}

#[derive(Clone, Debug, Serialize)]
#[serde(rename_all = "camelCase")]
struct CallHierarchyOutgoingCall {
    to: CallHierarchyItem,
    from_ranges: Vec<Range>,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct LeanModule {
    pub name: String,
    pub uri: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub data: Option<Value>,
}

#[derive(Clone, Debug, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct LeanPrepareModuleHierarchyParams {
    pub text_document: TextDocumentIdentifier,
}

#[derive(Clone, Debug, Deserialize)]
pub struct LeanModuleHierarchyImportsParams {
    pub module: LeanModule,
}

#[derive(Clone, Debug, Deserialize)]
pub struct LeanModuleHierarchyImportedByParams {
    pub module: LeanModule,
}

#[derive(Clone, Debug, Serialize)]
#[serde(rename_all = "camelCase")]
struct LeanImportKind {
    is_private: bool,
    is_all: bool,
    meta_kind: ImportMetaKind,
}

#[derive(Clone, Debug, Serialize)]
struct LeanImport {
    module: LeanModule,
    kind: LeanImportKind,
}

#[derive(Clone, Debug, Deserialize)]
pub struct WorkspaceSymbolParams {
    #[serde(default)]
    pub query: String,
}

#[derive(Clone, Debug, Serialize)]
struct SymbolInformation {
    name: String,
    kind: u8,
    tags: Vec<u8>,
    location: Location,
}

#[derive(Clone, Debug, Default, Deserialize)]
pub struct WaitForILeansParams {
    #[serde(default)]
    pub uri: Option<String>,
    #[serde(default)]
    pub version: Option<i64>,
}

// =============================================================================
// Helpers (matching Lean's `PrivateName.lean`, `Init/Meta/Defs.lean`, `FuzzyMatching.lean`)
// =============================================================================

/// Strip implicit `Init` imports prepended by `HeaderSyntax.imports (includeInit := true)`
/// when converting `Plan::Module::imports` to explicit `RawImportInfo`s.
pub fn explicit_imports_from_plan(imports: &[crate::build::plan::Import]) -> Vec<RawImportInfo> {
    let slice = if imports.len() >= 2
        && imports[0].module == "Init"
        && !imports[0].import_all
        && imports[0].is_exported
        && !imports[0].is_meta
        && imports[1].module == "Init"
        && !imports[1].import_all
        && imports[1].is_exported
        && imports[1].is_meta
    {
        &imports[2..]
    } else {
        imports
    };
    slice
        .iter()
        .map(|i| RawImportInfo {
            module: i.module.clone(),
            is_private: !i.is_exported,
            is_all: i.import_all,
            is_meta: i.is_meta,
        })
        .collect()
}

fn parse_explicit_imports_from_file(path: &Path) -> Option<Vec<RawImportInfo>> {
    let text = std::fs::read_to_string(path).ok()?;
    let (_, imports) = crate::build::plan::parse_imports(&text).ok()?;
    Some(explicit_imports_from_plan(&imports))
}

/// Port of `Lean.privateToUserName?` (`Lean/PrivateName.lean`).
fn private_to_user_name(name: &str) -> String {
    let Some(rest) = name.strip_prefix("_private.") else {
        return name.to_owned();
    };
    let mut parts = rest.split('.');
    while let Some(part) = parts.next() {
        if part == "0" {
            let rem: Vec<&str> = parts.collect();
            if !rem.is_empty() {
                return rem.join(".");
            }
            return String::new();
        }
    }
    name.to_owned()
}

/// Port of `!(String.toName s).isAnonymous` (`Init/Meta/Defs.lean:splitNameLitAux`).
fn is_valid_lean_name(s: &str) -> bool {
    let mut rest = s;
    let mut count = 0usize;
    loop {
        let mut chars = rest.chars();
        let Some(curr) = chars.next() else {
            return false;
        };
        let after_comp = if curr == '«' {
            let Some(end) = rest.find('»') else {
                return false;
            };
            &rest[end + '»'.len_utf8()..]
        } else if crate::parse::chars::is_id_first(curr) {
            let len = rest
                .char_indices()
                .find(|(_, c)| !crate::parse::chars::is_id_rest(*c))
                .map_or(rest.len(), |(i, _)| i);
            &rest[len..]
        } else if curr.is_ascii_digit() {
            let len = rest
                .char_indices()
                .find(|(_, c)| !c.is_ascii_digit())
                .map_or(rest.len(), |(i, _)| i);
            &rest[len..]
        } else {
            return false;
        };
        count += 1;
        if after_comp.is_empty() {
            return count > 0;
        }
        if let Some(next) = after_comp.strip_prefix('.') {
            rest = next;
        } else {
            return false;
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum CharType {
    Lower,
    Upper,
    Separator,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum CharRole {
    Head,
    Tail,
    Separator,
}

fn char_type(c: char) -> CharType {
    if c.is_alphanumeric() {
        if c.is_uppercase() { CharType::Upper } else { CharType::Lower }
    } else {
        CharType::Separator
    }
}

fn char_role(prev: Option<CharType>, curr: CharType, next: Option<CharType>) -> CharRole {
    if curr == CharType::Separator {
        CharRole::Separator
    } else if prev.is_none() || prev == Some(CharType::Separator) {
        CharRole::Head
    } else if curr == CharType::Lower {
        CharRole::Tail
    } else if prev == Some(CharType::Upper) && next != Some(CharType::Lower) {
        CharRole::Tail
    } else {
        CharRole::Head
    }
}

fn string_roles(chars: &[char]) -> Vec<CharRole> {
    let types: Vec<CharType> = chars.iter().copied().map(char_type).collect();
    (0..types.len())
        .map(|i| {
            let prev = (i > 0).then(|| types[i - 1]);
            let next = (i + 1 < types.len()).then(|| types[i + 1]);
            char_role(prev, types[i], next)
        })
        .collect()
}

fn char_to_lower(c: char) -> char {
    c.to_lowercase().next().unwrap_or(c)
}

fn contains_in_order_lower(pattern: &[char], word: &[char]) -> bool {
    let mut pi = 0;
    for &wc in word {
        if pi == pattern.len() {
            return true;
        }
        if char_to_lower(pattern[pi]) == char_to_lower(wc) {
            pi += 1;
        }
    }
    pi == pattern.len()
}

/// Port of `Lean.FuzzyMatching.fuzzyMatchScore?` (`Lean/Data/FuzzyMatching.lean`).
fn fuzzy_match_score(pattern: &str, word: &str) -> Option<f64> {
    if pattern.is_empty() {
        return Some(1.0);
    }
    let p: Vec<char> = pattern.chars().collect();
    let w: Vec<char> = word.chars().collect();
    if p.len() > w.len() || !contains_in_order_lower(&p, &w) {
        return None;
    }
    let p_roles = string_roles(&p);
    let w_roles = string_roles(&w);

    let p_len = p.len();
    let w_len = w.len();
    const AWFUL: i16 = i16::MIN;

    let mut result = vec![AWFUL; p_len * w_len * 2];
    let mut run_lengths = vec![0i16; p_len * w_len];
    let mut start_penalties = vec![0i16; w_len];

    let mut last_sep_idx = 0usize;
    let mut penalty_ns = 0i16;
    let mut penalty_skip = 0i16;
    for wi in 0..w_len {
        if wi != 0 && w_roles[wi] == CharRole::Separator {
            penalty_skip = 0;
            penalty_ns = penalty_ns.wrapping_add(1);
            last_sep_idx = wi;
        }
        let skip = if wi == 0 {
            3
        } else if w_roles[wi] == CharRole::Head {
            1
        } else {
            0
        };
        penalty_skip = penalty_skip.wrapping_add(skip);
        start_penalties[wi] = penalty_skip.wrapping_add(penalty_ns);
    }

    let match_result = |pi: usize, wi: usize, consecutive: Option<i16>| -> i16 {
        let mut score: i16 = 1;
        if p[pi] == w[wi] || (p_roles[pi] == CharRole::Head && w_roles[wi] == CharRole::Head) {
            score = score.wrapping_add(1);
        }
        if wi == w_len - 1 && pi == p_len - 1 {
            score = score.wrapping_add(2);
        }
        if wi == 0 {
            score = score.wrapping_add(3);
        }
        if let Some(bonus) = consecutive {
            score = score.wrapping_add(bonus);
        }
        score
    };

    for pi in 0..p_len {
        let wi_end = w_len - (p_len - pi - 1);
        for wi in pi..wi_end {
            let miss_score = if wi >= 1 {
                let prev_idx = (pi * w_len + (wi - 1)) * 2;
                result[prev_idx].max(result[prev_idx + 1])
            } else {
                AWFUL
            };
            let mut match_score = AWFUL;
            let allowed = char_to_lower(p[pi]) == char_to_lower(w[wi])
                && !(p_roles[pi] == CharRole::Head && w_roles[wi] != CharRole::Head);
            if allowed {
                if pi >= 1 {
                    let run_len = run_lengths[(pi - 1) * w_len + (wi - 1)].wrapping_add(1);
                    run_lengths[pi * w_len + wi] = run_len;
                    let prev_idx = ((pi - 1) * w_len + (wi - 1)) * 2;
                    let from_miss = if result[prev_idx] == AWFUL {
                        AWFUL
                    } else {
                        result[prev_idx]
                            .wrapping_add(match_result(pi, wi, None))
                            .wrapping_sub(start_penalties[wi])
                    };
                    let from_match = if result[prev_idx + 1] == AWFUL {
                        AWFUL
                    } else {
                        result[prev_idx + 1].wrapping_add(match_result(pi, wi, Some(run_len)))
                    };
                    let best_prev = from_miss.max(from_match);
                    match_score = if best_prev == AWFUL {
                        AWFUL
                    } else if wi >= last_sep_idx {
                        best_prev.wrapping_add(1)
                    } else {
                        best_prev
                    };
                } else {
                    run_lengths[pi * w_len + wi] = 1;
                    match_score = match_result(pi, wi, None).wrapping_sub(start_penalties[wi]);
                }
            }
            let idx = (pi * w_len + wi) * 2;
            result[idx] = miss_score;
            result[idx + 1] = match_score;
        }
    }

    let last = ((p_len - 1) * w_len + (w_len - 1)) * 2;
    let best = result[last].max(result[last + 1]);
    if best == AWFUL {
        return None;
    }
    let mut score = best as i64;
    if p_len == w_len {
        score *= 2;
    }
    let perfect_match = (4 * p_len + ((p_len * (p_len + 1) / 2) - 1)) as f64;
    let norm = (score as f64) / perfect_match;
    Some(norm.clamp(0.0, 1.0))
}

pub fn fuzzy_match_score_with_threshold(pattern: &str, word: &str, threshold: f64) -> Option<f64> {
    fuzzy_match_score(pattern, word).filter(|&s| s > threshold)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn private_name_stripping_matches_lean() {
        assert_eq!(private_to_user_name("_private.Foo.Bar.0.helper"), "helper");
        assert_eq!(private_to_user_name("_private.Main.0.Ns.inner"), "Ns.inner");
        assert_eq!(private_to_user_name("Foo.Bar.baz"), "Foo.Bar.baz");
    }

    #[test]
    fn rename_ident_validation_matches_string_to_name() {
        assert!(is_valid_lean_name("addOne"));
        assert!(is_valid_lean_name("Foo.bar_1'"));
        assert!(is_valid_lean_name("«with space»"));
        assert!(!is_valid_lean_name(""));
        assert!(!is_valid_lean_name("bad name"));
        assert!(!is_valid_lean_name("foo."));
        assert!(!is_valid_lean_name(".foo"));
        assert!(!is_valid_lean_name("a+b"));
    }

    #[test]
    fn fuzzy_match_ranks_exact_and_camel_matches() {
        let exact = fuzzy_match_score_with_threshold("addOne", "addOne", 0.1).unwrap();
        let partial = fuzzy_match_score_with_threshold("addOne", "addOneHelper", 0.1).unwrap();
        assert!(exact >= partial);
        assert!(fuzzy_match_score_with_threshold("xyz", "addOne", 0.1).is_none());
    }

    #[test]
    fn rename_filters_overlapping_ranges_and_references_cross_file() {
        let mut idx = ReferenceIndex::default();
        let uri_a = "file:///ws/Lib.lean";
        let uri_b = "file:///ws/Main.lean";
        idx.register_worker(uri_a, "Lib", "", &[]);
        idx.register_worker(uri_b, "Main", "", &[]);

        idx.update_worker_refs(
            uri_a,
            ModuleRefsNotification {
                version: 1,
                module: "Lib".into(),
                is_setup_failure: false,
                direct_imports: vec![],
                references: vec![WireRefEntry {
                    ident: RefIdent::Const { module: "Lib".into(), name: "helper".into() },
                    definition: Some(WireRefLoc {
                        start_line: 0,
                        start_char: 4,
                        end_line: 0,
                        end_char: 10,
                        parent_decl: None,
                    }),
                    usages: vec![],
                }],
                decls: BTreeMap::from([("helper".into(), [0, 0, 0, 20, 0, 4, 0, 10])]),
            },
        );
        idx.update_worker_refs(
            uri_b,
            ModuleRefsNotification {
                version: 1,
                module: "Main".into(),
                is_setup_failure: false,
                direct_imports: vec![RawImportInfo {
                    module: "Lib".into(),
                    is_private: false,
                    is_all: false,
                    is_meta: false,
                }],
                references: vec![
                    WireRefEntry {
                        ident: RefIdent::Const { module: "Lib".into(), name: "helper".into() },
                        definition: None,
                        usages: vec![WireRefLoc {
                            start_line: 2,
                            start_char: 12,
                            end_line: 2,
                            end_char: 18,
                            parent_decl: Some("caller".into()),
                        }],
                    },
                    WireRefEntry {
                        ident: RefIdent::Const { module: "Main".into(), name: "caller".into() },
                        definition: Some(WireRefLoc {
                            start_line: 2,
                            start_char: 4,
                            end_line: 2,
                            end_char: 10,
                            parent_decl: None,
                        }),
                        usages: vec![],
                    },
                ],
                decls: BTreeMap::from([("caller".into(), [2, 0, 2, 20, 2, 4, 2, 10])]),
            },
        );

        let refs = idx.handle_references(ReferenceParams {
            text_document: TextDocumentIdentifier { uri: uri_b.into() },
            position: Position { line: 2, character: 14 },
            context: ReferenceContext { include_declaration: true },
        });
        assert_eq!(refs.as_array().unwrap().len(), 2);

        let rename = idx
            .handle_rename(RenameParams {
                text_document: TextDocumentIdentifier { uri: uri_b.into() },
                position: Position { line: 2, character: 14 },
                new_name: "helper2".into(),
            })
            .unwrap();
        assert_eq!(rename["changes"][uri_a].as_array().unwrap().len(), 1);
        assert_eq!(rename["changes"][uri_b].as_array().unwrap().len(), 1);

        let imp_by = idx.handle_module_hierarchy_imported_by(LeanModuleHierarchyImportedByParams {
            module: LeanModule { name: "Lib".into(), uri: uri_a.into(), data: None },
        });
        assert_eq!(imp_by.as_array().unwrap().len(), 1);
        assert_eq!(imp_by[0]["module"]["name"], "Main");

        let ch_items = idx.handle_prepare_call_hierarchy(CallHierarchyPrepareParams {
            text_document: TextDocumentIdentifier { uri: uri_a.into() },
            position: Position { line: 0, character: 5 },
        });
        let item: CallHierarchyItem = serde_json::from_value(ch_items[0].clone()).unwrap();
        let incoming = idx.handle_call_hierarchy_incoming(CallHierarchyIncomingCallsParams { item });
        assert_eq!(incoming.as_array().unwrap().len(), 1);
        assert_eq!(incoming[0]["from"]["name"], "caller");
    }
}
