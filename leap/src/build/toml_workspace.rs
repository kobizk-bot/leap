//! Native Rust workspace resolution for `lakefile.toml` workspaces, matching Lake 4.36's `Lake.loadWorkspace`
//! (`Lake/Load/{Workspace,Package,Toml,Resolve,Manifest,Materialize}.lean` and `Lake/Config/*.lean`) without
//! preparing or running the Lean `LakeOptions` resolver.
#![forbid(unsafe_code)]

use crate::build::plan::{ExeMeta, GlobMeta, LibMeta, PkgMeta, SeedModuleMeta, WorkspaceCatalog};
use crate::build::toml_parse::{self, Table, Value};
use crate::parse::chars::{is_id_first, is_id_rest};
use lean_rt::prims::io::{Observed, Spawn};
use rustc_hash::{FxHashMap, FxHashSet};
use serde::{Deserialize, Serialize};
use serde_json::value::RawValue;
use std::cmp::Ordering;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

/// Result of attempting native `lakefile.toml` workspace resolution.
pub enum NativeTomlResult {
    /// Fully resolved in Rust, identical to `LakeOptions meta`'s `WorkspaceCatalog`.
    Resolved {
        catalog: WorkspaceCatalog,
        observed: Observed,
        /// Exact snapshot captured as observations were performed; `None` if an observation changed mid-resolution.
        snapshot: Option<super::plan_cache::Snapshot>,
        /// Whether dependency materialization mutated the filesystem (git clone/checkout or copy).
        mutated: bool,
    },
    /// Workspace cannot be resolved purely via native TOML (e.g. root or dependency uses `lakefile.lean`,
    /// manifest missing/out-of-date with dependencies, malformed TOML, or `frontend-options` needed before cached).
    Fallback,
}

/// A Lean hierarchical `Name` (`Name.anonymous` / `Name.str` / `Name.num`).
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct LeanName(Vec<NamePart>);

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
enum NamePart {
    Str(String),
    Num(u64),
}

impl LeanName {
    fn anonymous() -> Self {
        Self(Vec::new())
    }

    fn simple(s: impl Into<String>) -> Self {
        Self(vec![NamePart::Str(s.into())])
    }

    fn is_anonymous(&self) -> bool {
        self.0.is_empty()
    }

    fn push_str(&self, s: impl Into<String>) -> Self {
        let mut out = self.0.clone();
        out.push(NamePart::Str(s.into()));
        Self(out)
    }

    fn push_num(&self, n: u64) -> Self {
        let mut out = self.0.clone();
        out.push(NamePart::Num(n));
        Self(out)
    }

    fn append(&self, other: &Self) -> Self {
        let mut out = self.0.clone();
        out.extend(other.0.iter().cloned());
        Self(out)
    }

    /// `Name.replacePrefix `weak .anonymous`: drop leading `"weak"` component if present.
    fn strip_weak_prefix(&self) -> Self {
        if matches!(self.0.first(), Some(NamePart::Str(s)) if s == "weak") {
            Self(self.0[1..].to_vec())
        } else {
            self.clone()
        }
    }

    /// Parse a Lean `Name` from `s` matching `String.toName` / `Lake.takeName`.
    /// Returns `None` if `s` is not a valid Lean name.
    fn parse(s: &str) -> Option<Self> {
        let (rest, name) = take_name(s);
        if rest.is_empty() && !name.is_anonymous() {
            Some(name)
        } else {
            None
        }
    }

    /// `Lake.stringToLegalOrSimpleName`: `s.toName` if valid and non-anonymous, else `Name.mkSimple s`.
    fn legal_or_simple(s: &str) -> Self {
        Self::parse(s).unwrap_or_else(|| Self::simple(s))
    }

    /// `Name.toString` (`escape := true`).
    fn to_string_escaped(&self) -> String {
        self.to_string_with_sep(".", true)
    }

    /// `Name.toString (escape := false)`.
    fn to_string_unescaped(&self) -> String {
        self.to_string_with_sep(".", false)
    }

    /// `Name.toStringWithSep sep escape`.
    fn to_string_with_sep(&self, sep: &str, escape: bool) -> String {
        if self.0.is_empty() {
            return String::from("[anonymous]");
        }
        let mut out = String::new();
        for (i, part) in self.0.iter().enumerate() {
            if i > 0 {
                out.push_str(sep);
            }
            match part {
                NamePart::Str(s) => {
                    if escape {
                        out.push_str(&escape_part(s));
                    } else {
                        out.push_str(s);
                    }
                }
                NamePart::Num(n) => {
                    out.push_str(&n.to_string());
                }
            }
        }
        out
    }

    /// `Lean.Name.hash` (`1723` for anonymous, `mix_hash(parent_hash, string_hash/nat_hash)`).
    fn lean_hash(&self) -> u64 {
        let mut h: u64 = 1723;
        for part in &self.0 {
            let ph = match part {
                NamePart::Str(s) => lean_rt::name::string_hash(s.as_bytes()),
                NamePart::Num(n) => *n,
            };
            h = lean_rt::name::mix_hash(h, ph);
        }
        h
    }

    /// `Lean.Name.quickCmp`: compare hash first, then components from tail to prefix (`Num < Str`).
    fn quick_cmp(&self, other: &Self) -> Ordering {
        let cmp = self.lean_hash().cmp(&other.lean_hash());
        if cmp != Ordering::Equal {
            return cmp;
        }
        let mut i = self.0.len();
        let mut j = other.0.len();
        loop {
            match (i, j) {
                (0, 0) => return Ordering::Equal,
                (0, _) => return Ordering::Less,
                (_, 0) => return Ordering::Greater,
                _ => {
                    i -= 1;
                    j -= 1;
                    let c = match (&self.0[i], &other.0[j]) {
                        (NamePart::Num(a), NamePart::Num(b)) => a.cmp(b),
                        (NamePart::Num(_), NamePart::Str(_)) => Ordering::Less,
                        (NamePart::Str(_), NamePart::Num(_)) => Ordering::Greater,
                        (NamePart::Str(a), NamePart::Str(b)) => a.as_bytes().cmp(b.as_bytes()),
                    };
                    if c != Ordering::Equal {
                        return c;
                    }
                }
            }
        }
    }

    /// Raw string components (matching `Lean.modToFilePath`, assuming module names are string parts).
    fn mod_to_file_path(&self, base: &Path, ext: &str) -> PathBuf {
        let mut p = base.to_path_buf();
        let len = self.0.len();
        for (i, part) in self.0.iter().enumerate() {
            let seg = match part {
                NamePart::Str(s) => s.clone(),
                NamePart::Num(n) => n.to_string(),
            };
            if i + 1 == len && !ext.is_empty() {
                p.push(format!("{seg}.{ext}"));
            } else {
                p.push(seg);
            }
        }
        p
    }
}

fn needs_no_escape(s: &str) -> bool {
    let mut chars = s.chars();
    let Some(first) = chars.next() else { return false };
    is_id_first(first) && chars.all(is_id_rest)
}

fn escape_part(s: &str) -> String {
    if s.is_empty() {
        return String::from("«»");
    }
    if needs_no_escape(s) || s.contains('»') {
        s.to_owned()
    } else {
        format!("«{s}»")
    }
}

fn take_name_part(s: &str) -> (&str, Option<NamePart>) {
    let mut chars = s.chars();
    let Some(curr) = chars.next() else {
        return (s, None);
    };
    if curr == '«' {
        let after_open = chars.as_str();
        if let Some(end_idx) = after_open.find('»') {
            let id = &after_open[..end_idx];
            let rest = &after_open[end_idx + '»'.len_utf8()..];
            return (rest, Some(NamePart::Str(id.to_owned())));
        }
        return (s, None);
    }
    if is_id_first(curr) {
        let mut end = curr.len_utf8();
        for c in chars {
            if is_id_rest(c) {
                end += c.len_utf8();
            } else {
                break;
            }
        }
        return (&s[end..], Some(NamePart::Str(s[..end].to_owned())));
    }
    if curr.is_ascii_digit() {
        let mut end = 1;
        for b in s.as_bytes()[1..].iter().copied() {
            if b.is_ascii_digit() {
                end += 1;
            } else {
                break;
            }
        }
        if let Ok(n) = s[..end].parse::<u64>() {
            return (&s[end..], Some(NamePart::Num(n)));
        }
    }
    (s, None)
}

fn take_name(s: &str) -> (&str, LeanName) {
    let (mut rest, first) = take_name_part(s);
    let Some(first) = first else {
        return (s, LeanName::anonymous());
    };
    let mut parts = vec![first];
    while let Some(after_dot) = rest.strip_prefix('.') {
        let (next_rest, next_part) = take_name_part(after_dot);
        let Some(p) = next_part else {
            break;
        };
        parts.push(p);
        rest = next_rest;
    }
    (rest, LeanName(parts))
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum BuildType {
    Debug,
    RelWithDebInfo,
    MinSizeRel,
    Release,
}

impl BuildType {
    fn parse(s: &str) -> Option<Self> {
        let mut chars = s.chars();
        let decap = match chars.next() {
            None => String::new(),
            Some(c) => format!("{}{}", c.to_lowercase(), chars.as_str()),
        };
        match decap.as_str() {
            "debug" => Some(Self::Debug),
            "relWithDebInfo" => Some(Self::RelWithDebInfo),
            "minSizeRel" => Some(Self::MinSizeRel),
            "release" => Some(Self::Release),
            _ => None,
        }
    }
}

#[derive(Debug, Clone)]
enum OptVal {
    Str(String),
    Bool(bool),
    Nat(u64),
}

impl OptVal {
    fn to_json(&self) -> serde_json::Value {
        match self {
            OptVal::Str(s) => serde_json::Value::String(s.clone()),
            OptVal::Bool(b) => serde_json::Value::Bool(*b),
            OptVal::Nat(n) => serde_json::Value::Number((*n).into()),
        }
    }
}

/// Recursively sort every JSON object's keys in UTF-8 lexicographical order to match
/// Lean's `Lean.Json.compress` (`Std.TreeMap String Json`), even when `serde_json`'s
/// `preserve_order` feature is enabled.
pub(crate) fn canonical_lean_json(value: serde_json::Value) -> serde_json::Value {
    match value {
        serde_json::Value::Array(items) => {
            serde_json::Value::Array(items.into_iter().map(canonical_lean_json).collect())
        }
        serde_json::Value::Object(map) => {
            let mut entries: Vec<(String, serde_json::Value)> = map
                .into_iter()
                .map(|(k, v)| (k, canonical_lean_json(v)))
                .collect();
            entries.sort_by(|(a, _), (b, _)| a.cmp(b));
            serde_json::Value::Object(entries.into_iter().collect())
        }
        other => other,
    }
}

#[derive(Debug, Clone, Default)]
struct LeanOptionsMap {
    entries: Vec<(LeanName, OptVal)>,
}

impl LeanOptionsMap {
    fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    fn insert(&mut self, name: LeanName, val: OptVal) {
        if let Some(slot) = self.entries.iter_mut().find(|(k, _)| *k == name) {
            slot.1 = val;
        } else {
            self.entries.push((name, val));
        }
    }

    fn extend_from(&mut self, other: &[(LeanName, OptVal)]) {
        for (k, v) in other {
            self.insert(k.clone(), v.clone());
        }
    }

    fn add_build_type(&mut self, bt: BuildType) {
        if bt == BuildType::Debug {
            self.insert(LeanName::simple("debugAssertions"), OptVal::Bool(true));
        }
    }

    fn to_raw_json(&self, frontend: Option<&FxHashSet<String>>) -> Option<Box<RawValue>> {
        if self.entries.is_empty() {
            return Some(RawValue::from_string(String::from("[]")).expect("valid JSON"));
        }
        let frontend = frontend?;
        let mut sorted = self.entries.clone();
        sorted.sort_by(|(a, _), (b, _)| a.quick_cmp(b));
        let arr = canonical_lean_json(serde_json::Value::Array(
            sorted
                .into_iter()
                .map(|(k, v)| {
                    let stripped = k.strip_weak_prefix().to_string_escaped();
                    let is_fe = frontend.contains(&stripped);
                    serde_json::json!({
                        "name": k.to_string_escaped(),
                        "value": v.to_json(),
                        "frontend": is_fe,
                    })
                })
                .collect(),
        ));
        let json = serde_json::to_string(&arr).expect("serialize LeanOptions");
        Some(RawValue::from_string(json).expect("valid RawValue"))
    }
}

#[derive(Debug, Clone)]
struct LeanCfg {
    build_type: BuildType,
    lean_options: Vec<(LeanName, OptVal)>,
    more_server_options: Vec<(LeanName, OptVal)>,
    more_lean_args: Vec<String>,
    weak_lean_args: Vec<String>,
    has_link_objs_or_libs: bool,
    allow_non_modules: bool,
    requires_module_system: bool,
}

impl Default for LeanCfg {
    fn default() -> Self {
        Self {
            build_type: BuildType::Release,
            lean_options: Vec::new(),
            more_server_options: Vec::new(),
            more_lean_args: Vec::new(),
            weak_lean_args: Vec::new(),
            has_link_objs_or_libs: false,
            allow_non_modules: false,
            requires_module_system: false,
        }
    }
}

#[derive(Clone)]
struct ParsedLibCfg {
    name: LeanName,
    src_dir: String,
    roots: Vec<LeanName>,
    globs: Vec<GlobMeta>,
    precompile_modules: bool,
    has_extra_deps: bool,
    /// Its `defaultFacets` are `elabArts` alone: the library builds its modules without their IR.
    elab_only_default: bool,
    lean: LeanCfg,
}

#[derive(Debug, Clone)]
struct ParsedExeCfg {
    name: LeanName,
    src_dir: String,
    root: LeanName,
    exe_name: String,
    has_extra_deps: bool,
    lean: LeanCfg,
}

#[derive(Debug, Clone)]
enum DepSrc {
    Path { dir: String, copy: bool },
    Git { url: String, rev: Option<String>, sub_dir: Option<String> },
}

#[derive(Debug, Clone)]
struct ParsedDep {
    name: LeanName,
    src: Option<DepSrc>,
    opts: Vec<(LeanName, String)>,
}

#[derive(Clone)]
struct ParsedPkgCfg {
    orig_name: LeanName,
    base_name: LeanName,
    key_name: LeanName,
    pretty_name: String,
    dir: PathBuf,
    bootstrap: bool,
    src_dir: String,
    build_dir: String,
    lean_lib_dir: String,
    native_lib_dir: String,
    bin_dir: String,
    packages_dir: String,
    precompile_modules: bool,
    more_global_server_args: Vec<String>,
    has_extra_dep_targets: bool,
    has_extern_libs: bool,
    enable_artifact_cache: Option<bool>,
    restore_all_artifacts: Option<bool>,
    lean: LeanCfg,
    default_targets: Vec<LeanName>,
    custom_targets: Vec<String>,
    libs: Vec<ParsedLibCfg>,
    exes: Vec<ParsedExeCfg>,
    deps: Vec<ParsedDep>,
    rel_config_file: String,
    lake_opts: Vec<(String, String)>,
    standalone_safe: bool,
}

impl ParsedPkgCfg {
    fn full_src_dir(&self) -> PathBuf {
        join_relative(&self.dir, Path::new(&self.src_dir))
    }

    fn full_build_dir(&self) -> PathBuf {
        join_relative(&self.dir, Path::new(&self.build_dir))
    }

    fn full_lean_lib_dir(&self) -> PathBuf {
        join_relative(&self.full_build_dir(), Path::new(&self.lean_lib_dir))
    }

    fn full_shared_lib_dir(&self) -> PathBuf {
        join_relative(&self.full_build_dir(), Path::new(&self.native_lib_dir))
    }

    fn full_bin_dir(&self) -> PathBuf {
        join_relative(&self.full_build_dir(), Path::new(&self.bin_dir))
    }

    fn id(&self) -> Option<String> {
        if self.bootstrap {
            None
        } else {
            Some(self.orig_name.to_string_unescaped())
        }
    }
}

/// `Lake.joinRelative`: if either path is `"."`, return the other; else `FilePath.join`.
fn join_relative(a: &Path, b: &Path) -> PathBuf {
    let a_s = a.to_string_lossy();
    let b_s = b.to_string_lossy();
    if b_s == "." {
        a.to_path_buf()
    } else if a_s == "." {
        b.to_path_buf()
    } else if b.is_absolute() {
        b.to_path_buf()
    } else {
        PathBuf::from(format!("{a_s}/{b_s}"))
    }
}

/// `Lake.relPathFrom`: strip `root/` prefix if present, else return `path` verbatim.
fn rel_path_from(root: &Path, path: &Path) -> String {
    let r = root.to_string_lossy();
    let p = path.to_string_lossy();
    if let Some(rest) = p.strip_prefix(r.as_ref()) {
        rest.strip_prefix('/').unwrap_or(rest).to_owned()
    } else {
        p.into_owned()
    }
}

fn decode_string(v: &Value) -> Option<String> {
    match v {
        Value::String(s) => Some(s.clone()),
        _ => None,
    }
}

fn decode_bool(v: &Value) -> Option<bool> {
    match v {
        Value::Boolean(b) => Some(*b),
        _ => None,
    }
}

fn decode_string_array(v: &Value) -> Option<Vec<String>> {
    match v {
        Value::Array(items) => items.iter().map(decode_string).collect(),
        _ => None,
    }
}

fn decode_name(v: &Value) -> Option<LeanName> {
    LeanName::parse(&decode_string(v)?)
}

fn decode_name_array(v: &Value) -> Option<Vec<LeanName>> {
    match v {
        Value::Array(items) => items.iter().map(decode_name).collect(),
        _ => None,
    }
}

fn decode_opt_val(v: &Value) -> Option<OptVal> {
    match v {
        Value::String(s) => Some(OptVal::Str(s.clone())),
        Value::Boolean(b) => Some(OptVal::Bool(*b)),
        Value::Integer(n) if *n >= 0 => Some(OptVal::Nat(*n as u64)),
        _ => None,
    }
}

fn decode_lean_options_aux(v: &Value, prefix: &LeanName, out: &mut Vec<(LeanName, OptVal)>) -> Option<()> {
    match v {
        Value::Table(t) => {
            for (k, child) in &t.items {
                let next = prefix.push_str(k.clone());
                decode_lean_options_aux(child, &next, out)?;
            }
            Some(())
        }
        other => {
            let val = decode_opt_val(other)?;
            out.push((prefix.clone(), val));
            Some(())
        }
    }
}

fn decode_lean_options(v: &Value) -> Option<Vec<(LeanName, OptVal)>> {
    let mut out = Vec::new();
    match v {
        Value::Array(items) => {
            for item in items {
                match item {
                    Value::Array(pair) if pair.len() == 2 => {
                        let name = decode_name(&pair[0])?;
                        let val = decode_opt_val(&pair[1])?;
                        out.push((name, val));
                    }
                    Value::Table(t) => {
                        let name = decode_name(t.get("name")?)?;
                        let val = decode_opt_val(t.get("value")?)?;
                        out.push((name, val));
                    }
                    _ => return None,
                }
            }
            Some(out)
        }
        Value::Table(t) => {
            for (k, child) in &t.items {
                let prefix = LeanName::simple(k.clone());
                decode_lean_options_aux(child, &prefix, &mut out)?;
            }
            Some(out)
        }
        _ => None,
    }
}

fn decode_glob(v: &Value) -> Option<GlobMeta> {
    let s = decode_string(v)?;
    let (rest, n) = take_name(&s);
    if n.is_anonymous() {
        return None;
    }
    if rest.is_empty() {
        return Some(GlobMeta { kind: String::from("one"), name: n.to_string_escaped() });
    }
    if let Some(suffix) = rest.strip_prefix('.') {
        match suffix.chars().next() {
            Some('+') => return Some(GlobMeta { kind: String::from("submodules"), name: n.to_string_escaped() }),
            Some('*') => return Some(GlobMeta { kind: String::from("andSubmodules"), name: n.to_string_escaped() }),
            _ => return None,
        }
    }
    None
}

fn decode_globs(v: &Value) -> Option<Vec<GlobMeta>> {
    match v {
        Value::Array(items) => items.iter().map(decode_glob).collect(),
        other => Some(vec![decode_glob(other)?]),
    }
}

fn decode_nonempty_array(v: &Value) -> Option<bool> {
    match v {
        Value::Array(items) => {
            // Validate element types minimally (strings for build keys / names).
            for item in items {
                if !matches!(item, Value::String(_)) {
                    return None;
                }
            }
            Some(!items.is_empty())
        }
        _ => None,
    }
}

fn decode_lean_cfg(t: &Table) -> Option<LeanCfg> {
    let mut cfg = LeanCfg::default();
    if let Some(v) = t.get("buildType") {
        cfg.build_type = BuildType::parse(&decode_string(v)?)?;
    }
    if let Some(v) = t.get("leanOptions") {
        cfg.lean_options = decode_lean_options(v)?;
    }
    if let Some(v) = t.get("moreServerOptions") {
        cfg.more_server_options = decode_lean_options(v)?;
    }
    if let Some(v) = t.get("moreLeanArgs") {
        cfg.more_lean_args = decode_string_array(v)?;
    }
    if let Some(v) = t.get("weakLeanArgs") {
        cfg.weak_lean_args = decode_string_array(v)?;
    }
    if let Some(v) = t.get("moreLinkObjs")
        && decode_nonempty_array(v)?
    {
        cfg.has_link_objs_or_libs = true;
    }
    if let Some(v) = t.get("moreLinkLibs")
        && decode_nonempty_array(v)?
    {
        cfg.has_link_objs_or_libs = true;
    }
    if let Some(v) = t.get("allowNonModules") {
        cfg.allow_non_modules = decode_bool(v)?;
    }
    if let Some(v) = t.get("requiresModuleSystem") {
        cfg.requires_module_system = decode_bool(v)?;
    }
    Some(cfg)
}

fn decode_dep_src(t: &Table) -> Option<DepSrc> {
    match decode_string(t.get("type")?)?.as_str() {
        "path" => {
            let dir = decode_string(t.get("dir")?)?;
            let copy = match t.get("copy") {
                Some(v) => decode_bool(v)?,
                None => false,
            };
            Some(DepSrc::Path { dir, copy })
        }
        "git" => {
            let url = decode_string(t.get("url")?)?;
            let rev = match t.get("rev") {
                Some(v) => Some(decode_string(v)?),
                None => None,
            };
            let sub_dir = match t.get("subDir") {
                Some(v) => Some(decode_string(v)?),
                None => None,
            };
            Some(DepSrc::Git { url, rev, sub_dir })
        }
        _ => None,
    }
}

fn decode_dep(v: &Value) -> Option<ParsedDep> {
    let Value::Table(t) = v else { return None };
    let name = LeanName::legal_or_simple(&decode_string(t.get("name")?)?);
    let rev = match t.get("rev") {
        Some(v) => Some(decode_string(v)?),
        None => None,
    };
    let src = if let Some(path_v) = t.get("path") {
        let dir = decode_string(path_v)?;
        let copy = match t.get("copy") {
            Some(v) => decode_bool(v)?,
            None => false,
        };
        Some(DepSrc::Path { dir, copy })
    } else if let Some(git_v) = t.get("git") {
        match git_v {
            Value::String(url) => {
                let sub_dir = match t.get("subDir") {
                    Some(v) => Some(decode_string(v)?),
                    None => None,
                };
                Some(DepSrc::Git { url: url.clone(), rev, sub_dir })
            }
            Value::Table(gt) => {
                let url = decode_string(gt.get("url")?)?;
                let sub_dir = match gt.get("subDir") {
                    Some(v) => Some(decode_string(v)?),
                    None => None,
                };
                Some(DepSrc::Git { url, rev, sub_dir })
            }
            _ => return None,
        }
    } else if let Some(src_v) = t.get("source") {
        let Value::Table(st) = src_v else { return None };
        Some(decode_dep_src(st)?)
    } else {
        None
    };
    let opts = match t.get("opts") {
        Some(Value::Table(ot)) => {
            let mut out = Vec::with_capacity(ot.items.len());
            for (k, v) in &ot.items {
                out.push((LeanName::legal_or_simple(k), decode_string(v)?));
            }
            out
        }
        Some(_) => return None,
        None => Vec::new(),
    };
    Some(ParsedDep { name, src, opts })
}

fn parse_pkg_toml(
    toml_text: &str,
    pkg_dir: PathBuf,
    ws_idx: u64,
    assigned_name: Option<LeanName>,
) -> Option<ParsedPkgCfg> {
    let table = toml_parse::parse(toml_text).ok()?;
    let orig_name = LeanName::legal_or_simple(&decode_string(table.get("name")?)?);
    let base_name = assigned_name.unwrap_or_else(|| orig_name.clone());
    let key_name = base_name.push_num(ws_idx);
    let pretty_name = base_name.to_string_unescaped();

    let bootstrap = match table.get("bootstrap") {
        Some(v) => decode_bool(v)?,
        None => false,
    };
    let src_dir = match table.get("srcDir") {
        Some(v) => decode_string(v)?,
        None => String::from("."),
    };
    let build_dir = match table.get("buildDir") {
        Some(v) => decode_string(v)?,
        None => String::from(".lake/build"),
    };
    let lean_lib_dir = match table.get("leanLibDir") {
        Some(v) => decode_string(v)?,
        None => String::from("lib/lean"),
    };
    let native_lib_dir = match table.get("nativeLibDir") {
        Some(v) => decode_string(v)?,
        None => String::from("lib"),
    };
    let bin_dir = match table.get("binDir") {
        Some(v) => decode_string(v)?,
        None => String::from("bin"),
    };
    let packages_dir = match table.get("packagesDir") {
        Some(v) => decode_string(v)?,
        None => String::from(".lake/packages"),
    };
    let precompile_modules = match table.get("precompileModules") {
        Some(v) => decode_bool(v)?,
        None => false,
    };
    // PackageConfig has aliases `moreGlobalServerArgs, moreServerArgs`: in Lake's `decodeTomlConfig`,
    // fields are processed in table order, so whichever appears last wins.
    let mut more_global_server_args = Vec::new();
    let mut enable_artifact_cache = None;
    let mut restore_all_artifacts = None;
    for (k, v) in &table.items {
        match k.as_str() {
            "moreGlobalServerArgs" | "moreServerArgs" => {
                more_global_server_args = decode_string_array(v)?;
            }
            "enableArtifactCache" | "enableArtifactCache?" => {
                enable_artifact_cache = Some(decode_bool(v)?);
            }
            "restoreAllArtifacts" | "restoreAllArtifacts?" => {
                restore_all_artifacts = Some(decode_bool(v)?);
            }
            _ => {}
        }
    }
    let has_extra_dep_targets = match table.get("extraDepTargets") {
        Some(v) => decode_nonempty_array(v)?,
        None => false,
    };
    let lean = decode_lean_cfg(&table)?;
    let default_targets = match table.get("defaultTargets") {
        Some(v) => decode_string_array(v)?
            .into_iter()
            .map(|s| LeanName::legal_or_simple(&s))
            .collect(),
        None => Vec::new(),
    };
    let deps = match table.get("require") {
        Some(Value::Array(items)) => items.iter().map(decode_dep).collect::<Option<Vec<_>>>()?,
        Some(_) => return None,
        None => Vec::new(),
    };

    // Decode target decls in Lake's order (`lean_lib`, `lean_exe`, `input_file`, `input_dir`),
    // rejecting duplicate target names or duplicate exe roots (falling back to Lake for exact diagnostics).
    let mut seen_targets: FxHashSet<LeanName> = FxHashSet::default();
    let mut libs = Vec::new();
    if let Some(libs_val) = table.get("lean_lib") {
        let Value::Array(items) = libs_val else { return None };
        for item in items {
            let Value::Table(t) = item else { return None };
            let name = LeanName::legal_or_simple(&decode_string(t.get("name")?)?);
            if !seen_targets.insert(name.clone()) {
                return None;
            }
            let lib_src_dir = match t.get("srcDir") {
                Some(v) => decode_string(v)?,
                None => String::from("."),
            };
            let roots = match t.get("roots") {
                Some(v) => decode_name_array(v)?,
                None => vec![name.clone()],
            };
            let globs = match t.get("globs") {
                Some(v) => decode_globs(v)?,
                None => roots
                    .iter()
                    .map(|r| GlobMeta { kind: String::from("one"), name: r.to_string_escaped() })
                    .collect(),
            };
            let lib_precompile = match t.get("precompileModules") {
                Some(v) => decode_bool(v)?,
                None => false,
            };
            let has_needs = match t.get("needs") {
                Some(v) => decode_nonempty_array(v)?,
                None => false,
            };
            let has_extra = match t.get("extraDepTargets") {
                Some(v) => decode_nonempty_array(v)?,
                None => false,
            };
            // `decodeFacets`: each facet under the library facet kind; Lake's default is `leanArts`.
            let elab_only_default = match t.get("defaultFacets") {
                Some(v) => decode_name_array(v)?.iter().all(|f| f.to_string_escaped() == "elabArts"),
                None => false,
            };
            let lib_lean = decode_lean_cfg(t)?;
            libs.push(ParsedLibCfg {
                name,
                src_dir: lib_src_dir,
                roots,
                globs,
                precompile_modules: lib_precompile,
                has_extra_deps: has_needs || has_extra,
                elab_only_default,
                lean: lib_lean,
            });
        }
    }

    let mut exes = Vec::new();
    let mut seen_exe_roots: FxHashSet<LeanName> = FxHashSet::default();
    if let Some(exes_val) = table.get("lean_exe") {
        let Value::Array(items) = exes_val else { return None };
        for item in items {
            let Value::Table(t) = item else { return None };
            let name = LeanName::legal_or_simple(&decode_string(t.get("name")?)?);
            if !seen_targets.insert(name.clone()) {
                return None;
            }
            let exe_src_dir = match t.get("srcDir") {
                Some(v) => decode_string(v)?,
                None => String::from("."),
            };
            let root = match t.get("root") {
                Some(v) => decode_name(v)?,
                None => name.clone(),
            };
            if !seen_exe_roots.insert(root.clone()) {
                return None;
            }
            let exe_name = match t.get("exeName") {
                Some(v) => decode_string(v)?,
                None => name.to_string_with_sep("-", false),
            };
            let has_needs = match t.get("needs") {
                Some(v) => decode_nonempty_array(v)?,
                None => false,
            };
            let has_extra = match t.get("extraDepTargets") {
                Some(v) => decode_nonempty_array(v)?,
                None => false,
            };
            let exe_lean = decode_lean_cfg(t)?;
            exes.push(ParsedExeCfg {
                name,
                src_dir: exe_src_dir,
                root,
                exe_name,
                has_extra_deps: has_needs || has_extra,
                lean: exe_lean,
            });
        }
    }

    // Check `input_file` and `input_dir` for duplicate target names.
    for kw in ["input_file", "input_dir"] {
        if let Some(val) = table.get(kw) {
            let Value::Array(items) = val else { return None };
            for item in items {
                let Value::Table(t) = item else { return None };
                let name = LeanName::legal_or_simple(&decode_string(t.get("name")?)?);
                if !seen_targets.insert(name) {
                    return None;
                }
            }
        }
    }

    Some(ParsedPkgCfg {
        orig_name,
        base_name,
        key_name,
        pretty_name,
        dir: pkg_dir,
        bootstrap,
        src_dir,
        build_dir,
        lean_lib_dir,
        native_lib_dir,
        bin_dir,
        packages_dir,
        precompile_modules,
        more_global_server_args,
        has_extra_dep_targets,
        has_extern_libs: false,
        enable_artifact_cache,
        restore_all_artifacts,
        lean,
        default_targets,
        custom_targets: Vec::new(),
        libs,
        exes,
        deps,
        rel_config_file: String::new(),
        lake_opts: Vec::new(),
        standalone_safe: true,
    })
}

/// A parsed `lake-manifest.json` package entry (versions 0.5..0.7 and 1.0..1.3).
#[derive(Debug, Clone)]
struct ManifestEntry {
    name: LeanName,
    config_file: String,
    src: ManifestEntrySrc,
}

#[derive(Debug, Clone)]
enum ManifestEntrySrc {
    Path {
        dir: String,
        copy: bool,
    },
    Git {
        url: String,
        rev: String,
        input_rev: Option<String>,
        sub_dir: Option<String>,
    },
}

struct ParsedManifest {
    packages_dir: Option<String>,
    packages: Vec<ManifestEntry>,
}

fn parse_manifest_version(obj: &serde_json::Map<String, serde_json::Value>) -> Option<(u64, u64)> {
    let ver = obj.get("version").or_else(|| obj.get("schemaVersion"))?;
    match ver {
        serde_json::Value::Number(n) => {
            let minor = n.as_u64()?;
            if minor < 5 {
                return None;
            }
            Some((0, minor))
        }
        serde_json::Value::String(s) => {
            let core = s.split('-').next()?;
            let mut parts = core.split('.');
            let major: u64 = parts.next()?.parse().ok()?;
            let minor: u64 = parts.next()?.parse().ok()?;
            let _patch: u64 = parts.next().unwrap_or("0").parse().ok()?;
            if parts.next().is_some() || major > 1 || (major == 0 && minor < 5) {
                return None;
            }
            Some((major, minor))
        }
        _ => None,
    }
}

fn parse_manifest_entry_v7(val: &serde_json::Value) -> Option<ManifestEntry> {
    let obj = val.as_object()?;
    let name_str = obj.get("name")?.as_str()?;
    let name = LeanName::parse(name_str)?;
    let kind = obj.get("type")?.as_str()?;
    let config_file = obj
        .get("configFile")
        .and_then(|v| v.as_str())
        .unwrap_or("lakefile")
        .to_owned();
    let src = match kind {
        "path" => ManifestEntrySrc::Path {
            dir: obj.get("dir")?.as_str()?.to_owned(),
            copy: obj.get("copy").and_then(|v| v.as_bool()).unwrap_or(false),
        },
        "git" => ManifestEntrySrc::Git {
            url: obj.get("url")?.as_str()?.to_owned(),
            rev: obj.get("rev")?.as_str()?.to_owned(),
            input_rev: obj.get("inputRev").and_then(|v| v.as_str()).map(str::to_owned),
            sub_dir: obj.get("subDir").and_then(|v| v.as_str()).map(str::to_owned),
        },
        _ => return None,
    };
    Some(ManifestEntry { name, config_file, src })
}

fn parse_manifest_entry_v6(val: &serde_json::Value) -> Option<ManifestEntry> {
    let obj = val.as_object()?;
    if let Some(p) = obj.get("path").and_then(|v| v.as_object()) {
        let name = LeanName::parse(p.get("name")?.as_str()?)?;
        let dir = p.get("dir")?.as_str()?.to_owned();
        return Some(ManifestEntry {
            name,
            config_file: String::from("lakefile"),
            src: ManifestEntrySrc::Path { dir, copy: false },
        });
    }
    if let Some(g) = obj.get("git").and_then(|v| v.as_object()) {
        let name = LeanName::parse(g.get("name")?.as_str()?)?;
        let url = g.get("url")?.as_str()?.to_owned();
        let rev = g.get("rev")?.as_str()?.to_owned();
        let input_rev = g.get("inputRev?").and_then(|v| v.as_str()).map(str::to_owned);
        let sub_dir = g.get("subDir?").and_then(|v| v.as_str()).map(str::to_owned);
        return Some(ManifestEntry {
            name,
            config_file: String::from("lakefile"),
            src: ManifestEntrySrc::Git { url, rev, input_rev, sub_dir },
        });
    }
    None
}

fn parse_manifest(text: &str) -> Option<ParsedManifest> {
    let val: serde_json::Value = serde_json::from_str(text).ok()?;
    let obj = val.as_object()?;
    let ver = parse_manifest_version(obj)?;
    let packages_dir = obj.get("packagesDir").and_then(|v| v.as_str()).map(str::to_owned);
    let pkgs_arr = match obj.get("packages") {
        Some(serde_json::Value::Array(arr)) => arr.as_slice(),
        None => &[],
        _ => return None,
    };
    let mut packages = Vec::with_capacity(pkgs_arr.len());
    for item in pkgs_arr {
        let entry = if ver < (0, 7) {
            parse_manifest_entry_v6(item)?
        } else {
            parse_manifest_entry_v7(item)?
        };
        packages.push(entry);
    }
    Some(ParsedManifest { packages_dir, packages })
}

fn env_to_bool(s: &str) -> Option<bool> {
    match s.to_ascii_lowercase().as_str() {
        "y" | "yes" | "t" | "true" | "on" | "1" => Some(true),
        "n" | "no" | "f" | "false" | "off" | "0" => Some(false),
        _ => None,
    }
}

fn get_env(obs: &mut super::plan_cache::ObservedRecorder, key: &str) -> Option<String> {
    obs.get_env(key)
}

fn strip_trailing_slash(mut s: String) -> String {
    if s.ends_with('/') {
        s.pop();
    }
    s
}

fn toolchain_to_dir(tc: &str) -> String {
    let mut out = String::with_capacity(tc.len() + 8);
    for c in tc.chars() {
        if c == '/' {
            out.push_str("--");
        } else if c == ':' {
            out.push_str("---");
        } else {
            out.push(c);
        }
    }
    out
}

fn read_observed_file(obs: &mut super::plan_cache::ObservedRecorder, path: &Path) -> Option<String> {
    obs.read_string(path)
}

fn path_exists_observed(obs: &mut super::plan_cache::ObservedRecorder, path: &Path) -> bool {
    obs.path_exists(path)
}

fn canonicalize_observed(obs: &mut super::plan_cache::ObservedRecorder, path: &Path) -> Option<PathBuf> {
    obs.canonicalize(path)
}

const PKG_CONFIG_CACHE_VERSION: u32 = 1;

/// Serialized `LeanConfig` extracted from a `lakefile.lean` package by `LakeOptions`.
#[derive(Deserialize, Serialize, Clone)]
#[serde(rename_all = "camelCase")]
pub struct CachedLeanCfg {
    pub build_type: String,
    pub lean_options: Vec<(String, serde_json::Value)>,
    pub more_server_options: Vec<(String, serde_json::Value)>,
    pub more_lean_args: Vec<String>,
    pub weak_lean_args: Vec<String>,
    pub has_link_objs_or_libs: bool,
    pub allow_non_modules: bool,
    pub requires_module_system: bool,
}

#[derive(Deserialize, Serialize, Clone)]
#[serde(rename_all = "camelCase")]
pub struct CachedLibCfg {
    pub name: String,
    pub src_dir: String,
    pub roots: Vec<String>,
    pub globs: Vec<GlobMeta>,
    pub precompile_modules: bool,
    pub has_extra_deps: bool,
    /// Absent from the package configurations of toolchain sets published before it: Lake's default, `leanArts`.
    #[serde(default)]
    pub elab_only_default: bool,
    pub lean: CachedLeanCfg,
}

#[derive(Deserialize, Serialize, Clone)]
#[serde(rename_all = "camelCase")]
pub struct CachedExeCfg {
    pub name: String,
    pub src_dir: String,
    pub root: String,
    pub exe_name: String,
    pub has_extra_deps: bool,
    pub lean: CachedLeanCfg,
}

#[derive(Deserialize, Serialize, Clone)]
#[serde(tag = "kind", rename_all = "camelCase")]
pub enum CachedDepSrc {
    Path {
        dir: String,
        copy: bool,
    },
    #[serde(rename_all = "camelCase")]
    Git {
        url: String,
        rev: Option<String>,
        sub_dir: Option<String>,
    },
}

#[derive(Deserialize, Serialize, Clone)]
#[serde(rename_all = "camelCase")]
pub struct CachedDep {
    pub name: String,
    pub src: Option<CachedDepSrc>,
    #[serde(default)]
    pub opts: Vec<(String, String)>,
}

/// Directory-independent configuration of a single `lakefile.lean` package.
#[derive(Deserialize, Serialize, Clone)]
#[serde(rename_all = "camelCase")]
pub struct CachedPkgConfig {
    pub orig_name: String,
    pub bootstrap: bool,
    pub src_dir: String,
    pub build_dir: String,
    pub lean_lib_dir: String,
    pub native_lib_dir: String,
    pub bin_dir: String,
    pub packages_dir: String,
    pub precompile_modules: bool,
    pub more_global_server_args: Vec<String>,
    pub has_extra_dep_targets: bool,
    pub has_extern_libs: bool,
    pub enable_artifact_cache: Option<bool>,
    pub restore_all_artifacts: Option<bool>,
    pub lean: CachedLeanCfg,
    pub default_targets: Vec<String>,
    #[serde(default)]
    pub custom_targets: Vec<String>,
    pub libs: Vec<CachedLibCfg>,
    pub exes: Vec<CachedExeCfg>,
    pub deps: Vec<CachedDep>,
}

/// One `lakefile.lean` package record emitted by `LakeOptions meta` or `LakeOptions pkg-config`.
#[derive(Deserialize, Serialize, Clone)]
#[serde(rename_all = "camelCase")]
pub struct ExtractedPkgConfig {
    pub pkg_dir: String,
    pub rel_config_file: String,
    #[serde(default)]
    pub lake_opts: Vec<(String, String)>,
    pub pkg: CachedPkgConfig,
}

/// On-disk content-keyed cache entry for a `lakefile.lean` package.
#[derive(Deserialize, Serialize, Clone)]
#[serde(rename_all = "camelCase")]
pub struct LeanPkgCacheEntry {
    pub version: u32,
    pub pkg: CachedPkgConfig,
    /// Non-standard environment variables read while evaluating this workspace, with their observed values.
    #[serde(default)]
    pub extra_env: Vec<(String, Option<String>)>,
    /// Extra non-standard files inside `pkg_dir` read while evaluating this workspace: `(rel_path, blake3_hex)`.
    #[serde(default)]
    pub extra_files: Vec<(String, Option<String>)>,
}

fn json_to_opt_val(v: &serde_json::Value) -> Option<OptVal> {
    match v {
        serde_json::Value::String(s) => Some(OptVal::Str(s.clone())),
        serde_json::Value::Bool(b) => Some(OptVal::Bool(*b)),
        serde_json::Value::Number(n) => n.as_u64().map(OptVal::Nat),
        _ => None,
    }
}

fn cached_lean_cfg_to_parsed(c: &CachedLeanCfg) -> Option<LeanCfg> {
    let build_type = BuildType::parse(&c.build_type)?;
    let mut lean_options = Vec::with_capacity(c.lean_options.len());
    for (k, v) in &c.lean_options {
        lean_options.push((LeanName::parse(k)?, json_to_opt_val(v)?));
    }
    let mut more_server_options = Vec::with_capacity(c.more_server_options.len());
    for (k, v) in &c.more_server_options {
        more_server_options.push((LeanName::parse(k)?, json_to_opt_val(v)?));
    }
    Some(LeanCfg {
        build_type,
        lean_options,
        more_server_options,
        more_lean_args: c.more_lean_args.clone(),
        weak_lean_args: c.weak_lean_args.clone(),
        has_link_objs_or_libs: c.has_link_objs_or_libs,
        allow_non_modules: c.allow_non_modules,
        requires_module_system: c.requires_module_system,
    })
}

fn cached_pkg_to_parsed(
    c: &CachedPkgConfig,
    pkg_dir: PathBuf,
    ws_idx: u64,
    assigned_name: Option<LeanName>,
) -> Option<ParsedPkgCfg> {
    let orig_name = LeanName::parse(&c.orig_name)?;
    let base_name = assigned_name.unwrap_or_else(|| orig_name.clone());
    let key_name = base_name.push_num(ws_idx);
    let pretty_name = base_name.to_string_unescaped();
    let lean = cached_lean_cfg_to_parsed(&c.lean)?;
    let mut default_targets = Vec::with_capacity(c.default_targets.len());
    for t in &c.default_targets {
        default_targets.push(LeanName::parse(t)?);
    }
    let mut libs = Vec::with_capacity(c.libs.len());
    for lib in &c.libs {
        let mut roots = Vec::with_capacity(lib.roots.len());
        for r in &lib.roots {
            roots.push(LeanName::parse(r)?);
        }
        libs.push(ParsedLibCfg {
            name: LeanName::parse(&lib.name)?,
            src_dir: lib.src_dir.clone(),
            roots,
            globs: lib.globs.clone(),
            precompile_modules: lib.precompile_modules,
            has_extra_deps: lib.has_extra_deps,
            elab_only_default: lib.elab_only_default,
            lean: cached_lean_cfg_to_parsed(&lib.lean)?,
        });
    }
    let mut exes = Vec::with_capacity(c.exes.len());
    for exe in &c.exes {
        exes.push(ParsedExeCfg {
            name: LeanName::parse(&exe.name)?,
            src_dir: exe.src_dir.clone(),
            root: LeanName::parse(&exe.root)?,
            exe_name: exe.exe_name.clone(),
            has_extra_deps: exe.has_extra_deps,
            lean: cached_lean_cfg_to_parsed(&exe.lean)?,
        });
    }
    let mut deps = Vec::with_capacity(c.deps.len());
    for dep in &c.deps {
        let src = dep.src.as_ref().map(|s| match s {
            CachedDepSrc::Path { dir, copy } => DepSrc::Path { dir: dir.clone(), copy: *copy },
            CachedDepSrc::Git { url, rev, sub_dir } => DepSrc::Git {
                url: url.clone(),
                rev: rev.clone(),
                sub_dir: sub_dir.clone(),
            },
        });
        let mut opts = Vec::with_capacity(dep.opts.len());
        for (k, v) in &dep.opts {
            opts.push((LeanName::parse(k)?, v.clone()));
        }
        deps.push(ParsedDep {
            name: LeanName::parse(&dep.name)?,
            src,
            opts,
        });
    }
    Some(ParsedPkgCfg {
        orig_name,
        base_name,
        key_name,
        pretty_name,
        dir: pkg_dir,
        bootstrap: c.bootstrap,
        src_dir: c.src_dir.clone(),
        build_dir: c.build_dir.clone(),
        lean_lib_dir: c.lean_lib_dir.clone(),
        native_lib_dir: c.native_lib_dir.clone(),
        bin_dir: c.bin_dir.clone(),
        packages_dir: c.packages_dir.clone(),
        precompile_modules: c.precompile_modules,
        more_global_server_args: c.more_global_server_args.clone(),
        has_extra_dep_targets: c.has_extra_dep_targets,
        has_extern_libs: c.has_extern_libs,
        enable_artifact_cache: c.enable_artifact_cache,
        restore_all_artifacts: c.restore_all_artifacts,
        lean,
        default_targets,
        custom_targets: c.custom_targets.clone(),
        libs,
        exes,
        deps,
        rel_config_file: String::new(),
        lake_opts: Vec::new(),
        standalone_safe: true,
    })
}

/// Content key for a `lakefile.lean` package configuration: covers format version, toolchain key,
/// host OS/arch, BLAKE3 of `lakefile.lean` bytes, and sorted `lakeOpts` passed by the parent `require`.
pub fn package_config_key(toolchain_key: &str, source_bytes: &[u8], lake_opts: &[(String, String)]) -> String {
    let mut sorted_opts = lake_opts.to_vec();
    sorted_opts.sort();
    let mut h = blake3::Hasher::new();
    h.update(b"leap-lean-pkg-config ");
    h.update(&PKG_CONFIG_CACHE_VERSION.to_le_bytes());
    h.update(toolchain_key.as_bytes()).update(b" ");
    h.update(std::env::consts::OS.as_bytes()).update(b" ");
    h.update(std::env::consts::ARCH.as_bytes()).update(b" ");
    h.update(blake3::hash(source_bytes).as_bytes()).update(b" ");
    for (k, v) in &sorted_opts {
        h.update(k.as_bytes()).update(b" ");
        h.update(v.as_bytes()).update(b" ");
    }
    h.finalize().to_hex()[..32].to_owned()
}

/// Whether a `lakefile.lean` only imports standard toolchain modules (`Init`, `Std`, `Lean`, `Lake`).
pub(crate) fn lakefile_imports_are_toolchain_only(source: &str) -> bool {
    let Ok((_, imports)) = crate::build::plan::parse_imports(source) else {
        return false;
    };
    imports.iter().all(|imp| {
        let root = imp.module.split('.').next().unwrap_or("");
        matches!(root, "Init" | "Std" | "Lean" | "Lake")
    })
}

/// Environment variables read by Lake's own workspace loader and Leap's runtime (not custom `lakefile.lean` logic).
fn is_standard_lake_env(name: &str) -> bool {
    matches!(
        name,
        "ELAN"
            | "ELAN_HOME"
            | "ELAN_TOOLCHAIN"
            | "HOME"
            | "XDG_CACHE_HOME"
            | "XDG_CONFIG_HOME"
            | "XDG_DATA_HOME"
            | "LAKE"
            | "LAKE_HOME"
            | "LAKE_CONFIG"
            | "LAKE_PKG_URL_MAP"
            | "LAKE_NO_CACHE"
            | "LAKE_CACHE_DIR"
            | "LAKE_CACHE_KEY"
            | "LAKE_CACHE_ARTIFACT_ENDPOINT"
            | "LAKE_CACHE_REVISION_ENDPOINT"
            | "LAKE_CACHE_SERVICE"
            | "LAKE_ARTIFACT_CACHE"
            | "LAKE_RESTORE_ARTIFACTS"
            | "LAKE_OVERRIDE_LEAN"
            | "LEAN"
            | "LEAN_SYSROOT"
            | "LEAN_AR"
            | "LEAN_CC"
            | "LEAN_PATH"
            | "LEAN_SRC_PATH"
            | "LEAN_GITHASH"
            | "LEAN_NUM_THREADS"
            | "AR"
            | "CC"
            | "PATH"
            | "LD_LIBRARY_PATH"
            | "DYLD_LIBRARY_PATH"
            | "TMPDIR"
            | "TEMP"
            | "TMP"
            | "TERM"
            | "NO_COLOR"
            | "CLICOLOR"
            | "CLICOLOR_FORCE"
            | "PWD"
            | "USER"
            | "LOGNAME"
            | "LANG"
            | "LC_ALL"
            | "LC_CTYPE"
            | "LEAP_TOOLCHAIN"
            | "LEAP_BUILD_CACHE"
            | "LEAP_FRONTEND_OPTIONS_OUT"
            | "LEAP_BUILD_LANES"
            | "LEAP_LEAN_PATH"
            | "RESERVOIR_API_URL"
            | "RESERVOIR_API_BASE_URL"
    )
}

fn pkg_config_search_dirs() -> Vec<PathBuf> {
    let mut dirs = Vec::new();
    if let Some(root) = crate::cli::exe_root() {
        let p = root.join("programs/package-configs");
        if p.is_dir() {
            dirs.push(p);
        }
    }
    if let Some(tc) = std::env::var_os("LEAP_TOOLCHAIN") {
        let p = PathBuf::from(tc).join("package-configs");
        if p.is_dir() && !dirs.contains(&p) {
            dirs.push(p);
        }
    }
    let user = crate::elab::lean_meta::cache_dir().join("package-configs");
    if user.is_dir() && !dirs.contains(&user) {
        dirs.push(user);
    }
    dirs
}

fn write_pkg_config_entry(dir: &Path, key: &str, entry: &LeanPkgCacheEntry) -> std::io::Result<()> {
    let bytes = serde_json::to_vec(entry).map_err(std::io::Error::other)?;
    let path = dir.join(format!("{key}.json"));
    crate::cli::write_atomic(&path, &bytes)
        .map_err(|e| std::io::Error::new(e.kind(), format!("{}: {e}", path.display())))
}

/// Write a pre-evaluated bundled `lakefile.lean` package config entry (with no extra env/file dependencies)
/// into `dir/<key>.json` during `bundle-programs`.
pub fn write_bundled_pkg_config(
    dir: &Path,
    toolchain_key: &str,
    source_bytes: &[u8],
    extracted: &ExtractedPkgConfig,
) -> std::io::Result<String> {
    let key = package_config_key(toolchain_key, source_bytes, &extracted.lake_opts);
    let entry = LeanPkgCacheEntry {
        version: PKG_CONFIG_CACHE_VERSION,
        pkg: extracted.pkg.clone(),
        extra_env: Vec::new(),
        extra_files: Vec::new(),
    };
    write_pkg_config_entry(dir, &key, &entry)?;
    Ok(key)
}

/// Persist extracted `lakefile.lean` package configs into `~/.cache/leap/package-configs` after a clean
/// `LakeOptions meta` run so future builds (including fresh `.lake/` or sibling workspaces) reuse them
/// without starting `LakeOptions`.
pub fn store_lean_pkg_configs(toolchain_key: &str, configs: &[ExtractedPkgConfig], obs: &Observed) {
    if toolchain_key.is_empty()
        || configs.is_empty()
        || obs.captured.incomplete
        || !obs.captured.changed_paths.is_empty()
    {
        return;
    }
    let mut extra_env: Vec<(String, Option<String>)> = Vec::new();
    for k in obs.env.iter().filter(|k| !is_standard_lake_env(k)) {
        let Some(v) = obs.captured.env.get(k) else { return };
        extra_env.push((k.clone(), v.clone()));
    }
    extra_env.sort_by(|a, b| a.0.cmp(&b.0));

    let all_pkg_dirs: Vec<PathBuf> = configs
        .iter()
        .map(|c| std::fs::canonicalize(&c.pkg_dir).unwrap_or_else(|_| PathBuf::from(&c.pkg_dir)))
        .collect();
    let cache_dir = crate::elab::lean_meta::cache_dir().join("package-configs");

    for (idx, cfg) in configs.iter().enumerate() {
        let pkg_dir = &all_pkg_dirs[idx];
        let rel_cfg = Path::new(&cfg.rel_config_file);
        let lakefile_path = join_relative(pkg_dir, rel_cfg);
        let raw_lakefile_path = {
            let p = join_relative(Path::new(&cfg.pkg_dir), rel_cfg);
            std::path::absolute(&p).unwrap_or(p)
        };
        let expected_hash = obs
            .captured
            .read
            .get(&lakefile_path)
            .or_else(|| obs.captured.read.get(&raw_lakefile_path))
            .and_then(|(_, c)| match c {
                lean_rt::prims::io::CapturedReadContent::Hash(h) => Some(h.as_str()),
                lean_rt::prims::io::CapturedReadContent::Kind(_) => None,
            });
        let Some(expected_hash) = expected_hash else { continue };
        let Ok(source_bytes) = std::fs::read(&lakefile_path) else { continue };
        // Verify on-disk bytes still match the exact lakefile hash that `LakeOptions` executed.
        if blake3::hash(&source_bytes).to_hex().as_str() != expected_hash {
            continue;
        }
        let Ok(source_str) = std::str::from_utf8(&source_bytes) else { continue };
        if !lakefile_imports_are_toolchain_only(source_str) {
            continue;
        }
        // Guard against configs that bake their absolute `pkgDir` into paths or args.
        let Ok(pkg_json) = serde_json::to_string(&cfg.pkg) else { continue };
        let pkg_dir_str = pkg_dir.to_string_lossy();
        if !pkg_dir_str.is_empty() && pkg_json.contains(pkg_dir_str.as_ref()) {
            continue;
        }
        // Skip caching if any non-git subprocess ran in `pkg_dir`, or if a git subprocess ran in the root package
        // (git deps run git queries during materialization, whereas root `lakefile.lean` spawning git may embed rev/branch).
        let suspicious_spawn = obs.spawned.iter().any(|sp| {
            let sp_cwd = std::fs::canonicalize(&sp.cwd).unwrap_or_else(|_| sp.cwd.clone());
            sp_cwd == *pkg_dir && (idx == 0 || sp.cmd != "git")
        });
        if suspicious_spawn {
            continue;
        }

        let mut extra_files: Vec<(String, Option<String>)> = Vec::new();
        let mut read_ok = true;
        let extra_paths: std::collections::BTreeSet<&Path> = obs
            .read
            .iter()
            .chain(obs.stat.iter())
            .chain(obs.lstat.iter())
            .map(PathBuf::as_path)
            .collect();
        for extra_path in extra_paths {
            let Ok(rel) = extra_path.strip_prefix(pkg_dir) else { continue };
            // Ignore files belonging to nested workspace packages (monorepo path deps).
            if all_pkg_dirs.iter().enumerate().any(|(j, other)| {
                j != idx && other.starts_with(pkg_dir) && extra_path.starts_with(other)
            }) {
                continue;
            }
            if rel.as_os_str().is_empty() || rel == rel_cfg || rel == Path::new("lake-manifest.json") {
                continue;
            }
            if let Some(first) = rel.components().next().and_then(|c| c.as_os_str().to_str())
                && matches!(first, ".lake" | ".git")
            {
                continue;
            }
            if rel.extension().and_then(|e| e.to_str()) == Some("lean") {
                continue;
            }
            let rel_str = rel.to_string_lossy().into_owned();
            // Check `lstat` independently before `read`: `lookup_lean_pkg_config` follows symlinks (`stat`/`read`),
            // so any non-directory `lstat` observation (whether absent, regular, or symlink) cannot be validated
            // faithfully through `extra_files` (e.g. replacing a regular file with a symlink to identical bytes).
            if obs.lstat.contains(extra_path) && obs.captured.lstat.get(extra_path).copied() != Some(2) {
                read_ok = false;
                break;
            }
            if obs.read.contains(extra_path) {
                match obs.captured.read.get(extra_path) {
                    Some((_, lean_rt::prims::io::CapturedReadContent::Hash(h))) => {
                        extra_files.push((rel_str, Some(h.clone())));
                    }
                    Some((_, lean_rt::prims::io::CapturedReadContent::Kind(0))) => {
                        extra_files.push((rel_str, None));
                    }
                    Some((_, lean_rt::prims::io::CapturedReadContent::Kind(2))) => {
                        // Directory open; skip as before.
                    }
                    _ => {
                        read_ok = false;
                        break;
                    }
                }
            } else if obs.stat.contains(extra_path) {
                // Path was only checked via `stat` (following symlinks, e.g. `pathExists` on an absent optional file).
                match obs.captured.stat.get(extra_path).copied() {
                    Some(0) => extra_files.push((rel_str, None)),
                    Some(2) => {} // Directory stat (e.g. srcDir); skip.
                    _ => {
                        // Existing non-directory extra file statted without reading cannot be content-verified.
                        read_ok = false;
                        break;
                    }
                }
            }
        }
        if !read_ok {
            continue;
        }
        extra_files.sort_by(|a, b| a.0.cmp(&b.0));
        extra_files.dedup();

        let key = package_config_key(toolchain_key, &source_bytes, &cfg.lake_opts);
        let entry = LeanPkgCacheEntry {
            version: PKG_CONFIG_CACHE_VERSION,
            pkg: cfg.pkg.clone(),
            extra_env: extra_env.clone(),
            extra_files,
        };
        let _ = write_pkg_config_entry(&cache_dir, &key, &entry);
    }
}

fn read_observed_bytes(obs: &mut super::plan_cache::ObservedRecorder, path: &Path) -> Option<Vec<u8>> {
    obs.read_bytes(path)
}

fn lookup_lean_pkg_config(
    obs: &mut super::plan_cache::ObservedRecorder,
    toolchain_key: &str,
    pkg_dir: PathBuf,
    source_bytes: &[u8],
    lake_opts: &[(LeanName, String)],
    ws_idx: u64,
    assigned_name: Option<LeanName>,
) -> Option<ParsedPkgCfg> {
    if toolchain_key.is_empty() {
        return None;
    }
    let source_str = std::str::from_utf8(source_bytes).ok()?;
    if !lakefile_imports_are_toolchain_only(source_str) {
        return None;
    }
    let opts_pairs: Vec<(String, String)> = lake_opts
        .iter()
        .map(|(k, v)| (k.to_string_escaped(), v.clone()))
        .collect();
    let key = package_config_key(toolchain_key, source_bytes, &opts_pairs);
    let file_name = format!("{key}.json");
    for dir in pkg_config_search_dirs() {
        let candidate = dir.join(&file_name);
        let Ok(bytes) = std::fs::read(&candidate) else { continue };
        let Ok(entry) = serde_json::from_slice::<LeanPkgCacheEntry>(&bytes) else { continue };
        if entry.version != PKG_CONFIG_CACHE_VERSION {
            continue;
        }
        let env_ok = entry.extra_env.iter().all(|(k, expected)| get_env(obs, k) == *expected);
        if !env_ok {
            return None;
        }
        for (rel, expected_hash) in &entry.extra_files {
            let full = pkg_dir.join(rel);
            match expected_hash {
                Some(h) => {
                    let Some(file_bytes) = read_observed_bytes(obs, &full) else { return None };
                    if blake3::hash(&file_bytes).to_hex().as_str() != h.as_str() {
                        return None;
                    }
                }
                None => {
                    if path_exists_observed(obs, &full) {
                        return None;
                    }
                }
            }
        }
        return cached_pkg_to_parsed(&entry.pkg, pkg_dir, ws_idx, assigned_name);
    }
    None
}

enum ConfigFile {
    Toml(PathBuf),
    Lean(PathBuf),
}

/// Resolve a package's config file (`Lake/Load/Package.lean:resolveConfigFile`), preserving Lake's
/// `.lean` over `.toml` precedence when `rel_config` has no extension.
fn resolve_config_file(obs: &mut super::plan_cache::ObservedRecorder, pkg_dir: &Path, rel_config: &str) -> Option<ConfigFile> {
    let rel = Path::new(rel_config);
    if let Some(ext) = rel.extension().and_then(|e| e.to_str()) {
        let full = join_relative(pkg_dir, rel);
        let canon = canonicalize_observed(obs, &full)?;
        return match ext {
            "toml" => Some(ConfigFile::Toml(canon)),
            "lean" => Some(ConfigFile::Lean(canon)),
            _ => None,
        };
    }
    let lean_path = join_relative(pkg_dir, Path::new(&format!("{rel_config}.lean")));
    if let Some(canon) = canonicalize_observed(obs, &lean_path) {
        return Some(ConfigFile::Lean(canon));
    }
    let toml_path = join_relative(pkg_dir, Path::new(&format!("{rel_config}.toml")));
    canonicalize_observed(obs, &toml_path).map(ConfigFile::Toml)
}

/// Whether a dependency `lakefile.lean` avoids workspace/root-sensitive APIs that behave
/// differently when loaded as a standalone 1-package root workspace.
fn lean_lakefile_standalone_safe(text: &str) -> bool {
    const WORKSPACE_TOKENS: &[&str] = &[
        "getRootPackage",
        "getWorkspace",
        "findPackage",
        "Workspace",
        "isRoot",
        "wsIdx",
        "relDir",
        "relManifestFile",
        "manifestFile",
        ".scope",
        ".remoteUrl",
    ];
    !WORKSPACE_TOKENS.iter().any(|tok| text.contains(tok))
}

fn load_pkg_config(
    obs: &mut super::plan_cache::ObservedRecorder,
    toolchain_key: &str,
    pkg_dir: PathBuf,
    rel_config: &str,
    lake_opts: &[(LeanName, String)],
    ws_idx: u64,
    assigned_name: Option<LeanName>,
) -> Option<ParsedPkgCfg> {
    let (path, mut parsed) = match resolve_config_file(obs, &pkg_dir, rel_config)? {
        ConfigFile::Toml(path) => {
            let text = read_observed_file(obs, &path)?;
            let parsed = parse_pkg_toml(&text, pkg_dir.clone(), ws_idx, assigned_name)?;
            (path, parsed)
        }
        ConfigFile::Lean(path) => {
            let bytes = read_observed_bytes(obs, &path)?;
            let mut parsed = lookup_lean_pkg_config(obs, toolchain_key, pkg_dir.clone(), &bytes, lake_opts, ws_idx, assigned_name)?;
            if ws_idx > 0 {
                let text = std::str::from_utf8(&bytes).unwrap_or("");
                parsed.standalone_safe = lean_lakefile_standalone_safe(text);
            }
            (path, parsed)
        }
    };
    parsed.rel_config_file = path
        .strip_prefix(&pkg_dir)
        .unwrap_or(path.as_path())
        .to_string_lossy()
        .into_owned();
    let mut opts: Vec<(String, String)> = lake_opts
        .iter()
        .map(|(k, v)| (k.to_string_escaped(), v.clone()))
        .collect();
    opts.sort_by(|a, b| a.0.cmp(&b.0));
    parsed.lake_opts = opts;
    Some(parsed)
}

/// Compute `pkgUrlMap` from `LAKE_PKG_URL_MAP` matching `Lake.Env.computePkgUrlMap`.
fn compute_pkg_url_map(obs: &mut super::plan_cache::ObservedRecorder) -> Option<(FxHashMap<LeanName, String>, String)> {
    let Some(raw) = get_env(obs, "LAKE_PKG_URL_MAP") else {
        return Some((FxHashMap::default(), String::from("{}")));
    };
    let val: serde_json::Value = serde_json::from_str(&raw).ok()?;
    let obj = val.as_object()?;
    let mut map = FxHashMap::default();
    let mut entries: Vec<(LeanName, String)> = Vec::with_capacity(obj.len());
    for (k, v) in obj {
        let name = LeanName::parse(k)?;
        let url = v.as_str()?.to_owned();
        map.insert(name.clone(), url.clone());
        entries.push((name, url));
    }
    entries.sort_by(|(a, _), (b, _)| a.quick_cmp(b));
    let mut out = serde_json::Map::new();
    for (k, v) in entries {
        out.insert(k.to_string_escaped(), serde_json::Value::String(v));
    }
    let compressed = serde_json::to_string(&serde_json::Value::Object(out)).ok()?;
    Some((map, compressed))
}

fn run_git_query(obs: &mut super::plan_cache::ObservedRecorder, repo: &Path, args: &[&str]) -> Option<(i32, String)> {
    let out = Command::new("git")
        .args(args)
        .current_dir(repo)
        .stdin(Stdio::null())
        .stderr(Stdio::null())
        .output()
        .ok()?;
    let code = out.status.code()?;
    obs.record_spawn(
        Spawn {
            cmd: String::from("git"),
            args: args.iter().map(|s| (*s).to_owned()).collect(),
            cwd: repo.to_path_buf(),
            env: Vec::new(),
            inherit_env: true,
            capture_stdout: true,
        },
        Some(code),
        &out.stdout,
    );
    Some((code, String::from_utf8_lossy(&out.stdout).trim().to_owned()))
}

fn is_full_sha1(s: &str) -> bool {
    s.len() == 40 && s.bytes().all(|b| b.is_ascii_hexdigit())
}

/// Fast-verify an already-materialized git dependency without spawning git subprocesses when
/// `.git/HEAD` is detached at `rev` and `.git/config` has `origin` at `url`; otherwise fall back
/// to read-only git queries (or return `Fallback` if checkout/fetch/warning is needed).
fn verify_git_dep(obs: &mut super::plan_cache::ObservedRecorder, repo_dir: &Path, url: &str, rev: &str) -> bool {
    let git_dir = repo_dir.join(".git");
    if !path_exists_observed(obs, &git_dir) {
        return false;
    }
    // Resolve local path URLs identically to `materializeGitRepo.resolveUrl`.
    let resolved_url = if path_exists_observed(obs, Path::new(url)) {
        match canonicalize_observed(obs, Path::new(url)) {
            Some(p) => p.to_string_lossy().into_owned(),
            None => return false,
        }
    } else {
        url.to_owned()
    };

    // Fast path: regular `.git` directory with detached HEAD == `rev` and matching `[remote "origin"] url`.
    let head_path = git_dir.join("HEAD");
    let config_path = git_dir.join("config");
    if is_full_sha1(rev)
        && let Some(head_text) = read_observed_file(obs, &head_path)
        && head_text.trim() == rev
        && let Some(cfg_text) = read_observed_file(obs, &config_path)
        && git_config_origin_url(&cfg_text).as_deref() == Some(resolved_url.as_str())
    {
        return true;
    }

    // Slower read-only query path (handles symbolic refs, git worktree `.git` files, etc.).
    let Some((0, old_url)) = run_git_query(obs, repo_dir, &["remote", "get-url", "origin"]) else {
        return false;
    };
    if old_url != resolved_url {
        return false;
    }
    let Some((0, head_rev)) = run_git_query(obs, repo_dir, &["rev-parse", "--verify", "--end-of-options", "HEAD"]) else {
        return false;
    };
    head_rev == rev
}

fn git_config_origin_url(cfg: &str) -> Option<String> {
    let mut in_origin = false;
    let mut found = None;
    for raw_line in cfg.lines() {
        let line = raw_line.trim();
        if line.is_empty() || line.starts_with('#') || line.starts_with(';') {
            continue;
        }
        if line.starts_with('[') && line.ends_with(']') {
            in_origin = line == "[remote \"origin\"]";
            continue;
        }
        if in_origin
            && let Some((k, v)) = line.split_once('=')
            && k.trim().eq_ignore_ascii_case("url")
        {
            found = Some(v.trim().to_owned());
        }
    }
    found
}

/// Check `validateManifest` (`Lake/Load/Resolve.lean:566-581`): if any root `require` disagrees with
/// the manifest entry (which causes Lake to emit a warning), return `false` to fall back to Lake.
fn manifest_matches_root_deps(
    entries: &FxHashMap<LeanName, ManifestEntry>,
    deps: &[ParsedDep],
) -> bool {
    for dep in deps {
        let Some(ref src) = dep.src else { continue };
        let Some(entry) = entries.get(&dep.name) else { continue };
        match (src, &entry.src) {
            (
                DepSrc::Git { url, rev, .. },
                ManifestEntrySrc::Git { url: m_url, input_rev: m_rev, .. },
            ) => {
                if url != m_url || rev != m_rev {
                    return false;
                }
            }
            (DepSrc::Path { .. }, ManifestEntrySrc::Path { .. }) => {}
            _ => return false,
        }
    }
    true
}

/// Compute `ws.augmentedEnvVars` matching `Lake/Config/Workspace.lean:417-431` and `Lake/Config/Env.lean`.
fn build_augmented_env(
    obs: &mut super::plan_cache::ObservedRecorder,
    pkgs: &[ParsedPkgCfg],
    prefix: &Path,
    githash: &str,
    pkg_url_map_json: String,
) -> Option<Vec<(String, Option<String>)>> {
    let root = pkgs.first()?;
    // `findElanInstall?`
    let elan: Option<(String, PathBuf)> = if let Some(home) = get_env(obs, "ELAN_HOME") {
        let elan_bin = get_env(obs, "ELAN").unwrap_or_else(|| String::from("elan"));
        if elan_bin.trim().is_empty() {
            None
        } else {
            Some((elan_bin, PathBuf::from(home)))
        }
    } else {
        None
    };

    // `Lean.version.getIsRelease` is false in lean-rt, so `Lean.toolchain` defaults to `""`.
    let toolchain = get_env(obs, "ELAN_TOOLCHAIN").unwrap_or_default();
    let user_home = get_env(obs, "HOME").map(PathBuf::from);
    let xdg_cache = get_env(obs, "XDG_CACHE_HOME").map(PathBuf::from);
    let lake_cache_env = get_env(obs, "LAKE_CACHE_DIR");
    let no_cache = get_env(obs, "LAKE_NO_CACHE")
        .as_deref()
        .and_then(env_to_bool)
        .unwrap_or(false);
    let env_enable_artifact_cache = get_env(obs, "LAKE_ARTIFACT_CACHE")
        .as_deref()
        .and_then(env_to_bool);
    let env_restore_all_artifacts = get_env(obs, "LAKE_RESTORE_ARTIFACTS")
        .as_deref()
        .and_then(env_to_bool);
    let lake_config = get_env(obs, "LAKE_CONFIG")
        .or_else(|| user_home.as_ref().map(|h| h.join(".lake/config.toml").to_string_lossy().into_owned()));
    let cache_key = get_env(obs, "LAKE_CACHE_KEY").map(|s| s.trim().to_owned());
    let cache_artifact_ep = get_env(obs, "LAKE_CACHE_ARTIFACT_ENDPOINT").map(strip_trailing_slash);
    let cache_rev_ep = get_env(obs, "LAKE_CACHE_REVISION_ENDPOINT").map(strip_trailing_slash);
    let cache_service = get_env(obs, "LAKE_CACHE_SERVICE").map(|s| s.trim().to_owned());

    // `LeanInstall.get sysroot (collocated := true)`
    let lean_ar = if let Some(ar) = get_env(obs, "LEAN_AR") {
        ar
    } else {
        let bundled_ar = prefix.join("bin/llvm-ar");
        if path_exists_observed(obs, &bundled_ar) {
            bundled_ar.to_string_lossy().into_owned()
        } else if let Some(ar) = get_env(obs, "AR") {
            ar
        } else {
            String::from("ar")
        }
    };
    let lean_cc: Option<String> = if let Some(cc) = get_env(obs, "LEAN_CC") {
        Some(cc)
    } else {
        let bundled_cc = prefix.join("bin/clang");
        if path_exists_observed(obs, &bundled_cc) {
            None
        } else if let Some(cc) = get_env(obs, "CC") {
            Some(cc)
        } else {
            Some(String::from("cc"))
        }
    };

    // `computeLakeCache` (`Lake/Config/Workspace.lean:31-35` & `Env.lean:192-204`)
    let system_cache = xdg_cache
        .or_else(|| user_home.as_ref().map(|h| h.join(".cache")))
        .map(|d| d.join("lake"));
    let (lake_cache, lake_system_cache) = match lake_cache_env {
        Some(dir) if dir.is_empty() => (None, None),
        Some(dir) => {
            let p = PathBuf::from(dir);
            (Some(p.clone()), Some(p))
        }
        None => {
            if let Some((_, ref elan_home)) = elan
                && !toolchain.is_empty()
            {
                let tc_cache = elan_home
                    .join("toolchains")
                    .join(toolchain_to_dir(&toolchain))
                    .join("lake/cache");
                (Some(tc_cache), system_cache)
            } else {
                (system_cache.clone(), system_cache)
            }
        }
    };
    let ws_lake_cache = if root.bootstrap {
        lake_system_cache.unwrap_or_else(|| root.dir.join(".lake/cache"))
    } else {
        lake_cache.unwrap_or_else(|| root.dir.join(".lake/cache"))
    };

    let enable_artifact_cache = env_enable_artifact_cache.or(root.enable_artifact_cache);
    let restore_all_artifacts = env_restore_all_artifacts.or(root.restore_all_artifacts);

    let parse_search_path = |obs: &mut super::plan_cache::ObservedRecorder, var: &str| -> Vec<String> {
        match get_env(obs, var) {
            Some(val) if !val.is_empty() => val.split(':').map(str::to_owned).collect(),
            _ => Vec::new(),
        }
    };
    let init_lean_path = parse_search_path(obs, "LEAN_PATH");
    let init_lean_src_path = parse_search_path(obs, "LEAN_SRC_PATH");
    let shared_lib_var = if cfg!(target_os = "macos") { "DYLD_LIBRARY_PATH" } else { "LD_LIBRARY_PATH" };
    let init_shared_lib_path = parse_search_path(obs, shared_lib_var);
    let init_path = parse_search_path(obs, "PATH");

    // `ws.augmentedLeanPath`: `packages.foldl (pkg.leanLibDir :: dirs) [] ++ [prefix/lib/lean] ++ init_lean_path`
    let mut lean_path: Vec<String> = pkgs
        .iter()
        .rev()
        .map(|p| p.full_lean_lib_dir().to_string_lossy().into_owned())
        .collect();
    lean_path.push(prefix.join("lib/lean").to_string_lossy().into_owned());
    lean_path.extend(init_lean_path);

    // `ws.augmentedLeanSrcPath`: `packages.foldl (pkg.libs.foldr (pkg.srcDir / lib.srcDir :: dirs)) ++ [prefix/src/lean/lake] ++ init_lean_src_path`
    let mut lean_src_path: Vec<String> = Vec::new();
    for p in pkgs.iter().rev() {
        let pkg_src = p.full_src_dir();
        for lib in &p.libs {
            lean_src_path.push(join_relative(&pkg_src, Path::new(&lib.src_dir)).to_string_lossy().into_owned());
        }
    }
    lean_src_path.push(prefix.join("src/lean/lake").to_string_lossy().into_owned());
    lean_src_path.extend(init_lean_src_path);

    // `ws.augmentedPath`: `packages.foldl (pkg.binDir :: dirs) [] ++ [prefix/bin] ++ init_path`
    let mut path_dirs: Vec<String> = pkgs
        .iter()
        .rev()
        .map(|p| p.full_bin_dir().to_string_lossy().into_owned())
        .collect();
    path_dirs.push(prefix.join("bin").to_string_lossy().into_owned());
    path_dirs.extend(init_path);

    // `ws.augmentedSharedLibPath`: `[prefix/lib/lean, prefix/lib] ++ packages.map(sharedLibDir) ++ init_shared_lib_path`
    let mut shared_lib_path: Vec<String> = vec![
        prefix.join("lib/lean").to_string_lossy().into_owned(),
        prefix.join("lib").to_string_lossy().into_owned(),
    ];
    for p in pkgs {
        shared_lib_path.push(p.full_shared_lib_dir().to_string_lossy().into_owned());
    }
    shared_lib_path.extend(init_shared_lib_path);

    let vars = vec![
        (String::from("ELAN"), elan.as_ref().map(|(e, _)| e.clone())),
        (String::from("ELAN_HOME"), elan.as_ref().map(|(_, h)| h.to_string_lossy().into_owned())),
        (String::from("ELAN_TOOLCHAIN"), if toolchain.is_empty() { None } else { Some(toolchain) }),
        (String::from("LAKE"), Some(prefix.join("bin/lake").to_string_lossy().into_owned())),
        (String::from("LAKE_HOME"), Some(prefix.to_string_lossy().into_owned())),
        (String::from("LAKE_CONFIG"), Some(lake_config.unwrap_or_default())),
        (String::from("LAKE_PKG_URL_MAP"), Some(pkg_url_map_json)),
        (String::from("LAKE_NO_CACHE"), Some(if no_cache { "true" } else { "false" }.to_owned())),
        (String::from("LAKE_CACHE_KEY"), cache_key),
        (String::from("LAKE_CACHE_ARTIFACT_ENDPOINT"), cache_artifact_ep),
        (String::from("LAKE_CACHE_REVISION_ENDPOINT"), cache_rev_ep),
        (String::from("LAKE_CACHE_SERVICE"), cache_service),
        (String::from("LEAN"), Some(prefix.join("bin/lean").to_string_lossy().into_owned())),
        (String::from("LEAN_SYSROOT"), Some(prefix.to_string_lossy().into_owned())),
        (String::from("LEAN_AR"), Some(lean_ar)),
        (String::from("LEAN_CC"), lean_cc),
        (String::from("LAKE_CACHE_DIR"), Some(ws_lake_cache.to_string_lossy().into_owned())),
        (
            String::from("LAKE_ARTIFACT_CACHE"),
            Some(enable_artifact_cache.map_or_else(String::new, |b| b.to_string())),
        ),
        (
            String::from("LAKE_RESTORE_ARTIFACTS"),
            Some(restore_all_artifacts.map_or_else(String::new, |b| b.to_string())),
        ),
        (String::from("LEAN_PATH"), Some(lean_path.join(":"))),
        (String::from("LEAN_SRC_PATH"), Some(lean_src_path.join(":"))),
        (
            String::from("LEAN_GITHASH"),
            if root.bootstrap { None } else { Some(githash.to_owned()) },
        ),
        (String::from("PATH"), Some(path_dirs.join(":"))),
        (String::from(shared_lib_var), Some(shared_lib_path.join(":"))),
    ];
    Some(vars)
}

/// Resolve a workspace in pure Rust into a [`WorkspaceCatalog`] + [`Observed`], reading `lakefile.toml`
/// packages directly and `lakefile.lean` packages from the content-keyed package-config cache.
pub fn resolve_workspace(
    ws_dir: &Path,
    prefix: &Path,
    githash: &str,
    toolchain_key: &str,
    frontend_options: Option<&FxHashSet<String>>,
    given: &[(&str, String)],
) -> NativeTomlResult {
    let mut obs = super::plan_cache::ObservedRecorder::new();
    if get_env(&mut obs, "LAKE_OVERRIDE_LEAN")
        .as_deref()
        .and_then(env_to_bool)
        .unwrap_or(false)
    {
        return NativeTomlResult::Fallback;
    }
    let Some((pkg_url_map, pkg_url_map_json)) = compute_pkg_url_map(&mut obs) else {
        return NativeTomlResult::Fallback;
    };

    // 1. Root package (`lakefile.toml` directly or `lakefile.lean` from content-keyed cache).
    let Some(root_pkg) = load_pkg_config(&mut obs, toolchain_key, ws_dir.to_path_buf(), "lakefile", &[], 0, None) else {
        return NativeTomlResult::Fallback;
    };

    // 2. Load `lake-manifest.json` and `.lake/package-overrides.json`.
    let manifest_path = ws_dir.join("lake-manifest.json");
    let manifest = if path_exists_observed(&mut obs, &manifest_path) {
        let Some(text) = read_observed_file(&mut obs, &manifest_path) else {
            return NativeTomlResult::Fallback;
        };
        let Some(m) = parse_manifest(&text) else {
            return NativeTomlResult::Fallback;
        };
        Some(m)
    } else {
        None
    };

    let overrides_path = ws_dir.join(".lake/package-overrides.json");
    let overrides: Vec<ManifestEntry> = if path_exists_observed(&mut obs, &overrides_path) {
        let Some(text) = read_observed_file(&mut obs, &overrides_path) else {
            return NativeTomlResult::Fallback;
        };
        // `Manifest.tryLoadEntries` reads a manifest or JSON array of `PackageEntry`.
        let parsed = parse_manifest(&text).map(|m| m.packages).or_else(|| {
            let arr: Vec<serde_json::Value> = serde_json::from_str(&text).ok()?;
            arr.iter().map(parse_manifest_entry_v7).collect()
        });
        let Some(entries) = parsed else {
            return NativeTomlResult::Fallback;
        };
        entries
    } else {
        Vec::new()
    };

    let mut pkg_entries: FxHashMap<LeanName, ManifestEntry> = FxHashMap::default();
    let rel_pkgs_dir = if let Some(ref m) = manifest {
        if !m.packages.is_empty() && m.packages_dir.as_deref() != Some(root_pkg.packages_dir.as_str()) {
            // Lake emits a warning when `packagesDir` changed; fall back so the warning is preserved.
            return NativeTomlResult::Fallback;
        }
        for e in &m.packages {
            pkg_entries.insert(e.name.clone(), e.clone());
        }
        if !manifest_matches_root_deps(&pkg_entries, &root_pkg.deps) {
            return NativeTomlResult::Fallback;
        }
        m.packages_dir.clone().unwrap_or_else(|| root_pkg.packages_dir.clone())
    } else {
        if !root_pkg.deps.is_empty() {
            // Missing manifest with dependencies: Lake runs `updateAndMaterialize`.
            return NativeTomlResult::Fallback;
        }
        root_pkg.packages_dir.clone()
    };
    for e in overrides {
        pkg_entries.insert(e.name.clone(), e);
    }

    // 3. BFS dependency resolution matching `Workspace.resolveDepsCore` (`foldrM` on `depConfigs`).
    let mut pkgs: Vec<ParsedPkgCfg> = vec![root_pkg];
    let mut queue_idx = 0;
    while queue_idx < pkgs.len() {
        let parent_base = pkgs[queue_idx].base_name.clone();
        let dep_configs = pkgs[queue_idx].deps.clone();
        for dep in dep_configs.iter().rev() {
            if pkgs.iter().any(|p| p.base_name == dep.name) {
                continue;
            }
            if dep.name == parent_base {
                return NativeTomlResult::Fallback;
            }
            let Some(entry) = pkg_entries.get(&dep.name) else {
                return NativeTomlResult::Fallback;
            };
            let rel_pkg_dir = match &entry.src {
                ManifestEntrySrc::Path { dir, copy } => {
                    if *copy {
                        let dst_rel = format!("{rel_pkgs_dir}/{}", entry.name.to_string_unescaped());
                        let dst = join_relative(ws_dir, Path::new(&dst_rel));
                        if !path_exists_observed(&mut obs, &dst) {
                            // Need to copy directory: let Lake handle materialization once.
                            return NativeTomlResult::Fallback;
                        }
                        dst_rel
                    } else {
                        dir.clone()
                    }
                }
                ManifestEntrySrc::Git { url, rev, sub_dir, .. } => {
                    let rel_git = format!("{rel_pkgs_dir}/{}", entry.name.to_string_unescaped());
                    let git_dir = join_relative(ws_dir, Path::new(&rel_git));
                    let eff_url = pkg_url_map.get(&entry.name).map(String::as_str).unwrap_or(url.as_str());
                    if !verify_git_dep(&mut obs, &git_dir, eff_url, rev) {
                        // Dependency not yet materialized or at a different rev/url: fall back to Lake.
                        return NativeTomlResult::Fallback;
                    }
                    match sub_dir {
                        Some(sub) => format!("{rel_git}/{sub}"),
                        None => rel_git,
                    }
                }
            };
            let joined_pkg_dir = join_relative(ws_dir, Path::new(&rel_pkg_dir));
            let Some(canon_pkg_dir) = canonicalize_observed(&mut obs, &joined_pkg_dir) else {
                return NativeTomlResult::Fallback;
            };
            let ws_idx = pkgs.len() as u64;
            let Some(dep_pkg) = load_pkg_config(
                &mut obs,
                toolchain_key,
                canon_pkg_dir,
                &entry.config_file,
                &dep.opts,
                ws_idx,
                Some(dep.name.clone()),
            ) else {
                return NativeTomlResult::Fallback;
            };
            pkgs.push(dep_pkg);
        }
        queue_idx += 1;
    }

    // 4. Build `WorkspaceCatalog` in exact `LakeOptions.workspaceMeta` order and format.
    let mut packages_meta: Vec<PkgMeta> = Vec::with_capacity(pkgs.len());
    let mut libs_meta: Vec<LibMeta> = Vec::new();
    let mut exes_meta: Vec<ExeMeta> = Vec::new();
    let root_bootstrap = pkgs[0].bootstrap;
    let root_enable_artifact_cache = pkgs[0].enable_artifact_cache;
    let root_restore_all_artifacts = pkgs[0].restore_all_artifacts;

    for pkg in &pkgs {
        let pkg_id = pkg.id();
        let pkg_base_name = pkg.base_name.to_string_escaped();
        let pkg_key_name = pkg.key_name.to_string_escaped();
        let pkg_pretty_name = pkg.pretty_name.clone();
        let pkg_dir_str = pkg.dir.to_string_lossy().into_owned();
        let pkg_src_dir = pkg.full_src_dir();

        let root_cache_settings_match = !root_bootstrap
            && pkg.enable_artifact_cache == root_enable_artifact_cache
            && pkg.restore_all_artifacts == root_restore_all_artifacts;
        let standalone = (pkg.deps.is_empty()
            && pkg.orig_name == pkg.base_name
            && !pkg.bootstrap
            && root_cache_settings_match
            && pkg.standalone_safe)
            .then(|| {
            crate::build::plan::StandaloneNativePkg {
                dir: pkg.dir.clone(),
                rel_config_file: pkg.rel_config_file.clone(),
                lake_opts: pkg.lake_opts.clone(),
            }
        });
        packages_meta.push(PkgMeta {
            base_name: pkg_base_name.clone(),
            key_name: pkg_key_name.clone(),
            default_targets: pkg.default_targets.iter().map(LeanName::to_string_escaped).collect(),
            custom_targets: pkg.custom_targets.clone(),
            standalone,
        });

        for lib in pkg.libs.iter().rev() {
            let eff_bt = pkg.lean.build_type.min(lib.lean.build_type);
            let mut lean_opts = LeanOptionsMap::default();
            lean_opts.add_build_type(eff_bt);
            lean_opts.extend_from(&pkg.lean.lean_options);
            lean_opts.extend_from(&lib.lean.lean_options);
            let Some(settings) = lean_opts.to_raw_json(frontend_options) else {
                return NativeTomlResult::Fallback;
            };

            let mut srv_opts = LeanOptionsMap::default();
            srv_opts.add_build_type(eff_bt);
            srv_opts.extend_from(&pkg.lean.lean_options);
            srv_opts.extend_from(&pkg.lean.more_server_options);
            srv_opts.extend_from(&lib.lean.lean_options);
            srv_opts.extend_from(&lib.lean.more_server_options);
            let Some(server_options) = srv_opts.to_raw_json(frontend_options) else {
                return NativeTomlResult::Fallback;
            };

            let mut lean_args = pkg.lean.more_lean_args.clone();
            lean_args.extend(lib.lean.more_lean_args.iter().cloned());
            let mut weak_lean_args = pkg.lean.weak_lean_args.clone();
            weak_lean_args.extend(lib.lean.weak_lean_args.iter().cloned());

            let has_natives = lib.has_extra_deps
                || pkg.has_extra_dep_targets
                || pkg.has_extern_libs
                || pkg.lean.has_link_objs_or_libs
                || lib.lean.has_link_objs_or_libs;

            libs_meta.push(LibMeta {
                pkg_id: pkg_id.clone(),
                pkg_base_name: pkg_base_name.clone(),
                pkg_key_name: pkg_key_name.clone(),
                pkg_pretty_name: pkg_pretty_name.clone(),
                pkg_dir: pkg_dir_str.clone(),
                name: lib.name.to_string_escaped(),
                src_dir: join_relative(&pkg_src_dir, Path::new(&lib.src_dir)),
                roots: lib.roots.iter().map(LeanName::to_string_escaped).collect(),
                globs: lib.globs.clone(),
                settings,
                lean_args,
                weak_lean_args,
                server_options: Some(server_options),
                precompile: pkg.precompile_modules || lib.precompile_modules,
                allow_non_modules: lib.lean.allow_non_modules || pkg.lean.allow_non_modules,
                requires_module_system: lib.lean.requires_module_system || pkg.lean.requires_module_system,
                has_natives,
                elab_only_default: lib.elab_only_default,
            });
        }

        for exe in pkg.exes.iter().rev() {
            let eff_bt = pkg.lean.build_type.min(exe.lean.build_type);
            let mut lean_opts = LeanOptionsMap::default();
            lean_opts.add_build_type(eff_bt);
            lean_opts.extend_from(&pkg.lean.lean_options);
            lean_opts.extend_from(&exe.lean.lean_options);
            let Some(settings) = lean_opts.to_raw_json(frontend_options) else {
                return NativeTomlResult::Fallback;
            };

            let mut srv_opts = LeanOptionsMap::default();
            srv_opts.add_build_type(eff_bt);
            srv_opts.extend_from(&pkg.lean.lean_options);
            srv_opts.extend_from(&pkg.lean.more_server_options);
            srv_opts.extend_from(&exe.lean.lean_options);
            srv_opts.extend_from(&exe.lean.more_server_options);
            let Some(server_options) = srv_opts.to_raw_json(frontend_options) else {
                return NativeTomlResult::Fallback;
            };

            let mut lean_args = pkg.lean.more_lean_args.clone();
            lean_args.extend(exe.lean.more_lean_args.iter().cloned());
            let mut weak_lean_args = pkg.lean.weak_lean_args.clone();
            weak_lean_args.extend(exe.lean.weak_lean_args.iter().cloned());

            let has_natives = exe.has_extra_deps
                || pkg.has_extra_dep_targets
                || pkg.has_extern_libs
                || pkg.lean.has_link_objs_or_libs
                || exe.lean.has_link_objs_or_libs;

            let exe_src_dir = join_relative(&pkg_src_dir, Path::new(&exe.src_dir));
            let root_src_stem = exe.root.mod_to_file_path(&exe_src_dir, "");
            let root_lean_file = exe.root.mod_to_file_path(&exe_src_dir, "lean");
            let root_rel_file = rel_path_from(&pkg.dir, &root_lean_file);
            let exe_file = join_relative(&pkg.full_bin_dir(), Path::new(&exe.exe_name));

            let root_seed = SeedModuleMeta {
                name: exe.root.to_string_escaped(),
                file: root_lean_file,
                rel_file: root_rel_file,
                pkg_id: pkg_id.clone(),
                pkg_base_name: pkg_base_name.clone(),
                pkg_key_name: pkg_key_name.clone(),
                pkg_pretty_name: pkg_pretty_name.clone(),
                lib_name: exe.name.to_string_escaped(),
                settings,
                lean_args,
                weak_lean_args,
                server_options: Some(server_options),
                precompile: pkg.precompile_modules,
                allow_non_modules: exe.lean.allow_non_modules || pkg.lean.allow_non_modules,
                requires_module_system: exe.lean.requires_module_system || pkg.lean.requires_module_system,
                has_natives,
            };

            exes_meta.push(ExeMeta {
                pkg_base_name: pkg_base_name.clone(),
                pkg_key_name: pkg_key_name.clone(),
                name: exe.name.to_string_escaped(),
                file: exe_file,
                root_src_stem,
                root: root_seed,
            });
        }
    }

    let root = &pkgs[0];
    let mut root_lean_opts = LeanOptionsMap::default();
    root_lean_opts.extend_from(&root.lean.lean_options);
    let Some(root_lean_options) = root_lean_opts.to_raw_json(frontend_options) else {
        return NativeTomlResult::Fallback;
    };
    let mut root_srv_opts = LeanOptionsMap::default();
    root_srv_opts.extend_from(&root.lean.lean_options);
    root_srv_opts.extend_from(&root.lean.more_server_options);
    let Some(root_server_options) = root_srv_opts.to_raw_json(frontend_options) else {
        return NativeTomlResult::Fallback;
    };

    let Some(env) = build_augmented_env(&mut obs, &pkgs, prefix, githash, pkg_url_map_json) else {
        return NativeTomlResult::Fallback;
    };

    let catalog = WorkspaceCatalog {
        root: root.id(),
        root_base_name: root.base_name.to_string_escaped(),
        libs: libs_meta,
        exes: exes_meta,
        packages: packages_meta,
        env,
        root_lean_options: Some(root_lean_options),
        root_lean_args: root.lean.more_lean_args.clone(),
        more_global_server_args: root.more_global_server_args.clone(),
        root_server_options: Some(root_server_options),
    };

    let (observed, snapshot) = obs.into_parts(given);
    NativeTomlResult::Resolved { catalog, observed, snapshot, mutated: false }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn concurrent_pkg_config_writers() {
        let dir = std::env::temp_dir().join(format!("leap-pkgcfg-race-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        let entry = LeanPkgCacheEntry {
            version: PKG_CONFIG_CACHE_VERSION,
            pkg: CachedPkgConfig {
                orig_name: String::from("racepkg"),
                bootstrap: false,
                src_dir: String::from("."),
                build_dir: String::from(".lake/build"),
                lean_lib_dir: String::from("lib/lean"),
                native_lib_dir: String::from("lib"),
                bin_dir: String::from("bin"),
                packages_dir: String::from(".lake/packages"),
                precompile_modules: false,
                more_global_server_args: Vec::new(),
                has_extra_dep_targets: false,
                has_extern_libs: false,
                enable_artifact_cache: None,
                restore_all_artifacts: None,
                lean: CachedLeanCfg {
                    build_type: String::from("release"),
                    lean_options: Vec::new(),
                    more_server_options: Vec::new(),
                    more_lean_args: Vec::new(),
                    weak_lean_args: Vec::new(),
                    has_link_objs_or_libs: false,
                    allow_non_modules: false,
                    requires_module_system: false,
                },
                default_targets: vec![String::from("Race")],
                custom_targets: Vec::new(),
                libs: Vec::new(),
                exes: Vec::new(),
                deps: Vec::new(),
            },
            extra_env: Vec::new(),
            extra_files: Vec::new(),
        };
        let barrier = std::sync::Arc::new(std::sync::Barrier::new(8));
        let mut handles = Vec::new();
        for _ in 0..8 {
            let d = dir.clone();
            let e = entry.clone();
            let b = barrier.clone();
            handles.push(std::thread::spawn(move || {
                b.wait();
                for _ in 0..10 {
                    write_pkg_config_entry(&d, "samekey0123456789abcdef012345678", &e).unwrap();
                }
            }));
        }
        for h in handles {
            h.join().unwrap();
        }
        let final_path = dir.join("samekey0123456789abcdef012345678.json");
        let parsed: LeanPkgCacheEntry = serde_json::from_slice(&std::fs::read(&final_path).unwrap()).unwrap();
        assert_eq!(parsed.pkg.orig_name, "racepkg");
        let leftovers: Vec<_> = std::fs::read_dir(&dir)
            .unwrap()
            .filter_map(Result::ok)
            .filter(|e| e.path() != final_path)
            .collect();
        assert!(leftovers.is_empty(), "leftover tmp files: {leftovers:?}");
        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn package_config_key_and_import_guard() {
        assert!(lakefile_imports_are_toolchain_only("import Lake\nopen Lake DSL\npackage foo where\n"));
        assert!(lakefile_imports_are_toolchain_only("import Lake\nimport Lean.Data.Json\nimport Init.System.IO\nimport Std\n"));
        assert!(!lakefile_imports_are_toolchain_only("import Lake\nimport MyLocalHelper\n"));
        let k1 = package_config_key("tc1", b"package foo", &[("a".into(), "1".into()), ("b".into(), "2".into())]);
        let k2 = package_config_key("tc1", b"package foo", &[("b".into(), "2".into()), ("a".into(), "1".into())]);
        let k3 = package_config_key("tc2", b"package foo", &[("a".into(), "1".into()), ("b".into(), "2".into())]);
        let k4 = package_config_key("tc1", b"package bar", &[("a".into(), "1".into()), ("b".into(), "2".into())]);
        let k5 = package_config_key("tc1", b"package foo", &[]);
        assert_eq!(k1, k2);
        assert_ne!(k1, k3);
        assert_ne!(k1, k4);
        assert_ne!(k1, k5);
    }

    #[test]
    fn lean_name_escaping_and_ordering() {
        assert_eq!(LeanName::legal_or_simple("my-pkg").to_string_escaped(), "«my-pkg»");
        assert_eq!(LeanName::legal_or_simple("my-pkg").to_string_unescaped(), "my-pkg");
        assert_eq!(LeanName::legal_or_simple("my-pkg").push_num(0).to_string_escaped(), "«my-pkg».0");
        assert_eq!(LeanName::legal_or_simple("Foo.Bar").to_string_with_sep("-", false), "Foo-Bar");
        let w = LeanName::parse("weak.linter.strata.flexible").unwrap();
        assert_eq!(w.strip_weak_prefix().to_string_escaped(), "linter.strata.flexible");
        let a = LeanName::parse("autoImplicit").unwrap();
        assert_eq!(a.strip_weak_prefix().to_string_escaped(), "autoImplicit");
    }

    #[test]
    fn resolves_single_pkg_toml_workspace() {
        let root = std::env::temp_dir().join(format!("leap-toml-ws-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        std::fs::create_dir_all(root.join("MyLib")).unwrap();
        std::fs::write(
            root.join("lakefile.toml"),
            r#"
name = "my-pkg"
defaultTargets = ["MyLib", "my-exe"]

[[lean_lib]]
name = "MyLib"

[[lean_exe]]
name = "my-exe"
root = "MyLib.Main"
"#,
        )
        .unwrap();
        std::fs::write(root.join("MyLib.lean"), "def x := 1\n").unwrap();
        std::fs::write(root.join("MyLib/Main.lean"), "def main : IO Unit := pure ()\n").unwrap();

        let res = resolve_workspace(&root, Path::new("/opt/lean"), "leap-test", "tc-test", None, &[]);
        let NativeTomlResult::Resolved { catalog, .. } = res else {
            panic!("expected native TOML resolution");
        };
        assert_eq!(catalog.root.as_deref(), Some("my-pkg"));
        assert_eq!(catalog.root_base_name, "«my-pkg»");
        assert_eq!(catalog.packages.len(), 1);
        assert_eq!(catalog.packages[0].key_name, "«my-pkg».0");
        assert_eq!(catalog.packages[0].default_targets, vec!["MyLib", "«my-exe»"]);
        assert_eq!(catalog.libs.len(), 1);
        assert_eq!(catalog.libs[0].name, "MyLib");
        assert_eq!(catalog.libs[0].roots, vec!["MyLib"]);
        assert_eq!(catalog.libs[0].globs.len(), 1);
        assert_eq!(catalog.libs[0].globs[0].kind, "one");
        assert_eq!(catalog.exes.len(), 1);
        assert_eq!(catalog.exes[0].name, "«my-exe»");
        assert_eq!(catalog.exes[0].file, root.join(".lake/build/bin/my-exe"));
        assert_eq!(catalog.exes[0].root.name, "MyLib.Main");

        let _ = std::fs::remove_dir_all(&root);
    }

    #[test]
    fn falls_back_when_lean_lakefile_exists() {
        let root = std::env::temp_dir().join(format!("leap-toml-ws-lean-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        std::fs::create_dir_all(&root).unwrap();
        std::fs::write(root.join("lakefile.lean"), "import Lake\n").unwrap();
        std::fs::write(root.join("lakefile.toml"), "name = \"foo\"\n").unwrap();
        let res = resolve_workspace(&root, Path::new("/opt/lean"), "leap-test", "tc-test", None, &[]);
        assert!(matches!(res, NativeTomlResult::Fallback));
        let _ = std::fs::remove_dir_all(&root);
    }

    #[test]
    fn canonical_lean_json_sorts_arbitrary_nested_objects() {
        let raw = serde_json::json!({
            "z": 1,
            "a": { "zebra": true, "alpha": [{ "y": 2, "b": 3 }] },
            "m": "ok"
        });
        let canon = canonical_lean_json(raw);
        assert_eq!(
            serde_json::to_string(&canon).unwrap(),
            r#"{"a":{"alpha":[{"b":3,"y":2}],"zebra":true},"m":"ok","z":1}"#
        );
    }

    #[test]
    fn lean_options_json_matches_lake_options_canonical_bytes() {
        let mut fe = FxHashSet::default();
        fe.insert(String::from("linter.missingDocs"));
        fe.insert(String::from("autoImplicit"));
        fe.insert(String::from("maxSynthPendingDepth"));
        fe.insert(String::from("pp.unicode.fun"));

        // Exact output of Lean's `LakeOptions.leanOptionsJ` (`Lean.Json.mkObj` + `Json.compress`,
        // which sorts object keys alphabetically as `Std.TreeMap String Json`).
        let mut batteries = LeanOptionsMap::default();
        batteries.insert(LeanName::parse("linter.missingDocs").unwrap(), OptVal::Bool(true));
        let batteries_raw = batteries.to_raw_json(Some(&fe)).unwrap();
        assert_eq!(
            batteries_raw.get(),
            r#"[{"frontend":true,"name":"linter.missingDocs","value":true}]"#
        );

        let mut multi = LeanOptionsMap::default();
        multi.insert(LeanName::parse("pp.unicode.fun").unwrap(), OptVal::Bool(true));
        multi.insert(LeanName::parse("autoImplicit").unwrap(), OptVal::Bool(false));
        multi.insert(LeanName::parse("maxSynthPendingDepth").unwrap(), OptVal::Nat(3));
        multi.insert(LeanName::parse("weak.linter.mathlibStandardSet").unwrap(), OptVal::Bool(true));
        let multi_raw = multi.to_raw_json(Some(&fe)).unwrap();
        assert_eq!(
            multi_raw.get(),
            concat!(
                r#"[{"frontend":true,"name":"maxSynthPendingDepth","value":3},"#,
                r#"{"frontend":false,"name":"weak.linter.mathlibStandardSet","value":true},"#,
                r#"{"frontend":true,"name":"pp.unicode.fun","value":true},"#,
                r#"{"frontend":true,"name":"autoImplicit","value":false}]"#
            )
        );
    }

    #[test]
    fn resolve_workspace_captures_missing_lakefile_lean_against_concurrent_creation() {
        let root = std::env::temp_dir().join(format!(
            "leap-toml-race-test-{}",
            std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().as_nanos()
        ));
        let _ = std::fs::remove_dir_all(&root);
        std::fs::create_dir_all(&root).unwrap();
        std::fs::write(
            root.join("lakefile.toml"),
            "name = \"Demo\"\ndefaultTargets = [\"Demo\"]\n\n[[lean_lib]]\nname = \"Demo\"\n",
        )
        .unwrap();

        let NativeTomlResult::Resolved { catalog, observed, snapshot, mutated } =
            resolve_workspace(&root, Path::new("/opt/lean"), "leap-test", "tc-test", None, &[])
        else {
            panic!("expected NativeTomlResult::Resolved");
        };
        assert!(!mutated);
        let snap = snapshot.expect("expected consistent captured snapshot");
        let entry = root.join(".lake/leap/workspace-meta/test-entry");
        let bytes = serde_json::to_vec(&catalog).unwrap();

        // Create a higher-priority lakefile.lean AFTER resolve_workspace selected lakefile.toml,
        // BEFORE persisting the captured snapshot.
        std::fs::write(root.join("lakefile.lean"), "import Lake\nopen Lake DSL\npackage Demo\n").unwrap();

        assert!(crate::build::plan_cache::store_value_snapshot(&entry, &bytes, &observed, &snap));
        assert!(
            crate::build::plan_cache::lookup_value(&entry, &[]).is_none(),
            "creating higher-priority lakefile.lean after TOML selection must invalidate cached catalog"
        );

        std::fs::remove_file(root.join("lakefile.lean")).unwrap();
        assert!(
            crate::build::plan_cache::lookup_value(&entry, &[]).is_some(),
            "removing lakefile.lean must restore valid catalog cache hit"
        );
        let _ = std::fs::remove_dir_all(&root);
    }

    #[test]
    fn store_lean_pkg_configs_skips_edited_lakefile() {
        let root = std::env::temp_dir().join(format!(
            "leap-pkgcfg-race-test-{}",
            std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().as_nanos()
        ));
        let _ = std::fs::remove_dir_all(&root);
        std::fs::create_dir_all(&root).unwrap();
        let lf = root.join("lakefile.lean");
        let tc_key = format!(
            "test-pkgcfg-race-{}",
            std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().as_nanos()
        );
        let orig = b"import Lake\nopen Lake DSL\npackage RacePkg\n";
        let edited = b"import Lake\nopen Lake DSL\npackage RacePkgEdited\n";
        std::fs::write(&lf, orig).unwrap();

        // Concurrent edit to lakefile.lean after LakeOptions captured `orig`.
        std::fs::write(&lf, edited).unwrap();

        let cfg = ExtractedPkgConfig {
            pkg_dir: root.display().to_string(),
            rel_config_file: String::from("lakefile.lean"),
            lake_opts: Vec::new(),
            pkg: CachedPkgConfig {
                orig_name: String::from("RacePkg"),
                bootstrap: false,
                src_dir: String::from("."),
                build_dir: String::from(".lake/build"),
                lean_lib_dir: String::from("lib/lean"),
                native_lib_dir: String::from("lib"),
                bin_dir: String::from("bin"),
                packages_dir: String::from(".lake/packages"),
                precompile_modules: false,
                more_global_server_args: Vec::new(),
                has_extra_dep_targets: false,
                has_extern_libs: false,
                enable_artifact_cache: None,
                restore_all_artifacts: None,
                lean: CachedLeanCfg {
                    build_type: String::from("release"),
                    lean_options: Vec::new(),
                    more_server_options: Vec::new(),
                    more_lean_args: Vec::new(),
                    weak_lean_args: Vec::new(),
                    allow_non_modules: true,
                    requires_module_system: false,
                    has_link_objs_or_libs: false,
                },
                default_targets: Vec::new(),
                custom_targets: Vec::new(),
                libs: Vec::new(),
                exes: Vec::new(),
                deps: Vec::new(),
            },
        };
        let mut obs = Observed::default();
        let lf_abs = std::fs::canonicalize(&lf).unwrap();
        obs.read.insert(lf_abs.clone());
        let orig_hash = blake3::hash(orig).to_hex().to_string();
        obs.captured
            .read
            .insert(lf_abs, (None, lean_rt::prims::io::CapturedReadContent::Hash(orig_hash)));
        store_lean_pkg_configs(&tc_key, std::slice::from_ref(&cfg), &obs);

        let cache_dir = crate::elab::lean_meta::cache_dir().join("package-configs");
        let edited_key = package_config_key(&tc_key, edited, &[]);
        let orig_key = package_config_key(&tc_key, orig, &[]);
        let edited_cached = cache_dir.join(format!("{edited_key}.json"));
        let orig_cached = cache_dir.join(format!("{orig_key}.json"));
        assert!(!edited_cached.exists(), "must not cache old pkg config under edited lakefile.lean key");
        assert!(!orig_cached.exists(), "must not cache when on-disk lakefile.lean disagrees with captured hash");

        // Positive control + absent stat-only optional file: restore `orig`, record an absent `extra.cfg`
        // via `stat` only, verify cache entry is written and invalidated once `extra.cfg` is created.
        std::fs::write(&lf, orig).unwrap();
        let opt_cfg = std::fs::canonicalize(&root).unwrap().join("extra.cfg");
        obs.stat.insert(opt_cfg.clone());
        obs.captured.stat.insert(opt_cfg.clone(), 0);
        store_lean_pkg_configs(&tc_key, std::slice::from_ref(&cfg), &obs);
        assert!(orig_cached.exists(), "matching lakefile.lean must write package-configs/<key>.json");

        let mut rec1 = crate::build::plan_cache::ObservedRecorder::new();
        assert!(
            lookup_lean_pkg_config(&mut rec1, &tc_key, root.clone(), orig, &[], 0, None).is_some(),
            "package config must hit while stat-only optional file remains absent"
        );
        std::fs::write(&opt_cfg, b"enabled = true\n").unwrap();
        let mut rec2 = crate::build::plan_cache::ObservedRecorder::new();
        assert!(
            lookup_lean_pkg_config(&mut rec2, &tc_key, root.clone(), orig, &[], 0, None).is_none(),
            "creating stat-only optional file must invalidate cached package config"
        );

        let _ = std::fs::remove_file(&orig_cached);

        // An absent `lstat` observation must decline package-config caching (since lookup follows symlinks
        // and would fail to detect a dangling symlink replacing the absent path).
        let _ = std::fs::remove_file(&opt_cfg);
        let lstat_opt = std::fs::canonicalize(&root).unwrap().join("maybe-link.cfg");
        obs.lstat.insert(lstat_opt.clone());
        obs.captured.lstat.insert(lstat_opt.clone(), 0);
        store_lean_pkg_configs(&tc_key, std::slice::from_ref(&cfg), &obs);
        assert!(!orig_cached.exists(), "absent lstat observation must decline package-config caching");

        // Even when a path is ALSO in `obs.read`, a non-directory `lstat` must still decline caching
        // (replacing a regular file with a symlink to identical bytes would otherwise fool lookup).
        obs.read.insert(lstat_opt.clone());
        obs.captured.read.insert(
            lstat_opt.clone(),
            (None, lean_rt::prims::io::CapturedReadContent::Hash(blake3::hash(b"x").to_hex().to_string())),
        );
        obs.captured.lstat.insert(lstat_opt, 1);
        store_lean_pkg_configs(&tc_key, std::slice::from_ref(&cfg), &obs);
        assert!(!orig_cached.exists(), "read + non-dir lstat observation must decline package-config caching");

        let _ = std::fs::remove_dir_all(&root);
    }

    #[test]
    fn standalone_eligibility_rejects_root_sensitive_tokens_and_cache_mismatch() {
        assert!(lean_lakefile_standalone_safe("import Lake\nopen Lake DSL\npackage p\n"));
        for tok in ["getRootPackage", "getWorkspace", "findPackage", "Workspace", "isRoot", "wsIdx", "relDir", "relManifestFile", "manifestFile", ".scope", ".remoteUrl"] {
            let src = format!("import Lake\npackage p\n-- {tok}\n");
            assert!(!lean_lakefile_standalone_safe(&src), "expected {tok} to disqualify standalone");
        }

        let dir = std::env::temp_dir().join(format!("leap-standalone-cache-mismatch-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        let dep = dir.join("dep");
        std::fs::create_dir_all(&dep).unwrap();
        std::fs::write(
            dir.join("lakefile.toml"),
            "name = \"root\"\nenableArtifactCache = true\ndefaultTargets = [\"Root\"]\n[[require]]\nname = \"dep\"\npath = \"dep\"\n[[lean_lib]]\nname = \"Root\"\n",
        ).unwrap();
        std::fs::write(
            dir.join("lake-manifest.json"),
            "{\"version\":\"1.3.0\",\"packagesDir\":\".lake/packages\",\"packages\":[{\"type\":\"path\",\"scope\":\"\",\"name\":\"dep\",\"manifestFile\":\"lake-manifest.json\",\"inherited\":false,\"dir\":\"dep\",\"copy\":false,\"configFile\":\"lakefile.toml\"}],\"name\":\"root\",\"lakeDir\":\".lake\",\"fixedToolchain\":false}\n",
        ).unwrap();
        std::fs::write(
            dep.join("lakefile.toml"),
            "name = \"dep\"\ndefaultTargets = [\"Dep\"]\n[[lean_lib]]\nname = \"Dep\"\n",
        ).unwrap();
        let prefix = dir.join("tc");
        std::fs::create_dir_all(&prefix).unwrap();
        let res = resolve_workspace(&dir, &prefix, "leap-test", "tc", None, &[]);
        let NativeTomlResult::Resolved { catalog, .. } = res else {
            panic!("expected native TOML resolution");
        };
        let dep_meta = catalog.packages.iter().find(|p| p.base_name == "dep").unwrap();
        assert!(
            dep_meta.standalone.is_none(),
            "dep must not be standalone when consumer root sets enableArtifactCache differently"
        );

        // Once both set the same enableArtifactCache, dep is eligible.
        std::fs::write(
            dep.join("lakefile.toml"),
            "name = \"dep\"\nenableArtifactCache = true\ndefaultTargets = [\"Dep\"]\n[[lean_lib]]\nname = \"Dep\"\n",
        ).unwrap();
        let NativeTomlResult::Resolved { catalog: catalog2, .. } =
            resolve_workspace(&dir, &prefix, "leap-test", "tc", None, &[])
        else {
            panic!("expected native TOML resolution");
        };
        let dep_meta2 = catalog2.packages.iter().find(|p| p.base_name == "dep").unwrap();
        assert!(dep_meta2.standalone.is_some(), "matching cache settings should allow standalone");

        let _ = std::fs::remove_dir_all(&dir);
    }
}
