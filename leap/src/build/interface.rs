//! Module interface digests matching Lean 4.36 / Lake 5.0's `module` visibility levels:
//! - `pub_hash`: public interface (exported constants with `Exported::Axiom` proofs/bodies erased and `Exported::Absent`
//!   declarations omitted, public elaboration records without `DeclRanges`, exported `.olean` extension entries, public
//!   parser entries, and public recursion/visibility metadata).
//! - `meta_hash`: `pub_hash` plus `Section::Ir` (for `meta import` consumers).
//! - `all_hash`: full module content across all sections (for `import all` and non-`module` consumers).
//!
//! Transitive digests (`TransDigests`) and per-module `import_trace` follow `Lake/Build/Module.lean`'s
//! `ModuleImportInfo.addImport` and `leap/src/modules.rs`'s `effective_imports`.
#![forbid(unsafe_code)]

use crate::artifact::{DirectImport, Hash, Header};
use crate::env::{Block, Const, Env, Hints, Kind, Store};
use crate::expr::{E, Expr, KV, KVal, ProjIndex, VisitedExprs};
use crate::level::{LNode, Level, LevelStore, Levels};
use crate::modules::Exported;
use crate::name::{Name, Names, Part};
use crate::parse::state::{Entry as ParseEntry, Module as ParseModule};
use crate::record::Record;
use num_bigint::{BigUint, Sign};
use rustc_hash::{FxHashMap, FxHashSet};
use serde::{Deserialize, Deserializer, Serialize, Serializer};
use smallvec::SmallVec;

/// A module's own interface digests at Lake's three visibility levels (independent of its import manifest hashes),
/// plus `kernel_pub_hash` covering every non-proof kernel semantics reachable from exported declarations so a
/// downstream `module` build without `import all` can soundly reuse an earlier kernel-equivalent baseline artifact
/// without repacking intermediate modules.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) struct SelfDigests {
    pub(crate) pub_hash: Hash,
    pub(crate) meta_hash: Hash,
    pub(crate) all_hash: Hash,
    pub(crate) kernel_pub_hash: Hash,
}

impl SelfDigests {
    /// Fallback for legacy or prebuilt artifacts without recorded interface digests: treats all levels as the
    /// artifact's full hash so no false cache hit or baseline reuse is possible.
    pub(crate) fn opaque(hash: Hash) -> Self {
        Self { pub_hash: hash, meta_hash: hash, all_hash: hash, kernel_pub_hash: hash }
    }
}

impl Serialize for SelfDigests {
    fn serialize<S: Serializer>(&self, s: S) -> Result<S::Ok, S::Error> {
        if s.is_human_readable() {
            let arr = [
                crate::artifact::hex(&self.pub_hash),
                crate::artifact::hex(&self.meta_hash),
                crate::artifact::hex(&self.all_hash),
                crate::artifact::hex(&self.kernel_pub_hash),
            ];
            arr.as_slice().serialize(s)
        } else {
            [self.pub_hash, self.meta_hash, self.all_hash, self.kernel_pub_hash].serialize(s)
        }
    }
}

impl<'de> Deserialize<'de> for SelfDigests {
    fn deserialize<D: Deserializer<'de>>(d: D) -> Result<Self, D::Error> {
        if !d.is_human_readable() {
            let [pub_hash, meta_hash, all_hash, kernel_pub_hash]: [Hash; 4] = Deserialize::deserialize(d)?;
            return Ok(Self { pub_hash, meta_hash, all_hash, kernel_pub_hash });
        }
        let arr: Vec<String> = Deserialize::deserialize(d)?;
        let parse = |s: &str| crate::artifact::of_hex(s).map_err(serde::de::Error::custom);
        match arr.as_slice() {
            [p, m, a] => {
                let all_hash = parse(a)?;
                Ok(Self { pub_hash: parse(p)?, meta_hash: parse(m)?, all_hash, kernel_pub_hash: all_hash })
            }
            [p, m, a, k] => Ok(Self {
                pub_hash: parse(p)?,
                meta_hash: parse(m)?,
                all_hash: parse(a)?,
                kernel_pub_hash: parse(k)?,
            }),
            _ => Err(serde::de::Error::custom(format!("expected 3 or 4 self digest hashes, got {}", arr.len()))),
        }
    }
}

/// Transitive import-closure digests carried forward from a module to its importers, matching `Lake/Build/Module.lean`'s
/// `transTrace`, `metaTransTrace`, `allTransTrace`, and `legacyTransTrace`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) struct TransDigests {
    pub(crate) pub_hash: Hash,
    pub(crate) meta_hash: Hash,
    pub(crate) all_hash: Hash,
    pub(crate) legacy_hash: Hash,
}

/// Combined self and transitive digests of a module in topological order.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) struct ModuleDigests {
    pub(crate) self_d: SelfDigests,
    pub(crate) trans_d: TransDigests,
}

/// Imported edge flags relevant to interface propagation.
#[derive(Clone, Copy, Debug)]
pub(crate) struct ImportEdge<'a> {
    pub(crate) module: &'a str,
    pub(crate) public: bool,
    pub(crate) all: bool,
    pub(crate) meta: bool,
}

fn feed_edge(h: &mut blake3::Hasher, name: &str, trans: &Hash, own: &Hash) {
    h.update(&(name.len() as u64).to_le_bytes());
    h.update(name.as_bytes());
    h.update(trans);
    h.update(own);
}

/// Compute a module's `import_trace` (the interface-level cache key input for its direct imports) and its
/// [`TransDigests`] for downstream importers, following `Lake/Build/Module.lean`'s `ModuleImportInfo.addImport`.
pub(crate) fn compute_import_and_trans<'a>(
    is_module: bool,
    direct: impl IntoIterator<Item = (ImportEdge<'a>, ModuleDigests)>,
) -> (Hash, TransDigests) {
    static H_TRACE: std::sync::LazyLock<blake3::Hasher> =
        std::sync::LazyLock::new(|| blake3::Hasher::new_derive_key("leap interface import trace v1"));
    static H_PUB: std::sync::LazyLock<blake3::Hasher> =
        std::sync::LazyLock::new(|| blake3::Hasher::new_derive_key("leap interface trans pub v1"));
    static H_META: std::sync::LazyLock<blake3::Hasher> =
        std::sync::LazyLock::new(|| blake3::Hasher::new_derive_key("leap interface trans meta v1"));
    static H_ALL: std::sync::LazyLock<blake3::Hasher> =
        std::sync::LazyLock::new(|| blake3::Hasher::new_derive_key("leap interface trans all v1"));
    static H_LEGACY: std::sync::LazyLock<blake3::Hasher> =
        std::sync::LazyLock::new(|| blake3::Hasher::new_derive_key("leap interface trans legacy v1"));
    let mut import_trace = H_TRACE.clone();
    import_trace.update(&[u8::from(is_module)]);
    let mut trans_pub = H_PUB.clone();
    let mut trans_meta = H_META.clone();
    let mut trans_all = H_ALL.clone();
    let mut trans_legacy = H_LEGACY.clone();

    for (imp, d) in direct {
        if !is_module {
            feed_edge(&mut import_trace, imp.module, &d.trans_d.legacy_hash, &d.self_d.all_hash);
        } else if imp.all {
            feed_edge(&mut import_trace, imp.module, &d.trans_d.all_hash, &d.self_d.all_hash);
        } else if imp.meta {
            feed_edge(&mut import_trace, imp.module, &d.trans_d.meta_hash, &d.self_d.meta_hash);
        } else {
            feed_edge(&mut import_trace, imp.module, &d.trans_d.pub_hash, &d.self_d.pub_hash);
        }

        feed_edge(&mut trans_legacy, imp.module, &d.trans_d.legacy_hash, &d.self_d.all_hash);

        if imp.all {
            feed_edge(&mut trans_all, imp.module, &d.trans_d.all_hash, &d.self_d.all_hash);
        } else if imp.meta {
            feed_edge(&mut trans_all, imp.module, &d.trans_d.meta_hash, &d.self_d.meta_hash);
        } else {
            feed_edge(&mut trans_all, imp.module, &d.trans_d.pub_hash, &d.self_d.pub_hash);
        }

        feed_edge(&mut trans_meta, imp.module, &d.trans_d.meta_hash, &d.self_d.meta_hash);

        if imp.public {
            if imp.meta {
                feed_edge(&mut trans_pub, imp.module, &d.trans_d.meta_hash, &d.self_d.meta_hash);
            } else {
                feed_edge(&mut trans_pub, imp.module, &d.trans_d.pub_hash, &d.self_d.pub_hash);
            }
        }
    }

    (
        *import_trace.finalize().as_bytes(),
        TransDigests {
            pub_hash: *trans_pub.finalize().as_bytes(),
            meta_hash: *trans_meta.finalize().as_bytes(),
            all_hash: *trans_all.finalize().as_bytes(),
            legacy_hash: *trans_legacy.finalize().as_bytes(),
        },
    )
}

const DEP_DIGESTS_FILE: &str = "dep-digests.bin";
const DEP_DIGESTS_MAGIC: &[u8; 8] = b"LEAPDIG1";
const DEP_DIGESTS_RECORD_BYTES: usize = 8 * 32;
const DEP_DIGESTS_HEADER_BYTES: usize = 8 + 32 + 4;

fn dep_set_digests_cache_key(set: &crate::build::deps::DependencySet, ws_meta_raw: Option<&[u8]>) -> Hash {
    // Each module's artifact hash (`m.hash`) cryptographically commits to `m.header` (including
    // `module` and every `direct` import and flag), so hashing the ordered artifact hashes plus
    // `ws-meta.bin` uniquely identifies all inputs without re-hashing ~40k import strings per start.
    let mut h = blake3::Hasher::new_derive_key("leap dep set digests cache v2");
    h.update(&(set.modules.len() as u64).to_le_bytes());
    for m in &set.modules {
        h.update(&m.hash);
    }
    if let Some(raw) = ws_meta_raw {
        h.update(&[1u8]);
        h.update(&(raw.len() as u64).to_le_bytes());
        h.update(raw);
    } else {
        h.update(&[0u8]);
    }
    *h.finalize().as_bytes()
}

fn cache_dep_digests_path(cache_key: &Hash) -> std::path::PathBuf {
    crate::elab::lean_meta::cache_dir()
        .join("set-digests")
        .join(format!("{}.bin", crate::artifact::hex(cache_key)))
}

fn read_dep_digests_file(path: &std::path::Path, expected_key: &Hash, expected_len: usize) -> Option<Vec<ModuleDigests>> {
    let bytes = std::fs::read(path).ok()?;
    let expected_size = DEP_DIGESTS_HEADER_BYTES.checked_add(expected_len.checked_mul(DEP_DIGESTS_RECORD_BYTES)?)?;
    if bytes.len() != expected_size {
        return None;
    }
    if &bytes[..8] != DEP_DIGESTS_MAGIC || &bytes[8..40] != expected_key {
        return None;
    }
    let count = u32::from_le_bytes(bytes[40..44].try_into().ok()?) as usize;
    if count != expected_len {
        return None;
    }
    let mut out = Vec::with_capacity(expected_len);
    for chunk in bytes[DEP_DIGESTS_HEADER_BYTES..].chunks_exact(DEP_DIGESTS_RECORD_BYTES) {
        let h = |i: usize| -> Hash { chunk[i * 32..(i + 1) * 32].try_into().unwrap() };
        out.push(ModuleDigests {
            self_d: SelfDigests {
                pub_hash: h(0),
                meta_hash: h(1),
                all_hash: h(2),
                kernel_pub_hash: h(3),
            },
            trans_d: TransDigests {
                pub_hash: h(4),
                meta_hash: h(5),
                all_hash: h(6),
                legacy_hash: h(7),
            },
        });
    }
    Some(out)
}

fn write_dep_digests_file(path: &std::path::Path, cache_key: &Hash, digests: &[ModuleDigests]) -> bool {
    let Some(parent) = path.parent() else { return false };
    if std::fs::create_dir_all(parent).is_err() {
        return false;
    }
    let mut buf = Vec::with_capacity(DEP_DIGESTS_HEADER_BYTES + digests.len() * DEP_DIGESTS_RECORD_BYTES);
    buf.extend_from_slice(DEP_DIGESTS_MAGIC);
    buf.extend_from_slice(cache_key);
    buf.extend_from_slice(&(digests.len() as u32).to_le_bytes());
    for md in digests {
        buf.extend_from_slice(&md.self_d.pub_hash);
        buf.extend_from_slice(&md.self_d.meta_hash);
        buf.extend_from_slice(&md.self_d.all_hash);
        buf.extend_from_slice(&md.self_d.kernel_pub_hash);
        buf.extend_from_slice(&md.trans_d.pub_hash);
        buf.extend_from_slice(&md.trans_d.meta_hash);
        buf.extend_from_slice(&md.trans_d.all_hash);
        buf.extend_from_slice(&md.trans_d.legacy_hash);
    }
    static SEQ: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
    let tmp = path.with_extension(format!(
        "tmp.{}.{}",
        std::process::id(),
        SEQ.fetch_add(1, std::sync::atomic::Ordering::Relaxed)
    ));
    if std::fs::write(&tmp, &buf).is_err() {
        let _ = std::fs::remove_file(&tmp);
        return false;
    }
    if std::fs::rename(&tmp, path).is_err() {
        let _ = std::fs::remove_file(&tmp);
        return false;
    }
    true
}

/// Compute [`ModuleDigests`] for every module of a [`crate::build::deps::DependencySet`] in topological order.
/// Dependency-set modules without stored `self_digests` safely fall back to their full artifact hashes.
/// For sets of at least 16 modules, results are cached on disk beside `set-index.bin` (with a fallback under
/// `cache_dir()/set-digests/` for read-only sets) keyed by the exact module headers, hashes, and `ws-meta.bin`.
/// In isolated runs (`cache_base_dir().is_some()`), disk caching is disabled so project-writable run caches cannot
/// supply unverified interface digests.
pub(crate) fn dep_set_digests(set: &crate::build::deps::DependencySet) -> Vec<ModuleDigests> {
    dep_set_digests_with_cache(set, crate::elab::lean_meta::cache_base_dir().is_none())
}

fn dep_set_digests_with_cache(set: &crate::build::deps::DependencySet, use_disk_cache: bool) -> Vec<ModuleDigests> {
    let ws_meta_raw = crate::build::deps::WsSetMeta::read_raw(&set.dir);
    let cache_key = (use_disk_cache && set.modules.len() >= 16)
        .then(|| dep_set_digests_cache_key(set, ws_meta_raw.as_deref()));
    if let Some(key) = cache_key.as_ref() {
        let local = set.dir.join(DEP_DIGESTS_FILE);
        if let Some(cached) = read_dep_digests_file(&local, key, set.modules.len())
            .or_else(|| read_dep_digests_file(&cache_dep_digests_path(key), key, set.modules.len()))
        {
            return cached;
        }
    }
    let ws_self: FxHashMap<String, SelfDigests> = ws_meta_raw
        .as_deref()
        .and_then(crate::build::deps::WsSetMeta::decode_raw)
        .map(|meta| {
            meta.modules
                .into_iter()
                .filter_map(|m| m.self_digests.map(|d| (m.name, d)))
                .collect()
        })
        .unwrap_or_default();
    let mut by_name: FxHashMap<&str, ModuleDigests> = FxHashMap::with_capacity_and_hasher(set.modules.len(), Default::default());
    let mut out = Vec::with_capacity(set.modules.len());
    for m in &set.modules {
        let self_d = ws_self
            .get(&m.header.module)
            .copied()
            .unwrap_or_else(|| SelfDigests::opaque(m.hash));
        // Dependency sets are immutable during a workspace build; whether a set module is `module` or legacy does not
        // matter when `self_d` is opaque, and its direct imports' `public`/`all`/`meta` flags are in `m.header.direct`.
        let (_, trans_d) = compute_import_and_trans(
            true,
            m.header.direct.iter().map(|d| {
                let dep = by_name.get(d.module.as_str()).copied().unwrap_or(ModuleDigests {
                    self_d: SelfDigests::opaque([0; 32]),
                    trans_d: TransDigests { pub_hash: [0; 32], meta_hash: [0; 32], all_hash: [0; 32], legacy_hash: [0; 32] },
                });
                (ImportEdge { module: &d.module, public: d.public, all: d.all, meta: d.meta }, dep)
            }),
        );
        let md = ModuleDigests { self_d, trans_d };
        by_name.insert(&m.header.module, md);
        out.push(md);
    }
    if let Some(key) = cache_key.as_ref() {
        let local = set.dir.join(DEP_DIGESTS_FILE);
        if !write_dep_digests_file(&local, key, &out) {
            let _ = write_dep_digests_file(&cache_dep_digests_path(key), key, &out);
        }
    }
    out
}

/// Canonical hash of an empty exported-entries array (shared by `None` and `Some([])` cold entries so adding
/// private-only cold entries like `declarationRangesExt` leaves `pub_hash` unchanged).
pub(crate) fn empty_exported_entries_hash() -> Hash {
    *blake3::hash(b"leap interface exported entries empty v1").as_bytes()
}

fn hash_header(h: &mut blake3::Hasher, header: &Header, include_origin: bool) {
    h.update(&(header.module.len() as u64).to_le_bytes());
    h.update(header.module.as_bytes());
    if include_origin {
        h.update(&[header.origin as u8]);
    }
    h.update(&header.base);
    h.update(&(header.direct.len() as u64).to_le_bytes());
    for d in &header.direct {
        h.update(&[u8::from(d.public) | (u8::from(d.all) << 1) | (u8::from(d.meta) << 2)]);
        h.update(&(d.module.len() as u64).to_le_bytes());
        h.update(d.module.as_bytes());
    }
}

fn hash_str_slice(h: &mut blake3::Hasher, items: &[String]) {
    h.update(&(items.len() as u64).to_le_bytes());
    for s in items {
        h.update(&(s.len() as u64).to_le_bytes());
        h.update(s.as_bytes());
    }
}

/// Whether `rec` is invisible to a `module` importer without `import all`.
/// `DeclRanges` lives in `.olean.server` only; `ExtraModUse { exported: false, .. }` is private; records keyed by a
/// private name that is NOT exported (`private_in_public`) are hidden by `Modules::sees_entry`.
fn record_is_private_only(names: &Names, rec: &Record, exported_names: &FxHashSet<Name>) -> bool {
    let priv_unexported = |n: Name| names.is_private(n) && !exported_names.contains(&n);
    match rec {
        Record::DeclRanges { .. } => true,
        Record::ExtraModUse { exported: false, .. } => true,
        Record::ExtraModUse { exported: true, .. } => false,
        Record::Tag(_, n)
        | Record::Reducibility { name: n, .. }
        | Record::SimpUnfold { unfold: n, .. }
        | Record::SimpUnfoldThms { unfold: n, .. }
        | Record::Simproc { name: n, .. }
        | Record::Instance { name: n, .. }
        | Record::DefaultInstance { name: n, .. }
        | Record::Class { name: n, .. }
        | Record::Structure { name: n, .. }
        | Record::AuxParentProjection { name: n, .. }
        | Record::Projection { name: n, .. }
        | Record::NoConfusion { name: n, .. }
        | Record::SparseCasesOn { name: n, .. }
        | Record::Matcher { name: n, .. }
        | Record::CongrKinds { name: n, .. }
        | Record::Congr { name: n, .. }
        | Record::FunIndInfo { name: n, .. }
        | Record::StructuralRec { name: n, .. }
        | Record::MethodSpecs { name: n, .. }
        | Record::Ext { name: n, .. }
        | Record::Refl { name: n, .. }
        | Record::PartialFixpointMonotone { name: n, .. }
        | Record::NoIndex { name: n, .. }
        | Record::Coe { name: n, .. }
        | Record::CustomEliminator { name: n, .. }
        | Record::UnificationHint { name: n, .. }
        | Record::Macro { decl: n, .. }
        | Record::TermElab { decl: n, .. }
        | Record::Alias { target: n, .. }
        | Record::IndirectModUse { name: n, .. }
        | Record::DeprecatedArg { name: n, .. }
        | Record::GrindSymbolPrio { name: n, .. }
        | Record::GrindEmatch { thm: n, .. }
        | Record::GrindExt { ext: n, .. }
        | Record::GrindCases { cases: n, .. }
        | Record::GrindInj { inj: n, .. }
        | Record::GrindFunCC { fun_cc: n, .. } => priv_unexported(*n),
        Record::SimpThm { thm, .. } => thm.is_some_and(priv_unexported),
    }
}

fn parse_entry_is_private_only(names: &Names, entry: &ParseEntry, exported_names: &FxHashSet<Name>) -> bool {
    let priv_unexported = |n: Name| names.is_private(n) && !exported_names.contains(&n);
    match entry {
        ParseEntry::Token(_) => false,
        ParseEntry::Kind(n) => priv_unexported(*n),
        ParseEntry::Category { decl, .. } | ParseEntry::Parser { decl, .. } => priv_unexported(*decl),
    }
}

/// Inputs from a freshly elaborated or stood-in module needed to compute [`SelfDigests`].
pub(crate) struct DigestInputs<'a> {
    pub(crate) header: &'a Header,
    pub(crate) st: &'a Store,
    pub(crate) env: &'a Env,
    pub(crate) consts: &'a [&'a Const],
    pub(crate) records: &'a [Record],
    pub(crate) parser: &'a ParseModule,
    pub(crate) visibility: &'a serde_json::Value,
    pub(crate) recursion: &'a serde_json::Value,
    pub(crate) partial_axioms: &'a [serde_json::Value],
    pub(crate) constants_bytes: &'a [u8],
    pub(crate) records_bytes: &'a [u8],
    pub(crate) module_data_bytes: &'a [u8],
    pub(crate) regions: Option<&'a crate::elab::lean_meta::ExportedRegions>,
}

fn cmp_name(names: &Names, a: Name, b: Name) -> std::cmp::Ordering {
    use std::cmp::Ordering;
    if a == b {
        return Ordering::Equal;
    }
    if a == Name::ANON {
        return Ordering::Less;
    }
    if b == Name::ANON {
        return Ordering::Greater;
    }
    cmp_name(names, names.prefix(a), names.prefix(b)).then_with(|| match (names.part(a), names.part(b)) {
        (Part::Str(x), Part::Str(y)) => names.sym_str(x).cmp(names.sym_str(y)),
        (Part::Num(x), Part::Num(y)) => x.cmp(&y),
        (Part::Str(_), Part::Num(_)) => Ordering::Less,
        (Part::Num(_), Part::Str(_)) => Ordering::Greater,
    })
}

fn original_kind_tag(kind: &Kind) -> u8 {
    match kind {
        Kind::Def { .. } => 0,
        Kind::Thm { .. } => 1,
        Kind::Axiom => 2,
        Kind::Opaque { .. } => 3,
        Kind::Quot(_) => 4,
        Kind::Induct { .. } => 5,
        Kind::Ctor { .. } => 6,
        Kind::Rec { .. } => 7,
    }
}

fn lookup_name_json(names: &Names, v: &serde_json::Value) -> Option<Name> {
    let arr = v.as_array()?;
    let mut cur = Name::ANON;
    for comp in arr {
        cur = if let Some(s) = comp.as_str() {
            names.find_str(cur, s)?
        } else if let Some(k) = comp.as_u64() {
            names.find(cur, Part::Num(k))?
        } else {
            return None;
        };
    }
    Some(cur)
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum CanonLevel {
    Succ(u32),
    Max(u32, u32),
    IMax(u32, u32),
    Param(u32),
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum CanonExpr {
    BVar(u32),
    Sort(u32),
    Const(u32, u32),
    App(u32, u32),
    Lam(u8, u8, u32, u32, u32),
    Pi(u8, u8, u32, u32, u32),
    Let(u8, u8, u32, u32, u32, u32),
    Nat(u64),
    BigNat(u32),
    Str(u32),
    ProjSmall(u32, u32, u32),
    ProjBig(u32, u32, u32),
    MData(u32, u32),
}

/// Canonical streaming DAG hasher for exported public constants and equation sources.
/// Assigns dense sequential `u32` IDs to structurally distinct names, levels, literals, metadata, and
/// expressions in deterministic post-order while streaming each newly defined node once into a single
/// `blake3::Hasher`. Independent of store interning IDs, hash-consing sharing, and macro-scope counters
/// on hygienic binder names (`Lam`/`Pi`/`Let` binder names with macro scopes are canonicalized as
/// `(1, erase_macro_scopes(n))`, while accessible binder names are canonicalized verbatim as `(0, n)`).
struct ConstHasher<'a> {
    st: &'a Store,
    name_id: FxHashMap<Name, u32>,
    next_name: u32,
    level_id: FxHashMap<Level, u32>,
    canon_level: FxHashMap<CanonLevel, u32>,
    next_level: u32,
    levels_id: FxHashMap<Levels, u32>,
    canon_levels: FxHashMap<SmallVec<[u32; 4]>, u32>,
    next_levels: u32,
    str_id: FxHashMap<u32, u32>,
    canon_str: FxHashMap<&'a str, u32>,
    next_str: u32,
    bignat_id: FxHashMap<u32, u32>,
    canon_bignat: FxHashMap<&'a BigUint, u32>,
    next_bignat: u32,
    kv_id: FxHashMap<KV, u32>,
    canon_kv: FxHashMap<Vec<u8>, u32>,
    next_kv: u32,
    persist_start: u32,
    persisted_expr_id: Vec<u32>,
    expr_id: FxHashMap<Expr, u32>,
    canon_expr: FxHashMap<CanonExpr, u32>,
    next_expr: u32,
    level_stack: Vec<(Level, bool)>,
    expr_stack: Vec<(Expr, bool)>,
    name_chain: Vec<Name>,
}

const STREAM_NAME: u8 = 0x01;
const STREAM_LEVEL: u8 = 0x02;
const STREAM_LEVELS: u8 = 0x03;
const STREAM_STR: u8 = 0x04;
const STREAM_BIGNAT: u8 = 0x05;
const STREAM_KV: u8 = 0x06;
const STREAM_EXPR: u8 = 0x07;
const STREAM_CONST: u8 = 0x08;

struct BufHasher {
    h: blake3::Hasher,
    buf: Vec<u8>,
}

impl BufHasher {
    fn new(h: blake3::Hasher) -> Self {
        Self { h, buf: Vec::with_capacity(16384) }
    }

    #[inline(always)]
    fn update(&mut self, data: &[u8]) {
        if self.buf.len() + data.len() > 8192 {
            if !self.buf.is_empty() {
                self.h.update(&self.buf);
                self.buf.clear();
            }
            if data.len() >= 4096 {
                self.h.update(data);
                return;
            }
        }
        self.buf.extend_from_slice(data);
    }

    fn finalize(mut self) -> Hash {
        if !self.buf.is_empty() {
            self.h.update(&self.buf);
        }
        *self.h.finalize().as_bytes()
    }
}

impl<'a> ConstHasher<'a> {
    fn new(st: &'a Store, const_hint: usize) -> Self {
        let mut name_id = FxHashMap::with_capacity_and_hasher(const_hint.saturating_mul(4).max(32), Default::default());
        name_id.insert(Name::ANON, 0);
        let mut level_id = FxHashMap::default();
        level_id.insert(LevelStore::ZERO, 0);
        let mut canon_levels = FxHashMap::default();
        canon_levels.insert(SmallVec::new(), 0);
        let expr_cap = const_hint.saturating_mul(16).max(64);
        let persist_start = st.ex.persist_start();
        let persisted_expr_id = vec![u32::MAX; st.ex.persisted_len().min(2_000_000)];
        Self {
            st,
            name_id,
            next_name: 1,
            level_id,
            canon_level: FxHashMap::default(),
            next_level: 1,
            levels_id: FxHashMap::default(),
            canon_levels,
            next_levels: 1,
            str_id: FxHashMap::default(),
            canon_str: FxHashMap::default(),
            next_str: 0,
            bignat_id: FxHashMap::default(),
            canon_bignat: FxHashMap::default(),
            next_bignat: 0,
            kv_id: FxHashMap::default(),
            canon_kv: FxHashMap::default(),
            next_kv: 0,
            persist_start,
            persisted_expr_id,
            expr_id: FxHashMap::with_capacity_and_hasher(expr_cap.min(4096), Default::default()),
            canon_expr: FxHashMap::with_capacity_and_hasher(expr_cap, Default::default()),
            next_expr: 0,
            level_stack: Vec::with_capacity(16),
            expr_stack: Vec::with_capacity(256),
            name_chain: Vec::with_capacity(16),
        }
    }

    #[inline(always)]
    fn get_expr_id(&self, e: Expr) -> Option<u32> {
        if let Some(off) = e.0.checked_sub(self.persist_start)
            && let Some(&v) = self.persisted_expr_id.get(off as usize)
        {
            return (v != u32::MAX).then_some(v);
        }
        self.expr_id.get(&e).copied()
    }

    #[inline(always)]
    fn set_expr_id(&mut self, e: Expr, id: u32) {
        debug_assert_ne!(id, u32::MAX);
        if let Some(off) = e.0.checked_sub(self.persist_start)
            && let Some(slot) = self.persisted_expr_id.get_mut(off as usize)
        {
            *slot = id;
            return;
        }
        self.expr_id.insert(e, id);
    }

    fn name_id(&mut self, h: &mut BufHasher, n: Name) -> u32 {
        if let Some(&id) = self.name_id.get(&n) {
            return id;
        }
        self.name_chain.clear();
        let mut cur = n;
        let mut pre_id = loop {
            if let Some(&id) = self.name_id.get(&cur) {
                break id;
            }
            self.name_chain.push(cur);
            cur = self.st.names.prefix(cur);
        };
        while let Some(c) = self.name_chain.pop() {
            let id = self.next_name;
            self.next_name += 1;
            self.name_id.insert(c, id);
            match self.st.names.part(c) {
                Part::Str(s) => {
                    let bytes = self.st.names.sym_str(s).as_bytes();
                    let mut hdr = [0u8; 14];
                    hdr[0] = STREAM_NAME;
                    hdr[1..5].copy_from_slice(&pre_id.to_le_bytes());
                    hdr[5] = 1;
                    hdr[6..14].copy_from_slice(&(bytes.len() as u64).to_le_bytes());
                    h.update(&hdr);
                    h.update(bytes);
                }
                Part::Num(k) => {
                    let mut hdr = [0u8; 14];
                    hdr[0] = STREAM_NAME;
                    hdr[1..5].copy_from_slice(&pre_id.to_le_bytes());
                    hdr[5] = 2;
                    hdr[6..14].copy_from_slice(&k.to_le_bytes());
                    h.update(&hdr);
                }
            }
            pre_id = id;
        }
        pre_id
    }

    fn binder_id(&mut self, h: &mut BufHasher, n: Name) -> (u8, u32) {
        if self.st.names.has_macro_scopes(n) {
            (1, self.name_id(h, self.st.names.erase_macro_scopes(n)))
        } else {
            (0, self.name_id(h, n))
        }
    }

    fn level_id(&mut self, h: &mut BufHasher, l: Level) -> u32 {
        if let Some(&id) = self.level_id.get(&l) {
            return id;
        }
        self.level_stack.clear();
        self.level_stack.push((l, false));
        while let Some((x, ready)) = self.level_stack.pop() {
            if self.level_id.contains_key(&x) {
                continue;
            }
            let node = self.st.lv.get(x);
            if !ready {
                match node {
                    LNode::Succ(a) => {
                        self.level_stack.push((x, true));
                        self.level_stack.push((a, false));
                        continue;
                    }
                    LNode::Max(a, b) | LNode::IMax(a, b) => {
                        self.level_stack.push((x, true));
                        self.level_stack.push((b, false));
                        self.level_stack.push((a, false));
                        continue;
                    }
                    LNode::Zero | LNode::Param(_) => {}
                    LNode::MVar(_) => panic!("a module's output mentions a universe metavariable"),
                }
            }
            let key = match node {
                LNode::Zero => unreachable!("zero is pre-seeded"),
                LNode::Succ(a) => CanonLevel::Succ(self.level_id[&a]),
                LNode::Max(a, b) => CanonLevel::Max(self.level_id[&a], self.level_id[&b]),
                LNode::IMax(a, b) => CanonLevel::IMax(self.level_id[&a], self.level_id[&b]),
                LNode::Param(n) => CanonLevel::Param(self.name_id(h, n)),
                LNode::MVar(_) => unreachable!(),
            };
            let id = if let Some(&existing) = self.canon_level.get(&key) {
                existing
            } else {
                let id = self.next_level;
                self.next_level += 1;
                self.canon_level.insert(key, id);
                match key {
                    CanonLevel::Succ(a) => {
                        let mut b = [0u8; 6];
                        b[0] = STREAM_LEVEL;
                        b[1] = 1;
                        b[2..6].copy_from_slice(&a.to_le_bytes());
                        h.update(&b);
                    }
                    CanonLevel::Max(a, b_id) => {
                        let mut b = [0u8; 10];
                        b[0] = STREAM_LEVEL;
                        b[1] = 2;
                        b[2..6].copy_from_slice(&a.to_le_bytes());
                        b[6..10].copy_from_slice(&b_id.to_le_bytes());
                        h.update(&b);
                    }
                    CanonLevel::IMax(a, b_id) => {
                        let mut b = [0u8; 10];
                        b[0] = STREAM_LEVEL;
                        b[1] = 3;
                        b[2..6].copy_from_slice(&a.to_le_bytes());
                        b[6..10].copy_from_slice(&b_id.to_le_bytes());
                        h.update(&b);
                    }
                    CanonLevel::Param(nid) => {
                        let mut b = [0u8; 6];
                        b[0] = STREAM_LEVEL;
                        b[1] = 4;
                        b[2..6].copy_from_slice(&nid.to_le_bytes());
                        h.update(&b);
                    }
                }
                id
            };
            self.level_id.insert(x, id);
        }
        self.level_id[&l]
    }

    fn levels_id(&mut self, h: &mut BufHasher, us: Levels) -> u32 {
        if let Some(&id) = self.levels_id.get(&us) {
            return id;
        }
        let ls = self.st.lv.list_get(us);
        if ls.is_empty() {
            self.levels_id.insert(us, 0);
            return 0;
        }
        let mut ids: SmallVec<[u32; 4]> = SmallVec::with_capacity(ls.len());
        for &l in ls {
            ids.push(self.level_id(h, l));
        }
        let id = if let Some(&existing) = self.canon_levels.get(&ids) {
            existing
        } else {
            let id = self.next_levels;
            self.next_levels += 1;
            h.update(&[STREAM_LEVELS]);
            h.update(&(ids.len() as u64).to_le_bytes());
            for &lid in &ids {
                h.update(&lid.to_le_bytes());
            }
            self.canon_levels.insert(ids, id);
            id
        };
        self.levels_id.insert(us, id);
        id
    }

    fn str_id(&mut self, h: &mut BufHasher, idx: u32) -> u32 {
        if let Some(&id) = self.str_id.get(&idx) {
            return id;
        }
        let s: &'a str = &self.st.ex.strs[idx as usize];
        let id = if let Some(&existing) = self.canon_str.get(s) {
            existing
        } else {
            let id = self.next_str;
            self.next_str += 1;
            self.canon_str.insert(s, id);
            h.update(&[STREAM_STR]);
            h.update(&(s.len() as u64).to_le_bytes());
            h.update(s.as_bytes());
            id
        };
        self.str_id.insert(idx, id);
        id
    }

    fn bignat_id(&mut self, h: &mut BufHasher, idx: u32) -> u32 {
        if let Some(&id) = self.bignat_id.get(&idx) {
            return id;
        }
        let n = &self.st.ex.bignats[idx as usize];
        let id = if let Some(&existing) = self.canon_bignat.get(n) {
            existing
        } else {
            let id = self.next_bignat;
            self.next_bignat += 1;
            self.canon_bignat.insert(n, id);
            let bs = n.to_bytes_le();
            h.update(&[STREAM_BIGNAT]);
            h.update(&(bs.len() as u64).to_le_bytes());
            h.update(&bs);
            id
        };
        self.bignat_id.insert(idx, id);
        id
    }

    fn kv_id(&mut self, h: &mut BufHasher, kv: KV) -> u32 {
        if let Some(&id) = self.kv_id.get(&kv) {
            return id;
        }
        let entries = &self.st.ex.kvs[kv.0 as usize];
        let mut encoded = Vec::with_capacity(8 + entries.len() * 16);
        encoded.extend_from_slice(&(entries.len() as u64).to_le_bytes());
        for (k, v) in entries.iter() {
            let kh = self.name_id(h, *k);
            encoded.extend_from_slice(&kh.to_le_bytes());
            match v {
                KVal::Str(s) => {
                    encoded.push(0);
                    encoded.extend_from_slice(&(s.len() as u64).to_le_bytes());
                    encoded.extend_from_slice(s.as_bytes());
                }
                KVal::Bool(b) => {
                    encoded.push(1);
                    encoded.push(u8::from(*b));
                }
                KVal::Name(n) => {
                    let nh = self.name_id(h, *n);
                    encoded.push(2);
                    encoded.extend_from_slice(&nh.to_le_bytes());
                }
                KVal::Nat(x) => {
                    let bs = x.to_bytes_le();
                    encoded.push(3);
                    encoded.extend_from_slice(&(bs.len() as u64).to_le_bytes());
                    encoded.extend_from_slice(&bs);
                }
                KVal::Int(x) => {
                    let bs = x.magnitude().to_bytes_le();
                    encoded.push(4);
                    encoded.push(u8::from(x.sign() == Sign::Minus));
                    encoded.extend_from_slice(&(bs.len() as u64).to_le_bytes());
                    encoded.extend_from_slice(&bs);
                }
                KVal::Syntax(s) => {
                    let bs = bincode::serialize(s).expect("serialize syntax");
                    encoded.push(5);
                    encoded.extend_from_slice(&(bs.len() as u64).to_le_bytes());
                    encoded.extend_from_slice(&bs);
                }
            }
        }
        let id = if let Some(&existing) = self.canon_kv.get(&encoded) {
            existing
        } else {
            let id = self.next_kv;
            self.next_kv += 1;
            h.update(&[STREAM_KV]);
            h.update(&(encoded.len() as u64).to_le_bytes());
            h.update(&encoded);
            self.canon_kv.insert(encoded, id);
            id
        };
        self.kv_id.insert(kv, id);
        id
    }

    fn expr_id(&mut self, h: &mut BufHasher, e: Expr) -> u32 {
        if let Some(id) = self.get_expr_id(e) {
            return id;
        }
        self.expr_stack.clear();
        self.expr_stack.push((e, false));
        while let Some((x, ready)) = self.expr_stack.pop() {
            if !ready && self.get_expr_id(x).is_some() {
                continue;
            }
            let node = self.st.ex.get(x);
            let key = if !ready {
                match node {
                    E::BVar(i) => CanonExpr::BVar(i),
                    E::Sort(l) => CanonExpr::Sort(self.level_id(h, l)),
                    E::Const(n, us) => {
                        let nid = self.name_id(h, n);
                        let lid = self.levels_id(h, us);
                        CanonExpr::Const(nid, lid)
                    }
                    E::App(f, a) => match (self.get_expr_id(f), self.get_expr_id(a)) {
                        (Some(fid), Some(aid)) => CanonExpr::App(fid, aid),
                        (fid, aid) => {
                            self.expr_stack.push((x, true));
                            if aid.is_none() {
                                self.expr_stack.push((a, false));
                            }
                            if fid.is_none() {
                                self.expr_stack.push((f, false));
                            }
                            continue;
                        }
                    },
                    E::Lam(n, bi, t, b) => match (self.get_expr_id(t), self.get_expr_id(b)) {
                        (Some(tid), Some(bid)) => {
                            let (hyg, nid) = self.binder_id(h, n);
                            CanonExpr::Lam(hyg, bi.code(), nid, tid, bid)
                        }
                        (tid, bid) => {
                            self.expr_stack.push((x, true));
                            if bid.is_none() {
                                self.expr_stack.push((b, false));
                            }
                            if tid.is_none() {
                                self.expr_stack.push((t, false));
                            }
                            continue;
                        }
                    },
                    E::Pi(n, bi, t, b) => match (self.get_expr_id(t), self.get_expr_id(b)) {
                        (Some(tid), Some(bid)) => {
                            let (hyg, nid) = self.binder_id(h, n);
                            CanonExpr::Pi(hyg, bi.code(), nid, tid, bid)
                        }
                        (tid, bid) => {
                            self.expr_stack.push((x, true));
                            if bid.is_none() {
                                self.expr_stack.push((b, false));
                            }
                            if tid.is_none() {
                                self.expr_stack.push((t, false));
                            }
                            continue;
                        }
                    },
                    E::Let(n, t, v, b, nd) => match (self.get_expr_id(t), self.get_expr_id(v), self.get_expr_id(b)) {
                        (Some(tid), Some(vid), Some(bid)) => {
                            let (hyg, nid) = self.binder_id(h, n);
                            CanonExpr::Let(hyg, u8::from(nd), nid, tid, vid, bid)
                        }
                        (tid, vid, bid) => {
                            self.expr_stack.push((x, true));
                            if bid.is_none() {
                                self.expr_stack.push((b, false));
                            }
                            if vid.is_none() {
                                self.expr_stack.push((v, false));
                            }
                            if tid.is_none() {
                                self.expr_stack.push((t, false));
                            }
                            continue;
                        }
                    },
                    E::Nat(k) => CanonExpr::Nat(k),
                    E::BigNat(i) => CanonExpr::BigNat(self.bignat_id(h, i)),
                    E::Str(i) => CanonExpr::Str(self.str_id(h, i)),
                    E::Proj(s, idx, y) => {
                        if let Some(yid) = self.get_expr_id(y) {
                            let sid = self.name_id(h, s);
                            match idx {
                                ProjIndex::Small(i) => CanonExpr::ProjSmall(sid, i, yid),
                                ProjIndex::Big(i) => CanonExpr::ProjBig(sid, self.bignat_id(h, i), yid),
                            }
                        } else {
                            self.expr_stack.push((x, true));
                            self.expr_stack.push((y, false));
                            continue;
                        }
                    }
                    E::MData(kv, y) => {
                        if let Some(yid) = self.get_expr_id(y) {
                            let kvid = self.kv_id(h, kv);
                            CanonExpr::MData(kvid, yid)
                        } else {
                            self.expr_stack.push((x, true));
                            self.expr_stack.push((y, false));
                            continue;
                        }
                    }
                    E::FVar(_) | E::MVar(_) => panic!("a module's output mentions a free variable or a metavariable"),
                }
            } else {
                match node {
                    E::App(f, a) => CanonExpr::App(self.get_expr_id(f).unwrap(), self.get_expr_id(a).unwrap()),
                    E::Lam(n, bi, t, b) => {
                        let (hyg, nid) = self.binder_id(h, n);
                        CanonExpr::Lam(hyg, bi.code(), nid, self.get_expr_id(t).unwrap(), self.get_expr_id(b).unwrap())
                    }
                    E::Pi(n, bi, t, b) => {
                        let (hyg, nid) = self.binder_id(h, n);
                        CanonExpr::Pi(hyg, bi.code(), nid, self.get_expr_id(t).unwrap(), self.get_expr_id(b).unwrap())
                    }
                    E::Let(n, t, v, b, nd) => {
                        let (hyg, nid) = self.binder_id(h, n);
                        CanonExpr::Let(
                            hyg,
                            u8::from(nd),
                            nid,
                            self.get_expr_id(t).unwrap(),
                            self.get_expr_id(v).unwrap(),
                            self.get_expr_id(b).unwrap(),
                        )
                    }
                    E::Proj(s, idx, y) => {
                        let sid = self.name_id(h, s);
                        let yid = self.get_expr_id(y).unwrap();
                        match idx {
                            ProjIndex::Small(i) => CanonExpr::ProjSmall(sid, i, yid),
                            ProjIndex::Big(i) => CanonExpr::ProjBig(sid, self.bignat_id(h, i), yid),
                        }
                    }
                    E::MData(kv, y) => {
                        let kvid = self.kv_id(h, kv);
                        CanonExpr::MData(kvid, self.get_expr_id(y).unwrap())
                    }
                    _ => unreachable!("only compound nodes push ready frames"),
                }
            };
            let id = match self.canon_expr.entry(key) {
                std::collections::hash_map::Entry::Occupied(ent) => *ent.get(),
                std::collections::hash_map::Entry::Vacant(ent) => {
                    let id = self.next_expr;
                    self.next_expr += 1;
                    ent.insert(id);
                    let mut buf = [0u8; 20];
                    buf[0] = STREAM_EXPR;
                    let len = match key {
                        CanonExpr::BVar(i) => {
                            buf[1] = 0;
                            buf[2..6].copy_from_slice(&i.to_le_bytes());
                            6
                        }
                        CanonExpr::Sort(l) => {
                            buf[1] = 1;
                            buf[2..6].copy_from_slice(&l.to_le_bytes());
                            6
                        }
                        CanonExpr::Const(n, ls) => {
                            buf[1] = 2;
                            buf[2..6].copy_from_slice(&n.to_le_bytes());
                            buf[6..10].copy_from_slice(&ls.to_le_bytes());
                            10
                        }
                        CanonExpr::App(f, a) => {
                            buf[1] = 3;
                            buf[2..6].copy_from_slice(&f.to_le_bytes());
                            buf[6..10].copy_from_slice(&a.to_le_bytes());
                            10
                        }
                        CanonExpr::Lam(hyg, bi, n, t, b) => {
                            buf[1] = 4;
                            buf[2] = hyg;
                            buf[3] = bi;
                            buf[4..8].copy_from_slice(&n.to_le_bytes());
                            buf[8..12].copy_from_slice(&t.to_le_bytes());
                            buf[12..16].copy_from_slice(&b.to_le_bytes());
                            16
                        }
                        CanonExpr::Pi(hyg, bi, n, t, b) => {
                            buf[1] = 5;
                            buf[2] = hyg;
                            buf[3] = bi;
                            buf[4..8].copy_from_slice(&n.to_le_bytes());
                            buf[8..12].copy_from_slice(&t.to_le_bytes());
                            buf[12..16].copy_from_slice(&b.to_le_bytes());
                            16
                        }
                        CanonExpr::Let(hyg, nd, n, t, v, b) => {
                            buf[1] = 6;
                            buf[2] = hyg;
                            buf[3] = nd;
                            buf[4..8].copy_from_slice(&n.to_le_bytes());
                            buf[8..12].copy_from_slice(&t.to_le_bytes());
                            buf[12..16].copy_from_slice(&v.to_le_bytes());
                            buf[16..20].copy_from_slice(&b.to_le_bytes());
                            20
                        }
                        CanonExpr::Nat(k) => {
                            buf[1] = 7;
                            buf[2..10].copy_from_slice(&k.to_le_bytes());
                            10
                        }
                        CanonExpr::BigNat(bi) => {
                            buf[1] = 8;
                            buf[2..6].copy_from_slice(&bi.to_le_bytes());
                            6
                        }
                        CanonExpr::Str(si) => {
                            buf[1] = 9;
                            buf[2..6].copy_from_slice(&si.to_le_bytes());
                            6
                        }
                        CanonExpr::ProjSmall(s, idx, y) => {
                            buf[1] = 10;
                            buf[2..6].copy_from_slice(&s.to_le_bytes());
                            buf[6..10].copy_from_slice(&idx.to_le_bytes());
                            buf[10..14].copy_from_slice(&y.to_le_bytes());
                            14
                        }
                        CanonExpr::ProjBig(s, bi, y) => {
                            buf[1] = 11;
                            buf[2..6].copy_from_slice(&s.to_le_bytes());
                            buf[6..10].copy_from_slice(&bi.to_le_bytes());
                            buf[10..14].copy_from_slice(&y.to_le_bytes());
                            14
                        }
                        CanonExpr::MData(kv, y) => {
                            buf[1] = 12;
                            buf[2..6].copy_from_slice(&kv.to_le_bytes());
                            buf[6..10].copy_from_slice(&y.to_le_bytes());
                            10
                        }
                    };
                    h.update(&buf[..len]);
                    id
                }
            };
            self.set_expr_id(x, id);
        }
        self.get_expr_id(e).unwrap()
    }

    fn resolve_name_slice(&mut self, h: &mut BufHasher, ns: &[Name]) -> SmallVec<[u32; 8]> {
        let mut ids: SmallVec<[u32; 8]> = SmallVec::with_capacity(ns.len());
        for &n in ns {
            ids.push(self.name_id(h, n));
        }
        ids
    }

    fn write_u32_slice(h: &mut BufHasher, ids: &[u32]) {
        h.update(&(ids.len() as u64).to_le_bytes());
        for &id in ids {
            h.update(&id.to_le_bytes());
        }
    }

    fn resolve_block(&mut self, h: &mut BufHasher, b: &Block) -> Option<SmallVec<[u32; 8]>> {
        match b {
            Block::Alone => None,
            Block::Mutual(all) => Some(self.resolve_name_slice(h, all)),
        }
    }

    fn write_block(h: &mut BufHasher, b: &Option<SmallVec<[u32; 8]>>) {
        match b {
            None => h.update(&[0]),
            Some(ids) => {
                h.update(&[1]);
                Self::write_u32_slice(h, ids);
            }
        }
    }

    fn hash_fixed_params(h: &mut BufHasher, perms: &[Vec<Option<u32>>], rev_deps: &[Vec<Vec<u32>>]) {
        h.update(&(perms.len() as u64).to_le_bytes());
        for perm in perms {
            h.update(&(perm.len() as u64).to_le_bytes());
            for k in perm {
                h.update(&k.map_or(0u32, |k| k + 1).to_le_bytes());
            }
        }
        h.update(&(rev_deps.len() as u64).to_le_bytes());
        for deps in rev_deps {
            h.update(&(deps.len() as u64).to_le_bytes());
            for dep in deps {
                h.update(&(dep.len() as u64).to_le_bytes());
                for &k in dep {
                    h.update(&k.to_le_bytes());
                }
            }
        }
    }

    /// Hash `consts` into a prefix-free stream of self-delimiting records (`STREAM_NAME`..`STREAM_EXPR` = `1..=7`
    /// followed by one `STREAM_CONST` = `8` record per constant after all of that constant's IDs are resolved).
    fn hash_consts(&mut self, env: &Env, consts: &[(&Const, bool)], as_is: &FxHashSet<Name>) -> Hash {
        enum ResolvedBody {
            Axiom,
            Def { partial: bool, hints: Hints, vid: u32, block: Option<SmallVec<[u32; 8]>> },
            Thm { vid: u32, block: Option<SmallVec<[u32; 8]>> },
            Opaque { vid: u32, block: Option<SmallVec<[u32; 8]>> },
            Quot(u8),
            Induct {
                is_rec: bool,
                reflexive: bool,
                nparams: u32,
                nindices: u32,
                nnested: u32,
                all: SmallVec<[u32; 8]>,
                ctors: SmallVec<[u32; 8]>,
            },
            Ctor { iid: u32, cidx: u32, nparams: u32, nfields: u32 },
            Rec {
                k: bool,
                nparams: u32,
                nindices: u32,
                nmotives: u32,
                nminors: u32,
                all: SmallVec<[u32; 8]>,
                rules: SmallVec<[(u32, u32, u32); 4]>,
            },
        }
        struct ResolvedWf<'b> {
            lparams: SmallVec<[u32; 8]>,
            ty_id: u32,
            val_id: u32,
            decl_names: SmallVec<[u32; 8]>,
            non_rec_id: u32,
            num_fixed: u32,
            perms: &'b [Vec<Option<u32>>],
            rev_deps: &'b [Vec<Vec<u32>>],
        }
        struct ResolvedStructural<'b> {
            lparams: SmallVec<[u32; 8]>,
            ty_id: u32,
            val_id: u32,
            decl_names: SmallVec<[u32; 8]>,
            rec_arg_pos: u32,
            num_fixed: u32,
            perms: &'b [Vec<Option<u32>>],
            rev_deps: &'b [Vec<Vec<u32>>],
        }

        static H: std::sync::LazyLock<blake3::Hasher> =
            std::sync::LazyLock::new(|| blake3::Hasher::new_derive_key("leap interface public consts v2"));
        let mut h = BufHasher::new(H.clone());
        h.update(&(consts.len() as u64).to_le_bytes());
        for &(c, as_axiom) in consts {
            // 1. Resolve every referenced ID first so only definition records (tags 1..=7) are emitted here.
            let nid = self.name_id(&mut h, c.name);
            let ty_id = self.expr_id(&mut h, c.ty);
            let lparam_ids = self.resolve_name_slice(&mut h, &c.lparams);
            let unsafe_ = if as_axiom { c.exported_axiom_unsafe() } else { c.unsafe_ };
            let body = if as_axiom {
                ResolvedBody::Axiom
            } else {
                match &c.kind {
                    Kind::Axiom => ResolvedBody::Axiom,
                    Kind::Def { value, hints, all, partial } => {
                        let vid = self.expr_id(&mut h, *value);
                        let block = self.resolve_block(&mut h, all);
                        ResolvedBody::Def { partial: *partial, hints: *hints, vid, block }
                    }
                    Kind::Thm { value, all } => {
                        let vid = self.expr_id(&mut h, env.thm_value(self.st, value).expect("completed theorem in artifact"));
                        let block = self.resolve_block(&mut h, all);
                        ResolvedBody::Thm { vid, block }
                    }
                    Kind::Opaque { value, all } => {
                        let vid = self.expr_id(&mut h, *value);
                        let block = self.resolve_block(&mut h, all);
                        ResolvedBody::Opaque { vid, block }
                    }
                    Kind::Quot(k) => ResolvedBody::Quot(*k),
                    Kind::Induct { nparams, nindices, all, ctors, is_rec, reflexive, nnested } => {
                        let all = self.resolve_name_slice(&mut h, all);
                        let ctors = self.resolve_name_slice(&mut h, ctors);
                        ResolvedBody::Induct {
                            is_rec: *is_rec,
                            reflexive: *reflexive,
                            nparams: *nparams,
                            nindices: *nindices,
                            nnested: *nnested,
                            all,
                            ctors,
                        }
                    }
                    Kind::Ctor { induct, cidx, nparams, nfields } => {
                        let iid = self.name_id(&mut h, *induct);
                        ResolvedBody::Ctor { iid, cidx: *cidx, nparams: *nparams, nfields: *nfields }
                    }
                    Kind::Rec { all, nparams, nindices, nmotives, nminors, rules, k } => {
                        let all = self.resolve_name_slice(&mut h, all);
                        let mut resolved_rules: SmallVec<[(u32, u32, u32); 4]> = SmallVec::with_capacity(rules.len());
                        for r in rules {
                            let cid = self.name_id(&mut h, r.ctor);
                            let rid = self.expr_id(&mut h, r.rhs);
                            resolved_rules.push((cid, r.nfields, rid));
                        }
                        ResolvedBody::Rec {
                            k: *k,
                            nparams: *nparams,
                            nindices: *nindices,
                            nmotives: *nmotives,
                            nminors: *nminors,
                            all,
                            rules: resolved_rules,
                        }
                    }
                }
            };
            let include_eqns = as_is.contains(&c.name);
            let resolved_wf = if include_eqns {
                env.wf_get(self.st, c.name).map(|info| {
                    let ty_id = self.expr_id(&mut h, info.ty);
                    let val_id = self.expr_id(&mut h, info.value);
                    let non_rec_id = self.name_id(&mut h, info.non_rec);
                    let lparams = self.resolve_name_slice(&mut h, &info.lparams);
                    let decl_names = self.resolve_name_slice(&mut h, &info.decl_names);
                    ResolvedWf {
                        lparams,
                        ty_id,
                        val_id,
                        decl_names,
                        non_rec_id,
                        num_fixed: info.num_fixed,
                        perms: &info.perms,
                        rev_deps: &info.rev_deps,
                    }
                })
            } else {
                None
            };
            let resolved_structural = if include_eqns {
                env.structural_get(self.st, c.name).map(|info| {
                    let ty_id = self.expr_id(&mut h, info.ty);
                    let val_id = self.expr_id(&mut h, info.value);
                    let lparams = self.resolve_name_slice(&mut h, &info.lparams);
                    let decl_names = self.resolve_name_slice(&mut h, &info.decl_names);
                    ResolvedStructural {
                        lparams,
                        ty_id,
                        val_id,
                        decl_names,
                        rec_arg_pos: info.rec_arg_pos,
                        num_fixed: info.num_fixed,
                        perms: &info.perms,
                        rev_deps: &info.rev_deps,
                    }
                })
            } else {
                None
            };

            // 2. Emit one self-delimiting `STREAM_CONST` record with no interleaved definition records.
            h.update(&[STREAM_CONST]);
            h.update(&nid.to_le_bytes());
            Self::write_u32_slice(&mut h, &lparam_ids);
            h.update(&ty_id.to_le_bytes());
            h.update(&[u8::from(unsafe_)]);
            match &body {
                ResolvedBody::Axiom => h.update(&[0]),
                ResolvedBody::Def { partial, hints, vid, block } => {
                    h.update(&[1, u8::from(*partial)]);
                    match *hints {
                        Hints::Opaque => h.update(&[0]),
                        Hints::Abbrev => h.update(&[1]),
                        Hints::Regular(height) => {
                            h.update(&[2]);
                            h.update(&height.to_le_bytes());
                        }
                    }
                    h.update(&vid.to_le_bytes());
                    Self::write_block(&mut h, block);
                }
                ResolvedBody::Thm { vid, block } => {
                    h.update(&[2]);
                    h.update(&vid.to_le_bytes());
                    Self::write_block(&mut h, block);
                }
                ResolvedBody::Opaque { vid, block } => {
                    h.update(&[3]);
                    h.update(&vid.to_le_bytes());
                    Self::write_block(&mut h, block);
                }
                ResolvedBody::Quot(k) => h.update(&[4, *k]),
                ResolvedBody::Induct { is_rec, reflexive, nparams, nindices, nnested, all, ctors } => {
                    h.update(&[5, u8::from(*is_rec), u8::from(*reflexive)]);
                    h.update(&nparams.to_le_bytes());
                    h.update(&nindices.to_le_bytes());
                    h.update(&nnested.to_le_bytes());
                    Self::write_u32_slice(&mut h, all);
                    Self::write_u32_slice(&mut h, ctors);
                }
                ResolvedBody::Ctor { iid, cidx, nparams, nfields } => {
                    h.update(&[6]);
                    h.update(&iid.to_le_bytes());
                    h.update(&cidx.to_le_bytes());
                    h.update(&nparams.to_le_bytes());
                    h.update(&nfields.to_le_bytes());
                }
                ResolvedBody::Rec { k, nparams, nindices, nmotives, nminors, all, rules } => {
                    h.update(&[7, u8::from(*k)]);
                    h.update(&nparams.to_le_bytes());
                    h.update(&nindices.to_le_bytes());
                    h.update(&nmotives.to_le_bytes());
                    h.update(&nminors.to_le_bytes());
                    Self::write_u32_slice(&mut h, all);
                    h.update(&(rules.len() as u64).to_le_bytes());
                    for &(cid, nfields, rid) in rules {
                        h.update(&cid.to_le_bytes());
                        h.update(&nfields.to_le_bytes());
                        h.update(&rid.to_le_bytes());
                    }
                }
            }
            if !include_eqns {
                h.update(&[0]);
            } else {
                h.update(&[1]);
                if let Some(wf) = resolved_wf {
                    h.update(&[1]);
                    Self::write_u32_slice(&mut h, &wf.lparams);
                    h.update(&wf.ty_id.to_le_bytes());
                    h.update(&wf.val_id.to_le_bytes());
                    Self::write_u32_slice(&mut h, &wf.decl_names);
                    h.update(&wf.non_rec_id.to_le_bytes());
                    h.update(&wf.num_fixed.to_le_bytes());
                    Self::hash_fixed_params(&mut h, wf.perms, wf.rev_deps);
                } else {
                    h.update(&[0]);
                }
                if let Some(st) = resolved_structural {
                    h.update(&[1]);
                    Self::write_u32_slice(&mut h, &st.lparams);
                    h.update(&st.ty_id.to_le_bytes());
                    h.update(&st.val_id.to_le_bytes());
                    Self::write_u32_slice(&mut h, &st.decl_names);
                    h.update(&st.rec_arg_pos.to_le_bytes());
                    h.update(&st.num_fixed.to_le_bytes());
                    Self::hash_fixed_params(&mut h, st.perms, st.rev_deps);
                } else {
                    h.update(&[0]);
                }
            }
        }
        h.finalize()
    }
}

/// Bucket classification for canonicalizing public records across `StandIn` (per-extension hash-map iteration) and
/// `Built` (elaboration order): ordered kinds keep exact relative order within their bucket, `Reducibility` keeps
/// per-declaration order while sorting distinct declarations canonically, and map/set-backed kinds are sorted
/// canonically (with set-backed duplicates collapsed).
enum RecordBucketKind {
    Ordered(usize),
    Reducibility,
    UnorderedMap(usize),
    UnorderedSet(usize),
}

const ORDERED_BUCKETS: usize = 22;
const MAP_BUCKETS: usize = 13;
const SET_BUCKETS: usize = 3;

fn classify_record(r: &Record) -> RecordBucketKind {
    match r {
        Record::SimpThm { .. } => RecordBucketKind::Ordered(0),
        Record::SimpUnfold { .. } => RecordBucketKind::Ordered(1),
        Record::SimpUnfoldThms { .. } => RecordBucketKind::Ordered(2),
        Record::Simproc { .. } => RecordBucketKind::Ordered(3),
        Record::Instance { .. } => RecordBucketKind::Ordered(4),
        Record::DefaultInstance { .. } => RecordBucketKind::Ordered(5),
        Record::Congr { .. } => RecordBucketKind::Ordered(6),
        Record::Ext { .. } => RecordBucketKind::Ordered(7),
        Record::Refl { .. } => RecordBucketKind::Ordered(8),
        Record::PartialFixpointMonotone { .. } => RecordBucketKind::Ordered(9),
        Record::Coe { .. } => RecordBucketKind::Ordered(10),
        Record::CustomEliminator { .. } => RecordBucketKind::Ordered(11),
        Record::UnificationHint { .. } => RecordBucketKind::Ordered(12),
        Record::Macro { .. } => RecordBucketKind::Ordered(13),
        Record::TermElab { .. } => RecordBucketKind::Ordered(14),
        Record::Alias { .. } => RecordBucketKind::Ordered(15),
        Record::GrindSymbolPrio { .. } => RecordBucketKind::Ordered(16),
        Record::GrindEmatch { .. } => RecordBucketKind::Ordered(17),
        Record::GrindExt { .. } => RecordBucketKind::Ordered(18),
        Record::GrindCases { .. } => RecordBucketKind::Ordered(19),
        Record::GrindInj { .. } => RecordBucketKind::Ordered(20),
        Record::GrindFunCC { .. } => RecordBucketKind::Ordered(21),
        Record::Reducibility { .. } => RecordBucketKind::Reducibility,
        Record::Class { .. } => RecordBucketKind::UnorderedMap(0),
        Record::Structure { .. } => RecordBucketKind::UnorderedMap(1),
        Record::AuxParentProjection { .. } => RecordBucketKind::UnorderedMap(2),
        Record::Projection { .. } => RecordBucketKind::UnorderedMap(3),
        Record::NoConfusion { .. } => RecordBucketKind::UnorderedMap(4),
        Record::SparseCasesOn { .. } => RecordBucketKind::UnorderedMap(5),
        Record::Matcher { .. } => RecordBucketKind::UnorderedMap(6),
        Record::CongrKinds { .. } => RecordBucketKind::UnorderedMap(7),
        Record::FunIndInfo { .. } => RecordBucketKind::UnorderedMap(8),
        Record::StructuralRec { .. } => RecordBucketKind::UnorderedMap(9),
        Record::NoIndex { .. } => RecordBucketKind::UnorderedMap(10),
        Record::DeprecatedArg { .. } => RecordBucketKind::UnorderedMap(11),
        Record::MethodSpecs { .. } => RecordBucketKind::UnorderedMap(12),
        Record::Tag(..) => RecordBucketKind::UnorderedSet(0),
        Record::ExtraModUse { .. } => RecordBucketKind::UnorderedSet(1),
        Record::IndirectModUse { .. } => RecordBucketKind::UnorderedSet(2),
        Record::DeclRanges { .. } => unreachable!("DeclRanges is filtered as private-only"),
    }
}

fn hash_public_records(names: &Names, records: &[Record], exported_names: &FxHashSet<Name>) -> Hash {
    let mut ordered: [Vec<&Record>; ORDERED_BUCKETS] = std::array::from_fn(|_| Vec::new());
    let mut reducibility: Vec<&Record> = Vec::new();
    let mut maps: [Vec<Vec<u8>>; MAP_BUCKETS] = std::array::from_fn(|_| Vec::new());
    let mut sets: [Vec<Vec<u8>>; SET_BUCKETS] = std::array::from_fn(|_| Vec::new());
    let mut single_enc = crate::record_bin::SingleEncoder::new(names);

    for r in records {
        if record_is_private_only(names, r, exported_names) {
            continue;
        }
        match classify_record(r) {
            RecordBucketKind::Ordered(i) => ordered[i].push(r),
            RecordBucketKind::Reducibility => reducibility.push(r),
            RecordBucketKind::UnorderedMap(i) => maps[i].push(single_enc.encode_one(r)),
            RecordBucketKind::UnorderedSet(i) => sets[i].push(single_enc.encode_one(r)),
        }
    }

    static H: std::sync::LazyLock<blake3::Hasher> =
        std::sync::LazyLock::new(|| blake3::Hasher::new_derive_key("leap interface public records v1"));
    let mut h = H.clone();
    for bucket in &ordered {
        let bytes = crate::record_bin::encode_refs(names, bucket);
        h.update(&(bytes.len() as u64).to_le_bytes());
        h.update(&bytes);
    }
    reducibility.sort_by(|a, b| match (a, b) {
        (Record::Reducibility { name: na, .. }, Record::Reducibility { name: nb, .. }) => cmp_name(names, *na, *nb),
        _ => unreachable!(),
    });
    let red_bytes = crate::record_bin::encode_refs(names, &reducibility);
    h.update(&(red_bytes.len() as u64).to_le_bytes());
    h.update(&red_bytes);

    for bucket in &mut maps {
        bucket.sort();
        h.update(&(bucket.len() as u64).to_le_bytes());
        for entry in bucket.iter() {
            h.update(&(entry.len() as u64).to_le_bytes());
            h.update(entry);
        }
    }
    for bucket in &mut sets {
        bucket.sort();
        bucket.dedup();
        h.update(&(bucket.len() as u64).to_le_bytes());
        for entry in bucket.iter() {
            h.update(&(entry.len() as u64).to_le_bytes());
            h.update(entry);
        }
    }
    *h.finalize().as_bytes()
}

/// Raw BLAKE3 hashes of the artifact sections computed while hashing `SelfDigests`, so
/// `artifact::store_refs_prehashed` does not hash the same payload buffers a second time.
#[derive(Clone, Copy, Debug)]
pub(crate) struct SectionHashes {
    pub(crate) constants: Hash,
    pub(crate) records: Hash,
    pub(crate) entries: Option<Hash>,
    pub(crate) cold_entries: Option<Hash>,
    pub(crate) ir: Option<Hash>,
}

/// Compute `(pub_hash, meta_hash, all_hash)` for a module.
#[cfg(test)]
pub(crate) fn compute_self_digests(input: &DigestInputs<'_>) -> SelfDigests {
    compute_self_digests_with_hashes(input).0
}

/// Compute `(pub_hash, meta_hash, all_hash, kernel_pub_hash)` and return the raw section hashes so
/// the artifact writer can reuse them without re-hashing.
pub(crate) fn compute_self_digests_with_hashes(input: &DigestInputs<'_>) -> (SelfDigests, SectionHashes) {
    let constants_hash = *blake3::hash(input.constants_bytes).as_bytes();
    let records_hash = *blake3::hash(input.records_bytes).as_bytes();
    static H: std::sync::LazyLock<blake3::Hasher> =
        std::sync::LazyLock::new(|| blake3::Hasher::new_derive_key("leap interface self all v1"));
    let mut all = H.clone();
    hash_header(&mut all, input.header, true);
    all.update(&constants_hash);
    all.update(&records_hash);
    all.update(blake3::hash(input.module_data_bytes).as_bytes());
    let (entries_hash, cold_entries_hash, ir_hash) = if let Some(r) = input.regions {
        all.update(&[1]);
        let eh = *blake3::hash(&r.entries.bytes).as_bytes();
        all.update(&eh);
        let ch = match &r.cold_entries {
            Some(c) => {
                all.update(&[1]);
                let h = *blake3::hash(&c.bytes).as_bytes();
                all.update(&h);
                Some(h)
            }
            None => {
                all.update(&[0]);
                None
            }
        };
        let ih = *blake3::hash(&r.ir.bytes).as_bytes();
        all.update(&ih);
        (Some(eh), ch, Some(ih))
    } else {
        all.update(&[0]);
        (None, None, None)
    };
    let hashes = SectionHashes {
        constants: constants_hash,
        records: records_hash,
        entries: entries_hash,
        cold_entries: cold_entries_hash,
        ir: ir_hash,
    };
    let all_hash = *all.finalize().as_bytes();

    let is_module = input.visibility.get("module").and_then(|v| v.as_bool()).unwrap_or(false);
    let has_unknown = input.visibility.get("unknown").and_then(|v| v.as_array()).is_some_and(|a| !a.is_empty());
    if !is_module || has_unknown {
        return (SelfDigests { pub_hash: all_hash, meta_hash: all_hash, all_hash, kernel_pub_hash: all_hash }, hashes);
    }

    // Classify every constant's export form from `visibility` without stringifying every constant name.
    let mut forms: FxHashMap<Name, Exported> = FxHashMap::default();
    for (key, form) in [("absent", Exported::Absent), ("axioms", Exported::Axiom)] {
        for n in input.visibility[key].as_array().into_iter().flatten() {
            if let Some(name) = lookup_name_json(&input.st.names, n) {
                forms.insert(name, form);
            }
        }
    }

    let mut public_consts: Vec<(&Const, bool)> = Vec::with_capacity(input.consts.len());
    let mut exported_names: FxHashSet<Name> = FxHashSet::default();
    let mut as_is_names: FxHashSet<Name> = FxHashSet::default();
    let mut public_axioms: Vec<(String, u8)> = Vec::new();
    for &c in input.consts {
        let form = forms.get(&c.name).copied().unwrap_or(Exported::AsIs);
        match form {
            Exported::Absent => {}
            Exported::Axiom => {
                exported_names.insert(c.name);
                public_axioms.push((crate::record::name_json(&input.st.names, c.name).to_string(), original_kind_tag(&c.kind)));
                public_consts.push((c, true));
            }
            Exported::AsIs => {
                exported_names.insert(c.name);
                as_is_names.insert(c.name);
                public_consts.push((c, false));
            }
        }
    }
    public_consts.sort_by(|a, b| cmp_name(&input.st.names, a.0.name, b.0.name));
    public_axioms.sort_by(|a, b| a.0.cmp(&b.0).then(a.1.cmp(&b.1)));

    let mut hasher = ConstHasher::new(input.st, public_consts.len());
    let public_consts_hash = hasher.hash_consts(input.env, &public_consts, &as_is_names);
    let public_records_hash = hash_public_records(&input.st.names, input.records, &exported_names);

    let public_parser = ParseModule {
        imports: input.parser.imports.clone(),
        entries: input
            .parser
            .entries
            .iter()
            .filter(|(_, e)| !parse_entry_is_private_only(&input.st.names, e, &exported_names))
            .cloned()
            .collect(),
    };
    let public_parser_json = super::equiv::parser_entries(&input.st.names, &public_parser);
    let public_parser_bytes = serde_json::to_vec(&public_parser_json).expect("public parser json");

    let mut public_recursion: Vec<String> = input
        .recursion
        .as_array()
        .into_iter()
        .flatten()
        .filter(|clique| {
            clique
                .get("structural")
                .or_else(|| clique.get("wf"))
                .and_then(|v| v.as_array())
                .is_some_and(|names| {
                    names.iter().any(|n| lookup_name_json(&input.st.names, n).is_some_and(|name| as_is_names.contains(&name)))
                })
        })
        .map(|clique| serde_json::to_string(clique).expect("public recursion clique json"))
        .collect();
    public_recursion.sort();
    let mut partial_axioms: Vec<String> = input
        .partial_axioms
        .iter()
        .map(|v| serde_json::to_string(v).expect("partial axiom json"))
        .collect();
    partial_axioms.sort();

    static H_PUB: std::sync::LazyLock<blake3::Hasher> =
        std::sync::LazyLock::new(|| blake3::Hasher::new_derive_key("leap interface self pub v2"));
    let mut pub_h = H_PUB.clone();
    hash_header(&mut pub_h, input.header, false);
    pub_h.update(&public_consts_hash);
    pub_h.update(&public_records_hash);
    pub_h.update(blake3::hash(&public_parser_bytes).as_bytes());
    hash_str_slice(&mut pub_h, &public_recursion);
    hash_str_slice(&mut pub_h, &partial_axioms);
    pub_h.update(&(public_axioms.len() as u64).to_le_bytes());
    for (name, orig_kind) in &public_axioms {
        pub_h.update(&(name.len() as u64).to_le_bytes());
        pub_h.update(name.as_bytes());
        pub_h.update(&[*orig_kind]);
    }
    if let Some(r) = input.regions {
        pub_h.update(&[1]);
        pub_h.update(&r.exported_entries_hash.expect("module exported_entries_hash"));
        pub_h.update(&r.exported_cold_entries_hash.expect("module exported_cold_entries_hash"));
    } else {
        pub_h.update(&[0]);
    }
    let pub_hash = *pub_h.finalize().as_bytes();

    static H_META: std::sync::LazyLock<blake3::Hasher> =
        std::sync::LazyLock::new(|| blake3::Hasher::new_derive_key("leap interface self meta v1"));
    let mut meta_h = H_META.clone();
    meta_h.update(&pub_hash);
    if let Some(r) = input.regions {
        meta_h.update(&[1]);
        meta_h.update(&ir_hash.expect("region ir_hash"));
        hash_str_slice(&mut meta_h, &r.ir_exts);
        hash_str_slice(&mut meta_h, &r.ir_decls);
    } else {
        meta_h.update(&[0]);
    }
    let meta_hash = *meta_h.finalize().as_bytes();
    let kernel_pub_hash = compute_kernel_pub_hash(input, &mut hasher, &pub_hash, &exported_names, &as_is_names);

    (SelfDigests { pub_hash, meta_hash, all_hash, kernel_pub_hash }, hashes)
}

fn collect_expr_consts(st: &Store, root: Expr, out: &mut FxHashSet<Name>, seen: &mut VisitedExprs) {
    let mut stack = vec![root];
    while let Some(e) = stack.pop() {
        if !seen.insert(e) {
            continue;
        }
        match st.get(e) {
            E::Const(n, _) => {
                out.insert(n);
            }
            E::Proj(s, _, y) => {
                out.insert(s);
                stack.push(y);
            }
            E::App(f, a) => {
                stack.push(f);
                stack.push(a);
            }
            E::Lam(_, _, t, b) | E::Pi(_, _, t, b) => {
                stack.push(t);
                stack.push(b);
            }
            E::Let(_, t, v, b, _) => {
                stack.push(t);
                stack.push(v);
                stack.push(b);
            }
            E::MData(_, y) => stack.push(y),
            E::BVar(_) | E::FVar(_) | E::MVar(_) | E::Sort(_) | E::Nat(_) | E::BigNat(_) | E::Str(_) => {}
        }
    }
}

fn is_external_axiom(st: &Store, env: &Env, n: Name) -> bool {
    env.get(st, n).is_some_and(|ec| matches!(ec.kind, crate::env::Kind::Axiom))
        || (st.names.prefix(n).is_anon() && st.names.last_str(n) == Some("sorryAx"))
}

const AXIOM_MASK_UNCOMPUTED: u32 = u32::MAX;

struct FastAxiomCollector<'a> {
    st: &'a Store,
    env: &'a Env,
    local_by_name: &'a FxHashMap<Name, &'a Const>,
    axiom_json: Vec<String>,
    name_mask: FxHashMap<Name, u32>,
    in_progress: FxHashSet<Name>,
    persist_start: u32,
    persisted_mask: Vec<u32>,
    other_mask: FxHashMap<Expr, u32>,
    stack: Vec<(Expr, bool)>,
}

impl<'a> FastAxiomCollector<'a> {
    #[inline(always)]
    fn get_mask(&self, e: Expr) -> Option<u32> {
        if let Some(off) = e.0.checked_sub(self.persist_start)
            && let Some(&v) = self.persisted_mask.get(off as usize)
        {
            return (v != AXIOM_MASK_UNCOMPUTED).then_some(v);
        }
        self.other_mask.get(&e).copied()
    }

    #[inline(always)]
    fn set_mask(&mut self, e: Expr, m: u32) {
        debug_assert_ne!(m, AXIOM_MASK_UNCOMPUTED);
        if let Some(off) = e.0.checked_sub(self.persist_start)
            && let Some(slot) = self.persisted_mask.get_mut(off as usize)
        {
            *slot = m;
            return;
        }
        self.other_mask.insert(e, m);
    }

    fn alloc_axiom_bit(&mut self, n: Name) -> Option<u32> {
        let bit = self.axiom_json.len();
        if bit >= 31 {
            return None;
        }
        self.axiom_json.push(crate::record::name_json(&self.st.names, n).to_string());
        let mask = 1u32 << bit;
        self.name_mask.insert(n, mask);
        Some(mask)
    }

    fn resolve_name(&mut self, n: Name, depth: usize) -> Option<u32> {
        if let Some(&m) = self.name_mask.get(&n) {
            return Some(m);
        }
        if let Some(&lc) = self.local_by_name.get(&n) {
            if matches!(lc.kind, crate::env::Kind::Axiom) {
                return self.alloc_axiom_bit(n);
            }
            if depth >= 1024 || !self.in_progress.insert(n) {
                return None;
            }
            let mut m = self.eval_expr(lc.ty, depth + 1)?;
            if let Some(val) = self.env.value(self.st, lc) {
                m |= self.eval_expr(val, depth + 1)?;
            }
            self.in_progress.remove(&n);
            self.name_mask.insert(n, m);
            Some(m)
        } else if is_external_axiom(self.st, self.env, n) {
            self.alloc_axiom_bit(n)
        } else {
            self.name_mask.insert(n, 0);
            Some(0)
        }
    }

    #[inline]
    fn try_immediate(&mut self, e: Expr, depth: usize) -> Option<Option<u32>> {
        if let Some(m) = self.get_mask(e) {
            return Some(Some(m));
        }
        match self.st.get(e) {
            E::BVar(_) | E::FVar(_) | E::MVar(_) | E::Sort(_) | E::Nat(_) | E::BigNat(_) | E::Str(_) => {
                if let Some(off) = e.0.checked_sub(self.persist_start)
                    && let Some(slot) = self.persisted_mask.get_mut(off as usize)
                {
                    *slot = 0;
                }
                Some(Some(0))
            }
            E::Const(n, _) => {
                let m = self.resolve_name(n, depth)?;
                if let Some(off) = e.0.checked_sub(self.persist_start)
                    && let Some(slot) = self.persisted_mask.get_mut(off as usize)
                {
                    *slot = m;
                }
                Some(Some(m))
            }
            _ => Some(None),
        }
    }

    fn eval_expr(&mut self, root: Expr, depth: usize) -> Option<u32> {
        if let Some(m) = self.try_immediate(root, depth)? {
            return Some(m);
        }
        let base = self.stack.len();
        self.stack.push((root, false));
        while self.stack.len() > base {
            let (e, ready) = self.stack.pop().unwrap();
            if !ready {
                if self.get_mask(e).is_some() {
                    continue;
                }
                match self.st.get(e) {
                    E::App(f, a) | E::Lam(_, _, f, a) | E::Pi(_, _, f, a) => {
                        let fm = self.try_immediate(f, depth)?;
                        let am = self.try_immediate(a, depth)?;
                        if let (Some(fm), Some(am)) = (fm, am) {
                            self.set_mask(e, fm | am);
                        } else {
                            self.stack.push((e, true));
                            if am.is_none() {
                                self.stack.push((a, false));
                            }
                            if fm.is_none() {
                                self.stack.push((f, false));
                            }
                        }
                    }
                    E::Let(_, t, v, b, _) => {
                        let tm = self.try_immediate(t, depth)?;
                        let vm = self.try_immediate(v, depth)?;
                        let bm = self.try_immediate(b, depth)?;
                        if let (Some(tm), Some(vm), Some(bm)) = (tm, vm, bm) {
                            self.set_mask(e, tm | vm | bm);
                        } else {
                            self.stack.push((e, true));
                            if bm.is_none() {
                                self.stack.push((b, false));
                            }
                            if vm.is_none() {
                                self.stack.push((v, false));
                            }
                            if tm.is_none() {
                                self.stack.push((t, false));
                            }
                        }
                    }
                    E::Proj(s, _, y) => {
                        let sm = self.resolve_name(s, depth)?;
                        if let Some(ym) = self.try_immediate(y, depth)? {
                            self.set_mask(e, sm | ym);
                        } else {
                            self.stack.push((e, true));
                            self.stack.push((y, false));
                        }
                    }
                    E::MData(_, y) => {
                        if let Some(ym) = self.try_immediate(y, depth)? {
                            self.set_mask(e, ym);
                        } else {
                            self.stack.push((e, true));
                            self.stack.push((y, false));
                        }
                    }
                    _ => unreachable!("try_immediate handles all leaf and Const nodes"),
                }
            } else {
                let m = match self.st.get(e) {
                    E::App(f, a) | E::Lam(_, _, f, a) | E::Pi(_, _, f, a) => {
                        let fm = self.try_immediate(f, depth)?.expect("child resolved before parent");
                        let am = self.try_immediate(a, depth)?.expect("child resolved before parent");
                        fm | am
                    }
                    E::Let(_, t, v, b, _) => {
                        let tm = self.try_immediate(t, depth)?.expect("child resolved before parent");
                        let vm = self.try_immediate(v, depth)?.expect("child resolved before parent");
                        let bm = self.try_immediate(b, depth)?.expect("child resolved before parent");
                        tm | vm | bm
                    }
                    E::Proj(s, _, y) => {
                        let sm = self.resolve_name(s, depth)?;
                        let ym = self.try_immediate(y, depth)?.expect("child resolved before parent");
                        sm | ym
                    }
                    E::MData(_, y) => self.try_immediate(y, depth)?.expect("child resolved before parent"),
                    _ => unreachable!("only compound nodes push ready frames"),
                };
                self.set_mask(e, m);
            }
        }
        Some(self.get_mask(root).expect("root resolved"))
    }
}

fn collect_thm_axioms_fast(
    st: &Store,
    env: &Env,
    consts: &[&Const],
    local_by_name: &FxHashMap<Name, &Const>,
    kernel_needed: &FxHashSet<Name>,
) -> Option<Vec<(String, Vec<String>)>> {
    let mut col = FastAxiomCollector {
        st,
        env,
        local_by_name,
        axiom_json: Vec::new(),
        name_mask: FxHashMap::with_capacity_and_hasher(consts.len().saturating_mul(4).max(32), Default::default()),
        in_progress: FxHashSet::default(),
        persist_start: st.ex.persist_start(),
        persisted_mask: vec![AXIOM_MASK_UNCOMPUTED; st.ex.persisted_len().min(2_000_000)],
        other_mask: FxHashMap::default(),
        stack: Vec::with_capacity(256),
    };
    let mut thm_axioms: Vec<(String, Vec<String>)> = Vec::new();
    for &c in consts {
        if !kernel_needed.contains(&c.name) || !matches!(c.kind, crate::env::Kind::Thm { .. }) {
            continue;
        }
        let mut bits = col.resolve_name(c.name, 0)?;
        let mut sorted: Vec<String> = Vec::with_capacity(bits.count_ones() as usize);
        while bits != 0 {
            let idx = bits.trailing_zeros() as usize;
            bits &= bits - 1;
            sorted.push(col.axiom_json[idx].clone());
        }
        sorted.sort();
        thm_axioms.push((crate::record::name_json(&st.names, c.name).to_string(), sorted));
    }
    Some(thm_axioms)
}

fn collect_thm_axioms_slow(
    st: &Store,
    env: &Env,
    consts: &[&Const],
    local_by_name: &FxHashMap<Name, &Const>,
    kernel_needed: &FxHashSet<Name>,
) -> Vec<(String, Vec<String>)> {
    let mut local_direct: FxHashMap<Name, (Vec<Name>, Vec<Name>)> = FxHashMap::default();
    let mut ext_is_axiom: FxHashMap<Name, bool> = FxHashMap::default();
    let mut axiom_json_cache: FxHashMap<Name, String> = FxHashMap::default();
    let mut thm_axioms: Vec<(String, Vec<String>)> = Vec::new();
    let mut seen = VisitedExprs::default();
    let mut refs = FxHashSet::default();
    for &c in consts {
        if !kernel_needed.contains(&c.name) || !matches!(c.kind, crate::env::Kind::Thm { .. }) {
            continue;
        }
        let mut seen_local: FxHashSet<Name> = FxHashSet::default();
        let mut work = vec![c.name];
        let mut found: FxHashSet<Name> = FxHashSet::default();
        while let Some(cur) = work.pop() {
            if !seen_local.insert(cur) {
                continue;
            }
            if let Some(&lc) = local_by_name.get(&cur) {
                if matches!(lc.kind, crate::env::Kind::Axiom) {
                    found.insert(cur);
                    continue;
                }
                let (local_deps, ext_axioms) = local_direct.entry(cur).or_insert_with(|| {
                    seen.clear();
                    refs.clear();
                    collect_expr_consts(st, lc.ty, &mut refs, &mut seen);
                    if let Some(val) = env.value(st, lc) {
                        collect_expr_consts(st, val, &mut refs, &mut seen);
                    }
                    let mut ldeps = Vec::new();
                    let mut eax = Vec::new();
                    for dep in refs.drain() {
                        if local_by_name.contains_key(&dep) {
                            ldeps.push(dep);
                        } else if *ext_is_axiom
                            .entry(dep)
                            .or_insert_with(|| is_external_axiom(st, env, dep))
                        {
                            eax.push(dep);
                        }
                    }
                    (ldeps, eax)
                });
                found.extend(ext_axioms.iter().copied());
                work.extend(local_deps.iter().copied());
            }
        }
        let mut sorted: Vec<String> = found
            .into_iter()
            .map(|n| {
                axiom_json_cache
                    .entry(n)
                    .or_insert_with(|| crate::record::name_json(&st.names, n).to_string())
                    .clone()
            })
            .collect();
        sorted.sort();
        thm_axioms.push((crate::record::name_json(&st.names, c.name).to_string(), sorted));
    }
    thm_axioms
}

/// Compute `kernel_pub_hash`: commits to `pub_hash`, every non-theorem constant transitively reachable from any
/// exported declaration (preserving full bodies of non-exposed `public def`s and any private helpers they call), and
/// every reachable theorem's signature plus direct/local-transitive axiom/sorry footprint (while ignoring unreferenced
/// private theorems and axiom-preserving proof term edits).
fn compute_kernel_pub_hash(
    input: &DigestInputs<'_>,
    hasher: &mut ConstHasher<'_>,
    pub_hash: &Hash,
    exported_names: &FxHashSet<Name>,
    as_is_names: &FxHashSet<Name>,
) -> Hash {
    use crate::env::Kind;
    let local_by_name: FxHashMap<Name, &Const> = input.consts.iter().map(|&c| (c.name, c)).collect();

    // 1. Reachability closure of all constants reachable from exported declarations without unfolding theorem proofs.
    let mut kernel_needed: FxHashSet<Name> = FxHashSet::default();
    let mut queue: Vec<Name> = Vec::new();
    for &c in input.consts {
        if exported_names.contains(&c.name) && kernel_needed.insert(c.name) {
            queue.push(c.name);
        }
    }
    let mut refs = FxHashSet::default();
    // Every dependency discovered here goes into the same reachability closure.
    let mut seen = VisitedExprs::default();
    while let Some(n) = queue.pop() {
        let Some(&c) = local_by_name.get(&n) else { continue };
        refs.clear();
        collect_expr_consts(input.st, c.ty, &mut refs, &mut seen);
        match &c.kind {
            Kind::Axiom | Kind::Quot(_) | Kind::Thm { .. } => {}
            Kind::Def { value, .. } | Kind::Opaque { value, .. } => {
                collect_expr_consts(input.st, *value, &mut refs, &mut seen);
            }
            Kind::Induct { all, ctors, .. } => {
                for &x in all.iter().chain(ctors.iter()) {
                    refs.insert(x);
                }
            }
            Kind::Ctor { induct, .. } => {
                refs.insert(*induct);
            }
            Kind::Rec { all, rules, .. } => {
                for &x in all {
                    refs.insert(x);
                }
                for r in rules {
                    refs.insert(r.ctor);
                    collect_expr_consts(input.st, r.rhs, &mut refs, &mut seen);
                }
            }
        }
        for dep in refs.drain() {
            if local_by_name.contains_key(&dep) && kernel_needed.insert(dep) {
                queue.push(dep);
            }
        }
    }

    drop(seen);

    // 2. For every reachable theorem, collect its transitive axiom/sorry footprint (across local constants and direct
    //    references to axioms in `input.env`). The fast path memoizes a `u32` axiom bitmask in a dense array over
    //    persisted `Expr`s and per `Name` across the entire module so every shared proof subterm is walked at most
    //    once; if a module has cyclic local constants, deep local chains, or more than 31 distinct axioms, fall back
    //    to the general walk.
    let mut thm_axioms = collect_thm_axioms_fast(input.st, input.env, input.consts, &local_by_name, &kernel_needed)
        .unwrap_or_else(|| collect_thm_axioms_slow(input.st, input.env, input.consts, &local_by_name, &kernel_needed));

    // 3. Hash only the reachable constants not already identically committed in `pub_hash` (private helpers and
    //    non-exposed public non-theorem definitions whose full bodies were erased to axioms in `pub_hash`), together
    //    with `pub_hash` and the reachable theorem axiom footprints.
    let mut kernel_consts: Vec<(&Const, bool)> = Vec::new();
    for &c in input.consts {
        if !kernel_needed.contains(&c.name) {
            continue;
        }
        if as_is_names.contains(&c.name)
            || (exported_names.contains(&c.name) && matches!(c.kind, Kind::Thm { .. }))
        {
            continue;
        }
        kernel_consts.push((c, matches!(c.kind, Kind::Thm { .. })));
    }
    kernel_consts.sort_by(|a, b| cmp_name(&input.st.names, a.0.name, b.0.name));
    thm_axioms.sort_by(|a, b| a.0.cmp(&b.0));
    let kernel_consts_hash = hasher.hash_consts(input.env, &kernel_consts, &kernel_needed);

    static H: std::sync::LazyLock<blake3::Hasher> =
        std::sync::LazyLock::new(|| blake3::Hasher::new_derive_key("leap interface self kernel pub v2"));
    let mut h = H.clone();
    h.update(pub_hash);
    h.update(&kernel_consts_hash);
    h.update(&(thm_axioms.len() as u64).to_le_bytes());
    for (name, axioms) in &thm_axioms {
        h.update(&(name.len() as u64).to_le_bytes());
        h.update(name.as_bytes());
        hash_str_slice(&mut h, axioms);
    }
    *h.finalize().as_bytes()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::artifact::Origin;
    use crate::env::{Block, Hints, Kind, LazyExpr};

    fn dummy_header(module: &str) -> Header {
        Header { module: module.into(), origin: Origin::Built, base: [1; 32], direct: Vec::new() }
    }

    #[test]
    fn private_theorem_and_proof_edits_preserve_pub_and_meta_digests() {
        let mut st = Store::empty();
        let prop = st.prop();
        let nat = st.names.of("Nat");
        let nat_ty = st.cnst(nat, &[]);
        let pub_def = Const {
            name: st.names.of("M.f"),
            lparams: vec![],
            ty: nat_ty,
            kind: Kind::Def { value: st.nat_lit(1), hints: Hints::Regular(1), all: Block::Alone, partial: false },
            unsafe_: false,
        };
        let pub_thm_v1 = Const {
            name: st.names.of("M.t"),
            lparams: vec![],
            ty: prop,
            kind: Kind::Thm { value: LazyExpr::ready(st.nat_lit(1)), all: Block::Alone },
            unsafe_: false,
        };
        let pub_thm_v2 = Const {
            name: st.names.of("M.t"),
            lparams: vec![],
            ty: prop,
            kind: Kind::Thm { value: LazyExpr::ready(st.nat_lit(2)), all: Block::Alone },
            unsafe_: false,
        };
        let p0 = st.names.of("_private");
        let p1 = st.names.str(p0, "M");
        let p2 = st.names.num(p1, 0);
        let p3 = st.names.str(p2, "M");
        let priv_name = st.names.str(p3, "helper");
        let priv_thm = Const {
            name: priv_name,
            lparams: vec![],
            ty: prop,
            kind: Kind::Thm { value: LazyExpr::ready(prop), all: Block::Alone },
            unsafe_: false,
        };

        let env = Env::new(vec![]);
        let header = dummy_header("M");
        let parser = ParseModule::default();
        let rec_v1 = vec![Record::DeclRanges { name: pub_def.name, range: [1, 0, 0, 1, 10, 10], selection: [1, 0, 0, 1, 1, 1] }];
        let rec_v2 = vec![
            Record::DeclRanges { name: pub_def.name, range: [5, 0, 0, 5, 10, 10], selection: [5, 0, 0, 5, 1, 1] },
            Record::DeclRanges { name: priv_thm.name, range: [1, 0, 0, 1, 10, 10], selection: [1, 0, 0, 1, 1, 1] },
            Record::SimpThm {
                set: st.names.of("simp"),
                thm: Some(priv_thm.name),
                proof: Some(priv_thm.name),
                level_params: vec![],
                inv: false,
                keys: vec![],
                priority: 1000,
                post: true,
                perm: false,
                rfl: false,
                scope: None,
            },
        ];

        let vis_v1 = serde_json::json!({"module": true, "absent": [], "axioms": [["M", "t"]], "unknown": []});
        let vis_v2 = serde_json::json!({
            "module": true,
            "absent": [["_private", "M", 0, "M", "helper"]],
            "axioms": [["M", "t"]],
            "unknown": []
        });

        let c1 = [&pub_def, &pub_thm_v1];
        let c2 = [&pub_def, &pub_thm_v2, &priv_thm];
        let d1 = compute_self_digests(&DigestInputs {
            header: &header, st: &st, env: &env, consts: &c1, records: &rec_v1, parser: &parser,
            visibility: &vis_v1, recursion: &serde_json::json!([]), partial_axioms: &[],
            constants_bytes: b"c1", records_bytes: b"r1", module_data_bytes: b"m1", regions: None,
        });
        let d2 = compute_self_digests(&DigestInputs {
            header: &header, st: &st, env: &env, consts: &c2, records: &rec_v2, parser: &parser,
            visibility: &vis_v2, recursion: &serde_json::json!([]), partial_axioms: &[],
            constants_bytes: b"c2", records_bytes: b"r2", module_data_bytes: b"m2", regions: None,
        });

        assert_eq!(d1.pub_hash, d2.pub_hash, "private decl, theorem proof, and DeclRanges must not change pub_hash");
        assert_eq!(d1.meta_hash, d2.meta_hash, "private decl and theorem proof without IR change must not change meta_hash");
        assert_eq!(d1.kernel_pub_hash, d2.kernel_pub_hash, "private theorem and axiom-preserving proof edit must not change kernel_pub_hash");
        assert_ne!(d1.all_hash, d2.all_hash, "all_hash must change so import all / non-module rebuilds");

        // Changing a non-exposed public def body preserves pub_hash but MUST change kernel_pub_hash.
        let vis_nonexposed = serde_json::json!({
            "module": true,
            "absent": [],
            "axioms": [crate::record::name_json(&st.names, pub_def.name), crate::record::name_json(&st.names, pub_thm_v1.name)],
        });
        let pub_def_ne_v2 = Const {
            kind: Kind::Def { value: st.nat_lit(77), hints: Hints::Regular(1), all: Block::Alone, partial: false },
            ..pub_def.clone()
        };
        let d_ne1 = compute_self_digests(&DigestInputs {
            header: &header, st: &st, env: &env, consts: &[&pub_def, &pub_thm_v1], records: &rec_v1, parser: &parser,
            visibility: &vis_nonexposed, recursion: &serde_json::json!([]), partial_axioms: &[],
            constants_bytes: b"ne1", records_bytes: b"r1", module_data_bytes: b"m1", regions: None,
        });
        let d_ne2 = compute_self_digests(&DigestInputs {
            header: &header, st: &st, env: &env, consts: &[&pub_def_ne_v2, &pub_thm_v1], records: &rec_v1, parser: &parser,
            visibility: &vis_nonexposed, recursion: &serde_json::json!([]), partial_axioms: &[],
            constants_bytes: b"ne2", records_bytes: b"r1", module_data_bytes: b"m1", regions: None,
        });
        assert_eq!(d_ne1.pub_hash, d_ne2.pub_hash, "non-exposed public def body edit preserves pub_hash");
        assert_ne!(d_ne1.kernel_pub_hash, d_ne2.kernel_pub_hash, "non-exposed public def body edit must invalidate kernel_pub_hash");

        // Changing a public theorem's proof to depend on `sorryAx` preserves pub_hash but MUST change kernel_pub_hash.
        let sorry_name = st.names.of("sorryAx");
        let sorry_expr = st.cnst(sorry_name, &[]);
        let pub_thm_sorry = Const {
            kind: Kind::Thm { value: LazyExpr::ready(sorry_expr), all: Block::Alone },
            ..pub_thm_v1.clone()
        };
        let d_sorry = compute_self_digests(&DigestInputs {
            header: &header, st: &st, env: &env, consts: &[&pub_def, &pub_thm_sorry], records: &rec_v1, parser: &parser,
            visibility: &vis_v1, recursion: &serde_json::json!([]), partial_axioms: &[],
            constants_bytes: b"sorry", records_bytes: b"r1", module_data_bytes: b"m1", regions: None,
        });
        assert_eq!(d1.pub_hash, d_sorry.pub_hash, "theorem proof edit to sorry preserves pub_hash");
        assert_ne!(d1.kernel_pub_hash, d_sorry.kernel_pub_hash, "introducing sorryAx in a public theorem must invalidate kernel_pub_hash");

        // Reachability can share visits across roots. Each theorem needs its own
        // footprint even when its proof is the very same expression as another's.
        let other = Const { name: st.names.of("M.other"), ..pub_thm_sorry.clone() };
        let vis_both = serde_json::json!({"module": true, "absent": [], "axioms": [["M", "t"], ["M", "other"]]});
        let with_other = |theorem: &Const| compute_self_digests(&DigestInputs {
            header: &header, st: &st, env: &env, consts: &[&other, theorem], records: &[], parser: &parser,
            visibility: &vis_both, recursion: &serde_json::json!([]), partial_axioms: &[],
            constants_bytes: b"two", records_bytes: b"", module_data_bytes: b"", regions: None,
        });
        let both = with_other(&pub_thm_sorry);
        let one = with_other(&pub_thm_v1);
        assert_eq!(both.pub_hash, one.pub_hash);
        assert_ne!(both.kernel_pub_hash, one.kernel_pub_hash);

        // Changing a public def body MUST change pub_hash.
        let pub_def_v2 = Const {
            kind: Kind::Def { value: st.nat_lit(99), hints: Hints::Regular(1), all: Block::Alone, partial: false },
            ..pub_def.clone()
        };
        let c3 = [&pub_def_v2, &pub_thm_v1];
        let d3 = compute_self_digests(&DigestInputs {
            header: &header, st: &st, env: &env, consts: &c3, records: &rec_v1, parser: &parser,
            visibility: &vis_v1, recursion: &serde_json::json!([]), partial_axioms: &[],
            constants_bytes: b"c3", records_bytes: b"r1", module_data_bytes: b"m1", regions: None,
        });
        assert_ne!(d1.pub_hash, d3.pub_hash, "public def body edit must invalidate pub_hash");
    }

    #[test]
    fn non_module_private_edit_invalidates_pub_hash() {
        let mut st = Store::empty();
        let prop = st.prop();
        let priv_thm = Const {
            name: st.names.of("_private.Legacy.0.Legacy.h"),
            lparams: vec![],
            ty: prop,
            kind: Kind::Thm { value: LazyExpr::ready(prop), all: Block::Alone },
            unsafe_: false,
        };
        let env = Env::new(vec![]);
        let header = dummy_header("Legacy");
        let parser = ParseModule::default();
        let vis = serde_json::json!({"module": false});
        let d1 = compute_self_digests(&DigestInputs {
            header: &header, st: &st, env: &env, consts: &[], records: &[], parser: &parser,
            visibility: &vis, recursion: &serde_json::json!([]), partial_axioms: &[],
            constants_bytes: b"c1", records_bytes: b"r1", module_data_bytes: b"m1", regions: None,
        });
        let d2 = compute_self_digests(&DigestInputs {
            header: &header, st: &st, env: &env, consts: &[&priv_thm], records: &[], parser: &parser,
            visibility: &vis, recursion: &serde_json::json!([]), partial_axioms: &[],
            constants_bytes: b"c2", records_bytes: b"r1", module_data_bytes: b"m1", regions: None,
        });
        assert_ne!(d1.pub_hash, d2.pub_hash, "non-module edit must invalidate all digests");
    }

    #[test]
    fn import_trace_follows_lake_module_rules() {
        let a_v1 = ModuleDigests {
            self_d: SelfDigests { pub_hash: [1; 32], meta_hash: [2; 32], all_hash: [3; 32], kernel_pub_hash: [4; 32] },
            trans_d: TransDigests { pub_hash: [10; 32], meta_hash: [20; 32], all_hash: [30; 32], legacy_hash: [40; 32] },
        };
        let a_priv_edit = ModuleDigests {
            self_d: SelfDigests { pub_hash: [1; 32], meta_hash: [2; 32], all_hash: [99; 32], kernel_pub_hash: [4; 32] },
            trans_d: a_v1.trans_d,
        };
        let a_meta_edit = ModuleDigests {
            self_d: SelfDigests { pub_hash: [1; 32], meta_hash: [88; 32], all_hash: [99; 32], kernel_pub_hash: [4; 32] },
            trans_d: a_v1.trans_d,
        };

        let edge_pub = ImportEdge { module: "A", public: true, all: false, meta: false };
        let edge_meta = ImportEdge { module: "A", public: false, all: false, meta: true };
        let edge_all = ImportEdge { module: "A", public: false, all: true, meta: false };

        // Plain `import A` in a `module` file ignores both private edits and meta/IR edits.
        assert_eq!(compute_import_and_trans(true, [(edge_pub, a_v1)]).0, compute_import_and_trans(true, [(edge_pub, a_priv_edit)]).0);
        assert_eq!(compute_import_and_trans(true, [(edge_pub, a_v1)]).0, compute_import_and_trans(true, [(edge_pub, a_meta_edit)]).0);

        // `meta import A` ignores pure private edits without IR change, but invalidates on meta/IR edits.
        assert_eq!(compute_import_and_trans(true, [(edge_meta, a_v1)]).0, compute_import_and_trans(true, [(edge_meta, a_priv_edit)]).0);
        assert_ne!(compute_import_and_trans(true, [(edge_meta, a_v1)]).0, compute_import_and_trans(true, [(edge_meta, a_meta_edit)]).0);

        // `import all A` and non-`module` files invalidate on private edits.
        assert_ne!(compute_import_and_trans(true, [(edge_all, a_v1)]).0, compute_import_and_trans(true, [(edge_all, a_priv_edit)]).0);
        assert_ne!(compute_import_and_trans(false, [(edge_pub, a_v1)]).0, compute_import_and_trans(false, [(edge_pub, a_priv_edit)]).0);

        // Transitive: B does `public import A`, C does `import B` vs `import all B` vs non-`module`.
        let b_v1 = ModuleDigests {
            self_d: SelfDigests { pub_hash: [5; 32], meta_hash: [6; 32], all_hash: [7; 32], kernel_pub_hash: [8; 32] },
            trans_d: compute_import_and_trans(true, [(edge_pub, a_v1)]).1,
        };
        let b_after_priv = ModuleDigests {
            self_d: b_v1.self_d,
            trans_d: compute_import_and_trans(true, [(edge_pub, a_priv_edit)]).1,
        };
        let edge_b = ImportEdge { module: "B", public: true, all: false, meta: false };
        let edge_b_all = ImportEdge { module: "B", public: false, all: true, meta: false };
        assert_eq!(compute_import_and_trans(true, [(edge_b, b_v1)]).0, compute_import_and_trans(true, [(edge_b, b_after_priv)]).0);
        // `import all B` does NOT see A's private part unless B also did `import all A`.
        assert_eq!(compute_import_and_trans(true, [(edge_b_all, b_v1)]).0, compute_import_and_trans(true, [(edge_b_all, b_after_priv)]).0);
        // Non-`module` C importing B DOES see A's private part (legacyTransTrace).
        assert_ne!(compute_import_and_trans(false, [(edge_b, b_v1)]).0, compute_import_and_trans(false, [(edge_b, b_after_priv)]).0);
    }

    #[test]
    fn self_digests_roundtrip_json_and_bincode() {
        let d = SelfDigests { pub_hash: [1; 32], meta_hash: [2; 32], all_hash: [3; 32], kernel_pub_hash: [4; 32] };
        let json = serde_json::to_string(&d).unwrap();
        assert_eq!(serde_json::from_str::<SelfDigests>(&json).unwrap(), d);
        let legacy_json = serde_json::to_string(&[
            crate::artifact::hex(&d.pub_hash),
            crate::artifact::hex(&d.meta_hash),
            crate::artifact::hex(&d.all_hash),
        ]).unwrap();
        assert_eq!(
            serde_json::from_str::<SelfDigests>(&legacy_json).unwrap(),
            SelfDigests { pub_hash: [1; 32], meta_hash: [2; 32], all_hash: [3; 32], kernel_pub_hash: [3; 32] }
        );
        let bin = bincode::serialize(&d).unwrap();
        assert_eq!(bincode::deserialize::<SelfDigests>(&bin).unwrap(), d);
    }

    #[test]
    fn standin_and_built_canonical_digests_match_and_preserve_soundness() {
        use crate::expr::BI;
        use crate::record::Tag;

        let mut st = Store::empty();
        let nat = st.names.of("Nat");
        let nat_ty = st.cnst(nat, &[]);
        let prop = st.prop();

        // Hygienic binder names differing in macro scope nesting and counter: `x._@.M.123._hygCtx.5._hyg.17` vs `x._@.M.123._hyg.9`.
        let [hyg_a, hyg_b, hyg_y] = [("x._@.M.123._hygCtx.5._hyg", 17), ("x._@.M.123._hyg", 9), ("y._@.M.123._hyg", 9)]
            .map(|(scopes, i)| { let n = st.names.of(scopes); st.names.num(n, i) });
        let plain_x = st.names.of("x");
        let plain_y = st.names.of("y");
        assert!(st.names.has_macro_scopes(hyg_a));
        assert!(st.names.has_macro_scopes(hyg_b));
        assert!(!st.names.has_macro_scopes(plain_x));

        let b0 = st.bvar(0);
        let mk_def = |st: &mut Store, name: Name, binder: Name| Const {
            name,
            lparams: vec![],
            ty: st.pi(binder, BI::Default, nat_ty, nat_ty),
            kind: Kind::Def { value: st.lam(binder, BI::Default, nat_ty, b0), hints: Hints::Regular(1), all: Block::Alone, partial: false },
            unsafe_: false,
        };

        let f_name = st.names.of("M.f");
        let g_name = st.names.of("M.g");
        let t_name = st.names.of("M.t");
        let dep1 = st.names.of("Dep.A");
        let dep2 = st.names.of("Dep.B");

        let f_standin = mk_def(&mut st, f_name, hyg_a);
        let f_built = mk_def(&mut st, f_name, hyg_b);
        let f_hyg_y = mk_def(&mut st, f_name, hyg_y);
        let f_plain_x = mk_def(&mut st, f_name, plain_x);
        let f_plain_y = mk_def(&mut st, f_name, plain_y);

        let g_def = Const {
            name: g_name,
            lparams: vec![],
            ty: nat_ty,
            kind: Kind::Def { value: st.nat_lit(7), hints: Hints::Regular(1), all: Block::Alone, partial: false },
            unsafe_: false,
        };
        let t_thm = Const {
            name: t_name,
            lparams: vec![],
            ty: prop,
            kind: Kind::Thm { value: LazyExpr::ready(prop), all: Block::Alone },
            unsafe_: false,
        };
        let t_as_def = Const {
            name: t_name,
            lparams: vec![],
            ty: prop,
            kind: Kind::Def { value: prop, hints: Hints::Regular(1), all: Block::Alone, partial: false },
            unsafe_: false,
        };

        let simp1 = Record::SimpThm {
            set: st.names.of("simp"), thm: Some(t_name), proof: Some(t_name), level_params: vec![],
            inv: false, keys: vec!["k1".into()], priority: 1000, post: true, perm: false, rfl: false, scope: None,
        };
        let simp2 = Record::SimpThm {
            set: st.names.of("simp"), thm: Some(t_name), proof: Some(t_name), level_params: vec![],
            inv: false, keys: vec!["k2".into()], priority: 1000, post: true, perm: false, rfl: false, scope: None,
        };

        let recs_standin = vec![
            Record::Tag(Tag::Protected, g_name),
            Record::Tag(Tag::Protected, f_name),
            Record::ExtraModUse { module: dep2, exported: true, meta: false },
            Record::ExtraModUse { module: dep1, exported: true, meta: false },
            Record::ExtraModUse { module: dep1, exported: true, meta: false }, // duplicate ExtraModUse in StandIn
            Record::Reducibility { name: g_name, status: "reducible".into(), scope: None },
            Record::Reducibility { name: f_name, status: "semireducible".into(), scope: None },
            simp1.clone(),
            simp2.clone(),
        ];
        let recs_built = vec![
            simp1.clone(),
            Record::Tag(Tag::Protected, f_name),
            Record::Reducibility { name: f_name, status: "semireducible".into(), scope: None },
            Record::ExtraModUse { module: dep1, exported: true, meta: false },
            simp2.clone(),
            Record::Tag(Tag::Protected, g_name),
            Record::Reducibility { name: g_name, status: "reducible".into(), scope: None },
            Record::ExtraModUse { module: dep2, exported: true, meta: false },
        ];

        let env = Env::new(vec![]);
        let parser = ParseModule::default();
        let hdr_standin = Header { origin: Origin::StandIn, ..dummy_header("M") };
        let hdr_built = Header { origin: Origin::Built, ..dummy_header("M") };
        let vis = serde_json::json!({"module": true, "absent": [], "axioms": [["M", "t"]], "unknown": []});
        let rec_a = serde_json::json!([{"structural": [["M", "g"]]}, {"structural": [["M", "f"]]}]);
        let rec_b = serde_json::json!([{"structural": [["M", "f"]]}, {"structural": [["M", "g"]]}]);
        let pa_a = vec![serde_json::json!(["M", "g"]), serde_json::json!(["M", "f"])];
        let pa_b = vec![serde_json::json!(["M", "f"]), serde_json::json!(["M", "g"])];

        // StandIn vs Built: reversed const order, interleaved/reordered unordered records, duplicate ExtraModUse,
        // reordered recursion/partial_axioms, and different hygienic macro-scope counters MUST share pub_hash.
        let cs_standin = [&t_thm, &g_def, &f_standin];
        let cs_built = [&f_built, &g_def, &t_thm];
        let d_standin = compute_self_digests(&DigestInputs {
            header: &hdr_standin, st: &st, env: &env, consts: &cs_standin, records: &recs_standin, parser: &parser,
            visibility: &vis, recursion: &rec_a, partial_axioms: &pa_a,
            constants_bytes: b"s", records_bytes: b"rs", module_data_bytes: b"ms", regions: None,
        });
        let d_built = compute_self_digests(&DigestInputs {
            header: &hdr_built, st: &st, env: &env, consts: &cs_built, records: &recs_built, parser: &parser,
            visibility: &vis, recursion: &rec_b, partial_axioms: &pa_b,
            constants_bytes: b"b", records_bytes: b"rb", module_data_bytes: b"mb", regions: None,
        });
        assert_eq!(d_standin.pub_hash, d_built.pub_hash, "canonical StandIn and Built interfaces must share pub_hash");
        assert_eq!(d_standin.kernel_pub_hash, d_built.kernel_pub_hash, "canonical StandIn and Built interfaces must share kernel_pub_hash");
        assert_ne!(d_standin.all_hash, d_built.all_hash);

        // Negative soundness checks:
        let digest = |cs: &[&Const], recs: &[Record]| compute_self_digests(&DigestInputs {
            header: &hdr_built, st: &st, env: &env, consts: cs, records: recs, parser: &parser,
            visibility: &vis, recursion: &rec_b, partial_axioms: &pa_b,
            constants_bytes: b"b", records_bytes: b"rb", module_data_bytes: b"mb", regions: None,
        }).pub_hash;

        // 1) Hygienic binder base name change (`x✝` -> `y✝`) must invalidate.
        assert_ne!(d_built.pub_hash, digest(&[&f_hyg_y, &g_def, &t_thm], &recs_built));
        // 2) Hygienic (`x✝`) vs accessible (`x`) binder must invalidate.
        assert_ne!(d_built.pub_hash, digest(&[&f_plain_x, &g_def, &t_thm], &recs_built));
        // 3) Accessible binder rename (`x` -> `y`) must invalidate.
        assert_ne!(digest(&[&f_plain_x, &g_def, &t_thm], &recs_built), digest(&[&f_plain_y, &g_def, &t_thm], &recs_built));
        // 4) Exported::Axiom original kind change (`Thm` -> `Def`) must invalidate.
        assert_ne!(d_built.pub_hash, digest(&[&f_built, &g_def, &t_as_def], &recs_built));
        // 5) Reordering ordered records (`SimpThm`) must invalidate.
        let mut recs_swapped = recs_built.clone();
        recs_swapped.retain(|r| !matches!(r, Record::SimpThm { .. }));
        recs_swapped.push(simp2);
        recs_swapped.push(simp1);
        assert_ne!(d_built.pub_hash, digest(&cs_built, &recs_swapped));
    }

    #[test]
    fn dep_set_digests_disk_cache_roundtrips_and_invalidates_on_change() {
        use crate::artifact::{DirectImport, Header, Origin, Section};
        use crate::build::deps::{DependencySet, WsSetMeta, WsSetModule};

        let dir = std::env::temp_dir().join(format!("leap-dep-digests-cache-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let head = dir.join("head.jsonl");
        let parse = dir.join("parse.jsonl");
        std::fs::write(&head, "").unwrap();
        std::fs::write(&parse, "{\"builtin\":{\"inits\":[],\"kinds\":[]}}\n").unwrap();
        let base_dir = dir.join("base");
        crate::build::deps::empty(&head, &parse, &base_dir);
        let store = dir.join("store");
        std::fs::create_dir_all(&store).unwrap();

        let mut made = Vec::new();
        for i in 0..20usize {
            let name = format!("Pkg.M{i:02}");
            let direct = if i == 0 {
                Vec::new()
            } else {
                vec![DirectImport { module: format!("Pkg.M{:02}", i - 1), public: true, all: false, meta: false }]
            };
            let header = Header { module: name.clone(), origin: Origin::Built, base: [0; 32], direct };
            let secs = [
                (Section::Kernel, format!("k{i}").as_bytes().to_vec()),
                (Section::Constants, Vec::new()),
                (Section::Records, Vec::new()),
                (Section::Module, b"{\"renames\":[],\"recursion\":{},\"visibility\":{\"module\":true}}".to_vec()),
            ];
            let sec_refs: Vec<(Section, &[u8])> = secs.iter().map(|(s, b)| (*s, b.as_slice())).collect();
            let h = crate::artifact::store(&store, &header, &[], &sec_refs).unwrap();
            made.push((name, h));
        }

        let set_dir = dir.join("set");
        let base = DependencySet::load(&base_dir);
        DependencySet::update(&set_dir, &base, &[store.as_path()], &made, &head);
        let set = DependencySet::load(&set_dir);

        let first = dep_set_digests_with_cache(&set, true);
        let cache_file = set_dir.join(DEP_DIGESTS_FILE);
        assert!(cache_file.is_file(), "dep-digests.bin should be written for >= 16 modules");
        let second = dep_set_digests_with_cache(&set, true);
        assert_eq!(first, second);

        // Updating ws-meta.bin with a real SelfDigests invalidates the cached digests and updates downstream trans_d.
        let custom_sd = SelfDigests { pub_hash: [7; 32], meta_hash: [8; 32], all_hash: [9; 32], kernel_pub_hash: [10; 32] };
        WsSetMeta::write_atomic(&set_dir, &WsSetMeta {
            base_key: [1; 32],
            workspace: [2; 32],
            modules: vec![WsSetModule {
                name: "Pkg.M00".into(),
                artifact: made[0].1,
                is_stand_in: false,
                self_digests: Some(custom_sd),
            }],
        }).unwrap();
        let third = dep_set_digests_with_cache(&set, true);
        assert_eq!(third[0].self_d, custom_sd);
        assert_ne!(third[1].trans_d, first[1].trans_d);
        assert_eq!(dep_set_digests_with_cache(&set, true), third);

        // Isolated-run mode (`use_disk_cache = false`, matching `cache_base_dir().is_some()`) ignores even a
        // header-valid, key-matching tampered `dep-digests.bin` and recomputes the true digests.
        let key_third = dep_set_digests_cache_key(&set, WsSetMeta::read_raw(&set_dir).as_deref());
        let mut tampered = third.clone();
        tampered[0].self_d.pub_hash = [0xEE; 32];
        assert!(write_dep_digests_file(&cache_file, &key_third, &tampered));
        assert_eq!(dep_set_digests_with_cache(&set, false), third);

        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn thm_axioms_fast_matches_fallback_with_shared_subexprs_and_cycles() {
        let mut st = Store::empty();
        let prop = st.prop();
        let ext_ax = st.names.of("propext");
        let ext_def = st.names.of("Eq.refl");
        let sorry_ax = st.names.of("sorryAx");
        let loc_ax = st.names.of("M.locAx");
        let loc_ax_unused = st.names.of("M.unusedAx");
        let helper_def = st.names.of("M.helper");
        let thm1_name = st.names.of("M.t1");
        let thm2_name = st.names.of("M.t2");
        let thm3_name = st.names.of("M.t3");

        let env = Env::new(vec![
            Const { name: ext_ax, lparams: vec![], ty: prop, kind: Kind::Axiom, unsafe_: false },
            Const {
                name: ext_def,
                lparams: vec![],
                ty: prop,
                kind: Kind::Def { value: prop, hints: Hints::Opaque, all: Block::Alone, partial: false },
                unsafe_: false,
            },
        ]);

        let e_ext_ax = st.cnst(ext_ax, &[]);
        let e_ext_def = st.cnst(ext_def, &[]);
        let e_sorry = st.cnst(sorry_ax, &[]);
        let e_loc_ax = st.cnst(loc_ax, &[]);
        let e_loc_ax_unused = st.cnst(loc_ax_unused, &[]);
        let e_helper = st.cnst(helper_def, &[]);
        let e_thm1 = st.cnst(thm1_name, &[]);

        // Shared subexpression reused across multiple theorems.
        let shared = st.app(e_ext_def, e_ext_ax);
        let shared_proj = st.proj(loc_ax, 0, shared);

        // Local axiom whose type mentions `loc_ax_unused`: the reference walk does not traverse axiom types.
        let c_loc_ax = Const {
            name: loc_ax,
            lparams: vec![],
            ty: e_loc_ax_unused,
            kind: Kind::Axiom,
            unsafe_: false,
        };
        let c_loc_ax_unused = Const {
            name: loc_ax_unused,
            lparams: vec![],
            ty: prop,
            kind: Kind::Axiom,
            unsafe_: false,
        };
        let c_helper = Const {
            name: helper_def,
            lparams: vec![],
            ty: prop,
            kind: Kind::Def { value: st.app(shared, e_sorry), hints: Hints::Opaque, all: Block::Alone, partial: false },
            unsafe_: false,
        };
        let c_t1 = Const {
            name: thm1_name,
            lparams: vec![],
            ty: prop,
            kind: Kind::Thm { value: LazyExpr::Ready(shared_proj), all: Block::Alone },
            unsafe_: false,
        };
        let c_t2 = Const {
            name: thm2_name,
            lparams: vec![],
            ty: prop,
            kind: Kind::Thm { value: LazyExpr::Ready(st.app(e_thm1, e_helper)), all: Block::Alone },
            unsafe_: false,
        };
        let c_t3 = Const {
            name: thm3_name,
            lparams: vec![],
            ty: prop,
            kind: Kind::Thm { value: LazyExpr::Ready(st.app(e_ext_def, e_loc_ax)), all: Block::Alone },
            unsafe_: false,
        };

        let consts = [&c_loc_ax, &c_loc_ax_unused, &c_helper, &c_t1, &c_t2, &c_t3];
        let local_by_name: FxHashMap<Name, &Const> = consts.iter().map(|&c| (c.name, c)).collect();
        let needed: FxHashSet<Name> = [thm1_name, thm2_name, thm3_name].into_iter().collect();

        let fast = collect_thm_axioms_fast(&st, &env, &consts, &local_by_name, &needed)
            .expect("acyclic module uses fast path");
        let slow = collect_thm_axioms_slow(&st, &env, &consts, &local_by_name, &needed);
        assert_eq!(fast, slow);
        // `M.locAx` must not pull in `M.unusedAx` from its type.
        assert_eq!(fast[0].1, vec!["[\"M\",\"locAx\"]", "[\"propext\"]"]);
        assert_eq!(fast[1].1, vec!["[\"M\",\"locAx\"]", "[\"propext\"]", "[\"sorryAx\"]"]);
        assert_eq!(fast[2].1, vec!["[\"M\",\"locAx\"]"]);

        // Cyclic local definitions must bail out of the fast path and match the slow fallback cleanly.
        let cyc_a = st.names.of("M.cycA");
        let cyc_b = st.names.of("M.cycB");
        let cyc_thm = st.names.of("M.cycThm");
        let e_cyc_a = st.cnst(cyc_a, &[]);
        let e_cyc_b = st.cnst(cyc_b, &[]);
        let c_cyc_a = Const {
            name: cyc_a,
            lparams: vec![],
            ty: prop,
            kind: Kind::Def { value: st.app(e_cyc_b, e_ext_ax), hints: Hints::Opaque, all: Block::Alone, partial: true },
            unsafe_: true,
        };
        let c_cyc_b = Const {
            name: cyc_b,
            lparams: vec![],
            ty: prop,
            kind: Kind::Def { value: st.app(e_cyc_a, e_sorry), hints: Hints::Opaque, all: Block::Alone, partial: true },
            unsafe_: true,
        };
        let c_cyc_thm = Const {
            name: cyc_thm,
            lparams: vec![],
            ty: prop,
            kind: Kind::Thm { value: LazyExpr::Ready(e_cyc_a), all: Block::Alone },
            unsafe_: false,
        };
        let cyc_consts = [&c_cyc_a, &c_cyc_b, &c_cyc_thm];
        let cyc_local: FxHashMap<Name, &Const> = cyc_consts.iter().map(|&c| (c.name, c)).collect();
        let cyc_needed: FxHashSet<Name> = [cyc_thm].into_iter().collect();
        assert!(collect_thm_axioms_fast(&st, &env, &cyc_consts, &cyc_local, &cyc_needed).is_none());
        let cyc_slow = collect_thm_axioms_slow(&st, &env, &cyc_consts, &cyc_local, &cyc_needed);
        assert_eq!(cyc_slow[0].1, vec!["[\"propext\"]", "[\"sorryAx\"]"]);
    }
}
