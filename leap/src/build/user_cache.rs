//! The user's cache of module artifacts across `leap build`s:
//! `~/.cache/leap/artifacts/`, a store as a build's is (files named by their artifact hash), and `~/.cache/leap/index/`,
//! one file per key, which names the artifact built for the key, the module's messages, which a build that takes
//! the artifact reports again, and the files its elaboration read (`include_str` and the like) with their BLAKE3, which
//! a lookup checks: the artifact is the key's only while they are unchanged. A module's key is BLAKE3 over its module key
//! and its direct imports' artifact hashes in header order; the module key is BLAKE3 over the build identity of the binary
//! that elaborates it (`LEAP_BUILD_ID`: its sources, LeapMeta's and the toolchain's, the artifact format among them), the
//! identity of the toolchain's set it is built over (its artifact's header names it, the same whether the build took the
//! rest of its imports from a dependency set or built them), the module's name, its source and its Lake settings (all its
//! effective options). `~/.cache/leap/modules/` has an empty file for each module key the cache has an entry under: a
//! module without one is built whatever its imports' artifacts are.
//! Artifacts and entries are written once, by rename, so concurrent builds need no lock.
use super::output;
use crate::artifact::Hash;
use crate::build::plan_cache::Stamp;
use lean_rt::prims::io::ObservedRead;
use rustc_hash::FxHashMap;
use serde::Deserialize;
use std::path::{Path, PathBuf};
use std::sync::{Mutex, RwLock, atomic::{AtomicU64, Ordering}};

const STAMP_MAGIC: &[u8; 8] = b"LFSC0003";
const STAMP_ENTRY_BYTES: usize = 128;
const MAX_STAMP_ENTRIES: usize = 65_536;
const MAX_STAMP_WORKSPACES: usize = 16;
static STAMP_SEQ: AtomicU64 = AtomicU64::new(0);

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct VerifiedFile {
    stat: Stamp,
    lstat: Stamp,
    hash: Hash,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct StampEntry {
    path_hash: Hash,
    file: VerifiedFile,
}

fn encode_stamp(s: Stamp, out: &mut Vec<u8>) {
    let (len, modified, dev, ino) = s.parts();
    out.extend_from_slice(&len.to_le_bytes());
    out.extend_from_slice(&modified.to_le_bytes());
    out.extend_from_slice(&dev.to_le_bytes());
    out.extend_from_slice(&ino.to_le_bytes());
}

fn decode_stamp(b: &[u8]) -> Stamp {
    let len = u64::from_le_bytes(b[0..8].try_into().unwrap());
    let modified = i64::from_le_bytes(b[8..16].try_into().unwrap());
    let dev = u64::from_le_bytes(b[16..24].try_into().unwrap());
    let ino = u64::from_le_bytes(b[24..32].try_into().unwrap());
    Stamp::from_parts(len, modified, dev, ino)
}

fn encode_stamp_entries(entries: &[StampEntry]) -> Vec<u8> {
    let mut out = Vec::with_capacity(STAMP_MAGIC.len() + entries.len() * STAMP_ENTRY_BYTES);
    out.extend_from_slice(STAMP_MAGIC);
    for e in entries {
        out.extend_from_slice(&e.path_hash);
        encode_stamp(e.file.stat, &mut out);
        encode_stamp(e.file.lstat, &mut out);
        out.extend_from_slice(&e.file.hash);
    }
    out
}

fn decode_stamp_entries(bytes: &[u8]) -> Option<Vec<StampEntry>> {
    let rest = bytes.strip_prefix(STAMP_MAGIC)?;
    if rest.len() % STAMP_ENTRY_BYTES != 0 {
        return None;
    }
    let count = (rest.len() / STAMP_ENTRY_BYTES).min(MAX_STAMP_ENTRIES);
    let mut out = Vec::with_capacity(count);
    for chunk in rest.chunks_exact(STAMP_ENTRY_BYTES).take(count) {
        let path_hash: Hash = chunk[0..32].try_into().unwrap();
        let stat = decode_stamp(&chunk[32..64]);
        let lstat = decode_stamp(&chunk[64..96]);
        let hash: Hash = chunk[96..128].try_into().unwrap();
        out.push(StampEntry { path_hash, file: VerifiedFile { stat, lstat, hash } });
    }
    Some(out)
}

// Parallel validators can each encounter large stock artifacts. Keep only a
// streaming buffer per thread, independent of artifact size.
fn file_digest(path: &Path) -> Option<Hash> {
    let file = std::fs::File::open(path).ok()?;
    let mut hasher = blake3::Hasher::new();
    hasher.update_reader(file).ok()?;
    Some(*hasher.finalize().as_bytes())
}

fn path_stamp_key(path: &Path) -> Hash {
    *blake3::hash(path.as_os_str().as_encoded_bytes()).as_bytes()
}

/// Settled `(lstat, stat) -> blake3` verification cache persisted per workspace under
/// `~/.cache/leap/file-stamps/<ws_hash>.bin`. Keys are BLAKE3 hashes of paths stored in a single
/// sorted flat `Vec<StampEntry>` (zero per-entry heap allocations) so loading, binary search, and
/// releasing before `fork()` keep memory minimal. Only files already older than `plan_cache::RACY`
/// whose `(lstat, stat)` held unchanged across the read are ever persisted, so a warm repeat edit
/// validates unchanged `.lean`/`.olean`/`.ir`/`.trace` and read files via `lstat`+`stat` alone
/// while any edit, truncation, atomic replace, deletion, or symlink retargeting forces re-hashing.
struct FileStampStore {
    path: PathBuf,
    loaded: Vec<StampEntry>,
    dirty: Mutex<FxHashMap<Hash, VerifiedFile>>,
}

impl FileStampStore {
    fn open(stamps_dir: &Path, canon_ws: &Path) -> Self {
        let ws_hash = blake3::hash(canon_ws.as_os_str().as_encoded_bytes()).to_hex();
        let path = stamps_dir.join(format!("{}.bin", &ws_hash[..32]));
        let mut loaded: Vec<StampEntry> = std::fs::read(&path)
            .ok()
            .and_then(|bytes| decode_stamp_entries(&bytes))
            .unwrap_or_default();
        if !loaded.is_sorted_by_key(|e| e.path_hash) {
            loaded.sort_unstable_by_key(|e| e.path_hash);
            loaded.dedup_by_key(|e| e.path_hash);
        }
        Self { path, loaded, dirty: Mutex::new(FxHashMap::default()) }
    }

    fn lookup_loaded(&self, key: &Hash) -> Option<VerifiedFile> {
        self.loaded
            .binary_search_by_key(key, |e| e.path_hash)
            .ok()
            .map(|idx| self.loaded[idx].file)
    }

    fn digest_for_file(&self, path: &Path) -> Option<Hash> {
        let (cur_lstat, cur_stat) = crate::build::plan_cache::file_stamps(path)?;
        let key = path_stamp_key(path);
        if let Some(rec) = self.lookup_loaded(&key)
            && rec.lstat == cur_lstat
            && rec.stat == cur_stat
        {
            return Some(rec.hash);
        }
        if let Ok(dirty) = self.dirty.lock()
            && let Some(rec) = dirty.get(&key)
            && rec.lstat == cur_lstat
            && rec.stat == cur_stat
        {
            return Some(rec.hash);
        }
        let before = crate::build::plan_cache::now();
        let actual = file_digest(path)?;
        if cur_stat.settled(before)
            && cur_lstat.settled(before)
            && crate::build::plan_cache::file_stamps(path) == Some((cur_lstat, cur_stat))
            && let Ok(mut dirty) = self.dirty.lock()
            && dirty.len() < MAX_STAMP_ENTRIES
        {
            dirty.insert(key, VerifiedFile { stat: cur_stat, lstat: cur_lstat, hash: actual });
        }
        Some(actual)
    }

    #[cfg(test)]
    fn verify_blake3(&self, path: &Path, expected_hex: &str) -> bool {
        let Ok(expected) = crate::artifact::of_hex(expected_hex) else { return false };
        self.digest_for_file(path).is_some_and(|actual| actual == expected)
    }

    fn flush(&self) {
        let Ok(mut dirty_guard) = self.dirty.lock() else { return };
        if dirty_guard.is_empty() {
            return;
        }
        let dirty = std::mem::take(&mut *dirty_guard);
        drop(dirty_guard);
        let mut merged: Vec<StampEntry> = Vec::with_capacity((self.loaded.len() + dirty.len()).min(MAX_STAMP_ENTRIES));
        for (&path_hash, &file) in &dirty {
            if merged.len() >= MAX_STAMP_ENTRIES { break; }
            merged.push(StampEntry { path_hash, file });
        }
        for &entry in &self.loaded {
            if merged.len() >= MAX_STAMP_ENTRIES { break; }
            if !dirty.contains_key(&entry.path_hash) {
                merged.push(entry);
            }
        }
        merged.sort_unstable_by_key(|e| e.path_hash);
        let Some(dir) = self.path.parent() else { return };
        if std::fs::create_dir_all(dir).is_err() {
            return;
        }
        let out = encode_stamp_entries(&merged);
        let seq = STAMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let staging = self.path.with_extension(format!("bin.tmp-{}-{seq}", std::process::id()));
        if std::fs::write(&staging, &out).is_ok() {
            if std::fs::rename(&staging, &self.path).is_err() {
                let _ = std::fs::remove_file(&staging);
                return;
            }
        } else {
            let _ = std::fs::remove_file(&staging);
            return;
        }
        if let Ok(read_dir) = std::fs::read_dir(dir) {
            let mut others: Vec<(std::time::SystemTime, PathBuf)> = read_dir
                .filter_map(|e| e.ok())
                .map(|e| e.path())
                .filter(|p| p != &self.path && p.extension().is_some_and(|ext| ext == "bin"))
                .map(|p| (std::fs::metadata(&p).and_then(|m| m.modified()).unwrap_or(std::time::SystemTime::UNIX_EPOCH), p))
                .collect();
            if others.len() >= MAX_STAMP_WORKSPACES {
                others.sort_by(|a, b| b.0.cmp(&a.0));
                for (_, old) in others.into_iter().skip(MAX_STAMP_WORKSPACES.saturating_sub(1)) {
                    let _ = std::fs::remove_file(old);
                }
            }
        }
    }
}

pub(crate) struct UserCache {
    /// Where entries are looked up: the cache's own directories, or a run's read-only home cache
    /// (`lean_meta::cache_base_dir`).
    read_store: PathBuf,
    read_index: PathBuf,
    read_modules: PathBuf,
    /// Where entries are recorded.
    store: PathBuf,
    index: PathBuf,
    modules: PathBuf,
    stamps_dir: Option<PathBuf>,
    file_stamps: RwLock<Option<FileStampStore>>,
    /// The index of an archive being admitted, read where the cache's own has no entry ([`UserCache::with_staged`]).
    staged: Option<PathBuf>,
}

impl Drop for UserCache {
    fn drop(&mut self) {
        self.flush_and_release_stamps();
    }
}

/// Which checkouts a module's cache entry serves.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Scope {
    /// Any checkout of its package.
    Portable,
    /// Its own source path only.
    PathDependent,
    /// Its own source path, and another one once the module is verified there ([`UserCache::lookup_unverified`]).
    /// `prefix` is the module's top-level command and digest of `FileNameVerdict::Prefix`, none for
    /// `FileNameVerdict::Full`.
    Conditional { prefix: Option<(usize, Hash)> },
}

/// A module's entry made at another source path, which serves this one once the module is verified here: its
/// top-level commands up to `prefix`'s give the same digest here, or (no `prefix`) a build here gives the same entry.
pub(crate) struct Unverified {
    pub(crate) entry: Entry,
    pub(crate) prefix: Option<(usize, Hash)>,
    /// The producer's scoped index entry, as recorded.
    scoped: serde_json::Value,
}

#[derive(Default)]
enum RawReadHash {
    #[default]
    Missing,
    Null,
    Str(String),
    Invalid,
}

fn drain_seq<'de, A: serde::de::SeqAccess<'de>>(mut seq: A) -> Result<(), A::Error> {
    while seq.next_element::<serde::de::IgnoredAny>()?.is_some() {}
    Ok(())
}

fn drain_map<'de, A: serde::de::MapAccess<'de>>(mut map: A) -> Result<(), A::Error> {
    while map.next_entry::<serde::de::IgnoredAny, serde::de::IgnoredAny>()?.is_some() {}
    Ok(())
}

macro_rules! ignore_non_matching_json {
    ($ret:expr, $($kind:ident),* $(,)?) => {
        $(ignore_non_matching_json!(@one $kind, $ret);)*
    };
    (@one bool, $ret:expr) => {
        fn visit_bool<E: serde::de::Error>(self, _: bool) -> Result<Self::Value, E> { Ok($ret) }
    };
    (@one i64, $ret:expr) => {
        fn visit_i64<E: serde::de::Error>(self, _: i64) -> Result<Self::Value, E> { Ok($ret) }
    };
    (@one u64, $ret:expr) => {
        fn visit_u64<E: serde::de::Error>(self, _: u64) -> Result<Self::Value, E> { Ok($ret) }
    };
    (@one f64, $ret:expr) => {
        fn visit_f64<E: serde::de::Error>(self, _: f64) -> Result<Self::Value, E> { Ok($ret) }
    };
    (@one str, $ret:expr) => {
        fn visit_str<E: serde::de::Error>(self, _: &str) -> Result<Self::Value, E> { Ok($ret) }
    };
    (@one bytes, $ret:expr) => {
        fn visit_bytes<E: serde::de::Error>(self, _: &[u8]) -> Result<Self::Value, E> { Ok($ret) }
    };
    (@one unit, $ret:expr) => {
        fn visit_unit<E: serde::de::Error>(self) -> Result<Self::Value, E> { Ok($ret) }
    };
    (@one seq, $ret:expr) => {
        fn visit_seq<A: serde::de::SeqAccess<'de>>(self, seq: A) -> Result<Self::Value, A::Error> {
            drain_seq(seq)?;
            Ok($ret)
        }
    };
    (@one map, $ret:expr) => {
        fn visit_map<A: serde::de::MapAccess<'de>>(self, map: A) -> Result<Self::Value, A::Error> {
            drain_map(map)?;
            Ok($ret)
        }
    };
}

fn deserialize_raw_hash<'de, D>(de: D) -> Result<RawReadHash, D::Error>
where
    D: serde::Deserializer<'de>,
{
    struct V;
    impl<'de> serde::de::Visitor<'de> for V {
        type Value = RawReadHash;
        fn expecting(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
            f.write_str("a string, null, or ignored JSON value")
        }
        fn visit_unit<E: serde::de::Error>(self) -> Result<Self::Value, E> {
            Ok(RawReadHash::Null)
        }
        fn visit_str<E: serde::de::Error>(self, v: &str) -> Result<Self::Value, E> {
            Ok(RawReadHash::Str(v.to_owned()))
        }
        fn visit_string<E: serde::de::Error>(self, v: String) -> Result<Self::Value, E> {
            Ok(RawReadHash::Str(v))
        }
        ignore_non_matching_json!(RawReadHash::Invalid, bool, i64, u64, f64, bytes, seq, map);
    }
    de.deserialize_any(V)
}

struct RawReadHashField(RawReadHash);

impl<'de> serde::Deserialize<'de> for RawReadHashField {
    fn deserialize<D: serde::Deserializer<'de>>(de: D) -> Result<Self, D::Error> {
        deserialize_raw_hash(de).map(Self)
    }
}

enum NullableStrField {
    Null,
    Str(String),
    Invalid,
}

impl<'de> serde::Deserialize<'de> for NullableStrField {
    fn deserialize<D: serde::Deserializer<'de>>(de: D) -> Result<Self, D::Error> {
        struct V;
        impl<'de> serde::de::Visitor<'de> for V {
            type Value = NullableStrField;
            fn expecting(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
                f.write_str("a string, null, or ignored JSON value")
            }
            fn visit_unit<E: serde::de::Error>(self) -> Result<Self::Value, E> {
                Ok(NullableStrField::Null)
            }
            fn visit_str<E: serde::de::Error>(self, v: &str) -> Result<Self::Value, E> {
                Ok(NullableStrField::Str(v.to_owned()))
            }
            fn visit_string<E: serde::de::Error>(self, v: String) -> Result<Self::Value, E> {
                Ok(NullableStrField::Str(v))
            }
            ignore_non_matching_json!(NullableStrField::Invalid, bool, i64, u64, f64, bytes, seq, map);
        }
        de.deserialize_any(V)
    }
}

struct RawReadEntry {
    kind: Option<String>,
    path: Option<String>,
    hash: RawReadHash,
}

enum RawReadItem {
    Obj(RawReadEntry),
    Invalid,
}

impl<'de> serde::Deserialize<'de> for RawReadItem {
    fn deserialize<D: serde::Deserializer<'de>>(de: D) -> Result<Self, D::Error> {
        struct V;
        impl<'de> serde::de::Visitor<'de> for V {
            type Value = RawReadItem;
            fn expecting(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
                f.write_str("a read object or ignored JSON value")
            }
            fn visit_map<A: serde::de::MapAccess<'de>>(self, mut map: A) -> Result<Self::Value, A::Error> {
                let mut kind = None;
                let mut path = None;
                let mut hash = RawReadHash::Missing;
                let mut seen_kind = false;
                let mut seen_path = false;
                let mut seen_hash = false;
                let mut invalid = false;
                while let Some(key) = map.next_key::<std::borrow::Cow<'de, str>>()? {
                    match key.as_ref() {
                        "kind" => {
                            if seen_kind {
                                invalid = true;
                                let _ = map.next_value::<serde::de::IgnoredAny>()?;
                            } else {
                                seen_kind = true;
                                match map.next_value::<NullableStrField>()? {
                                    NullableStrField::Null => kind = None,
                                    NullableStrField::Str(s) => kind = Some(s),
                                    NullableStrField::Invalid => invalid = true,
                                }
                            }
                        }
                        "path" => {
                            if seen_path {
                                invalid = true;
                                let _ = map.next_value::<serde::de::IgnoredAny>()?;
                            } else {
                                seen_path = true;
                                match map.next_value::<NullableStrField>()? {
                                    NullableStrField::Null => path = None,
                                    NullableStrField::Str(s) => path = Some(s),
                                    NullableStrField::Invalid => invalid = true,
                                }
                            }
                        }
                        "hash" => {
                            if seen_hash {
                                invalid = true;
                                let _ = map.next_value::<serde::de::IgnoredAny>()?;
                            } else {
                                seen_hash = true;
                                hash = map.next_value::<RawReadHashField>()?.0;
                            }
                        }
                        _ => {
                            let _ = map.next_value::<serde::de::IgnoredAny>()?;
                        }
                    }
                }
                if invalid {
                    Ok(RawReadItem::Invalid)
                } else {
                    Ok(RawReadItem::Obj(RawReadEntry { kind, path, hash }))
                }
            }
            ignore_non_matching_json!(RawReadItem::Invalid, bool, i64, u64, f64, str, bytes, unit, seq);
        }
        de.deserialize_any(V)
    }
}

enum RawStockItem {
    Pair(String, String),
    Invalid,
}

impl<'de> serde::Deserialize<'de> for RawStockItem {
    fn deserialize<D: serde::Deserializer<'de>>(de: D) -> Result<Self, D::Error> {
        struct V;
        impl<'de> serde::de::Visitor<'de> for V {
            type Value = RawStockItem;
            fn expecting(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
                f.write_str("a [path, hash] pair or ignored JSON value")
            }
            fn visit_seq<A: serde::de::SeqAccess<'de>>(self, mut seq: A) -> Result<Self::Value, A::Error> {
                let first = match seq.next_element::<RawOptStringField>()? {
                    Some(RawOptStringField(RawOptString::Str(s))) => s,
                    Some(_) => {
                        drain_seq(seq)?;
                        return Ok(RawStockItem::Invalid);
                    }
                    None => return Ok(RawStockItem::Invalid),
                };
                let second = match seq.next_element::<RawOptStringField>()? {
                    Some(RawOptStringField(RawOptString::Str(s))) => s,
                    Some(_) => {
                        drain_seq(seq)?;
                        return Ok(RawStockItem::Invalid);
                    }
                    None => return Ok(RawStockItem::Invalid),
                };
                if seq.next_element::<serde::de::IgnoredAny>()?.is_some() {
                    drain_seq(seq)?;
                    return Ok(RawStockItem::Invalid);
                }
                Ok(RawStockItem::Pair(first, second))
            }
            ignore_non_matching_json!(RawStockItem::Invalid, bool, i64, u64, f64, str, bytes, unit, map);
        }
        de.deserialize_any(V)
    }
}

#[derive(Default)]
enum RawOptString {
    #[default]
    Missing,
    Str(String),
    Other,
}

impl RawOptString {
    fn is_present(&self) -> bool {
        !matches!(self, Self::Missing)
    }

    fn as_str(&self) -> Option<&str> {
        match self {
            Self::Str(s) => Some(s.as_str()),
            Self::Missing | Self::Other => None,
        }
    }
}

fn deserialize_raw_opt_string<'de, D>(de: D) -> Result<RawOptString, D::Error>
where
    D: serde::Deserializer<'de>,
{
    struct V;
    impl<'de> serde::de::Visitor<'de> for V {
        type Value = RawOptString;
        fn expecting(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
            f.write_str("a string or ignored JSON value")
        }
        fn visit_str<E: serde::de::Error>(self, v: &str) -> Result<Self::Value, E> {
            Ok(RawOptString::Str(v.to_owned()))
        }
        fn visit_string<E: serde::de::Error>(self, v: String) -> Result<Self::Value, E> {
            Ok(RawOptString::Str(v))
        }
        ignore_non_matching_json!(RawOptString::Other, bool, i64, u64, f64, bytes, unit, seq, map);
    }
    de.deserialize_any(V)
}

struct RawOptStringField(RawOptString);

impl<'de> serde::Deserialize<'de> for RawOptStringField {
    fn deserialize<D: serde::Deserializer<'de>>(de: D) -> Result<Self, D::Error> {
        deserialize_raw_opt_string(de).map(Self)
    }
}

fn deserialize_opt_bool<'de, D>(de: D) -> Result<Option<bool>, D::Error>
where
    D: serde::Deserializer<'de>,
{
    struct V;
    impl<'de> serde::de::Visitor<'de> for V {
        type Value = Option<bool>;
        fn expecting(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
            f.write_str("a boolean or ignored JSON value")
        }
        fn visit_bool<E: serde::de::Error>(self, v: bool) -> Result<Self::Value, E> {
            Ok(Some(v))
        }
        ignore_non_matching_json!(None, i64, u64, f64, str, bytes, unit, seq, map);
    }
    de.deserialize_any(V)
}

fn deserialize_opt_vec<'de, D, T>(de: D) -> Result<Option<Vec<T>>, D::Error>
where
    D: serde::Deserializer<'de>,
    T: serde::Deserialize<'de>,
{
    struct V<T>(std::marker::PhantomData<T>);
    impl<'de, T: serde::Deserialize<'de>> serde::de::Visitor<'de> for V<T> {
        type Value = Option<Vec<T>>;
        fn expecting(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
            f.write_str("an array or ignored JSON value")
        }
        fn visit_seq<A: serde::de::SeqAccess<'de>>(self, mut seq: A) -> Result<Self::Value, A::Error> {
            let mut out = Vec::with_capacity(seq.size_hint().unwrap_or(0));
            while let Some(item) = seq.next_element::<T>()? {
                out.push(item);
            }
            Ok(Some(out))
        }
        ignore_non_matching_json!(None, bool, i64, u64, f64, str, bytes, unit, map);
    }
    de.deserialize_any(V(std::marker::PhantomData))
}

fn deserialize_opt_self_digests<'de, D>(de: D) -> Result<Option<crate::build::interface::SelfDigests>, D::Error>
where
    D: serde::Deserializer<'de>,
{
    struct V;
    impl<'de> serde::de::Visitor<'de> for V {
        type Value = Option<crate::build::interface::SelfDigests>;
        fn expecting(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
            f.write_str("a 3- or 4-element array of hex digests or ignored JSON value")
        }
        fn visit_seq<A: serde::de::SeqAccess<'de>>(self, mut seq: A) -> Result<Self::Value, A::Error> {
            let mut hashes = [[0u8; 32]; 4];
            let mut count = 0usize;
            let mut valid = true;
            while let Some(RawOptStringField(s)) = seq.next_element::<RawOptStringField>()? {
                if valid && count < 4 {
                    if let RawOptString::Str(hex) = s
                        && let Ok(h) = crate::artifact::of_hex(&hex)
                    {
                        hashes[count] = h;
                    } else {
                        valid = false;
                    }
                } else {
                    valid = false;
                }
                count += 1;
            }
            if !valid {
                return Ok(None);
            }
            match count {
                3 => Ok(Some(crate::build::interface::SelfDigests {
                    pub_hash: hashes[0],
                    meta_hash: hashes[1],
                    all_hash: hashes[2],
                    kernel_pub_hash: hashes[2],
                })),
                4 => Ok(Some(crate::build::interface::SelfDigests {
                    pub_hash: hashes[0],
                    meta_hash: hashes[1],
                    all_hash: hashes[2],
                    kernel_pub_hash: hashes[3],
                })),
                _ => Ok(None),
            }
        }
        ignore_non_matching_json!(None, bool, i64, u64, f64, str, bytes, unit, map);
    }
    de.deserialize_any(V)
}

#[derive(serde::Deserialize)]
struct RawIndexEntry {
    #[serde(default, deserialize_with = "deserialize_opt_bool")]
    path_dependent: Option<bool>,
    #[serde(default, deserialize_with = "deserialize_raw_opt_string")]
    artifact: RawOptString,
    #[serde(default, deserialize_with = "deserialize_raw_opt_string")]
    messages: RawOptString,
    #[serde(default, deserialize_with = "deserialize_opt_vec")]
    reads: Option<Vec<RawReadItem>>,
    #[serde(default, deserialize_with = "deserialize_opt_vec")]
    stock_files: Option<Vec<RawStockItem>>,
    #[serde(default, deserialize_with = "deserialize_raw_opt_string")]
    source_path: RawOptString,
    #[serde(default, deserialize_with = "deserialize_raw_opt_string")]
    real_source_path: RawOptString,
    #[serde(default, deserialize_with = "deserialize_raw_opt_string")]
    workspace: RawOptString,
    #[serde(default, deserialize_with = "deserialize_opt_bool")]
    stand_in: Option<bool>,
    #[serde(default, deserialize_with = "deserialize_opt_self_digests")]
    self_digests: Option<crate::build::interface::SelfDigests>,
}

/// Candidate entry read from an index file before validating its `stock_files` and `reads` hashes,
/// enabling `cached_prefix` to walk topological artifact hashes first and validate files in parallel.
pub(crate) struct CandidateEntry {
    pub(crate) artifact: Hash,
    messages: String,
    reads: Vec<RawReadItem>,
    stock_files: Vec<(String, Hash)>,
    norm_src: PathBuf,
    path_dependent: bool,
    pub(crate) from_stand_in: bool,
    stand_in: Option<bool>,
    pub(crate) self_digests: Option<crate::build::interface::SelfDigests>,
}

impl CandidateEntry {
    /// Whether validating this candidate can consult the workspace's `FileStampStore` (`verify_blake3`).
    pub(crate) fn needs_file_stamps(&self) -> bool {
        !self.stock_files.is_empty()
            || self.reads.iter().any(|r| matches!(r, RawReadItem::Obj(e) if matches!(e.hash, RawReadHash::Str(_))))
    }
}

/// What the cache has for a module's key.
pub(crate) struct Entry {
    pub(crate) artifact: Hash,
    /// The module's messages, as its build wrote them (`M.messages`).
    pub(crate) messages: String,
    /// The existing files its elaboration read, which the lookup found unchanged.
    pub(crate) reads: Vec<PathBuf>,
    /// The absent paths its elaboration probed (`ENOENT`), which the lookup found still absent.
    pub(crate) missing_reads: Vec<PathBuf>,
    /// The stock `.trace`/`.olean*`/`.ir*` files a converted stand-in entry depends on (empty for source builds).
    pub(crate) stock_files: Vec<PathBuf>,
    /// Whether the module's elaboration observed or embedded its source path (scoped per source path).
    pub(crate) path_dependent: bool,
    /// Whether the entry depends on an absolute file outside the workspace/package tree (e.g. a toolchain binary):
    /// reusable across worktrees on the same machine, omitted from portable release dependency packs.
    pub(crate) has_external_abs: bool,
    /// Cached stand-in origin flag (`Origin::StandIn`) when recorded in the index entry, avoiding per-hit artifact opens.
    pub(crate) stand_in: Option<bool>,
    /// Cached per-level interface digests (`pub`, `meta`, `all`) when recorded by the producer.
    pub(crate) self_digests: Option<crate::build::interface::SelfDigests>,
}

enum StandInLookup {
    Hit(Entry),
    OtherArtifact,
    Miss,
}

impl UserCache {
    pub(crate) fn open() -> UserCache {
        UserCache::open_in(crate::elab::lean_meta::cache_dir(), crate::elab::lean_meta::cache_base_dir())
    }

    /// The cache in `root`, its entries looked up in `base` instead when a run caches apart from its read-only home cache.
    pub(crate) fn open_in(root: PathBuf, base: Option<PathBuf>) -> UserCache {
        let (store, index, modules, stamps_dir) = (root.join("artifacts"), root.join("index"), root.join("modules"), root.join("file-stamps"));
        for dir in [&store, &index, &modules] {
            if output::skip_cache_writes() { break; }
            if let Err(e) = std::fs::create_dir_all(dir) { output::cache_failure(dir, e); }
        }
        // A run that caches in its workspace finds entries in the read-only home cache alone, and keeps no file stamps:
        // what it records lands in its own cache, which the project could have written, and is never looked up.
        let stamps_dir = base.is_none().then_some(stamps_dir);
        let read = base.unwrap_or(root);
        UserCache {
            read_store: read.join("artifacts"),
            read_index: read.join("index"),
            read_modules: read.join("modules"),
            store,
            index,
            modules,
            stamps_dir,
            file_stamps: RwLock::new(None),
            staged: None,
        }
    }

    /// The user's cache with `staged`, the index entries of a downloaded archive not yet admitted, read where its own
    /// index has none: what a lookup of the archive's package's modules finds once it is admitted, from which `leap cache
    /// get` computes the keys it admits. It keeps no file stamps.
    pub(crate) fn with_staged(staged: PathBuf) -> UserCache {
        let mut cache = UserCache::open();
        cache.stamps_dir = None;
        cache.staged = Some(staged);
        cache
    }

    /// Preload the workspace's settled file-stamp cache before a parallel lookup batch.
    pub(crate) fn preload_stamps(&self, canon_ws: &Path) {
        if let Some(dir) = &self.stamps_dir
            && let Ok(guard) = self.file_stamps.read()
            && guard.is_none()
        {
            drop(guard);
            if let Ok(mut w) = self.file_stamps.write()
                && w.is_none()
            {
                *w = Some(FileStampStore::open(dir, canon_ws));
            }
        }
    }

    /// Persist any newly verified settled stamps and drop the in-memory stamp table (e.g. before `fork()`).
    pub(crate) fn flush_and_release_stamps(&self) {
        let store = self.file_stamps.write().ok().and_then(|mut w| w.take());
        if let Some(store) = store {
            store.flush();
        }
    }

    /// Whether the workspace file-stamp table is currently loaded in memory.
    pub(crate) fn stamps_loaded(&self) -> bool {
        self.file_stamps.read().is_ok_and(|g| g.is_some())
    }

    /// Cheap check whether the cache's index directory has at least one entry.
    pub(crate) fn has_index_entries(&self) -> bool {
        std::fs::read_dir(&self.read_index).ok().and_then(|mut it| it.next()).is_some()
    }

    fn digest_for_file(&self, path: &Path, canon_ws: Option<&Path>) -> Option<Hash> {
        if let (Some(dir), Some(ws)) = (&self.stamps_dir, canon_ws) {
            if let Ok(guard) = self.file_stamps.read()
                && let Some(store) = guard.as_ref()
            {
                return store.digest_for_file(path);
            }
            if let Ok(mut w) = self.file_stamps.write()
                && w.is_none()
            {
                *w = Some(FileStampStore::open(dir, ws));
            }
            if let Ok(guard) = self.file_stamps.read()
                && let Some(store) = guard.as_ref()
            {
                return store.digest_for_file(path);
            }
        }
        std::fs::metadata(path).ok().filter(|m| m.is_file())?;
        file_digest(path)
    }

    fn verify_blake3_hash(&self, path: &Path, expected: &Hash, canon_ws: Option<&Path>) -> bool {
        self.digest_for_file(path, canon_ws).is_some_and(|actual| actual == *expected)
    }

    fn verify_blake3(&self, path: &Path, expected_hex: &str, canon_ws: Option<&Path>) -> bool {
        let Ok(expected) = crate::artifact::of_hex(expected_hex) else { return false };
        self.verify_blake3_hash(path, &expected, canon_ws)
    }

    /// Compute a module's key from `path`, reusing the workspace's settled `(lstat, stat) -> blake3`
    /// file-stamp store when `stamps_dir` is active so unchanged `.lean` files avoid `open`/`read`/BLAKE3
    /// on repeat builds while sharing one per-path digest entry across binaries, toolchains, and settings.
    pub(crate) fn module_key_for_file(
        &self,
        path: &Path,
        base: &Hash,
        module: &str,
        settings: &str,
        native_key: Option<&str>,
        canon_ws: &Path,
    ) -> Option<Hash> {
        let source_digest = self.digest_for_file(path, Some(canon_ws))?;
        Some(Self::module_key_with_natives_from_digest(base, module, &source_digest, settings, native_key))
    }

    /// The module key of module `module`, built over the toolchain's set `base` (its identity), with source `source` and
    /// Lake settings `settings`.
    pub(crate) fn module_key(base: &Hash, module: &str, source: &[u8], settings: &str) -> Hash {
        Self::module_key_of(env!("LEAP_BUILD_ID"), base, module, source, settings)
    }

    /// Like [`UserCache::module_key`], folding in `native_key` when the module belongs to or transitively imports a
    /// library with native link inputs. When `native_key` is `None` (pure-Lean modules), returns the exact same hash
    /// as [`UserCache::module_key`].
    pub(crate) fn module_key_with_natives(
        base: &Hash,
        module: &str,
        source: &[u8],
        settings: &str,
        native_key: Option<&str>,
    ) -> Hash {
        let source_digest = *blake3::hash(source).as_bytes();
        Self::module_key_with_natives_from_digest(base, module, &source_digest, settings, native_key)
    }

    fn module_key_with_natives_from_digest(
        base: &Hash,
        module: &str,
        source_digest: &Hash,
        settings: &str,
        native_key: Option<&str>,
    ) -> Hash {
        let mk = Self::module_key_of_digest(env!("LEAP_BUILD_ID"), base, module, source_digest, settings);
        let Some(nk) = native_key else { return mk };
        static H: std::sync::LazyLock<blake3::Hasher> =
            std::sync::LazyLock::new(|| blake3::Hasher::new_derive_key("leap module cache v3: module+natives"));
        let mut h = H.clone();
        h.update(&mk);
        h.update(&(nk.len() as u64).to_le_bytes());
        h.update(nk.as_bytes());
        *h.finalize().as_bytes()
    }

    /// [`UserCache::module_key`] as the binary of build identity `build` computes it.
    fn module_key_of(build: &str, base: &Hash, module: &str, source: &[u8], settings: &str) -> Hash {
        let source_digest = *blake3::hash(source).as_bytes();
        Self::module_key_of_digest(build, base, module, &source_digest, settings)
    }

    fn module_key_of_digest(build: &str, base: &Hash, module: &str, source_digest: &Hash, settings: &str) -> Hash {
        static H: std::sync::LazyLock<blake3::Hasher> =
            std::sync::LazyLock::new(|| blake3::Hasher::new_derive_key("leap module cache v4: module"));
        let mut h = H.clone();
        h.update(build.as_bytes());
        h.update(base);
        for part in [module.as_bytes(), source_digest.as_slice(), settings.as_bytes()] {
            h.update(&(part.len() as u64).to_le_bytes());
            h.update(part);
        }
        *h.finalize().as_bytes()
    }

    /// The key of the module of module key `module` with direct imports' artifacts `imports`.
    pub(crate) fn key(module: &Hash, imports: &[Hash]) -> Hash {
        static H: std::sync::LazyLock<blake3::Hasher> =
            std::sync::LazyLock::new(|| blake3::Hasher::new_derive_key("leap module cache v3"));
        let mut h = H.clone();
        h.update(module);
        for import in imports {
            h.update(import);
        }
        *h.finalize().as_bytes()
    }

    /// The interface-keyed cache key of the module of module key `module`, module-system flag `is_module`, and
    /// visibility-projected `import_trace` (`build::interface::compute_import_and_trans`).
    pub(crate) fn interface_key(module: &Hash, is_module: bool, import_trace: &Hash) -> Hash {
        static H: std::sync::LazyLock<blake3::Hasher> =
            std::sync::LazyLock::new(|| blake3::Hasher::new_derive_key("leap module cache v3: iface"));
        let mut h = H.clone();
        h.update(module);
        h.update(&[u8::from(is_module)]);
        h.update(import_trace);
        *h.finalize().as_bytes()
    }

    /// Whether the cache has an entry under a key of module key `module`.
    pub(crate) fn has_module(&self, module: &Hash) -> bool {
        self.read_modules.join(crate::artifact::hex(module)).exists()
    }

    /// The store, where each artifact is the file its hash names.
    pub(crate) fn store(&self) -> &Path {
        &self.read_store
    }

    /// Look up `key` for `source` in `workspace`: prefers Leap's own source-built entry (portable or
    /// source-path-scoped), and when `!leap_only` falls back to a workspace-, source-, and stock-file-scoped
    /// `.olean` conversion (`Origin::StandIn`) so unknown stock provenance never leaks across checkouts, distinct
    /// lexical symlinks, or rebuilt `.olean`s, while preserving same-checkout warm hits and `--no-olean` independence.
    pub(crate) fn lookup_in(&self, key: &Hash, source: &Path, workspace: &Path, leap_only: bool) -> Option<Entry> {
        self.lookup_in_prefer(key, source, workspace, leap_only, None)
    }

    /// Like [`UserCache::lookup_in`], additionally preserving `preferred_stand_in` when `!leap_only` and this
    /// workspace's stand-in slot still holds that exact validated artifact (preventing a later source build in
    /// another workspace from invalidating a warm mixed workspace's downstream dependents).
    pub(crate) fn lookup_in_prefer(
        &self,
        key: &Hash,
        source: &Path,
        workspace: &Path,
        leap_only: bool,
        preferred_stand_in: Option<&Hash>,
    ) -> Option<Entry> {
        let canon_ws = canonical_path(workspace);
        let norm_src = normalize_source(source);
        let real_src = canonical_path(&norm_src);
        self.lookup_in_precomputed(key, &norm_src, &real_src, &canon_ws, leap_only, preferred_stand_in)
    }

    /// Like [`UserCache::lookup_in_prefer`], reusing already-normalized/canonicalized workspace and source paths.
    pub(crate) fn lookup_in_precomputed(
        &self,
        key: &Hash,
        norm_src: &Path,
        real_src: &Path,
        canon_ws: &Path,
        leap_only: bool,
        preferred_stand_in: Option<&Hash>,
    ) -> Option<Entry> {
        let mut stand_in_checked = false;
        if !leap_only
            && let Some(pref) = preferred_stand_in
        {
            match self.lookup_stand_in_precomputed(key, norm_src, real_src, canon_ws, Some(pref)) {
                StandInLookup::Hit(entry) => return Some(entry),
                StandInLookup::Miss => stand_in_checked = true,
                StandInLookup::OtherArtifact => {}
            }
        }
        if let Some(entry) = self.lookup_with_workspace_precomputed(key, norm_src, Some(real_src), Some(canon_ws))
            && (!leap_only || leap_built(self, &entry))
        {
            return Some(entry);
        }
        if leap_only || stand_in_checked {
            return None;
        }
        match self.lookup_stand_in_precomputed(key, norm_src, real_src, canon_ws, None) {
            StandInLookup::Hit(entry) => Some(entry),
            StandInLookup::Miss | StandInLookup::OtherArtifact => None,
        }
    }

    fn lookup_stand_in_precomputed(
        &self,
        key: &Hash,
        norm_src: &Path,
        real_src: &Path,
        canon_ws: &Path,
        expected_artifact: Option<&Hash>,
    ) -> StandInLookup {
        let Some(cand) = self.read_stand_in_candidate(key, norm_src, real_src, canon_ws) else {
            return StandInLookup::Miss;
        };
        if let Some(expected) = expected_artifact
            && cand.artifact != *expected
        {
            return StandInLookup::OtherArtifact;
        }
        match self.validate_candidate_ref(&cand, canon_ws) {
            Some(entry) => StandInLookup::Hit(entry),
            None => StandInLookup::Miss,
        }
    }

    /// Phase 1 of batch lookup: read index metadata and check artifact presence/scoping without hashing
    /// `stock_files` or `reads`, so callers can resolve topological artifact keys before validating files in parallel.
    /// When `!leap_only` and `preferred_stand_in` matches this workspace's stand-in slot, returns that candidate first;
    /// if it later fails Phase 2 validation (e.g. modified `.olean`), callers fall back to
    /// [`UserCache::lookup_in_precomputed`] which falls through to any valid source-built entry at `key`.
    pub(crate) fn read_candidate(
        &self,
        key: &Hash,
        norm_src: &Path,
        real_src: &Path,
        canon_ws: &Path,
        leap_only: bool,
        preferred_stand_in: Option<&Hash>,
    ) -> Option<CandidateEntry> {
        let mut other_stand_in = None;
        let mut stand_in_checked = false;
        if !leap_only
            && let Some(pref) = preferred_stand_in
        {
            stand_in_checked = true;
            if let Some(cand) = self.read_stand_in_candidate(key, norm_src, real_src, canon_ws) {
                if cand.artifact == *pref {
                    return Some(cand);
                }
                other_stand_in = Some(cand);
            }
        }
        if let Some((path, entry)) = self.read_index_typed(key) {
            let (cand_path, cand_entry, scoped) = if entry.path_dependent == Some(true) {
                let path_key = key_for_path(key, norm_src, real_src);
                self.read_index_typed(&path_key).map(|(p, e)| (p, e, true))
            } else {
                Some((path, entry, false))
            }
            .map_or((None, None, false), |(p, e, s)| (Some(p), Some(e), s));
            if let (Some(cand_path), Some(cand_entry)) = (cand_path, cand_entry)
                && let Some(cand) = self.parse_candidate(
                    cand_entry,
                    &cand_path,
                    norm_src,
                    scoped.then_some((norm_src, real_src)),
                    Vec::new(),
                    scoped,
                    false,
                )
                && (!leap_only || leap_built_artifact(self, &cand.artifact))
            {
                return Some(cand);
            }
        }
        if leap_only {
            return None;
        }
        if other_stand_in.is_some() {
            return other_stand_in;
        }
        if stand_in_checked {
            return None;
        }
        self.read_stand_in_candidate(key, norm_src, real_src, canon_ws)
    }

    fn read_stand_in_candidate(
        &self,
        key: &Hash,
        norm_src: &Path,
        real_src: &Path,
        canon_ws: &Path,
    ) -> Option<CandidateEntry> {
        let skey = stand_in_key(key, canon_ws, norm_src, real_src);
        let (path, mut entry) = self.read_index_typed(&skey)?;
        if entry.workspace.as_str() != Some(canon_ws.to_string_lossy().as_ref()) {
            return None;
        }
        let stock_files_raw = entry.stock_files.take()?;
        if stock_files_raw.is_empty() {
            return None;
        }
        let mut stock_files = Vec::with_capacity(stock_files_raw.len());
        for item in stock_files_raw {
            let RawStockItem::Pair(file, hash_hex) = item else { return None };
            let hash = crate::artifact::of_hex(&hash_hex).ok()?;
            stock_files.push((file, hash));
        }
        self.parse_candidate(entry, &path, norm_src, Some((norm_src, real_src)), stock_files, true, true)
    }

    /// Phase 2 of batch lookup: validate `stock_files`, `reads`, and `missing_reads` of a [`CandidateEntry`].
    pub(crate) fn validate_candidate_ref(&self, cand: &CandidateEntry, canon_ws: &Path) -> Option<Entry> {
        self.validate_candidate_ref_in(cand, Some(canon_ws))
    }

    fn validate_candidate_ref_in(&self, cand: &CandidateEntry, canon_ws: Option<&Path>) -> Option<Entry> {
        let mut stock_files = Vec::with_capacity(cand.stock_files.len());
        for (file, hash) in &cand.stock_files {
            // Verify the recorded current path directly (without canonicalizing away symlinks) so retargeting a
            // symlink invalidates even if the old target file still exists on disk.
            if !self.verify_blake3_hash(Path::new(file), hash, canon_ws) {
                return None;
            }
            stock_files.push(PathBuf::from(file));
        }
        let (reads, missing_reads, has_external_abs) =
            self.validate_reads_typed(&cand.reads, &cand.norm_src, canon_ws, cand.path_dependent)?;
        Some(Entry {
            artifact: cand.artifact,
            messages: cand.messages.clone(),
            reads,
            missing_reads,
            stock_files,
            path_dependent: cand.path_dependent,
            has_external_abs,
            stand_in: cand.stand_in,
            self_digests: cand.self_digests,
        })
    }

    #[allow(clippy::too_many_arguments)]
    fn parse_candidate(
        &self,
        entry: RawIndexEntry,
        path: &Path,
        source: &Path,
        expected_source_path: Option<(&Path, &Path)>,
        stock_files: Vec<(String, Hash)>,
        path_dependent: bool,
        from_stand_in: bool,
    ) -> Option<CandidateEntry> {
        if let Some((norm_src, real_src)) = expected_source_path {
            if entry.source_path.as_str() != Some(norm_src.to_string_lossy().as_ref()) {
                return None;
            }
            if entry.real_source_path.as_str() != Some(real_src.to_string_lossy().as_ref()) {
                return None;
            }
        } else if entry.source_path.is_present()
            || entry.real_source_path.is_present()
            || entry.workspace.is_present()
        {
            return None;
        }
        let artifact = crate::artifact::of_hex(entry.artifact.as_str().expect("an index entry's artifact"))
            .unwrap_or_else(|e| panic!("{}: {e}", path.display()));
        let stored = crate::artifact::path(&self.read_store, &artifact);
        if !stored.is_file() || crate::build::partial::evicted(&artifact, &stored) {
            return None;
        }
        let reads = entry.reads.expect("an index entry's reads");
        let messages = match entry.messages {
            RawOptString::Str(s) => s,
            RawOptString::Missing | RawOptString::Other => panic!("an index entry's messages"),
        };
        let self_digests = entry.self_digests;
        let stand_in = if from_stand_in {
            Some(true)
        } else {
            entry.stand_in
        };
        Some(CandidateEntry {
            artifact,
            messages,
            reads,
            stock_files,
            norm_src: source.to_path_buf(),
            path_dependent,
            from_stand_in,
            stand_in,
            self_digests,
        })
    }

    /// The entry of `key`, when the store has its artifact and the files the module read are unchanged: those its entry
    /// names relative to the directory of the module's source `source`, as [`UserCache::record`] keeps them, so that an
    /// entry another machine's build made serves a checkout of the same package anywhere. When the module observed or
    /// embedded its source path, lookup redirects to the entry scoped to both `source`'s lexical path (matching Lake's
    /// `mod.leanFile`) and its canonical target (so symlink retargeting with identical bytes still invalidates).
    #[cfg(test)]
    pub(crate) fn lookup(&self, key: &Hash, source: &Path) -> Option<Entry> {
        let norm_src = normalize_source(source);
        self.lookup_with_workspace_precomputed(key, &norm_src, None, None)
    }

    fn lookup_with_workspace_precomputed(
        &self,
        key: &Hash,
        norm_src: &Path,
        real_src: Option<&Path>,
        canon_ws: Option<&Path>,
    ) -> Option<Entry> {
        let (path, entry) = self.read_index_typed(key)?;
        let cand = if entry.path_dependent == Some(true) {
            let owned_real;
            let real_src = match real_src {
                Some(r) => r,
                None => {
                    owned_real = canonical_path(norm_src);
                    &owned_real
                }
            };
            let path_key = key_for_path(key, norm_src, real_src);
            let (scoped_path, scoped_entry) = self.read_index_typed(&path_key)?;
            self.parse_candidate(scoped_entry, &scoped_path, norm_src, Some((norm_src, real_src)), Vec::new(), true, false)?
        } else {
            self.parse_candidate(entry, &path, norm_src, None, Vec::new(), false, false)?
        };
        self.validate_candidate_ref_in(&cand, canon_ws)
    }

    fn read_index_text(&self, key: &Hash) -> Option<(PathBuf, String)> {
        let name = crate::artifact::hex(key);
        let local = self.read_index.join(&name);
        // An archive's staged entry is read where the cache has none, and over a path-dependent marker, which admitting
        // the archive replaces with it ([`yields_to`]).
        let path = match self.staged.as_ref().map(|dir| dir.join(&name)).filter(|staged| staged.exists()) {
            Some(staged) if !local.exists() || yields_to(&local, &staged) => staged,
            _ => local,
        };
        match std::fs::read_to_string(&path) {
            Ok(text) => Some((path, text)),
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => None,
            Err(e) => panic!("{}: {e}", path.display()),
        }
    }

    fn read_index(&self, key: &Hash) -> Option<(PathBuf, serde_json::Value)> {
        let (path, text) = self.read_index_text(key)?;
        let entry: serde_json::Value = serde_json::from_str(&text).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
        Some((path, entry))
    }

    fn read_index_typed(&self, key: &Hash) -> Option<(PathBuf, RawIndexEntry)> {
        let (path, text) = self.read_index_text(key)?;
        let entry: RawIndexEntry = serde_json::from_str(&text).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
        Some((path, entry))
    }

    fn validate_reads_typed(
        &self,
        reads_raw: &[RawReadItem],
        source: &Path,
        canon_ws: Option<&Path>,
        allow_abs: bool,
    ) -> Option<(Vec<PathBuf>, Vec<PathBuf>, bool)> {
        let dir = source.parent().expect("a source's directory");
        let mut reads = Vec::new();
        let mut missing_reads = Vec::new();
        let mut has_external_abs = false;
        for item in reads_raw {
            let RawReadItem::Obj(entry) = item else { return None };
            let kind = entry.kind.as_deref()?;
            let raw_path = entry.path.as_deref()?;
            if raw_path.is_empty() {
                return None;
            }
            let hash = match &entry.hash {
                RawReadHash::Str(s) => Some(s.as_str()),
                RawReadHash::Null => None,
                RawReadHash::Missing | RawReadHash::Invalid => return None,
            };
            let rel = Path::new(raw_path);
            let file = match kind {
                "cwd" => {
                    if rel.is_absolute() {
                        return None;
                    }
                    canon_ws?.join(rel)
                }
                "source_rel" => {
                    if rel.is_absolute() {
                        return None;
                    }
                    dir.join(rel)
                }
                "parent_rel" => {
                    if rel.is_absolute() {
                        return None;
                    }
                    let up = leading_parents(rel);
                    if !no_symlink_ancestors(dir, up) {
                        return None;
                    }
                    dir.join(rel)
                }
                "abs" => {
                    // Direct absolute reads are only valid in source-scoped entries, never portable ones.
                    if !allow_abs || !rel.is_absolute() {
                        return None;
                    }
                    rel.to_path_buf()
                }
                "external_abs" => {
                    if !rel.is_absolute() {
                        return None;
                    }
                    has_external_abs = true;
                    rel.to_path_buf()
                }
                _ => return None,
            };
            match hash {
                Some(hash) => {
                    if !self.verify_blake3(&file, hash, canon_ws) {
                        return None;
                    }
                    reads.push(file);
                }
                None => match std::fs::metadata(&file) {
                    Err(e) if e.kind() == std::io::ErrorKind::NotFound => missing_reads.push(file),
                    _ => return None,
                },
            }
        }
        Some((reads, missing_reads, has_external_abs))
    }

    /// The store's artifact `artifact` in the build's store `build` as well.
    pub(crate) fn fetch(&self, artifact: &Hash, build: &Path) {
        let target = crate::artifact::path(build, artifact);
        link(&crate::artifact::path(&self.read_store, artifact), &target)
            .unwrap_or_else(|e| output::fatal(format_args!("fetch artifact into {}", target.display()), e));
    }

    /// Record the artifact `artifact` of the build's store `build` as `key`'s, a key of module key `module`, with the
    /// module's messages `messages` and the files `reads` its elaboration read. Fails closed (returns `false` without
    /// writing an index entry) if any observed read cannot be hashed or classified safely (never drops a read). When
    /// `path_dependent` is true (or an arbitrary absolute read requires source scoping), the entry is stored under a
    /// key scoped to both the lexical source path and its canonical target, with a redirect marker at `key`.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn record(
        &self,
        module: &Hash,
        key: &Hash,
        artifact: &Hash,
        messages: &str,
        reads: &[ObservedRead],
        source: &Path,
        workspace: &Path,
        build: &Path,
        path_dependent: bool,
    ) -> bool {
        let scope = if path_dependent { Scope::PathDependent } else { Scope::Portable };
        self.record_with_interface(module, key, None, None, artifact, messages, reads, source, workspace, None, build, scope)
    }

    /// Like [`UserCache::record`], with the entry's [`Scope`] `scope`, additionally publishing under `iface_key` and
    /// storing `self_digests` so downstream `module` builds can reuse this artifact across private edits to its
    /// imports. An absolute read of the module's own tree makes it [`Scope::PathDependent`].
    #[allow(clippy::too_many_arguments)]
    pub(super) fn record_with_interface(
        &self,
        module: &Hash,
        key: &Hash,
        iface_key: Option<&Hash>,
        self_digests: Option<crate::build::interface::SelfDigests>,
        artifact: &Hash,
        messages: &str,
        reads: &[ObservedRead],
        source: &Path,
        workspace: &Path,
        module_name: Option<&str>,
        build: &Path,
        scope: Scope,
    ) -> bool {
        if output::skip_cache_writes() { return false; }
        let norm_src = normalize_source(source);
        let dir = norm_src.parent().expect("a source's directory");
        let canon_ws = canonical_path(workspace);
        let norm_ws = normalize_source(workspace);
        let mod_root = module_name.and_then(|n| module_source_root(&norm_src, n));
        let canon_mod_root = mod_root.as_ref().map(|r| canonical_path(r));
        let mut scope = scope;
        let mut recorded_reads: Vec<serde_json::Value> = Vec::with_capacity(reads.len());
        for read in reads {
            if read.raw.as_os_str().is_empty() || !read.abs.is_absolute() {
                return false;
            }
            let clean_abs = normalize_source(&read.abs);
            let (kind, stored_path, check_path) = if !read.raw.is_absolute() {
                let expected = normalize_source(&canon_ws.join(&read.raw));
                if clean_abs != expected {
                    return false;
                }
                ("cwd", read.raw.clone(), expected)
            } else {
                let clean_raw = normalize_source(&read.raw);
                let in_ws = clean_abs.starts_with(&canon_ws) || clean_abs.starts_with(&norm_ws);
                let in_mod_tree = in_ws
                    || mod_root.as_ref().is_some_and(|r| clean_abs.starts_with(r))
                    || canon_mod_root.as_ref().is_some_and(|r| clean_abs.starts_with(r));
                if read.source_relative {
                    if clean_raw != clean_abs {
                        return false;
                    }
                    if let Ok(rel) = clean_raw.strip_prefix(dir)
                        && !rel.as_os_str().is_empty()
                        && !rel.is_absolute()
                    {
                        ("source_rel", rel.to_path_buf(), clean_raw)
                    } else {
                        let rel = relative(dir, &clean_abs);
                        let up = leading_parents(&rel);
                        if !rel.as_os_str().is_empty() && !rel.is_absolute() && (up == 0 || no_symlink_ancestors(dir, up)) {
                            ("parent_rel", rel, clean_abs)
                        } else {
                            scope = Scope::PathDependent;
                            ("abs", clean_abs.clone(), clean_abs)
                        }
                    }
                } else if !in_mod_tree && !clean_abs.starts_with(dir) {
                    // Fixed absolute read outside the workspace and package tree (e.g. toolchain `cadical`):
                    // reusable across worktrees on this machine via exact BLAKE3 validation, omitted from packs.
                    ("external_abs", clean_abs.clone(), clean_abs)
                } else {
                    scope = Scope::PathDependent;
                    ("abs", clean_abs.clone(), clean_abs)
                }
            };
            let hash: Option<String> = match std::fs::metadata(&check_path) {
                Ok(meta) if meta.is_file() => match std::fs::read(&check_path) {
                    Ok(bytes) => Some(blake3::hash(&bytes).to_hex().to_string()),
                    Err(_) => return false,
                },
                Err(e) if e.kind() == std::io::ErrorKind::NotFound => None,
                _ => return false,
            };
            recorded_reads.push(serde_json::json!({
                "kind": kind,
                "path": stored_path.to_string_lossy(),
                "hash": hash,
            }));
        }
        let target = crate::artifact::path(&self.store, artifact);
        if let Err(e) = link(&crate::artifact::path(build, artifact), &target) {
            output::cache_failure(&target, e);
            return false;
        }
        let real_src = canonical_path(&norm_src);
        let site = Site { source: &norm_src, real_source: &real_src, workspace: &canon_ws, package_root: mod_root.as_deref() };
        self.write_source_index(key, iface_key, artifact, messages, &recorded_reads, &site, scope, self_digests);
        self.touch_module_mark(module);
        !output::skip_cache_writes()
    }

    #[allow(clippy::too_many_arguments)]
    fn write_source_index(
        &self,
        key: &Hash,
        iface_key: Option<&Hash>,
        artifact: &Hash,
        messages: &str,
        recorded_reads: &[serde_json::Value],
        site: &Site<'_>,
        scope: Scope,
        self_digests: Option<crate::build::interface::SelfDigests>,
    ) {
        let mut entry = serde_json::json!({"artifact": crate::artifact::hex(artifact), "messages": messages, "reads": recorded_reads});
        if let Ok(origin) = crate::artifact::Artifact::read_origin(&crate::artifact::path(&self.store, artifact)) {
            entry["stand_in"] = serde_json::Value::Bool(origin == crate::artifact::Origin::StandIn);
        }
        if let Some(d) = self_digests {
            entry["self_digests"] = serde_json::to_value(d).expect("self_digests");
        }
        match scope {
            Scope::Portable => {
                self.write_index(key, &entry);
                if let Some(ik) = iface_key {
                    self.write_index(ik, &entry);
                }
            }
            Scope::PathDependent => {
                for k in std::iter::once(key).chain(iface_key) {
                    self.write_scoped(k, entry.clone(), site.source);
                    self.write_index(k, &serde_json::json!({"path_dependent": true}));
                }
            }
            Scope::Conditional { prefix } => self.write_conditional(key, iface_key, entry, site, prefix),
        }
    }

    /// Write `entry` under `key` scoped to the source path `norm_src`, returning its scoped form.
    fn write_scoped(&self, key: &Hash, mut entry: serde_json::Value, norm_src: &Path) -> serde_json::Value {
        let real_src = canonical_path(norm_src);
        entry["source_path"] = serde_json::Value::from(norm_src.to_string_lossy());
        entry["real_source_path"] = serde_json::Value::from(real_src.to_string_lossy());
        self.write_index(&key_for_path(key, norm_src, &real_src), &entry);
        entry
    }

    /// Write the [`Scope::Conditional`] entry `entry` (unscoped) of the module at `site` under `key`: scoped to its
    /// source path, with a marker at `key` naming it for verification at other paths. When the marker names an entry
    /// that is this one, made at another site whose paths all differ from this one's with lengths of the other parity,
    /// `key` gets the entry, portable: the module's elaboration was the same at both, as far as its `fileName`, its
    /// resolved path and its working directory could tell them apart. A portable entry the cache has for `key` stays.
    /// The interface key `iface_key` gets the portable entry when `key` does, else a scoped one.
    fn write_conditional(&self, key: &Hash, iface_key: Option<&Hash>, entry: serde_json::Value, site: &Site<'_>, prefix: Option<(usize, Hash)>) {
        let scoped = self.write_scoped(key, entry.clone(), site.source);
        // A portable entry that is this one stays.
        let portable = |c: &Self, k: &Hash| {
            c.read_index(k).is_some_and(|(_, e)| e.get("path_dependent").and_then(|v| v.as_bool()) != Some(true) && same_entry(&e, &entry))
        };
        if let Some(ik) = iface_key && !portable(self, ik) {
            self.write_scoped(ik, entry.clone(), site.source);
            self.write_index(ik, &serde_json::json!({"path_dependent": true}));
        }
        if portable(self, key) {
            return;
        }
        // A file outside the package tree that a build of the module read at its full path may be named through its
        // path (`../x`, kept in a reference by an earlier command): the same file for both sites, another for a third.
        let external = entry["reads"].as_array().is_some_and(|r| r.iter().any(|r| r.get("kind").and_then(|k| k.as_str()) == Some("external_abs")));
        if let Some((_, marker)) = self.read_index(key)
            && let Some(verify) = marker.get("verify")
            && let Some(other) = Site::of_marker(verify)
            && let Some((_, other_entry)) = self.read_index(&key_for_path(key, other.source, other.real_source))
            && same_entry(&other_entry, &entry)
        {
            if site.apart_from(&other) && !external {
                self.write_index(key, &entry);
                if let Some(ik) = iface_key {
                    self.write_index(ik, &entry);
                }
                return;
            }
            // The marker names this entry, verifiable by its prefix: it stays.
            if prefix.is_none() && verify.get("prefix").is_some_and(|p| !p.is_null()) {
                return;
            }
        }
        let mut verify = serde_json::json!({
            "source_path": scoped["source_path"],
            "real_source_path": scoped["real_source_path"],
            "workspace": site.workspace.to_string_lossy(),
            "package_root": site.package_root.map(|r| r.to_string_lossy().into_owned()),
            "prefix": serde_json::Value::Null,
        });
        if let Some((last, digest)) = prefix {
            verify["prefix"] = serde_json::json!([last, crate::artifact::hex(&digest)]);
        }
        self.write_index(key, &serde_json::json!({"path_dependent": true, "verify": verify}));
    }

    /// The entry of `key` another source path made, which serves `source` in `workspace` once the module is verified
    /// here ([`Scope::Conditional`]): its artifact is in the store and the files it read, relative to `source`, are
    /// unchanged.
    pub(crate) fn lookup_unverified(&self, key: &Hash, source: &Path, workspace: &Path, leap_only: bool) -> Option<Unverified> {
        let canon_ws = canonical_path(workspace);
        let norm_src = normalize_source(source);
        let (_, marker) = self.read_index(key)?;
        let verify = marker.get("verify")?;
        let other_src = verify.get("source_path").and_then(|v| v.as_str())?;
        let other_real = verify.get("real_source_path").and_then(|v| v.as_str())?;
        if other_src == norm_src.to_string_lossy() {
            return None;
        }
        let prefix = match verify.get("prefix")? {
            serde_json::Value::Null => None,
            p => Some((p.get(0)?.as_u64()? as usize, crate::artifact::of_hex(p.get(1)?.as_str()?).ok()?)),
        };
        let (other_src, other_real) = (Path::new(other_src), Path::new(other_real));
        let (path, text) = self.read_index_text(&key_for_path(key, other_src, other_real))?;
        let raw_entry: RawIndexEntry = serde_json::from_str(&text).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
        if raw_entry
            .reads
            .as_ref()?
            .iter()
            .any(|r| matches!(r, RawReadItem::Obj(e) if e.kind.as_deref() == Some("abs")))
        {
            return None;
        }
        let cand = self.parse_candidate(raw_entry, &path, &norm_src, Some((other_src, other_real)), Vec::new(), true, false)?;
        let mut entry = self.validate_candidate_ref(&cand, &canon_ws)?;
        if leap_only && !leap_built(self, &entry) {
            return None;
        }
        let scoped: serde_json::Value = serde_json::from_str(&text).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
        entry.path_dependent = true;
        Some(Unverified { entry, prefix, scoped })
    }

    /// Record `u`'s entry for `source` in `workspace` (of module `module_name`, module key `module`, interface key
    /// `iface_key`), where the module was verified.
    pub(crate) fn record_verified(&self, module: &Hash, key: &Hash, iface_key: Option<&Hash>, u: &Unverified, source: &Path, workspace: &Path, module_name: &str) {
        if output::skip_cache_writes() { return; }
        let norm_src = normalize_source(source);
        let real_src = canonical_path(&norm_src);
        let canon_ws = canonical_path(workspace);
        let root = module_source_root(&norm_src, module_name);
        let site = Site { source: &norm_src, real_source: &real_src, workspace: &canon_ws, package_root: root.as_deref() };
        let mut entry = u.scoped.clone();
        let fields = entry.as_object_mut().expect("an index entry");
        fields.remove("source_path");
        fields.remove("real_source_path");
        self.write_conditional(key, iface_key, entry, &site, u.prefix);
        self.touch_module_mark(module);
    }

    /// Record a converted stock `.olean` (`Origin::StandIn`) under a workspace- and source-scoped key bound to the
    /// exact `(current_path, blake3)` pairs consumed during conversion (`stock_files`), leaving `index/<key>` untouched
    /// so portable source builds and `--no-olean` remain independent and unknown stock provenance never crosses
    /// checkouts. Fails closed (declines to publish) if `stock_files` is empty or if any current path on disk no longer
    /// matches the consumed hash (e.g. concurrent Lake replacement or symlink retargeting).
    #[allow(clippy::too_many_arguments)]
    pub(super) fn record_stand_in(
        &self,
        module: &Hash,
        key: &Hash,
        artifact: &Hash,
        messages: &str,
        source: &Path,
        workspace: &Path,
        stock_files: &[(PathBuf, Hash)],
        build: &Path,
    ) -> bool {
        self.record_stand_in_with_interface(module, key, None, None, artifact, messages, source, workspace, stock_files, build)
    }

    /// Like [`UserCache::record_stand_in`], additionally publishing under `iface_key` and storing `self_digests`.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn record_stand_in_with_interface(
        &self,
        module: &Hash,
        key: &Hash,
        iface_key: Option<&Hash>,
        self_digests: Option<crate::build::interface::SelfDigests>,
        artifact: &Hash,
        messages: &str,
        source: &Path,
        workspace: &Path,
        stock_files: &[(PathBuf, Hash)],
        build: &Path,
    ) -> bool {
        if output::skip_cache_writes() { return false; }
        if stock_files.is_empty() {
            return false;
        }
        let canon_ws = canonical_path(workspace);
        let mut hashed = Vec::with_capacity(stock_files.len());
        for (file, consumed_hash) in stock_files {
            let current = if file.is_absolute() { file.clone() } else { canon_ws.join(file) };
            let Ok(bytes) = std::fs::read(&current) else { return false };
            if blake3::hash(&bytes).as_bytes() != consumed_hash {
                return false;
            }
            hashed.push([current.to_string_lossy().into_owned(), crate::artifact::hex(consumed_hash)]);
        }
        let target = crate::artifact::path(&self.store, artifact);
        if let Err(e) = link(&crate::artifact::path(build, artifact), &target) {
            output::cache_failure(&target, e);
            return false;
        }
        let norm_src = normalize_source(source);
        let real_src = canonical_path(&norm_src);
        let mut entry = serde_json::json!({
            "artifact": crate::artifact::hex(artifact),
            "messages": messages,
            "reads": [],
            "workspace": canon_ws.to_string_lossy(),
            "source_path": norm_src.to_string_lossy(),
            "real_source_path": real_src.to_string_lossy(),
            "stock_files": hashed,
        });
        if let Some(d) = self_digests {
            entry["self_digests"] = serde_json::to_value(d).expect("self_digests");
        }
        self.write_index(&stand_in_key(key, &canon_ws, &norm_src, &real_src), &entry);
        if let Some(ik) = iface_key {
            self.write_index(&stand_in_key(ik, &canon_ws, &norm_src, &real_src), &entry);
        }
        self.touch_module_mark(module);
        !output::skip_cache_writes()
    }

    /// Record a kernel-repacked artifact (`new_artifact`, built from `old_artifact` after an interface-key hit at
    /// `iface_key`) under `exact_key` (and refresh `iface_key`), preserving all validated metadata (`messages`, `reads`,
    /// `stock_files`, scoping, `self_digests`) verbatim from the original index entry.
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn record_repacked(
        &self,
        module: &Hash,
        exact_key: &Hash,
        iface_key: &Hash,
        old_artifact: &Hash,
        new_artifact: &Hash,
        source: &Path,
        workspace: &Path,
        build: &Path,
        leap_only: bool,
    ) -> bool {
        if output::skip_cache_writes() { return false; }
        let canon_ws = canonical_path(workspace);
        let norm_src = normalize_source(source);
        let real_src = canonical_path(&norm_src);
        let old_hex = crate::artifact::hex(old_artifact);
        let new_hex = crate::artifact::hex(new_artifact);

        // Locate the original index entry at `iface_key` (portable, path-dependent, or stand-in).
        enum Kind {
            Portable(serde_json::Value),
            PathScoped(serde_json::Value),
            StandIn(serde_json::Value),
        }
        let found = if let Some((_, entry)) = self.read_index(iface_key) {
            if entry.get("path_dependent").and_then(|v| v.as_bool()) == Some(true) {
                let pkey = key_for_path(iface_key, &norm_src, &real_src);
                self.read_index(&pkey)
                    .filter(|(_, e)| e.get("artifact").and_then(|v| v.as_str()) == Some(old_hex.as_str()))
                    .map(|(_, e)| Kind::PathScoped(e))
            } else if entry.get("artifact").and_then(|v| v.as_str()) == Some(old_hex.as_str()) {
                Some(Kind::Portable(entry))
            } else {
                None
            }
        } else {
            None
        }
        .or_else(|| {
            if leap_only {
                return None;
            }
            let skey = stand_in_key(iface_key, &canon_ws, &norm_src, &real_src);
            self.read_index(&skey)
                .filter(|(_, e)| e.get("artifact").and_then(|v| v.as_str()) == Some(old_hex.as_str()))
                .map(|(_, e)| Kind::StandIn(e))
        });
        let Some(kind) = found else { return false };

        let target = crate::artifact::path(&self.store, new_artifact);
        if let Err(e) = link(&crate::artifact::path(build, new_artifact), &target) {
            output::cache_failure(&target, e);
            return false;
        }
        match kind {
            Kind::Portable(mut e) => {
                e["artifact"] = serde_json::Value::String(new_hex);
                self.write_index(exact_key, &e);
                self.write_index(iface_key, &e);
            }
            Kind::PathScoped(mut e) => {
                e["artifact"] = serde_json::Value::String(new_hex);
                self.write_index(&key_for_path(exact_key, &norm_src, &real_src), &e);
                self.write_index(exact_key, &serde_json::json!({"path_dependent": true}));
                self.write_index(&key_for_path(iface_key, &norm_src, &real_src), &e);
                self.write_index(iface_key, &serde_json::json!({"path_dependent": true}));
            }
            Kind::StandIn(mut e) => {
                e["artifact"] = serde_json::Value::String(new_hex);
                self.write_index(&stand_in_key(exact_key, &canon_ws, &norm_src, &real_src), &e);
                self.write_index(&stand_in_key(iface_key, &canon_ws, &norm_src, &real_src), &e);
            }
        }
        self.touch_module_mark(module);
        !output::skip_cache_writes()
    }

    fn touch_module_mark(&self, module: &Hash) {
        if output::skip_cache_writes() { return; }
        let mark = self.modules.join(crate::artifact::hex(module));
        match std::fs::OpenOptions::new().write(true).create_new(true).open(&mark) {
            Ok(_) => {}
            Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => {}
            Err(e) => output::cache_failure(&mark, e),
        }
    }

    fn write_index(&self, key: &Hash, entry: &serde_json::Value) {
        if output::skip_cache_writes() { return; }
        let path = self.index.join(crate::artifact::hex(key));
        let staging = path.with_extension(format!("{}.tmp", std::process::id()));
        if let Err(e) = std::fs::write(&staging, entry.to_string()).and_then(|()| std::fs::rename(&staging, &path)) {
            let _ = std::fs::remove_file(&staging);
            output::cache_failure(&path, e);
        }
    }
}

/// Where a module was built: its source path, the path that resolves to, its workspace and its package root.
struct Site<'a> {
    source: &'a Path,
    real_source: &'a Path,
    workspace: &'a Path,
    package_root: Option<&'a Path>,
}

impl<'a> Site<'a> {
    /// The site a [`Scope::Conditional`] marker's `verify` names.
    fn of_marker(verify: &'a serde_json::Value) -> Option<Site<'a>> {
        let path = |f: &str| verify.get(f).and_then(|v| v.as_str()).map(Path::new);
        Some(Site { source: path("source_path")?, real_source: path("real_source_path")?, workspace: path("workspace")?, package_root: path("package_root") })
    }

    /// Whether each path of the two sites has lengths of opposite parity (so differs), a package root on both.
    fn apart_from(&self, other: &Site<'_>) -> bool {
        let opposite = |a: &Path, b: &Path| a.as_os_str().len() % 2 != b.as_os_str().len() % 2;
        let (Some(root), Some(other_root)) = (self.package_root, other.package_root) else { return false };
        opposite(self.source, other.source)
            && opposite(self.real_source, other.real_source)
            && opposite(self.workspace, other.workspace)
            && opposite(root, other_root)
    }
}

/// Whether two index entries of a module have the same artifact, messages and reads (in any order).
fn same_entry(a: &serde_json::Value, b: &serde_json::Value) -> bool {
    let reads = |e: &serde_json::Value| {
        let mut r: Vec<String> = e.get("reads").and_then(|v| v.as_array()).map(|a| a.iter().map(|x| x.to_string()).collect()).unwrap_or_default();
        r.sort();
        r
    };
    a.get("artifact") == b.get("artifact") && a.get("messages") == b.get("messages") && a.get("reads").is_some() && reads(a) == reads(b)
}

/// Whether the index file `local` yields to `incoming`, from a dependency archive: `local` is scoped to source paths
/// (a path-dependent marker) and `incoming` is portable.
pub(crate) fn yields_to(local: &Path, incoming: &Path) -> bool {
    let marker = |p: &Path| {
        std::fs::read_to_string(p).ok()
            .and_then(|t| serde_json::from_str::<serde_json::Value>(&t).ok())
            .map(|e| e.get("path_dependent").and_then(|v| v.as_bool()) == Some(true))
    };
    marker(local) == Some(true) && marker(incoming) == Some(false)
}

fn leading_parents(path: &Path) -> usize {
    path.components().take_while(|c| matches!(c, std::path::Component::ParentDir)).count()
}

/// Whether none of the `up` directory levels popped by `..` starting at `dir` is a symlink.
fn no_symlink_ancestors(dir: &Path, up: usize) -> bool {
    let mut cur = dir;
    for _ in 0..up {
        match std::fs::symlink_metadata(cur) {
            Ok(meta) if !meta.file_type().is_symlink() => {}
            _ => return false,
        }
        let Some(parent) = cur.parent() else { return false };
        cur = parent;
    }
    true
}

/// Normalize `source` to a clean lexical absolute path (removing `.` components) without resolving symlinks.
/// Compute the package source root of `source` for dotted Lean `module_name` by peeling matching trailing
/// components (e.g. `.../mathlib/Mathlib/Data/Nat/Basic.lean` for `Mathlib.Data.Nat.Basic` yields `.../mathlib`).
pub(crate) fn module_source_root(source: &Path, module_name: &str) -> Option<PathBuf> {
    let parts: Vec<&str> = module_name.split('.').collect();
    if parts.is_empty() {
        return None;
    }
    if source.file_stem().and_then(|s| s.to_str()) != Some(*parts.last()?) {
        return None;
    }
    let mut cur = source.parent()?;
    for &part in parts[..parts.len() - 1].iter().rev() {
        if cur.file_name().and_then(|s| s.to_str()) != Some(part) {
            return None;
        }
        cur = cur.parent()?;
    }
    Some(cur.to_path_buf())
}

fn is_clean_abs_path(bytes: &[u8]) -> bool {
    if bytes.is_empty() || bytes[0] != b'/' {
        return false;
    }
    if bytes.len() == 1 {
        return true;
    }
    if bytes[bytes.len() - 1] == b'/' {
        return false;
    }
    let mut i = 1usize;
    while i < bytes.len() {
        let start = i;
        while i < bytes.len() && bytes[i] != b'/' {
            i += 1;
        }
        let seg = &bytes[start..i];
        if seg.is_empty() || seg == b"." || seg == b".." {
            return false;
        }
        i += 1;
    }
    true
}

pub(crate) fn normalize_source(source: &Path) -> PathBuf {
    if is_clean_abs_path(source.as_os_str().as_encoded_bytes()) {
        return source.to_path_buf();
    }
    let abs = std::path::absolute(source).unwrap_or_else(|_| source.to_path_buf());
    let mut out = PathBuf::new();
    for comp in abs.components() {
        if !matches!(comp, std::path::Component::CurDir) {
            out.push(comp.as_os_str());
        }
    }
    out
}

pub(crate) fn canonical_path(path: &Path) -> PathBuf {
    std::fs::canonicalize(path).unwrap_or_else(|_| normalize_source(path))
}

/// Normalize and canonicalize each path in `sources`, caching canonicalized parent directories
/// so symlinked package/workspace roots are resolved once per unique parent instead of repeating
/// `std::fs::canonicalize` for every file. Produces the exact same `(norm_src, real_src)` pair as
/// `(normalize_source(p), canonical_path(&norm_src))`.
pub(crate) fn canonicalize_sources(sources: &[&Path]) -> Vec<(PathBuf, PathBuf)> {
    use std::path::Component;
    if sources.len() <= 8 {
        return sources
            .iter()
            .map(|p| {
                let norm = normalize_source(p);
                let real = canonical_path(&norm);
                (norm, real)
            })
            .collect();
    }
    fn split_normal(p: &Path) -> Option<(&Path, &std::ffi::OsStr, bool)> {
        let bytes = p.as_os_str().as_encoded_bytes();
        let trailing_slash = bytes.ends_with(b"/");
        let mut comps = p.components();
        let last = comps.next_back()?;
        let Component::Normal(name) = last else { return None };
        let parent = comps.as_path();
        if parent.as_os_str().is_empty() {
            return None;
        }
        Some((parent, name, trailing_slash))
    }
    let norms: Vec<PathBuf> = super::par::map(sources, |p| normalize_source(p));
    let mut unique_parents: Vec<&Path> = Vec::new();
    let mut seen_parents: rustc_hash::FxHashSet<&[u8]> = rustc_hash::FxHashSet::default();
    for norm in &norms {
        if let Some((parent, _, _)) = split_normal(norm)
            && seen_parents.insert(parent.as_os_str().as_encoded_bytes())
        {
            unique_parents.push(parent);
        }
    }
    let never = std::sync::atomic::AtomicBool::new(false);
    let resolved_parents = super::plan_cache::canonicalize_parents(&unique_parents, &never);
    let parent_map: rustc_hash::FxHashMap<&[u8], Option<PathBuf>> = unique_parents
        .into_iter()
        .map(|p| p.as_os_str().as_encoded_bytes())
        .zip(resolved_parents)
        .collect();
    let reals: Vec<PathBuf> = super::par::map(&norms, |norm| {
        if let Some((parent, name, trailing_slash)) = split_normal(norm)
            && let Some(Some(real_parent)) = parent_map.get(parent.as_os_str().as_encoded_bytes())
        {
            let candidate = real_parent.join(name);
            if let Ok(meta) = std::fs::symlink_metadata(&candidate)
                && !meta.file_type().is_symlink()
                && (!trailing_slash || meta.is_dir())
            {
                return candidate;
            }
        }
        canonical_path(norm)
    });
    norms.into_iter().zip(reals).collect()
}

fn key_for_path(key: &Hash, source: &Path, real_source: &Path) -> Hash {
    static H: std::sync::LazyLock<blake3::Hasher> =
        std::sync::LazyLock::new(|| blake3::Hasher::new_derive_key("leap module cache v3: path"));
    let mut h = H.clone();
    h.update(key);
    for part in [source.as_os_str().as_encoded_bytes(), real_source.as_os_str().as_encoded_bytes()] {
        h.update(&(part.len() as u64).to_le_bytes());
        h.update(part);
    }
    *h.finalize().as_bytes()
}

fn stand_in_key(key: &Hash, workspace: &Path, source: &Path, real_source: &Path) -> Hash {
    static H: std::sync::LazyLock<blake3::Hasher> =
        std::sync::LazyLock::new(|| blake3::Hasher::new_derive_key("leap module cache v4: stand-in"));
    let mut h = H.clone();
    h.update(key);
    for part in [
        workspace.as_os_str().as_encoded_bytes(),
        source.as_os_str().as_encoded_bytes(),
        real_source.as_os_str().as_encoded_bytes(),
    ] {
        h.update(&(part.len() as u64).to_le_bytes());
        h.update(part);
    }
    *h.finalize().as_bytes()
}

/// Whether the artifact `artifact` in `cache`'s store is a stand-in of stock's build of the module.
pub(crate) fn stand_in_artifact(cache: &UserCache, artifact: &Hash) -> bool {
    let path = crate::artifact::path(cache.store(), artifact);
    crate::artifact::Artifact::read_origin(&path).is_ok_and(|o| o == crate::artifact::Origin::StandIn)
}

/// Whether the artifact of `entry` is a stand-in of stock's build of the module (converted from its `.olean`).
pub(crate) fn stand_in(cache: &UserCache, entry: &Entry) -> bool {
    entry.stand_in.unwrap_or_else(|| stand_in_artifact(cache, &entry.artifact))
}

fn leap_built_artifact(cache: &UserCache, artifact: &Hash) -> bool {
    let path = crate::artifact::path(cache.store(), artifact);
    crate::artifact::Artifact::map(&path, artifact).and_then(|a| {
        let own = a.header.origin != crate::artifact::Origin::StandIn;
        Ok(own && a.manifest()?.iter().all(|i| !i.stand_in))
    }).unwrap_or(false)
}

/// Whether the artifact of `entry` is leap's own build over leap's own builds: not a stand-in of stock's build of the
/// module, and none in its import closure (its manifest's `stand_in` marks).
pub(crate) fn leap_built(cache: &UserCache, entry: &Entry) -> bool {
    leap_built_artifact(cache, &entry.artifact)
}

/// `path` (absolute) relative to the directory `dir` (absolute): `..` for each of `dir`'s components past their common
/// prefix, then the rest of `path`.
fn relative(dir: &Path, path: &Path) -> PathBuf {
    let (a, b): (Vec<_>, Vec<_>) = (dir.components().collect(), path.components().collect());
    let common = a.iter().zip(&b).take_while(|(x, y)| x == y).count();
    let mut out: PathBuf = std::iter::repeat_n(std::path::Component::ParentDir, a.len() - common).collect();
    out.extend(&b[common..]);
    out
}

/// `to` as a hard link to `from`, or a copy across filesystems or where the link is refused (`fs.protected_hardlinks`,
/// when another user owns `from`), unless it exists; a copy is written beside its place and renamed into it.
fn link(from: &Path, to: &Path) -> std::io::Result<()> {
    let mut link_err = match std::fs::hard_link(from, to) {
        Ok(()) => return Ok(()),
        Err(e) => e,
    };
    if link_err.kind() == std::io::ErrorKind::NotFound {
        // The build may already hold the artifact when a concurrent prune removes the cache's copy.
        if std::fs::metadata(to).is_ok() {
            return Ok(());
        }
        std::fs::create_dir_all(to.parent().expect("a store's directory"))?;
        match std::fs::hard_link(from, to) {
            Ok(()) => return Ok(()),
            Err(e) => link_err = e,
        }
    }
    match link_err.kind() {
        std::io::ErrorKind::AlreadyExists => {
            // A whole artifact replaces a partial prefix atomically, preserving existing mappings of the prefix.
            if let Ok(had) = std::fs::metadata(to)
                && !std::fs::metadata(from).is_ok_and(|m| m.len() > had.len())
            {
                return Ok(());
            }
        }
        std::io::ErrorKind::CrossesDevices | std::io::ErrorKind::PermissionDenied => {
            if let Ok(had) = std::fs::metadata(to) {
                if !std::fs::metadata(from).is_ok_and(|m| m.len() > had.len()) {
                    return Ok(());
                }
            } else {
                std::fs::create_dir_all(to.parent().expect("a store's directory"))?;
            }
        }
        _ => return Err(link_err),
    }
    static NEXT: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
    let n = NEXT.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    let staging = to.with_extension(format!("{}-{n}.whole", std::process::id()));
    let made = std::fs::hard_link(from, &staging).or_else(|e| match e.kind() {
        std::io::ErrorKind::CrossesDevices | std::io::ErrorKind::PermissionDenied => std::fs::copy(from, &staging).map(|_| ()),
        _ => Err(e),
    });
    let result = made.and_then(|()| std::fs::rename(&staging, to));
    if result.is_err() { let _ = std::fs::remove_file(staging); }
    result
}

#[cfg(test)]
mod tests {
    use super::{Hash, ObservedRead, Scope, UserCache, yields_to};

    fn src_read(path: std::path::PathBuf) -> ObservedRead {
        ObservedRead { raw: path.clone(), abs: path, source_relative: true, redirected_from: None }
    }

    fn cwd_read(ws: &std::path::Path, rel: &str) -> ObservedRead {
        ObservedRead { raw: std::path::PathBuf::from(rel), abs: ws.join(rel), source_relative: false, redirected_from: None }
    }

    fn abs_read(path: std::path::PathBuf) -> ObservedRead {
        ObservedRead { raw: path.clone(), abs: path, source_relative: false, redirected_from: None }
    }

    /// A run that caches apart from its read-only home cache finds entries there alone: an index entry, artifact or
    /// module mark put into its own cache, by the project or by the run, is never a hit.
    #[test]
    fn a_runs_own_cache_never_serves_an_entry() {
        let root = std::env::temp_dir().join(format!("leap-user-cache-run-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        let (home, run, build) = (root.join("home"), root.join("run"), root.join("build"));
        let src = root.join("M.lean");
        std::fs::create_dir_all(&build).unwrap();
        let built = |bytes: &[u8]| {
            let artifact = *blake3::hash(bytes).as_bytes();
            let file = crate::artifact::path(&build, &artifact);
            std::fs::create_dir_all(file.parent().unwrap()).unwrap();
            std::fs::write(&file, bytes).unwrap();
            artifact
        };
        // The home cache, as an image warmed it.
        let warm = built(b"a checked artifact");
        let home_cache = UserCache::open_in(home.clone(), None);
        assert!(home_cache.record(&[1; 32], &[2; 32], &warm, "", &[], &src, &root, &build, false));
        let cache = UserCache::open_in(run.clone(), Some(home.clone()));
        assert_eq!(cache.store(), home.join("artifacts"));
        assert_eq!(cache.lookup(&[2; 32], &src).map(|e| e.artifact), Some(warm), "the home cache's entry");
        assert!(cache.has_module(&[1; 32]));
        // What the run's own cache holds: entries it recorded, and ones the project planted (an index entry for a key
        // the build will look up, naming an artifact only the run's store has).
        let own = built(b"an artifact this run recorded");
        assert!(cache.record(&[3; 32], &[4; 32], &own, "", &[], &src, &root, &build, false));
        assert!(cache.lookup(&[4; 32], &src).is_none(), "an entry the run recorded");
        assert!(!cache.has_module(&[3; 32]));
        let planted = *blake3::hash(b"an unchecked artifact").as_bytes();
        let planted_file = crate::artifact::path(&run.join("artifacts"), &planted);
        std::fs::create_dir_all(planted_file.parent().unwrap()).unwrap();
        std::fs::write(&planted_file, b"an unchecked artifact").unwrap();
        let entry = std::fs::read_to_string(home.join("index").join(crate::artifact::hex(&[2; 32]))).unwrap();
        let entry = entry.replace(&crate::artifact::hex(&warm), &crate::artifact::hex(&planted));
        std::fs::write(run.join("index").join(crate::artifact::hex(&[5; 32])), entry).unwrap();
        std::fs::write(run.join("modules").join(crate::artifact::hex(&[6; 32])), "").unwrap();
        assert!(cache.lookup(&[5; 32], &src).is_none(), "a planted index entry");
        assert!(!cache.has_module(&[6; 32]), "a planted module mark");
        std::fs::remove_dir_all(&root).unwrap();
    }

    /// A module another binary built is not this binary's: its entry is under the other build's key.
    #[test]
    fn another_binarys_entry_misses() {
        let root = std::env::temp_dir().join(format!("leap-user-cache-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        let cache = UserCache::open_in(root.clone(), None);
        let build = root.join("build");
        for dir in [&cache.store, &cache.index, &cache.modules, &build] { std::fs::create_dir_all(dir).unwrap(); }
        let artifact = *blake3::hash(b"an artifact").as_bytes();
        let file = crate::artifact::path(&build, &artifact);
        std::fs::create_dir_all(file.parent().unwrap()).unwrap();
        std::fs::write(&file, b"an artifact").unwrap();
        let (base, imports) = ([1; 32], [[2; 32]]);
        let other_module = UserCache::module_key_of("another build", &base, "M", b"def x := 1", "[]");
        let other = UserCache::key(&other_module, &imports);
        assert!(cache.record(&other_module, &other, &artifact, "", &[], &root.join("M.lean"), &root, &build, false));
        assert!(cache.lookup(&other, &root.join("M.lean")).is_some());
        assert!(cache.has_module(&other_module));
        let own_module = UserCache::module_key(&base, "M", b"def x := 1", "[]");
        assert_eq!(own_module, UserCache::module_key_of(env!("LEAP_BUILD_ID"), &base, "M", b"def x := 1", "[]"));
        assert!(!cache.has_module(&own_module), "another binary's entry marks this one's module");
        let own = UserCache::key(&own_module, &imports);
        assert!(cache.lookup(&own, &root.join("M.lean")).is_none(), "another binary's entry serves this one");
        assert_eq!(UserCache::module_key_with_natives(&base, "M", b"def x := 1", "[]", None), own_module);
        let nat_a = UserCache::module_key_with_natives(&base, "M", b"def x := 1", "[]", Some("aaa"));
        let nat_b = UserCache::module_key_with_natives(&base, "M", b"def x := 1", "[]", Some("bbb"));
        assert_ne!(nat_a, own_module);
        assert_ne!(nat_a, nat_b);
        std::fs::remove_dir_all(&root).unwrap();
    }

    /// A module's read files are kept relative to its source: the entry serves a checkout of the package elsewhere,
    /// with the files there, and misses when one of them changed.
    #[test]
    fn reads_follow_the_checkout() {
        let root = std::env::temp_dir().join(format!("leap-user-cache-reads-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        let cache = UserCache::open_in(root.clone(), None);
        let build = root.join("build");
        for dir in [&cache.store, &cache.index, &cache.modules, &build, &root.join("a/pkg/Src"), &root.join("a/pkg/js"), &root.join("b/pkg/Src"), &root.join("b/pkg/js")] {
            std::fs::create_dir_all(dir).unwrap();
        }
        let artifact = *blake3::hash(b"an artifact").as_bytes();
        let file = crate::artifact::path(&build, &artifact);
        std::fs::create_dir_all(file.parent().unwrap()).unwrap();
        std::fs::write(&file, b"an artifact").unwrap();
        for side in ["a", "b"] { std::fs::write(root.join(side).join("pkg/js/widget.js"), "widget").unwrap(); }
        let key = [3; 32];
        assert!(cache.record(&[4; 32], &key, &artifact, "", &[src_read(root.join("a/pkg/js/widget.js"))], &root.join("a/pkg/Src/M.lean"), &root.join("a"), &build, false));
        let entry = cache.lookup(&key, &root.join("b/pkg/Src/M.lean")).expect("the entry from the other checkout");
        assert!(!entry.path_dependent);
        assert_eq!(entry.reads, [root.join("b/pkg/Src/../js/widget.js")]);
        std::fs::write(root.join("b/pkg/js/widget.js"), "changed").unwrap();
        assert!(cache.lookup(&key, &root.join("b/pkg/Src/M.lean")).is_none(), "a changed read file");
        std::fs::remove_dir_all(&root).unwrap();
    }

    /// A conditional entry serves its own checkout, and another once verified there; verified, or made the same, at
    /// two checkouts whose paths have lengths of opposite parity, it is portable. A local path-dependent marker yields
    /// to an archive's portable entry.
    #[test]
    fn conditional_entries_verify_and_promote_across_opposite_parity_checkouts() {
        let root = std::env::temp_dir().join(format!("leap-user-cache-conditional-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        let cache = UserCache::open_in(root.clone(), None);
        let build = root.join("build");
        // Checkouts `a` and `ccc` have paths of one parity, `bb` of the other.
        for dir in [&cache.store, &cache.index, &cache.modules, &build, &root.join("a/Pkg"), &root.join("bb/Pkg"), &root.join("ccc/Pkg")] {
            std::fs::create_dir_all(dir).unwrap();
        }
        let ws = |c: &str| root.join(c);
        let src = |c: &str| {
            let p = root.join(c).join("Pkg/M.lean");
            std::fs::write(&p, "def x := 1").unwrap();
            p
        };
        let write_art = |bytes: &[u8]| {
            let h = *blake3::hash(bytes).as_bytes();
            let p = crate::artifact::path(&build, &h);
            std::fs::create_dir_all(p.parent().unwrap()).unwrap();
            std::fs::write(&p, bytes).unwrap();
            h
        };
        let (art, other_art) = (write_art(b"artifact"), write_art(b"other artifact"));
        let module = [1; 32];
        let record = |key: &Hash, c: &str, art: &Hash, prefix: Option<(usize, Hash)>| {
            assert!(cache.record_with_interface(&module, key, None, None, art, "", &[], &src(c), &ws(c), Some("Pkg.M"), &build, Scope::Conditional { prefix }));
        };

        // Prefix: a hit in its own checkout, unverified in another, portable once verified there.
        let key = [2; 32];
        record(&key, "a", &art, Some((0, [5; 32])));
        assert!(cache.lookup(&key, &src("a")).is_some_and(|e| e.path_dependent && e.artifact == art));
        assert!(cache.lookup(&key, &src("bb")).is_none());
        assert!(cache.lookup_unverified(&key, &src("a"), &ws("a"), false).is_none(), "its own checkout's entry is no other's");
        let u = cache.lookup_unverified(&key, &src("bb"), &ws("bb"), false).expect("unverified in bb");
        assert_eq!((u.prefix, u.entry.artifact), (Some((0, [5; 32])), art));
        cache.record_verified(&module, &key, None, &u, &src("bb"), &ws("bb"), "Pkg.M");
        assert!(cache.lookup(&key, &src("ccc")).is_some_and(|e| !e.path_dependent && e.artifact == art), "portable once verified");

        // Verified at a checkout of the same parity: only that checkout's.
        let key = [3; 32];
        record(&key, "a", &art, Some((0, [5; 32])));
        let u = cache.lookup_unverified(&key, &src("ccc"), &ws("ccc"), false).expect("unverified in ccc");
        cache.record_verified(&module, &key, None, &u, &src("ccc"), &ws("ccc"), "Pkg.M");
        assert!(cache.lookup(&key, &src("ccc")).is_some_and(|e| e.path_dependent));
        assert!(cache.lookup(&key, &src("bb")).is_none());

        // Full: the same entry built at a checkout of the other parity is portable; a different one is not.
        let key = [4; 32];
        record(&key, "a", &art, None);
        assert!(cache.lookup_unverified(&key, &src("bb"), &ws("bb"), false).is_some_and(|u| u.prefix.is_none()));
        record(&key, "ccc", &art, None);
        assert!(cache.lookup(&key, &src("bb")).is_none(), "the same parity proves nothing");
        record(&key, "bb", &art, None);
        assert!(cache.lookup(&key, &src("a")).is_some_and(|e| !e.path_dependent));
        let key = [6; 32];
        record(&key, "a", &art, None);
        record(&key, "bb", &other_art, None);
        assert!(cache.lookup(&key, &src("ccc")).is_none());
        assert!(cache.lookup(&key, &src("bb")).is_some_and(|e| e.artifact == other_art));

        // A portable entry that is the same stays; another (its reads changed since) gives way.
        let key = [7; 32];
        assert!(cache.record_with_interface(&module, &key, None, None, &art, "", &[], &src("a"), &ws("a"), Some("Pkg.M"), &build, Scope::Portable));
        record(&key, "ccc", &art, None);
        assert!(cache.lookup(&key, &src("bb")).is_some_and(|e| !e.path_dependent && e.artifact == art));
        record(&key, "bb", &other_art, None);
        assert!(cache.lookup(&key, &src("a")).is_none());
        assert!(cache.lookup(&key, &src("bb")).is_some_and(|e| e.path_dependent && e.artifact == other_art));

        // An archive's portable entry replaces a local marker, not a portable entry.
        let (marker, portable, incoming) = (root.join("marker"), root.join("portable"), root.join("incoming"));
        std::fs::write(&marker, r#"{"path_dependent":true,"verify":{}}"#).unwrap();
        std::fs::write(&portable, r#"{"artifact":"00","messages":"","reads":[]}"#).unwrap();
        std::fs::write(&incoming, r#"{"artifact":"01","messages":"","reads":[]}"#).unwrap();
        assert!(yields_to(&marker, &incoming));
        assert!(!yields_to(&portable, &incoming));
        assert!(!yields_to(&marker, &marker));

        std::fs::remove_dir_all(&root).unwrap();
    }

    /// Path-dependent modules never cross-hit between distinct checkouts, do not thrash each other in a shared cache,
    /// resolve symlinks by canonical source path, and leave path-independent modules portable across checkouts.
    #[test]
    fn path_dependent_entries_isolate_checkouts_without_thrashing() {
        let root = std::env::temp_dir().join(format!("leap-user-cache-pathdep-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        let cache = UserCache::open_in(root.clone(), None);
        let build = root.join("build");
        for dir in [&cache.store, &cache.index, &cache.modules, &build, &root.join("checkout-a/Src"), &root.join("checkout-b/Src")] {
            std::fs::create_dir_all(dir).unwrap();
        }
        let src_a = root.join("checkout-a/Src/M.lean");
        let src_b = root.join("checkout-b/Src/M.lean");
        std::fs::write(&src_a, "def x := 1").unwrap();
        std::fs::write(&src_b, "def x := 1").unwrap();
        let link_a = root.join("link-a");
        std::os::unix::fs::symlink(root.join("checkout-a"), &link_a).unwrap();

        let write_art = |bytes: &[u8]| {
            let h = *blake3::hash(bytes).as_bytes();
            let p = crate::artifact::path(&build, &h);
            std::fs::create_dir_all(p.parent().unwrap()).unwrap();
            std::fs::write(&p, bytes).unwrap();
            h
        };
        let art_a = write_art(b"artifact-from-a");
        let art_b = write_art(b"artifact-from-b");
        let art_pure = write_art(b"artifact-pure");

        let key = [10; 32];
        let mod_key = [11; 32];
        assert!(cache.record(&mod_key, &key, &art_a, "1:0: warning: from-a\n", &[], &src_a, &root.join("checkout-a"), &build, true));

        // Hits in A (including clean lexical aliases like `Src/./M.lean`), misses at a distinct symlink path or checkout B.
        let hit_a = cache.lookup(&key, &src_a).expect("hit in checkout A");
        assert!(hit_a.path_dependent);
        assert_eq!(hit_a.artifact, art_a);
        assert_eq!(hit_a.messages, "1:0: warning: from-a\n");
        let hit_clean = cache.lookup(&key, &root.join("checkout-a/Src/./M.lean")).expect("hit via uncleaned lexical path");
        assert_eq!(hit_clean.artifact, art_a);
        assert!(
            cache.lookup(&key, &link_a.join("Src/M.lean")).is_none(),
            "distinct lexical symlink path must not reuse another path's path-dependent entry",
        );
        assert!(cache.lookup(&key, &src_b).is_none(), "must miss in checkout B");

        // Recording B caches B without clobbering A.
        assert!(cache.record(&mod_key, &key, &art_b, "1:0: warning: from-b\n", &[], &src_b, &root.join("checkout-b"), &build, true));
        let hit_b = cache.lookup(&key, &src_b).expect("hit in checkout B");
        assert!(hit_b.path_dependent);
        assert_eq!(hit_b.artifact, art_b);
        assert_eq!(hit_b.messages, "1:0: warning: from-b\n");
        let still_a = cache.lookup(&key, &src_a).expect("checkout A still hits without thrashing");
        assert_eq!(still_a.artifact, art_a);
        assert_eq!(still_a.messages, "1:0: warning: from-a\n");

        // Path-independent entry stays portable across checkouts A and B.
        let pure_key = [12; 32];
        assert!(cache.record(&[13; 32], &pure_key, &art_pure, "1:0: warning: unused\n", &[], &src_a, &root.join("checkout-a"), &build, false));
        let pure_b = cache.lookup(&pure_key, &src_b).expect("portable hit in checkout B");
        assert!(!pure_b.path_dependent);
        assert_eq!(pure_b.artifact, art_pure);
        assert_eq!(pure_b.messages, "1:0: warning: unused\n");

        std::fs::remove_dir_all(&root).unwrap();
    }

    /// Stock `.olean` stand-ins isolate distinct checkouts and distinct lexical symlinks sharing one canonical file,
    /// invalidate when their `.olean` changes, stay independent of `--no-olean`, and preserve portable source builds.
    #[test]
    fn stand_in_entries_isolate_checkouts_symlinks_and_no_olean() {
        use crate::artifact::{Header, Origin, Section};
        let root = std::env::temp_dir().join(format!("leap-user-cache-standin-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        let cache = UserCache::open_in(root.clone(), None);
        let build = root.join("build");
        let (ws_a, ws_b, shared) = (root.join("ws-a"), root.join("ws-checkout-b"), root.join("shared"));
        for dir in [&cache.store, &cache.index, &cache.modules, &build, &ws_a, &ws_b, &shared] {
            std::fs::create_dir_all(dir).unwrap();
        }
        let shared_src = shared.join("M.lean");
        std::fs::write(&shared_src, "def x := 1\n").unwrap();
        let sym_a = ws_a.join("M.lean");
        let sym_b = ws_b.join("M.lean");
        std::os::unix::fs::symlink(&shared_src, &sym_a).unwrap();
        std::os::unix::fs::symlink(&shared_src, &sym_b).unwrap();
        let olean_a = ws_a.join("M.olean");
        let olean_b = ws_b.join("M.olean");
        std::fs::write(&olean_a, b"stock-olean-a").unwrap();
        std::fs::write(&olean_b, b"stock-olean-b").unwrap();
        let hash_a = *blake3::hash(b"stock-olean-a").as_bytes();
        let hash_b = *blake3::hash(b"stock-olean-b").as_bytes();

        let mk_art = |origin: Origin, body: &[u8]| {
            let hdr = Header { module: "M".into(), origin, base: [1; 32], direct: Vec::new() };
            crate::artifact::store(&build, &hdr, &[], &[(Section::Constants, body)]).unwrap()
        };
        let standin_a = mk_art(Origin::StandIn, b"standin-a");
        let standin_b = mk_art(Origin::StandIn, b"standin-b");
        let built_portable = mk_art(Origin::Built, b"built-portable");

        let (mod_key, key) = ([20; 32], [21; 32]);
        // Concurrent replacement before publication: consumed hash no longer matches disk -> fails closed.
        let stale_hash = *blake3::hash(b"v1-before-concurrent-lake").as_bytes();
        assert!(
            !cache.record_stand_in(&mod_key, &key, &standin_a, "v1\n", &sym_a, &ws_a, &[(olean_a.clone(), stale_hash)], &build),
            "concurrently replaced stock file must decline to publish",
        );
        assert!(cache.lookup_in(&key, &sym_a, &ws_a, false).is_none());

        assert!(cache.record_stand_in(&mod_key, &key, &standin_a, "from-olean-a\n", &sym_a, &ws_a, &[(olean_a.clone(), hash_a)], &build));

        // Same-checkout warm hit works in A and exposes stock_files for memo invalidation.
        let hit_a = cache.lookup_in(&key, &sym_a, &ws_a, false).expect("warm stand-in hit in ws-a");
        assert_eq!(hit_a.artifact, standin_a);
        assert!(hit_a.path_dependent);
        assert_eq!(hit_a.stock_files, vec![olean_a.clone()]);

        // Distinct workspace sharing the SAME canonical source file must MISS.
        assert!(cache.lookup_in(&key, &sym_b, &ws_b, false).is_none(), "stand-in must not cross distinct symlinked workspaces");

        // `--no-olean` (`leap_only = true`) ignores stand-ins completely.
        assert!(cache.lookup_in(&key, &sym_a, &ws_a, true).is_none(), "leap_only must ignore stand-in");

        // Recording B's stand-in does not clobber A's stand-in.
        assert!(cache.record_stand_in(&mod_key, &key, &standin_b, "from-olean-b\n", &sym_b, &ws_b, &[(olean_b.clone(), hash_b)], &build));
        assert_eq!(cache.lookup_in(&key, &sym_b, &ws_b, false).unwrap().artifact, standin_b);
        assert_eq!(cache.lookup_in(&key, &sym_a, &ws_a, false).unwrap().artifact, standin_a);

        // Symlink retargeting with old target still present on disk MUST invalidate on reuse.
        let (target_v1, target_v2, link_olean) = (shared.join("v1.olean"), shared.join("v2.olean"), ws_a.join("Link.olean"));
        std::fs::write(&target_v1, b"olean-target-v1").unwrap();
        std::fs::write(&target_v2, b"olean-target-v2").unwrap();
        std::os::unix::fs::symlink(&target_v1, &link_olean).unwrap();
        let sym_key = [22; 32];
        let hash_v1 = *blake3::hash(b"olean-target-v1").as_bytes();
        assert!(cache.record_stand_in(&mod_key, &sym_key, &standin_a, "", &sym_a, &ws_a, &[(link_olean.clone(), hash_v1)], &build));
        assert!(cache.lookup_in(&sym_key, &sym_a, &ws_a, false).is_some());
        std::fs::remove_file(&link_olean).unwrap();
        std::os::unix::fs::symlink(&target_v2, &link_olean).unwrap();
        assert!(target_v1.is_file(), "old target stays present on disk");
        assert!(
            cache.lookup_in(&sym_key, &sym_a, &ws_a, false).is_none(),
            "retargeting symlinked stock file must invalidate even when old target still exists",
        );

        // Modifying A's `.olean` invalidates A's stand-in without affecting B.
        std::fs::write(&olean_a, b"stock-olean-a-v2").unwrap();
        assert!(cache.lookup_in(&key, &sym_a, &ws_a, false).is_none(), "modified .olean must invalidate stand-in");
        assert_eq!(cache.lookup_in(&key, &sym_b, &ws_b, false).unwrap().artifact, standin_b);

        // A verified portable source build (`Origin::Built`) is shared across A and B for both modes.
        assert!(cache.record(&mod_key, &key, &built_portable, "", &[], &sym_a, &ws_a, &build, false));
        assert_eq!(cache.lookup_in(&key, &sym_b, &ws_b, true).unwrap().artifact, built_portable);
        assert_eq!(cache.lookup_in(&key, &sym_b, &ws_b, false).unwrap().artifact, built_portable);

        std::fs::remove_dir_all(&root).unwrap();
    }

    /// Individual symlinked `.lean` sources and symlinked read files isolate distinct lexical paths sharing one target,
    /// preserve portable cross-checkout hits when adjacent data matches, invalidate when either symlink is retargeted
    /// while its old target remains on disk, and enforce strict portable/scoped slot separation.
    #[test]
    fn symlink_source_and_reads_isolation_and_retargeting() {
        use crate::artifact::{Header, Origin, Section};
        let root = std::env::temp_dir().join(format!("leap-user-cache-symlink-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        let cache = UserCache::open_in(root.clone(), None);
        let build = root.join("build");
        let (ws1, ws2, ws3, shared, targets) = (
            root.join("ws-1"),
            root.join("ws-checkout-2"),
            root.join("ws-3"),
            root.join("shared"),
            root.join("targets"),
        );
        for dir in [
            &cache.store,
            &cache.index,
            &cache.modules,
            &build,
            &ws1.join("Pkg"),
            &ws2.join("Pkg"),
            &ws3.join("Pkg"),
            &shared,
            &targets,
        ] {
            std::fs::create_dir_all(dir).unwrap();
        }
        let shared_src = shared.join("M.lean");
        std::fs::write(&shared_src, "def x := 1\n").unwrap();
        std::fs::write(shared.join("data.txt"), "from-target-dir").unwrap();
        std::fs::write(ws1.join("d1.txt"), "from-ws-1").unwrap();
        std::fs::write(ws1.join("d2.txt"), "from-ws-1-retargeted").unwrap();
        std::os::unix::fs::symlink(ws1.join("d1.txt"), ws1.join("Pkg/data.txt")).unwrap();
        std::fs::write(ws2.join("Pkg/data.txt"), "from-ws-2").unwrap();
        std::fs::write(ws3.join("Pkg/data.txt"), "from-ws-1").unwrap();
        let (sym1, sym2, sym3) = (ws1.join("Pkg/M.lean"), ws2.join("Pkg/M.lean"), ws3.join("Pkg/M.lean"));
        std::os::unix::fs::symlink(&shared_src, &sym1).unwrap();
        std::os::unix::fs::symlink(&shared_src, &sym2).unwrap();
        std::os::unix::fs::symlink(&shared_src, &sym3).unwrap();

        let mk_art = |origin: Origin, body: &[u8]| {
            let hdr = Header { module: "Pkg.M".into(), origin, base: [1; 32], direct: Vec::new() };
            crate::artifact::store(&build, &hdr, &[], &[(Section::Constants, body)]).unwrap()
        };
        let art1 = mk_art(Origin::Built, b"built-ws1");
        let art2 = mk_art(Origin::Built, b"built-ws2");
        let art_incl = mk_art(Origin::Built, b"built-include-only");
        let art_standin = mk_art(Origin::StandIn, b"standin-ws1");

        // 1. Path-dependent source builds at distinct lexical symlinks sharing `shared/M.lean` must isolate without thrashing.
        let (mod_key, pd_key) = ([30; 32], [31; 32]);
        assert!(cache.record(&mod_key, &pd_key, &art1, "ws1\n", &[], &sym1, &ws1, &build, true));
        assert_eq!(cache.lookup(&pd_key, &sym1).expect("warm hit in ws1").artifact, art1);
        assert!(cache.lookup(&pd_key, &sym2).is_none(), "distinct lexical symlink must miss");
        assert!(cache.record(&mod_key, &pd_key, &art2, "ws2\n", &[], &sym2, &ws2, &build, true));
        assert_eq!(cache.lookup(&pd_key, &sym2).expect("warm hit in ws2").artifact, art2);
        assert_eq!(cache.lookup(&pd_key, &sym1).expect("ws1 still hits without thrash").artifact, art1);

        // 2. Portable static-relative `include_str` keeps reads relative to the symlink's directory:
        // hits when adjacent data matches (ws3), misses when adjacent data differs (ws2), and misses when symlinked
        // `data.txt` is retargeted while `d1.txt` stays on disk.
        let incl_key = [32; 32];
        assert!(cache.record(&[33; 32], &incl_key, &art_incl, "", &[src_read(ws1.join("Pkg/data.txt"))], &sym1, &ws1, &build, false));
        let hit_ws3 = cache.lookup(&incl_key, &sym3).expect("portable hit in ws3 with equal adjacent data");
        assert!(!hit_ws3.path_dependent);
        assert_eq!(hit_ws3.reads, vec![ws3.join("Pkg/data.txt")]);
        assert!(cache.lookup(&incl_key, &sym2).is_none(), "different adjacent data in ws2 must miss");
        std::fs::remove_file(ws1.join("Pkg/data.txt")).unwrap();
        std::os::unix::fs::symlink(ws1.join("d2.txt"), ws1.join("Pkg/data.txt")).unwrap();
        assert!(ws1.join("d1.txt").is_file(), "old data target remains on disk");
        assert!(
            cache.lookup(&incl_key, &sym1).is_none(),
            "retargeting symlinked read file must invalidate even while old target remains on disk",
        );

        // 3. Retargeting a `.lean` source symlink to a different target with identical bytes while the old target
        // remains on disk must invalidate both path-dependent source builds and converted stock stand-ins.
        let (t1, t2) = (targets.join("v1.lean"), targets.join("longer-v2.lean"));
        std::fs::write(&t1, "def same := 1\n").unwrap();
        std::fs::write(&t2, "def same := 1\n").unwrap();
        let ret_src = ws1.join("Pkg/Retarget.lean");
        std::os::unix::fs::symlink(&t1, &ret_src).unwrap();
        let olean = ws1.join("Retarget.olean");
        std::fs::write(&olean, b"stock-olean").unwrap();
        let olean_hash = *blake3::hash(b"stock-olean").as_bytes();
        let (ret_key, ret_si_key) = ([34; 32], [35; 32]);
        assert!(cache.record(&[36; 32], &ret_key, &art1, "", &[], &ret_src, &ws1, &build, true));
        assert!(cache.record_stand_in(&[37; 32], &ret_si_key, &art_standin, "", &ret_src, &ws1, &[(olean, olean_hash)], &build));
        assert!(cache.lookup(&ret_key, &ret_src).is_some());
        assert!(cache.lookup_in(&ret_si_key, &ret_src, &ws1, false).is_some());

        std::fs::remove_file(&ret_src).unwrap();
        std::os::unix::fs::symlink(&t2, &ret_src).unwrap();
        assert!(t1.is_file(), "old source target remains on disk");
        assert!(
            cache.lookup(&ret_key, &ret_src).is_none(),
            "retargeting path-dependent source symlink must invalidate even with identical bytes",
        );
        assert!(
            cache.lookup_in(&ret_si_key, &ret_src, &ws1, false).is_none(),
            "retargeting stand-in source symlink must invalidate even with identical bytes",
        );

        // 4. Strict slot separation: a direct portable index entry carrying scoped fields is rejected.
        let bad_key = [38; 32];
        cache.write_index(&bad_key, &serde_json::json!({
            "artifact": crate::artifact::hex(&art1),
            "messages": "",
            "reads": [],
            "source_path": sym1.to_string_lossy(),
        }));
        assert!(cache.lookup(&bad_key, &sym1).is_none(), "scoped field in portable slot must be rejected");

        std::fs::remove_dir_all(&root).unwrap();
    }

    /// Symlinked package directories (`ws/Pkg -> external/Pkg`) reading workspace-relative files, portable
    /// `parent_rel` reuse into symlinked directories, literal absolute decoys, missing-file probes (`ENOENT`),
    /// and fail-closed unreadable reads (never dropping reads).
    #[test]
    fn symlink_dir_cwd_parent_rel_decoy_and_missing_reads() {
        use crate::artifact::{Header, Origin, Section};
        let root = std::env::temp_dir().join(format!("leap-user-cache-symdir-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        let cache = UserCache::open_in(root.clone(), None);
        let build = root.join("build");
        let (ws_sym, external, ws_real, ws_decoy) = (
            root.join("ws-sym"),
            root.join("external"),
            root.join("ws-real"),
            root.join("ws-decoy"),
        );
        for dir in [
            &cache.store,
            &cache.index,
            &cache.modules,
            &build,
            &ws_sym,
            &external.join("Pkg"),
            &ws_real.join("Pkg"),
            &ws_decoy.join("Pkg"),
        ] {
            std::fs::create_dir_all(dir).unwrap();
        }
        std::fs::write(external.join("Pkg/M.lean"), "def m := 1\n").unwrap();
        std::fs::write(ws_real.join("Pkg/M.lean"), "def m := 1\n").unwrap();
        std::fs::write(ws_decoy.join("Pkg/M.lean"), "def m := 1\n").unwrap();
        std::os::unix::fs::symlink(external.join("Pkg"), ws_sym.join("Pkg")).unwrap();

        let mk_art = |body: &[u8]| {
            let hdr = Header { module: "Pkg.M".into(), origin: Origin::Built, base: [1; 32], direct: Vec::new() };
            crate::artifact::store(&build, &hdr, &[], &[(Section::Constants, body)]).unwrap()
        };
        let art = mk_art(b"art-body");

        // 1. `ws_sym/Pkg -> external/Pkg`: workspace-relative `data.txt` starts "A" in both `ws_sym/data.txt` and
        // `external/data.txt`. Changing ONLY `ws_sym/data.txt` to "B" MUST invalidate (never resolve `../data.txt`
        // to `external/data.txt`), and `Entry.reads` must expose `ws_sym/data.txt`.
        std::fs::write(ws_sym.join("data.txt"), "A").unwrap();
        std::fs::write(external.join("data.txt"), "A").unwrap();
        std::fs::write(ws_real.join("data.txt"), "A").unwrap();
        let cwd_key = [40; 32];
        let src_sym = ws_sym.join("Pkg/M.lean");
        let src_real = ws_real.join("Pkg/M.lean");
        assert!(cache.record(&[41; 32], &cwd_key, &art, "", &[cwd_read(&ws_sym, "data.txt")], &src_sym, &ws_sym, &build, false));
        let hit = cache.lookup_in(&cwd_key, &src_sym, &ws_sym, false).expect("warm hit with A");
        assert_eq!(hit.reads, vec![ws_sym.join("data.txt")]);
        // Portable reuse into real workspace with matching `ws_real/data.txt = "A"` hits and stamps `ws_real/data.txt`.
        let hit_real = cache.lookup_in(&cwd_key, &src_real, &ws_real, false).expect("portable cwd hit in real ws");
        assert_eq!(hit_real.reads, vec![ws_real.join("data.txt")]);
        // Change ONLY `ws_sym/data.txt` to "B" while `external/data.txt` stays "A": MUST MISS.
        std::fs::write(ws_sym.join("data.txt"), "B").unwrap();
        assert!(
            cache.lookup_in(&cwd_key, &src_sym, &ws_sym, false).is_none(),
            "changing ws_sym/data.txt must invalidate even when external/data.txt still holds A",
        );

        // 2. Portable `parent_rel` recorded in a real directory (`ws_real/Pkg`) must conservatively MISS when reused
        // through a symlinked directory (`ws_sym/Pkg -> external/Pkg`), while still hitting in real directories.
        let prel_key = [42; 32];
        assert!(cache.record(
            &[43; 32],
            &prel_key,
            &art,
            "",
            &[src_read(ws_real.join("data.txt"))],
            &src_real,
            &ws_real,
            &build,
            false,
        ));
        assert!(cache.lookup_in(&prel_key, &src_real, &ws_real, false).is_some());
        assert!(
            cache.lookup_in(&prel_key, &src_sym, &ws_sym, false).is_none(),
            "parent_rel crossing symlinked dir in ws_sym must conservatively miss",
        );

        // 3. Arbitrary absolute read under `source.parent()` (hardcoded literal `/ws_real/Pkg/lit.txt`, not builtin
        // `include_str`) must NOT portably hit in `ws_decoy` even if a matching decoy `/ws_decoy/Pkg/lit.txt` exists.
        std::fs::write(ws_real.join("Pkg/lit.txt"), "same").unwrap();
        std::fs::write(ws_decoy.join("Pkg/lit.txt"), "same").unwrap();
        let lit_key = [44; 32];
        assert!(cache.record(
            &[45; 32],
            &lit_key,
            &art,
            "",
            &[abs_read(ws_real.join("Pkg/lit.txt"))],
            &src_real,
            &ws_real,
            &build,
            false,
        ));
        let lit_hit = cache.lookup_in(&lit_key, &src_real, &ws_real, false).expect("warm hit in origin ws");
        assert!(lit_hit.path_dependent);
        assert!(
            cache.lookup_in(&lit_key, &ws_decoy.join("Pkg/M.lean"), &ws_decoy, false).is_none(),
            "literal absolute read must not hit decoy in another checkout",
        );

        // 4. `ENOENT` probe is recorded (never dropped) and invalidates when the absent file is created.
        let miss_key = [46; 32];
        assert!(cache.record(&[47; 32], &miss_key, &art, "", &[cwd_read(&ws_real, "opt.txt")], &src_real, &ws_real, &build, false));
        let hit_missing = cache.lookup_in(&miss_key, &src_real, &ws_real, false).expect("hit while opt.txt absent");
        assert_eq!(hit_missing.missing_reads, vec![ws_real.join("opt.txt")]);
        std::fs::write(ws_real.join("opt.txt"), "now-present").unwrap();
        assert!(cache.lookup_in(&miss_key, &src_real, &ws_real, false).is_none(), "creating absent file must invalidate");

        // 5. Unreadable read (e.g. directory -> EISDIR) fails closed (`record` returns false, never drops the read).
        let bad_read_key = [48; 32];
        assert!(
            !cache.record(&[49; 32], &bad_read_key, &art, "", &[cwd_read(&ws_real, "Pkg")], &src_real, &ws_real, &build, false),
            "unreadable read must fail closed instead of being dropped",
        );
        assert!(cache.lookup_in(&bad_read_key, &src_real, &ws_real, false).is_none());

        // 6. Temporary `setCurrentDir` into `sub` before relative read (positive AND absent) with decoy at workspace
        // root: `read.abs` (`ws_real/sub/...`) disagrees with `ws_real.join(read.raw)`, so `record` MUST fail closed.
        std::fs::create_dir_all(ws_real.join("sub")).unwrap();
        std::fs::write(ws_real.join("sub/data.txt"), "sub-v1").unwrap();
        std::fs::write(ws_real.join("data.txt"), "decoy").unwrap();
        let cd_pos_read = ObservedRead {
            raw: std::path::PathBuf::from("data.txt"),
            abs: ws_real.join("sub/data.txt"),
            source_relative: false,
            redirected_from: None,
        };
        let cd_pos_key = [50; 32];
        assert!(
            !cache.record(&[51; 32], &cd_pos_key, &art, "", &[cd_pos_read], &src_real, &ws_real, &build, false),
            "relative read after setCurrentDir must decline caching instead of hashing decoy ws/data.txt",
        );
        assert!(cache.lookup_in(&cd_pos_key, &src_real, &ws_real, false).is_none());

        let cd_abs_read = ObservedRead {
            raw: std::path::PathBuf::from("missing-opt.txt"),
            abs: ws_real.join("sub/missing-opt.txt"),
            source_relative: false,
            redirected_from: None,
        };
        let cd_abs_key = [52; 32];
        assert!(
            !cache.record(&[53; 32], &cd_abs_key, &art, "", &[cd_abs_read], &src_real, &ws_real, &build, false),
            "absent relative read after setCurrentDir must decline caching instead of checking decoy absence",
        );
        assert!(cache.lookup_in(&cd_abs_key, &src_real, &ws_real, false).is_none());

        // Unknown / non-absolute `read.abs` also fails closed.
        let unknown_cwd_read = ObservedRead {
            raw: std::path::PathBuf::from("data.txt"),
            abs: std::path::PathBuf::from("data.txt"),
            source_relative: false,
            redirected_from: None,
        };
        assert!(!cache.record(&[54; 32], &[55; 32], &art, "", &[unknown_cwd_read], &src_real, &ws_real, &build, false));

        // 7. Wrong path kinds and legacy `[rel, hash]` arrays are rejected by `validate_entry`.
        let decoy_hash = blake3::hash(b"decoy").to_hex().to_string();
        let malformed_reads = [
            serde_json::json!([{"kind": "cwd", "path": ws_real.join("data.txt").to_string_lossy(), "hash": decoy_hash}]),
            serde_json::json!([{"kind": "source_rel", "path": ws_real.join("data.txt").to_string_lossy(), "hash": decoy_hash}]),
            serde_json::json!([{"kind": "parent_rel", "path": ws_real.join("data.txt").to_string_lossy(), "hash": decoy_hash}]),
            serde_json::json!([{"kind": "cwd", "path": "", "hash": decoy_hash}]),
            serde_json::json!([["data.txt", decoy_hash]]),
        ];
        for (idx, bad_reads) in malformed_reads.into_iter().enumerate() {
            let k = [60 + idx as u8; 32];
            cache.write_index(&k, &serde_json::json!({
                "artifact": crate::artifact::hex(&art),
                "messages": "",
                "reads": bad_reads,
            }));
            assert!(cache.lookup_in(&k, &src_real, &ws_real, false).is_none(), "malformed read entry #{idx} must be rejected");
        }
        // `kind: "abs"` with a relative path in a scoped entry must also be rejected.
        let bad_abs_key = [70; 32];
        let real_src_norm = super::normalize_source(&src_real);
        let real_src_canon = super::canonical_path(&real_src_norm);
        let scoped_bad_key = super::key_for_path(&bad_abs_key, &real_src_norm, &real_src_canon);
        cache.write_index(&scoped_bad_key, &serde_json::json!({
            "artifact": crate::artifact::hex(&art),
            "messages": "",
            "reads": [{"kind": "abs", "path": "data.txt", "hash": decoy_hash}],
            "source_path": real_src_norm.to_string_lossy(),
            "real_source_path": real_src_canon.to_string_lossy(),
        }));
        cache.write_index(&bad_abs_key, &serde_json::json!({"path_dependent": true}));
        assert!(cache.lookup_in(&bad_abs_key, &src_real, &ws_real, false).is_none(), "relative path in kind=abs must be rejected");

        std::fs::remove_dir_all(&root).unwrap();
    }

    /// Settled `(lstat, stat) -> blake3` stamp cache accelerates unchanged settled files while invalidating on
    /// overwrite, truncation, atomic replacement, symlink retargeting, ancestor symlink retargeting, deletion,
    /// and never persisting unsettled files modified within `RACY`.
    #[test]
    fn file_stamp_store_freshness_and_symlink_invalidation() {
        use super::FileStampStore;
        let root = std::env::temp_dir().join(format!("leap-file-stamps-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        let stamps_dir = root.join("stamps");
        let ws = root.join("ws");
        let dir_a = ws.join("dir_a");
        let dir_b = ws.join("dir_b");
        std::fs::create_dir_all(&dir_a).unwrap();
        std::fs::create_dir_all(&dir_b).unwrap();

        let regular = dir_a.join("mod.olean");
        let other = dir_b.join("mod.olean");
        let link_file = ws.join("link.olean");
        let link_dir = ws.join("sub");
        std::fs::write(&regular, b"original-bytes-v1").unwrap();
        std::fs::write(&other, b"other-bytes-v2").unwrap();
        std::os::unix::fs::symlink(&regular, &link_file).unwrap();
        std::os::unix::fs::symlink(&dir_a, &link_dir).unwrap();

        let h_v1 = blake3::hash(b"original-bytes-v1").to_hex().to_string();
        let h_v2 = blake3::hash(b"other-bytes-v2").to_hex().to_string();

        // 1. Freshly written (<2s) file verifies honestly, but must NOT be persisted into the stamp file.
        {
            let store = FileStampStore::open(&stamps_dir, &ws);
            assert!(store.verify_blake3(&regular, &h_v1));
            assert!(!store.verify_blake3(&regular, &h_v2));
            store.flush();
        }
        assert!(
            !stamps_dir.exists() || std::fs::read_dir(&stamps_dir).unwrap().next().is_none(),
            "racy (<2s) file must not be persisted to stamp cache",
        );

        // 2. Age files back by 10 seconds so they are settled (> RACY), then verify + flush + reload.
        let old_time = std::time::SystemTime::now() - std::time::Duration::from_secs(10);
        for p in [&regular, &other] {
            std::fs::File::options().write(true).open(p).unwrap().set_modified(old_time).unwrap();
        }
        // Set symlink mtime back via `touch -h`? On Linux, symlink mtime is checked too; test regular file first,
        // and test symlink retargeting after verifying via `FileStampStore`.
        let via_link_dir = link_dir.join("mod.olean");
        {
            let store = FileStampStore::open(&stamps_dir, &ws);
            assert!(store.verify_blake3(&regular, &h_v1));
            assert!(store.verify_blake3(&via_link_dir, &h_v1));
            store.flush();
        }
        let reloaded = FileStampStore::open(&stamps_dir, &ws);
        assert!(reloaded.lookup_loaded(&super::path_stamp_key(&regular)).is_some(), "settled regular file must persist");
        assert!(reloaded.lookup_loaded(&super::path_stamp_key(&via_link_dir)).is_some(), "settled file under symlinked dir must persist");
        assert!(reloaded.verify_blake3(&regular, &h_v1));
        assert!(reloaded.verify_blake3(&via_link_dir, &h_v1));

        // 2b. `UserCache::flush_and_release_stamps` drops the in-memory table and lazily reloads it on demand.
        {
            let uc = UserCache {
                store: root.join("artifacts"),
                index: root.join("index"),
                modules: root.join("modules"),
                read_store: root.join("artifacts"),
                read_index: root.join("index"),
                read_modules: root.join("modules"),
                stamps_dir: Some(stamps_dir.clone()),
                file_stamps: std::sync::RwLock::new(None),
                staged: None,
            };
            uc.preload_stamps(&ws);
            assert!(uc.file_stamps.read().unwrap().is_some());
            assert!(uc.verify_blake3(&regular, &h_v1, Some(&ws)));
            uc.flush_and_release_stamps();
            assert!(uc.file_stamps.read().unwrap().is_none(), "stamp table must be released before fork");
            assert!(uc.verify_blake3(&regular, &h_v1, Some(&ws)), "released stamp table must reload lazily");
            uc.flush_and_release_stamps();
        }

        // 3. In-place overwrite invalidates cached stamp.
        std::fs::write(&regular, b"overwritten-bytes").unwrap();
        let h_over = blake3::hash(b"overwritten-bytes").to_hex().to_string();
        assert!(!reloaded.verify_blake3(&regular, &h_v1));
        assert!(reloaded.verify_blake3(&regular, &h_over));

        // 4. Truncation invalidates.
        std::fs::write(&regular, b"short").unwrap();
        assert!(!reloaded.verify_blake3(&regular, &h_over));

        // 5. Atomic replace invalidates even with same length.
        let tmp = dir_a.join("mod.olean.new");
        std::fs::write(&tmp, b"SH0RT").unwrap();
        std::fs::rename(&tmp, &regular).unwrap();
        assert!(!reloaded.verify_blake3(&regular, &blake3::hash(b"short").to_hex()));

        // 6. Ancestor directory symlink retargeting invalidates `via_link_dir`.
        std::fs::remove_file(&link_dir).unwrap();
        std::os::unix::fs::symlink(&dir_b, &link_dir).unwrap();
        assert!(!reloaded.verify_blake3(&via_link_dir, &h_v1));
        assert!(reloaded.verify_blake3(&via_link_dir, &h_v2));

        // 7. Trailing symlink retargeting invalidates `link_file`.
        assert!(reloaded.verify_blake3(&link_file, &blake3::hash(b"SH0RT").to_hex()));
        std::fs::remove_file(&link_file).unwrap();
        std::os::unix::fs::symlink(&other, &link_file).unwrap();
        assert!(!reloaded.verify_blake3(&link_file, &blake3::hash(b"SH0RT").to_hex()));
        assert!(reloaded.verify_blake3(&link_file, &h_v2));

        // 8. Deletion invalidates.
        std::fs::remove_file(&other).unwrap();
        assert!(!reloaded.verify_blake3(&link_file, &h_v2));
        assert!(!reloaded.verify_blake3(&via_link_dir, &h_v2));

        std::fs::remove_dir_all(&root).unwrap();
    }

    /// Regular-file `metadata`/`pathExists` probes invalidate on deletion and restoration while preserving warm hits,
    /// and replacing a probed file with a directory misses lookup and fails closed on record.
    #[test]
    fn metadata_probe_existing_deleted_restored_and_dir_fail_closed() {
        let root = std::env::temp_dir().join(format!("leap-user-cache-meta-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        let cache = UserCache {
            store: root.join("artifacts"),
            index: root.join("index"),
            modules: root.join("modules"),
            read_store: root.join("artifacts"),
            read_index: root.join("index"),
            read_modules: root.join("modules"),
            stamps_dir: None,
            file_stamps: std::sync::RwLock::new(None),
            staged: None,
        };
        let build = root.join("build");
        let ws = root.join("ws");
        for dir in [&cache.store, &cache.index, &cache.modules, &build, &ws.join("App")] {
            std::fs::create_dir_all(dir).unwrap();
        }
        let write_art = |bytes: &[u8]| {
            let h = *blake3::hash(bytes).as_bytes();
            let p = crate::artifact::path(&build, &h);
            std::fs::create_dir_all(p.parent().unwrap()).unwrap();
            std::fs::write(&p, bytes).unwrap();
            h
        };
        let art_present = write_art(b"artifact-opt-true");
        let art_absent = write_art(b"artifact-opt-false");
        let src = ws.join("App/Opt.lean");
        std::fs::write(&src, "def opt : Bool := true").unwrap();
        let opt = ws.join("App/opt.txt");
        let read = cwd_read(&ws, "App/opt.txt");
        let mod_key = [81; 32];
        let key = [82; 32];

        // 1. Existing file -> record -> warm hit.
        std::fs::write(&opt, b"present").unwrap();
        assert!(cache.record(&mod_key, &key, &art_present, "OPT=true\n", std::slice::from_ref(&read), &src, &ws, &build, false));
        let hit = cache.lookup_in(&key, &src, &ws, false).expect("warm hit while probed file exists");
        assert_eq!(hit.artifact, art_present);
        assert_eq!(hit.reads, vec![ws.join("App/opt.txt")]);
        assert!(hit.missing_reads.is_empty());

        // 2. Delete file -> miss -> record absent -> warm absent hit.
        std::fs::remove_file(&opt).unwrap();
        assert!(cache.lookup_in(&key, &src, &ws, false).is_none(), "deleting probed file must invalidate cache");
        assert!(cache.record(&mod_key, &key, &art_absent, "OPT=false\n", std::slice::from_ref(&read), &src, &ws, &build, false));
        let hit_absent = cache.lookup_in(&key, &src, &ws, false).expect("warm hit while probed file remains absent");
        assert_eq!(hit_absent.artifact, art_absent);
        assert!(hit_absent.reads.is_empty());
        assert_eq!(hit_absent.missing_reads, vec![ws.join("App/opt.txt")]);

        // 3. Restore file -> miss -> record present -> warm restored hit.
        std::fs::write(&opt, b"present").unwrap();
        assert!(cache.lookup_in(&key, &src, &ws, false).is_none(), "restoring probed file must invalidate absent entry");
        assert!(cache.record(&mod_key, &key, &art_present, "OPT=true\n", std::slice::from_ref(&read), &src, &ws, &build, false));
        let hit_restored = cache.lookup_in(&key, &src, &ws, false).expect("warm hit after restoring probed file");
        assert_eq!(hit_restored.artifact, art_present);

        // 4. Replace file with directory -> miss & record fails closed (never puts a directory in `reads`).
        std::fs::remove_file(&opt).unwrap();
        std::fs::create_dir(&opt).unwrap();
        assert!(cache.lookup_in(&key, &src, &ws, false).is_none(), "replacing probed file with directory must invalidate");
        assert!(!cache.record(&mod_key, &key, &art_present, "", std::slice::from_ref(&read), &src, &ws, &build, false),
            "recording a directory observation must fail closed");

        std::fs::remove_dir_all(&root).unwrap();
    }

    #[test]
    fn interface_key_and_repack_preserve_digests_and_observations() {
        let root = std::env::temp_dir().join(format!("leap-user-cache-iface-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        let ws = root.join("ws");
        let build = root.join("build");
        let cache = UserCache {
            store: root.join("store"),
            index: root.join("index"),
            modules: root.join("modules"),
            read_store: root.join("store"),
            read_index: root.join("index"),
            read_modules: root.join("modules"),
            stamps_dir: None,
            file_stamps: std::sync::RwLock::new(None),
            staged: None,
        };
        for d in [&ws.join("Pkg"), &build, &cache.store, &cache.index, &cache.modules] {
            std::fs::create_dir_all(d).unwrap();
        }
        let write_art = |bytes: &[u8]| {
            let h = *blake3::hash(bytes).as_bytes();
            let p = crate::artifact::path(&build, &h);
            std::fs::write(&p, bytes).unwrap();
            h
        };
        let art_old = write_art(b"artifact-v1");
        let art_repacked = write_art(b"artifact-repacked-v2");
        let src = ws.join("Pkg/B.lean");
        std::fs::write(&src, "module\nimport Pkg.A\n").unwrap();
        let extra = ws.join("Pkg/data.txt");
        std::fs::write(&extra, b"hello").unwrap();
        let read = cwd_read(&ws, "Pkg/data.txt");
        let mod_key = [91; 32];
        let exact_old = UserCache::key(&mod_key, &[[1; 32]]);
        let exact_new = UserCache::key(&mod_key, &[[2; 32]]);
        let iface_key = UserCache::interface_key(&mod_key, true, &[7; 32]);
        let digests = crate::build::interface::SelfDigests {
            pub_hash: [11; 32],
            meta_hash: [12; 32],
            all_hash: [13; 32],
            kernel_pub_hash: [14; 32],
        };

        assert!(cache.record_with_interface(
            &mod_key, &exact_old, Some(&iface_key), Some(digests),
            &art_old, "warn\n", std::slice::from_ref(&read), &src, &ws, None, &build, Scope::Portable,
        ));
        let hit = cache.lookup_in(&iface_key, &src, &ws, false).expect("interface key hits");
        assert_eq!(hit.artifact, art_old);
        assert_eq!(hit.self_digests, Some(digests));
        assert_eq!(hit.messages, "warn\n");
        assert!(cache.lookup_in(&exact_new, &src, &ws, false).is_none());

        assert!(cache.record_repacked(
            &mod_key, &exact_new, &iface_key, &art_old, &art_repacked, &src, &ws, &build, false,
        ));
        let exact_hit = cache.lookup_in(&exact_new, &src, &ws, false).expect("repacked exact key hits");
        assert_eq!(exact_hit.artifact, art_repacked);
        assert_eq!(exact_hit.self_digests, Some(digests));
        assert_eq!(exact_hit.messages, "warn\n");
        assert_eq!(exact_hit.reads, vec![ws.join("Pkg/data.txt")]);
        let iface_hit = cache.lookup_in(&iface_key, &src, &ws, false).expect("refreshed interface key hits");
        assert_eq!(iface_hit.artifact, art_repacked);

        // Mutating the observed read invalidates the repacked exact entry as well.
        std::fs::write(&extra, b"changed").unwrap();
        assert!(cache.lookup_in(&exact_new, &src, &ws, false).is_none());

        std::fs::remove_dir_all(&root).unwrap();
    }

    /// Source-derived reads inside a package tree (including sibling/path dependencies outside the workspace root,
    /// such as linters reading project metadata files) are stored portably as
    /// `parent_rel`, hardcoded literals in source stay isolated, and out-of-tree fixed reads (like toolchain `cadical`)
    /// are stored as `external_abs` (reusable across worktrees on the same machine, omitted from release packs).
    #[test]
    fn source_derived_package_reads_and_external_abs_reuse_across_worktrees() {
        use crate::artifact::{Header, Origin, Section};
        let root = std::env::temp_dir().join(format!("leap-user-cache-derived-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        let cache = UserCache::open_in(root.clone(), None);
        let build = root.join("build");
        let tool_bin = root.join("toolchain/bin/cadical");
        let (wt1, wt2) = (root.join("wt1"), root.join("wt2"));
        for dir in [
            &cache.store,
            &cache.index,
            &cache.modules,
            &build,
            tool_bin.parent().unwrap(),
            &wt1.join("app"),
            &wt1.join("deps/mathlib/Mathlib/Data"),
            &wt1.join("deps/mathlib/scripts"),
            &wt2.join("app"),
            &wt2.join("deps/mathlib/Mathlib/Data"),
            &wt2.join("deps/mathlib/scripts"),
        ] {
            std::fs::create_dir_all(dir).unwrap();
        }
        std::fs::write(&tool_bin, b"cadical-v1").unwrap();
        for wt in [&wt1, &wt2] {
            std::fs::write(wt.join("deps/mathlib/Mathlib.lean"), "import Mathlib.Data.Foo\n").unwrap();
            std::fs::write(wt.join("deps/mathlib/scripts/forbiddenDirs.json"), "{}\n").unwrap();
            std::fs::write(wt.join("deps/mathlib/Mathlib/Data/Foo.lean"), "def x := 1\n").unwrap();
        }
        let mk_art = |body: &[u8]| {
            let hdr = Header { module: "Mathlib.Data.Foo".into(), origin: Origin::Built, base: [1; 32], direct: Vec::new() };
            crate::artifact::store(&build, &hdr, &[], &[(Section::Constants, body)]).unwrap()
        };
        let art = mk_art(b"mathlib-foo");

        // 1. Package-relative reads marked `source_relative` (as recorded for `include_str` and verified
        // package-relative reads, including path-deps outside `ws`) hit portably in `wt2` via `parent_rel`.
        let key_hdr = [80; 32];
        let src1 = wt1.join("deps/mathlib/Mathlib/Data/Foo.lean");
        let src2 = wt2.join("deps/mathlib/Mathlib/Data/Foo.lean");
        assert!(cache.record_with_interface(
            &[81; 32],
            &key_hdr,
            None,
            None,
            &art,
            "",
            &[
                src_read(wt1.join("deps/mathlib/Mathlib.lean")),
                src_read(wt1.join("deps/mathlib/scripts/forbiddenDirs.json")),
            ],
            &src1,
            &wt1.join("app"),
            Some("Mathlib.Data.Foo"),
            &build,
            Scope::Portable,
        ));
        let hit2 = cache.lookup_in(&key_hdr, &src2, &wt2.join("app"), false).expect("portable hit in wt2");
        assert!(!hit2.path_dependent);
        assert!(!hit2.has_external_abs);
        // Editing wt2's `forbiddenDirs.json` invalidates wt2's hit.
        std::fs::write(wt2.join("deps/mathlib/scripts/forbiddenDirs.json"), "{\"a\": []}\n").unwrap();
        assert!(cache.lookup_in(&key_hdr, &src2, &wt2.join("app"), false).is_none());

        // 2. Any in-tree absolute read NOT marked `source_relative` fails closed as path-dependent.
        let lit_file = wt1.join("deps/mathlib/scripts/forbiddenDirs.json");
        let src_lit1 = wt1.join("deps/mathlib/Mathlib/Data/Lit.lean");
        let src_lit2 = wt2.join("deps/mathlib/Mathlib/Data/Lit.lean");
        let lit_body = format!("def p := \"{}\"\n", lit_file.display());
        std::fs::write(&src_lit1, &lit_body).unwrap();
        std::fs::write(&src_lit2, &lit_body).unwrap();
        let key_lit = [82; 32];
        assert!(cache.record_with_interface(
            &[83; 32],
            &key_lit,
            None,
            None,
            &art,
            "",
            &[abs_read(lit_file)],
            &src_lit1,
            &wt1.join("app"),
            Some("Mathlib.Data.Lit"),
            &build,
            Scope::Portable,
        ));
        assert!(cache.lookup_in(&key_lit, &src_lit1, &wt1.join("app"), false).unwrap().path_dependent);
        assert!(cache.lookup_in(&key_lit, &src_lit2, &wt2.join("app"), false).is_none());

        // 3. Out-of-tree fixed binary read (toolchain `cadical`) hits across worktrees with `has_external_abs = true`
        // and invalidates when the binary changes.
        let key_ext = [84; 32];
        assert!(cache.record_with_interface(
            &[85; 32],
            &key_ext,
            None,
            None,
            &art,
            "",
            &[abs_read(tool_bin.clone())],
            &src1,
            &wt1.join("app"),
            Some("Mathlib.Data.Foo"),
            &build,
            Scope::Portable,
        ));
        let ext_hit = cache.lookup_in(&key_ext, &src2, &wt2.join("app"), false).expect("cross-worktree hit for toolchain binary");
        assert!(!ext_hit.path_dependent);
        assert!(ext_hit.has_external_abs);
        std::fs::write(&tool_bin, b"cadical-v2").unwrap();
        assert!(cache.lookup_in(&key_ext, &src2, &wt2.join("app"), false).is_none());

        let _ = std::fs::remove_dir_all(&root);
    }

    #[test]
    fn canonicalize_sources_matches_per_path_across_symlinks_and_missing() {
        let root = std::env::temp_dir().join(format!("leap-canon-sources-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        let dir_a = root.join("real/sub");
        let dir_b = root.join("other");
        std::fs::create_dir_all(&dir_a).unwrap();
        std::fs::create_dir_all(&dir_b).unwrap();
        let link_dir = root.join("link_sub");
        std::os::unix::fs::symlink(&dir_a, &link_dir).unwrap();

        let mut owned = Vec::new();
        for i in 0..10 {
            let f = dir_a.join(format!("Mod{i}.lean"));
            std::fs::write(&f, format!("def x{i} := {i}\n")).unwrap();
            owned.push(f);
        }
        // Symlinked parent directory, symlinked file itself, `..` segment, and missing file.
        owned.push(link_dir.join("Mod0.lean"));
        let link_file = dir_b.join("Alias.lean");
        std::os::unix::fs::symlink(dir_a.join("Mod1.lean"), &link_file).unwrap();
        owned.push(link_file);
        owned.push(dir_a.join("../sub/Mod2.lean"));
        owned.push(dir_a.join("Missing.lean"));
        owned.push(root.join("no_such_dir/Missing.lean"));

        let refs: Vec<&std::path::Path> = owned.iter().map(std::path::PathBuf::as_path).collect();
        let batch = super::canonicalize_sources(&refs);
        assert_eq!(batch.len(), refs.len());
        for (p, got) in refs.iter().zip(batch) {
            let norm = super::normalize_source(p);
            let real = super::canonical_path(&norm);
            assert_eq!(got, (norm, real), "mismatch for {}", p.display());
        }
        let _ = std::fs::remove_dir_all(&root);
    }

    #[test]
    fn candidate_needs_file_stamps_reflects_hashed_reads_and_stock_files() {
        let root = std::env::temp_dir().join(format!("leap-cand-stamps-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        let cache = UserCache::open_in(root.join("cache"), None);
        let build = root.join("build");
        std::fs::create_dir_all(&build).unwrap();
        let src = root.join("M.lean");
        std::fs::write(&src, "def a := 1\n").unwrap();
        let read_file = root.join("data.txt");
        std::fs::write(&read_file, "hello").unwrap();
        let missing_file = root.join("absent.txt");
        let art = *blake3::hash(b"dummy-artifact").as_bytes();
        let art_path = crate::artifact::path(&build, &art);
        std::fs::create_dir_all(art_path.parent().unwrap()).unwrap();
        std::fs::write(&art_path, b"dummy-artifact").unwrap();

        let norm = super::normalize_source(&src);
        let real = super::canonical_path(&norm);
        let ws = super::canonical_path(&root);

        let k_none = [91; 32];
        assert!(cache.record(&[90; 32], &k_none, &art, "", &[], &src, &root, &build, false));
        let c_none = cache.read_candidate(&k_none, &norm, &real, &ws, false, None).expect("candidate without reads");
        assert!(!c_none.needs_file_stamps());

        let k_miss = [92; 32];
        assert!(cache.record(&[90; 32], &k_miss, &art, "", &[src_read(missing_file)], &src, &root, &build, false));
        let c_miss = cache.read_candidate(&k_miss, &norm, &real, &ws, false, None).expect("candidate with missing read only");
        assert!(!c_miss.needs_file_stamps());

        let k_read = [93; 32];
        assert!(cache.record(&[90; 32], &k_read, &art, "", &[src_read(read_file)], &src, &root, &build, false));
        let c_read = cache.read_candidate(&k_read, &norm, &real, &ws, false, None).expect("candidate with hashed read");
        assert!(c_read.needs_file_stamps());

        let _ = std::fs::remove_dir_all(&root);
    }

    #[test]
    fn stand_in_flag_is_cached_in_index_and_falls_back_to_read_origin() {
        use crate::artifact::{Artifact, Header, Origin, Section};
        let root = std::env::temp_dir().join(format!("leap-user-cache-origin-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        let cache = UserCache::open_in(root.clone(), None);
        let build = root.join("build");
        let ws = root.join("ws");
        for dir in [&cache.store, &cache.index, &cache.modules, &build, &ws] {
            std::fs::create_dir_all(dir).unwrap();
        }
        let src = ws.join("M.lean");
        std::fs::write(&src, "def x := 1\n").unwrap();
        let olean = ws.join("M.olean");
        std::fs::write(&olean, b"stock-olean").unwrap();
        let olean_hash = *blake3::hash(b"stock-olean").as_bytes();

        let mk_art = |origin: Origin, body: &[u8]| {
            let hdr = Header { module: "M".into(), origin, base: [1; 32], direct: Vec::new() };
            crate::artifact::store(&build, &hdr, &[], &[(Section::Constants, body)]).unwrap()
        };
        let built_art = mk_art(Origin::Built, b"built");
        let standin_art = mk_art(Origin::StandIn, b"standin");
        let boot_art = mk_art(Origin::Bootstrap, b"boot");

        assert_eq!(Artifact::read_origin(&crate::artifact::path(&build, &built_art)).unwrap(), Origin::Built);
        assert_eq!(Artifact::read_origin(&crate::artifact::path(&build, &standin_art)).unwrap(), Origin::StandIn);
        assert_eq!(Artifact::read_origin(&crate::artifact::path(&build, &boot_art)).unwrap(), Origin::Bootstrap);

        let key_built = [90; 32];
        assert!(cache.record(&[91; 32], &key_built, &built_art, "", &[], &src, &ws, &build, false));
        let hit_built = cache.lookup_in(&key_built, &src, &ws, false).unwrap();
        assert_eq!(hit_built.stand_in, Some(false));
        assert!(!super::stand_in(&cache, &hit_built));

        let key_standin = [92; 32];
        assert!(cache.record_stand_in(&[93; 32], &key_standin, &standin_art, "", &src, &ws, &[(olean, olean_hash)], &build));
        let hit_standin = cache.lookup_in(&key_standin, &src, &ws, false).unwrap();
        assert_eq!(hit_standin.stand_in, Some(true));
        assert!(super::stand_in(&cache, &hit_standin));

        // Legacy index entry without `"stand_in"` falls back to `Artifact::read_origin`.
        let key_legacy = [94; 32];
        cache.write_index(&key_legacy, &serde_json::json!({
            "artifact": crate::artifact::hex(&standin_art),
            "messages": "",
            "reads": [],
        }));
        let hit_legacy = cache.lookup_in(&key_legacy, &src, &ws, false).unwrap();
        assert_eq!(hit_legacy.stand_in, None);
        assert!(super::stand_in(&cache, &hit_legacy));

        let _ = std::fs::remove_dir_all(&root);
    }

    #[test]
    fn preferred_stand_in_survives_other_workspace_source_build() {
        use crate::artifact::{Header, Origin, Section};
        let root = std::env::temp_dir().join(format!("leap-user-cache-prefer-standin-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        let cache = UserCache::open_in(root.clone(), None);
        let build = root.join("build");
        let ws_a = root.join("ws-a");
        let ws_b = root.join("ws-b");
        for dir in [&cache.store, &cache.index, &cache.modules, &build, &ws_a, &ws_b] {
            std::fs::create_dir_all(dir).unwrap();
        }
        let src_a = ws_a.join("Header.lean");
        let src_b = ws_b.join("Header.lean");
        std::fs::write(&src_a, "def h := 1\n").unwrap();
        std::fs::write(&src_b, "def h := 1\n").unwrap();
        let olean_a = ws_a.join("Header.olean");
        std::fs::write(&olean_a, b"stock-olean-a").unwrap();
        let hash_a = *blake3::hash(b"stock-olean-a").as_bytes();

        let mk_art = |origin: Origin, body: &[u8]| {
            let hdr = Header { module: "Header".into(), origin, base: [1; 32], direct: Vec::new() };
            crate::artifact::store(&build, &hdr, &[], &[(Section::Constants, body)]).unwrap()
        };
        let standin_a = mk_art(Origin::StandIn, b"standin-a");
        let built_b = mk_art(Origin::Built, b"built-b");
        let other_hash = [99; 32];

        let (mod_key, key, key_only_standin) = ([41; 32], [42; 32], [43; 32]);
        assert!(cache.record_stand_in(&mod_key, &key, &standin_a, "", &src_a, &ws_a, &[(olean_a.clone(), hash_a)], &build));
        assert!(cache.record_stand_in(&mod_key, &key_only_standin, &standin_a, "", &src_a, &ws_a, &[(olean_a.clone(), hash_a)], &build));
        // Workspace B publishes a portable source-built artifact under the same key.
        assert!(cache.record(&mod_key, &key, &built_b, "", &[], &src_b, &ws_b, &build, false));

        let canon_a = super::canonical_path(&ws_a);
        let norm_a = super::normalize_source(&src_a);
        let real_a = super::canonical_path(&norm_a);

        // Without prior preference (e.g. fresh workspace or after `--no-olean`), source-first returns B's portable build.
        assert_eq!(cache.lookup_in_prefer(&key, &src_a, &ws_a, false, None).unwrap().artifact, built_b);
        assert_eq!(cache.read_candidate(&key, &norm_a, &real_a, &canon_a, false, None).unwrap().artifact, built_b);

        // With A's prior stand-in preference in mixed mode, A retains its still-valid stand-in.
        assert_eq!(cache.lookup_in_prefer(&key, &src_a, &ws_a, false, Some(&standin_a)).unwrap().artifact, standin_a);
        let cand = cache.read_candidate(&key, &norm_a, &real_a, &canon_a, false, Some(&standin_a)).unwrap();
        assert_eq!(cand.artifact, standin_a);
        assert!(cand.from_stand_in);
        assert_eq!(cache.validate_candidate_ref(&cand, &canon_a).unwrap().artifact, standin_a);

        // Explicit `--no-olean` (`leap_only = true`) ignores the preference and returns B's portable build.
        assert_eq!(cache.lookup_in_prefer(&key, &src_a, &ws_a, true, Some(&standin_a)).unwrap().artifact, built_b);
        assert_eq!(cache.read_candidate(&key, &norm_a, &real_a, &canon_a, true, Some(&standin_a)).unwrap().artifact, built_b);

        // A stale/mismatched preferred hash prefers B's portable build when present, and still falls back to the
        // valid stand-in when no portable build exists.
        assert_eq!(cache.lookup_in_prefer(&key, &src_a, &ws_a, false, Some(&other_hash)).unwrap().artifact, built_b);
        assert_eq!(cache.read_candidate(&key, &norm_a, &real_a, &canon_a, false, Some(&other_hash)).unwrap().artifact, built_b);
        assert_eq!(cache.lookup_in_prefer(&key_only_standin, &src_a, &ws_a, false, Some(&other_hash)).unwrap().artifact, standin_a);
        assert_eq!(cache.read_candidate(&key_only_standin, &norm_a, &real_a, &canon_a, false, Some(&other_hash)).unwrap().artifact, standin_a);

        // If A's stock `.olean` changes on disk, Phase 2 validation rejects the stand-in candidate and Phase 4
        // exact lookup falls through cleanly to B's portable source build.
        std::fs::write(&olean_a, b"stock-olean-a-modified").unwrap();
        let stale_cand = cache.read_candidate(&key, &norm_a, &real_a, &canon_a, false, Some(&standin_a)).unwrap();
        assert_eq!(stale_cand.artifact, standin_a);
        assert!(cache.validate_candidate_ref(&stale_cand, &canon_a).is_none());
        assert_eq!(cache.lookup_in_prefer(&key, &src_a, &ws_a, false, Some(&standin_a)).unwrap().artifact, built_b);

        let _ = std::fs::remove_dir_all(&root);
    }

    #[test]
    fn file_stamp_store_flat_format_and_module_key_for_file_cache_settled_sources() {
        let root = std::env::temp_dir().join(format!("leap-source-key-stamps-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        let ws = root.join("ws");
        let dir_a = ws.join("a");
        let dir_b = ws.join("b");
        std::fs::create_dir_all(&dir_a).unwrap();
        std::fs::create_dir_all(&dir_b).unwrap();
        let src = dir_a.join("Mod.lean");
        let alt = dir_b.join("Mod.lean");
        std::fs::write(&src, b"def x : Nat := 1\n").unwrap();
        std::fs::write(&alt, b"def x : Nat := 2\n").unwrap();
        let link_dir = ws.join("link");
        std::os::unix::fs::symlink(&dir_a, &link_dir).unwrap();
        let via_link = link_dir.join("Mod.lean");

        // Flat codec round-trips and rejects wrong magic or truncated payloads.
        let sample = vec![super::StampEntry {
            path_hash: [3u8; 32],
            file: super::VerifiedFile {
                stat: crate::build::plan_cache::Stamp::from_parts(17, 123_456, 7, 99),
                lstat: crate::build::plan_cache::Stamp::from_parts(18, 123_457, 7, 100),
                hash: [9u8; 32],
            },
        }];
        let encoded = super::encode_stamp_entries(&sample);
        assert_eq!(encoded.len(), super::STAMP_MAGIC.len() + super::STAMP_ENTRY_BYTES);
        assert_eq!(super::decode_stamp_entries(&encoded).as_deref(), Some(sample.as_slice()));
        assert!(super::decode_stamp_entries(&encoded[..encoded.len() - 1]).is_none());
        assert!(super::decode_stamp_entries(b"LFSC0002garbage").is_none());

        let base = [11u8; 32];
        let base2 = [12u8; 32];
        let expected_v1 = UserCache::module_key_with_natives(&base, "Mod", b"def x : Nat := 1\n", "opts=1", Some("n:abc"));
        let expected_v2 = UserCache::module_key_with_natives(&base, "Mod", b"def x : Nat := 2\n", "opts=1", Some("n:abc"));
        let expected_opts = UserCache::module_key_with_natives(&base, "Mod", b"def x : Nat := 1\n", "opts=2", Some("n:abc"));
        let expected_nat = UserCache::module_key_with_natives(&base, "Mod", b"def x : Nat := 1\n", "opts=1", None);
        let expected_base = UserCache::module_key_with_natives(&base2, "Mod", b"def x : Nat := 1\n", "opts=1", Some("n:abc"));

        let cache = UserCache::open_in(root.join("cache"), None);
        // Racy (<2s) file computes accurately without persisting to the stamp file.
        assert_eq!(cache.module_key_for_file(&src, &base, "Mod", "opts=1", Some("n:abc"), &ws), Some(expected_v1));
        cache.flush_and_release_stamps();
        let stamps_dir = root.join("cache").join("file-stamps");
        assert!(!stamps_dir.exists() || std::fs::read_dir(&stamps_dir).unwrap().next().is_none());

        // Settled file (> RACY) persists and reloads across sessions, and stays distinct across settings/native/base.
        let old_time = std::time::SystemTime::now() - std::time::Duration::from_secs(10);
        for p in [&src, &alt] {
            std::fs::File::options().write(true).open(p).unwrap().set_modified(old_time).unwrap();
        }
        assert_eq!(cache.module_key_for_file(&src, &base, "Mod", "opts=1", Some("n:abc"), &ws), Some(expected_v1));
        assert_eq!(cache.module_key_for_file(&via_link, &base, "Mod", "opts=1", Some("n:abc"), &ws), Some(expected_v1));
        cache.flush_and_release_stamps();

        let reloaded = UserCache::open_in(root.join("cache"), None);
        reloaded.preload_stamps(&ws);
        let key_hash = super::path_stamp_key(&src);
        let expected_digest = *blake3::hash(b"def x : Nat := 1\n").as_bytes();
        {
            let guard = reloaded.file_stamps.read().unwrap();
            let store = guard.as_ref().unwrap();
            assert_eq!(store.loaded.len(), 2, "only one per-path digest entry per settled file");
            assert_eq!(store.lookup_loaded(&key_hash).map(|v| v.hash), Some(expected_digest));
        }
        // Varying settings, native_key, or base reuses the same single per-path digest entry without adding orphans.
        assert_eq!(reloaded.module_key_for_file(&src, &base, "Mod", "opts=1", Some("n:abc"), &ws), Some(expected_v1));
        assert_eq!(reloaded.module_key_for_file(&src, &base, "Mod", "opts=2", Some("n:abc"), &ws), Some(expected_opts));
        assert_eq!(reloaded.module_key_for_file(&src, &base, "Mod", "opts=1", None, &ws), Some(expected_nat));
        assert_eq!(reloaded.module_key_for_file(&src, &base2, "Mod", "opts=1", Some("n:abc"), &ws), Some(expected_base));
        assert!(reloaded.verify_blake3_hash(&src, &expected_digest, Some(&ws)));
        assert!(reloaded.file_stamps.read().unwrap().as_ref().unwrap().dirty.lock().unwrap().is_empty());

        // Editing the file or retargeting an ancestor symlink invalidates the cached module key.
        std::fs::write(&src, b"def x : Nat := 2\n").unwrap();
        assert_eq!(reloaded.module_key_for_file(&src, &base, "Mod", "opts=1", Some("n:abc"), &ws), Some(expected_v2));
        std::fs::remove_file(&link_dir).unwrap();
        std::os::unix::fs::symlink(&dir_b, &link_dir).unwrap();
        assert_eq!(reloaded.module_key_for_file(&via_link, &base, "Mod", "opts=1", Some("n:abc"), &ws), Some(expected_v2));

        let _ = std::fs::remove_dir_all(&root);
    }

    #[test]
    fn typed_candidate_read_matches_untyped_lookup_and_rejects_malformed_reads() {
        use crate::artifact::{Header, Origin, Section};
        let root = std::env::temp_dir().join(format!("leap-typed-cand-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        let build = root.join("build");
        let ws = root.join("ws");
        std::fs::create_dir_all(&ws).unwrap();
        let src = ws.join("A.lean");
        let data = ws.join("data.txt");
        std::fs::write(&src, b"-- a").unwrap();
        std::fs::write(&data, b"payload").unwrap();

        let cache = UserCache::open_in(root.join("cache"), None);
        let hdr = Header { module: "A".into(), origin: Origin::Built, base: [2; 32], direct: Vec::new() };
        let art = crate::artifact::store(&build, &hdr, &[], &[(Section::Constants, b"body")]).unwrap();
        let data_hash = blake3::hash(b"payload").to_hex().to_string();
        let canon_ws = super::canonical_path(&ws);
        let norm_src = super::normalize_source(&src);
        let real_src = super::canonical_path(&norm_src);

        // Record a valid portable entry with both an existing read and a missing-read probe.
        let key_ok = [61u8; 32];
        let target = crate::artifact::path(&cache.store, &art);
        super::link(&crate::artifact::path(&build, &art), &target).unwrap();
        cache.write_index(&key_ok, &serde_json::json!({
            "artifact": crate::artifact::hex(&art),
            "messages": "ok",
            "reads": [
                {"kind": "source_rel", "path": "data.txt", "hash": data_hash},
                {"kind": "source_rel", "path": "absent.txt", "hash": serde_json::Value::Null},
            ],
        }));
        let cand = cache.read_candidate(&key_ok, &norm_src, &real_src, &canon_ws, false, None).unwrap();
        assert!(cand.needs_file_stamps());
        let entry_typed = cache.validate_candidate_ref(&cand, &canon_ws).unwrap();
        let entry_untyped = cache.lookup_in(&key_ok, &src, &ws, false).unwrap();
        assert_eq!(entry_typed.artifact, entry_untyped.artifact);
        assert_eq!(entry_typed.messages, entry_untyped.messages);
        assert_eq!(entry_typed.reads, entry_untyped.reads);
        assert_eq!(entry_typed.missing_reads, entry_untyped.missing_reads);

        // Malformed read items (missing hash, numeric hash, non-object item, bad kind) and null source_path on
        // a portable entry must be rejected identically to `lookup_in`.
        for (idx, bad_entry) in [
            serde_json::json!({
                "artifact": crate::artifact::hex(&art), "messages": "",
                "reads": [{"kind": "source_rel", "path": "data.txt"}],
            }),
            serde_json::json!({
                "artifact": crate::artifact::hex(&art), "messages": "",
                "reads": [{"kind": "source_rel", "path": "data.txt", "hash": 123}],
            }),
            serde_json::json!({
                "artifact": crate::artifact::hex(&art), "messages": "",
                "reads": ["not-an-object"],
            }),
            serde_json::json!({
                "artifact": crate::artifact::hex(&art), "messages": "",
                "reads": [{"kind": "unknown", "path": "data.txt", "hash": serde_json::Value::Null}],
            }),
            serde_json::json!({
                "artifact": crate::artifact::hex(&art), "messages": "",
                "reads": [], "source_path": serde_json::Value::Null,
            }),
        ].into_iter().enumerate() {
            let k = [70u8 + idx as u8; 32];
            cache.write_index(&k, &bad_entry);
            assert!(cache.lookup_in(&k, &src, &ws, false).is_none(), "untyped case {idx}");
            let typed_ok = cache
                .read_candidate(&k, &norm_src, &real_src, &canon_ws, false, None)
                .and_then(|c| cache.validate_candidate_ref(&c, &canon_ws))
                .is_some();
            assert!(!typed_ok, "typed case {idx}");
        }

        let _ = std::fs::remove_dir_all(&root);
    }

    #[test]
    fn normalize_source_fast_path_matches_component_walk() {
        use std::path::{Path, PathBuf};
        let reference = |source: &Path| {
            let abs = std::path::absolute(source).unwrap_or_else(|_| source.to_path_buf());
            let mut out = PathBuf::new();
            for comp in abs.components() {
                if !matches!(comp, std::path::Component::CurDir) {
                    out.push(comp.as_os_str());
                }
            }
            out
        };
        for case in [
            "/",
            "/a",
            "/a/b/c.lean",
            "/a/.hidden/..dots/file.lean",
            "/a/b/",
            "/a//b/c.lean",
            "/a/./b.lean",
            "/a/.",
            "/a/../b.lean",
            "relative/path.lean",
            "./relative.lean",
        ] {
            let p = Path::new(case);
            assert_eq!(super::normalize_source(p), reference(p), "case {case:?}");
        }
    }

    #[test]
    fn fetch_keeps_an_existing_artifact_when_the_cache_copy_is_gone() {
        let root = std::env::temp_dir().join(format!("leap-pruned-link-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        std::fs::create_dir_all(&root).unwrap();
        let target = root.join("artifact");
        std::fs::write(&target, b"present").unwrap();
        super::link(&root.join("pruned"), &target).unwrap();
        assert_eq!(std::fs::read(&target).unwrap(), b"present");

        // Fresh link into a missing parent directory creates the parent and links.
        let src = root.join("src.oleap");
        std::fs::write(&src, b"small").unwrap();
        let nested = root.join("nested/dir/dst.oleap");
        super::link(&src, &nested).unwrap();
        assert_eq!(std::fs::read(&nested).unwrap(), b"small");

        // A whole (larger) artifact atomically replaces a partial (smaller) one at `nested`.
        let whole = root.join("whole.oleap");
        std::fs::write(&whole, b"larger-whole-artifact").unwrap();
        super::link(&whole, &nested).unwrap();
        assert_eq!(std::fs::read(&nested).unwrap(), b"larger-whole-artifact");

        // A smaller/equal source does not overwrite an existing whole artifact.
        super::link(&src, &nested).unwrap();
        assert_eq!(std::fs::read(&nested).unwrap(), b"larger-whole-artifact");

        // Missing source with missing target still errors.
        assert!(super::link(&root.join("missing"), &root.join("also-missing")).is_err());

        std::fs::remove_dir_all(root).unwrap();
    }
}
