//! A dependency set: the artifacts of the modules a build takes as its dependencies, in `artifacts/`, with
//! `modules.txt`, one line per module in build order (its name and artifact hash), `head.jsonl`, the toolchain's
//! builtin elaboration entries (Lean's builtin simprocs), which every declaration sees, `builtin-parser.jsonl`
//! ([`BUILTIN_PARSER`]), the toolchain's builtin parser state, and `format`, the artifact
//! toolchain identity (`artifact::toolchain`) of the binary that made it, which a binary reading the set must share. A
//! set `leap build` writes over another also has `layers` ([`Layers`]); a toolchain's set, the pipeline's, has none. A
//! build reads its dependencies from their artifacts alone: their constants, elaboration data, parser entries,
//! visibility and import graph, and their kernel sections.
use super::module_data::ModuleData;
use crate::artifact::{Artifact, Hash, Header, Section};
use std::path::{Path, PathBuf};

/// The set's file of the toolchain's builtin parser state, as a parser export's first line has it (`ParseExport.lean`):
/// the parser initializers of Lean's own initialization and the tokens, node kinds and categories they register, named
/// as stock's toolchain names them.
pub const BUILTIN_PARSER: &str = "builtin-parser.jsonl";

/// Optional sidecar file listing module names (one per line, sorted) in a dependency set or snapshot whose
/// constants came from a lossy binary reference stand-in (`LeapExport/Basic.lean`'s `removeMData`, which clears
/// `let`'s `nonDep` and strips metadata). Absent when every module in the set is lossless.
pub const LOSSY_MODULES: &str = "lossy-modules.txt";

/// Sidecar file keyed by the BLAKE3 hash of `modules.txt` (line 1), followed by `<module> <hash>` lines for
/// every module in the set with [`crate::artifact::Origin::StandIn`]. Lets mixed builds discover a workspace's
/// prior stand-in choices without deserializing `set-index.bin` or opening `.oleap` headers.
const STAND_IN_MODULES: &str = "stand-in-modules.txt";

pub struct DependencySet {
    pub dir: PathBuf,
    /// The set's modules in build order. An artifact is open only while its sections are read, so a set of any size
    /// holds no files open.
    pub modules: Vec<Module>,
    /// How it lies over the toolchain, for a set `leap build` wrote over another; none for a toolchain's set.
    pub layers: Option<Layers>,
    /// Sorted names of modules in this set whose constants came from a lossy binary reference stand-in, captured
    /// under the manifest lock at load time.
    pub(crate) lossy_modules: Vec<String>,
    /// Shared advisory reader lease on `dir/.readers.lock` (None on read-only sets) preventing concurrent
    /// [`DependencySet::update`] calls from unlinking artifacts still referenced by this loaded manifest.
    #[allow(dead_code)]
    pub(crate) reader_lease: Option<SetLock>,
}

const READERS_LOCK: &str = ".readers.lock";
const UPDATE_LOCK: &str = ".update.lock";

/// A lock on one of a set's lock files, released when its owner drops it. The lock belongs to the file's open
/// description, which a forked child shares: a lane the build forks without exec, or any child between fork and exec.
/// So the process that took the lock unlocks the description when it drops it, and no child keeps the set locked
/// after; a child dropping its inherited copy only closes it, leaving the owner's lock in place.
pub struct SetLock {
    file: std::fs::File,
    owner: u32,
}

impl Drop for SetLock {
    fn drop(&mut self) {
        if std::process::id() == self.owner {
            let _ = self.file.unlock();
        }
    }
}

fn lock_set_file(dir: &Path, name: &str, exclusive: bool, nonblocking: bool) -> Option<SetLock> {
    if !exclusive && crate::cli::is_in_distribution(dir) {
        return None;
    }
    let path = dir.join(name);
    let file = std::fs::File::options()
        .read(true)
        .write(true)
        .create(true)
        .truncate(false)
        .open(&path)
        .ok()?;
    loop {
        let res = if nonblocking {
            if exclusive { file.try_lock() } else { file.try_lock_shared() }
                .map_err(|e| match e {
                    std::fs::TryLockError::WouldBlock => std::io::Error::from(std::io::ErrorKind::WouldBlock),
                    std::fs::TryLockError::Error(io) => io,
                })
        } else if exclusive {
            file.lock()
        } else {
            file.lock_shared()
        };
        match res {
            Ok(()) => return Some(SetLock { file, owner: std::process::id() }),
            Err(e) if e.kind() == std::io::ErrorKind::Interrupted => continue,
            Err(_) => return None,
        }
    }
}

/// Acquire a shared reader lease on dependency set `dir` so concurrent [`DependencySet::update`] calls will not
/// unlink replaced artifacts while this reader still references them. Returns `None` on read-only/missing sets.
pub fn acquire_reader_lease(dir: &Path) -> Option<SetLock> {
    lock_set_file(dir, READERS_LOCK, false, false)
}

/// Try to acquire a non-blocking exclusive reader lock on dependency set `dir` (returns `None` if any reader holds a
/// lease), used before pruning old cached workspace-prefix sets.
pub(crate) fn try_lock_set_exclusive(dir: &Path) -> Option<SetLock> {
    lock_set_file(dir, READERS_LOCK, true, true)
}

/// Acquire the metadata update lock on dependency set `dir` (shared for consistent reads of `format`/`layers`/
/// `modules.txt`, exclusive for [`DependencySet::update`]). Returns `None` on read-only/missing sets.
pub fn lock_update(dir: &Path, exclusive: bool) -> Option<SetLock> {
    lock_set_file(dir, UPDATE_LOCK, exclusive, false)
}

/// The layers of a set `leap build` wrote over the set `base` (its file `layers`, `toolchain N` and `base M`): its
/// first `toolchain` modules are the toolchain's set, its first `base` modules `base`'s.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Layers {
    pub toolchain: usize,
    pub base: usize,
}

const LAYERS: &str = "layers";

impl Layers {
    pub fn read(dir: &Path) -> Option<Layers> {
        let text = std::fs::read_to_string(dir.join(LAYERS)).ok()?;
        let count = |key: &str| text.lines().find_map(|l| l.strip_prefix(key)?.strip_prefix(' ')?.parse().ok())
            .unwrap_or_else(|| panic!("{}: no `{key}` count", dir.join(LAYERS).display()));
        Some(Layers { toolchain: count("toolchain"), base: count("base") })
    }

    /// The layers of a set written over `base`.
    pub fn over(base: &DependencySet) -> Layers {
        Layers { toolchain: base.toolchain_len(), base: base.modules.len() }
    }

    /// Its file's text, which names a set's directory with its modules.
    pub fn text(&self) -> String {
        format!("toolchain {}\nbase {}\n", self.toolchain, self.base)
    }
}

pub struct Module {
    pub header: Header,
    pub hash: Hash,
    pub path: PathBuf,
    pub directory: crate::artifact::Directory,
}

impl Module {
    pub fn open(&self) -> Artifact {
        Artifact::remap(&self.path, &self.hash, &self.header, &self.directory).unwrap_or_else(|e| panic!("{}: {e}", self.header.module))
    }

    /// [`Module::open`], the artifact completed first when partial (`super::partial::whole_artifact`), for a reader of
    /// all of it; a failure to complete it ends the process.
    pub fn open_whole(&self) -> Artifact {
        super::partial::whole_artifact(self.open()).unwrap_or_else(|e| super::partial::fatal(&e))
    }
}

const SET_INDEX: &str = "set-index.bin";
const SET_INDEX_VERSION: u32 = 2;

#[derive(Clone)]
struct SetIndexEntry {
    hash: Hash,
    header: Header,
    directory: crate::artifact::Directory,
}

struct SetIndex {
    version: u32,
    toolchain: Hash,
    manifest_hash: Hash,
    modules: Vec<SetIndexEntry>,
}

fn cache_index_path(manifest_hash: &Hash) -> PathBuf {
    crate::elab::lean_meta::cache_dir()
        .join("set-indices")
        .join(format!("{}.bin", crate::artifact::hex(manifest_hash)))
}

fn set_index_header_matches(path: &Path, toolchain: &Hash, manifest_hash: &Hash, expected_len: usize) -> bool {
    use std::io::Read;
    let Ok(mut f) = std::fs::File::open(path) else { return false };
    // `SetIndex` flat binary layout: version (u32 LE) + toolchain ([u8; 32]) + manifest_hash ([u8; 32]) + modules.len (u64 LE).
    let mut prefix = [0u8; 4 + 32 + 32 + 8];
    if f.read_exact(&mut prefix).is_err() {
        return false;
    }
    let version = u32::from_le_bytes(prefix[0..4].try_into().unwrap());
    let len = u64::from_le_bytes(prefix[68..76].try_into().unwrap());
    version == SET_INDEX_VERSION
        && &prefix[4..36] == toolchain
        && &prefix[36..68] == manifest_hash
        && len == expected_len as u64
}

fn format_stand_in_modules<'a>(
    manifest_hash: &Hash,
    entries: impl Iterator<Item = (&'a str, &'a Hash, crate::artifact::Origin)>,
) -> String {
    let mut out = format!("{}\n", crate::artifact::hex(manifest_hash));
    for (module, hash, origin) in entries {
        if origin == crate::artifact::Origin::StandIn {
            out.push_str(module);
            out.push(' ');
            out.push_str(&crate::artifact::hex(hash));
            out.push('\n');
        }
    }
    out
}

fn stand_in_sidecar_matches(path: &Path, manifest_hash: &Hash) -> bool {
    use std::io::BufRead;
    let Ok(f) = std::fs::File::open(path) else { return false };
    let mut line = String::new();
    if std::io::BufReader::new(f).read_line(&mut line).is_err() {
        return false;
    }
    line.trim_end_matches(['\r', '\n']) == crate::artifact::hex(manifest_hash)
}

fn try_read_stand_in_sidecar(
    path: &Path,
    manifest_hash: &Hash,
    manifest: &str,
) -> Option<rustc_hash::FxHashMap<String, Hash>> {
    let text = std::fs::read_to_string(path).ok()?;
    let mut lines = text.lines();
    if lines.next()? != crate::artifact::hex(manifest_hash) {
        return None;
    }
    let mut parsed: Vec<(&str, &str, Hash)> = Vec::new();
    for line in lines {
        if line.is_empty() {
            continue;
        }
        let (module, hex) = line.split_once(' ')?;
        let hash = crate::artifact::of_hex(hex).ok()?;
        parsed.push((module, hex, hash));
    }
    if parsed.is_empty() {
        return Some(rustc_hash::FxHashMap::default());
    }
    let mut manifest_map: rustc_hash::FxHashMap<&str, &str> =
        rustc_hash::FxHashMap::with_capacity_and_hasher(parsed.len(), Default::default());
    for line in manifest.lines() {
        let (module, hex) = line.split_once(' ')?;
        manifest_map.insert(module, hex);
    }
    let mut out = rustc_hash::FxHashMap::with_capacity_and_hasher(parsed.len(), Default::default());
    for (module, hex, hash) in parsed {
        let &m_hex = manifest_map.get(module)?;
        if m_hex != hex && crate::artifact::of_hex(m_hex).ok() != Some(hash) {
            return None;
        }
        out.insert(module.to_owned(), hash);
    }
    Some(out)
}

fn encode_set_index(idx: &SetIndex) -> Vec<u8> {
    fn intern_str<'a>(
        intern: &mut rustc_hash::FxHashMap<&'a str, u32>,
        str_blob: &mut Vec<u8>,
        str_ends: &mut Vec<u32>,
        s: &'a str,
    ) -> u32 {
        if let Some(&id) = intern.get(s) {
            return id;
        }
        let id = u32::try_from(str_ends.len()).expect("string table below 2^32");
        str_blob.extend_from_slice(s.as_bytes());
        str_ends.push(u32::try_from(str_blob.len()).expect("string blob below 4 GiB"));
        intern.insert(s, id);
        id
    }
    let mut intern: rustc_hash::FxHashMap<&str, u32> =
        rustc_hash::FxHashMap::with_capacity_and_hasher(idx.modules.len(), Default::default());
    let mut str_blob = Vec::<u8>::with_capacity(idx.modules.len() * 28);
    let mut str_ends = Vec::<u32>::with_capacity(idx.modules.len());
    for m in &idx.modules {
        intern_str(&mut intern, &mut str_blob, &mut str_ends, &m.header.module);
        for d in &m.header.direct {
            intern_str(&mut intern, &mut str_blob, &mut str_ends, &d.module);
        }
    }
    let total_direct: usize = idx.modules.iter().map(|m| m.header.direct.len()).sum();
    let est = 76 + 8 + str_blob.len() + str_ends.len() * 4 + idx.modules.len() * 340 + total_direct * 5;
    let mut out = Vec::with_capacity(est);
    // Prefix matches `set_index_header_matches`: version (u32 LE) + toolchain (32) + manifest_hash (32) + modules.len (u64 LE).
    out.extend_from_slice(&idx.version.to_le_bytes());
    out.extend_from_slice(&idx.toolchain);
    out.extend_from_slice(&idx.manifest_hash);
    out.extend_from_slice(&(idx.modules.len() as u64).to_le_bytes());
    out.extend_from_slice(&(str_ends.len() as u32).to_le_bytes());
    out.extend_from_slice(&(str_blob.len() as u32).to_le_bytes());
    out.extend_from_slice(&str_blob);
    for end in str_ends {
        out.extend_from_slice(&end.to_le_bytes());
    }
    for m in &idx.modules {
        out.extend_from_slice(&m.hash);
        out.extend_from_slice(&intern[m.header.module.as_str()].to_le_bytes());
        out.push(m.header.origin as u8);
        out.extend_from_slice(&m.header.base);
        out.extend_from_slice(&(m.header.direct.len() as u32).to_le_bytes());
        for d in &m.header.direct {
            out.extend_from_slice(&intern[d.module.as_str()].to_le_bytes());
            let flags = u8::from(d.public) | (u8::from(d.all) << 1) | (u8::from(d.meta) << 2);
            out.push(flags);
        }
        m.directory.encode_flat(&mut out);
    }
    out
}

fn decode_set_index(bytes: &[u8], toolchain: &Hash, manifest_hash: &Hash, expected_len: usize) -> Option<SetIndex> {
    fn take<'a>(cur: &mut &'a [u8], n: usize) -> Option<&'a [u8]> {
        let (head, tail) = cur.split_at_checked(n)?;
        *cur = tail;
        Some(head)
    }
    fn read_u32(cur: &mut &[u8]) -> Option<u32> {
        Some(u32::from_le_bytes(take(cur, 4)?.try_into().ok()?))
    }
    let mut cur = bytes;
    let version = read_u32(&mut cur)?;
    let tc: Hash = take(&mut cur, 32)?.try_into().ok()?;
    let mh: Hash = take(&mut cur, 32)?.try_into().ok()?;
    let n_mods = usize::try_from(u64::from_le_bytes(take(&mut cur, 8)?.try_into().ok()?)).ok()?;
    if version != SET_INDEX_VERSION || tc != *toolchain || mh != *manifest_hash || n_mods != expected_len {
        return None;
    }
    let n_strings = read_u32(&mut cur)? as usize;
    let blob_len = read_u32(&mut cur)? as usize;
    let blob = std::str::from_utf8(take(&mut cur, blob_len)?).ok()?;
    let ends_raw = take(&mut cur, n_strings.checked_mul(4)?)?;
    let mut strings: Vec<&str> = Vec::with_capacity(n_strings);
    let mut prev = 0usize;
    for chunk in ends_raw.chunks_exact(4) {
        let end = u32::from_le_bytes(chunk.try_into().unwrap()) as usize;
        if end < prev || end > blob.len() || !blob.is_char_boundary(end) {
            return None;
        }
        strings.push(&blob[prev..end]);
        prev = end;
    }
    let mut modules = Vec::with_capacity(n_mods);
    for _ in 0..n_mods {
        let hash: Hash = take(&mut cur, 32)?.try_into().ok()?;
        let mod_id = read_u32(&mut cur)? as usize;
        let module = (*strings.get(mod_id)?).to_owned();
        let origin = match take(&mut cur, 1)?[0] {
            0 => crate::artifact::Origin::Built,
            1 => crate::artifact::Origin::StandIn,
            2 => crate::artifact::Origin::Bootstrap,
            _ => return None,
        };
        let base: Hash = take(&mut cur, 32)?.try_into().ok()?;
        let n_direct = read_u32(&mut cur)? as usize;
        let direct_raw = take(&mut cur, n_direct.checked_mul(5)?)?;
        let mut direct = Vec::with_capacity(n_direct);
        for chunk in direct_raw.chunks_exact(5) {
            let dep_id = u32::from_le_bytes(chunk[..4].try_into().unwrap()) as usize;
            let flags = chunk[4];
            if flags & !7 != 0 {
                return None;
            }
            direct.push(crate::artifact::DirectImport {
                module: (*strings.get(dep_id)?).to_owned(),
                public: flags & 1 != 0,
                all: flags & 2 != 0,
                meta: flags & 4 != 0,
            });
        }
        let directory = crate::artifact::Directory::decode_flat(&mut cur)?;
        modules.push(SetIndexEntry {
            hash,
            header: Header { module, origin, base, direct },
            directory,
        });
    }
    if !cur.is_empty() {
        return None;
    }
    Some(SetIndex { version, toolchain: tc, manifest_hash: mh, modules })
}

fn try_read_set_index(path: &Path, toolchain: &Hash, manifest_hash: &Hash, expected_len: usize) -> Option<SetIndex> {
    let bytes = std::fs::read(path).ok()?;
    decode_set_index(&bytes, toolchain, manifest_hash, expected_len)
}

fn try_write_set_index(path: &Path, idx: &SetIndex) -> bool {
    let bytes = encode_set_index(idx);
    crate::cli::write_atomic(path, &bytes).is_ok()
}

static TMP_SEQ: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);

/// A unique sibling path beside `target` for staging or retiring a directory.
pub(crate) fn sibling_temp(target: &Path, tag: &str) -> PathBuf {
    let seq = TMP_SEQ.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    let name = target.file_name().expect("a directory path").to_string_lossy();
    target.with_file_name(format!("{name}.{tag}.{}.{seq}", std::process::id()))
}

/// Move `target` aside to a unique sibling name and remove it so no reader ever sees a half-deleted directory.
pub(crate) fn retire_dir(target: &Path) {
    let stale = sibling_temp(target, "stale");
    if std::fs::rename(target, &stale).is_ok() {
        let _ = super::par::remove_dir_all(&stale);
    } else if target.exists() {
        let _ = super::par::remove_dir_all(target);
    }
}

/// Atomically publish `staging` at `dir`, replacing any incomplete leftover at `dir`.
/// Returns `true` when `dir` is complete (published by this call or by a concurrent writer).
pub(crate) fn publish_complete_dir(staging: &Path, dir: &Path, is_complete: impl Fn(&Path) -> bool) -> Result<(), std::io::Error> {
    if let Some(parent) = dir.parent() {
        std::fs::create_dir_all(parent)?;
    }
    match std::fs::rename(staging, dir) {
        Ok(()) => Ok(()),
        Err(first_err) => {
            if is_complete(dir) {
                let _ = super::par::remove_dir_all(staging);
                return Ok(());
            }
            if dir.exists() {
                retire_dir(dir);
                match std::fs::rename(staging, dir) {
                    Ok(()) => return Ok(()),
                    Err(e) => {
                        let _ = super::par::remove_dir_all(staging);
                        if is_complete(dir) {
                            return Ok(());
                        }
                        return Err(e);
                    }
                }
            }
            let _ = super::par::remove_dir_all(staging);
            if is_complete(dir) { Ok(()) } else { Err(first_err) }
        }
    }
}

/// Marker written when an update skipped pruning stale artifacts because an active reader held `.readers.lock`.
/// While present, the next uncontended update runs a full `artifacts/` directory sweep and removes this marker.
const UNPRUNED_MARKER: &str = ".unpruned";

/// Canonical `imports.txt` flag string for an import edge (`p` public, `a` import all, `m` meta).
pub(crate) const fn import_flags_str(public: bool, all: bool, meta: bool) -> &'static str {
    match (public, all, meta) {
        (false, false, false) => "",
        (true, false, false) => "p",
        (false, true, false) => "a",
        (true, true, false) => "pa",
        (false, false, true) => "m",
        (true, false, true) => "pm",
        (false, true, true) => "am",
        (true, true, true) => "pam",
    }
}

/// Lightweight metadata for a [`DependencySet`] loaded from `format`, `modules.txt`, and `layers`
/// without deserializing `set-index.bin` or opening `.oleap` headers. Holds a reader lease for `dir`
/// so its artifacts remain unpruned while in use.
pub struct SetManifest {
    pub dir: PathBuf,
    pub modules: Vec<(String, Hash)>,
    pub layers: Option<Layers>,
    key: Hash,
    toolchain_key: Hash,
    _reader_lease: Option<SetLock>,
}

impl SetManifest {
    pub fn load(dir: &Path) -> Self {
        let reader_lease = acquire_reader_lease(dir);
        let (format, manifest, layers) = {
            let _update_guard = lock_update(dir, false);
            let format = std::fs::read_to_string(dir.join("format"))
                .unwrap_or_else(|e| panic!("{}: {e}", dir.join("format").display()));
            let manifest = std::fs::read_to_string(dir.join("modules.txt"))
                .unwrap_or_else(|e| panic!("{}: {e}", dir.join("modules.txt").display()));
            let layers = Layers::read(dir);
            (format, manifest, layers)
        };
        let ours = crate::artifact::hex(&crate::artifact::toolchain());
        assert_eq!(format.trim(), ours, "{}: a dependency set of another artifact format than this binary's", dir.display());
        let mut modules = Vec::new();
        for line in manifest.lines() {
            let (module, hash) = line
                .split_once(' ')
                .unwrap_or_else(|| panic!("{}: a line is a module and its artifact hash", dir.display()));
            let hash = crate::artifact::of_hex(hash).unwrap_or_else(|e| panic!("{module}: an artifact hash: {e}"));
            modules.push((module.to_owned(), hash));
        }
        let tc_len = layers.map_or(modules.len(), |l| l.toolchain);
        let key = DependencySet::key_of(modules.iter().map(|(_, h)| h));
        let toolchain_key = if tc_len == modules.len() {
            key
        } else {
            DependencySet::key_of(modules[..tc_len].iter().map(|(_, h)| h))
        };
        Self { dir: dir.to_path_buf(), modules, layers, key, toolchain_key, _reader_lease: reader_lease }
    }

    pub fn names(&self) -> impl Iterator<Item = &str> {
        self.modules.iter().map(|(name, _)| name.as_str())
    }

    pub fn len(&self) -> usize {
        self.modules.len()
    }

    pub fn key(&self) -> Hash {
        self.key
    }

    pub fn toolchain_key(&self) -> Hash {
        self.toolchain_key
    }
}

/// Borrowed view of either a full [`DependencySet`] or a lightweight [`SetManifest`] for callers
/// that only need module names, artifact hashes, and set keys on the hot path.
#[derive(Clone, Copy)]
pub(crate) enum SetView<'a> {
    Full(&'a DependencySet),
    Manifest(&'a SetManifest),
}

impl<'a> SetView<'a> {
    pub(crate) fn dir(&self) -> &'a Path {
        match self {
            Self::Full(s) => &s.dir,
            Self::Manifest(m) => &m.dir,
        }
    }

    pub(crate) fn len(&self) -> usize {
        match self {
            Self::Full(s) => s.modules.len(),
            Self::Manifest(m) => m.modules.len(),
        }
    }

    pub(crate) fn key(&self) -> Hash {
        match self {
            Self::Full(s) => s.key(),
            Self::Manifest(m) => m.key(),
        }
    }

    pub(crate) fn toolchain_key(&self) -> Hash {
        match self {
            Self::Full(s) => s.toolchain_key(),
            Self::Manifest(m) => m.toolchain_key(),
        }
    }

    pub(crate) fn hashes_map(&self) -> rustc_hash::FxHashMap<&'a str, Hash> {
        match self {
            Self::Full(s) => s.modules.iter().map(|m| (m.header.module.as_str(), m.hash)).collect(),
            Self::Manifest(m) => m.modules.iter().map(|(n, h)| (n.as_str(), *h)).collect(),
        }
    }

    pub(crate) fn as_full(&self) -> Option<&'a DependencySet> {
        match self {
            Self::Full(s) => Some(s),
            Self::Manifest(_) => None,
        }
    }
}

impl DependencySet {
    /// Whether `dir` holds a complete dependency set for this binary's artifact format: its `format` file matches
    /// the current toolchain, and its manifest, header, builtin parser state, and artifact directory are all present.
    pub fn is_complete(dir: &Path) -> bool {
        let Ok(format) = std::fs::read_to_string(dir.join("format")) else { return false };
        format.trim() == crate::artifact::hex(&crate::artifact::toolchain())
            && dir.join("modules.txt").is_file()
            && dir.join("head.jsonl").is_file()
            && dir.join(BUILTIN_PARSER).is_file()
            && dir.join("artifacts").is_dir()
    }

    pub fn load(dir: &Path) -> DependencySet {
        Self::load_with_cache(dir, true)
    }

    fn load_uncached(dir: &Path) -> DependencySet {
        Self::load_with_cache(dir, false)
    }

    fn load_with_cache(dir: &Path, use_cache: bool) -> DependencySet {
        // Lock order: `.readers.lock` (SH) before `.update.lock` (SH), so metadata (`format`, `layers`, `modules.txt`,
        // `lossy-modules.txt`) is read consistently and any artifacts named by `modules.txt` remain unpruned while
        // `reader_lease` lives.
        let reader_lease = acquire_reader_lease(dir);
        let (format, manifest, manifest_hash, layers, raw_lossy, cached_idx) = {
            let _update_guard = lock_update(dir, false);
            let format = std::fs::read_to_string(dir.join("format")).unwrap_or_else(|e| panic!("{}: {e}", dir.join("format").display()));
            let manifest = std::fs::read_to_string(dir.join("modules.txt")).unwrap_or_else(|e| panic!("{}: {e}", dir.join("modules.txt").display()));
            let layers = Layers::read(dir);
            let raw_lossy = std::fs::read_to_string(dir.join(LOSSY_MODULES)).ok();
            let toolchain = crate::artifact::toolchain();
            let manifest_hash = *blake3::hash(manifest.as_bytes()).as_bytes();
            let cached_idx = if use_cache {
                let n = manifest.lines().count();
                let local = dir.join(SET_INDEX);
                try_read_set_index(&local, &toolchain, &manifest_hash, n)
                    .or_else(|| try_read_set_index(&cache_index_path(&manifest_hash), &toolchain, &manifest_hash, n))
            } else {
                None
            };
            (format, manifest, manifest_hash, layers, raw_lossy, cached_idx)
        };
        let toolchain = crate::artifact::toolchain();
        let ours = crate::artifact::hex(&toolchain);
        assert_eq!(format.trim(), ours, "{}: a dependency set of another artifact format than this binary's", dir.display());
        let store = dir.join("artifacts");
        let lines: Vec<&str> = manifest.lines().collect();
        if let Some(idx) = cached_idx {
            let first_ok = idx.modules.first().is_none_or(|m| crate::artifact::path(&store, &m.hash).is_file());
            let last_ok = idx.modules.last().is_none_or(|m| crate::artifact::path(&store, &m.hash).is_file());
            if first_ok && last_ok {
                let modules: Vec<Module> = idx.modules.into_iter().map(|m| {
                    let path = crate::artifact::path(&store, &m.hash);
                    Module { directory: m.directory, header: m.header, hash: m.hash, path }
                }).collect();
                let lossy_modules = parse_lossy_modules(raw_lossy.as_deref(), &modules);
                return DependencySet { dir: dir.to_path_buf(), modules, layers, lossy_modules, reader_lease };
            }
        }
        let modules = super::par::map(&lines, |line| {
            let (module, hash) = line.split_once(' ').unwrap_or_else(|| panic!("{}: a line is a module and its artifact hash", dir.display()));
            let hash = crate::artifact::of_hex(hash).unwrap_or_else(|e| panic!("{module}: an artifact hash: {e}"));
            let path = crate::artifact::path(&store, &hash);
            let (header, directory) = Artifact::header(&path, &hash).unwrap_or_else(|e| panic!("{module}: {e}"));
            assert_eq!(header.module, module, "{}: modules.txt names {module} for artifact {}", dir.display(), crate::artifact::hex(&hash));
            Module { directory, header, hash, path }
        });
        if modules.len() >= 16 {
            let idx = SetIndex {
                version: SET_INDEX_VERSION,
                toolchain,
                manifest_hash,
                modules: modules.iter().map(|m| SetIndexEntry {
                    hash: m.hash,
                    header: m.header.clone(),
                    directory: m.directory.clone(),
                }).collect(),
            };
            if !try_write_set_index(&dir.join(SET_INDEX), &idx) {
                let _ = try_write_set_index(&cache_index_path(&manifest_hash), &idx);
            }
        }
        let lossy_modules = parse_lossy_modules(raw_lossy.as_deref(), &modules);
        DependencySet { dir: dir.to_path_buf(), modules, layers, lossy_modules, reader_lease }
    }

    /// The set's modules that the stock export `export` lists (its `modules.txt`): a project's pinned export is the
    /// project's import closure, so a build of the project loads its own dependencies of a set that several projects
    /// share. They are closed under imports. The result has no layers, as a published project set has none: a set
    /// `leap build` wrote over the toolchain's (a workspace's baseline set) loses the toolchain modules the export does
    /// not list, so its layers would no longer count its modules.
    pub fn within(self, export: &Path) -> DependencySet {
        let listed = std::fs::read_to_string(export.join("modules.txt")).unwrap_or_else(|e| panic!("{}: {e}", export.join("modules.txt").display()));
        let listed: rustc_hash::FxHashSet<&str> = listed.lines().collect();
        let modules: Vec<Module> = self.modules.into_iter().filter(|m| listed.contains(m.header.module.as_str())).collect();
        let kept: rustc_hash::FxHashSet<&str> = modules.iter().map(|m| m.header.module.as_str()).collect();
        for m in &modules {
            if let Some(d) = m.header.direct.iter().find(|d| !kept.contains(d.module.as_str())) {
                panic!("{}: {} imports {}, which {} does not list", self.dir.display(), m.header.module, d.module, export.display());
            }
        }
        let lossy_modules = self.lossy_modules.into_iter().filter(|m| kept.contains(m.as_str())).collect();
        DependencySet { dir: self.dir, modules, layers: None, lossy_modules, reader_lease: self.reader_lease }
    }

    /// The set without `module`, which none of its other modules imports: a probe builds it ([`super::layout::Layout::probe`]).
    pub fn without(self, module: &str) -> DependencySet {
        let modules: Vec<Module> = self.modules.into_iter().filter(|m| m.header.module != module).collect();
        if let Some(m) = modules.iter().find(|m| m.header.direct.iter().any(|d| d.module == module)) {
            panic!("{}: {} imports {module}, which a probe builds", self.dir.display(), m.header.module);
        }
        assert!(self.layers.is_none(), "{}: a probe's set is a toolchain's", self.dir.display());
        let lossy_modules = self.lossy_modules.into_iter().filter(|m| m != module).collect();
        DependencySet { dir: self.dir, modules, layers: None, lossy_modules, reader_lease: self.reader_lease }
    }

    pub fn names(&self) -> impl Iterator<Item = &str> {
        self.modules.iter().map(|m| m.header.module.as_str())
    }

    /// The sorted names of modules in this set whose constants came from a lossy binary reference stand-in.
    pub fn lossy_modules(&self) -> &[String] {
        &self.lossy_modules
    }

    /// The set's identity: its modules' artifact hashes in build order.
    pub fn key(&self) -> Hash {
        Self::key_of(self.modules.iter().map(|m| &m.hash))
    }

    /// The set's identity ([`DependencySet::key`]) computed directly from `format` and `modules.txt`
    /// without deserializing `set-index.bin` or opening `.oleap` headers.
    pub fn read_key(dir: &Path) -> Hash {
        let _update_guard = lock_update(dir, false);
        let format = std::fs::read_to_string(dir.join("format"))
            .unwrap_or_else(|e| panic!("{}: {e}", dir.join("format").display()));
        let ours = crate::artifact::hex(&crate::artifact::toolchain());
        assert_eq!(format.trim(), ours, "{}: a dependency set of another artifact format than this binary's", dir.display());
        let manifest = std::fs::read_to_string(dir.join("modules.txt"))
            .unwrap_or_else(|e| panic!("{}: {e}", dir.join("modules.txt").display()));
        let mut h = blake3::Hasher::new();
        for line in manifest.lines() {
            let (module, hash) = line.split_once(' ').unwrap_or_else(|| panic!("{}: a line is a module and its artifact hash", dir.display()));
            let hash = crate::artifact::of_hex(hash).unwrap_or_else(|e| panic!("{module}: an artifact hash: {e}"));
            h.update(&hash);
        }
        *h.finalize().as_bytes()
    }

    /// The `(module -> artifact_hash)` map of modules in `dir` whose header origin is
    /// [`crate::artifact::Origin::StandIn`], read from `stand-in-modules.txt` without deserializing
    /// `set-index.bin` or opening `.oleap` headers. Returns an empty map if `dir` is absent, incomplete, of
    /// another artifact format, or lacks a sidecar matching `modules.txt`.
    pub(crate) fn stand_in_hashes(dir: &Path) -> rustc_hash::FxHashMap<String, Hash> {
        if !Self::is_complete(dir) {
            return Default::default();
        }
        let _reader_lease = acquire_reader_lease(dir);
        let _update_guard = lock_update(dir, false);
        let Ok(format) = std::fs::read_to_string(dir.join("format")) else {
            return Default::default();
        };
        let Ok(manifest) = std::fs::read_to_string(dir.join("modules.txt")) else {
            return Default::default();
        };
        Self::stand_in_hashes_locked(dir, &format, &manifest)
    }

    /// Like [`DependencySet::stand_in_hashes`], reusing `format` and `manifest` already read under a shared
    /// reader lease and update lock on `dir`.
    pub(crate) fn stand_in_hashes_locked(
        dir: &Path,
        format: &str,
        manifest: &str,
    ) -> rustc_hash::FxHashMap<String, Hash> {
        let toolchain = crate::artifact::toolchain();
        if format.trim() != crate::artifact::hex(&toolchain) || manifest.trim().is_empty() {
            return Default::default();
        }
        let manifest_hash = *blake3::hash(manifest.as_bytes()).as_bytes();
        try_read_stand_in_sidecar(&dir.join(STAND_IN_MODULES), &manifest_hash, manifest)
            .unwrap_or_default()
    }

    /// The number of its first modules that are the toolchain's set: all of a toolchain's set's.
    pub fn toolchain_len(&self) -> usize {
        self.layers.map_or(self.modules.len(), |l| l.toolchain)
    }

    /// The identity of the toolchain's set it lies over ([`DependencySet::toolchain_len`]), which every module built
    /// over it is built over, however a build splits the rest between its set and itself: an artifact's `base` and its
    /// user-cache key's.
    pub fn toolchain_key(&self) -> Hash {
        Self::key_of(self.modules[..self.toolchain_len()].iter().map(|m| &m.hash))
    }

    /// The identity of a set of the modules whose artifacts are `hashes`, in build order ([`DependencySet::key`]).
    pub fn key_of<'a>(hashes: impl IntoIterator<Item = &'a Hash>) -> Hash {
        let mut h = blake3::Hasher::new();
        for hash in hashes { h.update(hash); }
        *h.finalize().as_bytes()
    }

    /// Each module's direct imports as `(index, public, all, meta)` tuples in build order.
    pub fn import_edges(&self) -> Vec<Vec<(u32, bool, bool, bool)>> {
        let index: rustc_hash::FxHashMap<&str, u32> = self.names().enumerate().map(|(k, n)| (n, k as u32)).collect();
        self.modules.iter().enumerate().map(|(k, a)| a.header.direct.iter().map(|d| {
            let j = *index.get(d.module.as_str()).unwrap_or_else(|| panic!("{} imports {}, which its dependency set lacks", a.header.module, d.module));
            assert!((j as usize) < k, "{} imports {}, which comes later in its dependency set", a.header.module, d.module);
            (j, d.public, d.all, d.meta)
        }).collect()).collect()
    }

    /// Each module's imports, as build-order indices with `imports.txt`'s flags: its header's direct imports.
    pub fn imports(&self) -> Vec<Vec<(usize, &'static str)>> {
        let index: rustc_hash::FxHashMap<&str, usize> = self.names().enumerate().map(|(k, n)| (n, k)).collect();
        self.modules.iter().enumerate().map(|(k, a)| a.header.direct.iter().map(|d| {
            let j = *index.get(d.module.as_str()).unwrap_or_else(|| panic!("{} imports {}, which its dependency set lacks", a.header.module, d.module));
            assert!(j < k, "{} imports {}, which comes later in its dependency set", a.header.module, d.module);
            (j, import_flags_str(d.public, d.all, d.meta))
        }).collect()).collect()
    }

    /// What a build takes of each module's data (its artifact's module section) besides its parser entries, in build
    /// order.
    pub(crate) fn module_data(&self) -> Vec<SetModuleData> {
        super::par::map(&self.modules, |module| {
            let a = module.open();
            crate::json::from_slice_deep(a.section(Section::Module).unwrap_or_else(|e| panic!("{}: {e}", a.header.module))).expect("module data")
        })
    }

    /// Read `Section::Module` (and `Section::Constants` headers when `visibility["axioms"]` is non-empty) once in
    /// parallel for [`super::driver::deps_snapshot`]: skips `parser` while returning `SetModuleData`, the raw
    /// `visibility` JSON line, `partial_axioms`, and unexposed non-partial definitions for each module in build order.
    #[allow(clippy::type_complexity)]
    pub(crate) fn snapshot_module_data(
        &self,
    ) -> (Vec<SetModuleData>, Vec<String>, Vec<Vec<serde_json::Value>>, Vec<Vec<crate::kernel::worker::WireName>>) {
        self.snapshot_module_data_range(0)
    }

    /// Like [`Self::snapshot_module_data`], reading only modules `start..`.
    #[allow(clippy::type_complexity)]
    pub(crate) fn snapshot_module_data_range(
        &self,
        start: usize,
    ) -> (Vec<SetModuleData>, Vec<String>, Vec<Vec<serde_json::Value>>, Vec<Vec<crate::kernel::worker::WireName>>) {
        #[derive(serde::Deserialize)]
        struct Raw {
            renames: Vec<(serde_json::Value, serde_json::Value)>,
            recursion: serde_json::Value,
            visibility: serde_json::Value,
            #[serde(default)]
            partial_axioms: Vec<serde_json::Value>,
        }
        let rows = super::par::map(&self.modules[start..], |module| {
            let a = module.open();
            let raw: Raw = crate::json::from_slice_deep(a.section(Section::Module).unwrap_or_else(|e| panic!("{}: {e}", a.header.module)))
                .expect("module data");
            let is_module = raw.visibility["module"].as_bool().expect("module visibility flag");
            let unexposed = super::artifacts::artifact_unexposed(&a, &raw.visibility)
                .unwrap_or_else(|e| panic!("{}: {e}", a.header.module));
            let vis_line = raw.visibility.to_string();
            let set_data = SetModuleData { renames: raw.renames, recursion: raw.recursion, visibility: SetVisibility { module: is_module } };
            (set_data, vis_line, raw.partial_axioms, unexposed)
        });
        let mut set_data = Vec::with_capacity(rows.len());
        let mut visibility = Vec::with_capacity(rows.len());
        let mut partial_axioms = Vec::with_capacity(rows.len());
        let mut unexposed_defs = Vec::with_capacity(rows.len());
        for (d, v, p, u) in rows {
            set_data.push(d);
            visibility.push(v);
            partial_axioms.push(p);
            unexposed_defs.push(u);
        }
        (set_data, visibility, partial_axioms, unexposed_defs)
    }

    /// The renaming of stock's auxiliary declarations to the set's modules' own ([`renames`]).
    pub fn renaming(&self, names: &mut crate::name::Names) -> super::equiv::RecordRenaming {
        let pairs: Vec<_> = renames(&self.module_data(), names).into_iter().flatten().collect();
        super::equiv::RecordRenaming::new(names, &pairs)
    }

    /// The parser entries of the set's modules, as the parser export has a module's.
    pub fn parser_modules(&self, names: &mut crate::name::Names) -> Vec<(String, crate::parse::state::Module)> {
        self.parser_modules_from(0, names)
    }

    /// Like [`Self::parser_modules`], reading only modules `start..`.
    pub fn parser_modules_from(&self, start: usize, names: &mut crate::name::Names) -> Vec<(String, crate::parse::state::Module)> {
        #[derive(serde::Deserialize)]
        struct ParserOnly {
            imports: Vec<crate::parse::state::Import>,
            parser: serde_json::Value,
        }
        let slice = &self.modules[start..];
        let mut out = Vec::with_capacity(slice.len());
        for chunk in slice.chunks(256) {
            let parsed = super::par::map(chunk, |module| {
                let a = module.open();
                let data: ParserOnly = crate::json::from_slice_deep(
                    a.section(Section::Module).unwrap_or_else(|e| panic!("{}: {e}", module.header.module)),
                )
                .expect("module parser data");
                (a.header.module.clone(), data.imports, data.parser)
            });
            for (name, imports, parser) in parsed {
                let entries = parser.as_array().expect("parser entries").iter()
                    .map(|entry| crate::parse::state::entry_of(names, entry).expect("parser entry")).collect();
                out.push((name, crate::parse::state::Module { imports, entries }));
            }
        }
        out
    }

    /// Write the dependency set `dir`: the set `base` followed by `modules`, each a module and its artifact in `store`,
    /// with `head` as its `head.jsonl` and the base's builtin parser state, and its layers `layers` ([`Layers`]), as
    /// `leap build` writes its sets; without, a toolchain's set. An artifact is a hard link to its source on the same
    /// filesystem, a copy across filesystems (a set built in a job's scratch over one in the shared data). `store`'s
    /// artifacts were checked against their hashes as they entered it (a build writes each under its content's hash, a
    /// download's are checked as it unpacks them), so the set takes them as they are.
    pub fn write(dir: &Path, base: &DependencySet, store: &Path, modules: &[(String, Hash)], head: &Path, layers: Option<Layers>) -> Result<(), String> {
        Self::write_from_stores(dir, base, &[store], modules, head, layers)
    }

    pub(crate) fn write_from_stores(
        dir: &Path,
        base: &DependencySet,
        stores: &[&Path],
        modules: &[(String, Hash)],
        head: &Path,
        layers: Option<Layers>,
    ) -> Result<(), String> {
        Self::write_from_stores_with_lossy(dir, base, stores, modules, &[], head, layers)
    }

    pub(crate) fn write_from_stores_with_lossy(
        dir: &Path,
        base: &DependencySet,
        stores: &[&Path],
        modules: &[(String, Hash)],
        extra_lossy: &[String],
        head: &Path,
        layers: Option<Layers>,
    ) -> Result<(), String> {
        // Written in a unique sibling staging directory and renamed into place, so a set exists only complete.
        let cleanup = stage_set(dir, head)?;
        let staging = cleanup.path();
        let artifacts = staging.join("artifacts");
        let mut manifest = String::new();
        let mut links: Vec<(PathBuf, Hash)> = Vec::with_capacity(base.modules.len() + modules.len());
        for a in &base.modules {
            links.push((a.path.clone(), a.hash));
            manifest.push_str(&format!("{} {}\n", a.header.module, crate::artifact::hex(&a.hash)));
        }
        for (module, hash) in modules {
            links.push((resolve_artifact_path(stores, hash), *hash));
            manifest.push_str(&format!("{module} {}\n", crate::artifact::hex(hash)));
        }
        // A set names an artifact once: the store's entry of a hash that recurs is its first link.
        let mut seen = rustc_hash::FxHashSet::default();
        links.retain(|(_, hash)| seen.insert(*hash));
        link_artifacts(links.len(), |i| {
            let (from, hash) = &links[i];
            link_artifact(from, &crate::artifact::path(&artifacts, hash))
        })?;

        let parser = staging.join(BUILTIN_PARSER);
        std::fs::copy(base.dir.join(BUILTIN_PARSER), &parser).map_err(|e| format!("{}: {e}", parser.display()))?;
        let write = |name: &str, data: String| {
            let path = staging.join(name);
            std::fs::write(&path, data).map_err(|e| format!("{}: {e}", path.display()))
        };
        if let Some(layers) = layers {
            write(LAYERS, layers.text())?;
        }
        if let Some(lossy_text) = format_lossy_modules(base, extra_lossy) {
            write(LOSSY_MODULES, lossy_text)?;
        }
        let manifest_hash = *blake3::hash(manifest.as_bytes()).as_bytes();
        write("modules.txt", manifest)?;
        // Validate newly added module artifacts and write the set index directly using `base.modules`,
        // avoiding re-reading thousands of already-validated base artifact headers from disk.
        let added = super::par::map(modules, |(module, hash)| {
            let path = crate::artifact::path(&artifacts, hash);
            let (header, directory) = Artifact::header(&path, hash).unwrap_or_else(|e| panic!("{module}: {e}"));
            assert_eq!(header.module, *module, "{}: modules.txt names {module} for artifact {}", staging.display(), crate::artifact::hex(hash));
            SetIndexEntry { hash: *hash, header, directory }
        });
        let stand_in_text = format_stand_in_modules(
            &manifest_hash,
            base.modules
                .iter()
                .map(|m| (m.header.module.as_str(), &m.hash, m.header.origin))
                .chain(added.iter().map(|e| (e.header.module.as_str(), &e.hash, e.header.origin))),
        );
        write(STAND_IN_MODULES, stand_in_text)?;
        if base.modules.len() + added.len() >= 16 {
            let mut entries = Vec::with_capacity(base.modules.len() + added.len());
            for m in &base.modules {
                entries.push(SetIndexEntry { hash: m.hash, header: m.header.clone(), directory: m.directory.clone() });
            }
            entries.extend(added);
            let idx = SetIndex {
                version: SET_INDEX_VERSION,
                toolchain: crate::artifact::toolchain(),
                manifest_hash,
                modules: entries,
            };
            let _ = try_write_set_index(&staging.join(SET_INDEX), &idx);
        }
        publish_complete_dir(staging, dir, Self::is_complete).map_err(|e| format!("{}: {e}", dir.display()))
    }

    /// Make the dependency set `dir` the one [`DependencySet::write`] would write, from the set already there: the
    /// artifacts it has that the new set names stay, those it lacks are linked, then its files are replaced, each written
    /// beside its place and renamed into it, `modules.txt` last, and the artifacts it no longer names go. At each step,
    /// the artifacts its `modules.txt` names are there. A set of another artifact format, or none, is written afresh. It
    /// is `leap build`'s, layered over `base`.
    pub fn update(dir: &Path, base: &DependencySet, stores: &[&Path], modules: &[(String, Hash)], head: &Path) {
        let format = format!("{}\n", crate::artifact::hex(&crate::artifact::toolchain()));
        if !Self::is_complete(dir) {
            if dir.exists() { retire_dir(dir); }
            return Self::write_from_stores(dir, base, stores, modules, head, Some(Layers::over(base)))
                .unwrap_or_else(|e| crate::cli::fail(&e));
        }
        let _update_guard = lock_update(dir, true);
        let artifacts = dir.join("artifacts");
        let total = base.modules.len() + modules.len();
        let mut manifest = String::with_capacity(total * 80);
        for a in &base.modules {
            manifest.push_str(&format!("{} {}\n", a.header.module, crate::artifact::hex(&a.hash)));
        }
        for (module, hash) in modules {
            manifest.push_str(&format!("{module} {}\n", crate::artifact::hex(hash)));
        }
        let layers_text = Layers::over(base).text();
        let toolchain = crate::artifact::toolchain();
        let manifest_hash = *blake3::hash(manifest.as_bytes()).as_bytes();
        let head_bytes = std::fs::read(head).unwrap_or_else(|e| panic!("{}: {e}", head.display()));
        let bp_bytes = std::fs::read(base.dir.join(BUILTIN_PARSER)).expect("the base's builtin parser state");
        let lossy_text = format_lossy_modules(base, &[]);
        // Fast path when manifest, metadata, index header, and artifacts are already up to date:
        // `write`/`update` links artifacts before updating `modules.txt`, so we avoid scanning
        // `artifacts/` and deserializing/re-serializing `set-index.bin` on unchanged builds.
        if std::fs::read(dir.join("modules.txt")).ok().as_deref() == Some(manifest.as_bytes())
            && std::fs::read(dir.join("format")).ok().as_deref() == Some(format.as_bytes())
            && std::fs::read(dir.join(LAYERS)).ok().as_deref() == Some(layers_text.as_bytes())
            && std::fs::read(dir.join("head.jsonl")).ok().as_deref() == Some(head_bytes.as_slice())
            && std::fs::read(dir.join(BUILTIN_PARSER)).ok().as_deref() == Some(bp_bytes.as_slice())
            && std::fs::read(dir.join(LOSSY_MODULES)).ok().as_deref() == lossy_text.as_deref().map(str::as_bytes)
            && stand_in_sidecar_matches(&dir.join(STAND_IN_MODULES), &manifest_hash)
            && (total < 16 || set_index_header_matches(&dir.join(SET_INDEX), &toolchain, &manifest_hash, total))
            && base.modules.first().is_none_or(|m| crate::artifact::path(&artifacts, &m.hash).is_file())
            && base.modules.last().is_none_or(|m| crate::artifact::path(&artifacts, &m.hash).is_file())
            && modules.iter().all(|(_, h)| crate::artifact::path(&artifacts, h).is_file())
        {
            return;
        }
        let present: rustc_hash::FxHashSet<PathBuf> = std::fs::read_dir(&artifacts).unwrap_or_else(|e| panic!("{}: {e}", artifacts.display()))
            .map(|e| e.expect("a set's artifact").path()).collect();
        let (mut named, mut links) = (rustc_hash::FxHashSet::default(), Vec::new());
        for a in &base.modules {
            let to = crate::artifact::path(&artifacts, &a.hash);
            if named.insert(to.clone()) && !present.contains(&to) { links.push((a.path.clone(), to)); }
        }
        for (_, hash) in modules {
            let to = crate::artifact::path(&artifacts, hash);
            if named.insert(to.clone()) && !present.contains(&to) {
                links.push((resolve_artifact_path(stores, hash), to));
            }
        }
        link_artifacts(links.len(), |i| link_artifact(&links[i].0, &links[i].1))
            .unwrap_or_else(|e| crate::cli::fail(&e));
        let replace = |name: &str, bytes: &[u8]| {
            let dest = dir.join(name);
            if std::fs::read(&dest).ok().as_deref() == Some(bytes) {
                return;
            }
            crate::cli::write_output(&dest, bytes);
        };
        let stand_in_text = if total >= 16 {
            // Reuse cached `(header, directory)` metadata from the previous valid `set-index.bin` when enough
            // workspace modules may be reused to amortize deserializing the index; otherwise reading `< 16`
            // `.oleap` headers directly avoids decoding the full base index on small workspace edits.
            let existing: rustc_hash::FxHashMap<Hash, SetIndexEntry> = if modules.len() >= 16 {
                std::fs::read(dir.join("modules.txt"))
                    .ok()
                    .and_then(|prev_manifest| {
                        let prev_count = prev_manifest.split(|&b| b == b'\n').filter(|l| !l.is_empty()).count();
                        let prev_hash = *blake3::hash(&prev_manifest).as_bytes();
                        try_read_set_index(&dir.join(SET_INDEX), &toolchain, &prev_hash, prev_count)
                    })
                    .map(|idx| idx.modules.into_iter().map(|e| (e.hash, e)).collect())
                    .unwrap_or_default()
            } else {
                rustc_hash::FxHashMap::default()
            };
            let extra = super::par::map(modules, |(module, hash)| {
                if let Some(cached) = existing.get(hash)
                    && cached.header.module == *module
                {
                    return cached.clone();
                }
                let path = crate::artifact::path(&artifacts, hash);
                let (header, directory) = Artifact::header(&path, hash).unwrap_or_else(|e| panic!("{module}: {e}"));
                assert_eq!(header.module, *module, "{}: modules.txt names {module} for artifact {}", dir.display(), crate::artifact::hex(hash));
                SetIndexEntry { hash: *hash, header, directory }
            });
            let text = format_stand_in_modules(
                &manifest_hash,
                base.modules
                    .iter()
                    .map(|m| (m.header.module.as_str(), &m.hash, m.header.origin))
                    .chain(extra.iter().map(|e| (e.header.module.as_str(), &e.hash, e.header.origin))),
            );
            let mut entries = Vec::with_capacity(total);
            for m in &base.modules {
                entries.push(SetIndexEntry { hash: m.hash, header: m.header.clone(), directory: m.directory.clone() });
            }
            entries.extend(extra);
            let idx = SetIndex {
                version: SET_INDEX_VERSION,
                toolchain,
                manifest_hash,
                modules: entries,
            };
            let _ = try_write_set_index(&dir.join(SET_INDEX), &idx);
            text
        } else {
            let origins: Vec<crate::artifact::Origin> = modules
                .iter()
                .map(|(module, hash)| {
                    let path = crate::artifact::path(&artifacts, hash);
                    Artifact::read_origin(&path).unwrap_or_else(|e| panic!("{module}: {e}"))
                })
                .collect();
            format_stand_in_modules(
                &manifest_hash,
                base.modules
                    .iter()
                    .map(|m| (m.header.module.as_str(), &m.hash, m.header.origin))
                    .chain(modules.iter().zip(origins).map(|((m, h), o)| (m.as_str(), h, o))),
            )
        };
        replace("head.jsonl", &head_bytes);
        replace(BUILTIN_PARSER, &bp_bytes);
        replace("format", format.as_bytes());
        replace(LAYERS, layers_text.as_bytes());
        if let Some(lossy_text) = &lossy_text {
            replace(LOSSY_MODULES, lossy_text.as_bytes());
        } else {
            match std::fs::remove_file(dir.join(LOSSY_MODULES)) {
                Ok(()) => {}
                Err(e) if e.kind() == std::io::ErrorKind::NotFound => {}
                Err(e) => crate::cli::fail(&format!("{}: {e}", dir.join(LOSSY_MODULES).display())),
            }
        }
        replace(STAND_IN_MODULES, stand_in_text.as_bytes());
        replace("modules.txt", manifest.as_bytes());
        // Only prune replaced artifacts when no active reader holds `.readers.lock` (non-blocking try_lock avoids
        // deadlock and preserves zero-cost hard-linked artifacts for concurrent LSP workers / CLI readers).
        let unpruned = dir.join(UNPRUNED_MARKER);
        if let Some(_readers_ex) = lock_set_file(dir, READERS_LOCK, true, true) {
            let stale: Vec<&PathBuf> = present.iter().filter(|p| !named.contains(*p)).collect();
            for result in super::par::map(&stale, |p| match std::fs::remove_file(p) {
                Ok(()) => Ok(()),
                Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(()),
                Err(e) => Err(format!("{}: {e}", p.display())),
            }) {
                result.unwrap_or_else(|e| crate::cli::fail(&e));
            }
            let _ = std::fs::remove_file(&unpruned);
        } else {
            let _ = std::fs::write(&unpruned, b"");
        }
    }

    /// Carry forward earlier workspace modules over the same base set whose direct imports all kept their
    /// earlier hashes (so by induction in topological import order every transitive import stayed unchanged).
    /// Shared by [`Self::try_update_incremental`] and [`crate::cli::Workspace::with_earlier`].
    pub(crate) fn carry_forward_workspace_modules<'a>(
        base_names: impl IntoIterator<Item = &'a str>,
        base_key: Hash,
        earlier_ws: &[(&'a Header, Hash)],
        built: Vec<(String, Hash)>,
    ) -> Vec<(String, Hash)> {
        let mut seen: rustc_hash::FxHashSet<String> = base_names.into_iter().map(str::to_owned).collect();
        let mut same_as_earlier = seen.clone();
        for (name, _) in &built {
            seen.insert(name.clone());
        }
        let earlier_ws_hashes: rustc_hash::FxHashMap<&str, Hash> =
            earlier_ws.iter().map(|(h, hash)| (h.module.as_str(), *hash)).collect();
        for (name, hash) in &built {
            if earlier_ws_hashes.get(name.as_str()) == Some(hash) {
                same_as_earlier.insert(name.clone());
            }
        }
        let mut made = built;
        // In the earlier set's build order, an import order: a module's imports are decided before it.
        for &(header, hash) in earlier_ws {
            if header.base != base_key || seen.contains(&header.module) {
                continue;
            }
            if !header.direct.iter().all(|i| same_as_earlier.contains(&i.module)) {
                continue;
            }
            seen.insert(header.module.clone());
            same_as_earlier.insert(header.module.clone());
            made.push((header.module.clone(), hash));
        }
        made
    }

    /// Incremental fast path for [`Self::update`] + carry-forward when `dir` is already complete over the
    /// exact same `base_dir` prefix (`modules.txt` starts with `base_dir/modules.txt`).
    ///
    /// Avoids loading `base_dir/set-index.bin`, avoids decoding `dir/set-index.bin` twice, moves unchanged
    /// base/workspace index entries without cloning, and skips scanning `artifacts/` when no prior update
    /// deferred pruning (`.unpruned`) — note that any pre-existing stale artifact left without a `.unpruned`
    /// marker by an older binary stays until a full [`Self::update`] or contended sweep runs. Returns `false`
    /// if any precondition is not met so the caller falls back to loading `base_dir` and calling [`Self::update`].
    pub fn try_update_incremental(
        dir: &Path,
        base_dir: &Path,
        stores: &[&Path],
        built_raw: &[(String, Hash)],
        head: &Path,
    ) -> bool {
        if dir == base_dir || !Self::is_complete(dir) || !Self::is_complete(base_dir) {
            return false;
        }
        // Read `base_dir`'s metadata under its shared update lock (matching `DependencySet::load`) before
        // taking `dir`'s exclusive update lock so no two set locks are ever held simultaneously.
        let (base_manifest, bp_bytes, base_layers, base_lossy_raw) = {
            let _base_guard = lock_update(base_dir, false);
            let Ok(base_manifest) = std::fs::read_to_string(base_dir.join("modules.txt")) else {
                return false;
            };
            let Ok(bp_bytes) = std::fs::read(base_dir.join(BUILTIN_PARSER)) else {
                return false;
            };
            let base_layers = Layers::read(base_dir);
            let base_lossy_raw = std::fs::read_to_string(base_dir.join(LOSSY_MODULES)).ok();
            (base_manifest, bp_bytes, base_layers, base_lossy_raw)
        };
        let _update_guard = lock_update(dir, true);
        let Ok(prev_manifest) = std::fs::read_to_string(dir.join("modules.txt")) else {
            return false;
        };
        if !base_manifest.is_empty() && !base_manifest.ends_with('\n') {
            return false;
        }
        if !prev_manifest.starts_with(&base_manifest) {
            return false;
        }
        let Ok(head_bytes) = std::fs::read(head) else { return false };

        let mut base_names = rustc_hash::FxHashSet::default();
        let mut base_first_hex: Option<&str> = None;
        let mut base_last_hex: Option<&str> = None;
        let mut base_len = 0usize;
        for line in base_manifest.lines() {
            if line.is_empty() {
                continue;
            }
            let Some((name, hex_hash)) = line.split_once(' ') else { return false };
            if hex_hash.len() != 64 {
                return false;
            }
            if base_first_hex.is_none() {
                base_first_hex = Some(hex_hash);
            }
            base_last_hex = Some(hex_hash);
            base_names.insert(name);
            base_len += 1;
        }
        let base_first_hash = match base_first_hex {
            Some(h) => {
                let Ok(hash) = crate::artifact::of_hex(h) else { return false };
                Some(hash)
            }
            None => None,
        };
        let base_last_hash = match base_last_hex {
            Some(h) => {
                let Ok(hash) = crate::artifact::of_hex(h) else { return false };
                Some(hash)
            }
            None => None,
        };
        let base_toolchain = base_layers.map_or(base_len, |l| l.toolchain);
        if base_toolchain > base_len {
            return false;
        }
        let layers_text = Layers { toolchain: base_toolchain, base: base_len }.text();
        let format = format!("{}\n", crate::artifact::hex(&crate::artifact::toolchain()));
        let toolchain = crate::artifact::toolchain();
        let lossy_text: Option<String> = base_lossy_raw.as_deref().and_then(|raw| {
            let mut lossy: Vec<&str> = raw
                .lines()
                .filter(|l| !l.is_empty() && base_names.contains(l))
                .collect();
            if lossy.is_empty() {
                return None;
            }
            lossy.sort_unstable();
            lossy.dedup();
            Some(lossy.join("\n") + "\n")
        });

        let built: Vec<(String, Hash)> = built_raw
            .iter()
            .filter(|(m, _)| !base_names.contains(m.as_str()))
            .cloned()
            .collect();
        let artifacts = dir.join("artifacts");
        let prev_ws_tail = &prev_manifest[base_manifest.len()..];
        let prev_ws_count = prev_ws_tail.lines().filter(|l| !l.is_empty()).count();
        let prev_total = base_len + prev_ws_count;

        // Zero-decode fast path when `built` already covers the entire previous workspace tail identically
        // (e.g. an unchanged full-workspace build) and all metadata/artifacts are up to date.
        if built.len() == prev_ws_count {
            let mut candidate = String::with_capacity(base_manifest.len() + built.len() * 80);
            candidate.push_str(&base_manifest);
            for (module, hash) in &built {
                candidate.push_str(module);
                candidate.push(' ');
                candidate.push_str(&crate::artifact::hex(hash));
                candidate.push('\n');
            }
            if candidate == prev_manifest {
                let manifest_hash = *blake3::hash(candidate.as_bytes()).as_bytes();
                if std::fs::read(dir.join("format")).ok().as_deref() == Some(format.as_bytes())
                    && std::fs::read(dir.join(LAYERS)).ok().as_deref() == Some(layers_text.as_bytes())
                    && std::fs::read(dir.join("head.jsonl")).ok().as_deref() == Some(head_bytes.as_slice())
                    && std::fs::read(dir.join(BUILTIN_PARSER)).ok().as_deref() == Some(bp_bytes.as_slice())
                    && std::fs::read(dir.join(LOSSY_MODULES)).ok().as_deref() == lossy_text.as_deref().map(str::as_bytes)
                    && stand_in_sidecar_matches(&dir.join(STAND_IN_MODULES), &manifest_hash)
                    && (prev_total < 16 || set_index_header_matches(&dir.join(SET_INDEX), &toolchain, &manifest_hash, prev_total))
                    && base_first_hash.is_none_or(|h| crate::artifact::path(&artifacts, &h).is_file())
                    && base_last_hash.is_none_or(|h| crate::artifact::path(&artifacts, &h).is_file())
                    && built.iter().all(|(_, h)| crate::artifact::path(&artifacts, h).is_file())
                {
                    return true;
                }
            }
        }

        if prev_total < 16 {
            return false;
        }
        let prev_hash = *blake3::hash(prev_manifest.as_bytes()).as_bytes();
        let Some(mut prev_idx) = try_read_set_index(&dir.join(SET_INDEX), &toolchain, &prev_hash, prev_total) else {
            return false;
        };
        if prev_idx.modules.len() != prev_total || prev_idx.modules.len() < base_len {
            return false;
        }
        if base_first_hash.is_some_and(|h| !crate::artifact::path(&artifacts, &h).is_file())
            || base_last_hash.is_some_and(|h| !crate::artifact::path(&artifacts, &h).is_file())
        {
            return false;
        }

        let base_key = Self::key_of(prev_idx.modules[..base_toolchain].iter().map(|m| &m.hash));
        let earlier_ws: Vec<(&Header, Hash)> = prev_idx.modules[base_len..]
            .iter()
            .map(|m| (&m.header, m.hash))
            .collect();
        let made = Self::carry_forward_workspace_modules(
            prev_idx.modules[..base_len].iter().map(|m| m.header.module.as_str()),
            base_key,
            &earlier_ws,
            built,
        );

        let total = base_len + made.len();
        let mut manifest = String::with_capacity(base_manifest.len() + made.len() * 80);
        manifest.push_str(&base_manifest);
        for (module, hash) in &made {
            manifest.push_str(module);
            manifest.push(' ');
            manifest.push_str(&crate::artifact::hex(hash));
            manifest.push('\n');
        }
        let manifest_hash = *blake3::hash(manifest.as_bytes()).as_bytes();
        if manifest == prev_manifest
            && std::fs::read(dir.join("format")).ok().as_deref() == Some(format.as_bytes())
            && std::fs::read(dir.join(LAYERS)).ok().as_deref() == Some(layers_text.as_bytes())
            && std::fs::read(dir.join("head.jsonl")).ok().as_deref() == Some(head_bytes.as_slice())
            && std::fs::read(dir.join(BUILTIN_PARSER)).ok().as_deref() == Some(bp_bytes.as_slice())
            && std::fs::read(dir.join(LOSSY_MODULES)).ok().as_deref() == lossy_text.as_deref().map(str::as_bytes)
            && stand_in_sidecar_matches(&dir.join(STAND_IN_MODULES), &manifest_hash)
            && set_index_header_matches(&dir.join(SET_INDEX), &toolchain, &manifest_hash, total)
            && made.iter().all(|(_, h)| crate::artifact::path(&artifacts, h).is_file())
        {
            return true;
        }

        let earlier_hashes: rustc_hash::FxHashSet<Hash> = prev_idx.modules.iter().map(|m| m.hash).collect();
        let mut seen_link: rustc_hash::FxHashSet<Hash> = Default::default();
        let mut links: Vec<(PathBuf, PathBuf)> = Vec::new();
        for (_, hash) in &made {
            if !seen_link.insert(*hash) {
                continue;
            }
            let to = crate::artifact::path(&artifacts, hash);
            if !earlier_hashes.contains(hash) || !to.is_file() {
                links.push((resolve_artifact_path(stores, hash), to));
            }
        }
        link_artifacts(links.len(), |i| link_artifact(&links[i].0, &links[i].1))
            .unwrap_or_else(|e| crate::cli::fail(&e));

        let ws_prev = prev_idx.modules.split_off(base_len);
        let mut entries = prev_idx.modules;
        let existing: rustc_hash::FxHashMap<Hash, SetIndexEntry> =
            ws_prev.into_iter().map(|e| (e.hash, e)).collect();
        let extra = super::par::map(&made, |(module, hash)| {
            if let Some(cached) = existing.get(hash)
                && cached.header.module == *module
            {
                return cached.clone();
            }
            let path = crate::artifact::path(&artifacts, hash);
            let (header, directory) = Artifact::header(&path, hash).unwrap_or_else(|e| panic!("{module}: {e}"));
            assert_eq!(header.module, *module, "{}: modules.txt names {module} for artifact {}", dir.display(), crate::artifact::hex(hash));
            SetIndexEntry { hash: *hash, header, directory }
        });
        let stand_in_text = format_stand_in_modules(
            &manifest_hash,
            entries
                .iter()
                .map(|m| (m.header.module.as_str(), &m.hash, m.header.origin))
                .chain(extra.iter().map(|e| (e.header.module.as_str(), &e.hash, e.header.origin))),
        );
        entries.extend(extra);
        let new_hashes: rustc_hash::FxHashSet<Hash> = entries.iter().map(|m| m.hash).collect();
        if total >= 16 {
            let idx = SetIndex {
                version: SET_INDEX_VERSION,
                toolchain,
                manifest_hash,
                modules: entries,
            };
            let _ = try_write_set_index(&dir.join(SET_INDEX), &idx);
        }

        let replace = |name: &str, bytes: &[u8]| {
            let dest = dir.join(name);
            if std::fs::read(&dest).ok().as_deref() == Some(bytes) {
                return;
            }
            crate::cli::write_output(&dest, bytes);
        };
        replace("head.jsonl", &head_bytes);
        replace(BUILTIN_PARSER, &bp_bytes);
        replace("format", format.as_bytes());
        replace(LAYERS, layers_text.as_bytes());
        if let Some(lossy_text) = &lossy_text {
            replace(LOSSY_MODULES, lossy_text.as_bytes());
        } else {
            match std::fs::remove_file(dir.join(LOSSY_MODULES)) {
                Ok(()) => {}
                Err(e) if e.kind() == std::io::ErrorKind::NotFound => {}
                Err(e) => crate::cli::fail(&format!("{}: {e}", dir.join(LOSSY_MODULES).display())),
            }
        }
        replace(STAND_IN_MODULES, stand_in_text.as_bytes());
        replace("modules.txt", manifest.as_bytes());

        let unpruned = dir.join(UNPRUNED_MARKER);
        if let Some(_readers_ex) = lock_set_file(dir, READERS_LOCK, true, true) {
            if unpruned.exists() {
                let named: rustc_hash::FxHashSet<PathBuf> =
                    new_hashes.iter().map(|h| crate::artifact::path(&artifacts, h)).collect();
                let stale: Vec<PathBuf> = std::fs::read_dir(&artifacts)
                    .unwrap_or_else(|e| panic!("{}: {e}", artifacts.display()))
                    .map(|e| e.expect("a set's artifact").path())
                    .filter(|p| !named.contains(p))
                    .collect();
                for result in super::par::map(&stale, |p| match std::fs::remove_file(p) {
                    Ok(()) => Ok(()),
                    Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(()),
                    Err(e) => Err(format!("{}: {e}", p.display())),
                }) {
                    result.unwrap_or_else(|e| crate::cli::fail(&e));
                }
                let _ = std::fs::remove_file(&unpruned);
            } else {
                let stale: Vec<PathBuf> = earlier_hashes
                    .iter()
                    .filter(|h| !new_hashes.contains(*h))
                    .map(|h| crate::artifact::path(&artifacts, h))
                    .collect();
                for result in super::par::map(&stale, |p| match std::fs::remove_file(p) {
                    Ok(()) => Ok(()),
                    Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(()),
                    Err(e) => Err(format!("{}: {e}", p.display())),
                }) {
                    result.unwrap_or_else(|e| crate::cli::fail(&e));
                }
            }
        } else {
            let _ = std::fs::write(&unpruned, b"");
        }
        true
    }
}

/// Locate `hash` across candidate artifact `stores` in priority order (falling back to the last store if absent so
/// callers produce the standard error path).
fn resolve_artifact_path(stores: &[&Path], hash: &Hash) -> PathBuf {
    for store in stores {
        let p = crate::artifact::path(store, hash);
        if p.exists() {
            return p;
        }
    }
    crate::artifact::path(stores[0], hash)
}

/// Stop placing artifacts on the first failure. Join all the writers before removing the staging directory.
fn link_artifacts(count: usize, place: impl Fn(usize) -> Result<(), String> + Sync) -> Result<(), String> {
    let failure = std::sync::OnceLock::new();
    super::par::all_indexed(count, |i| match place(i) {
        Ok(()) => true,
        Err(e) => {
            let _ = failure.set(e);
            false
        }
    });
    failure.into_inner().map_or(Ok(()), Err)
}

/// The artifact `from` at `to` in a set's store: a hard link on the same filesystem, a copy across filesystems (a set
/// built in a job's scratch over one in the shared data) or where the link is refused (`fs.protected_hardlinks`, when
/// another user owns `from`: a toolchain a verifier's image installs as root).
fn link_artifact(from: &Path, to: &Path) -> Result<(), String> {
    match std::fs::hard_link(from, to) {
        Ok(()) => Ok(()),
        Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists && to.is_file() => Ok(()),
        Err(e) if matches!(e.kind(), std::io::ErrorKind::CrossesDevices | std::io::ErrorKind::PermissionDenied) => {
            // An update trusts existing artifact names. Never leave a short copy under the final hash.
            crate::cli::copy_atomic(from, to)
        }
        Err(e) => Err(e),
    }.map_err(|e| format!("place {} at {}: {e}", from.display(), to.display()))
}

/// Check that `bv_decide` can find `bin/cadical` beside the runtime's `IO.appPath` (`bin/lean`).
/// `bench/cadical.sh` supplies the solver and `bench/leapmeta-key.py dir` keys the set by that script.
pub fn toolchain_programs(dir: &Path) -> Result<(), String> {
    if dir.join("bin/cadical").is_file() { return Ok(()); }
    Err(format!("{}: incomplete toolchain set (missing bin/cadical). Run `leap update --force` to reinstall leap. \
        If you set LEAP_TOOLCHAIN, point it at a complete toolchain set.", dir.display()))
}

/// The Lean core a toolchain set holds, by its contents: the SHA-256 (hex) of its manifest's lines outside LeapMeta,
/// each with its newline (what `grep -v '^LeapMeta' SET/modules.txt | sha256sum` prints). A project's dependency set
/// records this hash in `core-id` for [`for_core`] to check.
pub fn core_id(set: &Path) -> String {
    use sha2::Digest;
    let manifest = std::fs::read_to_string(set.join("modules.txt")).unwrap_or_else(|e| panic!("{}: {e}", set.join("modules.txt").display()));
    let mut h = sha2::Sha256::new();
    for line in manifest.lines().filter(|l| !l.starts_with("LeapMeta")) {
        h.update(line.as_bytes());
        h.update(b"\n");
    }
    h.finalize().iter().map(|b| format!("{b:02x}")).collect()
}

/// The dependency set a build over DEPS reads when it runs on the toolchain set `toolchain`: DEPS itself when DEPS
/// records no Lean core (`core-id`: a set not built over a toolchain set) or `toolchain`'s ([`core_id`]); otherwise the
/// same project's set over `toolchain`'s core kept beside DEPS in `by-core/CORE/NAME`. Without a matching set the
/// build stops here because it cannot load artifacts that import a different Lean core.
pub fn for_core(deps: &Path, toolchain: &Path) -> PathBuf {
    let Ok(recorded) = std::fs::read_to_string(deps.join("core-id")) else { return deps.to_path_buf() };
    let core = core_id(toolchain);
    if recorded.trim() == core { return deps.to_path_buf(); }
    let name = deps.file_name().unwrap_or_else(|| panic!("{}: a dependency set's directory", deps.display()));
    let kept = deps.parent().map(|d| d.join("by-core").join(&core).join(name));
    match kept {
        Some(kept) if DependencySet::is_complete(&kept) => kept,
        _ => {
            eprintln!("{}: built over Lean core {}, but this build's toolchain set {} holds Lean core {}, and no set of \
                {} over that core is kept beside it (by-core/{core}/{}): merge main, whose toolchain set the published \
                sets are built over", deps.display(), recorded.trim(), toolchain.display(), core,
                name.to_string_lossy(), name.to_string_lossy());
            std::process::exit(2)
        }
    }
}

/// `deps-set OUT BASE SET` writes BASE's modules and `head.jsonl` to SET, followed by the modules in OUT in build
/// order. Every module must have an artifact. The error names any blocked modules.
pub fn from_build(out: &Path, base: &Path, set: &Path) {
    let base = DependencySet::load(base);
    let rows = std::fs::read_to_string(out.join("status.jsonl")).unwrap_or_else(|e| panic!("{}: {e}", out.join("status.jsonl").display()));
    let mut modules = Vec::new();
    let mut lossy = Vec::new();
    let mut missing = Vec::new();
    for line in rows.lines() {
        let row: serde_json::Value = serde_json::from_str(line).expect("a status row");
        let module = row["module"].as_str().expect("a status row's module").to_string();
        if row["standIn"] == true {
            lossy.push(module.clone());
        }
        match row["artifact"].as_str() {
            Some(hash) => modules.push((module, crate::artifact::of_hex(hash).unwrap_or_else(|e| panic!("{e}")))),
            None => missing.push(module),
        }
    }
    assert!(missing.is_empty(), "{} has no artifact for {} module(s): {}", out.display(), missing.len(), missing.join(", "));
    let out_store = out.join("artifacts");
    let user_store = super::user_cache::UserCache::open().store().to_path_buf();
    // A set published for others holds its artifacts whole.
    for (_, hash) in &modules {
        super::partial::whole_or_exit(&resolve_artifact_path(&[out_store.as_path(), user_store.as_path()], hash), hash);
    }
    DependencySet::write_from_stores_with_lossy(set, &base, &[out_store.as_path(), user_store.as_path()], &modules, &lossy, &base.dir.join("head.jsonl"), None)
        .unwrap_or_else(|e| crate::cli::fail(&e));
}

fn parse_lossy_modules(raw: Option<&str>, modules: &[Module]) -> Vec<String> {
    let Some(text) = raw else { return Vec::new() };
    let present: rustc_hash::FxHashSet<&str> = modules.iter().map(|m| m.header.module.as_str()).collect();
    let mut out: Vec<String> = text.lines()
        .filter(|l| !l.is_empty() && present.contains(l))
        .map(str::to_owned)
        .collect();
    out.sort();
    out.dedup();
    out
}

fn format_lossy_modules(base: &DependencySet, extra_lossy: &[String]) -> Option<String> {
    let mut lossy = base.lossy_modules().to_vec();
    lossy.extend(extra_lossy.iter().cloned());
    if lossy.is_empty() {
        return None;
    }
    lossy.sort();
    lossy.dedup();
    Some(lossy.join("\n") + "\n")
}

/// Start a dependency set beside its destination. Keep the staging guard until publication.
fn stage_set(set: &Path, head: &Path) -> Result<crate::cli::TempPath, String> {
    let staging = crate::cli::TempPath::new(sibling_temp(set, "tmp"));
    let artifacts = staging.path().join("artifacts");
    std::fs::create_dir_all(&artifacts).map_err(|e| format!("{}: {e}", artifacts.display()))?;
    let to = staging.path().join("head.jsonl");
    std::fs::copy(head, &to).map_err(|e| format!("copy {} to {}: {e}", head.display(), to.display()))?;
    let format = staging.path().join("format");
    std::fs::write(&format, format!("{}\n", crate::artifact::hex(&crate::artifact::toolchain())))
        .map_err(|e| format!("{}: {e}", format.display()))?;
    Ok(staging)
}

/// `deps-empty HEAD PARSE SET`: the empty dependency set SET, of a build whose modules import nothing outside it (Lean
/// core's first), with HEAD as its `head.jsonl` and the builtin state of the parser export PARSE.
pub fn empty(head: &Path, parse: &Path, set: &Path) {
    let export = std::fs::read_to_string(parse).unwrap_or_else(|e| crate::cli::fail(&format!("{}: {e}", parse.display())));
    let builtin = export.lines().next().filter(|l| l.starts_with(r#"{"builtin":"#))
        .unwrap_or_else(|| crate::cli::fail(&format!("{}: no builtin state", parse.display())));
    let staging = stage_set(set, head).unwrap_or_else(|e| crate::cli::fail(&e));
    crate::cli::write_output(&staging.path().join("modules.txt"), "");
    crate::cli::write_output(&staging.path().join(BUILTIN_PARSER), format!("{builtin}\n"));
    let empty_hash = *blake3::hash(b"").as_bytes();
    crate::cli::write_output(&staging.path().join(STAND_IN_MODULES), format!("{}\n", crate::artifact::hex(&empty_hash)));
    publish_complete_dir(staging.path(), set, DependencySet::is_complete)
        .unwrap_or_else(|e| crate::cli::fail(&format!("{}: {e}", set.display())));
}

/// Per-module metadata recorded for a cached workspace-prefix dependency set (`ws-sets/`).
#[derive(Clone, Debug, serde::Serialize, serde::Deserialize)]
pub(crate) struct WsSetModule {
    pub(crate) name: String,
    pub(crate) artifact: Hash,
    pub(crate) is_stand_in: bool,
    pub(crate) self_digests: Option<super::interface::SelfDigests>,
}

/// Sidecar metadata (`ws-meta.bin`) describing the workspace modules baked into a cached `ws-set` over `base_key`.
#[derive(Clone, Debug, serde::Serialize, serde::Deserialize)]
pub(crate) struct WsSetMeta {
    pub(crate) base_key: Hash,
    pub(crate) workspace: Hash,
    pub(crate) modules: Vec<WsSetModule>,
}

const WS_SET_META_FILE: &str = "ws-meta.bin";
const WS_SET_META_MAGIC: &[u8; 8] = b"LWSM0002";

impl WsSetMeta {
    pub(crate) fn read_raw(dir: &Path) -> Option<Vec<u8>> {
        std::fs::read(dir.join(WS_SET_META_FILE)).ok()
    }

    pub(crate) fn decode_raw(bytes: &[u8]) -> Option<Self> {
        let body = bytes.strip_prefix(WS_SET_META_MAGIC)?;
        bincode::deserialize(body).ok()
    }

    pub(crate) fn read(dir: &Path) -> Option<Self> {
        let bytes = Self::read_raw(dir)?;
        Self::decode_raw(&bytes)
    }

    pub(crate) fn write_atomic(dir: &Path, meta: &Self) -> std::io::Result<()> {
        let body = bincode::serialize(meta)
            .map_err(|e| std::io::Error::new(std::io::ErrorKind::InvalidData, e))?;
        let mut bytes = Vec::with_capacity(WS_SET_META_MAGIC.len() + body.len());
        bytes.extend_from_slice(WS_SET_META_MAGIC);
        bytes.extend_from_slice(&body);
        crate::cli::write_atomic(&dir.join(WS_SET_META_FILE), &bytes)
    }
}

const SET_DATA_BIN_MAGIC: &[u8; 8] = b"LSDT0002";

/// The part of a set module's data ([`ModuleData`]) a build reads at startup: its auxiliary renaming, its recursion
/// metadata and whether it is a module of the module system. The rest of its JSON is skipped, not built.
#[derive(serde::Serialize, serde::Deserialize)]
pub(crate) struct SetModuleData {
    pub(crate) renames: Vec<(serde_json::Value, serde_json::Value)>,
    pub(crate) recursion: serde_json::Value,
    visibility: SetVisibility,
}

#[derive(serde::Serialize, serde::Deserialize)]
struct SetVisibility {
    module: bool,
}

impl SetModuleData {
    pub(crate) fn is_module(&self) -> bool {
        self.visibility.module
    }
}

/// Binary dependency-snapshot module-data file (`set-data.bin`, `LSDT0002`): holds per-module `is_module`
/// flags, sparse binary auxiliary renames, and a packed binary `RecEqnInfo` clique blob with a sorted
/// `(name_hash, clique_offset)` index for O(log N) lazy lookup without JSON parsing at startup.
pub(crate) struct SetDataBin {
    is_module: Vec<bool>,
    /// Sparse `(mod_idx, n_pairs, encoded_pairs_bytes)` for modules with non-empty auxiliary renames.
    renames: Vec<(u32, u32, Vec<u8>)>,
    raw: std::sync::Arc<[u8]>,
    blob_start: usize,
    blob_end: usize,
    index_start: usize,
    index_count: usize,
}

impl SetDataBin {
    fn build(
        is_module: Vec<bool>,
        renames: Vec<(u32, u32, Vec<u8>)>,
        blob: &[u8],
        mut index: Vec<(u64, u32)>,
    ) -> Self {
        index.sort_unstable();
        let renames_bytes: usize = renames.iter().map(|(_, _, b)| 8 + b.len()).sum();
        let mut out = Vec::with_capacity(
            8 + 4 + is_module.len() + 4 + renames_bytes + 4 + blob.len() + 4 + index.len() * 12,
        );
        out.extend_from_slice(SET_DATA_BIN_MAGIC);
        out.extend_from_slice(&(is_module.len() as u32).to_le_bytes());
        for &m in &is_module {
            out.push(u8::from(m));
        }
        out.extend_from_slice(&(renames.len() as u32).to_le_bytes());
        for (idx, n_pairs, payload) in &renames {
            out.extend_from_slice(&idx.to_le_bytes());
            out.extend_from_slice(&n_pairs.to_le_bytes());
            out.extend_from_slice(payload);
        }
        out.extend_from_slice(&(blob.len() as u32).to_le_bytes());
        let blob_start = out.len();
        out.extend_from_slice(blob);
        let blob_end = out.len();
        out.extend_from_slice(&(index.len() as u32).to_le_bytes());
        let index_start = out.len();
        for &(h, off) in &index {
            out.extend_from_slice(&h.to_le_bytes());
            out.extend_from_slice(&off.to_le_bytes());
        }
        Self {
            is_module,
            renames,
            raw: std::sync::Arc::from(out),
            blob_start,
            blob_end,
            index_start,
            index_count: index.len(),
        }
    }

    /// Encode a slice of [`SetModuleData`] into the `LSDT0002` binary format.
    pub(crate) fn from_slice(data: &[SetModuleData]) -> Self {
        let mut is_module = Vec::with_capacity(data.len());
        let mut renames = Vec::new();
        let mut blob = Vec::new();
        let mut index = Vec::new();
        for (i, d) in data.iter().enumerate() {
            is_module.push(d.visibility.module);
            if !d.renames.is_empty() {
                let mut buf = Vec::new();
                for (stock, ours) in &d.renames {
                    crate::elab::predef::fun_ind::encode_json_name(stock, &mut buf);
                    crate::elab::predef::fun_ind::encode_json_name(ours, &mut buf);
                }
                renames.push((i as u32, d.renames.len() as u32, buf));
            }
            crate::elab::predef::fun_ind::encode_cliques_json_into(&d.recursion, &mut blob, &mut index);
        }
        Self::build(is_module, renames, &blob, index)
    }

    /// Extend a loaded base snapshot's [`SetDataBin`] with `suffix` modules, producing byte-for-byte
    /// identical output to [`Self::from_slice`] over the concatenated slice without re-parsing base cliques.
    pub(crate) fn extend(self, suffix: &[SetModuleData]) -> Self {
        let base_count = self.is_module.len();
        let mut is_module = self.is_module;
        is_module.reserve(suffix.len());
        let mut renames = self.renames;
        let base_blob = &self.raw[self.blob_start..self.blob_end];
        let mut blob = Vec::with_capacity(base_blob.len());
        blob.extend_from_slice(base_blob);
        let mut index = Vec::with_capacity(self.index_count);
        for i in 0..self.index_count {
            let p = self.index_start + i * 12;
            let h = u64::from_le_bytes(self.raw[p..p + 8].try_into().unwrap());
            let off = u32::from_le_bytes(self.raw[p + 8..p + 12].try_into().unwrap());
            index.push((h, off));
        }
        for (k, d) in suffix.iter().enumerate() {
            is_module.push(d.visibility.module);
            if !d.renames.is_empty() {
                let mut buf = Vec::new();
                for (stock, ours) in &d.renames {
                    crate::elab::predef::fun_ind::encode_json_name(stock, &mut buf);
                    crate::elab::predef::fun_ind::encode_json_name(ours, &mut buf);
                }
                renames.push(((base_count + k) as u32, d.renames.len() as u32, buf));
            }
            crate::elab::predef::fun_ind::encode_cliques_json_into(&d.recursion, &mut blob, &mut index);
        }
        Self::build(is_module, renames, &blob, index)
    }

    /// The encoded `LSDT0002` bytes of this snapshot module data.
    pub(crate) fn as_bytes(&self) -> &[u8] {
        &self.raw
    }

    /// Decode and validate a `LSDT0002` binary buffer without decoding individual recursion cliques.
    pub(crate) fn decode(bytes: Vec<u8>) -> Option<Self> {
        let total = bytes.len();
        let mut cur: &[u8] = bytes.strip_prefix(SET_DATA_BIN_MAGIC)?;
        fn take<'a>(cur: &mut &'a [u8], n: usize) -> Option<&'a [u8]> {
            let (head, tail) = cur.split_at_checked(n)?;
            *cur = tail;
            Some(head)
        }
        fn read_u32(cur: &mut &[u8]) -> Option<u32> {
            Some(u32::from_le_bytes(take(cur, 4)?.try_into().ok()?))
        }
        let count = read_u32(&mut cur)? as usize;
        let flags = take(&mut cur, count)?;
        let mut is_module = Vec::with_capacity(count);
        for &b in flags {
            match b {
                0 => is_module.push(false),
                1 => is_module.push(true),
                _ => return None,
            }
        }
        let n_renames = read_u32(&mut cur)? as usize;
        if n_renames > cur.len() / 8 {
            return None;
        }
        let mut renames = Vec::with_capacity(n_renames);
        for _ in 0..n_renames {
            let mod_idx = read_u32(&mut cur)?;
            if (mod_idx as usize) >= count {
                return None;
            }
            let n_pairs = read_u32(&mut cur)?;
            if (n_pairs as usize) > cur.len() / 8 {
                return None;
            }
            let start = cur;
            for _ in 0..n_pairs {
                crate::elab::predef::fun_ind::validate_encoded_name(&mut cur)?;
                crate::elab::predef::fun_ind::validate_encoded_name(&mut cur)?;
            }
            let consumed = start.len() - cur.len();
            renames.push((mod_idx, n_pairs, start[..consumed].to_vec()));
        }
        let blob_len = read_u32(&mut cur)? as usize;
        let blob_start = total - cur.len();
        let _ = take(&mut cur, blob_len)?;
        let blob_end = blob_start + blob_len;
        let index_count = read_u32(&mut cur)? as usize;
        let index_bytes = index_count.checked_mul(12)?;
        if cur.len() != index_bytes {
            return None;
        }
        let index_start = total - cur.len();
        let mut prev: Option<(u64, u32)> = None;
        for rec in cur.chunks_exact(12) {
            let h = u64::from_le_bytes(rec[0..8].try_into().unwrap());
            let off = u32::from_le_bytes(rec[8..12].try_into().unwrap());
            if (off as usize) >= blob_len {
                return None;
            }
            if let Some(p) = prev && (h, off) < p {
                return None;
            }
            prev = Some((h, off));
        }
        Some(Self {
            is_module,
            renames,
            raw: std::sync::Arc::from(bytes),
            blob_start,
            blob_end,
            index_start,
            index_count,
        })
    }

    /// Read a snapshot's binary module data file (`LSDT0002`).
    pub(crate) fn read(path: &Path) -> Result<Self, String> {
        let bytes = std::fs::read(path).map_err(|e| format!("{}: {e}", path.display()))?;
        Self::decode(bytes).ok_or_else(|| format!("{}: invalid set module data", path.display()))
    }

    pub(crate) fn len(&self) -> usize {
        self.is_module.len()
    }

    pub(crate) fn is_module(&self, k: usize) -> bool {
        self.is_module[k]
    }

    pub(crate) fn is_module_flags(&self) -> &[bool] {
        &self.is_module
    }

    /// Intern each set module's non-empty auxiliary rename pairs into `names`.
    pub(crate) fn renames(&self, names: &mut crate::name::Names) -> rustc_hash::FxHashMap<u32, Vec<(crate::name::Name, crate::name::Name)>> {
        let mut out = rustc_hash::FxHashMap::with_capacity_and_hasher(self.renames.len(), Default::default());
        for (mod_idx, n_pairs, payload) in &self.renames {
            let mut cur = payload.as_slice();
            let mut pairs = Vec::with_capacity(*n_pairs as usize);
            for _ in 0..*n_pairs {
                let stock = crate::elab::predef::fun_ind::decode_name_into(names, &mut cur)
                    .expect("validated rename stock name");
                let ours = crate::elab::predef::fun_ind::decode_name_into(names, &mut cur)
                    .expect("validated rename target name");
                pairs.push((stock, ours));
            }
            out.insert(*mod_idx, pairs);
        }
        out
    }

    /// Intern all auxiliary rename pairs in module order.
    pub(crate) fn all_renames(&self, names: &mut crate::name::Names) -> Vec<(crate::name::Name, crate::name::Name)> {
        let mut out = Vec::new();
        for (_, n_pairs, payload) in &self.renames {
            let mut cur = payload.as_slice();
            for _ in 0..*n_pairs {
                let stock = crate::elab::predef::fun_ind::decode_name_into(names, &mut cur)
                    .expect("validated rename stock name");
                let ours = crate::elab::predef::fun_ind::decode_name_into(names, &mut cur)
                    .expect("validated rename target name");
                out.push((stock, ours));
            }
        }
        out
    }

    /// Convert the snapshot's recursion section into a shared lazy [`BaseRecEqnIndex`] in O(1).
    pub(crate) fn into_base_recursion(self) -> Option<std::sync::Arc<crate::elab::predef::fun_ind::BaseRecEqnIndex>> {
        if self.index_count == 0 {
            return None;
        }
        Some(std::sync::Arc::new(
            crate::elab::predef::fun_ind::BaseRecEqnIndex::from_validated(
                self.raw,
                self.blob_start,
                self.blob_end,
                self.index_start,
                self.index_count,
            ),
        ))
    }
}

/// Each module's renames of stock's auxiliary declarations to its own (`data`, its module data's checked pairs), in build
/// order: stock data that names a set module's declarations (the parser export's builtin state, `head.jsonl`, stock's
/// terms and records of the modules over the set) names stock's.
pub(crate) fn renames(data: &[SetModuleData], names: &mut crate::name::Names) -> Vec<Vec<(crate::name::Name, crate::name::Name)>> {
    data.iter().map(|d| d.renames.iter().map(|(stock, ours)| (crate::info::name(names, stock), crate::info::name(names, ours))).collect()).collect()
}

impl Module {
    /// Whether the module was built over the modules `prefix` (name to artifact) a set holds below it: of origin
    /// `Built`, its manifest names each of them it imports with that artifact.
    pub(super) fn built_over(&self, prefix: &rustc_hash::FxHashMap<&str, Hash>) -> bool {
        self.header.origin == crate::artifact::Origin::Built
            && Artifact::map(&self.path, &self.hash).and_then(|a| a.manifest())
                .is_ok_and(|m| m.iter().all(|i| prefix.get(i.module.as_str()).is_none_or(|h| *h == i.hash)))
    }
}

#[cfg(test)]
mod tests {
    use super::{core_id, for_core};
    use std::path::Path;

    /// A complete dependency set (`DependencySet::is_complete`) with `manifest`, over Lean core `core`.
    fn set(dir: &Path, manifest: &str, core: Option<&str>) {
        std::fs::create_dir_all(dir.join("artifacts")).unwrap();
        std::fs::write(dir.join("format"), format!("{}\n", crate::artifact::hex(&crate::artifact::toolchain()))).unwrap();
        std::fs::write(dir.join("modules.txt"), manifest).unwrap();
        std::fs::write(dir.join("head.jsonl"), "").unwrap();
        std::fs::write(dir.join(super::BUILTIN_PARSER), "{\"builtin\":{\"inits\":[],\"kinds\":[]}}\n").unwrap();
        if let Some(core) = core { std::fs::write(dir.join("core-id"), format!("{core}\n")).unwrap(); }
    }

    #[test]
    fn core_id_reads_the_lean_core_alone() {
        let root = std::env::temp_dir().join(format!("leap-core-id-{}", std::process::id()));
        set(&root.join("a"), "Init 01\nLeapMeta 02\nLeapMeta.X 03\nLean 04\n", None);
        set(&root.join("b"), "Init 01\nLeapMeta 09\nLean 04\n", None);
        assert_eq!(core_id(&root.join("a")), core_id(&root.join("b")));
        // `grep -v '^LeapMeta' modules.txt | sha256sum` of either manifest: "Init 01\nLean 04\n".
        assert_eq!(core_id(&root.join("a")), "85dabbbdbdc0d96a0cdee5fe0bb78d99ff9d16a1f087e27ecb420679d8bc442e");
        std::fs::remove_dir_all(&root).unwrap();
    }

    #[test]
    fn a_set_over_another_core_reads_the_kept_one() {
        let root = std::env::temp_dir().join(format!("leap-for-core-{}", std::process::id()));
        let toolchain = root.join("leap");
        set(&toolchain, "Init 01\nLeapMeta 02\n", None);
        let core = core_id(&toolchain);
        let deps = root.join("deps");
        set(&deps.join("ours"), "Init 01\n", None);
        assert_eq!(for_core(&deps.join("ours"), &toolchain), deps.join("ours"));
        set(&deps.join("comppoly"), "Init 07\nMathlib 05\n", Some("another"));
        set(&deps.join("by-core").join(&core).join("comppoly"), "Init 01\nMathlib 06\n", Some(&core));
        assert_eq!(for_core(&deps.join("comppoly"), &toolchain), deps.join("by-core").join(&core).join("comppoly"));
        set(&deps.join("aeneas"), "Init 01\nMathlib 06\n", Some(&core));
        assert_eq!(for_core(&deps.join("aeneas"), &toolchain), deps.join("aeneas"));
        std::fs::remove_dir_all(&root).unwrap();
    }

    #[test]
    fn incomplete_set_is_rejected_and_replaced_atomically() {
        use super::*;
        let dir = std::env::temp_dir().join(format!("leap-deps-incomplete-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let head = dir.join("head.jsonl");
        let parse = dir.join("parse.jsonl");
        std::fs::write(&head, "").unwrap();
        std::fs::write(&parse, "{\"builtin\":{\"inits\":[],\"kinds\":[]}}\n").unwrap();

        let base_dir = dir.join("base");
        empty(&head, &parse, &base_dir);
        assert!(DependencySet::is_complete(&base_dir));
        let base = DependencySet::load(&base_dir);

        // Simulate an interrupted write that left a set directory without its `format` file.
        let target = dir.join("target");
        std::fs::create_dir_all(target.join("artifacts")).unwrap();
        std::fs::write(target.join("modules.txt"), "").unwrap();
        std::fs::write(target.join("head.jsonl"), "").unwrap();
        std::fs::write(target.join(BUILTIN_PARSER), "{\"builtin\":{\"inits\":[],\"kinds\":[]}}\n").unwrap();
        assert!(!DependencySet::is_complete(&target), "set missing format must not be treated as complete");

        // Writing over an incomplete target replaces it cleanly and yields a loadable set.
        DependencySet::write(&target, &base, &base_dir.join("artifacts"), &[], &head, None).unwrap();
        assert!(DependencySet::is_complete(&target));
        let loaded = DependencySet::load(&target);
        assert!(loaded.modules.is_empty());

        // Missing any required file invalidates completeness.
        std::fs::remove_file(target.join("format")).unwrap();
        assert!(!DependencySet::is_complete(&target));
        std::fs::write(target.join("format"), "0000\n").unwrap();
        assert!(!DependencySet::is_complete(&target));

        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn update_preserves_replaced_artifacts_while_reader_lease_held() {
        use super::*;
        let dir = std::env::temp_dir().join(format!("leap-deps-readers-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let head = dir.join("head.jsonl");
        let parse = dir.join("parse.jsonl");
        std::fs::write(&head, "").unwrap();
        std::fs::write(&parse, "{\"builtin\":{\"inits\":[],\"kinds\":[]}}\n").unwrap();
        let base_dir = dir.join("base");
        empty(&head, &parse, &base_dir);
        let base = DependencySet::load(&base_dir);
        let store = dir.join("store");
        std::fs::create_dir_all(&store).unwrap();

        let make_art = |module: &str, payload: &[u8]| -> Hash {
            let header = Header {
                module: module.into(),
                origin: crate::artifact::Origin::Built,
                base: [0; 32],
                direct: Vec::new(),
            };
            crate::artifact::store(&store, &header, &[], &[(Section::Module, payload)]).unwrap()
        };
        let h1 = make_art("Mod.Shared", b"v1");
        let h2 = make_art("Mod.Shared", b"v2");
        let h3 = make_art("Mod.Shared", b"v3");

        let target = dir.join("set");
        DependencySet::update(&target, &base, &[&store], &[("Mod.Shared".into(), h1)], &head);
        let reader = DependencySet::load(&target);
        assert_eq!(reader.modules.len(), 1);
        assert_eq!(reader.modules[0].hash, h1);

        // Concurrent replacement while `reader` is alive: `modules.txt` advances to `h2`,
        // but `h1` must stay readable on disk for `reader`.
        DependencySet::update(&target, &base, &[&store], &[("Mod.Shared".into(), h2)], &head);
        assert!(crate::artifact::path(&target.join("artifacts"), &h1).is_file(), "old artifact must stay while reader holds lease");
        assert!(crate::artifact::path(&target.join("artifacts"), &h2).is_file());
        let opened = reader.modules[0].open();
        assert_eq!(opened.section(Section::Module).unwrap(), b"v1");
        let reader2 = DependencySet::load(&target);
        assert_eq!(reader2.modules[0].hash, h2);

        // Once all readers drop, the next update prunes unreferenced `h1` and `h2`.
        drop(opened);
        drop(reader);
        drop(reader2);
        DependencySet::update(&target, &base, &[&store], &[("Mod.Shared".into(), h3)], &head);
        assert!(!crate::artifact::path(&target.join("artifacts"), &h1).exists(), "h1 should be pruned with no active readers");
        assert!(!crate::artifact::path(&target.join("artifacts"), &h2).exists(), "h2 should be pruned with no active readers");
        assert!(crate::artifact::path(&target.join("artifacts"), &h3).is_file());

        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn read_key_and_set_index_header_fast_path() {
        use std::os::unix::fs::MetadataExt;
        use super::*;
        let dir = std::env::temp_dir().join(format!("leap-deps-fastpath-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let head = dir.join("head.jsonl");
        let parse = dir.join("parse.jsonl");
        std::fs::write(&head, "").unwrap();
        std::fs::write(&parse, "{\"builtin\":{\"inits\":[],\"kinds\":[]}}\n").unwrap();
        let base_dir = dir.join("base");
        empty(&head, &parse, &base_dir);
        let base = DependencySet::load(&base_dir);
        let store = dir.join("store");
        std::fs::create_dir_all(&store).unwrap();

        let mut mods = Vec::new();
        for i in 0..18 {
            let name = format!("Mod.M{i}");
            let header = Header {
                module: name.clone(),
                origin: crate::artifact::Origin::Built,
                base: [0; 32],
                direct: Vec::new(),
            };
            let h = crate::artifact::store(&store, &header, &[], &[(Section::Module, name.as_bytes())]).unwrap();
            mods.push((name, h));
        }

        let target = dir.join("set");
        DependencySet::update(&target, &base, &[&store], &mods, &head);
        let loaded = DependencySet::load(&target);
        assert_eq!(DependencySet::read_key(&target), loaded.key());

        let manifest = std::fs::read(target.join("modules.txt")).unwrap();
        let manifest_hash = *blake3::hash(&manifest).as_bytes();
        let toolchain = crate::artifact::toolchain();
        let idx_path = target.join(SET_INDEX);
        assert!(set_index_header_matches(&idx_path, &toolchain, &manifest_hash, mods.len()));
        assert!(!set_index_header_matches(&idx_path, &[0; 32], &manifest_hash, mods.len()));
        assert!(!set_index_header_matches(&idx_path, &toolchain, &[0; 32], mods.len()));
        assert!(!set_index_header_matches(&idx_path, &toolchain, &manifest_hash, mods.len() + 1));

        // Second identical `update` hits the unchanged fast path without rewriting `set-index.bin`.
        let ino_before = std::fs::metadata(&idx_path).unwrap().ino();
        DependencySet::update(&target, &base, &[&store], &mods, &head);
        let ino_after = std::fs::metadata(&idx_path).unwrap().ino();
        assert_eq!(ino_before, ino_after, "unchanged update should not rewrite set-index.bin");

        let _ = std::fs::remove_dir_all(&dir);
    }

    /// A child forked while the build holds set locks (a lane forked without exec, a spawn between fork and exec)
    /// neither keeps a lock its parent released nor releases one its parent still holds.
    #[test]
    fn a_forked_child_neither_keeps_nor_releases_its_parents_set_locks() {
        use super::{acquire_reader_lease, try_lock_set_exclusive};
        use std::io::{Read, Write};
        struct CleanDir(std::path::PathBuf);
        impl Drop for CleanDir {
            fn drop(&mut self) { let _ = std::fs::remove_dir_all(&self.0); }
        }
        struct ChildGuard(Option<i32>);
        impl Drop for ChildGuard {
            fn drop(&mut self) {
                if let Some(pid) = self.0.take() {
                    leap_sys::process::kill_and_reap(pid);
                }
            }
        }
        let dir = std::env::temp_dir().join(format!("leap-set-lock-fork-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        let clean = CleanDir(dir.clone());
        let (released, held) = (dir.join("released"), dir.join("held"));
        std::fs::create_dir_all(&released).unwrap();
        std::fs::create_dir_all(&held).unwrap();
        let released_lease = acquire_reader_lease(&released).unwrap();
        let held_lease = acquire_reader_lease(&held).unwrap();
        let (mut ready_rx, mut ready_tx) = std::io::pipe().unwrap();
        let (mut exit_rx, mut exit_tx) = std::io::pipe().unwrap();
        let parent = std::process::id() as libc::pid_t;
        match leap_sys::process::fork_process().unwrap() {
            None => {
                std::mem::forget(clean);
                if !leap_sys::process::set_pdeathsig_kill(parent) {
                    leap_sys::process::exit_now(0);
                }
                // Close unused pipe ends so the child unblocks with EOF if the parent exits or panics.
                drop(ready_rx);
                drop(exit_tx);
                // The child keeps its copy of `released_lease` open and drops its copy of `held_lease`.
                drop(held_lease);
                let _ = ready_tx.write_all(b"r");
                let mut byte = [0u8];
                let _ = exit_rx.read_exact(&mut byte);
                drop(released_lease);
                leap_sys::process::exit_now(0);
            }
            Some(pid) => {
                let mut child = ChildGuard(Some(pid));
                drop(ready_tx);
                drop(exit_rx);
                let mut byte = [0u8];
                ready_rx.read_exact(&mut byte).unwrap();
                assert!(try_lock_set_exclusive(&held).is_none(), "the child's drop must leave the parent's lease");
                drop(released_lease);
                assert!(try_lock_set_exclusive(&released).is_some(), "the child must not keep a lease its parent released");
                drop(held_lease);
                assert!(try_lock_set_exclusive(&held).is_some());
                exit_tx.write_all(b"x").unwrap();
                let pid = child.0.take().unwrap();
                assert_eq!(leap_sys::process::wait(pid).map(|s| leap_sys::process::wait_status(s).code()), Ok(Some(0)));
            }
        }
    }

    #[test]
    fn from_build_and_update_preserve_only_binary_stand_in_lossiness() {
        use super::*;
        use crate::artifact::{Header, Origin, Section};

        let dir = std::env::temp_dir().join(format!("leap-deps-lossy-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let head = dir.join("head.jsonl");
        let parse = dir.join("parse.jsonl");
        std::fs::write(&head, "").unwrap();
        std::fs::write(&parse, "{\"builtin\":{\"inits\":[],\"kinds\":[]}}\n").unwrap();
        let empty_dir = dir.join("empty");
        super::empty(&head, &parse, &empty_dir);

        let out = dir.join("out");
        let store = out.join("artifacts");
        std::fs::create_dir_all(&store).unwrap();
        let mk = |name: &str, origin: Origin| {
            let header = Header { module: name.to_string(), origin, base: [0; 32], direct: Vec::new() };
            crate::artifact::store(&store, &header, &[], &[(Section::Module, name.as_bytes())]).unwrap()
        };
        let h_built = mk("BuiltMod", Origin::Built);
        let h_olean = mk("OleanMod", Origin::StandIn);
        let h_ref = mk("RefStandInMod", Origin::StandIn);
        let status = format!(
            "{{\"module\":\"BuiltMod\",\"status\":\"built\",\"artifact\":\"{}\"}}\n\
             {{\"module\":\"OleanMod\",\"status\":\"built\",\"olean\":true,\"artifact\":\"{}\"}}\n\
             {{\"module\":\"RefStandInMod\",\"status\":\"failed\",\"standIn\":true,\"artifact\":\"{}\"}}\n",
            crate::artifact::hex(&h_built),
            crate::artifact::hex(&h_olean),
            crate::artifact::hex(&h_ref),
        );
        std::fs::write(out.join("status.jsonl"), status).unwrap();

        let set1 = dir.join("set1");
        from_build(&out, &empty_dir, &set1);
        let loaded1 = DependencySet::load(&set1);
        assert_eq!(loaded1.lossy_modules(), &["RefStandInMod".to_string()]);

        // Updating a layered set over `set1` preserves `set1`'s lossy module list while keeping new built modules lossless.
        let extra_store = dir.join("extra-store");
        std::fs::create_dir_all(&extra_store).unwrap();
        let extra_hdr = Header { module: "ExtraBuilt".into(), origin: Origin::Built, base: [0; 32], direct: Vec::new() };
        let h_extra = crate::artifact::store(&extra_store, &extra_hdr, &[], &[(Section::Module, b"ExtraBuilt")]).unwrap();
        let set2 = dir.join("set2");
        DependencySet::update(&set2, &loaded1, &[&extra_store], &[("ExtraBuilt".into(), h_extra)], &head);
        let loaded2 = DependencySet::load(&set2);
        assert_eq!(loaded2.lossy_modules(), &["RefStandInMod".to_string()]);

        // Updating `set2` in place over a lossless base must not mutate the already-loaded `loaded2` handle's
        // captured lossy list while fresh loads observe the updated lossless sidecar.
        let empty_loaded = DependencySet::load(&empty_dir);
        DependencySet::update(
            &set2,
            &empty_loaded,
            &[&store, &extra_store],
            &[
                ("BuiltMod".into(), h_built),
                ("OleanMod".into(), h_olean),
                ("RefStandInMod".into(), h_ref),
                ("ExtraBuilt".into(), h_extra),
            ],
            &head,
        );
        assert_eq!(loaded2.lossy_modules(), &["RefStandInMod".to_string()]);
        let loaded2_after = DependencySet::load(&set2);
        assert!(loaded2_after.lossy_modules().is_empty());

        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn stand_in_hashes_tracks_sidecar_across_updates() {
        use super::*;
        use crate::artifact::{Header, Origin, Section};
        let dir = std::env::temp_dir().join(format!("leap-deps-standins-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let head = dir.join("head.jsonl");
        let parse = dir.join("parse.jsonl");
        std::fs::write(&head, "").unwrap();
        std::fs::write(&parse, "{\"builtin\":{\"inits\":[],\"kinds\":[]}}\n").unwrap();
        let empty_dir = dir.join("empty");
        empty(&head, &parse, &empty_dir);
        let empty_loaded = DependencySet::load(&empty_dir);
        assert!(DependencySet::stand_in_hashes(&empty_dir).is_empty());

        let store = dir.join("store");
        std::fs::create_dir_all(&store).unwrap();
        let mk = |name: &str, origin: Origin, body: &[u8]| -> Hash {
            let header = Header { module: name.to_string(), origin, base: [0; 32], direct: Vec::new() };
            crate::artifact::store(&store, &header, &[], &[(Section::Module, body)]).unwrap()
        };
        let h_si = mk("Mod.StandIn", Origin::StandIn, b"si");
        let h_si_built = mk("Mod.StandIn", Origin::Built, b"built-replacement");
        let mut mods: Vec<(String, Hash)> = vec![("Mod.StandIn".into(), h_si)];
        for i in 0..17 {
            let name = format!("Mod.Built{i}");
            let h = mk(&name, Origin::Built, name.as_bytes());
            mods.push((name, h));
        }

        // Write a >= 16 module set: `stand-in-modules.txt` records only `Origin::StandIn`.
        let set_dir = dir.join("set");
        DependencySet::update(&set_dir, &empty_loaded, &[&store], &mods, &head);
        assert!(set_dir.join(STAND_IN_MODULES).is_file());
        let found = DependencySet::stand_in_hashes(&set_dir);
        assert_eq!(found.len(), 1);
        assert_eq!(found.get("Mod.StandIn"), Some(&h_si));

        // Missing or mismatched sidecar returns an empty map cleanly, and `update` regenerates it.
        std::fs::remove_file(set_dir.join(STAND_IN_MODULES)).unwrap();
        assert!(DependencySet::stand_in_hashes(&set_dir).is_empty());
        DependencySet::update(&set_dir, &empty_loaded, &[&store], &mods, &head);
        assert_eq!(DependencySet::stand_in_hashes(&set_dir).get("Mod.StandIn"), Some(&h_si));

        std::fs::write(set_dir.join(STAND_IN_MODULES), "0000\nMod.Built0 1111\n").unwrap();
        assert!(DependencySet::stand_in_hashes(&set_dir).is_empty());

        // Switching `Mod.StandIn` from `Origin::StandIn` to `Origin::Built` clears it from the sidecar.
        mods[0].1 = h_si_built;
        DependencySet::update(&set_dir, &empty_loaded, &[&store], &mods, &head);
        assert!(DependencySet::stand_in_hashes(&set_dir).is_empty());

        // Small sets (< 16 modules) also write and read `stand-in-modules.txt`.
        let small_dir = dir.join("small");
        DependencySet::update(
            &small_dir,
            &empty_loaded,
            &[&store],
            &[("Mod.StandIn".into(), h_si), ("Mod.Built0".into(), mods[1].1)],
            &head,
        );
        let small_found = DependencySet::stand_in_hashes(&small_dir);
        assert_eq!(small_found.len(), 1);
        assert_eq!(small_found.get("Mod.StandIn"), Some(&h_si));

        // Missing directory returns empty map without panicking.
        assert!(DependencySet::stand_in_hashes(&dir.join("missing")).is_empty());

        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn set_data_bin_round_trip_and_invalid_rejection() {
        use super::{SetDataBin, SetModuleData, SetVisibility};
        use crate::elab::predef::args_packer::ArgsPacker;
        use crate::elab::predef::fixed_params::FixedParamPerms;
        use crate::elab::predef::fun_ind::RecEqnInfo;
        let dir = std::env::temp_dir().join(format!("leap-set-data-bin-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();

        let struct_clique = serde_json::json!([{
            "structural": [["A", "even"], ["A", 0, "odd"]],
            "recArgPos": [1, 1],
            "perms": {
                "numFixed": 1,
                "perms": [[0, null], [0, null]],
                "revDeps": [[[0], []], [[], [0]]]
            }
        }]);
        let wf_clique = serde_json::json!([{
            "wf": [["B", "ack"]],
            "nonRec": ["B", "ack", "_unary"],
            "varNamess": [[["x"], ["y"]]],
            "perms": {
                "numFixed": 0,
                "perms": [[null, null]],
                "revDeps": [[[], []]]
            }
        }]);
        let override_clique = serde_json::json!([{
            "structural": [["B", "ack"]],
            "recArgPos": [2],
            "perms": {
                "numFixed": 0,
                "perms": [[null]],
                "revDeps": [[[]]]
            }
        }]);

        let sample = vec![
            SetModuleData {
                renames: Vec::new(),
                recursion: serde_json::Value::Null,
                visibility: SetVisibility { module: true },
            },
            SetModuleData {
                renames: vec![(serde_json::json!(["A", 0, "old"]), serde_json::json!(["A", 0, "new"]))],
                recursion: serde_json::json!({}),
                visibility: SetVisibility { module: false },
            },
            SetModuleData {
                renames: Vec::new(),
                recursion: struct_clique,
                visibility: SetVisibility { module: true },
            },
            SetModuleData {
                renames: Vec::new(),
                recursion: wf_clique,
                visibility: SetVisibility { module: false },
            },
            SetModuleData {
                renames: Vec::new(),
                recursion: override_clique,
                visibility: SetVisibility { module: true },
            },
        ];

        let full = SetDataBin::from_slice(&sample);
        let extended = SetDataBin::from_slice(&sample[..2]).extend(&sample[2..]);
        assert_eq!(full.as_bytes(), extended.as_bytes(), "extend must be byte-for-byte identical to from_slice");

        let path = dir.join("set-data.bin");
        std::fs::write(&path, full.as_bytes()).unwrap();
        let decoded = SetDataBin::read(&path).unwrap();
        assert_eq!(decoded.len(), sample.len());
        assert_eq!(decoded.is_module_flags(), &[true, false, true, false, true]);

        let mut names = crate::name::Names::new();
        let renames = decoded.renames(&mut names);
        assert_eq!(renames.len(), 1);
        let n_a = names.str(crate::name::Name::ANON, "A");
        let a_0 = names.num(n_a, 0);
        let a_0_old = names.str(a_0, "old");
        let a_0_new = names.str(a_0, "new");
        assert_eq!(renames[&1], vec![(a_0_old, a_0_new)]);

        let base_rec = decoded.into_base_recursion().expect("non-empty recursion index");
        let n_even = names.str(n_a, "even");
        let n_odd = names.str(a_0, "odd");
        let n_b = names.str(crate::name::Name::ANON, "B");
        let n_ack = names.str(n_b, "ack");
        let n_missing = names.str(crate::name::Name::ANON, "Missing");

        assert!(base_rec.contains(&names, n_even));
        assert!(base_rec.contains(&names, n_odd));
        assert!(base_rec.contains(&names, n_ack));
        assert!(!base_rec.contains(&names, n_missing));

        assert!(base_rec.is_mutual_head(&names, n_even));
        assert!(!base_rec.is_mutual_head(&names, n_odd));
        assert!(!base_rec.is_mutual_head(&names, n_ack));

        assert_eq!(
            *base_rec.get(&mut names, n_even).unwrap(),
            RecEqnInfo::Structural {
                decl_names: vec![n_even, n_odd],
                rec_arg_pos: vec![1, 1],
                perms: FixedParamPerms {
                    num_fixed: 1,
                    perms: vec![vec![Some(0), None], vec![Some(0), None]],
                    rev_deps: vec![vec![vec![0], vec![]], vec![vec![], vec![0]]],
                },
            }
        );
        // Last-wins override for `B.ack` (module 4 overwrites module 3).
        assert_eq!(
            *base_rec.get(&mut names, n_ack).unwrap(),
            RecEqnInfo::Structural {
                decl_names: vec![n_ack],
                rec_arg_pos: vec![2],
                perms: FixedParamPerms {
                    num_fixed: 0,
                    perms: vec![vec![None]],
                    rev_deps: vec![vec![vec![]]],
                },
            }
        );
        // Also check Wf decoding directly on a non-overridden subset.
        let wf_only = SetDataBin::from_slice(&sample[..4]).into_base_recursion().unwrap();
        let n_unary = names.str(n_ack, "_unary");
        let n_x = names.str(crate::name::Name::ANON, "x");
        let n_y = names.str(crate::name::Name::ANON, "y");
        assert_eq!(
            *wf_only.get(&mut names, n_ack).unwrap(),
            RecEqnInfo::Wf {
                decl_names: vec![n_ack],
                non_rec: n_unary,
                ap: ArgsPacker { var_namess: vec![vec![n_x, n_y]] },
                perms: FixedParamPerms {
                    num_fixed: 0,
                    perms: vec![vec![None, None]],
                    rev_deps: vec![vec![vec![], vec![]]],
                },
            }
        );

        // Bad magic, invalid flag, truncation, trailing bytes, out-of-bounds offset, and missing file are rejected.
        let encoded = full.as_bytes().to_vec();
        assert!(SetDataBin::decode(b"BADMAGIC".to_vec()).is_none());
        assert!(SetDataBin::decode(encoded[..encoded.len() - 1].to_vec()).is_none());
        let mut trailing = encoded.clone();
        trailing.push(0);
        assert!(SetDataBin::decode(trailing).is_none());
        let mut bad_flag = encoded.clone();
        bad_flag[12] = 2; // first is_module byte
        assert!(SetDataBin::decode(bad_flag).is_none());
        let mut bad_off = encoded.clone();
        let last = bad_off.len();
        bad_off[last - 4..last].copy_from_slice(&u32::MAX.to_le_bytes());
        assert!(SetDataBin::decode(bad_off).is_none());
        std::fs::write(&path, b"LSDT0002\xff\xff").unwrap();
        assert!(SetDataBin::read(&path).is_err());
        assert!(SetDataBin::read(&dir.join("missing.bin")).is_err());

        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn try_update_incremental_carries_forward_and_prunes_after_reader_release() {
        use std::os::unix::fs::MetadataExt;
        use super::*;
        let dir = std::env::temp_dir().join(format!("leap-deps-inc-update-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let head = dir.join("head.jsonl");
        let parse = dir.join("parse.jsonl");
        std::fs::write(&head, "").unwrap();
        std::fs::write(&parse, "{\"builtin\":{\"inits\":[],\"kinds\":[]}}\n").unwrap();
        let store = dir.join("store");
        std::fs::create_dir_all(&store).unwrap();

        let make_art = |name: &str, base_key: Hash, direct: Vec<&str>, payload: &[u8]| {
            let header = Header {
                module: name.into(),
                origin: crate::artifact::Origin::Built,
                base: base_key,
                direct: direct
                    .into_iter()
                    .map(|m| crate::artifact::DirectImport { module: m.into(), all: false, public: true, meta: false })
                    .collect(),
            };
            crate::artifact::store(&store, &header, &[], &[(Section::Module, payload)]).unwrap()
        };

        let tc_dir = dir.join("tc");
        empty(&head, &parse, &tc_dir);
        let tc = DependencySet::load(&tc_dir);
        let base_dir = dir.join("base");
        let mut base_mods = Vec::new();
        for i in 0..16 {
            let name = format!("Base.M{i}");
            let h = make_art(&name, tc.toolchain_key(), Vec::new(), name.as_bytes());
            base_mods.push((name, h));
        }
        DependencySet::update(&base_dir, &tc, &[&store], &base_mods, &head);
        // Seed base lossy-modules with one real base module and one unknown name to verify filtering matches `load`.
        std::fs::write(base_dir.join(LOSSY_MODULES), "Ghost.Missing\nBase.M0\n").unwrap();
        let base = DependencySet::load(&base_dir);
        let base_key = base.toolchain_key();

        let ws_a = make_art("Ws.A", base_key, vec!["Base.M0"], b"a-v1");
        let ws_a2 = make_art("Ws.A", base_key, vec!["Base.M0"], b"a-v2");
        let ws_b1 = make_art("Ws.B", base_key, vec!["Ws.A"], b"b-v1");
        let ws_b2 = make_art("Ws.B", base_key, vec!["Ws.A"], b"b-v2");
        let ws_b3 = make_art("Ws.B", base_key, vec!["Ws.A"], b"b-v3");

        let set_dir = dir.join("set");
        let slow_dir = dir.join("set-slow");
        let initial_ws = vec![("Ws.A".into(), ws_a), ("Ws.B".into(), ws_b1)];
        DependencySet::update(&set_dir, &base, &[&store], &initial_ws, &head);
        DependencySet::update(&slow_dir, &base, &[&store], &initial_ws, &head);
        let idx_path = set_dir.join(SET_INDEX);
        let ino1 = std::fs::metadata(&idx_path).unwrap().ino();

        let assert_matches_slow = |fast_dir: &Path, slow_dir: &Path, built: &[(String, Hash)]| {
            let earlier = DependencySet::load(slow_dir);
            let n = base.modules.len();
            let earlier_ws: Vec<(&Header, Hash)> =
                earlier.modules[n..].iter().map(|m| (&m.header, m.hash)).collect();
            let made = DependencySet::carry_forward_workspace_modules(
                base.modules.iter().map(|m| m.header.module.as_str()),
                base.toolchain_key(),
                &earlier_ws,
                built.to_vec(),
            );
            drop(earlier);
            DependencySet::update(slow_dir, &base, &[&store], &made, &head);
            for file in ["modules.txt", LAYERS, STAND_IN_MODULES, LOSSY_MODULES] {
                assert_eq!(
                    std::fs::read(fast_dir.join(file)).ok(),
                    std::fs::read(slow_dir.join(file)).ok(),
                    "fast vs slow mismatch on {file}"
                );
            }
        };

        // 1. Unchanged full build hits zero-decode fast path and does not rewrite set-index.bin.
        assert!(DependencySet::try_update_incremental(
            &set_dir,
            &base_dir,
            &[&store],
            &initial_ws,
            &head,
        ));
        assert_eq!(std::fs::metadata(&idx_path).unwrap().ino(), ino1);

        // 2. Single-file leaf update carries forward Ws.A, filters lossy-modules, prunes ws_b1,
        // and produces the exact same metadata files as the slow path.
        let step2_built = vec![("Ws.B".into(), ws_b2)];
        assert!(DependencySet::try_update_incremental(
            &set_dir,
            &base_dir,
            &[&store],
            &step2_built,
            &head,
        ));
        assert_matches_slow(&set_dir, &slow_dir, &step2_built);
        assert_eq!(std::fs::read_to_string(set_dir.join(LOSSY_MODULES)).unwrap(), "Base.M0\n");
        let loaded = DependencySet::load(&set_dir);
        assert_eq!(loaded.modules.len(), 18);
        assert!(loaded.modules.iter().any(|m| m.header.module == "Ws.A" && m.hash == ws_a));
        assert!(loaded.modules.iter().any(|m| m.header.module == "Ws.B" && m.hash == ws_b2));
        assert!(!crate::artifact::path(&set_dir.join("artifacts"), &ws_b1).exists());

        // 3. While `loaded` holds a reader lease, ws_b2 stays on disk and `.unpruned` is recorded;
        // after `loaded` drops, an unchanged update leaves `.unpruned` via the fast path, and the
        // next changing update sweeps both ws_b2 and ws_b3 and clears `.unpruned`.
        let step3_built = vec![("Ws.B".into(), ws_b3)];
        assert!(DependencySet::try_update_incremental(
            &set_dir,
            &base_dir,
            &[&store],
            &step3_built,
            &head,
        ));
        assert_matches_slow(&set_dir, &slow_dir, &step3_built);
        assert!(crate::artifact::path(&set_dir.join("artifacts"), &ws_b2).is_file());
        assert!(set_dir.join(UNPRUNED_MARKER).is_file());

        drop(loaded);
        assert!(DependencySet::try_update_incremental(
            &set_dir,
            &base_dir,
            &[&store],
            &[("Ws.B".into(), ws_b3), ("Ws.A".into(), ws_a)],
            &head,
        ));
        let ws_b4 = make_art("Ws.B", base_key, vec!["Ws.A"], b"b-v4");
        let step4_built = vec![("Ws.B".into(), ws_b4)];
        assert!(DependencySet::try_update_incremental(
            &set_dir,
            &base_dir,
            &[&store],
            &step4_built,
            &head,
        ));
        assert_matches_slow(&set_dir, &slow_dir, &step4_built);
        assert!(!crate::artifact::path(&set_dir.join("artifacts"), &ws_b2).exists());
        assert!(!crate::artifact::path(&set_dir.join("artifacts"), &ws_b3).exists());
        assert!(!set_dir.join(UNPRUNED_MARKER).exists());

        // 4. Exclusion case: changing Ws.A alone drops Ws.B (which imports Ws.A) and matches the slow path.
        let step5_built = vec![("Ws.A".into(), ws_a2)];
        assert!(DependencySet::try_update_incremental(
            &set_dir,
            &base_dir,
            &[&store],
            &step5_built,
            &head,
        ));
        assert_matches_slow(&set_dir, &slow_dir, &step5_built);
        let after_drop = DependencySet::load(&set_dir);
        assert_eq!(after_drop.modules.len(), 17);
        assert!(after_drop.modules.iter().any(|m| m.header.module == "Ws.A" && m.hash == ws_a2));
        assert!(!after_drop.modules.iter().any(|m| m.header.module == "Ws.B"));
        assert!(!crate::artifact::path(&set_dir.join("artifacts"), &ws_b4).exists());

        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn set_index_flat_codec_round_trips_and_rejects_corrupt() {
        use super::*;
        let dir = std::env::temp_dir().join(format!("leap-set-index-flat-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        let store = dir.join("store");
        std::fs::create_dir_all(&store).unwrap();
        let tc = [0x11u8; 32];
        let mh = [0x22u8; 32];
        let h1 = Header {
            module: "Init.Core".into(),
            origin: crate::artifact::Origin::Bootstrap,
            base: [0x44u8; 32],
            direct: vec![],
        };
        let hash1 = crate::artifact::store(&store, &h1, &[], &[(Section::Constants, b"c1")]).unwrap();
        let (_, dir1) = crate::artifact::Artifact::header(&crate::artifact::path(&store, &hash1), &hash1).unwrap();

        let h2 = Header {
            module: "App.Main".into(),
            origin: crate::artifact::Origin::StandIn,
            base: [0x77u8; 32],
            direct: vec![
                crate::artifact::DirectImport {
                    module: "Init.Core".into(),
                    public: true,
                    all: false,
                    meta: true,
                },
                crate::artifact::DirectImport {
                    module: "Init.Prelude".into(),
                    public: false,
                    all: true,
                    meta: false,
                },
            ],
        };
        let hash2 = crate::artifact::store(
            &store,
            &h2,
            &[],
            &[(Section::Entries, b"e2"), (Section::ColdEntries, b"cold2")],
        )
        .unwrap();
        let (_, dir2) = crate::artifact::Artifact::header(&crate::artifact::path(&store, &hash2), &hash2).unwrap();

        let idx = SetIndex {
            version: SET_INDEX_VERSION,
            toolchain: tc,
            manifest_hash: mh,
            modules: vec![
                SetIndexEntry { hash: hash1, header: h1, directory: dir1 },
                SetIndexEntry { hash: hash2, header: h2, directory: dir2 },
            ],
        };
        let bytes = encode_set_index(&idx);
        let path = dir.join("set-index.bin");
        std::fs::write(&path, &bytes).unwrap();
        assert!(set_index_header_matches(&path, &tc, &mh, 2));
        assert!(!set_index_header_matches(&path, &tc, &mh, 3));
        assert!(!set_index_header_matches(&path, &[0u8; 32], &mh, 2));

        let decoded = decode_set_index(&bytes, &tc, &mh, 2).expect("round-trip decode");
        assert_eq!(decoded.version, idx.version);
        assert_eq!(decoded.toolchain, idx.toolchain);
        assert_eq!(decoded.manifest_hash, idx.manifest_hash);
        assert_eq!(decoded.modules.len(), idx.modules.len());
        for (a, b) in decoded.modules.iter().zip(&idx.modules) {
            assert_eq!(a.hash, b.hash);
            assert_eq!(a.header, b.header);
            for sec in [Section::Constants, Section::Entries, Section::ColdEntries] {
                assert_eq!(a.directory.place(sec).ok(), b.directory.place(sec).ok());
            }
        }

        // Reject wrong version, trailing bytes, truncation, invalid origin, and unknown direct-import flags.
        let mut bad_ver = bytes.clone();
        bad_ver[0..4].copy_from_slice(&1u32.to_le_bytes());
        assert!(decode_set_index(&bad_ver, &tc, &mh, 2).is_none());
        let mut trailing = bytes.clone();
        trailing.push(0);
        assert!(decode_set_index(&trailing, &tc, &mh, 2).is_none());
        assert!(decode_set_index(&bytes[..bytes.len() - 1], &tc, &mh, 2).is_none());
        assert!(decode_set_index(&bytes[..40], &tc, &mh, 2).is_none());

        let n_strings = u32::from_le_bytes(bytes[76..80].try_into().unwrap()) as usize;
        let blob_len = u32::from_le_bytes(bytes[80..84].try_into().unwrap()) as usize;
        let entries_start = 84 + blob_len + n_strings * 4;
        let origin0_off = entries_start + 32 + 4;
        assert_eq!(bytes[origin0_off], crate::artifact::Origin::Bootstrap as u8);
        let mut bad_origin = bytes.clone();
        bad_origin[origin0_off] = 3;
        assert!(decode_set_index(&bad_origin, &tc, &mh, 2).is_none());

        // Entry 0: hash(32) + mod_id(4) + origin(1) + base(32) + n_direct(4) + dir1(17 + 1*49).
        let entry1_start = entries_start + 32 + 4 + 1 + 32 + 4 + 17 + 49;
        let flag0_off = entry1_start + 32 + 4 + 1 + 32 + 4 + 4;
        assert_eq!(bytes[flag0_off], 1 | 4); // public | meta
        let mut bad_flags = bytes.clone();
        bad_flags[flag0_off] = 8;
        assert!(decode_set_index(&bad_flags, &tc, &mh, 2).is_none());

        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn set_manifest_matches_dependency_set() {
        use super::*;
        let dir = std::env::temp_dir().join(format!("leap-set-manifest-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let head = dir.join("head.jsonl");
        let parse = dir.join("parse.jsonl");
        std::fs::write(&head, "").unwrap();
        std::fs::write(&parse, "{\"builtin\":{\"inits\":[],\"kinds\":[]}}\n").unwrap();
        let empty_dir = dir.join("empty");
        empty(&head, &parse, &empty_dir);
        let empty_set = DependencySet::load(&empty_dir);
        let base_dir = dir.join("base");
        let layer_dir = dir.join("layered");
        let store = dir.join("store");
        std::fs::create_dir_all(&store).unwrap();
        let write_art = |name: &str, payload: &[u8]| -> Hash {
            let header = Header {
                module: name.into(),
                origin: crate::artifact::Origin::Built,
                base: [0; 32],
                direct: Vec::new(),
            };
            crate::artifact::store(&store, &header, &[], &[(Section::Module, payload)]).unwrap()
        };
        let h1 = write_art("Init.A", b"a");
        let h2 = write_art("Dep.B", b"b");
        DependencySet::write_from_stores(&base_dir, &empty_set, &[store.as_path()], &[("Init.A".into(), h1)], &head, None).unwrap();
        let base_full = DependencySet::load(&base_dir);
        DependencySet::write_from_stores(
            &layer_dir,
            &base_full,
            &[store.as_path()],
            &[("Dep.B".into(), h2)],
            &head,
            Some(Layers::over(&base_full)),
        ).unwrap();

        for d in [&base_dir, &layer_dir] {
            let full = DependencySet::load(d);
            let manifest = SetManifest::load(d);
            assert_eq!(manifest.len(), full.modules.len());
            assert_eq!(manifest.key(), full.key());
            assert_eq!(manifest.toolchain_key(), full.toolchain_key());
            assert_eq!(manifest.layers, full.layers);
            let full_pairs: Vec<(&str, Hash)> = full.modules.iter().map(|m| (m.header.module.as_str(), m.hash)).collect();
            let man_pairs: Vec<(&str, Hash)> = manifest.modules.iter().map(|(n, h)| (n.as_str(), *h)).collect();
            assert_eq!(man_pairs, full_pairs);
        }
        let _ = std::fs::remove_dir_all(&dir);
    }
}
