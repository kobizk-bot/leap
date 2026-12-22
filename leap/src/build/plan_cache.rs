//! A workspace's build plans (`leap build`'s resolver run, `LakeOptions`' `plan`), cached in `.lake/leap/plans` with
//! what the resolver observed outside its process (`lean_rt::prims::io::Observed`): the files it read, the directories
//! it listed, the paths whose metadata it read or resolved, the environment variables it read and the processes it
//! started. An entry serves a later run of the same [`key`] while each of those observations gives what it gave right
//! after the run that made the entry ([`Snapshot`]); the key covers what the resolver is given: its build, the
//! binary that runs it (its build identity and path), the workspace's directory, the toolchain's installation and the
//! targets.
//!
//! The resolver reads a workspace module's source for its header alone (`LakeOptions`' `visit`, `Lean.parseImports'`),
//! which the plan records: the snapshot holds that header, so that an edit below a module's header keeps the plan. A
//! process's output is the resolver's input too: the snapshot holds the exit status and output of Git's queries of a
//! repository ([`is_query`]), which a lookup runs again; a run that started any other process is not cached.
//!
//! A read file whose size, modification time and inode are those the snapshot recorded ([`Stamp`]) holds what it held
//! then, as Lake's and Git's checks of a file take it, unless it was modified within [`RACY`] of the snapshot, when a
//! later write in the same clock tick could keep its time: a lookup reads only the files whose stamps differ.
use super::plan::Plan;
use lean_rt::prims::io::{Observed, Spawn};
use serde::{Deserialize, Serialize};
use std::cell::RefCell;
use std::collections::{HashMap, HashSet};
use std::fs::File;
use std::marker::PhantomData;
use std::path::{Path, PathBuf};
use std::sync::{Arc, Mutex};
use std::sync::atomic::{AtomicU64, Ordering};

/// How many entries a workspace keeps: the most recently used.
const KEEP: usize = 8;

/// How many logical rows a single keyed cache entry keeps: the most recently written.
const MAX_KEYED_ROWS: usize = 256;

/// Monotonic per-process sequence so concurrent threads in one process never share staging paths.
static STAGING_SEQ: AtomicU64 = AtomicU64::new(0);

fn unique_suffix() -> String {
    format!("{}-{}", std::process::id(), STAGING_SEQ.fetch_add(1, Ordering::Relaxed))
}

/// Advisory lock on `dir/.lock` (`LOCK_SH` or `LOCK_EX`), retrying on `EINTR`.
/// Each call opens a fresh file description so `flock` serializes both threads and processes.
fn lock_dir(dir: &Path, exclusive: bool) -> std::io::Result<File> {
    std::fs::create_dir_all(dir)?;
    let file = File::options().read(true).write(true).create(true).truncate(false).open(dir.join(".lock"))?;
    loop {
        match if exclusive { file.lock() } else { file.lock_shared() } {
            Ok(()) => return Ok(file),
            Err(e) if e.kind() == std::io::ErrorKind::Interrupted => continue,
            Err(e) => return Err(e),
        }
    }
}

fn is_entry_key(name: &str) -> bool {
    name.len() == 32 && name.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))
}

/// Finalized entries exclude `.lock` and concurrent writers' `*.tmp-*` staging directories.
fn is_entry_name(path: &Path) -> bool {
    path.file_name().and_then(|n| n.to_str()).is_some_and(is_entry_key)
}

/// The target-independent portion of [`key`]: identifies the build, resolver, binary, workspace, and toolchain.
pub fn context_key(resolver: &Path, app: &Path, dir: &Path, prefix: &Path) -> String {
    let mut h = blake3::Hasher::new();
    h.update(env!("LEAP_BUILD_ID").as_bytes());
    for part in [resolver.as_os_str(), app.as_os_str(), dir.as_os_str(), prefix.as_os_str()] {
        h.update(part.as_encoded_bytes()).update(b"\0");
    }
    h.finalize().to_hex()[..32].to_owned()
}

/// The key of the plan of `targets` the resolver `resolver` (its set's directory, named by its key) makes run by this
/// binary as `app` in the workspace `dir` with the toolchain installed at `prefix`.
pub fn key(resolver: &Path, app: &Path, dir: &Path, prefix: &Path, targets: &[String]) -> String {
    let mut h = blake3::Hasher::new();
    h.update(env!("LEAP_BUILD_ID").as_bytes());
    for part in [resolver.as_os_str(), app.as_os_str(), dir.as_os_str(), prefix.as_os_str()] {
        h.update(part.as_encoded_bytes()).update(b"\0");
    }
    for t in targets {
        h.update(t.as_bytes()).update(b"\0");
    }
    h.finalize().to_hex()[..32].to_owned()
}

/// How long before a snapshot a file's modification makes its stamp ([`Stamp`]) no evidence of its contents, in
/// nanoseconds.
const RACY: i64 = 2_000_000_000;

/// A file's size, modification time (nanoseconds since the epoch) and device and inode numbers.
#[derive(Serialize, Deserialize, PartialEq, Eq, Debug, Clone, Copy)]
pub(crate) struct Stamp {
    len: u64,
    modified: i64,
    dev: u64,
    ino: u64,
}

impl Stamp {
    /// Whether the stamp, taken at `taken` (nanoseconds since the epoch), is evidence of its file's contents: the file
    /// was modified before [`RACY`] of it.
    pub(crate) fn settled(&self, taken: i64) -> bool {
        self.modified < taken - RACY
    }

    /// Raw fields `(len, modified_ns, dev, ino)` for persisting file-input stamps.
    pub(crate) fn parts(&self) -> (u64, i64, u64, u64) {
        (self.len, self.modified, self.dev, self.ino)
    }

    /// Reconstruct a [`Stamp`] from its raw persisted fields `(len, modified_ns, dev, ino)`.
    pub(crate) fn from_parts(len: u64, modified: i64, dev: u64, ino: u64) -> Self {
        Self { len, modified, dev, ino }
    }

    /// Whether this stamp matches the recorded raw fields.
    pub(crate) fn matches(&self, len: u64, modified: i64, dev: u64, ino: u64) -> bool {
        self.len == len && self.modified == modified && self.dev == dev && self.ino == ino
    }
}

fn stamp_from_meta(m: &std::fs::Metadata) -> Stamp {
    use std::os::unix::fs::MetadataExt;
    Stamp { len: m.len(), modified: m.mtime() * 1_000_000_000 + m.mtime_nsec(), dev: m.dev(), ino: m.ino() }
}

pub(crate) fn stamp(path: &Path) -> Option<Stamp> {
    Some(stamp_from_meta(&std::fs::metadata(path).ok()?))
}

/// Like [`stamp`], but via `lstat` (does not follow a trailing symlink).
pub(crate) fn lstat_stamp(path: &Path) -> Option<Stamp> {
    Some(stamp_from_meta(&std::fs::symlink_metadata(path).ok()?))
}

/// `(lstat, stat)` stamps for a regular file (following symlinks for `stat`, requiring `stat.is_file()`).
/// Returns `None` if `path` is missing, a directory, or a dangling symlink.
pub(crate) fn file_stamps(path: &Path) -> Option<(Stamp, Stamp)> {
    let lm = std::fs::symlink_metadata(path).ok()?;
    let lstat = stamp_from_meta(&lm);
    if !lm.file_type().is_symlink() {
        return lm.is_file().then_some((lstat, lstat));
    }
    let m = std::fs::metadata(path).ok()?;
    if !m.is_file() {
        return None;
    }
    Some((lstat, stamp_from_meta(&m)))
}

/// The current time in nanoseconds since the epoch.
pub(crate) fn now() -> i64 {
    let t = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).expect("a time after the epoch");
    i64::try_from(t.as_nanos()).expect("a time before 2262")
}

/// What each observation of a resolver's run gives, in the order of its [`Observed`], with the read files' stamps
/// when it was taken (`taken`), which the comparison of two snapshots ([`Snapshot::same`]) leaves out.
///
/// Binary layout (`CACHE_BIN_FILE`):
/// `[8B CACHE_BIN_MAGIC][u32 meta_len][CacheMetaBin][u32 read_len][Vec<Content>][u32 plan_len][PlanBin]`.
/// Splitting out `Vec<Content>` and `PlanBin` lets settled cache hits avoid deserializing recorded headers/hashes
/// when stamps match and overlap `PlanBin` deserialization with filesystem and Git validation.
const CACHE_BIN_MAGIC: &[u8; 8] = b"LPCB0005";
const CACHE_BIN_FILE: &str = "cache.bin";
const CACHE_BIN_MIN_MODULES: usize = 32;

#[derive(Serialize, Deserialize)]
struct ObservedBin {
    read: Vec<PathBuf>,
    listed: Vec<PathBuf>,
    stat: Vec<PathBuf>,
    lstat: Vec<PathBuf>,
    real: Vec<PathBuf>,
    env: Vec<String>,
    spawned: Vec<Spawn>,
}

impl ObservedBin {
    fn from_observed(obs: &Observed) -> Self {
        Self {
            read: obs.read.iter().cloned().collect(),
            listed: obs.listed.iter().cloned().collect(),
            stat: obs.stat.iter().cloned().collect(),
            lstat: obs.lstat.iter().cloned().collect(),
            real: obs.real.iter().cloned().collect(),
            env: obs.env.iter().cloned().collect(),
            spawned: obs.spawned.clone(),
        }
    }

    fn from_observed_owned(obs: Observed) -> Self {
        Self {
            read: obs.read.into_iter().collect(),
            listed: obs.listed.into_iter().collect(),
            stat: obs.stat.into_iter().collect(),
            lstat: obs.lstat.into_iter().collect(),
            real: obs.real.into_iter().collect(),
            env: obs.env.into_iter().collect(),
            spawned: obs.spawned,
        }
    }

    fn into_observed(self) -> Observed {
        Observed {
            read: self.read.into_iter().collect(),
            listed: self.listed.into_iter().collect(),
            stat: self.stat.into_iter().collect(),
            lstat: self.lstat.into_iter().collect(),
            real: self.real.into_iter().collect(),
            env: self.env.into_iter().collect(),
            spawned: self.spawned,
            ..Observed::default()
        }
    }
}

#[derive(Serialize, Deserialize, Clone, Copy)]
enum ReadStamp {
    Stamp(Stamp),
    Missing,
    Unsettled,
}

#[derive(Serialize, Deserialize)]
enum RealRec {
    SameAsPath,
    Other(Option<PathBuf>),
}

impl RealRec {
    fn from_pair(path: &Path, rec: &Option<PathBuf>) -> Self {
        if rec.as_deref() == Some(path) {
            Self::SameAsPath
        } else {
            Self::Other(rec.clone())
        }
    }

    fn as_path<'a>(&'a self, path: &'a Path) -> Option<&'a Path> {
        match self {
            Self::SameAsPath => Some(path),
            Self::Other(opt) => opt.as_deref(),
        }
    }

    fn to_option(&self, path: &Path) -> Option<PathBuf> {
        self.as_path(path).map(Path::to_path_buf)
    }
}

#[derive(Serialize, Deserialize)]
struct SnapshotMetaBin {
    taken: i64,
    settled: bool,
    read_stamps: Vec<ReadStamp>,
    listed: Vec<Option<String>>,
    stat: Vec<Kind>,
    lstat: Vec<Kind>,
    real: Vec<RealRec>,
    env: Vec<Option<String>>,
    spawned: Vec<(Option<i32>, String)>,
}

impl SnapshotMetaBin {
    fn from_snapshot(obs: &ObservedBin, snapshot: &Snapshot) -> Option<Self> {
        if snapshot.stamps.len() != obs.read.len()
            || snapshot.read.len() != obs.read.len()
            || snapshot.listed.len() != obs.listed.len()
            || snapshot.stat.len() != obs.stat.len()
            || snapshot.lstat.len() != obs.lstat.len()
            || snapshot.real.len() != obs.real.len()
            || snapshot.env.len() != obs.env.len()
            || snapshot.spawned.len() != obs.spawned.len()
        {
            return None;
        }
        let read_stamps = snapshot
            .stamps
            .iter()
            .zip(&snapshot.read)
            .map(|(st, c)| match (st, c) {
                (Some(s), _) => ReadStamp::Stamp(*s),
                (None, Content::Kind(Kind::Missing)) => ReadStamp::Missing,
                (None, _) => ReadStamp::Unsettled,
            })
            .collect();
        let real = obs
            .real
            .iter()
            .zip(&snapshot.real)
            .map(|(p, r)| RealRec::from_pair(p, r))
            .collect();
        Some(Self {
            taken: snapshot.taken,
            settled: snapshot.settled(),
            read_stamps,
            listed: snapshot.listed.clone(),
            stat: snapshot.stat.clone(),
            lstat: snapshot.lstat.clone(),
            real,
            env: snapshot.env.clone(),
            spawned: snapshot.spawned.clone(),
        })
    }

    fn matches_obs_lens(&self, obs: &ObservedBin) -> bool {
        self.read_stamps.len() == obs.read.len()
            && self.listed.len() == obs.listed.len()
            && self.stat.len() == obs.stat.len()
            && self.lstat.len() == obs.lstat.len()
            && self.real.len() == obs.real.len()
            && self.env.len() == obs.env.len()
            && self.spawned.len() == obs.spawned.len()
    }

    fn into_snapshot(self, real_paths: &[PathBuf], read: Vec<Content>) -> Snapshot {
        let stamps = self
            .read_stamps
            .into_iter()
            .map(|rs| match rs {
                ReadStamp::Stamp(s) => Some(s),
                ReadStamp::Missing | ReadStamp::Unsettled => None,
            })
            .collect();
        let real = real_paths
            .iter()
            .zip(&self.real)
            .map(|(p, r)| r.to_option(p))
            .collect();
        Snapshot {
            taken: self.taken,
            stamps,
            read,
            listed: self.listed,
            stat: self.stat,
            lstat: self.lstat,
            real,
            env: self.env,
            spawned: self.spawned,
        }
    }
}

#[derive(Serialize, Deserialize)]
struct CacheMetaBin {
    observed_stamp: Stamp,
    snapshot_stamp: Stamp,
    plan_stamp: Stamp,
    plan_hash: [u8; 32],
    observed: ObservedBin,
    snapshot: SnapshotMetaBin,
}

struct RawCacheBin {
    bytes: Vec<u8>,
    meta: CacheMetaBin,
    read_range: std::ops::Range<usize>,
    plan_range: std::ops::Range<usize>,
    stamps: (Stamp, Stamp, Stamp),
}

impl RawCacheBin {
    fn deserialize_plan(&self) -> Option<Plan> {
        let pb: super::plan::PlanBin = bincode::deserialize(&self.bytes[self.plan_range.clone()]).ok()?;
        pb.into_plan().ok()
    }

    fn into_full_parts(self) -> Option<(Observed, Snapshot, Plan, [u8; 32], (Stamp, Stamp, Stamp))> {
        let read: Vec<Content> = bincode::deserialize(&self.bytes[self.read_range.clone()]).ok()?;
        if read.len() != self.meta.observed.read.len() {
            return None;
        }
        let plan = self.deserialize_plan()?;
        let snapshot = self.meta.snapshot.into_snapshot(&self.meta.observed.real, read);
        let observed = self.meta.observed.into_observed();
        Some((observed, snapshot, plan, self.meta.plan_hash, self.stamps))
    }
}

fn read_section(bytes: &[u8], pos: &mut usize) -> Option<std::ops::Range<usize>> {
    let len_end = pos.checked_add(4)?;
    let len_bytes: [u8; 4] = bytes.get(*pos..len_end)?.try_into().ok()?;
    let len = u32::from_le_bytes(len_bytes) as usize;
    let start = len_end;
    let end = start.checked_add(len)?;
    if end > bytes.len() {
        return None;
    }
    *pos = end;
    Some(start..end)
}

fn entry_json_stamps(entry: &Path) -> Option<(Stamp, Stamp, Stamp)> {
    Some((
        stamp(&entry.join("observed.json"))?,
        stamp(&entry.join("snapshot.json"))?,
        stamp(&entry.join("plan.json"))?,
    ))
}

fn read_cache_bin_raw(entry: &Path) -> Option<RawCacheBin> {
    let bytes = std::fs::read(entry.join(CACHE_BIN_FILE)).ok()?;
    let stamps = entry_json_stamps(entry)?;
    let (obs_s, snap_s, plan_s) = stamps;
    if !bytes.starts_with(CACHE_BIN_MAGIC) {
        return None;
    }
    let mut pos = CACHE_BIN_MAGIC.len();
    let meta_range = read_section(&bytes, &mut pos)?;
    let read_range = read_section(&bytes, &mut pos)?;
    let plan_range = read_section(&bytes, &mut pos)?;
    if pos != bytes.len() {
        return None;
    }
    let meta: CacheMetaBin = bincode::deserialize(&bytes[meta_range]).ok()?;
    if meta.observed_stamp != obs_s || meta.snapshot_stamp != snap_s || meta.plan_stamp != plan_s {
        return None;
    }
    if !meta.snapshot.matches_obs_lens(&meta.observed) {
        return None;
    }
    Some(RawCacheBin { bytes, meta, read_range, plan_range, stamps })
}

fn write_cache_bin_parts(
    entry: &Path,
    observed: ObservedBin,
    snapshot_meta: SnapshotMetaBin,
    read_contents: &[Content],
    plan: &Plan,
    plan_hash: [u8; 32],
) {
    if plan.modules.len() < CACHE_BIN_MIN_MODULES || !snapshot_meta.matches_obs_lens(&observed) {
        return;
    }
    let Some((observed_stamp, snapshot_stamp, plan_stamp)) = entry_json_stamps(entry) else {
        return;
    };
    let meta = CacheMetaBin {
        observed_stamp,
        snapshot_stamp,
        plan_stamp,
        plan_hash,
        observed,
        snapshot: snapshot_meta,
    };
    let Ok(meta_bytes) = bincode::serialize(&meta) else { return };
    let Ok(read_bytes) = bincode::serialize(read_contents) else { return };
    let Ok(plan_bytes) = bincode::serialize(&super::plan::PlanBin::from_plan(plan)) else { return };
    let (Ok(meta_len), Ok(read_len), Ok(plan_len)) = (
        u32::try_from(meta_bytes.len()),
        u32::try_from(read_bytes.len()),
        u32::try_from(plan_bytes.len()),
    ) else {
        return;
    };
    let mut out = Vec::with_capacity(
        CACHE_BIN_MAGIC.len() + 12 + meta_bytes.len() + read_bytes.len() + plan_bytes.len(),
    );
    out.extend_from_slice(CACHE_BIN_MAGIC);
    out.extend_from_slice(&meta_len.to_le_bytes());
    out.extend_from_slice(&meta_bytes);
    out.extend_from_slice(&read_len.to_le_bytes());
    out.extend_from_slice(&read_bytes);
    out.extend_from_slice(&plan_len.to_le_bytes());
    out.extend_from_slice(&plan_bytes);
    let staging = entry.join(format!("{CACHE_BIN_FILE}.tmp-{}", unique_suffix()));
    if std::fs::write(&staging, &out).is_ok() {
        if std::fs::rename(&staging, entry.join(CACHE_BIN_FILE)).is_err() {
            let _ = std::fs::remove_file(&staging);
        }
    } else {
        let _ = std::fs::remove_file(&staging);
    }
}

fn write_cache_bin(entry: &Path, observed: &Observed, snapshot: &Snapshot, plan: &Plan, plan_hash: [u8; 32]) {
    if plan.modules.len() < CACHE_BIN_MIN_MODULES {
        return;
    }
    let obs_bin = ObservedBin::from_observed(observed);
    let Some(snap_meta) = SnapshotMetaBin::from_snapshot(&obs_bin, snapshot) else { return };
    write_cache_bin_parts(entry, obs_bin, snap_meta, &snapshot.read, plan, plan_hash);
}

#[derive(Serialize, Deserialize, Debug, Clone)]
pub struct Snapshot {
    taken: i64,
    stamps: Vec<Option<Stamp>>,
    read: Vec<Content>,
    /// The directory's entries, hashed in order of name, or none when it lists nothing.
    listed: Vec<Option<String>>,
    stat: Vec<Kind>,
    lstat: Vec<Kind>,
    real: Vec<Option<PathBuf>>,
    env: Vec<Option<String>>,
    /// Each query's exit status (none when it did not start or a signal ended it) and the hash of its output.
    spawned: Vec<(Option<i32>, String)>,
}

impl Snapshot {
    /// Whether each read file's stamp, the files there were, is evidence of its contents: modified before [`RACY`] of
    /// the snapshot.
    fn settled(&self) -> bool {
        self.stamps.len() == self.read.len()
            && self.stamps.iter().zip(&self.read).all(|(s, c)| match (s, c) {
                (Some(s), _) => s.settled(self.taken),
                (None, Content::Hash(_) | Content::Header(_)) => false,
                (None, Content::Kind(_)) => true,
            })
    }

    /// Whether the observations give the same in both.
    fn same(&self, other: &Snapshot) -> bool {
        self.read == other.read && self.listed == other.listed && self.stat == other.stat && self.lstat == other.lstat
            && self.real == other.real && self.env == other.env && self.spawned == other.spawned
    }

}

/// Pre-captured observations collected at point-of-use during workspace resolution and header scanning,
/// consumed by [`snapshot_captured`] without re-reading disk.
#[derive(Default)]
pub(crate) struct CapturedObs {
    pub(crate) read: rustc_hash::FxHashMap<PathBuf, CapturedRead>,
    pub(crate) listed: rustc_hash::FxHashMap<PathBuf, Option<String>>,
    pub(crate) stat: rustc_hash::FxHashMap<PathBuf, Kind>,
    pub(crate) lstat: rustc_hash::FxHashMap<PathBuf, Kind>,
    pub(crate) real: rustc_hash::FxHashMap<PathBuf, Option<PathBuf>>,
}

fn kind_from_tag(tag: u8) -> Kind {
    match tag {
        0 => Kind::Missing,
        1 => Kind::File,
        2 => Kind::Dir,
        3 => Kind::Symlink,
        _ => Kind::Other,
    }
}

/// Build a [`Snapshot`] purely from the point-of-use values captured in `o.captured` by `lean-rt` during a
/// resolver run (`LakeOptions`), never re-reading files, stats, directory listings, symlinks, or env vars from disk.
/// Returns `None` if capture was incomplete, any unstripped path changed between repeated observations in the same
/// run, any non-query process was spawned, any `given` env override disagrees with what the resolver observed, or any
/// entry in `o` lacks a captured value.
pub(crate) fn snapshot_from_observed(o: &Observed, given: &[(&str, String)]) -> Option<Snapshot> {
    let cap = &o.captured;
    if cap.incomplete || !cap.changed_paths.is_empty() || !o.spawned.iter().all(is_query) {
        return None;
    }
    let mut stamps = Vec::with_capacity(o.read.len());
    let mut read = Vec::with_capacity(o.read.len());
    for p in &o.read {
        let (st, content) = cap.read.get(p)?;
        stamps.push(st.map(|s| Stamp { len: s.len, modified: s.modified, dev: s.dev, ino: s.ino }));
        read.push(match content {
            lean_rt::prims::io::CapturedReadContent::Hash(h) => Content::Hash(h.clone()),
            lean_rt::prims::io::CapturedReadContent::Kind(k) => Content::Kind(kind_from_tag(*k)),
        });
    }
    let mut listed = Vec::with_capacity(o.listed.len());
    for d in &o.listed {
        listed.push(cap.listed.get(d)?.clone());
    }
    let mut stat = Vec::with_capacity(o.stat.len());
    for p in &o.stat {
        stat.push(kind_from_tag(*cap.stat.get(p)?));
    }
    let mut lstat = Vec::with_capacity(o.lstat.len());
    for p in &o.lstat {
        lstat.push(kind_from_tag(*cap.lstat.get(p)?));
    }
    let mut real = Vec::with_capacity(o.real.len());
    for p in &o.real {
        real.push(cap.real.get(p)?.clone());
    }
    let mut env = Vec::with_capacity(o.env.len());
    for n in &o.env {
        let v = cap.env.get(n)?;
        if let Some((_, gv)) = given.iter().find(|(k, _)| k == n)
            && v.as_deref() != Some(gv.as_str())
        {
            return None;
        }
        env.push(v.clone());
    }
    if cap.spawned.len() != o.spawned.len() {
        return None;
    }
    let mut spawned = Vec::with_capacity(o.spawned.len());
    for entry in &cap.spawned {
        spawned.push(entry.clone()?);
    }
    let taken = if cap.taken != 0 { cap.taken } else { now() };
    Some(Snapshot { taken, stamps, read, listed, stat, lstat, real, env, spawned })
}

/// Captures exact filesystem, environment, and git-query observations as a pure-Rust resolver performs them,
/// producing an [`Observed`] and consistent [`Snapshot`] without re-reading disk after resolution.
pub(crate) struct ObservedRecorder {
    obs: Observed,
    taken: i64,
    inconsistent: bool,
    read: rustc_hash::FxHashMap<PathBuf, CapturedRead>,
    stat: rustc_hash::FxHashMap<PathBuf, Kind>,
    lstat: rustc_hash::FxHashMap<PathBuf, Kind>,
    real: rustc_hash::FxHashMap<PathBuf, Option<PathBuf>>,
    env: rustc_hash::FxHashMap<String, Option<String>>,
    spawned_out: Vec<(Option<i32>, String)>,
}

impl ObservedRecorder {
    pub(crate) fn new() -> Self {
        Self {
            obs: Observed::default(),
            taken: now(),
            inconsistent: false,
            read: rustc_hash::FxHashMap::default(),
            stat: rustc_hash::FxHashMap::default(),
            lstat: rustc_hash::FxHashMap::default(),
            real: rustc_hash::FxHashMap::default(),
            env: rustc_hash::FxHashMap::default(),
            spawned_out: Vec::new(),
        }
    }

    fn record_read(&mut self, abs: PathBuf, cap: CapturedRead) {
        if let Some(prev) = self.read.get(&abs) {
            if prev.content != cap.content {
                self.inconsistent = true;
            }
        } else {
            self.read.insert(abs, cap);
        }
    }

    fn record_stat(&mut self, abs: PathBuf, k: Kind) {
        if let Some(&prev) = self.stat.get(&abs) {
            if prev != k {
                self.inconsistent = true;
            }
        } else {
            self.stat.insert(abs, k);
        }
    }

    fn record_lstat(&mut self, abs: PathBuf, k: Kind) {
        if let Some(&prev) = self.lstat.get(&abs) {
            if prev != k {
                self.inconsistent = true;
            }
        } else {
            self.lstat.insert(abs, k);
        }
    }

    fn record_real(&mut self, abs: PathBuf, r: Option<PathBuf>) {
        if let Some(prev) = self.real.get(&abs) {
            if prev != &r {
                self.inconsistent = true;
            }
        } else {
            self.real.insert(abs, r);
        }
    }

    pub(crate) fn get_env(&mut self, key: &str) -> Option<String> {
        let val = std::env::var(key).ok();
        let k = key.to_owned();
        self.obs.env.insert(k.clone());
        if let Some(prev) = self.env.get(&k) {
            if prev != &val {
                self.inconsistent = true;
            }
        } else {
            self.env.insert(k, val.clone());
        }
        val
    }

    pub(crate) fn read_bytes(&mut self, path: &Path) -> Option<Vec<u8>> {
        let abs = std::path::absolute(path).unwrap_or_else(|_| path.to_path_buf());
        let s1 = stamp(&abs);
        let res = std::fs::read(&abs);
        let s2 = stamp(&abs);
        let (out, cap, st_kind) = match res {
            Ok(bytes) => {
                let hash = blake3::hash(&bytes).to_hex().to_string();
                let cap = CapturedRead { stamp: if s1 == s2 { s1 } else { None }, content: Content::Hash(hash) };
                (Some(bytes), cap, Kind::File)
            }
            Err(_) => {
                let k = kind(std::fs::metadata(&abs));
                let cap = CapturedRead { stamp: if s1 == s2 { s1 } else { None }, content: Content::Kind(k) };
                (None, cap, k)
            }
        };
        if s1 != s2 {
            self.inconsistent = true;
        }
        self.obs.read.insert(abs.clone());
        self.obs.stat.insert(abs.clone());
        self.record_read(abs.clone(), cap);
        self.record_stat(abs, st_kind);
        out
    }

    pub(crate) fn read_string(&mut self, path: &Path) -> Option<String> {
        let bytes = self.read_bytes(path)?;
        String::from_utf8(bytes).ok()
    }

    pub(crate) fn path_exists(&mut self, path: &Path) -> bool {
        let abs = std::path::absolute(path).unwrap_or_else(|_| path.to_path_buf());
        let st = kind(std::fs::metadata(&abs));
        let lst = kind(std::fs::symlink_metadata(&abs));
        self.obs.stat.insert(abs.clone());
        self.obs.lstat.insert(abs.clone());
        self.record_stat(abs.clone(), st);
        self.record_lstat(abs, lst);
        st != Kind::Missing
    }

    pub(crate) fn canonicalize(&mut self, path: &Path) -> Option<PathBuf> {
        let abs = std::path::absolute(path).unwrap_or_else(|_| path.to_path_buf());
        let real = std::fs::canonicalize(&abs).ok();
        let st = kind(std::fs::metadata(&abs));
        let lst = kind(std::fs::symlink_metadata(&abs));
        if real.is_some() != (st != Kind::Missing) {
            self.inconsistent = true;
        }
        self.obs.real.insert(abs.clone());
        self.obs.stat.insert(abs.clone());
        self.obs.lstat.insert(abs.clone());
        self.record_real(abs.clone(), real.clone());
        self.record_stat(abs.clone(), st);
        self.record_lstat(abs, lst);
        real
    }

    pub(crate) fn record_spawn(&mut self, spawn: Spawn, status: Option<i32>, stdout_bytes: &[u8]) {
        self.obs.spawned.push(spawn);
        self.spawned_out.push((status, blake3::hash(stdout_bytes).to_hex().to_string()));
    }

    pub(crate) fn into_parts(self, given: &[(&str, String)]) -> (Observed, Option<Snapshot>) {
        if self.inconsistent || !self.obs.spawned.iter().all(is_query) {
            return (self.obs, None);
        }
        let mut stamps = Vec::with_capacity(self.obs.read.len());
        let mut read = Vec::with_capacity(self.obs.read.len());
        for p in &self.obs.read {
            let Some(cap) = self.read.get(p) else { return (self.obs, None) };
            stamps.push(cap.stamp);
            read.push(cap.content.clone());
        }
        let mut stat = Vec::with_capacity(self.obs.stat.len());
        for p in &self.obs.stat {
            let Some(&k) = self.stat.get(p) else { return (self.obs, None) };
            stat.push(k);
        }
        let mut lstat = Vec::with_capacity(self.obs.lstat.len());
        for p in &self.obs.lstat {
            let Some(&k) = self.lstat.get(p) else { return (self.obs, None) };
            lstat.push(k);
        }
        let mut real = Vec::with_capacity(self.obs.real.len());
        for p in &self.obs.real {
            let Some(r) = self.real.get(p) else { return (self.obs, None) };
            real.push(r.clone());
        }
        let mut env = Vec::with_capacity(self.obs.env.len());
        for n in &self.obs.env {
            let Some(v) = self.env.get(n) else { return (self.obs, None) };
            if let Some((_, gv)) = given.iter().find(|(k, _)| k == n)
                && v.as_deref() != Some(gv.as_str())
            {
                return (self.obs, None);
            }
            env.push(v.clone());
        }
        let snap = Snapshot {
            taken: self.taken,
            stamps,
            read,
            listed: Vec::new(),
            stat,
            lstat,
            real,
            env,
            spawned: self.spawned_out,
        };
        (self.obs, Some(snap))
    }
}

/// Canonical directory-entry digest shared by `plan_cache` snapshots and `plan` glob walks.
pub(crate) fn hash_dir_entries(names: &mut [std::ffi::OsString]) -> String {
    names.sort();
    let mut h = blake3::Hasher::new();
    for n in names.iter() {
        h.update(n.as_encoded_bytes()).update(b"\0");
    }
    h.finalize().to_hex().to_string()
}

/// What a read file holds: its bytes' hash, the header of a workspace module's source, or no file's contents.
#[derive(Serialize, Deserialize, PartialEq, Debug, Clone)]
pub(crate) enum Content {
    Hash(String),
    Header(String),
    Kind(Kind),
}

#[derive(Serialize, Deserialize, PartialEq, Debug, Clone, Copy)]
pub(crate) enum Kind {
    Missing,
    File,
    Dir,
    Symlink,
    Other,
}

/// A file observation captured at the moment a [`Plan`] was resolved from it, so the plan cache records the exact
/// content that produced the plan instead of re-reading a file that may have changed concurrently.
#[derive(Debug, Clone)]
pub(crate) struct CapturedRead {
    pub(crate) stamp: Option<Stamp>,
    pub(crate) content: Content,
}

pub(crate) fn path_kind(path: &Path) -> Kind {
    kind(std::fs::metadata(path))
}

fn kind(m: std::io::Result<std::fs::Metadata>) -> Kind {
    match m {
        Err(_) => Kind::Missing,
        Ok(m) if m.is_file() => Kind::File,
        Ok(m) if m.is_dir() => Kind::Dir,
        Ok(m) if m.is_symlink() => Kind::Symlink,
        Ok(_) => Kind::Other,
    }
}

/// Whether the process `s` is a query of Git's that reads a repository and changes nothing: what the resolver runs
/// to compare a dependency's checkout with the manifest (Lake's `GitRepo`: its revision, its remote and whether its
/// working tree differs from it).
fn is_query(s: &Spawn) -> bool {
    let args: Vec<&str> = s.args.iter().map(String::as_str).collect();
    s.cmd == "git" && match args.as_slice() {
        ["rev-parse", ..] | ["remote", "get-url", ..] => true,
        ["diff", "--exit-code", rest @ ..] => !rest.iter().any(|a| a.starts_with("--output")),
        _ => false,
    }
}

#[derive(PartialEq, Eq, Hash, Clone)]
struct SpawnKey {
    cmd: String,
    args: Vec<String>,
    cwd: PathBuf,
    env: Vec<(String, Option<String>)>,
    inherit_env: bool,
    capture_stdout: bool,
}

impl SpawnKey {
    fn of(s: &Spawn) -> Self {
        Self {
            cmd: s.cmd.clone(),
            args: s.args.clone(),
            cwd: s.cwd.clone(),
            env: s.env.clone(),
            inherit_env: s.inherit_env,
            capture_stdout: s.capture_stdout,
        }
    }
}

#[derive(Default)]
struct QueryCacheState {
    epoch: u64,
    entries: HashMap<SpawnKey, (Option<i32>, String)>,
}

#[derive(Default)]
struct ThreadQueryScope {
    depth: usize,
    cache: Option<Arc<Mutex<QueryCacheState>>>,
}

thread_local! {
    static QUERY_CACHE: RefCell<ThreadQueryScope> = RefCell::new(ThreadQueryScope::default());
}

fn current_query_cache() -> Option<Arc<Mutex<QueryCacheState>>> {
    QUERY_CACHE.with(|cell| cell.borrow().cache.clone())
}

/// Thread-scoped memoization of read-only Git queries ([`run_query`]) across the plan, catalog, and `natives-check`
/// cache lookups of one CLI command. Cleared on [`invalidate_query_cache`] and when the thread's last scope drops.
/// Isolated per thread so concurrent commands or tests never share cached query answers.
pub struct QueryScope(PhantomData<*const ()>);

impl QueryScope {
    pub fn enter() -> Self {
        QUERY_CACHE.with(|cell| {
            let mut scope = cell.borrow_mut();
            if scope.depth == 0 {
                scope.cache = Some(Arc::new(Mutex::new(QueryCacheState::default())));
            }
            scope.depth += 1;
        });
        Self(PhantomData)
    }
}

impl Drop for QueryScope {
    fn drop(&mut self) {
        QUERY_CACHE.with(|cell| {
            let mut scope = cell.borrow_mut();
            scope.depth = scope.depth.saturating_sub(1);
            if scope.depth == 0
                && let Some(cache) = scope.cache.take()
            {
                let mut guard = cache.lock().unwrap_or_else(|e| e.into_inner());
                guard.entries.clear();
                guard.epoch = guard.epoch.wrapping_add(1);
            }
        });
    }
}

/// Discard memoized read-only Git query results for the current thread (called around subprocesses that may mutate
/// the workspace).
pub fn invalidate_query_cache() {
    if let Some(cache) = current_query_cache() {
        let mut guard = cache.lock().unwrap_or_else(|e| e.into_inner());
        guard.entries.clear();
        guard.epoch = guard.epoch.wrapping_add(1);
    }
}

/// Query `s` run again as the resolver ran it: its exit status and the hash of its output.
fn run_query(s: &Spawn, cache: Option<&Mutex<QueryCacheState>>) -> (Option<i32>, String) {
    let cached_key = if let Some(cache) = cache {
        let guard = cache.lock().unwrap_or_else(|e| e.into_inner());
        let key = SpawnKey::of(s);
        if let Some(hit) = guard.entries.get(&key) {
            return hit.clone();
        }
        Some((key, guard.epoch))
    } else {
        None
    };
    let mut c = std::process::Command::new(&s.cmd);
    c.args(&s.args).current_dir(&s.cwd).stdin(std::process::Stdio::null()).stderr(std::process::Stdio::null());
    if !s.inherit_env {
        c.env_clear();
    }
    for (name, value) in &s.env {
        match value {
            Some(v) => c.env(name, v),
            None => c.env_remove(name),
        };
    }
    let res = if s.capture_stdout {
        match c.output() {
            Ok(out) => (out.status.code(), blake3::hash(&out.stdout).to_hex().to_string()),
            Err(_) => (None, String::new()),
        }
    } else {
        c.stdout(std::process::Stdio::null());
        match c.status() {
            Ok(st) => (st.code(), String::new()),
            Err(_) => (None, String::new()),
        }
    };
    if let (Some(cache), Some((key, epoch))) = (cache, cached_key) {
        let mut guard = cache.lock().unwrap_or_else(|e| e.into_inner());
        if guard.epoch == epoch {
            guard.entries.insert(key, res.clone());
        }
    }
    res
}

fn split_normal(p: &Path) -> Option<(&Path, &std::ffi::OsStr, bool)> {
    use std::path::Component;
    let bytes = p.as_os_str().as_encoded_bytes();
    let must_be_dir = bytes.ends_with(b"/") || bytes.ends_with(b"/.");
    let mut comps = p.components();
    let last = comps.next_back()?;
    let Component::Normal(name) = last else { return None };
    let parent = comps.as_path();
    if parent.as_os_str().is_empty() {
        return None;
    }
    Some((parent, name, must_be_dir))
}

/// Whether `path` equals `dir.join(name)` byte-for-byte without allocating, assuming `dir` is canonical
/// (no trailing `/` unless `"/"`) and `name` is a single normal path component.
fn equals_join(path: &Path, dir: &Path, name: &std::ffi::OsStr) -> bool {
    let pb = path.as_os_str().as_encoded_bytes();
    let db = dir.as_os_str().as_encoded_bytes();
    let nb = name.as_encoded_bytes();
    if db == b"/" {
        pb.len() == 1 + nb.len() && pb[0] == b'/' && &pb[1..] == nb
    } else {
        pb.len() == db.len() + 1 + nb.len()
            && pb.starts_with(db)
            && pb[db.len()] == b'/'
            && &pb[db.len() + 1..] == nb
    }
}

/// Canonicalize `paths` equivalently to `std::fs::canonicalize(p).ok()`, caching canonicalized parent directories
/// so symlinked package roots are resolved once per directory instead of repeating `readlink` for every file.
pub(super) fn canonicalize_paths(paths: &[&PathBuf]) -> Vec<Option<PathBuf>> {
    if paths.len() <= 8 {
        return super::par::map_paths(paths, |p| std::fs::canonicalize(p).ok());
    }
    let mut unique_parents: Vec<&Path> = Vec::new();
    let mut seen_parents: rustc_hash::FxHashSet<&[u8]> = rustc_hash::FxHashSet::default();
    for &p in paths {
        if let Some((parent, _, _)) = split_normal(p)
            && seen_parents.insert(parent.as_os_str().as_encoded_bytes())
        {
            unique_parents.push(parent);
        }
    }
    let never = std::sync::atomic::AtomicBool::new(false);
    let resolved_parents = canonicalize_parents(&unique_parents, &never);
    let parent_map: rustc_hash::FxHashMap<&[u8], Option<PathBuf>> = unique_parents
        .into_iter()
        .map(|p| p.as_os_str().as_encoded_bytes())
        .zip(resolved_parents)
        .collect();
    super::par::map_paths(paths, |p| {
        if let Some((parent, name, must_be_dir)) = split_normal(p)
            && let Some(Some(real_parent)) = parent_map.get(parent.as_os_str().as_encoded_bytes())
        {
            let candidate = real_parent.join(name);
            if let Ok(meta) = std::fs::symlink_metadata(&candidate)
                && !meta.file_type().is_symlink()
                && (!must_be_dir || meta.is_dir())
            {
                return Some(candidate);
            }
        }
        std::fs::canonicalize(p).ok()
    })
}

/// What the observations `o` of a run that made `plan` give now, the environment variables of `given` (those the run
/// is given, not this process's) by their value there; none when the run started a process other than a query
/// ([`is_query`]).
pub fn snapshot(o: &Observed, plan: &Plan, recorded: Option<&Snapshot>, given: &[(&str, String)]) -> Option<Snapshot> {
    snapshot_with(o, &plan.modules.iter().map(|m| m.file.as_path()).collect(), recorded, given)
}

/// What the observations `o` give now, consuming pre-captured reads `captured_reads` and directory digests
/// `captured_listed` (taken starting at `captured_taken`), reusing any already-validated observations from `base`
/// (such as a workspace catalog snapshot captured before header scanning), and reading only remaining entries from
/// disk. Returns `None` when the run started a process other than a query.
pub(crate) fn snapshot_captured(
    o: &Observed,
    sources: &HashSet<&Path>,
    captured_taken: Option<i64>,
    captured: &mut CapturedObs,
    base: Option<(&Observed, &Snapshot)>,
    given: &[(&str, String)],
) -> Option<Snapshot> {
    snapshot_with_captured(o, sources, None, captured_taken, Some(captured), base, given)
}

/// What the observations `o` of a cached value give now, with no source-header files; none when the run started a
/// process other than a query.
pub(crate) fn snapshot_value(o: &Observed, given: &[(&str, String)]) -> Option<Snapshot> {
    snapshot_with(o, &HashSet::new(), None, given)
}

/// What the observations `o` give now, the files of `sources` by their headers; none when the run started a process
/// other than a query. A read file whose stamp is the one `recorded` holds, from before [`RACY`] of it, holds what
/// `recorded` says.
fn snapshot_with(o: &Observed, sources: &HashSet<&Path>, recorded: Option<&Snapshot>, given: &[(&str, String)]) -> Option<Snapshot> {
    snapshot_with_captured(o, sources, recorded, None, None, None, given)
}

#[allow(clippy::too_many_arguments)]
fn snapshot_with_captured(
    o: &Observed,
    sources: &HashSet<&Path>,
    recorded: Option<&Snapshot>,
    captured_taken: Option<i64>,
    mut captured: Option<&mut CapturedObs>,
    base: Option<(&Observed, &Snapshot)>,
    given: &[(&str, String)],
) -> Option<Snapshot> {
    if !o.spawned.iter().all(is_query) {
        return None;
    }
    let mut taken = now();
    if let Some(t) = captured_taken {
        taken = taken.min(t);
    }
    if let Some((_, bs)) = base {
        taken = taken.min(bs.taken);
    }

    let base_read: rustc_hash::FxHashMap<&[u8], (Option<Stamp>, &Content)> = base
        .map(|(bo, bs)| {
            bo.read
                .iter()
                .zip(bs.stamps.iter().zip(&bs.read))
                .map(|(p, (&st, c))| (p.as_os_str().as_encoded_bytes(), (st, c)))
                .collect()
        })
        .unwrap_or_default();
    let base_listed: rustc_hash::FxHashMap<&[u8], &Option<String>> = base
        .map(|(bo, bs)| {
            bo.listed
                .iter()
                .zip(&bs.listed)
                .map(|(p, l)| (p.as_os_str().as_encoded_bytes(), l))
                .collect()
        })
        .unwrap_or_default();
    let base_stat: rustc_hash::FxHashMap<&[u8], Kind> = base
        .map(|(bo, bs)| {
            bo.stat
                .iter()
                .zip(&bs.stat)
                .map(|(p, &k)| (p.as_os_str().as_encoded_bytes(), k))
                .collect()
        })
        .unwrap_or_default();
    let base_lstat: rustc_hash::FxHashMap<&[u8], Kind> = base
        .map(|(bo, bs)| {
            bo.lstat
                .iter()
                .zip(&bs.lstat)
                .map(|(p, &k)| (p.as_os_str().as_encoded_bytes(), k))
                .collect()
        })
        .unwrap_or_default();
    let base_real: rustc_hash::FxHashMap<&[u8], &Option<PathBuf>> = base
        .map(|(bo, bs)| {
            bo.real
                .iter()
                .zip(&bs.real)
                .map(|(p, r)| (p.as_os_str().as_encoded_bytes(), r))
                .collect()
        })
        .unwrap_or_default();
    let base_env: rustc_hash::FxHashMap<&str, &Option<String>> = base
        .map(|(bo, bs)| bo.env.iter().zip(&bs.env).map(|(k, v)| (k.as_str(), v)).collect())
        .unwrap_or_default();
    let base_spawned: Vec<(&Spawn, &(Option<i32>, String))> = base
        .map(|(bo, bs)| bo.spawned.iter().zip(&bs.spawned).collect())
        .unwrap_or_default();

    // Consume pre-captured reads without cloning, then fill only remaining paths in parallel.
    let mut pre_reads: Vec<Option<(Option<Stamp>, Content)>> = Vec::with_capacity(o.read.len());
    let mut pending_reads: Vec<(usize, &PathBuf)> = Vec::new();
    for (i, path) in o.read.iter().enumerate() {
        if let Some(cap) = captured.as_deref_mut().and_then(|c| c.read.remove(path)) {
            pre_reads.push(Some((cap.stamp, cap.content)));
        } else if let Some(&(st, content)) = base_read.get(path.as_os_str().as_encoded_bytes()) {
            pre_reads.push(Some((st, content.clone())));
        } else {
            pre_reads.push(None);
            pending_reads.push((i, path));
        }
    }
    let computed_reads: Vec<(usize, Option<Stamp>, Content)> = super::par::map_paths(&pending_reads, |&(i, path)| {
        let s1 = stamp(path);
        let kept = recorded.zip(s1).and_then(|(r, s)| {
            (r.stamps.get(i) == Some(&Some(s)) && s.settled(r.taken)).then(|| r.read[i].clone())
        });
        if let Some(content) = kept {
            return (i, s1, content);
        }
        let content = match std::fs::read(path) {
            Ok(bytes)
                if recorded.is_some_and(|r| matches!(r.read.get(i), Some(Content::Header(_))))
                    || sources.contains(path.as_path())
                    || std::fs::canonicalize(path).is_ok_and(|c| sources.contains(c.as_path())) =>
                Content::Header(format!("{:?}", std::str::from_utf8(&bytes).map(super::plan::lake_imports))),
            Ok(bytes) => Content::Hash(blake3::hash(&bytes).to_hex().to_string()),
            Err(_) => Content::Kind(kind(std::fs::metadata(path))),
        };
        let s2 = stamp(path);
        (i, if s1 == s2 { s1 } else { None }, content)
    });
    for (i, st, content) in computed_reads {
        pre_reads[i] = Some((st, content));
    }
    let (stamps, read): (Vec<_>, Vec<_>) = pre_reads
        .into_iter()
        .map(|e| e.expect("every read slot populated"))
        .unzip();

    let mut pre_listed: Vec<Option<Option<String>>> = Vec::with_capacity(o.listed.len());
    let mut pending_dirs: Vec<(usize, &PathBuf)> = Vec::new();
    for (i, dir) in o.listed.iter().enumerate() {
        if let Some(cap) = captured.as_deref_mut().and_then(|c| c.listed.remove(dir)) {
            pre_listed.push(Some(cap));
        } else if let Some(&l) = base_listed.get(dir.as_os_str().as_encoded_bytes()) {
            pre_listed.push(Some(l.clone()));
        } else {
            pre_listed.push(None);
            pending_dirs.push((i, dir));
        }
    }
    let computed_dirs: Vec<(usize, Option<String>)> = super::par::map_paths(&pending_dirs, |&(i, dir)| {
        let digest = std::fs::read_dir(dir)
            .ok()
            .and_then(|rd| rd.map(|e| e.map(|e| e.file_name())).collect::<Result<Vec<_>, _>>().ok())
            .map(|mut names| hash_dir_entries(&mut names));
        (i, digest)
    });
    for (i, digest) in computed_dirs {
        pre_listed[i] = Some(digest);
    }
    let listed: Vec<Option<String>> = pre_listed
        .into_iter()
        .map(|e| e.expect("every listed slot populated"))
        .collect();

    let mut pre_stat: Vec<Option<Kind>> = Vec::with_capacity(o.stat.len());
    let mut pending_stat: Vec<(usize, &PathBuf)> = Vec::new();
    for (i, p) in o.stat.iter().enumerate() {
        if let Some(k) = captured.as_deref_mut().and_then(|c| c.stat.remove(p)) {
            pre_stat.push(Some(k));
        } else if let Some(&k) = base_stat.get(p.as_os_str().as_encoded_bytes()) {
            pre_stat.push(Some(k));
        } else {
            pre_stat.push(None);
            pending_stat.push((i, p));
        }
    }
    for (i, k) in super::par::map_paths(&pending_stat, |&(i, p)| (i, kind(std::fs::metadata(p)))) {
        pre_stat[i] = Some(k);
    }
    let stat: Vec<Kind> = pre_stat.into_iter().map(|k| k.expect("every stat slot populated")).collect();

    let mut pre_lstat: Vec<Option<Kind>> = Vec::with_capacity(o.lstat.len());
    let mut pending_lstat: Vec<(usize, &PathBuf)> = Vec::new();
    for (i, p) in o.lstat.iter().enumerate() {
        if let Some(k) = captured.as_deref_mut().and_then(|c| c.lstat.remove(p)) {
            pre_lstat.push(Some(k));
        } else if let Some(&k) = base_lstat.get(p.as_os_str().as_encoded_bytes()) {
            pre_lstat.push(Some(k));
        } else {
            pre_lstat.push(None);
            pending_lstat.push((i, p));
        }
    }
    for (i, k) in super::par::map_paths(&pending_lstat, |&(i, p)| (i, kind(std::fs::symlink_metadata(p)))) {
        pre_lstat[i] = Some(k);
    }
    let lstat: Vec<Kind> = pre_lstat.into_iter().map(|k| k.expect("every lstat slot populated")).collect();

    let mut real: Vec<Option<PathBuf>> = Vec::with_capacity(o.real.len());
    let mut pending_real_idx: Vec<usize> = Vec::new();
    let mut pending_real_paths: Vec<&PathBuf> = Vec::new();
    for (i, p) in o.real.iter().enumerate() {
        if let Some(r) = captured.as_deref_mut().and_then(|c| c.real.remove(p)) {
            real.push(r);
        } else if let Some(&r) = base_real.get(p.as_os_str().as_encoded_bytes()) {
            real.push(r.clone());
        } else {
            real.push(None);
            pending_real_idx.push(i);
            pending_real_paths.push(p);
        }
    }
    if !pending_real_paths.is_empty() {
        for (idx, resolved) in pending_real_idx.into_iter().zip(canonicalize_paths(&pending_real_paths)) {
            real[idx] = resolved;
        }
    }

    let env = o
        .env
        .iter()
        .map(|n| {
            base_env
                .get(n.as_str())
                .map(|v| (*v).clone())
                .unwrap_or_else(|| {
                    given
                        .iter()
                        .find(|(k, _)| k == n)
                        .map(|(_, v)| v.clone())
                        .or_else(|| std::env::var(n).ok())
                })
        })
        .collect();

    let query_cache = current_query_cache();
    let spawned_list: Vec<&Spawn> = o.spawned.iter().collect();
    let spawned = super::par::map(&spawned_list, |sp| {
        base_spawned
            .iter()
            .find(|(k, _)| k == sp)
            .map(|(_, v)| (*v).clone())
            .unwrap_or_else(|| run_query(sp, query_cache.as_deref()))
    });

    Some(Snapshot { taken, stamps, read, listed, stat, lstat, real, env, spawned })
}

enum ReadContentsSource<'a> {
    Slice(&'a [Content]),
    LazyBin(&'a [u8], usize, std::sync::OnceLock<Option<Vec<Content>>>),
}

impl ReadContentsSource<'_> {
    fn get(&self) -> Option<&[Content]> {
        match self {
            Self::Slice(s) => Some(s),
            Self::LazyBin(bytes, expected_len, cell) => cell
                .get_or_init(|| {
                    bincode::deserialize::<Vec<Content>>(bytes)
                        .ok()
                        .filter(|v| v.len() == *expected_len)
                })
                .as_deref(),
        }
    }

    fn decode_failed(&self) -> bool {
        matches!(self, Self::LazyBin(_, _, cell) if matches!(cell.get(), Some(None)))
    }
}

/// Validate a settled recorded snapshot against disk, environment, and read-only Git queries without cloning
/// recorded contents or allocating a fresh [`Snapshot`]. Runs Git queries in parallel with filesystem checks and
/// runs `bg` (e.g. `PlanBin` deserialization) concurrently inside the same thread scope.
///
/// Returns `Some((deferred_hash_checks, bg_out))` when every observation matches; `None` on mismatch.
/// `deferred_hash_checks` lists indices into `obs.read` whose recorded `Content::Hash` matched after a stamp change
/// and still need to be checked against `plan.modules` (if a `Plan` is present) via [`deferred_hash_checks_ok`].
fn validate_settled_with_bg<T: Send>(
    obs: &ObservedBin,
    rec: &SnapshotMetaBin,
    read_contents: &ReadContentsSource<'_>,
    given: &[(&str, String)],
    bg: impl FnOnce() -> T + Send,
) -> Option<(Vec<usize>, T)> {
    if !rec.settled || !rec.matches_obs_lens(obs) || !obs.spawned.iter().all(is_query) {
        return None;
    }
    for (name, expected) in obs.env.iter().zip(&rec.env) {
        let matches = if let Some((_, gv)) = given.iter().find(|(k, _)| k == name) {
            expected.as_deref() == Some(gv.as_str())
        } else {
            match std::env::var(name) {
                Ok(v) => expected.as_deref() == Some(v.as_str()),
                Err(_) => expected.is_none(),
            }
        };
        if !matches {
            return None;
        }
    }

    let query_cache = current_query_cache();
    let aborted = std::sync::atomic::AtomicBool::new(false);
    let deferred_hash_checks: Mutex<Vec<usize>> = Mutex::new(Vec::new());

    let (fs_ok, git_ok, bg_out) = std::thread::scope(|s| {
        let git_handle = (!obs.spawned.is_empty()).then(|| {
            let aborted = &aborted;
            let query_cache = query_cache.as_deref();
            s.spawn(move || {
                super::par::all_indexed_abort(obs.spawned.len(), aborted, |i| {
                    run_query(&obs.spawned[i], query_cache) == rec.spawned[i]
                })
            })
        });
        let bg_handle = s.spawn(bg);

        let parent_map: rustc_hash::FxHashMap<&[u8], Option<PathBuf>> = if obs.real.len() > 8 {
            let mut unique_parents: Vec<&Path> = Vec::new();
            let mut seen_parents: rustc_hash::FxHashSet<&[u8]> = rustc_hash::FxHashSet::default();
            for p in &obs.real {
                if let Some((parent, _, _)) = split_normal(p)
                    && seen_parents.insert(parent.as_os_str().as_encoded_bytes())
                {
                    unique_parents.push(parent);
                }
            }
            let resolved_parents = canonicalize_parents(&unique_parents, &aborted);
            unique_parents
                .into_iter()
                .map(|p| p.as_os_str().as_encoded_bytes())
                .zip(resolved_parents)
                .collect()
        } else {
            rustc_hash::FxHashMap::default()
        };

        // Pair byte-identical paths present in both `obs.read` and `obs.real` (both sorted from `BTreeSet`)
        // so non-symlink files verify both `real` and `read` stamp in a single `lstat` syscall.
        // Paths that are only component-equal (e.g. `p` vs `p/` or `p/.`) are left unpaired so each spelling
        // is validated independently.
        let mut real_for_read: Vec<Option<usize>> = vec![None; obs.read.len()];
        let mut real_handled: Vec<bool> = vec![false; obs.real.len()];
        {
            let (mut ri, mut rj) = (0usize, 0usize);
            while ri < obs.read.len() && rj < obs.real.len() {
                if obs.read[ri].as_os_str() == obs.real[rj].as_os_str() {
                    real_for_read[ri] = Some(rj);
                    real_handled[rj] = true;
                    ri += 1;
                    rj += 1;
                    continue;
                }
                match obs.read[ri].cmp(&obs.real[rj]) {
                    std::cmp::Ordering::Equal => {
                        ri += 1;
                        rj += 1;
                    }
                    std::cmp::Ordering::Less => ri += 1,
                    std::cmp::Ordering::Greater => rj += 1,
                }
            }
        }

        let check_read_with_stamp = |i: usize, path: &Path, s1: Option<Stamp>| -> bool {
            match rec.read_stamps[i] {
                ReadStamp::Stamp(rec_s) if s1 == Some(rec_s) && rec_s.settled(rec.taken) => return true,
                ReadStamp::Missing if s1.is_none() => return true,
                _ => {}
            }
            let Some(contents) = read_contents.get() else { return false };
            let Some(expected) = contents.get(i) else { return false };
            match expected {
                Content::Header(rec_hdr) => {
                    let Ok(bytes) = std::fs::read(path) else { return false };
                    let cur = format!("{:?}", std::str::from_utf8(&bytes).map(super::plan::lake_imports));
                    cur == *rec_hdr
                }
                Content::Hash(rec_hash) => {
                    let Ok(bytes) = std::fs::read(path) else { return false };
                    if blake3::hash(&bytes).to_hex().as_str() != rec_hash.as_str() {
                        return false;
                    }
                    deferred_hash_checks.lock().unwrap_or_else(|e| e.into_inner()).push(i);
                    true
                }
                Content::Kind(rec_kind) => {
                    if s1.is_none() {
                        return *rec_kind == Kind::Missing;
                    }
                    match std::fs::read(path) {
                        Ok(_) => false,
                        Err(_) => kind(std::fs::metadata(path)) == *rec_kind,
                    }
                }
            }
        };

        let mut fs_ok = super::par::all_indexed_abort(obs.read.len(), &aborted, |i| {
            let path = &obs.read[i];
            if let Some(j) = real_for_read[i] {
                let expected_real = rec.real[j].as_path(&obs.real[j]);
                if !parent_map.is_empty()
                    && let Some(rec_path) = expected_real
                    && let Some((parent, name, must_be_dir)) = split_normal(path)
                    && let Some(Some(real_parent)) = parent_map.get(parent.as_os_str().as_encoded_bytes())
                    && equals_join(rec_path, real_parent, name)
                    && let Ok(lm) = std::fs::symlink_metadata(rec_path)
                    && !lm.file_type().is_symlink()
                    && (!must_be_dir || lm.is_dir())
                {
                    return check_read_with_stamp(i, path, Some(stamp_from_meta(&lm)));
                }
                if std::fs::canonicalize(path).ok().as_deref() != expected_real {
                    return false;
                }
            }
            check_read_with_stamp(i, path, stamp(path))
        });

        if fs_ok {
            let unpaired_real: Vec<usize> = (0..obs.real.len()).filter(|&j| !real_handled[j]).collect();
            fs_ok = super::par::all_indexed_abort(unpaired_real.len(), &aborted, |idx| {
                let j = unpaired_real[idx];
                let p = &obs.real[j];
                let expected = rec.real[j].as_path(p);
                if !parent_map.is_empty()
                    && let Some(rec_path) = expected
                    && let Some((parent, name, must_be_dir)) = split_normal(p)
                    && let Some(Some(real_parent)) = parent_map.get(parent.as_os_str().as_encoded_bytes())
                    && equals_join(rec_path, real_parent, name)
                    && let Ok(lm) = std::fs::symlink_metadata(rec_path)
                    && !lm.file_type().is_symlink()
                    && (!must_be_dir || lm.is_dir())
                {
                    return true;
                }
                std::fs::canonicalize(p).ok().as_deref() == expected
            });
        }

        if fs_ok {
            fs_ok = super::par::all_indexed_abort(obs.listed.len(), &aborted, |i| {
                let digest = std::fs::read_dir(&obs.listed[i])
                    .ok()
                    .and_then(|rd| rd.map(|e| e.map(|e| e.file_name())).collect::<Result<Vec<_>, _>>().ok())
                    .map(|mut names| hash_dir_entries(&mut names));
                digest == rec.listed[i]
            });
        }

        if fs_ok {
            fs_ok = super::par::all_indexed_abort(obs.stat.len(), &aborted, |i| {
                kind(std::fs::metadata(&obs.stat[i])) == rec.stat[i]
            });
        }

        if fs_ok {
            fs_ok = super::par::all_indexed_abort(obs.lstat.len(), &aborted, |i| {
                kind(std::fs::symlink_metadata(&obs.lstat[i])) == rec.lstat[i]
            });
        }

        let git_ok = match git_handle {
            Some(h) => h.join().unwrap_or_else(|panic| std::panic::resume_unwind(panic)),
            None => true,
        };
        let bg_out = bg_handle.join().unwrap_or_else(|panic| std::panic::resume_unwind(panic));
        (fs_ok, git_ok, bg_out)
    });

    if fs_ok && git_ok {
        Some((deferred_hash_checks.into_inner().unwrap_or_else(|e| e.into_inner()), bg_out))
    } else {
        None
    }
}

/// Canonicalize a batch of parent directory paths with one `lstat` per unique ancestor directory instead of
/// repeating `readlink` on shared path prefixes inside `std::fs::canonicalize`. Any non-clean, relative, missing,
/// non-directory, or symlinked path (or path with a symlinked ancestor) falls back to `std::fs::canonicalize`.
pub(super) fn canonicalize_parents(
    unique_parents: &[&Path],
    aborted: &std::sync::atomic::AtomicBool,
) -> Vec<Option<PathBuf>> {
    use std::os::unix::ffi::OsStrExt;
    use std::sync::atomic::Ordering;

    fn is_clean_abs_dir(bytes: &[u8]) -> bool {
        if bytes.first() != Some(&b'/') {
            return false;
        }
        if bytes.len() == 1 {
            return true;
        }
        if bytes.last() == Some(&b'/') {
            return false;
        }
        bytes[1..].split(|&b| b == b'/').all(|seg| !seg.is_empty() && seg != b"." && seg != b"..")
    }

    fn intern_clean_dir<'a>(
        bytes: &'a [u8],
        idx_map: &mut rustc_hash::FxHashMap<&'a [u8], usize>,
        dirs: &mut Vec<(&'a [u8], usize)>,
    ) -> usize {
        if let Some(&i) = idx_map.get(bytes) {
            return i;
        }
        let parent_idx = if bytes == b"/" {
            usize::MAX
        } else {
            let slash = bytes.iter().rposition(|&b| b == b'/').expect("absolute path");
            let parent = if slash == 0 { &b"/"[..] } else { &bytes[..slash] };
            intern_clean_dir(parent, idx_map, dirs)
        };
        let id = dirs.len();
        dirs.push((bytes, parent_idx));
        idx_map.insert(bytes, id);
        id
    }

    let mut idx_map: rustc_hash::FxHashMap<&[u8], usize> =
        rustc_hash::FxHashMap::with_capacity_and_hasher(unique_parents.len() + 32, Default::default());
    let mut dirs: Vec<(&[u8], usize)> = Vec::with_capacity(unique_parents.len() + 32);
    let mut parent_ids: Vec<Option<usize>> = Vec::with_capacity(unique_parents.len());
    for &p in unique_parents {
        let bytes = p.as_os_str().as_bytes();
        if is_clean_abs_dir(bytes) {
            parent_ids.push(Some(intern_clean_dir(bytes, &mut idx_map, &mut dirs)));
        } else {
            parent_ids.push(None);
        }
    }

    let is_real_dir: Vec<bool> = super::par::map(&dirs, |&(bytes, _)| {
        if aborted.load(Ordering::Relaxed) {
            return false;
        }
        if bytes == b"/" {
            return true;
        }
        let p = Path::new(std::ffi::OsStr::from_bytes(bytes));
        std::fs::symlink_metadata(p).is_ok_and(|m| !m.file_type().is_symlink() && m.is_dir())
    });

    // `intern_clean_dir` inserts parents before children (`parent_idx < i`), so a single forward pass suffices.
    let mut canonical_self = vec![false; dirs.len()];
    for i in 0..dirs.len() {
        let parent_idx = dirs[i].1;
        canonical_self[i] = is_real_dir[i] && (parent_idx == usize::MAX || canonical_self[parent_idx]);
    }

    let mut out: Vec<Option<PathBuf>> = vec![None; unique_parents.len()];
    let mut fallback: Vec<(usize, &Path)> = Vec::new();
    for (idx, (&p, cid)) in unique_parents.iter().zip(parent_ids).enumerate() {
        if aborted.load(Ordering::Relaxed) {
            return out;
        }
        if let Some(id) = cid && canonical_self[id] {
            out[idx] = Some(p.to_path_buf());
        } else {
            fallback.push((idx, p));
        }
    }
    if !fallback.is_empty() {
        let resolved = super::par::map(&fallback, |&(_, dir)| {
            if aborted.load(Ordering::Relaxed) {
                return None;
            }
            std::fs::canonicalize(dir).ok()
        });
        for ((idx, _), res) in fallback.into_iter().zip(resolved) {
            out[idx] = res;
        }
    }
    out
}

fn deferred_hash_checks_ok(obs: &ObservedBin, deferred: &[usize], plan: Option<&Plan>) -> bool {
    if deferred.is_empty() {
        return true;
    }
    let Some(p) = plan else { return true };
    let sources: rustc_hash::FxHashSet<&Path> = p.modules.iter().map(|m| m.file.as_path()).collect();
    deferred.iter().all(|&i| {
        let path = &obs.read[i];
        !sources.contains(path.as_path())
            && !std::fs::canonicalize(path).is_ok_and(|c| sources.contains(c.as_path()))
    })
}

fn matches_recorded_settled_observed(obs: &Observed, recorded: &Snapshot, plan: Option<&Plan>, given: &[(&str, String)]) -> bool {
    if !recorded.settled() {
        return false;
    }
    let obs_bin = ObservedBin::from_observed(obs);
    let Some(rec_meta) = SnapshotMetaBin::from_snapshot(&obs_bin, recorded) else {
        return false;
    };
    let read_src = ReadContentsSource::Slice(&recorded.read);
    let Some((deferred, ())) = validate_settled_with_bg(&obs_bin, &rec_meta, &read_src, given, || ()) else {
        return false;
    };
    deferred_hash_checks_ok(&obs_bin, &deferred, plan)
}

#[allow(clippy::too_many_arguments)]
fn validate_and_touch_unsettled(
    plans: &Path,
    entry: &Path,
    observed: Observed,
    recorded: Snapshot,
    p: Plan,
    plan_hash: [u8; 32],
    given: &[(&str, String)],
    loaded_stamps: (Stamp, Stamp, Stamp),
) -> Option<Plan> {
    let now = snapshot(&observed, &p, Some(&recorded), given)?;
    if !now.same(&recorded) {
        return None;
    }
    // A snapshot with files modified close to it is read again until a later one's stamps hold.
    if let Ok(snap_bytes) = serde_json::to_vec(&now)
        && let Ok(_guard) = lock_dir(plans, true)
        && entry_json_stamps(entry) == Some(loaded_stamps)
    {
        let staging = entry.join(format!("snapshot.json.tmp-{}", unique_suffix()));
        if std::fs::write(&staging, &snap_bytes).is_ok() {
            if std::fs::rename(&staging, entry.join("snapshot.json")).is_err() {
                let _ = std::fs::remove_file(&staging);
            } else {
                write_cache_bin(entry, &observed, &now, &p, plan_hash);
            }
        } else {
            let _ = std::fs::remove_file(&staging);
        }
        let _ = File::open(entry).and_then(|f| f.set_modified(std::time::SystemTime::now()));
    }
    Some(p)
}

#[allow(clippy::too_many_arguments)]
fn validate_and_touch_json(
    plans: &Path,
    entry: &Path,
    observed: Observed,
    recorded: Snapshot,
    p: Plan,
    plan_hash: [u8; 32],
    given: &[(&str, String)],
    loaded_stamps: (Stamp, Stamp, Stamp),
) -> Option<Plan> {
    if !recorded.settled() {
        return validate_and_touch_unsettled(plans, entry, observed, recorded, p, plan_hash, given, loaded_stamps);
    }
    let obs_bin = ObservedBin::from_observed_owned(observed);
    let rec_meta = SnapshotMetaBin::from_snapshot(&obs_bin, &recorded)?;
    let read_src = ReadContentsSource::Slice(&recorded.read);
    let (deferred, ()) = validate_settled_with_bg(&obs_bin, &rec_meta, &read_src, given, || ())?;
    if !deferred_hash_checks_ok(&obs_bin, &deferred, Some(&p)) {
        return None;
    }
    if p.modules.len() >= CACHE_BIN_MIN_MODULES {
        if let Ok(_guard) = lock_dir(plans, true)
            && entry_json_stamps(entry) == Some(loaded_stamps)
        {
            write_cache_bin_parts(entry, obs_bin, rec_meta, &recorded.read, &p, plan_hash);
            let _ = File::open(entry).and_then(|f| f.set_modified(std::time::SystemTime::now()));
        }
    } else if let Ok(_guard) = lock_dir(plans, false) {
        // The entry's modification time is its last use.
        let _ = File::open(entry).and_then(|f| f.set_modified(std::time::SystemTime::now()));
    }
    Some(p)
}

fn lookup_json_entry(plans: &Path, entry: &Path, given: &[(&str, String)]) -> Option<(Plan, [u8; 32])> {
    let (observed_bytes, snapshot_bytes, plan_bytes, stamps) = {
        let _guard = lock_dir(plans, false).ok()?;
        let stamps = entry_json_stamps(entry)?;
        let observed_bytes = std::fs::read(entry.join("observed.json")).ok()?;
        let snapshot_bytes = std::fs::read(entry.join("snapshot.json")).ok()?;
        let plan_bytes = std::fs::read(entry.join("plan.json")).ok()?;
        (observed_bytes, snapshot_bytes, plan_bytes, stamps)
    };
    let observed: Observed = serde_json::from_slice(&observed_bytes).ok()?;
    let recorded: Snapshot = serde_json::from_slice(&snapshot_bytes).ok()?;
    let p: Plan = serde_json::from_slice(&plan_bytes).ok()?;
    let plan_hash = *blake3::hash(&plan_bytes).as_bytes();
    let plan = validate_and_touch_json(plans, entry, observed, recorded, p, plan_hash, given, stamps)?;
    Some((plan, plan_hash))
}

fn lookup_json_entry_for_file(
    plans: &Path,
    entry: &Path,
    context: &str,
    file: &Path,
    given: &[(&str, String)],
) -> Option<Plan> {
    let (observed, recorded, p, plan_hash, stamps) = {
        let _guard = lock_dir(plans, false).ok()?;
        let ctx = std::fs::read_to_string(entry.join("context.txt")).ok()?;
        if ctx != context {
            return None;
        }
        let stamps = entry_json_stamps(entry)?;
        let plan_bytes = std::fs::read(entry.join("plan.json")).ok()?;
        let p = serde_json::from_slice::<Plan>(&plan_bytes).ok()?;
        if p.root.is_none() || !p.modules.iter().any(|m| m.file == file && m.by_src_owner) {
            return None;
        }
        let observed_bytes = std::fs::read(entry.join("observed.json")).ok()?;
        let snapshot_bytes = std::fs::read(entry.join("snapshot.json")).ok()?;
        let observed = serde_json::from_slice::<Observed>(&observed_bytes).ok()?;
        let recorded = serde_json::from_slice::<Snapshot>(&snapshot_bytes).ok()?;
        let plan_hash = *blake3::hash(&plan_bytes).as_bytes();
        (observed, recorded, p, plan_hash, stamps)
    };
    validate_and_touch_json(plans, entry, observed, recorded, p, plan_hash, given, stamps)
}

/// The plan of entry `entry` (`plans/KEY`), when each of its observations still gives what it gave; `given` as for
/// [`snapshot`]. Safe under concurrent stores, refreshes, and eviction across processes and threads: returns `None`
/// if `entry` is absent or evicted rather than panicking, and never writes a shared `plan.json` outside the cache.
pub fn lookup(entry: &Path, given: &[(&str, String)]) -> Option<Plan> {
    lookup_with_hash(entry, given).map(|(p, _)| p)
}

/// Like [`lookup`], also returning the BLAKE3 hash of the cached `plan.json` bytes so later targeted refreshes
/// ([`refresh_file`]) can verify the entry still holds the same plan.
pub(crate) fn lookup_with_hash(entry: &Path, given: &[(&str, String)]) -> Option<(Plan, [u8; 32])> {
    let plans = entry.parent()?;
    if !plans.is_dir() {
        return None;
    }
    enum Loaded {
        Bin(RawCacheBin),
        Json(Vec<u8>, Vec<u8>, Vec<u8>, (Stamp, Stamp, Stamp)),
    }
    let loaded = {
        let _guard = lock_dir(plans, false).ok()?;
        if let Some(raw) = read_cache_bin_raw(entry) {
            Loaded::Bin(raw)
        } else {
            let stamps = entry_json_stamps(entry)?;
            let observed_bytes = std::fs::read(entry.join("observed.json")).ok()?;
            let snapshot_bytes = std::fs::read(entry.join("snapshot.json")).ok()?;
            let plan_bytes = std::fs::read(entry.join("plan.json")).ok()?;
            Loaded::Json(observed_bytes, snapshot_bytes, plan_bytes, stamps)
        }
    };
    match loaded {
        Loaded::Bin(raw) => {
            if raw.meta.snapshot.settled {
                let read_src = ReadContentsSource::LazyBin(
                    &raw.bytes[raw.read_range.clone()],
                    raw.meta.observed.read.len(),
                    std::sync::OnceLock::new(),
                );
                let plan_bytes = &raw.bytes[raw.plan_range.clone()];
                let res = validate_settled_with_bg(
                    &raw.meta.observed,
                    &raw.meta.snapshot,
                    &read_src,
                    given,
                    || bincode::deserialize::<super::plan::PlanBin>(plan_bytes).ok().and_then(|pb| pb.into_plan().ok()),
                );
                match res {
                    Some((deferred, Some(plan))) => {
                        if !deferred_hash_checks_ok(&raw.meta.observed, &deferred, Some(&plan)) {
                            return None;
                        }
                        if let Ok(_guard) = lock_dir(plans, false) {
                            let _ = File::open(entry).and_then(|f| f.set_modified(std::time::SystemTime::now()));
                        }
                        Some((plan, raw.meta.plan_hash))
                    }
                    Some((_, None)) => lookup_json_entry(plans, entry, given),
                    None if read_src.decode_failed() => lookup_json_entry(plans, entry, given),
                    None => None,
                }
            } else if let Some((observed, recorded, p, plan_hash, stamps)) = raw.into_full_parts() {
                let plan = validate_and_touch_unsettled(plans, entry, observed, recorded, p, plan_hash, given, stamps)?;
                Some((plan, plan_hash))
            } else {
                lookup_json_entry(plans, entry, given)
            }
        }
        Loaded::Json(observed_bytes, snapshot_bytes, plan_bytes, stamps) => {
            let observed: Observed = serde_json::from_slice(&observed_bytes).ok()?;
            let recorded: Snapshot = serde_json::from_slice(&snapshot_bytes).ok()?;
            let p: Plan = serde_json::from_slice(&plan_bytes).ok()?;
            let plan_hash = *blake3::hash(&plan_bytes).as_bytes();
            let plan = validate_and_touch_json(plans, entry, observed, recorded, p, plan_hash, given, stamps)?;
            Some((plan, plan_hash))
        }
    }
}

/// Look up any valid cached plan in `plans` matching `context` ([`context_key`]) that contains a module with exact
/// lexical path `file` (newest entries checked first), skipping any directory names in `skip_keys`.
pub fn lookup_for_file(
    plans: &Path,
    context: &str,
    file: &Path,
    given: &[(&str, String)],
    skip_keys: &[&str],
) -> Option<Plan> {
    if !plans.is_dir() {
        return None;
    }
    let mut entries: Vec<(std::time::SystemTime, PathBuf)> = std::fs::read_dir(plans)
        .ok()?
        .filter_map(|e| e.ok())
        .map(|e| e.path())
        .filter(|p| {
            is_entry_name(p)
                && p.file_name()
                    .and_then(|n| n.to_str())
                    .is_some_and(|name| !skip_keys.contains(&name))
        })
        .map(|p| {
            let mtime = std::fs::metadata(&p)
                .and_then(|m| m.modified())
                .unwrap_or(std::time::SystemTime::UNIX_EPOCH);
            (mtime, p)
        })
        .collect();
    entries.sort_by(|a, b| b.0.cmp(&a.0));
    for (_, entry) in entries {
        enum LoadedForFile {
            Bin(RawCacheBin, Plan),
            Json(Observed, Snapshot, Plan, [u8; 32], (Stamp, Stamp, Stamp)),
        }
        let loaded = {
            let Ok(_guard) = lock_dir(plans, false) else { continue };
            let Ok(ctx) = std::fs::read_to_string(entry.join("context.txt")) else { continue };
            if ctx != context {
                continue;
            }
            if let Some(raw) = read_cache_bin_raw(&entry)
                && let Some(p) = raw.deserialize_plan()
            {
                if p.root.is_none() || !p.modules.iter().any(|m| m.file == file && m.by_src_owner) {
                    continue;
                }
                LoadedForFile::Bin(raw, p)
            } else {
                let Some(stamps) = entry_json_stamps(&entry) else { continue };
                let Ok(plan_bytes) = std::fs::read(entry.join("plan.json")) else { continue };
                let Ok(p) = serde_json::from_slice::<Plan>(&plan_bytes) else { continue };
                if p.root.is_none() || !p.modules.iter().any(|m| m.file == file && m.by_src_owner) {
                    continue;
                }
                let Ok(observed_bytes) = std::fs::read(entry.join("observed.json")) else { continue };
                let Ok(snapshot_bytes) = std::fs::read(entry.join("snapshot.json")) else { continue };
                let Ok(observed) = serde_json::from_slice::<Observed>(&observed_bytes) else { continue };
                let Ok(recorded) = serde_json::from_slice::<Snapshot>(&snapshot_bytes) else { continue };
                let plan_hash = *blake3::hash(&plan_bytes).as_bytes();
                LoadedForFile::Json(observed, recorded, p, plan_hash, stamps)
            }
        };
        let valid = match loaded {
            LoadedForFile::Bin(raw, p) => {
                if raw.meta.snapshot.settled {
                    let read_src = ReadContentsSource::LazyBin(
                        &raw.bytes[raw.read_range.clone()],
                        raw.meta.observed.read.len(),
                        std::sync::OnceLock::new(),
                    );
                    if let Some((deferred, ())) = validate_settled_with_bg(
                        &raw.meta.observed,
                        &raw.meta.snapshot,
                        &read_src,
                        given,
                        || (),
                    ) && deferred_hash_checks_ok(&raw.meta.observed, &deferred, Some(&p))
                    {
                        if let Ok(_guard) = lock_dir(plans, false) {
                            let _ = File::open(&entry).and_then(|f| f.set_modified(std::time::SystemTime::now()));
                        }
                        Some(p)
                    } else if read_src.decode_failed() {
                        lookup_json_entry_for_file(plans, &entry, context, file, given)
                    } else {
                        None
                    }
                } else if let Some((observed, recorded, _, plan_hash, stamps)) = raw.into_full_parts() {
                    validate_and_touch_unsettled(plans, &entry, observed, recorded, p, plan_hash, given, stamps)
                } else {
                    lookup_json_entry_for_file(plans, &entry, context, file, given)
                }
            }
            LoadedForFile::Json(observed, recorded, p, plan_hash, stamps) => {
                validate_and_touch_json(plans, &entry, observed, recorded, p, plan_hash, given, stamps)
            }
        };
        if let Some(valid) = valid {
            return Some(valid);
        }
    }
    None
}

/// Whether the run's observations can be cached (every spawned process is a read-only Git query).
pub fn can_cache(observed: &Observed) -> bool {
    observed.spawned.iter().all(is_query)
}

/// Keep `plan_bytes` (with module source paths `sources`), made by a run that observed `observed`, as the entry
/// `entry`, unless the run started a process other than a query; the entries beyond [`KEEP`] most recently used go.
pub fn store_bytes(entry: &Path, plan_bytes: &[u8], sources: &[PathBuf], observed: &Observed, given: &[(&str, String)]) -> bool {
    store_bytes_in_context(entry, None, plan_bytes, sources, observed, given)
}

/// Like [`store_bytes`], also recording [`context_key`] (`context.txt`) so [`lookup_for_file`] can safely reuse
/// valid plans across targets within the same build/resolver/workspace/toolchain context.
pub fn store_bytes_in_context(
    entry: &Path,
    context: Option<&str>,
    plan_bytes: &[u8],
    sources: &[PathBuf],
    observed: &Observed,
    given: &[(&str, String)],
) -> bool {
    let source_set: HashSet<&Path> = sources.iter().map(PathBuf::as_path).collect();
    let Some(snapshot) = snapshot_with(observed, &source_set, None, given) else { return false };
    store_snapshot_in_context(entry, context, plan_bytes, observed, &snapshot)
}

/// Persist `plan_bytes` alongside `observed` and a pre-captured [`Snapshot`] at `entry`, evicting entries beyond
/// [`KEEP`]. Separating snapshot capture from persistence allows callers to freeze observations before starting a
/// build while writing cache files on a background thread.
pub(crate) fn store_snapshot_in_context(
    entry: &Path,
    context: Option<&str>,
    plan_bytes: &[u8],
    observed: &Observed,
    snapshot: &Snapshot,
) -> bool {
    let plans = entry.parent().expect("the plans' directory");
    if std::fs::create_dir_all(plans).is_err() {
        return false;
    }
    let observed_bytes = serde_json::to_vec(observed).expect("observations as JSON");
    let snapshot_bytes = serde_json::to_vec(snapshot).expect("a snapshot as JSON");
    // Written beside its place in a process+thread-unique staging directory and published under `plans/.lock`
    // so concurrent same-key stores, lookups, refreshes, and eviction never collide or panic.
    let work = entry.with_extension(format!("tmp-{}", unique_suffix()));
    let _ = std::fs::remove_dir_all(&work);
    if std::fs::create_dir_all(&work).is_err()
        || std::fs::write(work.join("plan.json"), plan_bytes).is_err()
        || std::fs::write(work.join("observed.json"), &observed_bytes).is_err()
        || std::fs::write(work.join("snapshot.json"), &snapshot_bytes).is_err()
        || context.is_some_and(|ctx| std::fs::write(work.join("context.txt"), ctx.as_bytes()).is_err())
    {
        let _ = std::fs::remove_dir_all(&work);
        return false;
    }
    // Hard-linked into `.lake/leap/plan.json` on cache hits; keep the cache copy read-only so in-place edits fail.
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        let _ = std::fs::set_permissions(work.join("plan.json"), std::fs::Permissions::from_mode(0o444));
    }
    if plan_bytes.len() >= 64 * 1024
        && let Ok(parsed_plan) = serde_json::from_slice::<Plan>(plan_bytes)
    {
        let plan_hash = *blake3::hash(plan_bytes).as_bytes();
        write_cache_bin(&work, observed, snapshot, &parsed_plan, plan_hash);
    }
    let Ok(_guard) = lock_dir(plans, true) else {
        let _ = std::fs::remove_dir_all(&work);
        return false;
    };
    if entry.exists() {
        let _ = std::fs::remove_dir_all(entry);
    }
    if std::fs::rename(&work, entry).is_err() {
        let _ = std::fs::remove_dir_all(&work);
        return false;
    }
    let _ = File::open(entry).and_then(|f| f.set_modified(std::time::SystemTime::now()));
    if let Ok(read_dir) = std::fs::read_dir(plans) {
        let mut others: Vec<(std::time::SystemTime, PathBuf)> = read_dir
            .filter_map(|e| e.ok())
            .map(|e| e.path())
            .filter(|p| p != entry && is_entry_name(p) && p.join("snapshot.json").is_file())
            .map(|p| (std::fs::metadata(&p).and_then(|m| m.modified()).unwrap_or(std::time::SystemTime::UNIX_EPOCH), p))
            .collect();
        others.sort_by(|a, b| b.0.cmp(&a.0));
        for (_, old) in others.into_iter().skip(KEEP.saturating_sub(1)) {
            let _ = std::fs::remove_dir_all(old);
        }
    }
    true
}

/// Keep `plan` in memory, made by a run that observed `observed`, as the entry `entry`, unless the run started a
/// process other than a query; the entries beyond the [`KEEP`] most recently used go. Whether it kept it.
pub fn store_plan(entry: &Path, plan: &Plan, observed: &Observed, given: &[(&str, String)]) -> bool {
    let plan_bytes = serde_json::to_vec(plan).expect("a plan as JSON");
    let sources: Vec<PathBuf> = plan.modules.iter().map(|m| m.file.clone()).collect();
    store_bytes(entry, &plan_bytes, &sources, observed, given)
}

/// Update only the recorded observations of `path` in entry `entry`'s snapshot, after `path` changed in a way that
/// leaves the entry's plan the same (such as updating `.lake/leap/dependencies.txt`).
///
/// Every other observation in the recorded snapshot (source headers, directory listings, other files, stats,
/// environment variables, and query outputs) is preserved verbatim, and `taken` is left unchanged so no other
/// file's racy-mtime window can be shortened.
pub fn refresh_file(entry: &Path, path: &Path, expected_bytes: &[u8], expected_plan_hash: Option<&[u8; 32]>) {
    let Some(plans) = entry.parent() else { return };
    if !plans.is_dir() {
        return;
    }
    let (observed_bytes, plan_bytes, prev_snap_bytes) = {
        let Ok(_guard) = lock_dir(plans, false) else { return };
        let Ok(observed_bytes) = std::fs::read(entry.join("observed.json")) else { return };
        let Ok(plan_bytes) = std::fs::read(entry.join("plan.json")) else { return };
        let Ok(prev_snap_bytes) = std::fs::read(entry.join("snapshot.json")) else { return };
        (observed_bytes, plan_bytes, prev_snap_bytes)
    };
    let plan_hash = *blake3::hash(&plan_bytes).as_bytes();
    if expected_plan_hash.is_some_and(|h| h != &plan_hash) {
        return;
    }
    let Ok(observed) = serde_json::from_slice::<Observed>(&observed_bytes) else { return };
    let Ok(plan) = serde_json::from_slice::<Plan>(&plan_bytes) else { return };
    let Ok(mut snapshot) = serde_json::from_slice::<Snapshot>(&prev_snap_bytes) else { return };
    if snapshot.stamps.len() != observed.read.len()
        || snapshot.read.len() != observed.read.len()
        || snapshot.stat.len() != observed.stat.len()
        || snapshot.lstat.len() != observed.lstat.len()
        || snapshot.real.len() != observed.real.len()
    {
        return;
    }

    // Verify `path` on disk still holds `expected_bytes` so a concurrent build's write to `dependencies.txt`
    // is never blessed against this build's plan.
    let s1 = stamp(path);
    let Ok(disk_bytes) = std::fs::read(path) else { return };
    let s2 = stamp(path);
    if disk_bytes != expected_bytes {
        return;
    }
    let verified_stamp = if s1 == s2 { s1 } else { None };
    let expected_hash = blake3::hash(expected_bytes).to_hex().to_string();
    let expected_stat = kind(std::fs::metadata(path));
    let expected_lstat = kind(std::fs::symlink_metadata(path));
    let expected_real = std::fs::canonicalize(path).ok();

    let abs_target = std::path::absolute(path).unwrap_or_else(|_| path.to_path_buf());
    let target_name = path.file_name();
    let canon_parent_target = path
        .parent()
        .and_then(|d| std::fs::canonicalize(d).ok())
        .zip(target_name)
        .map(|(d, n)| d.join(n));
    let matches_target = |p: &Path| {
        p == path
            || p == abs_target
            || expected_real.as_deref() == Some(p)
            || canon_parent_target.as_deref() == Some(p)
            || (target_name.is_some()
                && p.file_name() == target_name
                && (expected_real.is_some() && std::fs::canonicalize(p).ok() == expected_real
                    || canon_parent_target.is_some()
                        && p.parent()
                            .and_then(|d| std::fs::canonicalize(d).ok())
                            .zip(p.file_name())
                            .map(|(d, n)| d.join(n))
                            == canon_parent_target))
    };

    let mut changed = false;
    for (i, p) in observed.read.iter().enumerate() {
        if !matches_target(p) || matches!(snapshot.read[i], Content::Header(_)) {
            continue;
        }
        snapshot.stamps[i] = verified_stamp;
        snapshot.read[i] = Content::Hash(expected_hash.clone());
        changed = true;
    }
    for (i, p) in observed.stat.iter().enumerate() {
        if matches_target(p) {
            snapshot.stat[i] = expected_stat;
            changed = true;
        }
    }
    for (i, p) in observed.lstat.iter().enumerate() {
        if matches_target(p) {
            snapshot.lstat[i] = expected_lstat;
            changed = true;
        }
    }
    for (i, p) in observed.real.iter().enumerate() {
        if matches_target(p) {
            snapshot.real[i] = expected_real.clone();
            changed = true;
        }
    }
    if !changed {
        return;
    }

    let Ok(snap_bytes) = serde_json::to_vec(&snapshot) else { return };
    if let Ok(_guard) = lock_dir(plans, true)
        && std::fs::read(entry.join("observed.json")).ok().as_deref() == Some(observed_bytes.as_slice())
        && std::fs::read(entry.join("plan.json")).ok().as_deref() == Some(plan_bytes.as_slice())
        && std::fs::read(entry.join("snapshot.json")).ok().as_deref() == Some(prev_snap_bytes.as_slice())
    {
        let staging = entry.join(format!("snapshot.json.tmp-{}", unique_suffix()));
        if std::fs::write(&staging, &snap_bytes).is_ok() {
            if std::fs::rename(&staging, entry.join("snapshot.json")).is_err() {
                let _ = std::fs::remove_file(&staging);
            } else {
                write_cache_bin(entry, &observed, &snapshot, &plan, plan_hash);
            }
        } else {
            let _ = std::fs::remove_file(&staging);
        }
    }
}

/// The rows (a JSON object by module) of an entry `entry` of the resolver's `options` (`cli::lake_options`), and what
/// the runs that made them observed, when each observation still gives what it gave.
pub fn lookup_rows(entry: &Path, given: &[(&str, String)]) -> Option<(serde_json::Map<String, serde_json::Value>, Observed)> {
    lookup_rows_with_snapshot(entry, given).map(|(r, o, _)| (r, o))
}

/// Like [`lookup_rows`], also returning the validated current [`Snapshot`] so callers extending cached rows can
/// merge observations and snapshots without re-reading disk.
pub(crate) fn lookup_rows_with_snapshot(
    entry: &Path,
    given: &[(&str, String)],
) -> Option<(serde_json::Map<String, serde_json::Value>, Observed, Snapshot)> {
    let dir = entry.parent()?;
    if !dir.is_dir() {
        return None;
    }
    let (observed_bytes, snapshot_bytes, rows_bytes) = {
        let _guard = lock_dir(dir, false).ok()?;
        let observed_bytes = std::fs::read(entry.join("observed.json")).ok()?;
        let snapshot_bytes = std::fs::read(entry.join("snapshot.json")).ok()?;
        let rows_bytes = std::fs::read(entry.join("rows.json")).ok()?;
        (observed_bytes, snapshot_bytes, rows_bytes)
    };
    let observed: Observed = serde_json::from_slice(&observed_bytes).ok()?;
    let recorded: Snapshot = serde_json::from_slice(&snapshot_bytes).ok()?;
    let now = snapshot_with(&observed, &HashSet::new(), Some(&recorded), given)?;
    if !now.same(&recorded) {
        return None;
    }
    Some((serde_json::from_slice(&rows_bytes).ok()?, observed, now))
}

/// Keep `rows`, made by runs that observed `observed`, as the entry `entry`, unless a run started a process other than
/// a query.
pub fn store_rows(entry: &Path, rows: &serde_json::Map<String, serde_json::Value>, observed: &Observed, given: &[(&str, String)]) {
    let Some(snapshot) = snapshot_with(observed, &HashSet::new(), None, given) else { return };
    store_rows_snapshot(entry, rows, observed, &snapshot);
}

/// Persist `rows` alongside `observed` and a pre-captured [`Snapshot`] at `entry`, clearing any transient captured
/// payloads before writing `observed.json`.
pub(crate) fn store_rows_snapshot(
    entry: &Path,
    rows: &serde_json::Map<String, serde_json::Value>,
    observed: &Observed,
    snapshot: &Snapshot,
) {
    let Some(dir) = entry.parent() else { return };
    if std::fs::create_dir_all(dir).is_err() {
        return;
    }
    let mut clean_obs;
    let obs_ref = if observed.captured.is_empty() {
        observed
    } else {
        clean_obs = observed.clone();
        clean_obs.clear_captured();
        &clean_obs
    };
    let rows_bytes = serde_json::to_vec(rows).expect("rows as JSON");
    let observed_bytes = serde_json::to_vec(obs_ref).expect("observations as JSON");
    let snapshot_bytes = serde_json::to_vec(snapshot).expect("a snapshot as JSON");
    // Written beside its place in a unique staging directory and published under `.lock`.
    let work = entry.with_extension(format!("tmp-{}", unique_suffix()));
    let _ = std::fs::remove_dir_all(&work);
    if std::fs::create_dir_all(&work).is_err()
        || std::fs::write(work.join("rows.json"), &rows_bytes).is_err()
        || std::fs::write(work.join("observed.json"), &observed_bytes).is_err()
        || std::fs::write(work.join("snapshot.json"), &snapshot_bytes).is_err()
    {
        let _ = std::fs::remove_dir_all(&work);
        return;
    }
    let Ok(_guard) = lock_dir(dir, true) else {
        let _ = std::fs::remove_dir_all(&work);
        return;
    };
    if entry.exists() {
        let _ = std::fs::remove_dir_all(entry);
    }
    if std::fs::rename(&work, entry).is_err() {
        let _ = std::fs::remove_dir_all(&work);
    }
}

/// Look up cached JSON bytes at `entry` (`value.json`, `observed.json`, `snapshot.json`) when every recorded
/// observation still holds. Safe under concurrent stores/eviction and refreshes unsettled snapshots under `.lock`.
pub fn lookup_value(entry: &Path, given: &[(&str, String)]) -> Option<Vec<u8>> {
    lookup_value_with_observed(entry, given).map(|(v, _)| v)
}

/// Like [`lookup_value`], also returning the entry's recorded [`Observed`] set.
pub fn lookup_value_with_observed(entry: &Path, given: &[(&str, String)]) -> Option<(Vec<u8>, Observed)> {
    lookup_value_with_snapshot(entry, given).map(|(v, o, _)| (v, o))
}

/// Like [`lookup_value_with_observed`], also returning the validated [`Snapshot`] so callers extending the
/// observations (e.g. adding scanned headers on top of a workspace catalog) can reuse the pre-resolution snapshot
/// without re-reading configuration files or absorbing edits made during scanning.
pub(crate) fn lookup_value_with_snapshot(entry: &Path, given: &[(&str, String)]) -> Option<(Vec<u8>, Observed, Snapshot)> {
    let dir = entry.parent()?;
    if !dir.is_dir() {
        return None;
    }
    let (observed_bytes, snapshot_bytes, value_bytes) = {
        let _guard = lock_dir(dir, false).ok()?;
        let observed_bytes = std::fs::read(entry.join("observed.json")).ok()?;
        let snapshot_bytes = std::fs::read(entry.join("snapshot.json")).ok()?;
        let value_bytes = std::fs::read(entry.join("value.json")).ok()?;
        (observed_bytes, snapshot_bytes, value_bytes)
    };
    let observed: Observed = serde_json::from_slice(&observed_bytes).ok()?;
    let recorded: Snapshot = serde_json::from_slice(&snapshot_bytes).ok()?;
    let now = snapshot_with(&observed, &HashSet::new(), Some(&recorded), given)?;
    if !now.same(&recorded) {
        return None;
    }
    if !recorded.settled() {
        if let Ok(snap_bytes) = serde_json::to_vec(&now)
            && let Ok(_guard) = lock_dir(dir, true)
            && std::fs::read(entry.join("observed.json")).ok().as_deref() == Some(observed_bytes.as_slice())
            && std::fs::read(entry.join("value.json")).ok().as_deref() == Some(value_bytes.as_slice())
        {
            let staging = entry.join(format!("snapshot.json.tmp-{}", unique_suffix()));
            if std::fs::write(&staging, &snap_bytes).is_ok() {
                if std::fs::rename(&staging, entry.join("snapshot.json")).is_err() {
                    let _ = std::fs::remove_file(&staging);
                }
            } else {
                let _ = std::fs::remove_file(&staging);
            }
            let _ = File::open(entry).and_then(|f| f.set_modified(std::time::SystemTime::now()));
        }
    } else if let Ok(_guard) = lock_dir(dir, false) {
        let _ = File::open(entry).and_then(|f| f.set_modified(std::time::SystemTime::now()));
    }
    Some((value_bytes, observed, now))
}

fn evict_entry_dirs(dir: &Path, keep_entry: &Path) {
    if let Ok(read_dir) = std::fs::read_dir(dir) {
        let native_checks = dir.ends_with("natives-check");
        let mut others = Vec::new();
        for entry in read_dir.flatten() {
            let path = entry.path();
            if path == keep_entry {
                continue;
            }
            if is_entry_name(&path) {
                if path.join("snapshot.json").is_file() || path.join("table.json").is_file() {
                    let modified = std::fs::metadata(&path).and_then(|m| m.modified()).unwrap_or(std::time::SystemTime::UNIX_EPOCH);
                    others.push((modified, path));
                }
            } else if native_checks
                && let Some((context, package)) = path.file_name().and_then(|n| n.to_str()).and_then(|n| n.split_once("-pkg-"))
                && is_entry_key(context) && is_entry_key(package)
                && entry.file_type().is_ok_and(|t| t.is_dir())
                && path.join("table.json").is_file()
            {
                // Suffixed package tables are unreachable. Drop them under the same lock as normal eviction.
                let _ = std::fs::remove_dir_all(path);
            }
        }
        others.sort_by(|a, b| b.0.cmp(&a.0));
        for (_, old) in others.into_iter().skip(KEEP.saturating_sub(1)) {
            let _ = std::fs::remove_dir_all(old);
        }
    }
}

/// Store cached JSON `value_bytes` alongside `observed` at `entry`, evicting entries beyond [`KEEP`].
pub fn store_value(entry: &Path, value_bytes: &[u8], observed: &Observed, given: &[(&str, String)]) -> bool {
    let Some(snapshot) = snapshot_with(observed, &HashSet::new(), None, given) else { return false };
    store_value_snapshot(entry, value_bytes, observed, &snapshot)
}

/// Persist cached JSON `value_bytes` alongside `observed` and a pre-captured [`Snapshot`] at `entry`.
pub(crate) fn store_value_snapshot(entry: &Path, value_bytes: &[u8], observed: &Observed, snapshot: &Snapshot) -> bool {
    let Some(dir) = entry.parent() else { return false };
    if std::fs::create_dir_all(dir).is_err() {
        return false;
    }
    let mut clean_obs;
    let obs_ref = if observed.captured.is_empty() {
        observed
    } else {
        clean_obs = observed.clone();
        clean_obs.clear_captured();
        &clean_obs
    };
    let observed_bytes = serde_json::to_vec(obs_ref).expect("observations as JSON");
    let snapshot_bytes = serde_json::to_vec(snapshot).expect("a snapshot as JSON");
    let work = entry.with_extension(format!("tmp-{}", unique_suffix()));
    let _ = std::fs::remove_dir_all(&work);
    if std::fs::create_dir_all(&work).is_err()
        || std::fs::write(work.join("value.json"), value_bytes).is_err()
        || std::fs::write(work.join("observed.json"), &observed_bytes).is_err()
        || std::fs::write(work.join("snapshot.json"), &snapshot_bytes).is_err()
    {
        let _ = std::fs::remove_dir_all(&work);
        return false;
    }
    let Ok(_guard) = lock_dir(dir, true) else {
        let _ = std::fs::remove_dir_all(&work);
        return false;
    };
    if entry.exists() {
        let _ = std::fs::remove_dir_all(entry);
    }
    if std::fs::rename(&work, entry).is_err() {
        let _ = std::fs::remove_dir_all(&work);
        return false;
    }
    let _ = File::open(entry).and_then(|f| f.set_modified(std::time::SystemTime::now()));
    evict_entry_dirs(dir, entry);
    true
}

#[derive(Serialize, Deserialize, Default)]
struct KeyedTable {
    next_seq: u64,
    snaps: Vec<KeyedSnapshot>,
    rows: std::collections::BTreeMap<String, KeyedRow>,
}

#[derive(Serialize, Deserialize)]
struct KeyedSnapshot {
    observed: Observed,
    snapshot: Snapshot,
}

#[derive(Serialize, Deserialize)]
struct KeyedRow {
    value: Vec<u8>,
    base_snap: usize,
    lib_snap: usize,
    seq: u64,
}

/// Look up cached JSON values for `keys` in a context-keyed table at `entry`, validating each referenced
/// base and per-row observation snapshot at most once per call (and settling any unsettled snapshots
/// opportunistically). A row hits iff both its shared base snapshot and its per-row snapshot match.
pub fn lookup_keyed_values(entry: &Path, keys: &[&str], given: &[(&str, String)]) -> Vec<(String, Vec<u8>)> {
    if keys.is_empty() {
        return Vec::new();
    }
    let Some(dir) = entry.parent() else { return Vec::new() };
    let table_path = entry.join("table.json");
    let raw = {
        let Ok(_guard) = lock_dir(dir, false) else { return Vec::new() };
        let Ok(raw) = std::fs::read(&table_path) else { return Vec::new() };
        raw
    };
    let Ok(mut table) = serde_json::from_slice::<KeyedTable>(&raw) else { return Vec::new() };
    enum CheckedSnap {
        Miss,
        SettledHit,
        Refreshed(Snapshot),
    }
    let mut checked: std::collections::HashMap<usize, CheckedSnap> = std::collections::HashMap::new();
    let mut settled_any = false;
    let mut check_snap = |snap_idx: usize| -> bool {
        if let Some(cached) = checked.get(&snap_idx) {
            return !matches!(cached, CheckedSnap::Miss);
        }
        let state = match table.snaps.get(snap_idx) {
            Some(ks) if ks.snapshot.settled() => {
                if matches_recorded_settled_observed(&ks.observed, &ks.snapshot, None, given) {
                    CheckedSnap::SettledHit
                } else {
                    CheckedSnap::Miss
                }
            }
            Some(ks) => {
                match snapshot_with(&ks.observed, &HashSet::new(), Some(&ks.snapshot), given)
                    .filter(|now| now.same(&ks.snapshot))
                {
                    Some(now) => {
                        settled_any = true;
                        CheckedSnap::Refreshed(now)
                    }
                    None => CheckedSnap::Miss,
                }
            }
            None => CheckedSnap::Miss,
        };
        let ok = !matches!(state, CheckedSnap::Miss);
        checked.insert(snap_idx, state);
        ok
    };
    let mut hits = Vec::new();
    for &key in keys {
        let Some(row) = table.rows.get(key) else { continue };
        if check_snap(row.base_snap) && check_snap(row.lib_snap) {
            hits.push((key.to_owned(), row.value.clone()));
        }
    }
    if !hits.is_empty() {
        if settled_any {
            for (idx, settled) in checked {
                if let CheckedSnap::Refreshed(now) = settled
                    && let Some(ks) = table.snaps.get_mut(idx)
                    && !ks.snapshot.settled()
                {
                    ks.snapshot = now;
                }
            }
            if let Ok(new_bytes) = serde_json::to_vec(&table)
                && let Ok(_guard) = lock_dir(dir, true)
                && std::fs::read(&table_path).ok().as_deref() == Some(raw.as_slice())
            {
                let staging = entry.join(format!("table.json.tmp-{}", unique_suffix()));
                if std::fs::write(&staging, &new_bytes).is_ok() {
                    if std::fs::rename(&staging, &table_path).is_err() {
                        let _ = std::fs::remove_file(&staging);
                    }
                } else {
                    let _ = std::fs::remove_file(&staging);
                }
                let _ = File::open(entry).and_then(|f| f.set_modified(std::time::SystemTime::now()));
            }
        } else if let Ok(_guard) = lock_dir(dir, false) {
            let _ = File::open(entry).and_then(|f| f.set_modified(std::time::SystemTime::now()));
        }
    }
    hits
}

/// Merge `(key, value_bytes, row_observed)` rows sharing `base_observed` into the context-keyed table at `entry`
/// (snapshotting `base_observed` once and each row's isolated observations independently), bounding row retention
/// at [`MAX_KEYED_ROWS`] (LRU), compacting unreferenced snapshots, and bounding context entries in `entry`'s
/// parent directory at [`KEEP`].
pub fn store_keyed_values(
    entry: &Path,
    base_observed: &Observed,
    rows: &[(&str, &[u8], &Observed)],
    given: &[(&str, String)],
) -> bool {
    store_keyed_values_capped(entry, base_observed, rows, given, MAX_KEYED_ROWS)
}

/// Merge `(key, value_bytes, row_observed, row_snapshot)` rows sharing `(base_observed, base_snapshot)` into
/// the context-keyed table at `entry` without re-reading disk, clearing any transient captured values before
/// persisting `table.json`.
pub(crate) fn store_keyed_values_snapshots(
    entry: &Path,
    base_observed: &Observed,
    base_snapshot: &Snapshot,
    rows: &[(&str, &[u8], &Observed, &Snapshot)],
) -> bool {
    store_keyed_values_snapshots_capped(entry, base_observed, base_snapshot, rows, MAX_KEYED_ROWS)
}

fn store_keyed_values_capped(
    entry: &Path,
    base_observed: &Observed,
    rows: &[(&str, &[u8], &Observed)],
    given: &[(&str, String)],
    max_rows: usize,
) -> bool {
    if rows.is_empty() {
        return true;
    }
    let Some(base_snapshot) = snapshot_with(base_observed, &HashSet::new(), None, given) else { return false };
    let mut prepared: Vec<(&str, &[u8], &Observed, Snapshot)> = Vec::with_capacity(rows.len());
    for &(k, v, row_obs) in rows {
        if let Some(snap) = snapshot_with(row_obs, &HashSet::new(), None, given) {
            prepared.push((k, v, row_obs, snap));
        }
    }
    if prepared.is_empty() {
        return false;
    }
    let refs: Vec<(&str, &[u8], &Observed, &Snapshot)> =
        prepared.iter().map(|(k, v, o, s)| (*k, *v, *o, s)).collect();
    store_keyed_values_snapshots_capped(entry, base_observed, &base_snapshot, &refs, max_rows)
}

fn store_keyed_values_snapshots_capped(
    entry: &Path,
    base_observed: &Observed,
    base_snapshot: &Snapshot,
    rows: &[(&str, &[u8], &Observed, &Snapshot)],
    max_rows: usize,
) -> bool {
    if rows.is_empty() {
        return true;
    }
    let Some(dir) = entry.parent() else { return false };
    if std::fs::create_dir_all(dir).is_err() {
        return false;
    }
    let Ok(_guard) = lock_dir(dir, true) else { return false };
    let table_path = entry.join("table.json");
    let mut table: KeyedTable = std::fs::read(&table_path)
        .ok()
        .and_then(|b| serde_json::from_slice(&b).ok())
        .unwrap_or_default();
    let base_idx = table.snaps.len();
    let mut clean_base = base_observed.clone();
    clean_base.clear_captured();
    table.snaps.push(KeyedSnapshot { observed: clean_base, snapshot: base_snapshot.clone() });
    for &(k, v, row_obs, row_snap) in rows {
        let lib_idx = table.snaps.len();
        let mut clean_row = row_obs.clone();
        clean_row.clear_captured();
        table.snaps.push(KeyedSnapshot { observed: clean_row, snapshot: row_snap.clone() });
        let seq = table.next_seq;
        table.next_seq = table.next_seq.wrapping_add(1);
        table.rows.insert(k.to_owned(), KeyedRow { value: v.to_vec(), base_snap: base_idx, lib_snap: lib_idx, seq });
    }
    if table.rows.len() > max_rows {
        let mut by_age: Vec<(u64, String)> = table.rows.iter().map(|(k, r)| (r.seq, k.clone())).collect();
        by_age.sort_by_key(|(seq, _)| *seq);
        let drop_n = table.rows.len() - max_rows;
        for (_, old_key) in by_age.into_iter().take(drop_n) {
            table.rows.remove(&old_key);
        }
    }
    // Compact snapshots to only those still referenced by surviving rows.
    let mut used = vec![false; table.snaps.len()];
    for row in table.rows.values() {
        if let Some(slot) = used.get_mut(row.base_snap) {
            *slot = true;
        }
        if let Some(slot) = used.get_mut(row.lib_snap) {
            *slot = true;
        }
    }
    let mut remap = vec![0usize; table.snaps.len()];
    let mut new_snaps = Vec::with_capacity(table.snaps.len());
    for (old_idx, ks) in table.snaps.into_iter().enumerate() {
        if used[old_idx] {
            remap[old_idx] = new_snaps.len();
            new_snaps.push(ks);
        }
    }
    table.snaps = new_snaps;
    for row in table.rows.values_mut() {
        row.base_snap = remap[row.base_snap];
        row.lib_snap = remap[row.lib_snap];
    }
    let Ok(bytes) = serde_json::to_vec(&table) else { return false };
    if entry.is_dir() {
        let staging = entry.join(format!("table.json.tmp-{}", unique_suffix()));
        if std::fs::write(&staging, &bytes).is_err() || std::fs::rename(&staging, &table_path).is_err() {
            let _ = std::fs::remove_file(&staging);
            return false;
        }
    } else {
        let work = entry.with_extension(format!("tmp-{}", unique_suffix()));
        let _ = std::fs::remove_dir_all(&work);
        if std::fs::create_dir_all(&work).is_err() || std::fs::write(work.join("table.json"), &bytes).is_err() {
            let _ = std::fs::remove_dir_all(&work);
            return false;
        }
        if entry.exists() {
            let _ = std::fs::remove_dir_all(entry);
        }
        if std::fs::rename(&work, entry).is_err() {
            let _ = std::fs::remove_dir_all(&work);
            return false;
        }
    }
    let _ = File::open(entry).and_then(|f| f.set_modified(std::time::SystemTime::now()));
    evict_entry_dirs(dir, entry);
    true
}

/// Add what `more` observed to `o`: its observations, and the processes it started that `o` has not.
pub fn merge(o: &mut Observed, more: Observed) {
    o.read.extend(more.read);
    o.read_details.extend(more.read_details);
    o.listed.extend(more.listed);
    o.stat.extend(more.stat);
    o.lstat.extend(more.lstat);
    o.stat_untracked |= more.stat_untracked;
    o.real.extend(more.real);
    o.env.extend(more.env);
    o.cwd |= more.cwd;
    for s in more.spawned {
        if !o.spawned.contains(&s) { o.spawned.push(s); }
    }
}

/// Merge two `(Observed, Snapshot)` pairs without re-reading disk, returning `None` if any overlapping path,
/// directory listing, stat/lstat/realpath, env variable, or spawned query disagrees between the two snapshots.
pub(crate) fn merge_with_snapshot(
    base_obs: &Observed,
    base_snap: &Snapshot,
    more_obs: &Observed,
    more_snap: &Snapshot,
) -> Option<(Observed, Snapshot)> {
    let valid_lens = |o: &Observed, s: &Snapshot| {
        o.read.len() == s.read.len()
            && o.read.len() == s.stamps.len()
            && o.listed.len() == s.listed.len()
            && o.stat.len() == s.stat.len()
            && o.lstat.len() == s.lstat.len()
            && o.real.len() == s.real.len()
            && o.env.len() == s.env.len()
            && o.spawned.len() == s.spawned.len()
    };
    if !valid_lens(base_obs, base_snap) || !valid_lens(more_obs, more_snap) {
        return None;
    }
    let taken = base_snap.taken.min(more_snap.taken);
    let mut read_map: std::collections::BTreeMap<PathBuf, (Option<Stamp>, Content)> = std::collections::BTreeMap::new();
    for (p, (&st, c)) in base_obs.read.iter().zip(base_snap.stamps.iter().zip(&base_snap.read)) {
        read_map.insert(p.clone(), (st, c.clone()));
    }
    for (p, (&st, c)) in more_obs.read.iter().zip(more_snap.stamps.iter().zip(&more_snap.read)) {
        if let Some((prev_st, prev_c)) = read_map.get_mut(p) {
            if prev_c != c {
                return None;
            }
            if prev_st.is_none() {
                *prev_st = st;
            }
        } else {
            read_map.insert(p.clone(), (st, c.clone()));
        }
    }
    fn merge_map<K: Ord + Clone, V: PartialEq + Clone>(
        a_keys: &std::collections::BTreeSet<K>,
        a_vals: &[V],
        b_keys: &std::collections::BTreeSet<K>,
        b_vals: &[V],
    ) -> Option<(std::collections::BTreeSet<K>, Vec<V>)> {
        let mut map: std::collections::BTreeMap<K, V> = std::collections::BTreeMap::new();
        for (k, v) in a_keys.iter().zip(a_vals) {
            map.insert(k.clone(), v.clone());
        }
        for (k, v) in b_keys.iter().zip(b_vals) {
            if let Some(prev) = map.get(k) {
                if prev != v {
                    return None;
                }
            } else {
                map.insert(k.clone(), v.clone());
            }
        }
        let mut keys = std::collections::BTreeSet::new();
        let mut vals = Vec::with_capacity(map.len());
        for (k, v) in map {
            keys.insert(k);
            vals.push(v);
        }
        Some((keys, vals))
    }
    let (listed, listed_vals) = merge_map(&base_obs.listed, &base_snap.listed, &more_obs.listed, &more_snap.listed)?;
    let (stat, stat_vals) = merge_map(&base_obs.stat, &base_snap.stat, &more_obs.stat, &more_snap.stat)?;
    let (lstat, lstat_vals) = merge_map(&base_obs.lstat, &base_snap.lstat, &more_obs.lstat, &more_snap.lstat)?;
    let (real, real_vals) = merge_map(&base_obs.real, &base_snap.real, &more_obs.real, &more_snap.real)?;
    let (env, env_vals) = merge_map(&base_obs.env, &base_snap.env, &more_obs.env, &more_snap.env)?;

    let mut spawned = base_obs.spawned.clone();
    let mut spawned_vals = base_snap.spawned.clone();
    for (s, out) in more_obs.spawned.iter().zip(&more_snap.spawned) {
        if let Some(idx) = spawned.iter().position(|prev| prev == s) {
            if &spawned_vals[idx] != out {
                return None;
            }
        } else {
            spawned.push(s.clone());
            spawned_vals.push(out.clone());
        }
    }

    let mut read = std::collections::BTreeSet::new();
    let mut stamps = Vec::with_capacity(read_map.len());
    let mut read_vals = Vec::with_capacity(read_map.len());
    for (p, (st, c)) in read_map {
        read.insert(p);
        stamps.push(st);
        read_vals.push(c);
    }
    let mut read_details = base_obs.read_details.clone();
    read_details.extend(more_obs.read_details.iter().cloned());
    let out_obs = Observed {
        read,
        read_details,
        listed,
        stat,
        lstat,
        stat_untracked: base_obs.stat_untracked || more_obs.stat_untracked,
        real,
        env,
        spawned,
        cwd: base_obs.cwd || more_obs.cwd,
        ..Observed::default()
    };
    let out_snap = Snapshot {
        taken,
        stamps,
        read: read_vals,
        listed: listed_vals,
        stat: stat_vals,
        lstat: lstat_vals,
        real: real_vals,
        env: env_vals,
        spawned: spawned_vals,
    };
    Some((out_obs, out_snap))
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A directory of its own for test `name`, removed when dropped.
    struct Dir(PathBuf);
    impl Dir {
        fn new(name: &str) -> Dir {
            let d = std::env::temp_dir().join(format!("leap-plan-cache-{name}-{}", std::process::id()));
            let _ = std::fs::remove_dir_all(&d);
            std::fs::create_dir_all(&d).unwrap();
            Dir(d)
        }
        fn path(&self) -> &Path { &self.0 }
    }
    impl Drop for Dir {
        fn drop(&mut self) { let _ = std::fs::remove_dir_all(&self.0); }
    }

    fn plan(dir: &Path) -> Plan {
        let file = std::fs::canonicalize(dir.join("A.lean")).unwrap();
        let json = serde_json::json!({"root": "r", "targets": [], "env": [], "natives": [], "modules": [{"name": "A", "file": file, "package": "r",
            "module": false, "imports": [], "settings": [], "precompile": false}]});
        serde_json::from_str(&json.to_string()).unwrap()
    }

    /// A variable the run is given is observed by the value it is given, not this process's: a build, which sets the
    /// resolver's githash in its own environment, and the language server, which gives it to the run, read one entry.
    #[test]
    fn snapshot_reads_a_given_variable_by_its_given_value() {
        let dir = Dir::new("given");
        let d = dir.path();
        std::fs::write(d.join("A.lean"), "def a := 1\n").unwrap();
        let mut o = Observed::default();
        o.env.insert("LEAP_PLAN_CACHE_TEST_GIVEN".into());
        let p = plan(d);
        let given = |v: &str| [("LEAP_PLAN_CACHE_TEST_GIVEN", v.to_string())];
        let base = snapshot(&o, &p, None, &given("leap-1")).unwrap();
        assert!(snapshot(&o, &p, Some(&base), &given("leap-1")).unwrap().same(&base), "the same given value");
        assert!(!snapshot(&o, &p, Some(&base), &given("leap-2")).unwrap().same(&base), "another given value");
        assert!(!snapshot(&o, &p, Some(&base), &[]).unwrap().same(&base), "not given, and unset in this process");
    }

    /// Each kind of observation of the file system and of processes, changed, changes the snapshot; an edit below a
    /// module's header does not. (Variables, which a test cannot set beside other threads, are plan-cache.sh's.)
    #[test]
    fn snapshot_follows_each_observation() {
        let dir = Dir::new("snapshot");
        let d = dir.path();
        std::fs::write(d.join("lakefile.lean"), "package r\n").unwrap();
        std::fs::write(d.join("A.lean"), "import B\ndef a := 1\n").unwrap();
        std::fs::create_dir(d.join("src")).unwrap();
        let mut o = Observed::default();
        o.read.extend([d.join("lakefile.lean"), d.join("A.lean"), d.join("manifest.json")]);
        o.listed.insert(d.join("src"));
        o.stat.insert(d.join("B.lean"));
        o.lstat.insert(d.join("link"));
        o.real.insert(d.join("C.lean"));
        o.spawned.push(Spawn { cmd: "git".into(), args: vec!["rev-parse".into(), "--is-inside-work-tree".into()], cwd: d.to_owned(),
            env: Vec::new(), inherit_env: true, capture_stdout: true });
        let p = plan(d);
        let base = snapshot(&o, &p, None, &[]).unwrap();
        let same = |what: &str| assert!(snapshot(&o, &p, Some(&base), &[]).unwrap().same(&base), "{what}");
        let differs = |what: &str| assert!(!snapshot(&o, &p, Some(&base), &[]).unwrap().same(&base), "{what}");
        std::fs::write(d.join("A.lean"), "import B\ndef a := 2\n").unwrap();
        same("an edit below the header");
        let steps: Vec<(&str, Box<dyn Fn() + '_>, Box<dyn Fn() + '_>)> = vec![
            ("the lakefile", Box::new(|| std::fs::write(d.join("lakefile.lean"), "package s\n").unwrap()),
                Box::new(|| std::fs::write(d.join("lakefile.lean"), "package r\n").unwrap())),
            ("a module's header", Box::new(|| std::fs::write(d.join("A.lean"), "import B\nimport C\ndef a := 2\n").unwrap()),
                Box::new(|| std::fs::write(d.join("A.lean"), "import B\ndef a := 2\n").unwrap())),
            ("a missing file read", Box::new(|| std::fs::write(d.join("manifest.json"), "{}").unwrap()),
                Box::new(|| std::fs::remove_file(d.join("manifest.json")).unwrap())),
            ("a listing", Box::new(|| std::fs::write(d.join("src/New.lean"), "").unwrap()),
                Box::new(|| std::fs::remove_file(d.join("src/New.lean")).unwrap())),
            ("a stat", Box::new(|| std::fs::create_dir(d.join("B.lean")).unwrap()),
                Box::new(|| std::fs::remove_dir(d.join("B.lean")).unwrap())),
            ("an lstat", Box::new(|| std::os::unix::fs::symlink("A.lean", d.join("link")).unwrap()),
                Box::new(|| std::fs::remove_file(d.join("link")).unwrap())),
            ("a resolved path", Box::new(|| std::fs::write(d.join("C.lean"), "").unwrap()),
                Box::new(|| std::fs::remove_file(d.join("C.lean")).unwrap())),
            ("a query's output", Box::new(|| { std::process::Command::new("git").arg("init").arg("-q").arg(d).status().unwrap(); }),
                Box::new(|| std::fs::remove_dir_all(d.join(".git")).unwrap())),
        ];
        for (what, change, undo) in steps {
            change();
            differs(what);
            undo();
            same(what);
        }
        o.spawned.push(Spawn { cmd: "git".into(), args: vec!["fetch".into()], cwd: d.to_owned(), env: Vec::new(), inherit_env: true, capture_stdout: true });
        assert!(snapshot(&o, &p, None, &[]).is_none(), "a run that starts a process other than a query");
    }

    /// The processes Lake starts to compare a dependency's checkout with the manifest are queries; others are not.
    #[test]
    fn lakes_git_queries() {
        let git = |args: &[&str]| Spawn { cmd: "git".into(), args: args.iter().map(|a| a.to_string()).collect(), cwd: "/".into(),
            env: Vec::new(), inherit_env: true, capture_stdout: true };
        for args in [&["rev-parse", "--verify", "--end-of-options", "HEAD"][..], &["remote", "get-url", "origin"], &["diff", "--exit-code", "HEAD"]] {
            assert!(is_query(&git(args)), "{args:?}");
        }
        for args in [&["diff", "--exit-code", "--output=x", "HEAD"][..], &["fetch"], &["checkout", "--detach", "HEAD"], &["clone", "a", "b"]] {
            assert!(!is_query(&git(args)), "{args:?}");
        }
    }

    #[test]
    fn lookup_serves_an_entry_while_its_observations_hold() {
        let dir = Dir::new("lookup");
        let d = dir.path();
        std::fs::write(d.join("A.lean"), "def a := 1\n").unwrap();
        std::fs::write(d.join("lakefile.lean"), "package r\n").unwrap();
        let p = plan(d);
        let mut o = Observed::default();
        o.read.insert(d.join("lakefile.lean"));
        let entry = d.join("plans").join(key(d, d, d, d, &[]));
        assert!(store_plan(&entry, &p, &o, &[]));
        let hit = lookup(&entry, &[]).expect("cache hit");
        assert_eq!(hit.modules.len(), 1);
        assert_eq!(hit.modules[0].name, "A");
        std::fs::write(d.join("lakefile.lean"), "package s\n").unwrap();
        assert!(lookup(&entry, &[]).is_none());
        assert_ne!(key(d, d, d, d, &[]), key(d, d, d, d, &["T".into()]), "the targets");
        assert_ne!(key(d, d, d, d, &[]), key(&d.join("other"), d, d, d, &[]), "the resolver, named by its set's key");
    }

    /// Concurrent stores, lookups (including unsettled snapshot updates), refreshes, and KEEP eviction
    /// on the same key and across > KEEP distinct target keys must never panic, leak staging dirs,
    /// or cross-contaminate plans across keys.
    #[test]
    fn concurrent_same_key_distinct_targets_eviction_and_refresh() {
        let dir = Dir::new("concurrent");
        let d = dir.path().to_path_buf();
        let plans_dir = d.join("plans");
        std::fs::write(d.join("lakefile.lean"), "package r\n").unwrap();
        let mut target_plans: Vec<(String, PathBuf, Vec<u8>, Vec<PathBuf>, Observed)> = Vec::new();
        for i in 0..14usize {
            let name = format!("M{i}");
            let src = d.join(format!("{name}.lean"));
            std::fs::write(&src, format!("def v{i} := {i}\n")).unwrap();
            let canon = std::fs::canonicalize(&src).unwrap();
            let json = serde_json::json!({
                "root": "r",
                "targets": [{"target": name, "modules": [name], "exe": null}],
                "env": [],
                "natives": [],
                "modules": [{
                    "name": name, "file": canon, "package": "r",
                    "module": false, "imports": [], "settings": [], "precompile": false
                }]
            });
            let bytes = serde_json::to_vec(&json).unwrap();
            let entry = plans_dir.join(key(&d, &d, &d, &d, &[name.clone()]));
            let mut o = Observed::default();
            o.read.insert(d.join("lakefile.lean"));
            o.read.insert(canon.clone());
            target_plans.push((name, entry, bytes, vec![canon], o));
        }

        // Phase 1: 8 threads hammering the SAME key with store_bytes, lookup (unsettled!), and refresh.
        let lakefile = d.join("lakefile.lean");
        let lakefile_ref = lakefile.as_path();
        let (same_name, same_entry, same_bytes, same_sources, same_obs) = &target_plans[0];
        std::thread::scope(|s| {
            for t in 0..8usize {
                s.spawn(move || {
                    for iter in 0..30usize {
                        match (t + iter) % 3 {
                            0 => assert!(store_bytes(same_entry, same_bytes, same_sources, same_obs, &[])),
                            1 => {
                                if let Some(p) = lookup(same_entry, &[]) {
                                    assert_eq!(p.modules.len(), 1);
                                    assert_eq!(p.modules[0].name, *same_name);
                                    assert_eq!(p.targets[0].target, *same_name);
                                }
                            }
                            _ => refresh_file(same_entry, lakefile_ref, b"package r\n", None),
                        }
                    }
                });
            }
        });
        let p = lookup(same_entry, &[]).expect("same-key entry valid after concurrent ops");
        assert_eq!(p.modules[0].name, *same_name);

        // Phase 2: 14 threads hammering 14 distinct keys (> KEEP=8) concurrently to trigger eviction
        // alongside lookups and refreshes.
        std::thread::scope(|s| {
            for (name, entry, bytes, sources, obs) in &target_plans {
                s.spawn(move || {
                    for iter in 0..20usize {
                        assert!(store_bytes(entry, bytes, sources, obs, &[]));
                        if let Some(p) = lookup(entry, &[]) {
                            assert_eq!(p.modules.len(), 1, "key {name} iter {iter}");
                            assert_eq!(p.modules[0].name, *name, "cross-contaminated plan for {name}");
                            assert_eq!(p.targets[0].target, *name);
                        }
                        if iter % 2 == 0 {
                            refresh_file(entry, lakefile_ref, b"package r\n", None);
                        }
                    }
                });
            }
        });

        // Verify eviction invariant and zero leaked staging directories.
        let mut live_entries = 0usize;
        for e in std::fs::read_dir(&plans_dir).unwrap().map(|e| e.unwrap()) {
            let p = e.path();
            let fname = p.file_name().unwrap().to_string_lossy();
            assert!(!fname.contains(".tmp-"), "leaked staging dir: {fname}");
            if is_entry_name(&p) {
                live_entries += 1;
                assert!(p.join("plan.json").is_file() && p.join("observed.json").is_file() && p.join("snapshot.json").is_file());
            }
        }
        assert!(live_entries <= KEEP, "eviction failed: {live_entries} > {KEEP}");
        assert!(live_entries >= 1, "cache unexpectedly empty");

        // Phase 3: Concurrent lookup_rows + store_rows on same key.
        let rows_entry = d.join("options").join(key(&d, &d, &d, &d, &[]));
        let mut rows_obs = Observed::default();
        rows_obs.read.insert(d.join("lakefile.lean"));
        let rows_entry_ref = &rows_entry;
        let rows_obs_ref = &rows_obs;
        std::thread::scope(|s| {
            for t in 0..6usize {
                s.spawn(move || {
                    let mut map = serde_json::Map::new();
                    map.insert(format!("K{t}"), serde_json::json!(t));
                    for _ in 0..25 {
                        store_rows(rows_entry_ref, &map, rows_obs_ref, &[]);
                        if let Some((got, _)) = lookup_rows(rows_entry_ref, &[]) {
                            assert_eq!(got.len(), 1);
                        }
                    }
                });
            }
        });
    }

    /// A read file whose stamp is the recorded one, from before the racy window, holds what the snapshot recorded
    /// without being read; one whose stamp differs is read.
    #[test]
    fn stamps_spare_unchanged_files() {
        let dir = Dir::new("stamps");
        let d = dir.path();
        std::fs::write(d.join("lakefile.lean"), "package r\n").unwrap();
        std::fs::write(d.join("A.lean"), "def a := 1\n").unwrap();
        let mut o = Observed::default();
        o.read.insert(d.join("lakefile.lean"));
        let p = plan(d);
        let mut recorded = snapshot(&o, &p, None, &[]).unwrap();
        recorded.read[0] = Content::Hash(String::from("recorded"));
        assert!(!snapshot(&o, &p, Some(&recorded), &[]).unwrap().same(&recorded), "a file modified within the racy window is read");
        recorded.taken += 2 * RACY;
        assert!(snapshot(&o, &p, Some(&recorded), &[]).unwrap().same(&recorded), "an unchanged stamp keeps what was recorded");
        std::fs::write(d.join("lakefile.lean"), "package rs\n").unwrap();
        assert!(!snapshot(&o, &p, Some(&recorded), &[]).unwrap().same(&recorded), "a changed stamp is read");
    }

    /// Retargeting a symlinked `.lean` source file invalidates the cached plan even when the old target stays on disk
    /// with identical header/content.
    #[test]
    fn retargeting_symlinked_source_invalidates_plan_cache_while_old_target_remains() {
        let dir = Dir::new("sym-retarget");
        let d = dir.path();
        let (t1, t2, link) = (d.join("target1.lean"), d.join("target2.lean"), d.join("A.lean"));
        std::fs::write(&t1, "def a := 1\n").unwrap();
        std::fs::write(&t2, "def a := 1\n").unwrap();
        std::os::unix::fs::symlink(&t1, &link).unwrap();

        let json = serde_json::json!({"root": "r", "targets": [], "env": [], "natives": [], "modules": [{"name": "A",
            "file": &link, "package": "r", "module": false, "imports": [], "settings": [], "precompile": false}]});
        let p: Plan = serde_json::from_str(&json.to_string()).unwrap();

        let mut o = Observed::default();
        o.read.insert(link.clone());
        o.real.insert(link.clone());
        let entry = d.join("plans").join(key(d, d, d, d, &[]));
        std::fs::create_dir_all(entry.parent().unwrap()).unwrap();
        assert!(store_plan(&entry, &p, &o, &[]));
        assert!(lookup(&entry, &[]).is_some());

        std::fs::remove_file(&link).unwrap();
        std::os::unix::fs::symlink(&t2, &link).unwrap();
        assert!(t1.is_file(), "old target stays present on disk");
        assert!(lookup(&entry, &[]).is_none(), "retargeting symlinked source must miss plan cache");
    }

    #[test]
    fn native_check_write_removes_only_obsolete_package_tables() {
        let dir = Dir::new("obsolete-native-tables");
        let cache = dir.path().join("natives-check");
        let key = "0123456789abcdef0123456789abcdef";
        let old = format!("{key}-pkg-{key}");
        let table = |path: &Path| {
            std::fs::create_dir_all(path).unwrap();
            std::fs::write(path.join("table.json"), "{}").unwrap();
        };
        for i in 0..12 {
            table(&cache.join(format!("{i:032x}-pkg-{key}")));
        }
        let untouched = [
            cache.join(format!("{old}.tmp-123-4")),
            cache.join(format!("{key}-pkg-short")),
            cache.join(format!("{}-pkg-{key}", key.to_uppercase())),
            dir.path().join("catalog").join(&old),
        ];
        for path in &untouched {
            table(path);
        }
        let unrelated = cache.join(&old);
        std::fs::create_dir(&unrelated).unwrap();
        let link = cache.join(format!("{key}-pkg-{:032x}", 42));
        std::os::unix::fs::symlink(&untouched[0], &link).unwrap();

        let obs = Observed::default();
        for root in [&cache, &dir.path().join("catalog")] {
            let entry = root.join(key);
            assert!(store_keyed_values(&entry, &obs, &[("lib", b"value", &obs)], &[]));
            assert_eq!(lookup_keyed_values(&entry, &["lib"], &[]).len(), 1);
        }
        for i in 0..12 {
            assert!(!cache.join(format!("{i:032x}-pkg-{key}")).exists());
        }
        assert!(untouched.iter().all(|p| p.join("table.json").is_file()));
        assert!(unrelated.is_dir() && link.is_symlink() && cache.join(".lock").is_file());
    }

    #[test]
    fn keyed_values_retain_more_than_keep_rows_with_independent_snapshots_and_bounds() {
        let dir = Dir::new("keyed-values");
        let base_file = dir.0.join("lakefile.lean");
        let shared_h = dir.0.join("common.h");
        let a_file = dir.0.join("a.c");
        let b_file = dir.0.join("b.c");
        std::fs::write(&base_file, "-- lakefile v1\n").unwrap();
        std::fs::write(&shared_h, "#define X 1\n").unwrap();
        std::fs::write(&a_file, "int a = 1;\n").unwrap();
        std::fs::write(&b_file, "int b = 1;\n").unwrap();
        let mut obs_base = Observed::default();
        obs_base.read.insert(base_file.clone());
        let mut obs_a = Observed::default();
        obs_a.read.insert(shared_h.clone());
        obs_a.read.insert(a_file.clone());
        let mut obs_b = Observed::default();
        obs_b.read.insert(shared_h.clone());
        obs_b.read.insert(b_file.clone());

        let cache_dir = dir.0.join("natives-check");
        let ctx = cache_dir.join("00000000000000000000000000000001");
        // Store 12 rows (> KEEP=8) in one batch with isolated per-row observations.
        let owned: Vec<(String, Vec<u8>)> = (1..=12)
            .map(|i| (format!("pkg Nat{i}"), format!("{{\"lib\":\"Nat{i}\"}}").into_bytes()))
            .collect();
        let rows: Vec<(&str, &[u8], &Observed)> = owned
            .iter()
            .enumerate()
            .map(|(idx, (k, v))| (k.as_str(), v.as_slice(), if idx == 0 { &obs_a } else { &obs_b }))
            .collect();
        assert!(store_keyed_values(&ctx, &obs_base, &rows, &[]));
        let keys: Vec<&str> = owned.iter().map(|(k, _)| k.as_str()).collect();
        assert_eq!(lookup_keyed_values(&ctx, &keys, &[]).len(), 12);

        // Editing exclusive a.c invalidates only Nat1; Nat2..Nat12 remain warm.
        std::fs::write(&a_file, "int a = 2;\n").unwrap();
        let after_a = lookup_keyed_values(&ctx, &["pkg Nat1", "pkg Nat2", "pkg Nat12"], &[]);
        assert_eq!(after_a.len(), 2);
        assert!(after_a.iter().any(|(k, _)| k == "pkg Nat2"));
        assert!(after_a.iter().any(|(k, _)| k == "pkg Nat12"));

        // Editing shared common.h invalidates remaining rows too.
        std::fs::write(&shared_h, "#define X 2\n").unwrap();
        assert!(lookup_keyed_values(&ctx, &["pkg Nat2", "pkg Nat12"], &[]).is_empty());

        // Re-store fresh rows and verify editing shared base_file invalidates all rows.
        assert!(store_keyed_values(&ctx, &obs_base, &[("pkg A", b"A", &obs_a), ("pkg B", b"B", &obs_b)], &[]));
        assert_eq!(lookup_keyed_values(&ctx, &["pkg A", "pkg B"], &[]).len(), 2);
        std::fs::write(&base_file, "-- lakefile v2\n").unwrap();
        assert!(lookup_keyed_values(&ctx, &["pkg A", "pkg B"], &[]).is_empty());

        // Bounded retention: cap at 4 rows drops oldest rows and compacts unreferenced snapshots.
        assert!(store_keyed_values_capped(
            &ctx,
            &obs_base,
            &[
                ("pkg K1", b"1", &obs_b),
                ("pkg K2", b"2", &obs_b),
                ("pkg K3", b"3", &obs_b),
                ("pkg K4", b"4", &obs_b),
                ("pkg K5", b"5", &obs_b),
            ],
            &[],
            4,
        ));
        let table: KeyedTable = serde_json::from_slice(&std::fs::read(ctx.join("table.json")).unwrap()).unwrap();
        assert_eq!(table.rows.len(), 4);
        assert!(!table.rows.contains_key("pkg K1"));
        assert!(table.rows.contains_key("pkg K5"));
        // 1 shared base_snap + 4 per-row lib_snaps = 5 surviving snapshots (older ones compacted away).
        assert_eq!(table.snaps.len(), 5, "unreferenced snapshots must be compacted away");
    }

    #[test]
    fn store_keyed_values_snapshots_clears_captured_and_preserves_point_of_use_hash() {
        let dir = Dir::new("keyed-snapshots");
        let base_file = dir.0.join("lakefile.lean");
        let lib_file = dir.0.join("c.c");
        std::fs::write(&base_file, "-- v1\n").unwrap();
        std::fs::write(&lib_file, "int x = 1;\n").unwrap();

        let h_base = blake3::hash(b"-- v1\n").to_hex().to_string();
        let h_lib = blake3::hash(b"int x = 1;\n").to_hex().to_string();
        let mut obs_base = Observed::default();
        obs_base.read.insert(base_file.clone());
        obs_base.env.insert("LAKE_NO_CACHE".into());
        obs_base.captured.read.insert(
            base_file.clone(),
            (None, lean_rt::prims::io::CapturedReadContent::Hash(h_base)),
        );
        obs_base.captured.env.insert("LAKE_NO_CACHE".into(), Some("1".into()));

        let mut obs_lib = Observed::default();
        obs_lib.read.insert(lib_file.clone());
        obs_lib.captured.read.insert(
            lib_file.clone(),
            (None, lean_rt::prims::io::CapturedReadContent::Hash(h_lib)),
        );

        let given = [("LAKE_NO_CACHE", "1".into())];
        // Mismatched given env must be rejected at snapshot capture time.
        assert!(snapshot_from_observed(&obs_base, &[("LAKE_NO_CACHE", "0".into())]).is_none());
        let base_snap = snapshot_from_observed(&obs_base, &given).expect("base snapshot from captured");
        let lib_snap = snapshot_from_observed(&obs_lib, &given).expect("lib snapshot from captured");

        // Concurrent edit after capture: storing the pre-captured snapshot must record v1, not v2.
        std::fs::write(&lib_file, "int x = 2;\n").unwrap();

        let ctx = dir.0.join("natives-check/00000000000000000000000000000002");
        assert!(store_keyed_values_snapshots(
            &ctx,
            &obs_base,
            &base_snap,
            &[("pkg Lib", b"ok", &obs_lib, &lib_snap)],
        ));
        // Edited disk content must miss (no stale hit).
        assert!(lookup_keyed_values(&ctx, &["pkg Lib"], &given).is_empty());
        // Restoring v1 must hit with matching env, and miss with a different env.
        std::fs::write(&lib_file, "int x = 1;\n").unwrap();
        assert!(lookup_keyed_values(&ctx, &["pkg Lib"], &[("LAKE_NO_CACHE", "0".into())]).is_empty());
        let hits = lookup_keyed_values(&ctx, &["pkg Lib"], &given);
        assert_eq!(hits.len(), 1);
        assert_eq!(hits[0].1, b"ok");
        // Persisted table.json must not retain transient captured payloads.
        let table: KeyedTable = serde_json::from_slice(&std::fs::read(ctx.join("table.json")).unwrap()).unwrap();
        assert!(table.snaps.iter().all(|ks| ks.observed.captured.is_empty()));
    }

    #[test]
    fn merge_with_snapshot_and_store_rows_snapshot_reject_stale_edits_and_conflicts() {
        let dir = Dir::new("merge-rows-snap");
        let shared = dir.0.join("lakefile.lean");
        let extra = dir.0.join("dep.toml");
        std::fs::write(&shared, "-- v1\n").unwrap();
        std::fs::write(&extra, "name = \"dep\"\n").unwrap();

        let h_shared_v1 = blake3::hash(b"-- v1\n").to_hex().to_string();
        let h_shared_v2 = blake3::hash(b"-- v2\n").to_hex().to_string();
        let h_extra = blake3::hash(b"name = \"dep\"\n").to_hex().to_string();

        let mut obs1 = Observed::default();
        obs1.read.insert(shared.clone());
        obs1.captured.read.insert(
            shared.clone(),
            (None, lean_rt::prims::io::CapturedReadContent::Hash(h_shared_v1.clone())),
        );
        let snap1 = snapshot_from_observed(&obs1, &[]).expect("snap1");

        let mut obs2 = Observed::default();
        obs2.read.insert(shared.clone());
        obs2.read.insert(extra.clone());
        obs2.captured.read.insert(
            shared.clone(),
            (None, lean_rt::prims::io::CapturedReadContent::Hash(h_shared_v1)),
        );
        obs2.captured.read.insert(
            extra.clone(),
            (None, lean_rt::prims::io::CapturedReadContent::Hash(h_extra.clone())),
        );
        let snap2 = snapshot_from_observed(&obs2, &[]).expect("snap2");

        // Conflicting overlap on `shared` must be rejected.
        let mut obs_conflict = Observed::default();
        obs_conflict.read.insert(shared.clone());
        obs_conflict.captured.read.insert(
            shared.clone(),
            (None, lean_rt::prims::io::CapturedReadContent::Hash(h_shared_v2)),
        );
        let snap_conflict = snapshot_from_observed(&obs_conflict, &[]).expect("snap_conflict");
        assert!(merge_with_snapshot(&obs1, &snap1, &obs_conflict, &snap_conflict).is_none());

        // Agreeing overlap merges cleanly and persists the captured v1 hash even if `extra` is edited before store.
        let (merged_obs, merged_snap) = merge_with_snapshot(&obs1, &snap1, &obs2, &snap2).expect("merge");
        std::fs::write(&extra, "name = \"edited\"\n").unwrap();
        let entry = dir.0.join("options/00000000000000000000000000000001");
        let mut rows = serde_json::Map::new();
        rows.insert("A".into(), serde_json::json!({"opt": 1}));
        store_rows_snapshot(&entry, &rows, &merged_obs, &merged_snap);

        // Edited disk file must miss (no stale hit from re-reading disk at store time).
        assert!(lookup_rows_with_snapshot(&entry, &[]).is_none());
        // Restoring original disk content hits and returns the validated snapshot.
        std::fs::write(&extra, "name = \"dep\"\n").unwrap();
        let (got_rows, got_obs, _) = lookup_rows_with_snapshot(&entry, &[]).expect("hit after restore");
        assert_eq!(got_rows.get("A"), Some(&serde_json::json!({"opt": 1})));
        assert!(got_obs.captured.is_empty());
    }

    #[test]
    fn lookup_for_file_reuses_target_plan_with_exact_lexical_and_context_isolation() {
        let dir = Dir::new("lookup-for-file");
        let d = dir.path();
        let real_file = d.join("A.lean");
        let sym_file = d.join("SymA.lean");
        std::fs::write(&real_file, "def a := 1\n").unwrap();
        std::os::unix::fs::symlink(&real_file, &sym_file).unwrap();

        let mut p = plan(d);
        let plan_bytes_non_owner = serde_json::to_vec(&p).unwrap();
        let sources: Vec<PathBuf> = p.modules.iter().map(|m| m.file.clone()).collect();
        let mut o = Observed::default();
        o.read.insert(real_file.clone());
        let plans_dir = d.join("plans");
        let k = key(d, d, d, d, &[String::from("A")]);
        let ctx = context_key(d, d, d, d);
        let entry = plans_dir.join(&k);
        // Module without `by_src_owner` (e.g. executable sharing file with library) must NOT hit `lookup_for_file`.
        assert!(store_bytes_in_context(&entry, Some(&ctx), &plan_bytes_non_owner, &sources, &o, &[]));
        assert!(lookup_for_file(&plans_dir, &ctx, &real_file, &[], &[]).is_none());

        p.modules[0].by_src_owner = true;
        let plan_bytes = serde_json::to_vec(&p).unwrap();
        assert!(store_bytes_in_context(&entry, Some(&ctx), &plan_bytes, &sources, &o, &[]));

        // Exact lexical path + matching context + `by_src_owner` hits.
        assert!(lookup_for_file(&plans_dir, &ctx, &real_file, &[], &[]).is_some());
        // Symlinked path must NOT hijack the real path's plan entry.
        assert!(lookup_for_file(&plans_dir, &ctx, &sym_file, &[], &[]).is_none());
        // Different context must NOT match.
        assert!(lookup_for_file(&plans_dir, "different-context", &real_file, &[], &[]).is_none());
        // Skipped key must NOT match.
        assert!(lookup_for_file(&plans_dir, &ctx, &real_file, &[], &[k.as_str()]).is_none());
        // Header change invalidates lookup_for_file.
        std::fs::write(&real_file, "import Init\ndef a := 1\n").unwrap();
        assert!(lookup_for_file(&plans_dir, &ctx, &real_file, &[], &[]).is_none());
    }

    #[test]
    fn scanned_sibling_header_files_survive_body_edits_and_invalidate_on_header_change() {
        let dir = Dir::new("scanned-sibling-headers");
        let d = dir.path();
        let target = d.join("A.lean");
        let sibling = d.join("B.lean");
        std::fs::write(&target, "def a := 1\n").unwrap();
        std::fs::write(&sibling, "import Init\ndef b := 1\n").unwrap();

        let p = plan(d);
        let plan_bytes = serde_json::to_vec(&p).unwrap();
        let mut o = Observed::default();
        o.read.insert(target.clone());
        o.read.insert(sibling.clone());
        // Pass both `plan.modules` and extra header-scanned sibling files in `sources`.
        let sources = vec![target.clone(), sibling.clone()];
        let entry = d.join("plans").join(key(d, d, d, d, &[String::from("A")]));
        assert!(store_bytes(&entry, &plan_bytes, &sources, &o, &[]));

        // Editing sibling's body below its imports keeps the plan valid.
        std::fs::write(&sibling, "import Init\ndef b := 2\n-- body edit\n").unwrap();
        assert!(lookup(&entry, &[]).is_some(), "sibling body edit must not invalidate cached plan");

        // Refreshing a non-source file preserves header-only tracking for scanned sibling files.
        let deps = d.join("dependencies.txt");
        o.read.insert(deps.clone());
        o.stat.insert(deps.clone());
        assert!(store_bytes(&entry, &plan_bytes, &sources, &o, &[]));
        std::fs::write(&deps, "DepA\n").unwrap();
        refresh_file(&entry, &deps, &std::fs::read(&deps).unwrap(), None);
        std::fs::write(&sibling, "import Init\ndef b := 3\n").unwrap();
        assert!(lookup(&entry, &[]).is_some(), "refresh_file must preserve sibling header-only tracking");

        // Editing sibling's import header invalidates the cached plan.
        std::fs::write(&sibling, "import Init\nimport Std\ndef b := 3\n").unwrap();
        assert!(lookup(&entry, &[]).is_none(), "sibling header edit must invalidate cached plan");
    }

    #[test]
    fn refresh_file_preserves_other_observations_and_detects_concurrent_import_edit() {
        let dir = Dir::new("refresh-file-isolation");
        let d = dir.path();
        let src_dir = d.join("Probe");
        let state_dir = d.join(".lake").join("leap");
        std::fs::create_dir_all(&src_dir).unwrap();
        std::fs::create_dir_all(&state_dir).unwrap();
        let src = d.join("A.lean");
        let deps = state_dir.join("dependencies.txt");
        let cfg = d.join("lakefile.toml");
        std::fs::write(&src, "import PlanSeed\ndef a := 1\n").unwrap();
        std::fs::write(&cfg, "name = \"Probe\"\n").unwrap();

        let p = plan(d);
        let plan_bytes = serde_json::to_vec(&p).unwrap();
        let mut o = Observed::default();
        o.read.insert(src.clone());
        o.read.insert(deps.clone());
        o.read.insert(cfg.clone());
        o.stat.insert(deps.clone());
        o.listed.insert(src_dir.clone());
        let entry = d.join("plans").join(key(d, d, d, d, &[String::from("A")]));
        assert!(store_bytes(&entry, &plan_bytes, std::slice::from_ref(&src), &o, &[]));
        let snap_before: Snapshot =
            serde_json::from_slice(&std::fs::read(entry.join("snapshot.json")).unwrap()).unwrap();

        // Simulate issue #67: during a cold build, A.lean's imports change before Workspace::keep writes
        // dependencies.txt and calls refresh_file.
        std::fs::write(&src, "import PlanSeed\nimport PlanSeed.Extra\ndef a := 1\n").unwrap();
        std::fs::write(&deps, "PlanSeed\n").unwrap();
        refresh_file(&entry, &deps, &std::fs::read(&deps).unwrap(), None);

        let snap_after: Snapshot =
            serde_json::from_slice(&std::fs::read(entry.join("snapshot.json")).unwrap()).unwrap();
        assert_eq!(snap_after.taken, snap_before.taken, "refresh_file must not advance snapshot.taken");
        assert!(lookup(&entry, &[]).is_none(), "refresh_file must not absorb concurrent import edit");

        // Reverting A.lean restores the match: dependencies.txt itself was refreshed cleanly.
        std::fs::write(&src, "import PlanSeed\ndef a := 1\n").unwrap();
        assert!(lookup(&entry, &[]).is_some(), "refreshed dependencies.txt must validate once A.lean matches");

        // Concurrent edits to another observed file (lakefile.toml) or a listed directory must not be absorbed.
        std::fs::write(&cfg, "name = \"Probe2\"\n").unwrap();
        std::fs::write(&deps, "PlanSeed\nPlanSeed.Extra\n").unwrap();
        refresh_file(&entry, &deps, &std::fs::read(&deps).unwrap(), None);
        assert!(lookup(&entry, &[]).is_none(), "refresh_file must not absorb concurrent config edit");
        std::fs::write(&cfg, "name = \"Probe\"\n").unwrap();
        assert!(lookup(&entry, &[]).is_some());

        std::fs::write(src_dir.join("New.lean"), "def n := 1\n").unwrap();
        std::fs::write(&deps, "PlanSeed\nPlanSeed.Extra\nMore\n").unwrap();
        refresh_file(&entry, &deps, &std::fs::read(&deps).unwrap(), None);
        assert!(lookup(&entry, &[]).is_none(), "refresh_file must not absorb concurrent directory listing change");
    }

    #[test]
    fn snapshot_captured_ignores_subsequent_source_edit_before_store() {
        let dir = Dir::new("captured-header-race");
        let d = dir.path();
        let src = d.join("A.lean");
        std::fs::write(&src, "import PlanSeed\ndef a := 1\n").unwrap();

        let p = plan(d);
        let plan_bytes = serde_json::to_vec(&p).unwrap();
        let mut o = Observed::default();
        o.read.insert(src.clone());
        let taken = now();
        let s1 = stamp(&src);
        let bytes = std::fs::read(&src).unwrap();
        let s2 = stamp(&src);
        let parsed = std::str::from_utf8(&bytes).map(super::super::plan::lake_imports);
        let mut captured = CapturedObs::default();
        captured.read.insert(
            src.clone(),
            CapturedRead {
                stamp: if s1 == s2 { s1 } else { None },
                content: Content::Header(format!("{parsed:?}")),
            },
        );

        // Edit A.lean's imports before snapshot_captured and store_snapshot_in_context run.
        std::fs::write(&src, "import PlanSeed\nimport PlanSeed.Extra\ndef a := 1\n").unwrap();
        let sources: HashSet<&Path> = [src.as_path()].into_iter().collect();
        let snap = snapshot_captured(&o, &sources, Some(taken), &mut captured, None, &[]).unwrap();
        let entry = d.join("plans").join(key(d, d, d, d, &[String::from("A")]));
        assert!(store_snapshot_in_context(&entry, None, &plan_bytes, &o, &snap));

        // Lookup must miss because on-disk imports differ from the captured header.
        assert!(lookup(&entry, &[]).is_none(), "captured header must invalidate after concurrent import edit");
    }

    #[test]
    fn validate_and_touch_skips_write_when_entry_replaced_between_locks() {
        let dir = Dir::new("plan-refresh-gen");
        let d = dir.path();
        let src = d.join("A.lean");
        let cfg = d.join("lakefile.toml");
        std::fs::write(&src, "def a := 1\n").unwrap();
        std::fs::write(&cfg, "opt = 1\n").unwrap();

        let p_a = plan(d);
        let plan_bytes_a = serde_json::to_vec(&p_a).unwrap();
        let mut o = Observed::default();
        o.read.insert(src.clone());
        o.read.insert(cfg.clone());
        let plans_dir = d.join("plans");
        let entry = plans_dir.join(key(d, d, d, d, &[String::from("A")]));
        // Store unsettled entry A (freshly written cfg is within RACY window).
        assert!(store_bytes(&entry, &plan_bytes_a, &[src.clone()], &o, &[]));
        let stamps_a = entry_json_stamps(&entry).unwrap();
        let snap_a: Snapshot = serde_json::from_slice(&std::fs::read(entry.join("snapshot.json")).unwrap()).unwrap();
        assert!(!snap_a.settled(), "test requires unsettled snapshot");

        // Process B changes Lake config and replaces entry E under the lock.
        std::fs::write(&cfg, "opt = 2\n").unwrap();
        let mut p_b = plan(d);
        p_b.modules[0].lean_args.push("-Dpp.all=true".into());
        let plan_bytes_b = serde_json::to_vec(&p_b).unwrap();
        assert!(store_bytes(&entry, &plan_bytes_b, &[src.clone()], &o, &[]));
        let snap_b_before = std::fs::read(entry.join("snapshot.json")).unwrap();

        // Revert cfg back to opt = 1 so A's snapshot validates, then run A's delayed refresh.
        std::fs::write(&cfg, "opt = 1\n").unwrap();
        let plan_hash_a = *blake3::hash(&plan_bytes_a).as_bytes();
        let _ = validate_and_touch_json(&plans_dir, &entry, o.clone(), snap_a, p_a, plan_hash_a, &[], stamps_a);

        // B's snapshot.json must remain untouched (A must not overwrite B's entry with A's snapshot).
        assert_eq!(std::fs::read(entry.join("snapshot.json")).unwrap(), snap_b_before);
        // With cfg reverted to opt = 1, looking up B's entry (recorded under opt = 2) must miss.
        assert!(lookup(&entry, &[]).is_none(), "reverted option must not serve B's plan with A's snapshot");
    }

    #[test]
    fn canonicalize_paths_matches_std_canonicalize_across_symlinks_and_edge_cases() {
        let dir = Dir::new("plan-canon-paths");
        let root = dir.path();
        let pkg = root.join("real_pkg/Sub");
        std::fs::create_dir_all(&pkg).unwrap();
        let mut files = Vec::new();
        for i in 0..12 {
            let f = pkg.join(format!("Mod{i}.lean"));
            std::fs::write(&f, format!("def m{i} := {i}
")).unwrap();
            files.push(f);
        }
        let link_pkg = root.join("link_pkg");
        std::os::unix::fs::symlink(root.join("real_pkg"), &link_pkg).unwrap();
        let link_file = pkg.join("Alias.lean");
        std::os::unix::fs::symlink(&files[0], &link_file).unwrap();
        let broken_link = pkg.join("Broken.lean");
        std::os::unix::fs::symlink(pkg.join("NoSuch.lean"), &broken_link).unwrap();

        let mut inputs: Vec<PathBuf> = (0..12).map(|i| link_pkg.join(format!("Sub/Mod{i}.lean"))).collect();
        inputs.push(link_pkg.join("Sub/Alias.lean"));
        inputs.push(link_pkg.join("Sub/Broken.lean"));
        inputs.push(link_pkg.join("Sub/Missing.lean"));
        inputs.push(link_pkg.join("Sub/../Sub/Mod0.lean"));
        inputs.push(PathBuf::from(format!("{}/", link_pkg.join("Sub").display())));
        inputs.push(PathBuf::from(format!("{}/", link_pkg.join("Sub/Mod0.lean").display())));
        let refs: Vec<&PathBuf> = inputs.iter().collect();
        let fast = canonicalize_paths(&refs);
        let expected: Vec<Option<PathBuf>> = inputs.iter().map(|p| std::fs::canonicalize(p).ok()).collect();
        assert_eq!(fast, expected);
    }

    #[test]
    fn refresh_file_tracks_missing_to_present_and_rejects_competing_writes() {
        let dir = Dir::new("refresh-competing");
        let d = dir.path();
        let src = d.join("A.lean");
        let deps = d.join("dependencies.txt");
        std::fs::write(&src, "def a := 1\n").unwrap();

        let p = plan(d);
        let plan_bytes = serde_json::to_vec(&p).unwrap();
        let plan_hash = *blake3::hash(&plan_bytes).as_bytes();
        let mut o = Observed::default();
        o.read.insert(src.clone());
        o.read.insert(deps.clone());
        o.stat.insert(deps.clone());
        let entry = d.join("plans").join(key(d, d, d, d, &[String::from("A")]));
        assert!(store_bytes(&entry, &plan_bytes, std::slice::from_ref(&src), &o, &[]));

        // Transition missing -> present with expected bytes "DepA\n".
        std::fs::write(&deps, b"DepA\n").unwrap();
        refresh_file(&entry, &deps, b"DepA\n", Some(&plan_hash));
        assert!(lookup(&entry, &[]).is_some(), "missing -> present refresh must validate");

        // Subsequent content change to dependencies.txt must invalidate (content hash tracked, not just stat).
        std::fs::write(&deps, b"DepA\nDepB\n").unwrap();
        assert!(lookup(&entry, &[]).is_none(), "subsequent dependencies.txt content change must invalidate");

        // Competing writer: process A wrote "DepA\n", process B overwrote with "DepA\nDepB\n" before A refreshes.
        refresh_file(&entry, &deps, b"DepA\n", Some(&plan_hash));
        assert!(lookup(&entry, &[]).is_none(), "refresh_file must decline when disk bytes differ from expected");

        // Wrong expected plan hash must also decline to refresh.
        let wrong_hash = [0xAA; 32];
        refresh_file(&entry, &deps, b"DepA\nDepB\n", Some(&wrong_hash));
        assert!(lookup(&entry, &[]).is_none(), "refresh_file must decline when entry plan hash changed");

        // Matching both expected bytes and plan hash refreshes cleanly.
        refresh_file(&entry, &deps, b"DepA\nDepB\n", Some(&plan_hash));
        assert!(lookup(&entry, &[]).is_some(), "matching bytes and plan hash must refresh");
    }

    #[test]
    fn snapshot_captured_reuses_base_config_and_captured_dir_listings() {
        let dir = Dir::new("captured-base-and-dirs");
        let d = dir.path();
        let src_dir = d.join("Probe");
        std::fs::create_dir_all(&src_dir).unwrap();
        let src = d.join("A.lean");
        let cfg = d.join("lakefile.toml");
        std::fs::write(&src, "def a := 1\n").unwrap();
        std::fs::write(&cfg, "name = \"Probe\"\n").unwrap();

        let mut base_obs = Observed::default();
        base_obs.read.insert(cfg.clone());
        base_obs.stat.insert(cfg.clone());
        let base_snap = snapshot_value(&base_obs, &[]).unwrap();

        let mut dir_names: Vec<std::ffi::OsString> = Vec::new();
        let mut captured = CapturedObs::default();
        captured.listed.insert(src_dir.clone(), Some(hash_dir_entries(&mut dir_names)));

        // Mutate both lakefile.toml and the globbed directory BEFORE snapshot_captured runs.
        std::fs::write(&cfg, "name = \"ProbeChanged\"\n").unwrap();
        std::fs::write(src_dir.join("Added.lean"), "def x := 1\n").unwrap();

        let p = plan(d);
        let plan_bytes = serde_json::to_vec(&p).unwrap();
        let mut plan_obs = base_obs.clone();
        plan_obs.read.insert(src.clone());
        plan_obs.listed.insert(src_dir.clone());
        let sources: HashSet<&Path> = [src.as_path()].into_iter().collect();
        let snap = snapshot_captured(
            &plan_obs,
            &sources,
            None,
            &mut captured,
            Some((&base_obs, &base_snap)),
            &[],
        )
        .unwrap();
        let entry = d.join("plans").join(key(d, d, d, d, &[String::from("A")]));
        assert!(store_snapshot_in_context(&entry, None, &plan_bytes, &plan_obs, &snap));

        assert!(lookup(&entry, &[]).is_none(), "config and dir edits during scanning must invalidate");

        std::fs::write(&cfg, "name = \"Probe\"\n").unwrap();
        assert!(lookup(&entry, &[]).is_none(), "globbed directory edit during scanning must invalidate");

        std::fs::remove_file(src_dir.join("Added.lean")).unwrap();
        assert!(lookup(&entry, &[]).is_some(), "restoring config and dir must validate");
    }

    #[test]
    fn snapshot_from_observed_captures_created_stat_deleted_and_changed_paths() {
        let dir = Dir::new("snap-from-obs");
        let d = dir.path();
        let toml = d.join("lakefile.toml");
        let lean = d.join("lakefile.lean");
        let extra = d.join("extra.cfg");
        std::fs::write(&toml, b"name = \"app\"\n").unwrap();
        std::fs::write(&extra, b"v = 1\n").unwrap();

        let mut obs = Observed::default();
        obs.read.insert(toml.clone());
        obs.stat.insert(toml.clone());
        obs.stat.insert(lean.clone());
        obs.stat.insert(extra.clone());
        obs.captured.taken = now();
        let toml_hash = blake3::hash(b"name = \"app\"\n").to_hex().to_string();
        obs.captured
            .read
            .insert(toml.clone(), (None, lean_rt::prims::io::CapturedReadContent::Hash(toml_hash)));
        obs.captured.stat.insert(toml.clone(), 1);
        obs.captured.stat.insert(lean.clone(), 0);
        obs.captured.stat.insert(extra.clone(), 1);

        // Concurrently create higher-priority lakefile.lean AND delete extra.cfg BEFORE building snapshot.
        std::fs::write(&lean, b"import Lake\n").unwrap();
        std::fs::remove_file(&extra).unwrap();

        let snap = snapshot_from_observed(&obs, &[]).expect("pure captured snapshot");
        let mut stored_obs = obs.clone();
        stored_obs.clear_captured();
        let entry = d.join("meta").join("e1");
        assert!(store_value_snapshot(&entry, b"ok", &stored_obs, &snap));

        // Lookup must miss while lakefile.lean exists or extra.cfg is deleted.
        assert!(lookup_value(&entry, &[]).is_none(), "newly created lakefile.lean and deleted extra.cfg must invalidate");
        std::fs::remove_file(&lean).unwrap();
        assert!(lookup_value(&entry, &[]).is_none(), "deleted extra.cfg must still invalidate");
        std::fs::write(&extra, b"v = 1\n").unwrap();
        assert!(lookup_value(&entry, &[]).is_some(), "restoring exact pre-edit state must hit");

        // Inconsistent mid-run change must refuse to build a snapshot.
        obs.captured.changed_paths.insert(toml.clone());
        assert!(snapshot_from_observed(&obs, &[]).is_none());
        obs.captured.changed_paths.clear();

        // Spawned queries must come purely from captured results (never rerun live git):
        // incomplete (None) capture declines caching, and a captured result differing from live git invalidates.
        let sp = Spawn {
            cmd: String::from("git"),
            args: vec![String::from("rev-parse"), String::from("HEAD")],
            cwd: d.to_path_buf(),
            env: Vec::new(),
            inherit_env: true,
            capture_stdout: true,
        };
        obs.spawned.push(sp);
        obs.captured.spawned.push(None);
        assert!(snapshot_from_observed(&obs, &[]).is_none(), "uncaptured spawn must decline caching");

        obs.captured.spawned[0] = Some((Some(0), blake3::hash(b"old-rev\n").to_hex().to_string()));
        let snap_sp = snapshot_from_observed(&obs, &[]).expect("captured spawn must build snapshot");
        let mut stored_sp = obs.clone();
        stored_sp.clear_captured();
        let entry_sp = d.join("meta").join("e2");
        assert!(store_value_snapshot(&entry_sp, b"ok", &stored_sp, &snap_sp));
        assert!(lookup_value(&entry_sp, &[]).is_none(), "stale captured git query must invalidate against live state");

        // Exit-code-only (`capture_stdout: false`, e.g. Lake's `git diff --exit-code HEAD` with stdout=.null)
        // must hit when clean and invalidate when dirty (even with non-empty diff output).
        assert!(std::process::Command::new("git").args(["init", "-q"]).arg(d).status().unwrap().success());
        assert!(std::process::Command::new("git").args(["-C"]).arg(d).args(["config", "user.email", "t@e"]).status().unwrap().success());
        assert!(std::process::Command::new("git").args(["-C"]).arg(d).args(["config", "user.name", "t"]).status().unwrap().success());
        std::fs::write(d.join("tracked.txt"), "v1\n").unwrap();
        assert!(std::process::Command::new("git").args(["-C"]).arg(d).args(["add", "tracked.txt"]).status().unwrap().success());
        assert!(std::process::Command::new("git").args(["-C"]).arg(d).args(["commit", "-q", "-m", "init"]).status().unwrap().success());

        let mut obs_null = Observed::default();
        obs_null.captured.taken = now();
        obs_null.spawned.push(Spawn {
            cmd: String::from("git"),
            args: vec![String::from("diff"), String::from("--exit-code"), String::from("HEAD")],
            cwd: d.to_path_buf(),
            env: Vec::new(),
            inherit_env: true,
            capture_stdout: false,
        });
        obs_null.captured.spawned.push(Some((Some(0), String::new())));
        let snap_null = snapshot_from_observed(&obs_null, &[]).expect("null-stdout git diff must build snapshot");
        let mut stored_null = obs_null.clone();
        stored_null.clear_captured();
        let entry_null = d.join("meta").join("e3");
        assert!(store_value_snapshot(&entry_null, b"ok", &stored_null, &snap_null));
        assert!(lookup_value(&entry_null, &[]).is_some(), "clean repo must hit null-stdout git diff");
        std::fs::write(d.join("tracked.txt"), "v2\n").unwrap();
        assert!(lookup_value(&entry_null, &[]).is_none(), "dirty repo must invalidate null-stdout git diff");
        std::fs::write(d.join("tracked.txt"), "v1\n").unwrap();
        assert!(lookup_value(&entry_null, &[]).is_some(), "restored repo must hit null-stdout git diff again");

        // Mixed piped (`capture_stdout: true`) and all-null (`capture_stdout: false`) spawns must round-trip
        // through `CacheBin` (`bincode`) as well as JSON.
        let mut obs_mix = Observed::default();
        obs_mix.spawned.push(Spawn {
            cmd: String::from("git"),
            args: vec![String::from("rev-parse"), String::from("--is-inside-work-tree")],
            cwd: d.to_path_buf(),
            env: Vec::new(),
            inherit_env: true,
            capture_stdout: true,
        });
        obs_mix.spawned.push(Spawn {
            cmd: String::from("git"),
            args: vec![String::from("diff"), String::from("--exit-code"), String::from("HEAD")],
            cwd: d.to_path_buf(),
            env: Vec::new(),
            inherit_env: true,
            capture_stdout: false,
        });
        std::fs::write(d.join("A.lean"), "def a := 1\n").unwrap();
        let mut p = plan(d);
        let template = p.modules[0].clone();
        while p.modules.len() < CACHE_BIN_MIN_MODULES {
            let mut m = template.clone();
            m.name = format!("M{}", p.modules.len());
            p.modules.push(m);
        }
        let p_bytes = serde_json::to_vec(&p).unwrap();
        let p_hash = *blake3::hash(&p_bytes).as_bytes();
        let snap_mix = snapshot(&obs_mix, &p, None, &[]).expect("mixed spawn snapshot");
        let entry_bin = d.join("plans").join("mixed-bin");
        assert!(store_snapshot_in_context(&entry_bin, None, &p_bytes, &obs_mix, &snap_mix));
        write_cache_bin(&entry_bin, &obs_mix, &snap_mix, &p, p_hash);
        let raw_rt = read_cache_bin_raw(&entry_bin).expect("CacheBin must round-trip mixed spawns");
        assert_eq!(raw_rt.meta.plan_hash, p_hash);
        assert_eq!(raw_rt.meta.observed.spawned.len(), 2);
        assert!(raw_rt.meta.observed.spawned[0].capture_stdout);
        assert!(!raw_rt.meta.observed.spawned[1].capture_stdout);
        let (_, rt_snap, _, _, _) = raw_rt.into_full_parts().expect("CacheBin full parts");
        assert!(rt_snap.same(&snap_mix));
        assert!(lookup(&entry_bin, &[]).is_some(), "CacheBin lookup must hit for clean repo");
        std::fs::write(d.join("tracked.txt"), "v2\n").unwrap();
        assert!(lookup(&entry_bin, &[]).is_none(), "CacheBin lookup must miss when null-stdout git diff turns dirty");
    }

    #[test]
    fn query_scope_is_isolated_per_thread() {
        let dir = Dir::new("query-scope-iso");
        let d = dir.path();
        std::fs::write(d.join("A.lean"), "def a := 1\n").unwrap();
        let mut o = Observed::default();
        o.spawned.push(Spawn {
            cmd: "git".into(),
            args: vec!["rev-parse".into(), "--is-inside-work-tree".into()],
            cwd: d.to_owned(),
            env: Vec::new(),
            inherit_env: true,
            capture_stdout: true,
        });
        let p = plan(d);

        // Another thread holding an active `QueryScope` must not cause this thread's snapshots to memoize.
        let (entered_tx, entered_rx) = std::sync::mpsc::channel();
        let (done_tx, done_rx) = std::sync::mpsc::channel();
        let holder = std::thread::spawn(move || {
            let _scope = QueryScope::enter();
            entered_tx.send(()).unwrap();
            let _ = done_rx.recv();
        });
        entered_rx.recv().unwrap();

        let before = snapshot(&o, &p, None, &[]).unwrap();
        assert!(std::process::Command::new("git").arg("init").arg("-q").arg(d).status().unwrap().success());
        let after = snapshot(&o, &p, Some(&before), &[]).unwrap();
        assert!(!after.same(&before), "concurrent QueryScope on another thread must not cache this thread's git query");

        let _ = done_tx.send(());
        holder.join().unwrap();

        // On the same thread, an active `QueryScope` still memoizes across snapshots until invalidated or dropped.
        {
            let _scope = QueryScope::enter();
            let s1 = snapshot(&o, &p, None, &[]).unwrap();
            std::fs::remove_dir_all(d.join(".git")).unwrap();
            let s2 = snapshot(&o, &p, Some(&s1), &[]).unwrap();
            assert!(s2.same(&s1), "same-thread QueryScope should memoize within scope");
            invalidate_query_cache();
            let s3 = snapshot(&o, &p, Some(&s1), &[]).unwrap();
            assert!(!s3.same(&s1), "invalidate_query_cache must clear the current thread's scope");
        }
    }

    #[test]
    fn file_stamps_covers_regular_symlinks_dirs_and_missing() {
        let dir = Dir::new("file-stamps");
        let d = dir.path();
        let regular = d.join("regular.txt");
        let subdir = d.join("subdir");
        std::fs::write(&regular, "hello\n").unwrap();
        std::fs::create_dir(&subdir).unwrap();
        let sym_file = d.join("sym-file");
        let sym_dir = d.join("sym-dir");
        let sym_dangling = d.join("sym-dangling");
        std::os::unix::fs::symlink(&regular, &sym_file).unwrap();
        std::os::unix::fs::symlink(&subdir, &sym_dir).unwrap();
        std::os::unix::fs::symlink(d.join("missing-target"), &sym_dangling).unwrap();

        let (reg_ls, reg_s) = file_stamps(&regular).expect("regular file stamps");
        assert_eq!(reg_ls, reg_s);
        assert_eq!(Some(reg_s), stamp(&regular));
        assert_eq!(Some(reg_ls), lstat_stamp(&regular));

        let (sym_ls, sym_s) = file_stamps(&sym_file).expect("symlink-to-file stamps");
        assert_eq!(Some(sym_ls), lstat_stamp(&sym_file));
        assert_eq!(Some(sym_s), stamp(&regular));
        assert_ne!(sym_ls, sym_s);

        assert!(file_stamps(&subdir).is_none(), "directory must return None");
        assert!(file_stamps(&sym_dir).is_none(), "symlink to directory must return None");
        assert!(file_stamps(&sym_dangling).is_none(), "dangling symlink must return None");
        assert!(file_stamps(&d.join("absent")).is_none(), "missing file must return None");
    }

    #[test]
    fn settled_bin_validation_matches_snapshot_across_edge_cases() {
        let dir = Dir::new("settled-bin");
        let d = dir.path();
        let src_dir = d.join("src");
        let real_pkg = d.join("real-pkg");
        let alt_pkg = d.join("alt-pkg");
        let link_pkg = d.join("link-pkg");
        std::fs::create_dir_all(&src_dir).unwrap();
        std::fs::create_dir_all(&real_pkg).unwrap();
        std::fs::create_dir_all(&alt_pkg).unwrap();
        std::os::unix::fs::symlink(&real_pkg, &link_pkg).unwrap();

        // Initialize a tiny git repo for query overlap + QueryScope coverage.
        assert!(std::process::Command::new("git").arg("init").arg("-q").arg(d).status().unwrap().success());
        assert!(std::process::Command::new("git").args(["-C"]).arg(d).args(["config", "user.email", "t@e"]).status().unwrap().success());
        assert!(std::process::Command::new("git").args(["-C"]).arg(d).args(["config", "user.name", "t"]).status().unwrap().success());
        let tracked = d.join("tracked.txt");
        std::fs::write(&tracked, "v1\n").unwrap();
        assert!(std::process::Command::new("git").args(["-C"]).arg(d).args(["add", "tracked.txt"]).status().unwrap().success());
        assert!(std::process::Command::new("git").args(["-C"]).arg(d).args(["commit", "-q", "-m", "init"]).status().unwrap().success());

        let lakefile = d.join("lakefile.toml");
        std::fs::write(&lakefile, "name = \"r\"\n").unwrap();
        let missing_opt = d.join("optional-missing.toml");
        let pkg_file = real_pkg.join("PkgMod.lean");
        std::fs::write(&pkg_file, "def p := 1\n").unwrap();
        std::fs::write(alt_pkg.join("PkgMod.lean"), "def p := 1\n").unwrap();
        let linked_pkg_file = link_pkg.join("PkgMod.lean");
        let unpaired_real = d.join("unpaired.txt");
        std::fs::write(&unpaired_real, "u\n").unwrap();

        let mut mod_entries = Vec::new();
        let mut o = Observed::default();
        o.read.insert(lakefile.clone());
        o.real.insert(lakefile.clone());
        o.read.insert(missing_opt.clone());
        o.read.insert(linked_pkg_file.clone());
        o.real.insert(linked_pkg_file.clone());
        o.real.insert(unpaired_real.clone());
        o.listed.insert(src_dir.clone());
        o.stat.insert(lakefile.clone());
        o.lstat.insert(link_pkg.clone());
        o.env.insert("LEAP_SETTLED_BIN_TEST".into());
        o.spawned.push(Spawn {
            cmd: "git".into(),
            args: vec!["diff".into(), "--exit-code".into(), "HEAD".into()],
            cwd: d.to_path_buf(),
            env: Vec::new(),
            inherit_env: true,
            capture_stdout: false,
        });

        let mut first_src = PathBuf::new();
        for i in 0..CACHE_BIN_MIN_MODULES {
            let f = src_dir.join(format!("M{i}.lean"));
            std::fs::write(&f, format!("import Init\ndef m{i} := {i}\n")).unwrap();
            let canon = std::fs::canonicalize(&f).unwrap();
            if i == 0 {
                first_src = canon.clone();
            }
            o.read.insert(canon.clone());
            o.real.insert(canon.clone());
            mod_entries.push(serde_json::json!({
                "name": format!("M{i}"),
                "file": canon,
                "package": "r",
                "module": false,
                "imports": [],
                "settings": [],
                "precompile": false,
                "bySrcOwner": true,
            }));
        }
        let plan_json = serde_json::json!({
            "root": "r",
            "targets": [],
            "env": [],
            "natives": [],
            "modules": mod_entries,
        });
        let p: Plan = serde_json::from_value(plan_json).unwrap();
        let p_bytes = serde_json::to_vec(&p).unwrap();
        let p_hash = *blake3::hash(&p_bytes).as_bytes();
        let given = [("LEAP_SETTLED_BIN_TEST", String::from("ok"))];

        let mut snap = snapshot(&o, &p, None, &given).unwrap();
        snap.taken += 2 * RACY;
        assert!(snap.settled());

        let plans_dir = d.join("plans");
        let entry_key = key(d, d, d, d, &[]);
        let ctx = context_key(d, d, d, d);
        let entry = plans_dir.join(&entry_key);
        assert!(store_snapshot_in_context(&entry, Some(&ctx), &p_bytes, &o, &snap));
        write_cache_bin(&entry, &o, &snap, &p, p_hash);

        // 1. Clean settled hit via CacheBin must NOT even deserialize the lazy `Vec<Content>` section.
        let raw = read_cache_bin_raw(&entry).expect("v5 CacheBin must load");
        assert!(raw.meta.snapshot.settled);
        let lazy = ReadContentsSource::LazyBin(
            &raw.bytes[raw.read_range.clone()],
            raw.meta.observed.read.len(),
            std::sync::OnceLock::new(),
        );
        let (deferred, ()) = validate_settled_with_bg(&raw.meta.observed, &raw.meta.snapshot, &lazy, &given, || ())
            .expect("clean settled hit");
        assert!(deferred.is_empty());
        assert!(
            matches!(lazy, ReadContentsSource::LazyBin(_, _, ref cell) if cell.get().is_none()),
            "clean settled hit must skip deserializing recorded read contents"
        );
        assert!(lookup_with_hash(&entry, &given).is_some(), "settled CacheBin lookup hit");
        assert!(lookup_for_file(&plans_dir, &ctx, &first_src, &given, &[]).is_some(), "lookup_for_file settled hit");

        // 2. Env mismatch fails fast without running `bg`.
        let bg_ran = std::sync::atomic::AtomicBool::new(false);
        let wrong_given = [("LEAP_SETTLED_BIN_TEST", String::from("wrong"))];
        assert!(
            validate_settled_with_bg(&raw.meta.observed, &raw.meta.snapshot, &lazy, &wrong_given, || {
                bg_ran.store(true, Ordering::Relaxed);
            })
            .is_none()
        );
        assert!(!bg_ran.load(Ordering::Relaxed), "env mismatch must fail fast before spawning bg");

        // 3. Body-only .lean edit keeps settled CacheBin hit; header edit invalidates both lookup and lookup_for_file.
        std::fs::write(&first_src, "import Init\ndef m0 := 999 -- body edit\n").unwrap();
        assert!(lookup(&entry, &given).is_some(), "body-only edit must hit settled CacheBin");
        assert!(lookup_for_file(&plans_dir, &ctx, &first_src, &given, &[]).is_some());
        std::fs::write(&first_src, "import Init\nimport Extra\ndef m0 := 999\n").unwrap();
        assert!(lookup(&entry, &given).is_none(), "header edit must miss settled CacheBin");
        assert!(lookup_for_file(&plans_dir, &ctx, &first_src, &given, &[]).is_none());
        std::fs::write(&first_src, "import Init\ndef m0 := 0\n").unwrap();
        assert!(lookup(&entry, &given).is_some());

        // 4. Touching a Content::Hash non-source file with identical bytes still hits; changing bytes misses.
        std::fs::write(&lakefile, "name = \"r\"\n").unwrap();
        let future = std::time::SystemTime::now() + std::time::Duration::from_secs(5);
        File::options().write(true).open(&lakefile).unwrap().set_modified(future).unwrap();
        assert!(lookup(&entry, &given).is_some(), "same-bytes non-source mtime touch must hit");
        std::fs::write(&lakefile, "name = \"changed\"\n").unwrap();
        assert!(lookup(&entry, &given).is_none(), "changed non-source bytes must miss");
        std::fs::write(&lakefile, "name = \"r\"\n").unwrap();
        assert!(lookup(&entry, &given).is_some());

        // 5. Creating a previously missing ReadStamp::Missing file invalidates; removing restores hit.
        std::fs::write(&missing_opt, "created\n").unwrap();
        assert!(lookup(&entry, &given).is_none(), "creating missing read file must miss");
        std::fs::remove_file(&missing_opt).unwrap();
        assert!(lookup(&entry, &given).is_some());

        // 6. Replacing a regular paired (read & real) file with a symlink to identical contents invalidates.
        let copy_src = d.join("M0_copy.lean");
        std::fs::write(&copy_src, "import Init\ndef m0 := 0\n").unwrap();
        std::fs::remove_file(&first_src).unwrap();
        std::os::unix::fs::symlink(&copy_src, &first_src).unwrap();
        assert!(lookup(&entry, &given).is_none(), "replacing regular file with symlink must miss");
        std::fs::remove_file(&first_src).unwrap();
        std::fs::write(&first_src, "import Init\ndef m0 := 0\n").unwrap();
        assert!(lookup(&entry, &given).is_some());

        // 7. Retargeting a symlinked parent directory invalidates.
        std::fs::remove_file(&link_pkg).unwrap();
        std::os::unix::fs::symlink(&alt_pkg, &link_pkg).unwrap();
        assert!(lookup(&entry, &given).is_none(), "retargeting symlinked parent dir must miss");
        std::fs::remove_file(&link_pkg).unwrap();
        std::os::unix::fs::symlink(&real_pkg, &link_pkg).unwrap();
        assert!(lookup(&entry, &given).is_some());

        // 8. Dirty git working tree invalidates; QueryScope memoizes across settled lookups on the same thread.
        {
            let _scope = QueryScope::enter();
            assert!(lookup(&entry, &given).is_some());
            std::fs::write(&tracked, "dirty\n").unwrap();
            assert!(lookup(&entry, &given).is_some(), "same-thread QueryScope memoizes git query in settled path");
            invalidate_query_cache();
            assert!(lookup(&entry, &given).is_none(), "after invalidation, dirty repo must miss settled path");
        }
        std::fs::write(&tracked, "v1\n").unwrap();
        assert!(lookup(&entry, &given).is_some());

        // 9. A Content::Hash recorded for a plan module source path must miss once its stamp changes
        // (matching `snapshot()`, which hashes plan sources by Header instead of Hash).
        let first_idx = o.read.iter().position(|p| p == &first_src).unwrap();
        let mut hash_snap = snap.clone();
        let bytes = std::fs::read(&first_src).unwrap();
        hash_snap.read[first_idx] = Content::Hash(blake3::hash(&bytes).to_hex().to_string());
        hash_snap.stamps[first_idx] = Some(Stamp { len: 0, modified: 0, dev: 0, ino: 0 });
        assert!(hash_snap.settled());
        assert!(
            !matches_recorded_settled_observed(&o, &hash_snap, Some(&p), &given),
            "deferred source check must reject Content::Hash on a plan module whose stamp changed"
        );
        assert!(
            !snapshot(&o, &p, Some(&hash_snap), &given).unwrap().same(&hash_snap),
            "matches snapshot() behavior"
        );

        // 10. Trailing `/.` on a regular file must return None from `canonicalize_paths`, matching `fs::canonicalize`.
        let mut dot_paths: Vec<PathBuf> = (0..10).map(|i| src_dir.join(format!("M{i}.lean"))).collect();
        let mut dot_file = first_src.as_os_str().to_os_string();
        dot_file.push("/.");
        let dot_path = PathBuf::from(dot_file);
        dot_paths.push(dot_path.clone());
        let refs: Vec<&PathBuf> = dot_paths.iter().collect();
        let resolved = canonicalize_paths(&refs);
        assert_eq!(resolved.last().unwrap(), &std::fs::canonicalize(&dot_path).ok());
        assert!(resolved.last().unwrap().is_none(), "regular file with trailing `/.` must not canonicalize");

        // 11. Normalized-equal spellings (`p/` vs `p`) in `obs.read` and `obs.real` must NOT be paired:
        // creating regular file `p` must invalidate both `(read={p/}, real={p})` and `(read={p}, real={p/})`.
        for (idx, read_has_slash) in [true, false].into_iter().enumerate() {
            let probe = d.join(format!("slash-probe-{idx}"));
            let mut slash_os = probe.as_os_str().to_os_string();
            slash_os.push("/");
            let probe_slash = PathBuf::from(slash_os);
            let mut sp_obs = Observed::default();
            if read_has_slash {
                sp_obs.read.insert(probe_slash.clone());
                sp_obs.real.insert(probe.clone());
            } else {
                sp_obs.read.insert(probe.clone());
                sp_obs.real.insert(probe_slash.clone());
            }
            let mut sp_snap = snapshot(&sp_obs, &p, None, &[]).unwrap();
            sp_snap.taken += 2 * RACY;
            assert!(sp_snap.settled());
            assert!(matches_recorded_settled_observed(&sp_obs, &sp_snap, Some(&p), &[]));
            std::fs::write(&probe, "now a regular file\n").unwrap();
            assert!(
                !matches_recorded_settled_observed(&sp_obs, &sp_snap, Some(&p), &[]),
                "creating regular file must invalidate unpaired slash spelling (read_has_slash={read_has_slash})"
            );
            assert!(!snapshot(&sp_obs, &p, Some(&sp_snap), &[]).unwrap().same(&sp_snap));
            std::fs::remove_file(&probe).unwrap();
            assert!(matches_recorded_settled_observed(&sp_obs, &sp_snap, Some(&p), &[]));
        }

        // 12. Corruption inside a length-valid `PlanBin` or `Vec<Content>` section of `cache.bin` must fall back
        // to intact JSON for both `lookup` and `lookup_for_file`.
        let bin_path = entry.join(CACHE_BIN_FILE);
        let good_raw = read_cache_bin_raw(&entry).expect("valid v5 CacheBin");
        // 12a. Corrupt PlanBin section (length-valid).
        let mut corrupt_plan = good_raw.bytes.clone();
        for b in &mut corrupt_plan[good_raw.plan_range.clone()] {
            *b ^= 0xff;
        }
        std::fs::write(&bin_path, &corrupt_plan).unwrap();
        assert!(lookup(&entry, &given).is_some(), "corrupt PlanBin section must recover via JSON");
        std::fs::write(&bin_path, &corrupt_plan).unwrap();
        assert!(
            lookup_for_file(&plans_dir, &ctx, &first_src, &given, &[]).is_some(),
            "lookup_for_file must recover from corrupt PlanBin section via JSON"
        );
        // 12b. Corrupt Vec<Content> section (length-valid) and trigger lazy decode via body-only edit.
        let mut corrupt_read = good_raw.bytes.clone();
        for b in &mut corrupt_read[good_raw.read_range.clone()] {
            *b ^= 0xff;
        }
        std::fs::write(&first_src, "import Init\ndef m0 := 42 -- body edit\n").unwrap();
        std::fs::write(&bin_path, &corrupt_read).unwrap();
        assert!(lookup(&entry, &given).is_some(), "corrupt Vec<Content> section must recover via JSON");
        std::fs::write(&bin_path, &corrupt_read).unwrap();
        assert!(
            lookup_for_file(&plans_dir, &ctx, &first_src, &given, &[]).is_some(),
            "lookup_for_file must recover from corrupt Vec<Content> section via JSON"
        );
        std::fs::write(&first_src, "import Init\ndef m0 := 0\n").unwrap();
    }

    #[test]
    fn canonicalize_parents_matches_fs_canonicalize_across_symlinks_and_edge_cases() {
        let dir = Dir::new("canon-parents");
        let root = std::fs::canonicalize(dir.path()).unwrap();
        let a = root.join("a");
        let b = a.join("b");
        let c = b.join("c");
        std::fs::create_dir_all(&c).unwrap();
        let file = a.join("plain.txt");
        std::fs::write(&file, b"hi").unwrap();
        let link_leaf = a.join("link_c");
        std::os::unix::fs::symlink(&c, &link_leaf).unwrap();
        let link_mid = root.join("link_a");
        std::os::unix::fs::symlink(&a, &link_mid).unwrap();
        let through_link = link_mid.join("b/c");
        let missing = root.join("does/not/exist");
        let with_dotdot = b.join("../b/c");
        let trailing = PathBuf::from(format!("{}/", b.display()));
        let rel = PathBuf::from(".");

        let inputs: Vec<&Path> = vec![
            Path::new("/"),
            root.as_path(),
            a.as_path(),
            b.as_path(),
            c.as_path(),
            file.as_path(),
            link_leaf.as_path(),
            link_mid.as_path(),
            through_link.as_path(),
            missing.as_path(),
            with_dotdot.as_path(),
            trailing.as_path(),
            rel.as_path(),
        ];
        let aborted = std::sync::atomic::AtomicBool::new(false);
        let got = canonicalize_parents(&inputs, &aborted);
        for (p, actual) in inputs.iter().zip(got) {
            let expected = std::fs::canonicalize(p).ok();
            assert_eq!(actual, expected, "canonicalize_parents mismatch for {}", p.display());
        }
    }
}
