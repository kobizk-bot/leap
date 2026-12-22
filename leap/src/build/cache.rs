//! Build artifacts are keyed by the compiler build and immutable input-file identities.
#![forbid(unsafe_code)]
use std::fs::{self, File};
use std::io;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, Ordering};
use std::time::{Duration, SystemTime};

/// The variable naming a run's own build cache.
const RUN_CACHE: &str = "LEAP_BUILD_CACHE";

/// An exclusive advisory lock (`LOCK_EX`) that explicitly unlocks the shared open file description
/// when dropped by its owning process, so a child forked between acquisition and drop (during a
/// concurrent `fork`..`exec` or an un-exec'd lane/test fork) cannot keep the lock held after the
/// owner releases it. Shared reader leases (`KEY.lease` with `LOCK_SH`) intentionally stay
/// `close`-based so forked lanes keep protecting snapshots while they read them.
pub(crate) struct ExclusiveLock {
    file: Option<File>,
    owner: u32,
}

impl ExclusiveLock {
    fn from_locked(file: File) -> Self {
        Self { file: Some(file), owner: std::process::id() }
    }

    pub(crate) fn file(&self) -> &File {
        self.file.as_ref().expect("exclusive lock file")
    }

    pub(crate) fn owner(&self) -> u32 {
        self.owner
    }

    fn into_file(mut self) -> File {
        self.file.take().expect("exclusive lock file")
    }
}

impl Drop for ExclusiveLock {
    fn drop(&mut self) {
        if std::process::id() == self.owner
            && let Some(file) = self.file.as_ref()
        {
            let _ = file.unlock();
        }
    }
}

/// A shared lease lasts for the entire file build, including accesses after the initial mapping.
pub(crate) struct Lease {
    pub path: PathBuf,
    /// Lease lock file in writable user/project cache, or `None` for immutable bundled release snapshots.
    file: Option<File>,
    /// The set's writer lock (`KEY.build`), held from acquisition until the set is published: one process at a time
    /// checks, makes or repairs a set, while sets of other keys are made at the same time.
    writer: Option<ExclusiveLock>,
    /// Pre-acquired maker slot for non-blocking optional cache writes so pruning never evicts an existing snapshot
    /// when all maker slots are busy.
    maker_slot: Option<ExclusiveLock>,
    /// Whether `file` currently holds `LOCK_EX` (so dropping the lease in `owner` must unlock it rather than
    /// leaving an inherited copy holding an exclusive lock). Cleared once downgraded to `LOCK_SH`.
    exclusive_lease: AtomicBool,
    owner: u32,
}

/// Lock `file` as `flock`'s `operation` says: shared (`LOCK_SH`) or exclusive (`LOCK_EX`), failing at once on a
/// conflict with `LOCK_NB` instead of waiting.
fn lock(file: &File, operation: i32) -> std::io::Result<()> {
    let shared = operation & libc::LOCK_SH != 0;
    if operation & libc::LOCK_NB != 0 {
        let taken = if shared { file.try_lock_shared() } else { file.try_lock() };
        return taken.map_err(|e| match e {
            std::fs::TryLockError::WouldBlock => std::io::ErrorKind::WouldBlock.into(),
            std::fs::TryLockError::Error(e) => e,
        });
    }
    loop {
        match if shared { file.lock_shared() } else { file.lock() } {
            Err(e) if e.kind() == std::io::ErrorKind::Interrupted => continue,
            r => return r,
        }
    }
}

fn open_lock(path: &Path) -> std::io::Result<File> {
    use std::os::unix::fs::OpenOptionsExt;
    File::options().read(true).write(true).create(true).truncate(false).custom_flags(libc::O_NOFOLLOW).open(path)
}

/// Open and exclusively lock the lock file at `path`, which prune may unlink: a lock taken on a file
/// unlinked meanwhile is unlocked and dropped, then taken again on the file now at `path`. Wrapping in
/// [`ExclusiveLock`] immediately after locking ensures even a metadata error or inode-mismatch retry
/// releases the open file description immediately.
pub(crate) fn lock_exclusive_path(path: &Path, nonblocking: bool) -> std::io::Result<ExclusiveLock> {
    use std::os::unix::fs::MetadataExt;
    let operation = if nonblocking { libc::LOCK_EX | libc::LOCK_NB } else { libc::LOCK_EX };
    loop {
        let file = open_lock(path)?;
        lock(&file, operation)?;
        let guarded = ExclusiveLock::from_locked(file);
        match std::fs::symlink_metadata(path) {
            Ok(now) if now.ino() == guarded.file().metadata()?.ino() && now.dev() == guarded.file().metadata()?.dev() => {
                return Ok(guarded);
            }
            Ok(_) => {},
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => {},
            Err(e) => return Err(e),
        }
    }
}

/// Open an existing lock file at `path` (without creating it) and acquire a non-blocking exclusive lock,
/// verifying that the locked fd still refers to the live inode at `path`. Returns `Ok(None)` if `path`
/// does not exist, was replaced/unlinked before locking, or is currently locked by another process.
pub(crate) fn try_lock_existing_exclusive(path: &Path) -> std::io::Result<Option<ExclusiveLock>> {
    use std::os::unix::fs::OpenOptionsExt;
    let file = match File::options().read(true).write(true).custom_flags(libc::O_NOFOLLOW).open(path) {
        Ok(f) => f,
        Err(e) if e.kind() == io::ErrorKind::NotFound => return Ok(None),
        Err(e) => return Err(e),
    };
    match lock(&file, libc::LOCK_EX | libc::LOCK_NB) {
        Ok(()) => {}
        Err(e) if e.kind() == io::ErrorKind::WouldBlock => return Ok(None),
        Err(e) => return Err(e),
    }
    let guarded = ExclusiveLock::from_locked(file);
    if same_inode(guarded.file(), path)? {
        Ok(Some(guarded))
    } else {
        Ok(None)
    }
}

pub(crate) fn same_inode(file: &File, path: &Path) -> std::io::Result<bool> {
    use std::os::unix::fs::MetadataExt;
    let fm = file.metadata()?;
    match std::fs::symlink_metadata(path) {
        Ok(pm) => Ok(fm.ino() == pm.ino() && fm.dev() == pm.dev()),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(false),
        Err(e) => Err(e),
    }
}

/// Whether `pid` currently has an entry in `/proc`.
pub(crate) fn pid_alive(pid: u32) -> bool {
    pid > 0 && Path::new(&format!("/proc/{pid}")).exists()
}

fn process_gone(error: &std::io::Error) -> bool {
    error.kind() == std::io::ErrorKind::NotFound || error.raw_os_error() == Some(libc::ESRCH)
}

/// How many idle sets a cache keeps, the most recently used first, and how long an idle one lasts.
#[derive(Clone, Copy)]
struct Retention {
    keep: usize,
    idle: Option<Duration>,
}

/// A project's (`~/.cache/leap/projects`): two sets, idle ones lasting an hour.
const PROJECT: Retention = Retention { keep: 2, idle: Some(Duration::from_secs(3600)) };
/// The user's (`leap build`'s sets, `~/.cache/leap/snapshots`): the eight most recently used entries, four sets'
/// snapshots and kernel images, however long ago.
const USER: Retention = Retention { keep: 8, idle: None };
/// Workspace-prefix kernel images (`~/.cache/leap/ws-kernels`): keep the four most recently used images without
/// competing with dependency snapshot retention.
const WS_KERNEL: Retention = Retention { keep: 4, idle: None };
/// Workspace-prefix snapshots and kernel images (`~/.cache/leap/ws-snapshots`): keep sixteen entries (eight
/// workspace-prefix snapshots + kernel images) without competing with external dependency snapshot retention.
const WS_SNAPSHOT: Retention = Retention { keep: 16, idle: None };

/// The cache of the project whose stock export or dependency set is `source`, and how long it keeps sets: for a set of
/// the user's cache (`leap build`'s, content-addressed), the user's snapshot cache; a run's own cache,
/// `LEAP_BUILD_CACHE`, for every project when it is set (a test run's, which the run removes).
fn project_cache(source: &Path) -> (PathBuf, Retention) {
    let is_ws_snap = source.file_name() == Some(std::ffi::OsStr::new("ws-snapshots"));
    if let Some(run) = std::env::var_os(RUN_CACHE) {
        if is_ws_snap {
            return (PathBuf::from(run).join("ws-snapshots"), WS_SNAPSHOT);
        }
        return (PathBuf::from(run), PROJECT);
    }
    let user = crate::elab::lean_meta::cache_dir();
    if is_ws_snap && source.starts_with(&user) {
        return (user.join("ws-snapshots"), WS_SNAPSHOT);
    }
    if source.starts_with(&user) {
        return (user.join("snapshots"), USER);
    }
    let source = std::fs::canonicalize(source).expect("export path");
    let identity = blake3::hash(source.as_os_str().as_encoded_bytes());
    let name = source.parent().and_then(Path::file_name).expect("export directory").to_string_lossy();
    (user.join("projects").join(format!("{name}-{}", &identity.to_hex()[..16])), PROJECT)
}

/// Immutable read-only snapshot roots shipped beside the executable (`<root>/programs/snapshots`)
/// or inside `LEAP_TOOLCHAIN` (`$LEAP_TOOLCHAIN/snapshots`), and a run's read-only home cache's
/// (`lean_meta::cache_base_dir`).
pub(crate) fn bundled_snapshot_roots() -> Vec<PathBuf> {
    let mut roots = Vec::new();
    if let Some(root) = crate::cli::exe_root() {
        let p = root.join("programs/snapshots");
        if p.is_dir() {
            roots.push(p);
        }
    }
    if let Some(tc) = std::env::var_os("LEAP_TOOLCHAIN") {
        let p = PathBuf::from(tc).join("snapshots");
        if p.is_dir() && !roots.contains(&p) {
            roots.push(p);
        }
    }
    // A run that caches in its workspace takes snapshots from the read-only home cache alone, as it would a bundled one.
    if let Some(base) = crate::elab::lean_meta::cache_base_dir() {
        for p in [base.join("snapshots"), base.join("ws-snapshots")] {
            if p.is_dir() && !roots.contains(&p) {
                roots.push(p);
            }
        }
    }
    roots
}

/// Immutable read-only startup cache roots shipped beside the executable (`<root>/programs/startup`)
/// or inside `LEAP_TOOLCHAIN` (`$LEAP_TOOLCHAIN/startup`).
pub(crate) fn bundled_startup_roots() -> Vec<PathBuf> {
    let mut roots = Vec::new();
    if let Some(root) = crate::cli::exe_root() {
        let p = root.join("programs/startup");
        if p.is_dir() {
            roots.push(p);
        }
    }
    if let Some(tc) = std::env::var_os("LEAP_TOOLCHAIN") {
        let p = PathBuf::from(tc).join("startup");
        if p.is_dir() && !roots.contains(&p) {
            roots.push(p);
        }
    }
    roots
}

/// Immutable read-only native slot sidecar roots shipped beside the executable (`<root>/programs/native-slots`)
/// or inside `LEAP_TOOLCHAIN` (`$LEAP_TOOLCHAIN/native-slots`).
pub(crate) fn bundled_native_slots_roots() -> Vec<PathBuf> {
    let mut roots = Vec::new();
    if let Some(root) = crate::cli::exe_root() {
        let p = root.join("programs/native-slots");
        if p.is_dir() {
            roots.push(p);
        }
    }
    if let Some(tc) = std::env::var_os("LEAP_TOOLCHAIN") {
        let p = PathBuf::from(tc).join("native-slots");
        if p.is_dir() && !roots.contains(&p) {
            roots.push(p);
        }
    }
    roots
}

impl Lease {
    pub(super) fn reader(path: PathBuf, file: File) -> Self {
        Self { path, file: Some(file), writer: None, maker_slot: None, exclusive_lease: AtomicBool::new(false), owner: std::process::id() }
    }

    /// Whether this lease points at an immutable bundled/read-only snapshot (`file` is `None`).
    pub(crate) fn is_bundled(&self) -> bool {
        self.file.is_none()
    }

    /// Acquire a read-only lease on a complete snapshot bundled in `<root>/programs/snapshots` or
    /// `$LEAP_TOOLCHAIN/snapshots`, without writing into `~/.cache/leap/snapshots`.
    /// Skipped when `LEAP_BUILD_CACHE` isolates a test run's cache.
    pub fn try_acquire_bundled(key: &str) -> Option<Self> {
        if std::env::var_os(RUN_CACHE).is_some() {
            return None;
        }
        for root in bundled_snapshot_roots() {
            let dir = root.join(key);
            if SnapshotFiles::complete(&dir, key).unwrap_or(false) {
                return Some(Self { path: dir, file: None, writer: None, maker_slot: None, exclusive_lease: AtomicBool::new(false), owner: std::process::id() });
            }
        }
        None
    }

    /// Acquire a writer lease, returning filesystem errors to the caller.
    pub fn try_acquire(source: &Path, key: &str) -> io::Result<Self> {
        let (root, retention) = project_cache(source);
        Self::try_in_project(&root, key, retention)
    }

    /// Non-blocking variant of [`Self::try_acquire`] for optional background cache publication: returns `Ok(None)`
    /// immediately if another process holds the entry writer lock, project lock, or exclusive entry lease.
    pub fn try_acquire_nonblocking(source: &Path, key: &str) -> io::Result<Option<Self>> {
        let (root, retention) = project_cache(source);
        Self::try_in_project_nonblocking(&root, key, retention)
    }

    /// Take a non-blocking shared lease on an already-published snapshot for `key` under `source`'s cache
    /// without blocking on writers, touching its lease timestamp so LRU retention keeps it warm.
    pub fn try_acquire_existing(source: &Path, key: &str) -> Option<Self> {
        let (root, _) = project_cache(source);
        let (path, file) = try_lease_existing(&root, key)?;
        touch_lease(&root, key);
        Some(Lease { path, file: Some(file), writer: None, maker_slot: None, exclusive_lease: AtomicBool::new(false), owner: std::process::id() })
    }

    pub fn try_acquire_ws_kernel(source: &Path, key: &str) -> io::Result<Self> {
        let root = ws_kernel_root(source);
        Self::try_in_project(&root, key, WS_KERNEL)
    }

    #[cfg(test)]
    fn in_project(root: &Path, key: &str, retention: Retention) -> Self {
        Self::try_in_project(root, key, retention).expect("acquire project cache lease")
    }

    fn try_in_project(root: &Path, key: &str, retention: Retention) -> io::Result<Self> {
        std::fs::create_dir_all(root)?;
        // The set's writer lock first, then the project lock: no process waits for a set while holding the project
        // lock, which covers only opening a lease and pruning (prune unlinks the lease files of the sets it removes).
        let writer = lock_exclusive_path(&root.join(format!("{key}.build")), false)?;
        let project = open_lock(&root.join(".lock"))?;
        lock(&project, libc::LOCK_EX)?;
        let _project = ExclusiveLock::from_locked(project);
        let file = open_lock(&root.join(format!("{key}.lease")))?;
        lock(&file, libc::LOCK_SH)?;
        file.set_modified(SystemTime::now())?;
        // Reserve space for this set before constructing a potentially large snapshot. A run's own cache keeps every
        // set until the run removes it.
        if !root.join(key).exists() && std::env::var_os(RUN_CACHE).is_none() {
            prune(root, key, SystemTime::now(), retention)?;
        }
        Ok(Self { path: root.join(key), file: Some(file), writer: Some(writer), maker_slot: None, exclusive_lease: AtomicBool::new(false), owner: std::process::id() })
    }

    fn try_in_project_nonblocking(root: &Path, key: &str, retention: Retention) -> io::Result<Option<Self>> {
        std::fs::create_dir_all(root)?;
        let writer = match lock_exclusive_path(&root.join(format!("{key}.build")), true) {
            Ok(f) => f,
            Err(e) if e.kind() == io::ErrorKind::WouldBlock => return Ok(None),
            Err(e) => return Err(e),
        };
        let project = open_lock(&root.join(".lock"))?;
        match lock(&project, libc::LOCK_EX | libc::LOCK_NB) {
            Ok(()) => {}
            Err(e) if e.kind() == io::ErrorKind::WouldBlock => return Ok(None),
            Err(e) => return Err(e),
        }
        let _project = ExclusiveLock::from_locked(project);
        let path = root.join(key);
        let reusable = crate::elab::lean_meta::cache_base_dir().is_none();
        let already_complete = reusable && SnapshotFiles::complete(&path, key)?;
        let file = open_lock(&root.join(format!("{key}.lease")))?;
        if already_complete {
            match lock(&file, libc::LOCK_SH | libc::LOCK_NB) {
                Ok(()) => {}
                Err(e) if e.kind() == io::ErrorKind::WouldBlock => return Ok(None),
                Err(e) => return Err(e),
            }
            file.set_modified(SystemTime::now())?;
            return Ok(Some(Self { path, file: Some(file), writer: Some(writer), maker_slot: None, exclusive_lease: AtomicBool::new(false), owner: std::process::id() }));
        }
        // Admit both exclusive entry lease and a maker slot before pruning so an optional publication skipped
        // on reader or slot contention never evicts an existing valid snapshot.
        match lock(&file, libc::LOCK_EX | libc::LOCK_NB) {
            Ok(()) => {}
            Err(e) if e.kind() == io::ErrorKind::WouldBlock => return Ok(None),
            Err(e) => return Err(e),
        }
        let ex_lease = ExclusiveLock::from_locked(file);
        let Some(slot) = try_maker_slot(root)? else {
            return Ok(None);
        };
        // Keep the exclusive entry lease continuously through prune and snapshot preparation so a
        // concurrent `try_lease_existing` probe cannot take `LOCK_SH` in between and abort publication
        // after another snapshot was evicted.
        ex_lease.file().set_modified(SystemTime::now())?;
        if !path.exists() && std::env::var_os(RUN_CACHE).is_none() {
            prune(root, key, SystemTime::now(), retention)?;
        }
        Ok(Some(Self {
            path,
            file: Some(ex_lease.into_file()),
            writer: Some(writer),
            maker_slot: Some(slot),
            exclusive_lease: AtomicBool::new(true),
            owner: std::process::id(),
        }))
    }

    /// Upgrade `self.file` (`KEY.lease`) to `LOCK_EX` (blocking or non-blocking) and record ownership so
    /// [`Lease::drop`] unlocks it if an error or unwind prevents a subsequent downgrade to `LOCK_SH`.
    fn upgrade_lease_exclusive(&self, nonblocking: bool) -> io::Result<bool> {
        let file = self.file.as_ref().expect("writable snapshot lease");
        let op = if nonblocking { libc::LOCK_EX | libc::LOCK_NB } else { libc::LOCK_EX };
        match lock(file, op) {
            Ok(()) => {
                self.exclusive_lease.store(true, Ordering::Release);
                Ok(true)
            }
            Err(e) if nonblocking && e.kind() == io::ErrorKind::WouldBlock => Ok(false),
            Err(e) => Err(e),
        }
    }

    /// Downgrade `self.file` (`KEY.lease`) back to `LOCK_SH`, clearing `exclusive_lease` only after the
    /// downgrade succeeds.
    fn downgrade_lease_shared(&self) -> io::Result<()> {
        if let Some(file) = self.file.as_ref() {
            lock(file, libc::LOCK_SH)?;
            self.exclusive_lease.store(false, Ordering::Release);
        }
        Ok(())
    }

    #[cfg(test)]
    pub(super) fn prepare_snapshot(&self, build: impl FnOnce(&Path)) -> io::Result<()> {
        self.try_prepare_snapshot(|staging| {
            build(staging);
            Ok(())
        })
    }

    /// The set's writer lock serializes its writers. An exclusive entry lease also drains readers
    /// before an incomplete snapshot is replaced.
    pub(super) fn try_prepare_snapshot(&self, build: impl FnOnce(&Path) -> io::Result<()>) -> io::Result<()> {
        let key = self.path.file_name().unwrap().to_str().unwrap();
        // A bundled snapshot is complete by construction; one in a run's own cache is made again (`try_lease_existing`).
        let reusable = self.file.is_none() || crate::elab::lean_meta::cache_base_dir().is_none();
        if reusable && SnapshotFiles::complete(&self.path, key)? { return Ok(()); }
        self.upgrade_lease_exclusive(false)?;
        if self.path.try_exists()? { fs::remove_dir_all(&self.path)?; }
        let staging = staging(&self.path);
        if staging.try_exists()? { fs::remove_dir_all(&staging)?; }
        fs::create_dir(&staging)?;
        let _slot = maker_slot(self.path.parent().unwrap())?;
        let res = (|| -> io::Result<()> {
            build(&staging)?;
            SnapshotFiles::seal(&staging, key)?;
            fs::rename(&staging, &self.path)?;
            File::open(self.path.parent().unwrap())?.sync_all()?;
            Ok(())
        })();
        if let Err(e) = res {
            let _ = fs::remove_dir_all(&staging);
            let _ = self.downgrade_lease_shared();
            return Err(e);
        }
        self.downgrade_lease_shared()
    }

    /// Non-blocking variant of [`Self::try_prepare_snapshot`] for optional cache publication: returns `Ok(false)`
    /// without creating or modifying snapshot files if active readers hold the lease or no maker slot is free.
    pub(super) fn try_prepare_snapshot_nonblocking(&self, build: impl FnOnce(&Path) -> io::Result<()>) -> io::Result<bool> {
        let key = self.path.file_name().unwrap().to_str().unwrap();
        let reusable = self.file.is_none() || crate::elab::lean_meta::cache_base_dir().is_none();
        if reusable && SnapshotFiles::complete(&self.path, key)? {
            if self.exclusive_lease.load(Ordering::Acquire) {
                self.downgrade_lease_shared()?;
            }
            return Ok(true);
        }
        let _slot = if self.maker_slot.is_some() {
            // Exclusive entry lease and maker slot were already admitted atomically by `try_in_project_nonblocking`.
            None
        } else {
            if !self.upgrade_lease_exclusive(true)? {
                return Ok(false);
            }
            match try_maker_slot(self.path.parent().unwrap())? {
                Some(slot) => Some(slot),
                None => {
                    let _ = self.downgrade_lease_shared();
                    return Ok(false);
                }
            }
        };
        if self.path.try_exists()? { fs::remove_dir_all(&self.path)?; }
        let staging = staging(&self.path);
        if staging.try_exists()? { fs::remove_dir_all(&staging)?; }
        fs::create_dir(&staging)?;
        let res = (|| -> io::Result<()> {
            build(&staging)?;
            SnapshotFiles::seal(&staging, key)?;
            fs::rename(&staging, &self.path)?;
            File::open(self.path.parent().unwrap())?.sync_all()?;
            Ok(())
        })();
        if let Err(e) = res {
            let _ = fs::remove_dir_all(&staging);
            let _ = self.downgrade_lease_shared();
            return Err(e);
        }
        self.downgrade_lease_shared()?;
        Ok(true)
    }

    pub fn published(&mut self) {
        self.try_published().expect("touch cache lease");
    }

    pub fn try_published(&mut self) -> io::Result<()> {
        if self.exclusive_lease.load(Ordering::Acquire) {
            self.downgrade_lease_shared()?;
        }
        if let Some(ref file) = self.file {
            file.set_modified(SystemTime::now())?;
        }
        // The writer lock and maker slot cover publication; subsequent runs can share the snapshot while this lease lives.
        self.writer.take();
        self.maker_slot.take();
        Ok(())
    }
}

/// The cache directory holding snapshots and kernel images for `source`.
pub(crate) fn cache_root(source: &Path) -> PathBuf {
    project_cache(source).0
}

/// Separate cache directory holding workspace-prefix kernel images for `source`, so workspace images never evict
/// dependency snapshots or dependency kernel images under `cache_root(source)`.
pub(crate) fn ws_kernel_root(source: &Path) -> PathBuf {
    if let Some(run) = std::env::var_os(RUN_CACHE) {
        return PathBuf::from(run).join(".ws-kernels");
    }
    let user = crate::elab::lean_meta::cache_dir();
    if source.starts_with(&user) {
        return user.join("ws-kernels");
    }
    let source = std::fs::canonicalize(source).expect("export path");
    let identity = blake3::hash(source.as_os_str().as_encoded_bytes());
    let name = source.parent().and_then(Path::file_name).expect("export directory").to_string_lossy();
    user.join("projects").join(format!("{name}-{}-ws-kernels", &identity.to_hex()[..16]))
}

/// Separate staging directory on the same filesystem as `cache_root(source)` for background
/// dependency kernel image writes, outside the pruned snapshot directory.
pub(crate) fn ws_dep_staging_root(source: &Path) -> PathBuf {
    if let Some(run) = std::env::var_os(RUN_CACHE) {
        return PathBuf::from(run).join(".ws-dep-staging");
    }
    let user = crate::elab::lean_meta::cache_dir();
    if source.starts_with(&user) {
        return user.join("ws-dep-staging");
    }
    let root = cache_root(source);
    root.parent().unwrap_or(&root).join(".ws-dep-staging")
}

fn create_staging_dir(parent: &Path, prefix: &str) -> io::Result<(PathBuf, PathBuf, ExclusiveLock)> {
    fs::create_dir_all(parent)?;
    prune_abandoned_staging_dirs(parent, prefix);
    static SEQ: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
    let seq = SEQ.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    let nanos = SystemTime::now()
        .duration_since(SystemTime::UNIX_EPOCH)
        .map_or(0, |d| d.as_nanos());
    let name = format!("{prefix}{}-{seq}-{nanos}.d", std::process::id());
    let lock_file_path = parent.join(format!("{name}.lock"));
    let dir = parent.join(&name);
    // Verify the locked fd matches the live path inode so a concurrent orphan sweep cannot
    // leave us holding a lock on an unlinked inode before `create_dir`.
    let lock_file = lock_exclusive_path(&lock_file_path, true)?;
    if let Err(e) = fs::create_dir(&dir) {
        if matches!(same_inode(lock_file.file(), &lock_file_path), Ok(true)) {
            let _ = fs::remove_file(&lock_file_path);
        }
        return Err(e);
    }
    Ok((dir, lock_file_path, lock_file))
}

/// Exclusive lock-protected staging directory for detached dependency kernel image writes.
/// Creating one sweeps abandoned directories left by killed/aborted builds while preserving
/// directories whose lock file is held or whose files are still open by another process.
pub(crate) struct WsDepStaging {
    pub(crate) dir: PathBuf,
    lock_path: PathBuf,
    _lock: ExclusiveLock,
}

impl WsDepStaging {
    pub(crate) fn create(source: &Path) -> io::Result<Self> {
        let parent = ws_dep_staging_root(source);
        Self::create_in(&parent)
    }

    fn create_in(parent: &Path) -> io::Result<Self> {
        let (dir, lock_path, _lock) = create_staging_dir(parent, "dep-staging-")?;
        Ok(Self { dir, lock_path, _lock })
    }
}

impl Drop for WsDepStaging {
    fn drop(&mut self) {
        if std::process::id() != self._lock.owner {
            return;
        }
        let _ = fs::remove_dir_all(&self.dir);
        if matches!(same_inode(self._lock.file(), &self.lock_path), Ok(true)) {
            let _ = fs::remove_file(&self.lock_path);
        }
    }
}

/// Exclusive lock-protected staging directory under `ws_kernel_root(source)/.staging` for asynchronous
/// workspace-prefix kernel image writes (same filesystem as `ws-kernels/` for zero-copy hard-link publication).
pub(crate) struct WsKernelStaging {
    pub(crate) dir: PathBuf,
    lock_path: PathBuf,
    _lock: ExclusiveLock,
}

impl WsKernelStaging {
    pub(crate) fn create(source: &Path) -> io::Result<Self> {
        let ws_root = ws_kernel_root(source);
        Self::create_in(&ws_root)
    }

    fn create_in(ws_root: &Path) -> io::Result<Self> {
        fs::create_dir_all(ws_root)?;
        sweep_legacy_ws_staging_files(ws_root);
        let (dir, lock_path, _lock) = create_staging_dir(&ws_root.join(".staging"), "ws-staging-")?;
        Ok(Self { dir, lock_path, _lock })
    }
}

impl Drop for WsKernelStaging {
    fn drop(&mut self) {
        if std::process::id() != self._lock.owner {
            return;
        }
        let _ = fs::remove_dir_all(&self.dir);
        if matches!(same_inode(self._lock.file(), &self.lock_path), Ok(true)) {
            let _ = fs::remove_file(&self.lock_path);
        }
    }
}

/// Sweep abandoned workspace kernel staging directories (`.staging/ws-staging-*.d`) and legacy bare
/// `ws-staging-*` files in `ws_kernel_root(source)`, preserving active writers and published images.
pub(crate) fn sweep_ws_kernel_staging(source: &Path) {
    sweep_ws_kernel_staging_in(&ws_kernel_root(source));
}

pub(crate) fn sweep_ws_kernel_staging_in(ws_root: &Path) {
    if !ws_root.is_dir() {
        return;
    }
    let staging_dir = ws_root.join(".staging");
    if staging_dir.is_dir() {
        prune_abandoned_staging_dirs(&staging_dir, "ws-staging-");
    }
    sweep_legacy_ws_staging_files(ws_root);
}

fn staging_file_pids(name: &str) -> Vec<u32> {
    let mut pids = Vec::new();
    let Some(rest) = name.strip_prefix("ws-staging-") else { return pids };
    if let Some((p1, _)) = rest.split_once('-')
        && !p1.is_empty()
        && p1.bytes().all(|b| b.is_ascii_digit())
        && let Ok(pid) = p1.parse::<u32>()
        && pid > 0
    {
        pids.push(pid);
    }
    if let Some(stem) = rest.strip_suffix(".tmp")
        && let Some((_, p2)) = stem.rsplit_once('.')
        && !p2.is_empty()
        && p2.bytes().all(|b| b.is_ascii_digit())
        && let Ok(pid) = p2.parse::<u32>()
        && pid > 0
        && !pids.contains(&pid)
    {
        pids.push(pid);
    }
    pids
}

/// Sweep lock-less legacy `ws-staging-*` files written by older Leap binaries.
/// Assumes a single PID namespace when checking embedded PIDs; new builds use lock-protected
/// `.staging/ws-staging-*.d` directories instead.
fn sweep_legacy_ws_staging_files(ws_root: &Path) {
    let Ok(entries) = fs::read_dir(ws_root) else { return };
    let candidates: Vec<(PathBuf, String)> = entries
        .flatten()
        .filter_map(|e| {
            let ft = e.file_type().ok()?;
            if !ft.is_file() {
                return None;
            }
            let name = e.file_name().to_string_lossy().into_owned();
            name.starts_with("ws-staging-").then(|| (e.path(), name))
        })
        .collect();
    if candidates.is_empty() {
        return;
    }
    let Ok(sweep_lock) = open_lock(&ws_root.join(".staging-sweep.lock")) else { return };
    if lock(&sweep_lock, libc::LOCK_EX | libc::LOCK_NB).is_err() {
        return;
    }
    let _sweep_lock = ExclusiveLock::from_locked(sweep_lock);
    for (path, name) in candidates {
        let pids = staging_file_pids(&name);
        if pids.is_empty() || pids.iter().any(|&p| pid_alive(p)) {
            continue;
        }
        if matches!(process_holds(&path), Ok(false)) {
            let _ = fs::remove_file(&path);
        }
    }
}

fn prune_abandoned_staging_dirs(parent: &Path, prefix: &str) {
    // Serialize sweeps so two sweepers cannot race while unlinking abandoned lock files.
    let Ok(sweep_lock) = open_lock(&parent.join(".sweep.lock")) else { return };
    if lock(&sweep_lock, libc::LOCK_EX | libc::LOCK_NB).is_err() {
        return;
    }
    let _sweep_lock = ExclusiveLock::from_locked(sweep_lock);
    let Ok(entries) = fs::read_dir(parent) else { return };
    for entry in entries.flatten() {
        let Ok(ft) = entry.file_type() else { continue };
        let name = entry.file_name().to_string_lossy().into_owned();
        if !name.starts_with(prefix) {
            continue;
        }
        if ft.is_dir() {
            let path = entry.path();
            let lock_file_path = parent.join(format!("{name}.lock"));
            let Ok(lock_file) = lock_exclusive_path(&lock_file_path, true) else { continue };
            if matches!(process_holds(&path), Ok(false)) {
                let _ = fs::remove_dir_all(&path);
                if matches!(same_inode(lock_file.file(), &lock_file_path), Ok(true)) {
                    let _ = fs::remove_file(&lock_file_path);
                }
            }
        } else if ft.is_file() && let Some(dir_name) = name.strip_suffix(".lock") {
            let dir_path = parent.join(dir_name);
            if dir_path.exists() {
                continue;
            }
            let lock_file_path = entry.path();
            if let Ok(lock_file) = File::options().read(true).write(true).open(&lock_file_path)
                && lock(&lock_file, libc::LOCK_EX | libc::LOCK_NB).is_ok()
            {
                let lock_file = ExclusiveLock::from_locked(lock_file);
                if matches!(same_inode(lock_file.file(), &lock_file_path), Ok(true))
                    && !dir_path.exists()
                {
                    let _ = fs::remove_file(&lock_file_path);
                }
            }
        }
    }
}

/// Bump `key`'s lease timestamp so LRU retention keeps recently hit entries alive.
pub(crate) fn touch_lease(root: &Path, key: &str) {
    let lease_path = root.join(format!("{key}.lease"));
    if let Ok(file) = File::options().write(true).open(&lease_path) {
        let _ = file.set_modified(SystemTime::now());
    }
}

/// Whether `dir` holds a sealed, complete snapshot for `key`.
pub(crate) fn snapshot_complete(dir: &Path, key: &str) -> bool {
    SnapshotFiles::complete(dir, key).unwrap_or(false)
}

/// Take a non-blocking shared lease on an already-published snapshot `key` in `root`, without creating files or
/// waiting on writers (deadlock-free when called while building another snapshot). Returns the directory and lease
/// file so `prune` cannot delete the entry while the caller reads it.
pub(crate) fn try_lease_existing(root: &Path, key: &str) -> Option<(PathBuf, File)> {
    use std::os::unix::fs::MetadataExt;
    // A run that caches in its workspace never takes a snapshot its own cache holds: the project could have put it
    // there. It finds the home cache's as bundled ones, and makes any other itself.
    if crate::elab::lean_meta::cache_base_dir().is_some() {
        return None;
    }
    let lease_path = root.join(format!("{key}.lease"));
    let file = File::open(&lease_path).ok()?;
    lock(&file, libc::LOCK_SH | libc::LOCK_NB).ok()?;
    let now = fs::metadata(&lease_path).ok()?;
    let open = file.metadata().ok()?;
    if now.ino() != open.ino() || now.dev() != open.dev() {
        return None;
    }
    let dir = root.join(key);
    if !SnapshotFiles::complete(&dir, key).ok()? {
        return None;
    }
    Some((dir, file))
}

/// Lengths of the immutable payload files. Later parser and visibility caches share
/// this directory and are independent of the snapshot transaction.
#[derive(serde::Serialize, serde::Deserialize)]
struct SnapshotFiles {
    key: String,
    files: std::collections::BTreeMap<String, u64>,
}

impl SnapshotFiles {
    fn seal(dir: &Path, key: &str) -> io::Result<()> {
        let mut files = std::collections::BTreeMap::new();
        for entry in fs::read_dir(dir)? {
            let entry = entry?;
            let file = File::open(entry.path())?;
            file.sync_all()?;
            files.insert(entry.file_name().into_string().expect("snapshot file name"), file.metadata()?.len());
        }
        let manifest = Self { key: key.to_owned(), files };
        let marker = File::create_new(dir.join("snapshot.json"))?;
        serde_json::to_writer(&marker, &manifest)?;
        marker.sync_all()?;
        File::open(dir)?.sync_all()
    }

    fn complete(dir: &Path, key: &str) -> io::Result<bool> {
        let bytes = match fs::read(dir.join("snapshot.json")) {
            Err(e) if e.kind() == io::ErrorKind::NotFound => return Ok(false),
            result => result?,
        };
        let Ok(manifest) = serde_json::from_slice::<Self>(&bytes) else { return Ok(false); };
        if manifest.key != key || manifest.files.is_empty() { return Ok(false); }
        for (name, len) in manifest.files {
            let metadata = match fs::symlink_metadata(dir.join(name)) {
                Err(e) if e.kind() == io::ErrorKind::NotFound => return Ok(false),
                result => result?,
            };
            if !metadata.is_file() || metadata.len() != len { return Ok(false); }
        }
        Ok(true)
    }
}

/// The memory a set's making takes at its peak: the dependency snapshot's ingest reads the whole export (about 6 GB for
/// CompPoly's dependencies).
const MAKER_MEMORY: u64 = 8 << 30;

fn maker_slot_count() -> io::Result<u64> {
    let meminfo = fs::read_to_string("/proc/meminfo")?;
    let total: u64 = meminfo.lines().find_map(|l| l.strip_prefix("MemTotal:"))
        .and_then(|v| v.split_whitespace().next()?.parse().ok()).expect("MemTotal");
    Ok(((total << 10) / MAKER_MEMORY).max(1))
}

fn try_maker_slot(root: &Path) -> io::Result<Option<ExclusiveLock>> {
    let slots = maker_slot_count()?;
    for slot in 0..slots {
        let file = open_lock(&root.join(format!(".make-{slot}")))?;
        if lock(&file, libc::LOCK_EX | libc::LOCK_NB).is_ok() {
            return Ok(Some(ExclusiveLock::from_locked(file)));
        }
    }
    Ok(None)
}

/// A slot for making a set (`.make-N`), of one per MAKER_MEMORY of the machine's memory: sets of different keys are made
/// at the same time as far as memory allows, and one at a time on a machine of less than twice that.
fn maker_slot(root: &Path) -> io::Result<ExclusiveLock> {
    loop {
        if let Some(file) = try_maker_slot(root)? { return Ok(file); }
        std::thread::sleep(Duration::from_millis(500));
    }
}

/// Where a set is made before it is renamed into place: `KEY.tmp`, whose key prune reads back.
fn staging(path: &Path) -> PathBuf {
    let mut name = path.file_name().expect("cache set").to_owned();
    name.push(".tmp");
    path.with_file_name(name)
}

impl Drop for Lease {
    fn drop(&mut self) {
        // Retention is measured from the end of use, including runs longer than the idle timeout.
        if let Some(ref file) = self.file {
            let _ = file.set_modified(SystemTime::now());
            if self.exclusive_lease.load(Ordering::Acquire) && std::process::id() == self.owner {
                let _ = file.unlock();
            }
        }
    }
}

/// A proc maps pathname follows five whitespace-delimited fields and may itself contain spaces.
fn mapped_matches(mut line: &[u8], prefix: &[u8]) -> bool {
    for _ in 0..5 {
        line = line.trim_ascii_start();
        let end = line.iter().position(u8::is_ascii_whitespace).unwrap_or(line.len());
        line = &line[end..];
    }
    line.trim_ascii_start().strip_prefix(prefix).is_some_and(|suffix| {
        suffix.is_empty() || suffix.starts_with(b"/") || suffix == b" (deleted)"
    })
}

/// Mappings and open files also protect consumers that do not acquire a lease (for directories or regular files).
pub(crate) fn process_holds(path: &Path) -> std::io::Result<bool> {
    use std::os::unix::fs::MetadataExt;
    use std::os::unix::ffi::OsStrExt;
    let canon = std::fs::canonicalize(path).unwrap_or_else(|_| path.to_path_buf());
    let prefix = canon.as_os_str().as_bytes();
    // This process's effective user, `/proc/self`'s owner.
    let euid = std::fs::metadata("/proc/self")?.uid();
    for entry in std::fs::read_dir("/proc")? {
        let entry = entry?;
        if !entry.file_name().as_bytes().iter().all(u8::is_ascii_digit) { continue; }
        let process = entry.path();
        // The cache belongs to this user's compiler processes; other users' proc entries are not readable.
        match process.metadata() {
            Ok(metadata) if metadata.uid() != euid => continue,
            Ok(_) => {},
            Err(e) if process_gone(&e) => continue,
            Err(e) => return Err(e),
        }
        match std::fs::read(process.join("maps")) {
            Ok(maps) => {
                if maps.split(|b| *b == b'\n').any(|line| mapped_matches(line, prefix)) { return Ok(true); }
            }
            Err(e) if process_gone(&e) || e.kind() == std::io::ErrorKind::PermissionDenied => continue,
            // Leases protect compiler runs even when ptrace restrictions hide their proc entries.
            Err(e) => return Err(e),
        }
        let fds = match std::fs::read_dir(process.join("fd")) {
            Ok(fds) => fds,
            Err(e) if process_gone(&e) || e.kind() == std::io::ErrorKind::PermissionDenied => continue,
            Err(e) => return Err(e),
        };
        if open_files_below(fds, &canon)? {
            return Ok(true);
        }
    }
    Ok(false)
}

/// An opened proc fd directory can outlive its process. Iterating it then reports that the process is gone.
fn open_files_below(fds: fs::ReadDir, path: &Path) -> io::Result<bool> {
    for fd in fds {
        let fd = match fd {
            Ok(fd) => fd,
            Err(e) if process_gone(&e) => return Ok(false),
            Err(e) => return Err(e),
        };
        match fs::read_link(fd.path()) {
            Ok(target) if target.starts_with(path) => return Ok(true),
            Ok(_) => {},
            Err(e) if process_gone(&e) || e.kind() == io::ErrorKind::PermissionDenied => {},
            Err(e) => return Err(e),
        }
    }
    Ok(false)
}

/// Keep at most `retention.keep` sets per project, plus any held by running processes; idle sets expire after
/// `retention.idle`.
fn prune(root: &Path, current: &str, now: SystemTime, retention: Retention) -> std::io::Result<()> {
    let mut sets = Vec::new();
    for entry in std::fs::read_dir(root)? {
        let entry = entry?;
        if !entry.file_type()?.is_dir() { continue; }
        let name = entry.file_name().to_string_lossy().into_owned();
        if name.starts_with('.') { continue; }
        // A key may contain dots (a bootstrap set's names the kernel base file).
        let key = name.strip_suffix(".tmp").unwrap_or(&name);
        if key == current {
            // The caller holds this set's writer lock, so another transaction cannot be writing here.
            if name.ends_with(".tmp") && process_holds(&entry.path()).is_ok_and(|held| !held) {
                std::fs::remove_dir_all(entry.path())?;
            }
            continue;
        }
        let lease_path = root.join(format!("{key}.lease"));
        let lease = open_lock(&lease_path)?;
        let used = lease.metadata()?.modified()?;
        sets.push((used, name, lease_path, lease));
    }
    sets.sort_by(|a, b| b.0.cmp(&a.0));
    let mut idle = Vec::new();
    // Count protected sets first, so an older active set takes precedence over a newer idle set.
    let mut retained: usize = 1;
    for (used, name, lease_path, lease) in sets {
        let path = root.join(&name);
        if lock(&lease, libc::LOCK_EX | libc::LOCK_NB).is_err() {
            retained += 1;
            continue;
        }
        let lease = ExclusiveLock::from_locked(lease);
        match process_holds(&path) {
            Ok(false) => idle.push((used, name, lease_path, lease)),
            Ok(true) | Err(_) => retained += 1,
        }
    }
    for (used, name, lease_path, _lease) in idle {
        let expired = retention.idle.is_some_and(|idle| now.duration_since(used).unwrap_or_default() >= idle);
        if expired || retained >= retention.keep || name.ends_with(".tmp") {
            std::fs::remove_dir_all(root.join(&name))?;
            // A transaction may share its key with the published set.
            if !name.ends_with(".tmp") {
                std::fs::remove_file(lease_path)?;
                // The set's writer lock goes with it unless a process holds it (or waits for it: lock_path).
                let writer = root.join(format!("{}.build", name));
                if let Ok(file) = open_lock(&writer) && lock(&file, libc::LOCK_EX | libc::LOCK_NB).is_ok() {
                    let _writer = ExclusiveLock::from_locked(file);
                    std::fs::remove_file(&writer)?;
                }
            }
            continue;
        }
        retained += 1;
    }
    sweep_ws_kernel_staging_in(root);
    Ok(())
}

struct Key(blake3::Hasher);

impl Key {
    fn new(kind: &[u8]) -> Self {
        let mut key = Self(blake3::Hasher::new());
        key.bytes(kind);
        key.bytes(env!("LEAP_BUILD_ID").as_bytes());
        key
    }
    fn bytes(&mut self, bytes: &[u8]) {
        self.0.update(&(bytes.len() as u64).to_le_bytes());
        self.0.update(bytes);
    }
    fn file(&mut self, path: &Path, symlink: bool) {
        if symlink {
            let metadata = std::fs::metadata(path).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
            self.bytes(&lean_rt::region::file_identity(&metadata));
            return;
        }
        // Regular files are keyed by their content.
        let mut file = std::fs::File::open(path).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
        let mut content = blake3::Hasher::new();
        content.update_reader(&mut file).expect("hash build input");
        self.bytes(content.finalize().as_bytes());
    }
    fn finish(self) -> String { self.0.finalize().to_hex().to_string() }
}

pub(super) fn dependencies(dirs: &[&Path]) -> String {
    let mut key = Key::new(b"dependency snapshot");
    for dir in dirs {
        let mut files: Vec<_> = std::fs::read_dir(dir).expect("input directory")
            .map(|entry| {
                let entry = entry.expect("input entry");
                (entry.file_name(), entry.file_type().expect("build input").is_symlink())
            })
            .collect();
        files.sort_unstable_by(|a, b| a.0.cmp(&b.0));
        key.bytes(&(files.len() as u64).to_le_bytes());
        for (name, symlink) in files {
            key.bytes(name.as_encoded_bytes());
            key.file(&dir.join(name), symlink);
        }
    }
    key.finish()
}

/// Seal the snapshot in `dir` as the one of the name `key`: its files with their lengths, in `snapshot.json`.
pub(crate) fn seal(dir: &Path, key: &str) -> io::Result<()> {
    SnapshotFiles::seal(dir, key)
}

/// The files the seal of the complete snapshot in `dir` of the name `key` lists, `snapshot.json` among them: none when it
/// is not complete. Files a process adds to a snapshot after its seal (its parser and visibility caches) are not of it.
pub(crate) fn sealed_files(dir: &Path, key: &str) -> io::Result<Option<Vec<String>>> {
    if !SnapshotFiles::complete(dir, key)? { return Ok(None); }
    let manifest: SnapshotFiles = serde_json::from_slice(&fs::read(dir.join("snapshot.json"))?).map_err(io::Error::other)?;
    Ok(Some(manifest.files.into_keys().chain(["snapshot.json".to_string()]).collect()))
}

/// The files the seal of the snapshot in `dir` of the name `key` lists, without `snapshot.json`, read alone: none when it has
/// no seal of that name.
pub(crate) fn seal_names(dir: &Path, key: &str) -> io::Result<Option<Vec<String>>> {
    let bytes = match fs::read(dir.join("snapshot.json")) {
        Err(e) if e.kind() == io::ErrorKind::NotFound => return Ok(None),
        result => result?,
    };
    let Ok(manifest) = serde_json::from_slice::<SnapshotFiles>(&bytes) else { return Ok(None) };
    Ok((manifest.key == key).then(|| manifest.files.into_keys().collect()))
}

/// Install `staged`, a sealed snapshot that `leap cache get` downloaded (a set's dependency snapshot or kernel image), as
/// the entry of its name in the user's snapshot cache `root` (`~/.cache/leap/snapshots`), unless the cache has that
/// entry complete: false when `staged` is not a complete snapshot of its name. Its files are synced first, as those of a
/// snapshot made here are, and it takes the cache's lease and writer lock as a build making it would.
pub(crate) fn install(root: &Path, staged: &Path) -> io::Result<bool> {
    let key = staged.file_name().and_then(|n| n.to_str()).expect("a snapshot's name");
    if !SnapshotFiles::complete(staged, key)? { return Ok(false); }
    let mut lease = Lease::try_in_project(root, key, USER)?;
    if !SnapshotFiles::complete(&lease.path, key)? {
        sync_tree(staged)?;
        lease.upgrade_lease_exclusive(false)?;
        if lease.path.try_exists()? { fs::remove_dir_all(&lease.path)?; }
        fs::rename(staged, &lease.path)?;
        File::open(root)?.sync_all()?;
        lease.downgrade_lease_shared()?;
    }
    lease.try_published()?;
    Ok(true)
}

/// Sync the files under `dir`, and the directories.
fn sync_tree(dir: &Path) -> io::Result<()> {
    for entry in fs::read_dir(dir)? {
        let entry = entry?;
        if entry.file_type()?.is_dir() { sync_tree(&entry.path())?; } else { File::open(entry.path())?.sync_all()?; }
    }
    File::open(dir)?.sync_all()
}

/// The snapshot of a dependency set: the set's key, its modules' artifact hashes in build order.
pub(crate) fn dependency_set(set: &crate::artifact::Hash) -> String {
    let mut key = Key::new(b"dependency set snapshot with repeated declarations and packed unexposed defs");
    key.bytes(set);
    key.finish()
}

/// Kernel images, keyed by the dependency set they replay with a version: the binary that replays them (whose kernel
/// worker writes them), the kernel layout and the artifact toolchain. The empty dependency set has the same key across
/// toolchains, but its bootstrap header is toolchain-specific.
pub(super) struct KernelImageKeys {
    prefix: &'static str,
    suffix: String,
}

impl KernelImageKeys {
    // Bind the inputs in one digest so the key plus its lock suffix fits a 143-byte filename.
    fn version(build: &str, base: &Path, toolchain: &crate::artifact::Hash) -> blake3::Hash {
        let mut h = blake3::Hasher::new();
        h.update(build.as_bytes());
        h.update(base.as_os_str().as_encoded_bytes());
        h.update(toolchain);
        h.finalize()
    }

    fn current_version() -> blake3::Hash {
        Self::version(env!("LEAP_BUILD_ID"), &leap_kernel::snapshot::path(Path::new("")), &crate::artifact::toolchain())
    }

    pub(super) fn dependencies() -> Self {
        Self { prefix: "", suffix: format!("-image-{}", Self::current_version()) }
    }

    pub(super) fn workspace() -> Self {
        Self { prefix: "ws-", suffix: format!("-k-{}", Self::current_version()) }
    }

    pub(super) fn key(&self, hash: &crate::artifact::Hash) -> String {
        format!("{}{}{}", self.prefix, crate::artifact::hex(hash), self.suffix)
    }

    /// Prefix and superset searches must enforce the same image version as exact lookups.
    pub(super) fn matches(&self, name: &str) -> bool {
        name.starts_with(self.prefix) && name.ends_with(&self.suffix)
    }
}

/// Parsed stock parser entries and their visible dependency prefixes, before project entries are replaced.
pub(super) fn parser_plan(export: &Path, plan: &[u8]) -> String {
    let mut key = Key::new(b"parser import plan flat v1");
    let symlink = std::fs::symlink_metadata(export).expect("parser export").is_symlink();
    key.file(export, symlink);
    key.bytes(plan);
    key.finish()
}

pub(super) fn parsers(export: &[u8], plan: &[u8], runtime: &[[u8; 32]]) -> String {
    let mut key = Key::new(b"dependency parsers flat v1");
    key.bytes(blake3::hash(export).as_bytes());
    key.bytes(plan);
    for fingerprint in runtime { key.bytes(fingerprint); }
    key.finish()
}

/// Shared key for `parsers-base-<key>.bin` across `leap build` (`driver.rs`) and `lake serve` (`lsp_env.rs`).
pub(super) fn base_parsers(export_key: &str, pexport: &crate::parse::state::Export) -> String {
    parsers(export_key.as_bytes(), b"plan-base-v1", &[pexport.names_fingerprint()])
}

#[cfg(test)]
pub(crate) mod tests {
    use super::*;

    #[test]
    fn kernel_image_keys_isolate_binary_layout_and_toolchain_even_for_empty_dependencies() {
        let empty = super::super::deps::DependencySet::key_of(std::iter::empty());
        let hash = crate::artifact::hex(&empty);
        let base = leap_kernel::snapshot::path(Path::new(""));
        let build = env!("LEAP_BUILD_ID");
        let mut toolchain = crate::artifact::toolchain();
        let version = KernelImageKeys::version(build, &base, &toolchain);
        let other_binary = KernelImageKeys::version("another build", &base, &toolchain);
        let other_layout = KernelImageKeys::version(build, Path::new(".kernelbase-another"), &toolchain);
        toolchain[0] ^= 1;
        let other_toolchain = KernelImageKeys::version(build, &base, &toolchain);
        let deps = KernelImageKeys::dependencies();
        let workspace = KernelImageKeys::workspace();
        for (keys, other, stem) in [
            (&deps, &workspace, format!("{hash}-image")),
            (&workspace, &deps, format!("ws-{hash}-k")),
        ] {
            let key = keys.key(&empty);
            assert_eq!(key, format!("{stem}-{version}"));
            assert!(format!("{key}.lease").len() <= 143);
            assert!(keys.matches(&key));
            assert!(!other.matches(&key));
            assert!(!keys.matches(&format!("{key}.tmp")));
            assert!(!keys.matches(&format!("{stem}-0123456789abcdef")));
            assert!(!keys.matches(&format!("{stem}-{other_binary}")));
            assert!(!keys.matches(&format!("{stem}-{other_layout}")));
            assert!(!keys.matches(&format!("{stem}-{other_toolchain}")));
        }
    }

    #[test]
    fn mapped_paths_preserve_spaces_deleted_files_and_directory_boundaries() {
        let root = b"/cache/project one/set";
        for line in [
            b"1000-2000 r--p 00000000 09:02 123 /cache/project one/set".as_slice(),
            b"1000-2000 r--p 00000000 09:02 123 /cache/project one/set (deleted)".as_slice(),
            b"1000-2000 r--p 00000000 09:02 123 /cache/project one/set/nodes.bin".as_slice(),
            b"1000-2000  r--p\t00000000 09:02   123    /cache/project one/set/nodes.bin (deleted)".as_slice(),
        ] { assert!(mapped_matches(line, root)); }
        for line in [
            b"1000-2000 r--p 00000000 09:02 123 /cache/project one/set2/nodes.bin".as_slice(),
            b"1000-2000 r--p 00000000 09:02 123 /other/cache/project one/set/nodes.bin".as_slice(),
            b"1000-2000 rw-p 00000000 00:00 0 [anon:/cache/project one/set/nodes.bin]".as_slice(),
            b"1000-2000 rw-p 00000000 00:00 0".as_slice(),
        ] { assert!(!mapped_matches(line, root)); }
    }

    struct Project(PathBuf);
    impl Project {
        fn new() -> Self {
            static NEXT: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
            let path = std::env::temp_dir().join(format!("leap-retention-{}-{}", std::process::id(),
                NEXT.fetch_add(1, std::sync::atomic::Ordering::Relaxed)));
            std::fs::create_dir_all(&path).unwrap();
            Self(path)
        }
        fn set(&self, key: &str, age: u64) {
            std::fs::create_dir(self.0.join(key)).unwrap();
            open_lock(&self.0.join(format!("{}.lease", key.strip_suffix(".tmp").unwrap_or(key)))).unwrap()
                .set_modified(SystemTime::now() - Duration::from_secs(age)).unwrap();
        }
        fn acquire(&self, key: &str) -> Lease {
            let mut lease = Lease::in_project(&self.0, key, PROJECT);
            std::fs::create_dir_all(&lease.path).unwrap();
            lease.published();
            lease
        }
    }
    impl Drop for Project {
        fn drop(&mut self) { std::fs::remove_dir_all(&self.0).unwrap(); }
    }

    #[test]
    fn snapshot_repairs_incomplete_payloads_before_readers_use_them() {
        let project = Project::new();
        let key = "dependency";
        let acquire = || Lease::in_project(&project.0, key, PROJECT);
        let build = |dir: &Path| {
            fs::write(dir.join("env.bin"), b"environment").unwrap();
            fs::write(dir.join("dups.bin"), []).unwrap();
        };
        let prepare = || acquire().prepare_snapshot(build).unwrap();
        let snapshot = project.0.join(key);
        fs::create_dir(&snapshot).unwrap();
        fs::write(snapshot.join("env.bin"), []).unwrap();
        prepare();
        fs::write(snapshot.join("parser.bin"), b"derived").unwrap();
        acquire().prepare_snapshot(|_| panic!("complete snapshot rebuilt")).unwrap();
        for (file, replacement) in [
            ("env.bin", Some(&b""[..])),
            ("env.bin", Some(&b"environ"[..])),
            ("dups.bin", None),
            ("snapshot.json", Some(&b"{"[..])),
            ("snapshot.json", None),
        ] {
            match replacement {
                Some(bytes) => fs::write(snapshot.join(file), bytes).unwrap(),
                None => fs::remove_file(snapshot.join(file)).unwrap(),
            }
            prepare();
            assert_eq!(fs::read(snapshot.join("env.bin")).unwrap(), b"environment");
            assert!(SnapshotFiles::complete(&snapshot, key).unwrap());
        }
    }

    #[test]
    fn snapshot_repair_waits_for_readers_and_shares_the_rebuilt_entry() {
        use std::sync::mpsc;
        let project = Project::new();
        let reader = project.acquire("dependency");
        let root = &project.0;
        std::thread::scope(|threads| {
            let (started, ready) = mpsc::channel();
            let (writing, wrote) = mpsc::channel();
            threads.spawn(move || {
                let mut writer = Lease::in_project(root, "dependency", PROJECT);
                started.send(()).unwrap();
                writer.prepare_snapshot(|dir| {
                    fs::write(dir.join("env.bin"), b"environment").unwrap();
                    writing.send(()).unwrap();
                }).unwrap();
                writer.published();
                let next = Lease::in_project(root, "dependency", PROJECT);
                next.prepare_snapshot(|_| panic!("second reader rebuilt")).unwrap();
            });
            ready.recv().unwrap();
            assert!(wrote.recv_timeout(Duration::from_millis(50)).is_err());
            drop(reader);
            wrote.recv().unwrap();
        });
    }

    #[test]
    fn another_key_is_leased_while_a_set_is_made() {
        use std::sync::mpsc;
        let project = Project::new();
        let root = &project.0;
        let env = |dir: &Path| fs::write(dir.join("env.bin"), b"environment").unwrap();
        std::thread::scope(|threads| {
            let (making, made) = mpsc::channel();
            let (finish, finishing) = mpsc::channel::<()>();
            threads.spawn(move || {
                let mut first = Lease::in_project(root, "first-bootstrap.kernelbase-1", PROJECT);
                first.prepare_snapshot(|dir| {
                    env(dir);
                    making.send(()).unwrap();
                    finishing.recv().unwrap();
                }).unwrap();
                first.published();
            });
            made.recv().unwrap();
            // While the first set is being made, another key is leased (pruning on the way leaves the first set alone);
            // its set is made once a maker slot is free.
            let mut second = Lease::in_project(root, "second", PROJECT);
            assert!(root.join("first-bootstrap.kernelbase-1.tmp").is_dir());
            finish.send(()).unwrap();
            second.prepare_snapshot(env).unwrap();
            second.published();
        });
        assert!(SnapshotFiles::complete(&root.join("first-bootstrap.kernelbase-1"), "first-bootstrap.kernelbase-1").unwrap());
        assert!(SnapshotFiles::complete(&root.join("second"), "second").unwrap());
    }

    #[test]
    fn retention_expires_idle_sets_and_caps_recent_sets() {
        let project = Project::new();
        project.set("expired", 3601);
        project.set("older", 20);
        project.set("newer", 10);
        let current = project.acquire("current");
        assert!(!project.0.join("expired").exists());
        assert!(!project.0.join("older").exists());
        assert!(project.0.join("newer").is_dir());
        assert!(current.path.is_dir());
        drop(current);
        // Hits renew last use, and dropping the lease records when the run actually finished.
        let lease = project.acquire("current");
        lease.file.as_ref().unwrap().set_modified(SystemTime::now() - Duration::from_secs(7200)).unwrap();
        drop(lease);
        assert!(project.0.join("current.lease").metadata().unwrap().modified().unwrap().elapsed().unwrap() < Duration::from_secs(5));
    }

    /// The user's cache keeps its most recent sets however long ago they were used, and drops older ones.
    #[test]
    fn user_retention_keeps_recent_sets_without_expiry() {
        let project = Project::new();
        // Days old, newest last: with the current one, `USER.keep` sets stay.
        let keys: Vec<String> = (0..USER.keep + 1).map(|i| format!("set{i}")).collect();
        for (i, key) in keys.iter().enumerate() {
            project.set(key, (keys.len() - i) as u64 * 86400);
        }
        let mut current = Lease::in_project(&project.0, "current", USER);
        std::fs::create_dir_all(&current.path).unwrap();
        current.published();
        let dropped = keys.len() + 1 - USER.keep;
        for key in &keys[..dropped] { assert!(!project.0.join(key).exists(), "{key} dropped"); }
        for key in &keys[dropped..] { assert!(project.0.join(key).is_dir(), "{key} kept"); }
        drop(current);
    }

    #[test]
    fn cache_hits_renew_without_scanning_other_sets() {
        let project = Project::new();
        project.set("current", 0);
        project.set("expired", 7200);
        let current = project.acquire("current");
        assert!(project.0.join("expired").is_dir());
        drop(current);
        let next = project.acquire("next");
        assert!(!project.0.join("expired").exists());
        drop(next);
    }

    #[test]
    fn retention_protects_active_leases_before_retaining_idle_sets() {
        let project = Project::new();
        let active = project.acquire("active");
        active.file.as_ref().unwrap().set_modified(SystemTime::now() - Duration::from_secs(7200)).unwrap();
        project.set("recent", 1);
        let current = project.acquire("current");
        assert!(active.path.is_dir());
        assert!(!project.0.join("recent").exists());
        drop(current);
        drop(active);
    }

    /// Only the protection is checked here: once this process lets go, another test's forked child can still hold the
    /// file or mapping it inherited until it execs, so whether the sets go then is not this test's to decide (pruning
    /// of unheld idle sets is `retention_expires_idle_sets_and_caps_recent_sets`).
    #[test]
    fn retention_protects_open_files_and_mappings_without_leases() {
        let project = Project::new();
        project.set("open", 7200);
        project.set("mapped", 7200);
        let open = File::create(project.0.join("open/data")).unwrap();
        let mapped_path = project.0.join("mapped/data");
        std::fs::write(&mapped_path, b"snapshot").unwrap();
        let file = File::open(&mapped_path).unwrap();
        let map = crate::artifact::map_immutable(&file).unwrap();
        drop(file);
        assert!(process_holds(&project.0.join("open")).unwrap());
        assert!(process_holds(&project.0.join("mapped")).unwrap());
        let current = project.acquire("current");
        assert!(project.0.join("open").exists());
        assert!(project.0.join("mapped").exists());
        drop(open);
        drop(map);
        drop(current);
    }

    #[test]
    fn retention_cleans_abandoned_snapshot_transactions() {
        let project = Project::new();
        project.set("aborted.123.tmp", 0);
        project.set("current.456.tmp", 0);
        let current = project.acquire("current");
        assert!(!project.0.join("aborted.123.tmp").exists());
        assert!(!project.0.join("current.456.tmp").exists());
        drop(current);
    }

    #[test]
    fn input_identity_covers_rewrites_links_parser_plan_and_runtime_images() {
        let dir = std::env::temp_dir().join(format!("leap-cache-{}", std::process::id()));
        std::fs::create_dir_all(dir.join("inputs")).unwrap();
        let source = dir.join("source");
        std::fs::write(&source, b"first").unwrap();
        std::os::unix::fs::symlink(&source, dir.join("inputs/0.bin")).unwrap();
        let plan = dir.join("inputs/modules.txt");
        std::fs::write(&plan, b"Dependency\n").unwrap();
        let dirs = &[dir.join("inputs")];
        let before = dependencies(&[&dirs[0]]);
        std::fs::write(&plan, b"Dependency\n").unwrap();
        assert_eq!(before, dependencies(&[&dirs[0]]), "regenerated import plans keep their identity");
        let time = source.metadata().unwrap().modified().unwrap();
        // The filesystem's change timestamp advances on clock ticks, even though it has nanosecond fields.
        std::thread::sleep(std::time::Duration::from_millis(10));
        std::fs::write(&source, b"other").unwrap();
        std::fs::File::options().write(true).open(&source).unwrap().set_modified(time).unwrap();
        assert_ne!(before, dependencies(&[&dirs[0]]));
        let rewritten = dependencies(&[&dirs[0]]);
        let replacement = dir.join("replacement");
        std::fs::write(&replacement, b"third").unwrap();
        std::fs::File::options().write(true).open(&replacement).unwrap().set_modified(time).unwrap();
        std::fs::rename(replacement, &source).unwrap();
        assert_ne!(rewritten, dependencies(&[&dirs[0]]), "replaced input inode");
        let first = parsers(b"first", b"module A", &[[1; 32]]);
        assert_ne!(first, parsers(b"other", b"module A", &[[1; 32]]));
        assert_ne!(first, parsers(b"first", b"module B", &[[1; 32]]));
        assert_ne!(first, parsers(b"first", b"module A", &[[2; 32]]));
        let prepared = parser_plan(&source, b"module A");
        assert_ne!(prepared, parser_plan(&source, b"module B"));
        let copied = dir.join("source-copy");
        std::fs::copy(&source, &copied).unwrap();
        assert_eq!(prepared, parser_plan(&copied, b"module A"), "identical copied parser exports share their import plan");
        std::thread::sleep(std::time::Duration::from_millis(10));
        std::fs::write(&source, b"four!").unwrap();
        std::fs::File::options().write(true).open(&source).unwrap().set_modified(time).unwrap();
        assert_ne!(prepared, parser_plan(&source, b"module A"), "rewritten parser exports invalidate their import plan");
        if std::env::var_os(RUN_CACHE).is_none() {
            let user = crate::elab::lean_meta::cache_dir();
            assert_eq!(project_cache(&user).0, project_cache(&user.join("sets/example")).0);
        }
        std::fs::remove_dir_all(dir).unwrap();
    }

    #[test]
    fn try_lease_existing_protects_complete_snapshots_without_blocking() {
        let project = Project::new();
        assert!(try_lease_existing(&project.0, "missing").is_none());
        let mut writer = Lease::in_project(&project.0, "base", PROJECT);
        writer.prepare_snapshot(|dir| {
            fs::write(dir.join("kernel.image"), b"img").unwrap();
        }).unwrap();
        writer.published();
        drop(writer);

        let (dir, guard) = try_lease_existing(&project.0, "base").expect("sealed base snapshot");
        assert_eq!(dir, project.0.join("base"));
        // While `guard` is held, an exclusive prune check cannot remove `base` even if aged past retention.
        project.0.join("base.lease").metadata().unwrap();
        let old = SystemTime::now() - Duration::from_secs(7200);
        File::options().write(true).open(project.0.join("base.lease")).unwrap().set_modified(old).unwrap();
        prune(&project.0, "other", SystemTime::now(), PROJECT).unwrap();
        assert!(project.0.join("base/kernel.image").is_file());
        drop(guard);

        // A concurrent fork can still hold the lease until its child execs.
        let deadline = std::time::Instant::now() + Duration::from_secs(2);
        loop {
            prune(&project.0, "other", SystemTime::now(), PROJECT).unwrap();
            if !dir.exists() { break; }
            assert!(std::time::Instant::now() < deadline, "released snapshot was not pruned");
            std::thread::sleep(Duration::from_millis(10));
        }
        assert!(try_lease_existing(&project.0, "base").is_none());
    }

    #[test]
    fn prune_ignores_dot_staging_dirs() {
        let project = Project::new();
        let root = &project.0;
        fs::create_dir_all(root.join(".ws-dep-staging/dep-staging-1")).unwrap();
        fs::write(root.join(".ws-dep-staging/dep-staging-1/kernel.image"), b"img").unwrap();
        for i in 0..4 {
            let k = format!("snap-{i}");
            let d = root.join(&k);
            fs::create_dir_all(&d).unwrap();
            SnapshotFiles::seal(&d, &k).unwrap();
            let _ = open_lock(&root.join(format!("{k}.lease"))).unwrap();
        }
        prune(root, "snap-3", SystemTime::now(), PROJECT).unwrap();
        assert!(root.join(".ws-dep-staging/dep-staging-1/kernel.image").is_file());
        assert!(!root.join(".ws-dep-staging.lease").exists());
    }

    #[test]
    fn ws_dep_staging_cleans_abandoned_and_protects_active() {
        let project = Project::new();
        let parent = project.0.join("ws-dep-staging");
        let active = WsDepStaging::create_in(&parent).unwrap();
        let active_img = active.dir.join("kernel.image");
        fs::write(&active_img, b"active").unwrap();

        let abandoned = parent.join("dep-staging-999999-0-0.d");
        let abandoned_lock = parent.join("dep-staging-999999-0-0.d.lock");
        fs::create_dir_all(&abandoned).unwrap();
        fs::write(abandoned.join("kernel.image"), b"stale").unwrap();
        fs::write(&abandoned_lock, b"").unwrap();

        let second = WsDepStaging::create_in(&parent).unwrap();
        assert!(!abandoned.exists(), "abandoned unlocked staging dir must be pruned");
        assert!(!abandoned_lock.exists(), "abandoned lock file must be pruned");
        assert!(active_img.is_file(), "active locked staging dir must be preserved");
        drop(second);
        drop(active);
        assert!(!active_img.exists(), "dropped staging dir must be removed");
    }

    #[test]
    fn nonblocking_acquire_does_not_prune_when_maker_slots_are_busy() {
        let project = Project::new();
        let root = &project.0;
        let single_keep = Retention { keep: 1, idle: None };
        let mut existing = Lease::in_project(root, "existing", single_keep);
        existing.prepare_snapshot(|dir| {
            fs::write(dir.join("kernel.image"), b"keep-me").unwrap();
        }).unwrap();
        existing.published();
        drop(existing);
        assert!(SnapshotFiles::complete(&root.join("existing"), "existing").unwrap());

        // A process another test spawns or forks holds a copy of each descriptor open in this one, and so the lock on its
        // file, until its exec or exit closes it, also after this test dropped its own: the locks the test takes wait, and
        // those it releases it unlocks first.
        let wait_free = |path: &Path| {
            let file = open_lock(path).unwrap();
            lock(&file, libc::LOCK_EX).unwrap();
            file.unlock().unwrap();
        };

        // Hold every maker slot in `root`.
        let slots = maker_slot_count().unwrap();
        let held_slots: Vec<File> = (0..slots)
            .map(|slot| {
                let f = open_lock(&root.join(format!(".make-{slot}"))).unwrap();
                lock(&f, libc::LOCK_EX).unwrap();
                f
            })
            .collect();

        // Optional non-blocking acquire for a new key must skip without pruning `existing`.
        let skipped = Lease::try_in_project_nonblocking(root, "optional-new", single_keep).unwrap();
        assert!(skipped.is_none(), "busy maker slots must skip nonblocking acquire");
        assert!(
            SnapshotFiles::complete(&root.join("existing"), "existing").unwrap(),
            "skipped nonblocking acquire must not evict existing valid snapshot"
        );
        assert!(!root.join("optional-new").exists());
        assert!(!root.join("optional-new.tmp").exists());

        // Releasing slots allows non-blocking acquire + publication to proceed while holding the exclusive
        // lease continuously until preparation finishes (blocking concurrent shared probes in between).
        for slot in &held_slots { slot.unlock().unwrap(); }
        drop(held_slots);
        // The locks the skipped acquire took and dropped, which a copy of their descriptors may still hold.
        for name in [".lock", "optional-new.build", "optional-new.lease"] { wait_free(&root.join(name)); }
        let mut acquired = Lease::try_in_project_nonblocking(root, "optional-new", single_keep)
            .unwrap()
            .expect("free maker slot must allow nonblocking acquire");
        let probe = File::open(root.join("optional-new.lease")).unwrap();
        assert_eq!(
            lock(&probe, libc::LOCK_SH | libc::LOCK_NB).unwrap_err().kind(),
            io::ErrorKind::WouldBlock,
            "exclusive lease must stay held between nonblocking acquisition and preparation"
        );
        assert!(acquired.try_prepare_snapshot_nonblocking(|dir| {
            fs::write(dir.join("kernel.image"), b"new-img")?;
            Ok(())
        }).unwrap());
        acquired.try_published().unwrap();
        assert!(
            lock(&probe, libc::LOCK_SH | libc::LOCK_NB).is_ok(),
            "lease must downgrade to shared after preparation and publication"
        );
        assert!(SnapshotFiles::complete(&root.join("optional-new"), "optional-new").unwrap());
    }

    #[test]
    fn exited_process_does_not_hold_open_files() {
        use std::process::{Command, Stdio};
        let mut child = Command::new("cat").stdin(Stdio::piped()).stdout(Stdio::null()).spawn().unwrap();
        let fds = fs::read_dir(format!("/proc/{}/fd", child.id())).unwrap();
        drop(child.stdin.take());
        assert!(child.wait().unwrap().success());
        assert!(!open_files_below(fds, Path::new("/")).unwrap());
    }

    #[test]
    fn exclusive_locks_unlock_on_owner_drop_while_shared_reader_leases_stay_held() {
        let project = Project::new();
        let root = &project.0;

        // 1. ExclusiveLock: dropping in the owning process unlocks even when a dup/forked fd stays open.
        let lock_file = root.join("ex.lock");
        let f = open_lock(&lock_file).unwrap();
        lock(&f, libc::LOCK_EX | libc::LOCK_NB).unwrap();
        let ex = ExclusiveLock::from_locked(f);
        let dup_fd = ex.file().try_clone().unwrap();
        let probe = open_lock(&lock_file).unwrap();
        assert_eq!(lock(&probe, libc::LOCK_EX | libc::LOCK_NB).unwrap_err().kind(), io::ErrorKind::WouldBlock);
        drop(ex);
        assert!(
            lock(&probe, libc::LOCK_EX | libc::LOCK_NB).is_ok(),
            "owner drop must unlock shared open file description even while dup/forked fd stays open"
        );
        let _ = probe.unlock();
        drop(dup_fd);

        // 2. ExclusiveLock dropped in a non-owning child pid must NOT unlock the parent's lock.
        let f2 = open_lock(&lock_file).unwrap();
        lock(&f2, libc::LOCK_EX | libc::LOCK_NB).unwrap();
        let dup_parent = f2.try_clone().unwrap();
        let child_copy = ExclusiveLock { file: Some(f2), owner: 0 };
        drop(child_copy);
        assert_eq!(
            lock(&probe, libc::LOCK_EX | libc::LOCK_NB).unwrap_err().kind(),
            io::ErrorKind::WouldBlock,
            "non-owner drop must not unlock parent's exclusive lock"
        );
        // Explicitly unlock the raw test duplicate before dropping so a concurrent test fork cannot hold it.
        let _ = dup_parent.unlock();
        drop(dup_parent);
        assert!(lock(&probe, libc::LOCK_EX | libc::LOCK_NB).is_ok());
        let _ = probe.unlock();

        // 3. Dropping an unpublished nonblocking Lease unlocks writer, maker_slot, and exclusive KEY.lease
        // even when dup/forked copies of all three fds remain open.
        let lease = Lease::try_in_project_nonblocking(root, "aborted-key", USER)
            .unwrap()
            .expect("nonblocking acquire on empty root");
        let dup_writer = lease.writer.as_ref().unwrap().file().try_clone().unwrap();
        let dup_slot = lease.maker_slot.as_ref().unwrap().file().try_clone().unwrap();
        let dup_entry = lease.file.as_ref().unwrap().try_clone().unwrap();
        let writer_probe = open_lock(&root.join("aborted-key.build")).unwrap();
        let slot_probe = open_lock(&root.join(".make-0")).unwrap();
        let entry_probe = open_lock(&root.join("aborted-key.lease")).unwrap();
        assert_eq!(lock(&writer_probe, libc::LOCK_EX | libc::LOCK_NB).unwrap_err().kind(), io::ErrorKind::WouldBlock);
        assert_eq!(lock(&slot_probe, libc::LOCK_EX | libc::LOCK_NB).unwrap_err().kind(), io::ErrorKind::WouldBlock);
        assert_eq!(lock(&entry_probe, libc::LOCK_SH | libc::LOCK_NB).unwrap_err().kind(), io::ErrorKind::WouldBlock);
        drop(lease);
        assert!(lock(&writer_probe, libc::LOCK_EX | libc::LOCK_NB).is_ok(), "aborted Lease must unlock KEY.build");
        assert!(lock(&slot_probe, libc::LOCK_EX | libc::LOCK_NB).is_ok(), "aborted Lease must unlock .make-0");
        assert!(lock(&entry_probe, libc::LOCK_EX | libc::LOCK_NB).is_ok(), "aborted Lease must unlock exclusive KEY.lease");
        let _ = writer_probe.unlock();
        let _ = slot_probe.unlock();
        let _ = entry_probe.unlock();
        drop((dup_writer, dup_slot, dup_entry));

        // 4. Shared reader Lease (`LOCK_SH`): dropping parent Lease must NOT unlock while a forked/dup copy stays open.
        let mut pub_lease = Lease::in_project(root, "shared-key", USER);
        pub_lease.prepare_snapshot(|dir| { fs::write(dir.join("data"), b"ok").unwrap(); }).unwrap();
        pub_lease.published();
        let dup_shared = pub_lease.file.as_ref().unwrap().try_clone().unwrap();
        drop(pub_lease);
        let shared_probe = open_lock(&root.join("shared-key.lease")).unwrap();
        assert_eq!(
            lock(&shared_probe, libc::LOCK_EX | libc::LOCK_NB).unwrap_err().kind(),
            io::ErrorKind::WouldBlock,
            "shared reader lease must remain locked while forked/dup copy stays open"
        );
        let _ = dup_shared.unlock();
        drop(dup_shared);
        assert!(lock(&shared_probe, libc::LOCK_EX | libc::LOCK_NB).is_ok());
        let _ = shared_probe.unlock();
    }

    /// Opens `path` in a dedicated post-`exec` child so the test runner itself never holds the descriptor
    /// (preventing concurrent tests' `fork()` calls from inheriting it until `exec` and flaking post-drop checks).
    pub(crate) struct ChildFdHolder {
        child: Option<std::process::Child>,
    }

    impl ChildFdHolder {
        pub(crate) fn open(path: &Path) -> Self {
            use std::io::Read as _;
            let mut child = std::process::Command::new("sh")
                .args(["-c", "exec 3>\"$1\" && printf r && { read _ || true; }", "holder"])
                .arg(path)
                .stdin(std::process::Stdio::piped())
                .stdout(std::process::Stdio::piped())
                .spawn()
                .expect("spawn fd holder");
            let mut ready = [0u8; 1];
            child.stdout.as_mut().unwrap().read_exact(&mut ready).expect("fd holder ready");
            assert_eq!(ready, *b"r");
            Self { child: Some(child) }
        }

        pub(crate) fn release(mut self) {
            use std::io::Write as _;
            let mut child = self.child.take().unwrap();
            if let Some(mut stdin) = child.stdin.take() {
                stdin.write_all(b"\n").expect("signal fd holder");
            }
            let status = child.wait().expect("reap fd holder");
            assert!(status.success(), "fd holder exited with {status}");
        }
    }

    impl Drop for ChildFdHolder {
        fn drop(&mut self) {
            use std::io::Write as _;
            if let Some(mut child) = self.child.take() {
                if let Some(mut stdin) = child.stdin.take() {
                    let _ = stdin.write_all(b"\n");
                }
                let _ = child.wait();
            }
        }
    }

    #[test]
    fn ws_kernel_staging_reclaims_abandoned_nested_tmps_and_preserves_active_and_published() {
        let project = Project::new();
        let ws_root = project.0.join("ws-kernels");
        fs::create_dir_all(&ws_root).unwrap();

        // 1. Published workspace kernel snapshot (must survive sweep and prune).
        let mut pub_lease = Lease::in_project(&ws_root, "ws-published-k-1", WS_KERNEL);
        pub_lease.prepare_snapshot(|dir| {
            fs::write(dir.join("kernel.image"), b"published-image").unwrap();
        }).unwrap();
        pub_lease.published();
        let published_img = pub_lease.path.join("kernel.image");
        drop(pub_lease);

        // 2. Active lock-protected WsKernelStaging with an active nested temp file (must survive).
        let active = WsKernelStaging::create_in(&ws_root).unwrap();
        let active_nested = active.dir.join(format!("kernel-1.image.{}.tmp", std::process::id()));
        fs::write(&active_nested, b"active-staging").unwrap();

        // 3. Abandoned lock-protected staging dir from a killed writer (no lock held, nested .tmp inside).
        let staging_root = ws_root.join(".staging");
        let abandoned_dir = staging_root.join("ws-staging-10000001-0-0.d");
        let abandoned_lock = staging_root.join("ws-staging-10000001-0-0.d.lock");
        fs::create_dir_all(&abandoned_dir).unwrap();
        fs::write(abandoned_dir.join("kernel-1.image.10000002.tmp"), b"abandoned-new").unwrap();
        fs::write(&abandoned_lock, b"").unwrap();

        // 4. Abandoned legacy bare nested staging files from an older killed writer (must be reclaimed).
        // PIDs above Linux's PID_MAX_LIMIT (4,194,304) can never collide with a live process.
        let dead_pid_a = 10_000_003u32;
        let dead_pid_b = 10_000_004u32;
        assert!(!pid_alive(dead_pid_a) && !pid_alive(dead_pid_b));
        let legacy_double_tmp = ws_root.join(format!("ws-staging-{dead_pid_a}-1.tmp.{dead_pid_b}.tmp"));
        let legacy_img_tmp = ws_root.join(format!("ws-staging-{dead_pid_a}-2.image.{dead_pid_b}.tmp"));
        let legacy_err = ws_root.join(format!("ws-staging-{dead_pid_a}-3.err"));
        fs::write(&legacy_double_tmp, b"abandoned-legacy-double-tmp").unwrap();
        fs::write(&legacy_img_tmp, b"abandoned-legacy-img-tmp").unwrap();
        fs::write(&legacy_err, b"err").unwrap();

        // 5. Legacy bare staging file belonging to a live process with an open handle (must survive).
        let live_pid = std::process::id();
        let active_legacy = ws_root.join(format!("ws-staging-{live_pid}-4.tmp.{live_pid}.tmp"));
        let active_legacy_fd = File::create(&active_legacy).unwrap();

        // Also test an unlocked legacy file with dead PIDs that is STILL held open by a live process fd.
        let held_legacy = ws_root.join(format!("ws-staging-{dead_pid_a}-5.tmp.{dead_pid_b}.tmp"));
        let held_legacy_holder = ChildFdHolder::open(&held_legacy);

        sweep_ws_kernel_staging_in(&ws_root);

        assert!(!abandoned_dir.exists(), "abandoned .staging dir must be reclaimed");
        assert!(!abandoned_lock.exists(), "abandoned .staging lock must be reclaimed");
        assert!(!legacy_double_tmp.exists(), "abandoned legacy .tmp.<pid>.tmp must be reclaimed");
        assert!(!legacy_img_tmp.exists(), "abandoned legacy .image.<pid>.tmp must be reclaimed");
        assert!(!legacy_err.exists(), "abandoned legacy .err must be reclaimed");
        assert!(active_nested.is_file(), "active WsKernelStaging file must be preserved");
        assert!(active_legacy.is_file(), "live-pid legacy staging file must be preserved");
        assert!(held_legacy.is_file(), "open-fd legacy staging file must be preserved via process_holds");
        assert!(published_img.is_file(), "published kernel image must be preserved");

        // Once the child holding the fd exits and is reaped, a subsequent sweep reclaims the dead-PID file.
        held_legacy_holder.release();
        sweep_ws_kernel_staging_in(&ws_root);
        assert!(!held_legacy.exists(), "released dead-PID legacy staging file must be reclaimed");

        drop(active_legacy_fd);
        let _ = fs::remove_file(&active_legacy);
        let active_dir = active.dir.clone();
        drop(active);
        assert!(!active_dir.exists(), "dropping WsKernelStaging cleans its directory");
    }

    #[test]
    fn process_holds_matches_regular_file_fd() {
        let project = Project::new();
        let file_path = project.0.join("held.tmp");
        let holder = ChildFdHolder::open(&file_path);
        assert_eq!(process_holds(&file_path).unwrap(), true);
        holder.release();
        assert_eq!(process_holds(&file_path).unwrap(), false);
    }

    #[test]
    fn lock_exclusive_path_rejects_symlink_without_spinning() {
        let project = Project::new();
        let target = project.0.join("real.lock");
        fs::write(&target, b"").unwrap();
        let link = project.0.join("sym.lock");
        std::os::unix::fs::symlink(&target, &link).unwrap();
        let err = lock_exclusive_path(&link, true).err().expect("symlink lock path must fail");
        assert_eq!(err.raw_os_error(), Some(libc::ELOOP));
    }
}
