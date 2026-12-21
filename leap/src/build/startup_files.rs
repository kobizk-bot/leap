//! What a build's startup reads from disk, learned from a startup's mapped page-table entries and read into the page
//! cache at the start of the next: from a cold page cache the startup otherwise waits on its page faults one page at a
//! time, at a small fraction of the rate concurrent large reads get from the same disk.
//!
//! A build that starts with no valid project list records one at the end of its startup from the pages of the read-only
//! file mappings of its process and of the processes it started (the kernel worker) whose page-table entries are
//! present (`/proc/PID/pagemap` bit 63), by file and range, with each file's size, device and inode, in the leap cache
//! (`startup-files/KEY`, KEY of the executable as it is on disk, the build's inputs and toolchain). Reading PTE
//! presence rather than OS page-cache residency (`mincore`) means only pages the startup itself faulted are recorded,
//! even when the startup ran warm, wrote caches, or shared the machine with background file readers.
//!
//! A release carries a relocatable list of the ranges mapped building its own helper programs. This lets a fresh
//! install read the toolchain in parallel even before any project has learned its working set.
//!
//! Alongside the project list, [`record`] maintains a toolchain-scoped list (`startup-files/tc-KEY`, KEY of the
//! executable and toolchain without project inputs) holding only the validated ranges of toolchain/binary files (the
//! executable, libraries beside it such as `native/*.so`, files under `LEAP_TOOLCHAIN`, and system shared libraries).
//! When a fresh project key misses its own list, [`prefetch`] falls back to the validated toolchain list (still
//! recording its own full project list at the end of startup).
//!
//! A build reads its list's ranges at its start, in pieces of up to 8 MiB on parallel threads (all joined before
//! returning, never left running across `fork`), before it maps any of them. Before launching the parallel readers for
//! a large list, it probes one 4 KiB page from each piece; if every probed page returns within [`WARM_PROBE_LIMIT`]
//! the working set is already resident in the OS page cache and the redundant `read_at` copies are skipped. A single
//! slow probe on a multi-page piece re-checks that piece's tail page, and a slow tail check or second slow probe stops
//! probing and starts the full parallel read. When a valid project list is used it is kept as it is. A list it cannot
//! read whole, or with a listed file that is gone, is no longer a regular file, or has another size, device or inode
//! (leap replaces its files by renaming a new one into place), it does not use. Reading only fills the page cache, so
//! a list costs reads and never changes what the build does. A list no build has used for [`KEEP`] is removed.

#![forbid(unsafe_code)]

use std::os::unix::fs::{FileExt, MetadataExt};
use std::path::{Path, PathBuf};

/// How long a list no build uses is kept.
const KEEP: std::time::Duration = std::time::Duration::from_secs(14 * 24 * 3600);

/// The pieces the list's ranges are read in.
const PIECE: u64 = 8 << 20;

/// Small gaps between recorded ranges merged into one read piece to avoid excessive tiny random reads.
const GAP_COALESCE: u64 = 16 << 10;

/// Per-thread read buffer size during parallel prefetch (kept small so transient heap stays minimal).
const READ_BUF: usize = 256 << 10;

/// Maximum worker threads used by [`read`], all joined inside `std::thread::scope` before returning.
const READ_THREADS: usize = 16;

/// Minimum total prefetch bytes before probing for an already-warm page cache.
const WARM_PROBE_MIN_TOTAL: u64 = 1 << 20;

/// Single-page `read_at` latency bound: warm DRAM page cache reads take ~0.3–5 µs, while cold disk/NVMe
/// reads take ~100–2,000 µs. One probe at or above this limit is re-checked on its piece's tail page, and a
/// slow tail check or second slow probe falls back to full parallel prefetch.
const WARM_PROBE_LIMIT: std::time::Duration = std::time::Duration::from_micros(25);

/// Bit 63 of a Linux `/proc/PID/pagemap` entry: the page is present in this process's page tables.
const PAGEMAP_PRESENT: u64 = 1 << 63;

/// Number of page-table entries read per `read_at` call on `/proc/PID/pagemap` (128 KiB = 64 MiB of VA space).
const PAGEMAP_CHUNK_PAGES: usize = 16_384;

std::thread_local! {
    /// Accumulated pre-release PTE snapshots while recording a startup list (`Some` only when `prefetch` missed the
    /// project list, cleared by [`record`]). Captures pages that startup's own `MADV_DONTNEED` sweeps (`release_ir_pages`,
    /// `release_image_pages`, `release_mapped_pages`) would otherwise unmap from `/proc/self/pagemap` before [`record`].
    static SNAPSHOTS: std::cell::RefCell<Option<std::collections::BTreeMap<PathBuf, Vec<(u64, u64)>>>> =
        const { std::cell::RefCell::new(None) };
}

/// Private output of a helper build run by `bundle-programs`. Only the packager needs to capture
/// the complete build, including the pages used lazily by the elaborator.
pub(crate) const CAPTURE: &str = "LEAP_BUNDLE_STARTUP_CAPTURE";

/// Maximum worker threads used by background [`spawn_read`], leaving at least one core for the main startup thread.
const BG_READ_THREADS: usize = 8;

/// Number of live background startup-prefetch coordinator threads in this process.
/// Checked by every `fork()` site via [`assert_no_background_prefetch`] so no reader thread ever crosses `fork()`.
static ACTIVE_BACKGROUND_PREFETCH: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);

/// Panic if any background startup-prefetch thread is still live when forking `what`.
pub(crate) fn assert_no_background_prefetch(what: &str) {
    let active = ACTIVE_BACKGROUND_PREFETCH.load(std::sync::atomic::Ordering::Acquire);
    assert_eq!(active, 0, "background startup prefetch still active ({active}) when forking {what}");
}

/// An in-flight background prefetch pass. Dropping it (or calling [`Started::finish`]) signals cancellation and
/// joins the coordinator and all its scoped reader threads so no thread can ever remain running across `fork`.
struct BackgroundPrefetch {
    stop: std::sync::Arc<std::sync::atomic::AtomicBool>,
    handle: Option<std::thread::JoinHandle<()>>,
}

impl Drop for BackgroundPrefetch {
    fn drop(&mut self) {
        self.stop.store(true, std::sync::atomic::Ordering::Relaxed);
        if let Some(handle) = self.handle.take() {
            let _ = handle.join();
            ACTIVE_BACKGROUND_PREFETCH.fetch_sub(1, std::sync::atomic::Ordering::Release);
        }
    }
}

enum StartedKind {
    Bundled,
    Learned,
    Miss,
    Capture(PathBuf),
}

/// The working set used at startup. A miss arms page-table recording for the next run.
/// Any background prefetch thread is cancelled and joined by [`Started::finish`] (called by [`record`] before
/// `fork` or module elaboration) and on [`Drop`].
pub(super) struct Started {
    kind: StartedKind,
    bg: Option<BackgroundPrefetch>,
}

impl Started {
    fn new(kind: StartedKind, bg: Option<BackgroundPrefetch>) -> Self {
        Self { kind, bg }
    }

    pub(super) fn is_capture(&self) -> bool {
        matches!(self.kind, StartedKind::Capture(_))
    }

    pub(super) fn is_bundled(&self) -> bool {
        matches!(self.kind, StartedKind::Bundled)
    }

    /// Cancel any still-running background prefetch and join its threads before `fork` or elaboration.
    pub(super) fn finish(&mut self) {
        self.bg.take();
    }
}

/// A listed file: its path, size, device and inode when the list was recorded, and its ranges as `(offset, length)`.
#[derive(Clone, Debug, PartialEq)]
struct Listed {
    path: PathBuf,
    id: [u64; 3],
    ranges: Vec<(u64, u64)>,
}

/// A file's size, device and inode.
fn identity(meta: &std::fs::Metadata) -> [u64; 3] {
    [meta.len(), meta.dev(), meta.ino()]
}

/// The OS page size from `/proc/self/auxv` (`AT_PAGESZ`), defaulting to 4096.
fn page_size() -> u64 {
    const AT_PAGESZ: usize = 6;
    let Ok(auxv) = std::fs::read("/proc/self/auxv") else { return 4096 };
    let w = size_of::<usize>();
    for pair in auxv.chunks_exact(2 * w) {
        let key = usize::from_ne_bytes(pair[..w].try_into().unwrap());
        let val = usize::from_ne_bytes(pair[w..].try_into().unwrap());
        if key == AT_PAGESZ && val >= 4096 && val.is_power_of_two() {
            return val as u64;
        }
        if key == 0 {
            break;
        }
    }
    4096
}

/// Hasher seeded with this executable as it is on disk and `LEAP_TOOLCHAIN`.
fn exe_toolchain_hasher() -> blake3::Hasher {
    let mut h = blake3::Hasher::new();
    let exe = std::env::current_exe().expect("this executable");
    h.update(exe.as_os_str().as_encoded_bytes());
    if let Ok(meta) = std::fs::metadata(&exe) {
        for x in identity(&meta) {
            h.update(&x.to_le_bytes());
        }
        h.update(&meta.mtime().to_le_bytes());
        h.update(&meta.mtime_nsec().to_le_bytes());
    }
    h.update(&[0]);
    h.update(std::env::var_os("LEAP_TOOLCHAIN").unwrap_or_default().as_encoded_bytes());
    h
}

/// The project list's file for the build of `inputs` by this executable, as it is on disk, over `LEAP_TOOLCHAIN`.
/// For plan builds (`Inputs::Plan`), keys by the content-addressed dependency set (`deps`) rather than the
/// per-invocation `plan-run-*.json` path so every target over the same dependency set shares one startup file list.
fn list_path(inputs: &super::Inputs) -> PathBuf {
    let mut h = exe_toolchain_hasher();
    h.update(&[0]);
    match inputs {
        super::Inputs::Plan { deps, .. } => {
            h.update(b"--plan-deps");
            h.update(&[0]);
            let abs = std::path::absolute(deps).expect("an absolute path");
            h.update(abs.as_os_str().as_encoded_bytes());
            h.update(&[0]);
        }
        super::Inputs::Stock { .. } => {
            for a in inputs.args() {
                h.update(a.as_bytes());
                h.update(&[0]);
            }
        }
    }
    crate::elab::lean_meta::cache_dir().join("startup-files").join(crate::artifact::hex(h.finalize().as_bytes()))
}

/// The toolchain-scoped list's file for this executable and `LEAP_TOOLCHAIN`, reused across fresh project keys.
fn toolchain_list_path() -> PathBuf {
    let h = exe_toolchain_hasher();
    crate::elab::lean_meta::cache_dir()
        .join("startup-files")
        .join(format!("tc-{}", crate::artifact::hex(h.finalize().as_bytes())))
}

/// Whether `path` belongs to the executable, its sibling release files (`native/*.so`), `LEAP_TOOLCHAIN`, or system
/// shared libraries, and is therefore safe to reuse across fresh project keys on the same executable and toolchain.
fn is_toolchain_file(path: &Path, exe: &Path, toolchain: Option<&Path>) -> bool {
    if path == exe {
        return true;
    }
    if exe.parent().is_some_and(|dir| path.starts_with(dir)) {
        return true;
    }
    if toolchain.is_some_and(|tc| !tc.as_os_str().is_empty() && path.starts_with(tc)) {
        return true;
    }
    path.starts_with("/usr/lib") || path.starts_with("/lib")
}

/// Process `pid` and its descendants.
fn tree(pid: u32, out: &mut Vec<u32>) {
    out.push(pid);
    let Ok(tasks) = std::fs::read_dir(format!("/proc/{pid}/task")) else { return };
    for t in tasks.flatten() {
        let Ok(children) = std::fs::read_to_string(t.path().join("children")) else { continue };
        for c in children.split_whitespace().filter_map(|c| c.parse().ok()) {
            tree(c, out);
        }
    }
}

/// Read `buf` completely from `file` at `offset`, returning `false` on EOF or error.
fn read_exact_at(file: &std::fs::File, mut buf: &mut [u8], mut offset: u64) -> bool {
    while !buf.is_empty() {
        match file.read_at(buf, offset) {
            Ok(0) | Err(_) => return false,
            Ok(n) => {
                offset += n as u64;
                buf = &mut buf[n..];
            }
        }
    }
    true
}

/// Present file ranges `(offset, length)` of process `pid`'s readable file mappings, read from `/proc/PID/maps` and
/// `/proc/PID/pagemap` (bit 63 = present in this process's page tables).
fn present_mappings(pid: u32, page: u64, out: &mut std::collections::BTreeMap<PathBuf, Vec<(u64, u64)>>) {
    let Ok(maps) = std::fs::read_to_string(format!("/proc/{pid}/maps")) else { return };
    let Ok(pagemap) = std::fs::File::open(format!("/proc/{pid}/pagemap")) else { return };
    let mut buf = Vec::new();
    // Include writable private mappings during packaging. Lean's compact regions use
    // these for relocation and fault in their contents as the helper elaborates.
    let capture = std::env::var_os(CAPTURE).is_some();
    for line in maps.lines() {
        // `start-end perms offset dev inode path`
        let mut f = line.split_whitespace();
        let (Some(range), Some(perms), Some(offset), Some(_), Some(inode)) = (f.next(), f.next(), f.next(), f.next(), f.next()) else { continue };
        let path: Vec<&str> = f.collect();
        if inode == "0" || path.is_empty() || !perms.starts_with('r') || line.ends_with("(deleted)") { continue; }
        if perms.starts_with("rw") && !(capture && perms.starts_with("rw-p")) { continue; }
        let Some((start, end)) = range.split_once('-') else { continue };
        let (Ok(start), Ok(end), Ok(file_off)) = (u64::from_str_radix(start, 16), u64::from_str_radix(end, 16), u64::from_str_radix(offset, 16)) else { continue };
        if start >= end || start % page != 0 || end % page != 0 || file_off % page != 0 { continue; }
        let total_pages = ((end - start) / page) as usize;
        let runs = out.entry(PathBuf::from(path.join(" "))).or_default();
        let mut done = 0usize;
        while done < total_pages {
            let chunk = PAGEMAP_CHUNK_PAGES.min(total_pages - done);
            let want = chunk * 8;
            if buf.len() < want {
                buf.resize(want, 0);
            }
            let pm_off = (start / page + done as u64) * 8;
            if !read_exact_at(&pagemap, &mut buf[..want], pm_off) {
                break;
            }
            for (j, raw) in buf[..want].chunks_exact(8).enumerate() {
                let entry = u64::from_ne_bytes(raw.try_into().unwrap());
                if entry & PAGEMAP_PRESENT != 0 {
                    let at = file_off + (done + j) as u64 * page;
                    match runs.last_mut() {
                        Some(last) if last.0 + last.1 == at => last.1 += page,
                        _ => runs.push((at, page)),
                    }
                }
            }
            done += chunk;
        }
    }
}

/// `ranges` of a file of `size` bytes, as `(offset, length)`, cut at its end and merged where they overlap or touch,
/// in file order.
fn merge(ranges: &mut [(u64, u64)], size: u64) -> Vec<(u64, u64)> {
    ranges.sort_unstable();
    let mut merged: Vec<(u64, u64)> = Vec::new();
    for &(off, len) in ranges.iter() {
        let end = off.saturating_add(len).min(size);
        if off >= end { continue; }
        match merged.last_mut() {
            Some(last) if off <= last.0 + last.1 => last.1 = last.1.max(end - last.0),
            _ => merged.push((off, end - off)),
        }
    }
    merged
}

/// The list's text for `files`: a line `PATH\tSIZE\tDEVICE\tINODE\tOFFSET\tLENGTH` for each range. A path a line
/// could not hold (a tab or a line break in it) is left out.
fn to_text(files: &[Listed]) -> String {
    let mut text = String::new();
    for f in files {
        let path = f.path.to_string_lossy();
        if path.contains(['\t', '\n']) { continue; }
        let [size, dev, ino] = f.id;
        for (off, len) in &f.ranges {
            text.push_str(&format!("{path}\t{size}\t{dev}\t{ino}\t{off}\t{len}\n"));
        }
    }
    text
}

/// The files of a list's text, their ranges in its order, and whether every line had [`to_text`]'s shape (the others
/// are skipped).
fn parse(text: &str) -> (Vec<Listed>, bool) {
    let mut files: Vec<Listed> = Vec::new();
    let mut whole = true;
    for line in text.lines() {
        let f: Vec<&str> = line.split('\t').collect();
        let [path, rest @ ..] = f.as_slice() else { whole = false; continue };
        let Ok(nums) = rest.iter().map(|x| x.parse::<u64>()).collect::<Result<Vec<_>, _>>() else { whole = false; continue };
        let [size, dev, ino, off, len] = nums[..] else { whole = false; continue };
        let path = Path::new(path);
        match files.last_mut() {
            Some(m) if m.path == path && m.id == [size, dev, ino] => m.ranges.push((off, len)),
            _ => files.push(Listed { path: path.to_path_buf(), id: [size, dev, ino], ranges: vec![(off, len)] }),
        }
    }
    (files, whole)
}

/// Whether the listed file is still the one the list was recorded from: a regular file of its size, device and inode.
fn unchanged(f: &Listed) -> bool {
    std::fs::metadata(&f.path).is_ok_and(|meta| meta.is_file() && identity(&meta) == f.id)
}

/// Merge newly recorded toolchain entries into an existing toolchain list, dropping any stale file whose on-disk
/// identity no longer matches and unioning ranges for matching `(path, id)` files.
fn merge_lists(existing: &[Listed], added: &[Listed]) -> Vec<Listed> {
    let mut by_path: std::collections::BTreeMap<PathBuf, ([u64; 3], Vec<(u64, u64)>)> = std::collections::BTreeMap::new();
    for f in existing {
        if unchanged(f) {
            let entry = by_path.entry(f.path.clone()).or_insert_with(|| (f.id, Vec::new()));
            if entry.0 == f.id {
                entry.1.extend_from_slice(&f.ranges);
            }
        }
    }
    for f in added {
        let entry = by_path.entry(f.path.clone()).or_insert_with(|| (f.id, Vec::new()));
        if entry.0 != f.id {
            entry.0 = f.id;
            entry.1.clear();
        }
        entry.1.extend_from_slice(&f.ranges);
    }
    by_path
        .into_iter()
        .filter_map(|(path, (id, mut ranges))| {
            let ranges = merge(&mut ranges, id[0]);
            (!ranges.is_empty()).then_some(Listed { path, id, ranges })
        })
        .collect()
}

/// The pieces, as `(file, offset, length)`, of the ranges of `files` that are unchanged, each range cut at its file's
/// size and small adjacent gaps coalesced up to [`GAP_COALESCE`]; and whether some file has changed.
fn pieces(files: &[Listed]) -> (Vec<(usize, u64, u64)>, bool) {
    let mut out = Vec::new();
    let mut changed = false;
    for (i, f) in files.iter().enumerate() {
        if !unchanged(f) {
            changed = true;
            continue;
        }
        let mut coalesced: Vec<(u64, u64)> = Vec::new();
        for &(off, len) in &f.ranges {
            let end = off.saturating_add(len).min(f.id[0]);
            if off >= end { continue; }
            match coalesced.last_mut() {
                Some(last) if off >= last.0 && off <= last.0.saturating_add(last.1).saturating_add(GAP_COALESCE) => {
                    last.1 = last.1.max(end - last.0);
                }
                _ => coalesced.push((off, end - off)),
            }
        }
        for (off, len) in coalesced {
            let end = off + len;
            let mut at = off;
            while at < end {
                let n = PIECE.min(end - at);
                out.push((i, at, n));
                at += n;
            }
        }
    }
    (out, changed)
}

/// Read `pieces` of `files` into the page cache, on parallel threads (all joined before returning).
/// Keep adjacent pieces of each file together. Each worker needs only one descriptor even when the list
/// includes a whole toolchain's worth of modules, more files than the process can open at once.
fn read(files: &[Listed], pieces: &[(usize, u64, u64)]) {
    read_with_stop(files, pieces, READ_THREADS, None);
}

fn read_with_stop(
    files: &[Listed],
    pieces: &[(usize, u64, u64)],
    max_workers: usize,
    stop: Option<&std::sync::atomic::AtomicBool>,
) {
    if pieces.is_empty() {
        return;
    }
    let workers = max_workers.max(1).min(pieces.len());
    let next = std::sync::atomic::AtomicUsize::new(0);
    let stopped = || stop.is_some_and(|s| s.load(std::sync::atomic::Ordering::Relaxed));
    let run_worker = || {
        let mut buf = Vec::new();
        let mut current = usize::MAX;
        let mut opened = None;
        loop {
            if stopped() {
                break;
            }
            let idx = next.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
            let Some(&(i, at, n)) = pieces.get(idx) else { break };
            if i != current {
                current = i;
                opened = std::fs::File::open(&files[i].path).ok();
                if let Some(file) = &opened {
                    lean_rt::region::advise_random(file, 0, 0);
                }
            }
            let Some(file) = &opened else { continue };
            let need = (n as usize).min(READ_BUF);
            if buf.len() < need {
                buf.resize(need, 0);
            }
            let mut pos = at;
            while pos < at + n {
                if stopped() {
                    return;
                }
                let want = ((at + n - pos) as usize).min(buf.len());
                match file.read_at(&mut buf[..want], pos) {
                    Ok(0) | Err(_) => break,
                    Ok(k) => pos += k as u64,
                }
            }
        }
    };
    if workers <= 1 {
        run_worker();
    } else {
        std::thread::scope(|s| {
            let handles: Vec<_> = (1..workers).map(|_| s.spawn(run_worker)).collect();
            run_worker();
            for h in handles {
                h.join().unwrap_or_else(|panic| std::panic::resume_unwind(panic));
            }
        });
    }
}

/// Select one `(file_idx, offset, len)` entry for every non-empty piece (each piece is at most
/// [`PIECE`] = 8 MiB), preserving piece order so consecutive pieces of the same file reuse one open fd.
fn warm_probe_targets(pieces: &[(usize, u64, u64)]) -> Vec<(usize, u64, u64)> {
    pieces.iter().copied().filter(|&(_, _, n)| n > 0).collect()
}

/// Probe one 4 KiB page in every piece of `pieces` to detect when the startup working set is already
/// resident in the OS page cache. Fails fast on cold or partly cold runs so parallel `read_at` workers
/// launch without measurable delay; a single slow probe on a multi-page piece re-checks the piece's
/// tail page so an isolated scheduler preemption on a warm cache does not trigger a false cold pass.
fn looks_warm(
    files: &[Listed],
    pieces: &[(usize, u64, u64)],
    stop: Option<&std::sync::atomic::AtomicBool>,
) -> bool {
    let total: u64 = pieces.iter().map(|&(_, _, n)| n).fold(0u64, u64::saturating_add);
    if total < WARM_PROBE_MIN_TOTAL {
        return false;
    }
    let targets = warm_probe_targets(pieces);
    if targets.is_empty() {
        return false;
    }
    let stopped = || stop.is_some_and(|s| s.load(std::sync::atomic::Ordering::Relaxed));
    let mut buf = [0u8; 4096];
    let mut current = usize::MAX;
    let mut opened = None;
    let mut slow = 0usize;
    for (file_idx, offset, len) in targets {
        if stopped() {
            return true;
        }
        if file_idx != current {
            current = file_idx;
            opened = std::fs::File::open(&files[file_idx].path).ok();
            if let Some(file) = &opened {
                lean_rt::region::advise_random(file, 0, 0);
            }
        }
        let Some(file) = &opened else { return false };
        let want = len.min(4096) as usize;
        let t0 = std::time::Instant::now();
        let ok = file.read_at(&mut buf[..want], offset).is_ok_and(|k| k > 0);
        if !ok {
            return false;
        }
        if t0.elapsed() >= WARM_PROBE_LIMIT {
            slow += 1;
            if slow >= 2 {
                return false;
            }
            if len > 4096 {
                let tail_at = offset.saturating_add(len - 4096);
                let t1 = std::time::Instant::now();
                let tail_ok = file.read_at(&mut buf, tail_at).is_ok_and(|k| k > 0);
                if !tail_ok || t1.elapsed() >= WARM_PROBE_LIMIT {
                    return false;
                }
            }
        }
    }
    true
}

/// Spawn a cancellable background prefetch pass so startup CPU work overlaps with page-cache warming on cold
/// runs and warm page-cache runs do not block waiting on synchronous `pread` copies.
fn spawn_read(files: Vec<Listed>, pieces: Vec<(usize, u64, u64)>) -> Option<BackgroundPrefetch> {
    if pieces.is_empty() {
        return None;
    }
    let stop = std::sync::Arc::new(std::sync::atomic::AtomicBool::new(false));
    let stop_bg = std::sync::Arc::clone(&stop);
    let max_workers = std::thread::available_parallelism()
        .map_or(1, |n| n.get())
        .saturating_sub(1)
        .clamp(1, BG_READ_THREADS);
    ACTIVE_BACKGROUND_PREFETCH.fetch_add(1, std::sync::atomic::Ordering::AcqRel);
    let handle = match std::thread::Builder::new()
        .name("startup-prefetch".into())
        .spawn(move || {
            if !looks_warm(&files, &pieces, Some(&stop_bg)) {
                read_with_stop(&files, &pieces, max_workers, Some(&stop_bg));
            }
        })
    {
        Ok(h) => h,
        Err(_) => {
            ACTIVE_BACKGROUND_PREFETCH.fetch_sub(1, std::sync::atomic::Ordering::Release);
            return None;
        }
    };
    Some(BackgroundPrefetch { stop, handle: Some(handle) })
}

/// Try to validate and start a background prefetch for a list file; returns `Some(bg)` iff the file was
/// well-formed, non-empty, and every listed file's `(size, dev, ino)` still matched on disk.
fn try_prefetch_file(list: &Path) -> Option<Option<BackgroundPrefetch>> {
    let text = std::fs::read_to_string(list).ok()?;
    let (files, whole) = parse(&text);
    let (pieces, changed) = pieces(&files);
    if !whole || changed || files.is_empty() {
        return None;
    }
    let _ = std::fs::File::options().append(true).open(list).and_then(|f| f.set_modified(std::time::SystemTime::now()));
    Some(spawn_read(files, pieces))
}

/// Atomically write `files` to `path` via a per-PID temporary file and rename.
fn write_list(path: &Path, files: &[Listed]) {
    let _ = crate::cli::write_atomic(path, to_text(files).as_bytes());
}

/// A release file is identified by its relative name and size. The toolchain hash covers all artifact hashes.
#[derive(serde::Serialize, serde::Deserialize)]
struct Bundled {
    path: PathBuf,
    size: u64,
    ranges: Vec<(u64, u64)>,
}

const BUNDLE: &str = "startup-files.bin";

fn release_path(path: &Path) -> bool {
    path.components().all(|c| matches!(c, std::path::Component::Normal(_)))
        && ["toolchain/artifacts", "bin/native", "programs/snapshots", "programs/startup"]
            .iter().any(|dir| path.starts_with(dir))
}

fn relative_path(path: &Path, root: &Path, base: &Path) -> Option<PathBuf> {
    let rel = match path.strip_prefix(base) {
        Ok(rel) => Path::new("toolchain").join(rel),
        Err(_) => path.strip_prefix(root).ok()?.to_owned(),
    };
    release_path(&rel).then_some(rel)
}

/// A file fault can install neighboring pages that happen to be resident. For a release, use
/// those page tables to identify the compact regions the helpers accessed, then read each such
/// region as a whole. Leave unrelated regions and sparse reads outside them alone.
fn include_compact_regions(file: &mut Listed, directory: &crate::artifact::Directory) {
    use crate::artifact::Section;
    let recorded = file.ranges.len();
    for section in [Section::Entries, Section::Ir, Section::ColdEntries] {
        let Ok((start, len, _)) = directory.place(section) else { continue };
        let start = start as u64;
        let end = start.saturating_add(len as u64);
        if len != 0 && file.ranges[..recorded].iter().any(|&(off, n)| off < end && off + n > start) {
            file.ranges.push((start, len as u64));
        }
    }
    file.ranges = merge(&mut file.ranges, file.id[0]);
}

/// Save the toolchain working set from compiling the release's helper programs.
pub(crate) fn bundle(set: &super::deps::DependencySet, out: &Path, captures: &[PathBuf]) {
    let Some(root) = crate::cli::exe_root() else { return };
    let Ok(base) = set.dir.canonicalize() else { return };
    let artifacts = base.join("artifacts");
    let directories: std::collections::HashMap<_, _> = set.modules.iter()
        .map(|m| (crate::artifact::path(&artifacts, &m.hash), &m.directory)).collect();
    let key = set.key();
    let mut files = Vec::new();
    for path in captures {
        if let Ok(text) = std::fs::read_to_string(path)
            && let (added, true) = parse(&text)
        {
            files = merge_lists(&files, &added);
        }
    }
    let mut bundled = Vec::new();
    for mut f in files {
        let Some(path) = relative_path(&f.path, &root, &base) else { continue };
        if let Some(directory) = directories.get(&f.path) {
            include_compact_regions(&mut f, directory);
        }
        if !path.ends_with("kernel.image") {
            bundled.push(Bundled { path, size: f.id[0], ranges: f.ranges });
        }
    }
    if bundled.is_empty() { return; }
    // The kernel worker discards its image page tables before the recorder can observe them.
    for entry in std::fs::read_dir(out.join("snapshots")).into_iter().flatten().flatten() {
        let image = entry.path().join("kernel.image");
        if let Ok(meta) = image.metadata() {
            let path = Path::new("programs/snapshots").join(entry.file_name()).join("kernel.image");
            bundled.push(Bundled { path, size: meta.len(), ranges: vec![(0, meta.len())] });
        }
    }
    crate::cli::write_output(&out.join(BUNDLE), bincode::serialize(&(key, bundled)).expect("serialize startup ranges"));
}

/// Only read the release's own files. Installations can relocate the toolchain separately from the executable.
fn installed_files(bytes: &[u8], key: &crate::artifact::Hash, root: &Path, base: &Path) -> Option<Vec<Listed>> {
    let (built_for, bundled): (crate::artifact::Hash, Vec<Bundled>) = bincode::deserialize(bytes).ok()?;
    if built_for != *key { return None; }
    super::par::map(&bundled, |f| {
        if !release_path(&f.path) { return None; }
        let path = match f.path.strip_prefix("toolchain") {
            Ok(rel) => base.join(rel),
            Err(_) => root.join(&f.path),
        };
        let meta = std::fs::metadata(&path).ok()?;
        if !meta.is_file() || meta.len() != f.size { return None; }
        Some(Listed { path, id: identity(&meta), ranges: f.ranges.clone() })
    }).into_iter().collect()
}

fn prefetch_bundle(set: &super::deps::DependencySet, key: &crate::artifact::Hash) -> Option<Option<BackgroundPrefetch>> {
    let root = crate::cli::exe_root()?;
    let bytes = std::fs::read(root.join("programs").join(BUNDLE)).ok()?;
    if crate::elab::lean_meta::has_startup_pack(set) { return None; }
    let base = PathBuf::from(std::env::var_os("LEAP_TOOLCHAIN")?);
    let files = installed_files(&bytes, key, &root, &base)?;
    let (pieces, changed) = pieces(&files);
    if pieces.is_empty() || changed { return None; }
    Some(spawn_read(files, pieces))
}

/// Read the release profile for a short build directly over the toolchain. Other builds
/// learn their own working set, including any packs they use in place of the original files.
pub(super) fn prefetch(inputs: &super::Inputs, set: &super::deps::DependencySet, key: &crate::artifact::Hash, modules: usize) -> Started {
    if let Some(path) = std::env::var_os(CAPTURE) {
        SNAPSHOTS.with(|cell| *cell.borrow_mut() = Some(std::collections::BTreeMap::new()));
        return Started::new(StartedKind::Capture(path.into()), None);
    }
    // For longer builds the reduced fork cost amortizes assembling a shared region pack.
    const PACK_MODULES: usize = 64;
    if matches!(inputs, super::Inputs::Plan { .. }) && set.toolchain_len() == set.modules.len()
        && modules < PACK_MODULES
        && let Some(bg) = prefetch_bundle(set, key)
    {
        return Started::new(StartedKind::Bundled, bg);
    }
    if let Some(bg) = try_prefetch_file(&list_path(inputs)) {
        SNAPSHOTS.with(|cell| *cell.borrow_mut() = None);
        return Started::new(StartedKind::Learned, bg);
    }
    let bg = try_prefetch_file(&toolchain_list_path()).flatten();
    SNAPSHOTS.with(|cell| *cell.borrow_mut() = Some(std::collections::BTreeMap::new()));
    Started::new(StartedKind::Miss, bg)
}

/// Snapshot this process's currently present file PTEs before a startup `MADV_DONTNEED` sweep unmaps them.
/// Does nothing when this build already started from a valid project list.
pub(crate) fn snapshot_before_release() {
    SNAPSHOTS.with(|cell| {
        let mut slot = cell.borrow_mut();
        let Some(by_path) = slot.as_mut() else { return };
        present_mappings(std::process::id(), page_size(), by_path);
    });
}

/// At the end of the startup of a build of `inputs` that `started`: stop and join any background prefetch,
/// then record its project list (and update the shared toolchain list) if it started without a valid project list
/// (see the module's comment).
pub(super) fn record(inputs: &super::Inputs, started: &mut Started) {
    started.finish();
    let pre = SNAPSHOTS.with(|cell| cell.borrow_mut().take());
    if matches!(started.kind, StartedKind::Bundled | StartedKind::Learned) {
        return;
    }
    let page = page_size();
    let mut pids = Vec::new();
    tree(std::process::id(), &mut pids);
    let mut by_path = pre.unwrap_or_default();
    for &p in &pids {
        present_mappings(p, page, &mut by_path);
    }
    let mut files = Vec::new();
    for (path, mut ranges) in by_path {
        let Ok(meta) = std::fs::metadata(&path) else { continue };
        if !meta.is_file() { continue; }
        let id = identity(&meta);
        let ranges = merge(&mut ranges, id[0]);
        if !ranges.is_empty() {
            files.push(Listed { path, id, ranges });
        }
    }
    if files.is_empty() {
        return;
    }
    if let StartedKind::Capture(path) = &started.kind {
        write_list(path, &files);
        return;
    }
    let file = list_path(inputs);
    let dir = file.parent().expect("the lists' directory");
    let _ = std::fs::create_dir_all(dir);
    let now = std::time::SystemTime::now();
    for e in std::fs::read_dir(dir).into_iter().flatten().flatten() {
        if e.metadata().and_then(|m| m.modified()).is_ok_and(|t| now.duration_since(t).is_ok_and(|age| age > KEEP)) {
            let _ = std::fs::remove_file(e.path());
        }
    }
    write_list(&file, &files);

    let exe = std::env::current_exe().expect("this executable");
    let tc_env = std::env::var_os("LEAP_TOOLCHAIN").map(PathBuf::from);
    let tc_added: Vec<Listed> = files
        .into_iter()
        .filter(|f| is_toolchain_file(&f.path, &exe, tc_env.as_deref()))
        .collect();
    if !tc_added.is_empty() {
        let tc_path = toolchain_list_path();
        let existing = std::fs::read_to_string(&tc_path)
            .ok()
            .and_then(|t| {
                let (fs, whole) = parse(&t);
                whole.then_some(fs)
            })
            .unwrap_or_default();
        let merged = merge_lists(&existing, &tc_added);
        if !merged.is_empty() && merged != existing {
            write_list(&tc_path, &merged);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A directory of its own for test `name`, empty.
    fn scratch(name: &str) -> PathBuf {
        let dir = std::env::temp_dir().join(format!("leap-startup-files-{name}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        dir
    }

    fn listed(dir: &Path, name: &str, bytes: usize) -> Listed {
        let path = dir.join(name);
        std::fs::write(&path, vec![7u8; bytes]).unwrap();
        Listed { id: identity(&std::fs::metadata(&path).unwrap()), path, ranges: vec![(0, bytes as u64)] }
    }

    #[test]
    fn bundle_covers_only_touched_compact_regions_independently_of_neighboring_pages() {
        use crate::artifact::{self, Artifact, Header, Origin, Section};
        let dir = scratch("bundle-regions").canonicalize().unwrap();
        let base = dir.join("set");
        let store = base.join("artifacts");
        let out = dir.join("programs");
        std::fs::create_dir_all(&out).unwrap();
        let header = Header { module: "A".into(), origin: Origin::Built, base: [0; 32], direct: vec![] };
        let region = vec![0u8; 4 * 4096];
        let hash = artifact::store(&store, &header, &[], &[
            (Section::Entries, &region), (Section::Ir, &region), (Section::Constants, &region),
            (Section::ColdEntries, &region),
        ]).unwrap();
        let path = artifact::path(&store, &hash);
        let (_, directory) = Artifact::header(&path, &hash).unwrap();
        let section = |s| directory.place(s).unwrap().0 as u64;
        let entries = section(Section::Entries);
        let ir = section(Section::Ir);
        let constants = section(Section::Constants);
        let cold = section(Section::ColdEntries);
        assert_eq!(entries + 4 * 4096, ir);
        let set = crate::build::deps::DependencySet {
            dir: base.clone(), modules: vec![crate::build::deps::Module { header, hash, path: path.clone(), directory }],
            layers: None, lossy_modules: vec![], reader_lease: None,
        };
        let capture = dir.join("capture");
        let mut file = Listed { id: identity(&std::fs::metadata(&path).unwrap()), path, ranges: vec![] };
        for (off, size) in [(ir + 4096, 4096), (ir, 4 * 4096)] {
            file.ranges = vec![(off, size), (constants + 4096, 4096), (cold + 4096, 4096)];
            write_list(&capture, std::slice::from_ref(&file));
            bundle(&set, &out, std::slice::from_ref(&capture));
            let bytes = std::fs::read(out.join(BUNDLE)).unwrap();
            file.ranges = vec![(ir, 4 * 4096), (constants + 4096, 4096), (cold, 4 * 4096)];
            assert_eq!(installed_files(&bytes, &set.key(), &dir, &base), Some(vec![file.clone()]));
        }
        std::fs::remove_dir_all(dir).unwrap();
    }

    #[test]
    fn bundle_merges_helpers_and_excludes_build_host_files() {
        let dir = scratch("helper-ranges").canonicalize().unwrap();
        let base = dir.join("set");
        let out = dir.join("programs");
        std::fs::create_dir_all(base.join("artifacts")).unwrap();
        std::fs::create_dir_all(out.join("snapshots/hash")).unwrap();
        let mut a = listed(&base, "artifacts/a.oleap", 12_288);
        let image = listed(&out, "snapshots/hash/kernel.image", 4096);
        let local = listed(&dir, "local", 4096);
        let paths = [dir.join("first"), dir.join("second")];
        a.ranges = vec![(0, 4096)];
        write_list(&paths[0], &[a.clone(), local]);
        a.ranges = vec![(8192, 4096)];
        write_list(&paths[1], std::slice::from_ref(&a));
        let set = crate::build::deps::DependencySet {
            dir: base.clone(), modules: vec![], layers: None, lossy_modules: vec![], reader_lease: None,
        };
        let key = set.key();
        bundle(&set, &out, &paths);
        let bytes = std::fs::read(out.join(BUNDLE)).unwrap();
        a.ranges = vec![(0, 4096), (8192, 4096)];
        assert_eq!(installed_files(&bytes, &key, &dir, &base), Some(vec![a, image]));
        std::fs::remove_dir_all(dir).unwrap();
    }

    #[test]
    fn bundled_ranges_follow_the_installation_and_require_the_same_toolchain_and_file_sizes() {
        let dir = scratch("bundled");
        let staging = dir.join("staging");
        let build_set = dir.join("build-set");
        let root = dir.join("release");
        let installed = dir.join("installed-set");
        let key = [7u8; 32];
        let mut bundled = Vec::new();
        let mut expected = Vec::new();
        for (src, dst, rel) in [
            (&build_set, &installed, "artifacts/a.oleap"),
            (&staging, &root, "programs/snapshots/image/kernel.image"),
            (&staging, &root, "programs/startup/index"),
            (&staging, &root, "bin/native/lib.so"),
        ] {
            let path = relative_path(&src.join(rel), &staging, &build_set).unwrap();
            std::fs::create_dir_all(dst.join(rel).parent().unwrap()).unwrap();
            let mut file = listed(dst, rel, 12_288);
            file.ranges = vec![(4096, 4096)];
            bundled.push(Bundled { path, size: file.id[0], ranges: file.ranges.clone() });
            expected.push(file);
        }
        assert!(relative_path(&dir.join("project/source"), &staging, &build_set).is_none());
        assert!(relative_path(&staging.join("home/cache"), &staging, &build_set).is_none());
        let bytes = bincode::serialize(&(key, &bundled)).unwrap();
        assert_eq!(installed_files(&bytes, &key, &root, &installed), Some(expected.clone()));
        assert!(installed_files(&bytes, &[0; 32], &root, &installed).is_none());
        assert!(installed_files(&bytes[..bytes.len() - 1], &key, &root, &installed).is_none());
        for path in [installed.join("artifacts/a.oleap"), "toolchain/artifacts/../artifacts/a.oleap".into()] {
            bundled[0].path = path;
            let bad = bincode::serialize(&(key, &bundled)).unwrap();
            assert!(installed_files(&bad, &key, &root, &installed).is_none());
        }
        std::fs::write(&expected[0].path, [1u8]).unwrap();
        assert!(installed_files(&bytes, &key, &root, &installed).is_none());
        std::fs::remove_dir_all(dir).unwrap();
    }

    #[test]
    fn merge_cuts_at_the_end_and_joins_overlapping_and_touching_ranges() {
        let mut ranges = vec![(8192, 4096), (0, 4096), (4096, 2048), (20000, 100), (30000, 4096), (40000, 10), (u64::MAX - 1, 9)];
        assert_eq!(merge(&mut ranges, 32000), vec![(0, 6144), (8192, 4096), (20000, 100), (30000, 2000)]);
    }

    #[test]
    fn a_list_reads_back_as_written_and_malformed_lines_are_skipped() {
        let files = vec![
            Listed { path: "/a/b".into(), id: [100, 1, 2], ranges: vec![(0, 50), (60, 40)] },
            Listed { path: "/a/c d".into(), id: [9, 1, 3], ranges: vec![(0, 9)] },
            Listed { path: "/a/tab\there".into(), id: [9, 1, 4], ranges: vec![(0, 9)] },
        ];
        let text = format!("{}junk\n/a/e\t1\t2\n/a/f\tx\t1\t1\t0\t1\n", to_text(&files));
        assert_eq!(parse(&text), (files[..2].to_vec(), false));
        assert_eq!(parse(&to_text(&files)), (files[..2].to_vec(), true));
    }

    #[test]
    fn a_changed_missing_or_replaced_file_is_not_read_and_marks_the_list_changed() {
        let dir = scratch("changed");
        let kept = listed(&dir, "kept", 20 << 20);
        let (pieces_of_kept, changed) = pieces(std::slice::from_ref(&kept));
        assert!(!changed);
        assert_eq!(pieces_of_kept.iter().map(|p| p.2).sum::<u64>(), 20 << 20);
        assert!(pieces_of_kept.iter().all(|p| p.2 <= PIECE));
        // The same size, renamed into place: another inode.
        let replaced = listed(&dir, "replaced", 4096);
        let next = dir.join("next");
        std::fs::write(&next, vec![1u8; 4096]).unwrap();
        std::fs::rename(&next, &replaced.path).unwrap();
        let grown = listed(&dir, "grown", 4096);
        std::fs::write(&grown.path, vec![1u8; 8192]).unwrap();
        let gone = listed(&dir, "gone", 4096);
        std::fs::remove_file(&gone.path).unwrap();
        let not_a_file = Listed { path: dir.clone(), id: kept.id, ranges: vec![(0, 4096)] };
        for f in [replaced, grown, gone, not_a_file] {
            let (p, changed) = pieces(&[f]);
            assert!(changed && p.is_empty());
        }
        std::fs::remove_dir_all(&dir).unwrap();
    }

    #[test]
    fn ranges_past_a_files_end_are_cut_and_reading_them_returns() {
        let dir = scratch("cut");
        let mut f = listed(&dir, "f", 10_000);
        f.ranges = vec![(8192, 1 << 30), (u64::MAX - 10, 100), (20_000, 5)];
        let files = [f];
        let (p, changed) = pieces(&files);
        assert!(!changed);
        assert_eq!(p, vec![(0, 8192, 10_000 - 8192)]);
        read(&files, &p);
        std::fs::remove_dir_all(&dir).unwrap();
    }

    #[test]
    fn pagemap_records_only_faulted_pages_even_when_file_is_warm_in_page_cache() {
        let dir = scratch("pagemap");
        let page = page_size() as usize;
        let path = dir.join("warm.bin");
        let bytes = vec![42u8; page * 32];
        std::fs::write(&path, &bytes).unwrap();
        // Keep the untouched page and the touched page in separate mappings of the same warm file with a
        // gap in file offsets so Linux fault-around / large folios on one mapping cannot populate the other.
        let file = std::fs::File::open(&path).unwrap();
        let (untouched, 0) = crate::artifact::map_immutable_range(&file, 0, page).unwrap() else { panic!("aligned") };
        let (touched, 0) = crate::artifact::map_immutable_range(&file, page * 20, page).unwrap() else { panic!("aligned") };
        let mut before = std::collections::BTreeMap::new();
        present_mappings(std::process::id(), page as u64, &mut before);
        assert!(before.get(&path).is_none_or(Vec::is_empty), "untouched warm mappings should have no present PTEs");
        // Touch page 20 and verify it is recorded while page 0 in the separate untouched mapping remains absent.
        let val = std::hint::black_box(touched[0]);
        assert_eq!(val, 42);
        let mut after = std::collections::BTreeMap::new();
        present_mappings(std::process::id(), page as u64, &mut after);
        let ranges = merge(after.get_mut(&path).expect("touched mapping present"), bytes.len() as u64);
        assert!(ranges.iter().any(|&(off, len)| off <= (page * 20) as u64 && off + len >= (page * 21) as u64));
        assert!(ranges.iter().all(|&(off, _)| off > 0), "untouched page 0 should not be recorded");
        drop((untouched, touched));
        std::fs::remove_dir_all(&dir).unwrap();
    }

    #[test]
    fn toolchain_filter_and_union_preserve_valid_ranges_and_drop_stale_entries() {
        let dir = scratch("tc-union");
        let exe = dir.join("bin/leap-elab");
        let native = dir.join("bin/native/lib.so");
        let tc = dir.join("toolchain");
        let tc_file = tc.join("set.bin");
        let proj = dir.join("project/pack.pack");
        std::fs::create_dir_all(native.parent().unwrap()).unwrap();
        std::fs::create_dir_all(&tc).unwrap();
        std::fs::create_dir_all(proj.parent().unwrap()).unwrap();
        assert!(is_toolchain_file(&exe, &exe, Some(&tc)));
        assert!(is_toolchain_file(&native, &exe, Some(&tc)));
        assert!(is_toolchain_file(&tc_file, &exe, Some(&tc)));
        assert!(is_toolchain_file(Path::new("/usr/lib/x86_64-linux-gnu/libc.so.6"), &exe, Some(&tc)));
        assert!(!is_toolchain_file(&proj, &exe, Some(&tc)));

        // Unioning a smaller resolver list into a larger workspace list keeps the union; stale files drop.
        let a = listed(&dir, "a.so", 65536);
        let mut ws_a = a.clone();
        ws_a.ranges = vec![(0, 8192), (32768, 8192)];
        let mut res_a = a.clone();
        res_a.ranges = vec![(4096, 8192)];
        let stale = listed(&dir, "stale.so", 4096);
        std::fs::remove_file(&stale.path).unwrap();
        let merged = merge_lists(&[ws_a, stale], &[res_a]);
        assert_eq!(merged.len(), 1);
        assert_eq!(merged[0].path, a.path);
        assert_eq!(merged[0].ranges, vec![(0, 12288), (32768, 8192)]);

        // try_prefetch_file validates strictly and rejects changed files; dropping the returned handle joins cleanly.
        let list_file = dir.join("tc-list");
        write_list(&list_file, &merged);
        let bg = try_prefetch_file(&list_file);
        assert!(bg.is_some());
        drop(bg);
        std::fs::write(&a.path, vec![9u8; 4096]).unwrap();
        assert!(try_prefetch_file(&list_file).is_none());
        std::fs::remove_dir_all(&dir).unwrap();
    }

    #[test]
    fn snapshot_before_release_preserves_unmapped_ranges_and_pieces_coalesce_small_gaps() {
        let dir = scratch("snap-coalesce");
        let page = page_size() as usize;
        let path = dir.join("snap.bin");
        let bytes = vec![11u8; page * 40];
        std::fs::write(&path, &bytes).unwrap();
        let file = std::fs::File::open(&path).unwrap();
        let (map, 0) = crate::artifact::map_immutable_range(&file, 0, bytes.len()).unwrap() else { panic!("aligned") };
        assert_eq!(std::hint::black_box(map[page * 10]), 11);
        // Arm snapshot recording, snapshot before dropping the mapping, then drop the mapping.
        SNAPSHOTS.with(|cell| *cell.borrow_mut() = Some(std::collections::BTreeMap::new()));
        snapshot_before_release();
        drop(map);
        let snap = SNAPSHOTS.with(|cell| cell.borrow_mut().take()).unwrap();
        let ranges = merge(&mut snap.get(&path).cloned().unwrap_or_default(), bytes.len() as u64);
        assert!(ranges.iter().any(|&(off, len)| off <= (page * 10) as u64 && off + len >= (page * 11) as u64));

        // Adjacent ranges separated by <= GAP_COALESCE merge into one read piece; larger gaps stay split.
        let mut f = listed(&dir, "gap.bin", 128 * 1024);
        f.ranges = vec![(0, 4096), (12_288, 4096), (65_536, 4096)];
        let (p, changed) = pieces(&[f]);
        assert!(!changed);
        assert_eq!(p.len(), 2);
        assert!(p.contains(&(0, 0, 16_384)));
        assert!(p.contains(&(0, 65_536, 4096)));
        std::fs::remove_dir_all(&dir).unwrap();
    }

    #[test]
    fn plan_list_path_ignores_ephemeral_plan_file_and_tracks_deps() {
        let deps_a = PathBuf::from("/tmp/leap-test-deps-a");
        let deps_b = PathBuf::from("/tmp/leap-test-deps-b");
        let in_a1 = super::super::Inputs::Plan { plan: PathBuf::from("/tmp/plan-run-1-0.json"), deps: deps_a.clone() };
        let in_a2 = super::super::Inputs::Plan { plan: PathBuf::from("/tmp/plan-run-2-9.json"), deps: deps_a };
        let in_b = super::super::Inputs::Plan { plan: PathBuf::from("/tmp/plan-run-1-0.json"), deps: deps_b };
        assert_eq!(list_path(&in_a1), list_path(&in_a2));
        assert_ne!(list_path(&in_a1), list_path(&in_b));
    }

    #[test]
    fn warm_probe_targets_covers_every_piece_without_cap() {
        let pieces = vec![
            (0, 0, 1 << 20),
            (0, 1 << 20, 1 << 20),
            (1, 0, 2048),
            (2, 4096, 2 << 20),
            (3, 0, 0),
        ];
        assert_eq!(
            warm_probe_targets(&pieces),
            vec![(0, 0, 1 << 20), (0, 1 << 20, 1 << 20), (1, 0, 2048), (2, 4096, 2 << 20)]
        );

        // Many files and pieces are all covered without any cap, so a cold project snapshot after
        // warm toolchain files is always probed.
        let mut many: Vec<(usize, u64, u64)> = (0..40).map(|i| (i, 0, 2 << 20)).collect();
        many.push((40, 8192, 512));
        let many_targets = warm_probe_targets(&many);
        assert_eq!(many_targets.len(), 41);
        assert_eq!(many_targets[0], (0, 0, 2 << 20));
        assert_eq!(many_targets[40], (40, 8192, 512));
    }
}
