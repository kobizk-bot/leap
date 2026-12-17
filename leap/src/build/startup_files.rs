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
//! Alongside the project list, [`record`] maintains a toolchain-scoped list (`startup-files/tc-KEY`, KEY of the
//! executable and toolchain without project inputs) holding only the validated ranges of toolchain/binary files (the
//! executable, libraries beside it such as `native/*.so`, files under `LEAP_TOOLCHAIN`, and system shared libraries).
//! When a fresh project key misses its own list, [`prefetch`] falls back to the validated toolchain list (still
//! recording its own full project list at the end of startup).
//!
//! A build reads its list's ranges at its start, in pieces of up to 8 MiB on parallel threads (all joined before
//! returning, never left running across `fork`), before it maps any of them. When a valid project list is used it is
//! kept as it is. A list it cannot read whole, or with a listed file that is gone, is no longer a regular file, or has
//! another size, device or inode (leap replaces its files by renaming a new one into place), it does not use. Reading
//! only fills the page cache, so a list costs reads and never changes what the build does. A list no build has used
//! for [`KEEP`] is removed.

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

/// A build's start as [`record`] needs it: whether it found a valid project list none of whose files changed.
pub(super) struct Started {
    found: bool,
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

/// Present file ranges `(offset, length)` of process `pid`'s read-only file mappings, read from `/proc/PID/maps` and
/// `/proc/PID/pagemap` (bit 63 = present in this process's page tables).
fn present_mappings(pid: u32, page: u64, out: &mut std::collections::BTreeMap<PathBuf, Vec<(u64, u64)>>) {
    let Ok(maps) = std::fs::read_to_string(format!("/proc/{pid}/maps")) else { return };
    let Ok(pagemap) = std::fs::File::open(format!("/proc/{pid}/pagemap")) else { return };
    let mut buf = Vec::new();
    for line in maps.lines() {
        // `start-end perms offset dev inode path`
        let mut f = line.split_whitespace();
        let (Some(range), Some(perms), Some(offset), Some(_), Some(inode)) = (f.next(), f.next(), f.next(), f.next(), f.next()) else { continue };
        let path: Vec<&str> = f.collect();
        if inode == "0" || path.is_empty() || !perms.starts_with('r') || perms.as_bytes()[1] == b'w' || line.ends_with("(deleted)") { continue; }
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
    // Interleave the files' pieces so that each thread's share spans many offsets.
    out.sort_unstable_by_key(|&(_, at, n)| (at / PIECE, std::cmp::Reverse(n)));
    (out, changed)
}

/// Read `pieces` of `files` into the page cache, on parallel threads (all joined before returning).
/// Opens each file once and reuses a small buffer per worker thread so fragmented lists avoid per-piece open/alloc
/// overhead and fresh-fd kernel readahead amplification.
fn read(files: &[Listed], pieces: &[(usize, u64, u64)]) {
    if pieces.is_empty() {
        return;
    }
    let opened: Vec<Option<std::fs::File>> = files.iter().map(|f| std::fs::File::open(&f.path).ok()).collect();
    let workers = READ_THREADS.min(pieces.len());
    let next = std::sync::atomic::AtomicUsize::new(0);
    let run_worker = || {
        let mut buf = Vec::new();
        loop {
            let idx = next.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
            let Some(&(i, at, n)) = pieces.get(idx) else { break };
            let Some(file) = opened[i].as_ref() else { continue };
            let need = (n as usize).min(READ_BUF);
            if buf.len() < need {
                buf.resize(need, 0);
            }
            let mut pos = at;
            while pos < at + n {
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

/// Try to validate and prefetch a list file; returns `true` iff the file was well-formed, non-empty, and every listed
/// file's `(size, dev, ino)` still matched on disk.
fn try_prefetch_file(list: &Path) -> bool {
    let Ok(text) = std::fs::read_to_string(list) else { return false };
    let (files, whole) = parse(&text);
    let (pieces, changed) = pieces(&files);
    if !whole || changed || files.is_empty() {
        return false;
    }
    let _ = std::fs::File::options().append(true).open(list).and_then(|f| f.set_modified(std::time::SystemTime::now()));
    read(&files, &pieces);
    true
}

/// Atomically write `files` to `path` via a per-PID temporary file and rename.
fn write_list(path: &Path, files: &[Listed]) {
    let tmp = path.with_extension(format!("tmp{}", std::process::id()));
    if std::fs::write(&tmp, to_text(files)).is_ok() {
        let _ = std::fs::rename(&tmp, path);
    }
}

/// At the start of a build of `inputs`: read into the page cache the ranges of its project list, or fall back to the
/// validated toolchain list across fresh project keys (see the module's comment).
pub(super) fn prefetch(inputs: &super::Inputs) -> Started {
    if try_prefetch_file(&list_path(inputs)) {
        SNAPSHOTS.with(|cell| *cell.borrow_mut() = None);
        return Started { found: true };
    }
    let _ = try_prefetch_file(&toolchain_list_path());
    SNAPSHOTS.with(|cell| *cell.borrow_mut() = Some(std::collections::BTreeMap::new()));
    Started { found: false }
}

/// Snapshot this process's currently present read-only file PTEs before a startup `MADV_DONTNEED` sweep unmaps them.
/// Does nothing when this build already started from a valid project list.
pub(crate) fn snapshot_before_release() {
    SNAPSHOTS.with(|cell| {
        let mut slot = cell.borrow_mut();
        let Some(by_path) = slot.as_mut() else { return };
        present_mappings(std::process::id(), page_size(), by_path);
    });
}

/// At the end of the startup of a build of `inputs` that `started`: record its project list (and update the shared
/// toolchain list) if it started without a valid project list (see the module's comment).
pub(super) fn record(inputs: &super::Inputs, started: &Started) {
    let pre = SNAPSHOTS.with(|cell| cell.borrow_mut().take());
    if started.found {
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

        // try_prefetch_file validates strictly and rejects changed files.
        let list_file = dir.join("tc-list");
        write_list(&list_file, &merged);
        assert!(try_prefetch_file(&list_file));
        std::fs::write(&a.path, vec![9u8; 4096]).unwrap();
        assert!(!try_prefetch_file(&list_file));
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
}
