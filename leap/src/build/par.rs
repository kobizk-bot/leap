//! Independent file-system work of a build's command line and its sets, spread over threads: a workspace with Mathlib
//! has thousands of artifacts and sources, each a few system calls apart from the others.

/// How many threads take a share of the items.
const THREADS: usize = 16;

/// Cached `available_parallelism()` capped at [`THREADS`], avoiding repeated Linux cgroup file scans per `par::map` call.
pub(crate) fn threads() -> usize {
    static CACHED: std::sync::OnceLock<usize> = std::sync::OnceLock::new();
    *CACHED.get_or_init(|| {
        std::thread::available_parallelism()
            .map_or(THREADS, std::num::NonZeroUsize::get)
            .min(THREADS)
    })
}

/// `f` of each of `items`, in order, on up to [`THREADS`] threads, each taking a contiguous share.
pub(crate) fn map<T: Sync, U: Send>(items: &[T], f: impl Fn(&T) -> U + Sync) -> Vec<U> {
    map_with_threads(items, threads(), f)
}

/// Cache checks on local files. Give each worker a batch of paths to amortize
/// starting a thread and its allocator. Small batches stay on the caller.
pub(crate) fn map_paths<T: Sync, U: Send>(items: &[T], f: impl Fn(&T) -> U + Sync) -> Vec<U> {
    const PATHS_PER_THREAD: usize = 16;
    let batches = items.len().div_ceil(PATHS_PER_THREAD);
    if batches <= 1 {
        return items.iter().map(f).collect();
    }
    map_with_threads(items, threads().min(batches), f)
}

/// Like [`map`], capped at `max_threads` worker threads.
pub(crate) fn map_with_threads<T: Sync, U: Send>(items: &[T], max_threads: usize, f: impl Fn(&T) -> U + Sync) -> Vec<U> {
    if items.len() <= 1 || max_threads <= 1 {
        return items.iter().map(f).collect();
    }
    let share = items.len().div_ceil(max_threads).max(1);
    std::thread::scope(|s| {
        let mut chunks = items.chunks(share);
        let first = chunks.next().unwrap_or(&[]);
        let parts: Vec<_> = chunks.map(|part| s.spawn(|| part.iter().map(&f).collect::<Vec<U>>())).collect();
        let mut out: Vec<U> = first.iter().map(&f).collect();
        for part in parts {
            out.extend(part.join().unwrap_or_else(|panic| std::panic::resume_unwind(panic)));
        }
        out
    })
}

/// Whether `f(i)` returns `true` for every `i` in `0..len`, checked in parallel with early exit on `false`
/// or when `abort` is set externally. Sets `abort` to `true` when any item returns `false`.
pub(crate) fn all_indexed_abort(
    len: usize,
    abort: &std::sync::atomic::AtomicBool,
    f: impl Fn(usize) -> bool + Sync,
) -> bool {
    use std::sync::atomic::Ordering;
    if len == 0 {
        return !abort.load(Ordering::Relaxed);
    }
    let cpus = threads();
    if len <= 1 || cpus <= 1 {
        for i in 0..len {
            if abort.load(Ordering::Relaxed) {
                return false;
            }
            if !f(i) {
                abort.store(true, Ordering::Relaxed);
                return false;
            }
        }
        return !abort.load(Ordering::Relaxed);
    }
    let share = len.div_ceil(cpus).max(1);
    std::thread::scope(|s| {
        let mut ranges = (0..len).step_by(share).map(|start| start..(start + share).min(len));
        let first = ranges.next().unwrap_or(0..0);
        let parts: Vec<_> = ranges
            .map(|range| {
                let f = &f;
                s.spawn(move || {
                    for i in range {
                        if abort.load(Ordering::Relaxed) {
                            return;
                        }
                        if !f(i) {
                            abort.store(true, Ordering::Relaxed);
                            return;
                        }
                    }
                })
            })
            .collect();
        for i in first {
            if abort.load(Ordering::Relaxed) {
                break;
            }
            if !f(i) {
                abort.store(true, Ordering::Relaxed);
                break;
            }
        }
        for part in parts {
            part.join().unwrap_or_else(|panic| std::panic::resume_unwind(panic));
        }
    });
    !abort.load(Ordering::Relaxed)
}

/// Whether `f(i)` returns `true` for every `i` in `0..len`, checked in parallel with early exit on `false`.
pub(crate) fn all_indexed(len: usize, f: impl Fn(usize) -> bool + Sync) -> bool {
    let abort = std::sync::atomic::AtomicBool::new(false);
    all_indexed_abort(len, &abort, f)
}

/// Remove the directory `dir` and what it holds, its files' entries removed in parallel ([`map`]): a set's directory
/// holds a link to each of its artifacts.
pub(crate) fn remove_dir_all(dir: &std::path::Path) -> std::io::Result<()> {
    let mut files = Vec::new();
    for e in std::fs::read_dir(dir.join("artifacts")).into_iter().flatten() {
        files.push(e?.path());
    }
    for r in map(&files, |f| std::fs::remove_file(f)) {
        r?;
    }
    std::fs::remove_dir_all(dir)
}

#[cfg(test)]
mod tests {
    #[test]
    fn path_checks_keep_order_and_small_batches_on_the_caller() {
        let caller = std::thread::current().id();
        let workers = super::threads();
        for n in [0usize, 1, 16, 17, 32, 33, 256, 511] {
            let paths: Vec<_> = (0..n).collect();
            let checked = super::map_paths(&paths, |&i| (std::thread::current().id(), i));
            let threads: std::collections::HashSet<_> = checked.iter().map(|&(id, _)| id).collect();
            assert!(threads.len() <= workers.min(n.div_ceil(16)));
            if n > 0 {
                assert!(threads.contains(&caller));
            }
            if n > 16 && workers > 1 {
                assert!(threads.len() >= 2);
            }
            assert!(checked.into_iter().map(|(_, i)| i).eq(paths));
        }
    }

    #[test]
    fn map_keeps_the_order() {
        let items: Vec<u32> = (0..1000).collect();
        assert_eq!(super::map(&items, |x| x * 2), items.iter().map(|x| x * 2).collect::<Vec<_>>());
        assert!(super::map(&[] as &[u32], |x| *x).is_empty());
    }

    #[test]
    fn all_indexed_matches_all_and_respects_abort() {
        assert!(super::all_indexed(0, |_| false));
        assert!(super::all_indexed(1, |i| i == 0));
        assert!(!super::all_indexed(1, |_| false));
        assert!(super::all_indexed(500, |i| i < 500));
        assert!(!super::all_indexed(500, |i| i != 317));

        let pre_aborted = std::sync::atomic::AtomicBool::new(true);
        assert!(!super::all_indexed_abort(0, &pre_aborted, |_| true));
        assert!(!super::all_indexed_abort(64, &pre_aborted, |_| true));

        let abort = std::sync::atomic::AtomicBool::new(false);
        assert!(!super::all_indexed_abort(256, &abort, |i| i != 123));
        assert!(abort.load(std::sync::atomic::Ordering::Relaxed));
    }
}
