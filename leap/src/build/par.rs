//! Independent file-system work of a build's command line and its sets, spread over threads: a workspace with Mathlib
//! has thousands of artifacts and sources, each a few system calls apart from the others.

/// How many threads take a share of the items.
const THREADS: usize = 16;

fn workers() -> usize {
    std::thread::available_parallelism().map_or(THREADS, std::num::NonZeroUsize::get).min(THREADS)
}

/// `f` of each of `items`, in order, on up to [`THREADS`] threads, each taking a contiguous share.
pub(crate) fn map<T: Sync, U: Send>(items: &[T], f: impl Fn(&T) -> U + Sync) -> Vec<U> {
    map_with_threads(items, workers(), f)
}

/// Cache checks on local files. Give each worker a batch of paths to amortize
/// starting a thread and its allocator. Small batches stay on the caller.
pub(crate) fn map_paths<T: Sync, U: Send>(items: &[T], f: impl Fn(&T) -> U + Sync) -> Vec<U> {
    const PATHS_PER_THREAD: usize = 16;
    let batches = items.len().div_ceil(PATHS_PER_THREAD);
    if batches <= 1 {
        return items.iter().map(f).collect();
    }
    map_with_threads(items, workers().min(batches), f)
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
        let workers = super::workers();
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
}
