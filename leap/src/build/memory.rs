//! Simultaneous memory of a build and its descendants, in bytes: each process's resident anonymous memory, read at
//! every sample, and from `smaps_rollup` its share of file-backed and shared memory and its private dirty memory, a walk of
//! its page tables that slows the process it reads and costs more the more memory it maps. So a sample walks a process
//! only where the figures need it ([`walks`]): when the tree's memory may be reaching a new peak, and when a module's process has grown since its last walk; and no process's sooner than [`FILE_PSS_INTERVAL`]
//! after its last walk, or [`FILE_PSS_COST`] times as long as that walk took. A
//! forked process is charged in full the anonymous pages it still shares with the process it was forked from, so the
//! tree's total counts a shared page once per process that has it: `memory.json`'s `peakRss`, the processes' resident
//! memory summed, is not the tree's PSS (`bench/memory-census/peak.py`, which walks every process at every sample). The
//! build's memory counting each page once is its cgroup's (`bench/cgroup-anon-peak.py`, validation's `peakCgroup`).
//!
//! A module's memory is its process's private dirty memory (`Private_Dirty`): the anonymous pages it wrote, fresh or
//! copied from the zygote, which neither the pages a lane shares with the zygote and its siblings nor how many of them
//! still share each page changes. (A lane's private clean pages are file pages no sibling has mapped yet, which depend
//! on what the siblings read.) It is the last walk's private dirty memory and the anonymous memory resident since,
//! which is the process's own: so it leaves out the pages the process copied from the zygote since that walk, which
//! replace resident ones. A lane's process starts from none at its fork. A module's boundaries walk no process: a walk
//! of a lane's process takes tens of milliseconds of its time.
use rustc_hash::FxHashMap;
use serde::{Deserialize, Serialize};
use std::collections::BTreeSet;
use std::fs::{self, File};
use std::io::{self, Write};
use std::path::{Path, PathBuf};
use std::process::{Command, ExitStatus};
use std::sync::{Arc, Condvar, Mutex};
use std::time::{Duration, Instant};

pub(super) const SAMPLE_INTERVAL: Duration = Duration::from_millis(250);
/// A module's sampler walks a process again once its anonymous memory has grown by this much since its last walk.
const WALK_GROWTH: u64 = 64 << 20;
/// A tree's sampler walks a process again this long after its last walk: its share of file-backed memory, all a walk
/// adds to the tree's figure, changes slowly.
const TREE_WALK_INTERVAL: Duration = Duration::from_secs(10);
const FILE_PSS_INTERVAL: Duration = Duration::from_secs(2);
/// A walk of `smaps_rollup` takes at most 1/FILE_PSS_COST of the sampler's time per process: an 8 GiB worker's walk
/// takes long enough that a fixed interval would cost a large share of a core, and in a lanes build each lane's process
/// is walked by two samplers (the zygote's and its own), seventeen processes in all, holding each one's memory-map lock
/// while it walks. File-backed memory changes slowly; the anonymous part is read at every sample.
const FILE_PSS_COST: u32 = 400;

/// What a walk of a process's `smaps_rollup` read, in bytes: its file-backed and shared PSS, its private dirty memory
/// and its resident anonymous memory at that walk.
#[derive(Clone, Copy)]
struct Rollup { file_pss: u64, private: u64, anon: u64 }

/// Each process's last `smaps_rollup` walk, when it was read, and how long until it is read again; and the walks so
/// far, with the time they took.
#[derive(Default)]
struct FilePss { last: FxHashMap<u32, (Rollup, Instant, Duration)>, walks: u64, walk_time: Duration }

/// A module's memory: the private dirty memory of the build's process and of its workers.
#[derive(Default, Serialize)]
#[serde(rename_all = "camelCase")]
pub(super) struct Memory {
    pub private: Option<u64>,
    pub workers_private: Option<u64>,
}

impl Memory {
    pub fn total(&self) -> Option<u64> { Some(self.private? + self.workers_private?) }
}

/// The tree's resident memory summed over its processes (see the module's documentation): the build's process's and its
/// workers'.
struct TreeRss { rss: Option<u64>, workers_rss: Option<u64> }

#[derive(Serialize)]
#[serde(rename_all = "camelCase")]
struct Process {
    pid: u32,
    name: String,
    rss: Option<u64>,
    private: Option<u64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    shared_vm_with: Option<u32>,
}


/// What a sample reads of a process without walking its page tables: its resident anonymous and file-backed (with
/// shared) memory, the latter bounding its share of file-backed and shared memory from above.
struct Cheap { row: Process, anon: u64, file_rss: u64 }

/// Process `pid`'s identity and resident memory, or as `Err` the row of one that shares its parent's address space.
fn cheap(pid: u32, parent: Option<u32>) -> io::Result<Result<Cheap, Process>> {
    let path = PathBuf::from(format!("/proc/{pid}"));
    let stat = fs::read_to_string(path.join("stat"))?;
    let (pid_comm, fields) = stat.rsplit_once(") ").expect("proc stat command");
    let mut name = pid_comm.split_once('(').expect("proc stat pid").1.to_owned();
    let flags: u64 = fields.split_whitespace().nth(6).expect("proc stat flags").parse().expect("numeric flags");
    if name == "leap-elab" {
        let args = fs::read(path.join("cmdline"))?;
        if let Some(role @ (b"build-worker" | b"kernel-worker" | b"native-env")) = args.split(|b| *b == 0).nth(1) {
            name = String::from_utf8_lossy(role).into_owned();
        }
    }
    let mut row = Process { pid, name, rss: None, private: None, shared_vm_with: None };
    // A vfork child uses the parent's actual mm until exec. Its smaps_rollup describes the very
    // same mappings, even for PSS. A normal fork has a distinct mm and apportions shared pages.
    const PF_FORKNOEXEC: u64 = 0x40;
    if let Some(parent) = parent && flags & PF_FORKNOEXEC != 0 {
        if leap_sys::process::shares_vm(pid, parent)? {
            row.shared_vm_with = Some(parent);
            row.rss = Some(0);
            row.private = Some(0);
            return Ok(Err(row));
        }
    }
    let status = fs::read_to_string(path.join("status"))?;
    let field = |key| kib(&status, key);
    let (Some(anon), Some(file), Some(shmem)) = (field("RssAnon:"), field("RssFile:"), field("RssShmem:")) else { return Ok(Err(row)) };
    Ok(Ok(Cheap { row, anon, file_rss: file + shmem }))
}

fn kib(text: &str, key: &str) -> Option<u64> {
    text.lines().find_map(|l| l.strip_prefix(key)?.split_whitespace().next()?.parse::<u64>().ok()).map(|kib| kib * 1024)
}

/// Whether the sample walks process `c`'s `smaps_rollup`. A module's sampler (`module`), which needs each process's
/// private memory, walks a process it never walked and one whose anonymous memory has grown by [`WALK_GROWTH`] (or a
/// quarter of its private memory) since its last walk; a tree's sampler, which needs only each process's share of
/// file-backed memory, walks a process every [`TREE_WALK_INTERVAL`], and estimates one it never walked by its resident
/// file-backed memory. Neither walks a process sooner than its interval allows.
fn walks(file_pss: &FilePss, c: &Cheap, module: bool) -> bool {
    match file_pss.last.get(&c.row.pid) {
        None => module,
        Some(&(r, at, interval)) => at.elapsed() >= interval
            && if module { c.anon >= r.anon + WALK_GROWTH.max(r.private / 4) } else { at.elapsed() >= TREE_WALK_INTERVAL },
    }
}

/// Process `c`'s memory, its `smaps_rollup` walked again when `walk`: between walks, its share of file-backed and
/// shared memory is the last walk's, or its resident file-backed memory when it was never walked.
fn process(mut c: Cheap, file_pss: &mut FilePss, walk: bool) -> io::Result<Process> {
    let pid = c.row.pid;
    let rollup = if walk {
        let start = Instant::now();
        match fs::read_to_string(format!("/proc/{pid}/smaps_rollup")) {
            Ok(text) => {
                let field = |key| kib(&text, key);
                let rollup = (|| Some(Rollup {
                    file_pss: field("Pss_File:")? + field("Pss_Shmem:")?,
                    private: field("Private_Dirty:")?,
                    anon: c.anon,
                }))();
                let took = start.elapsed();
                file_pss.walks += 1;
                file_pss.walk_time += took;
                let interval = FILE_PSS_INTERVAL.max(took * FILE_PSS_COST);
                if let Some(rollup) = rollup { file_pss.last.insert(pid, (rollup, start, interval)); }
                rollup
            }
            // Non-dumpable workers (`PR_SET_DUMPABLE=0`, e.g. the kernel process) refuse `smaps_rollup` to
            // same-user readers; fall back to `status`'s `RssAnon`/`RssFile` rather than omitting the process.
            Err(e) if e.kind() == io::ErrorKind::PermissionDenied => {
                c.row.private = Some(c.anon);
                None
            }
            Err(e) => return Err(e),
        }
    } else {
        file_pss.last.get(&pid).map(|&(rollup, _, _)| rollup)
    };
    match rollup {
        Some(r) => {
            c.row.rss = Some(c.anon + r.file_pss);
            // Anonymous memory that became resident since the walk is the process's own.
            c.row.private = Some((r.private + c.anon).saturating_sub(r.anon));
        }
        None => c.row.rss = Some(c.anon + c.file_rss),
    }
    Ok(c.row)
}

fn capture(root: u32, file_pss: &mut FilePss, module: bool) -> (Memory, TreeRss, Vec<Process>) {
    let mut seen = BTreeSet::from([root]);
    let mut todo = vec![(root, None)];
    let mut processes = Vec::new();
    let mut read = Vec::new();
    let failed = |pid, e: io::Error| (!matches!(e.raw_os_error(), Some(libc::ENOENT | libc::ESRCH)))
        .then(|| Process { pid, name: e.to_string(), rss: None, private: None, shared_vm_with: None });
    while let Some((pid, parent)) = todo.pop() {
        if let Ok(tasks) = fs::read_dir(format!("/proc/{pid}/task")) {
            for task in tasks.flatten() {
                if let Ok(ids) = fs::read_to_string(task.path().join("children")) {
                    for child in ids.split_whitespace().filter_map(|p| p.parse::<u32>().ok()) {
                        if seen.insert(child) { todo.push((child, Some(pid))); }
                    }
                }
            }
        }
        match cheap(pid, parent) {
            Ok(Ok(c)) => read.push(c),
            Ok(Err(row)) => processes.push(row),
            Err(e) => processes.extend(failed(pid, e)),
        }
    }
    file_pss.last.retain(|pid, _| seen.contains(pid));
    for c in read {
        let (pid, walk) = (c.row.pid, walks(file_pss, &c, module));
        match process(c, file_pss, walk) {
            Ok(row) => processes.push(row),
            Err(e) => processes.extend(failed(pid, e)),
        }
    }
    let of_root = |f: fn(&Process) -> Option<u64>| processes.iter().find(|p| p.pid == root).and_then(f);
    let of_workers = |f: fn(&Process) -> Option<u64>| processes.iter().filter(|p| p.pid != root).map(f).sum();
    let memory = Memory { private: of_root(|p| p.private), workers_private: of_workers(|p| p.private) };
    let tree = TreeRss { rss: of_root(|p| p.rss), workers_rss: of_workers(|p| p.rss) };
    (memory, tree, processes)
}

#[derive(Default, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
struct Peaks {
    peak_rss: Option<u64>,
    parent_peak_rss: u64,
    workers_peak_rss: u64,
    peak_module: Option<String>,
    peak_sample: u64,
    peak_pid: u32,
    /// The `smaps_rollup` walks the samplers writing this summary made, and the seconds they took.
    #[serde(default)]
    smaps_walks: u64,
    #[serde(default)]
    smaps_walk_seconds: f64,
}

impl Peaks {
    fn observe(&mut self, parent: u64, workers: u64, module: &Option<String>, pid: u32, sample: u64) -> bool {
        let previous = (self.peak_rss, self.parent_peak_rss, self.workers_peak_rss);
        self.parent_peak_rss = self.parent_peak_rss.max(parent);
        self.workers_peak_rss = self.workers_peak_rss.max(workers);
        if self.peak_rss.is_none_or(|peak| parent + workers > peak) {
            self.peak_rss = Some(parent + workers);
            self.peak_module.clone_from(module);
            self.peak_pid = pid;
            self.peak_sample = sample;
        }
        previous != (self.peak_rss, self.parent_peak_rss, self.workers_peak_rss)
    }
}

pub(super) struct Recorder {
    peaks: Peaks,
    module: Option<String>,
    module_peak: Option<u64>,
    path: PathBuf,
    trace: File,
    start: Instant,
    sequence: u64,
    file_pss: FilePss,
}

impl Recorder {
    pub(super) fn new(out: &Path, replay: bool) -> Self {
        let path = out.join("memory.json");
        let peaks = if replay && path.exists() {
            serde_json::from_slice(&fs::read(&path).expect("previous memory peak")).expect("memory summary")
        } else { Peaks::default() };
        let trace = File::options().create(true).write(true).append(replay).truncate(!replay)
            .open(out.join("memory-samples.jsonl")).expect("create memory sample log");
        let recorder = Self { peaks, module: None, module_peak: None, path, trace, start: Instant::now(), sequence: 0, file_pss: FilePss::default() };
        recorder.save(None);
        recorder
    }

    /// A sample of `pid`'s tree.
    pub(super) fn sample(&mut self, pid: u32) -> Memory {
        let walks = (self.file_pss.walks, self.file_pss.walk_time);
        let (memory, tree, processes) = capture(pid, &mut self.file_pss, self.module.is_some());
        self.peaks.smaps_walks += self.file_pss.walks - walks.0;
        self.peaks.smaps_walk_seconds += (self.file_pss.walk_time - walks.1).as_secs_f64();
        self.sequence += 1;
        let sample = self.sequence;
        let rss = tree.rss.zip(tree.workers_rss).map(|(p, w)| p + w);
        let row = serde_json::json!({"sample":sample,"elapsedMillis":self.start.elapsed().as_millis(),"module":self.module,
            "rootPid":pid,"rss":rss,"private":memory.total(),"processes":processes});
        let mut line = row.to_string();
        line.push('\n');
        self.trace.write_all(line.as_bytes()).expect("write memory sample");
        if let Some(private) = memory.total() {
            self.module_peak = Some(self.module_peak.unwrap_or(0).max(private));
        }
        if let (Some(parent), Some(workers)) = (tree.rss, tree.workers_rss)
            && self.peaks.observe(parent, workers, &self.module, pid, sample)
        {
            self.save(None);
        }
        memory
    }

    pub(super) fn save(&self, command: Option<(&[String], ExitStatus)>) {
        let mut data = serde_json::to_value(&self.peaks).expect("memory peaks");
        data["sampleIntervalMillis"] = (SAMPLE_INTERVAL.as_millis() as u64).into();
        // Counts from hardware counters the kernel time-shared undercount; a comparison of builds refuses them.
        data["countersTimeShared"] = crate::instr::multiplexed().into();
        if let Some((args, status)) = command {
            data["command"] = serde_json::json!(args);
            data["exitCode"] = serde_json::json!(code(status));
        }
        let tmp = self.path.with_extension("json.tmp");
        fs::write(&tmp, format!("{data}\n")).expect("write build memory");
        fs::rename(tmp, &self.path).expect("replace build memory");
    }
}

struct Sampling { recorder: Recorder, stopping: bool }

/// Sample the build worker; module boundaries take their own samples under the same lock.
pub(super) struct Tracker {
    state: Arc<(Mutex<Sampling>, Condvar)>,
    thread: Option<std::thread::JoinHandle<()>>,
}

impl Tracker {
    pub fn start(out: &Path, replay: bool) -> Self {
        Self::spawn(Recorder::new(out, replay))
    }

    /// The sampler of a lane's process just forked from the zygote, into the lane's summary: the process's private memory
    /// starts at none, with the anonymous memory resident now, so its module's start needs no walk.
    pub fn start_after_fork(out: &Path) -> Self {
        let mut recorder = Recorder::new(out, true);
        let pid = std::process::id();
        if let Ok(Ok(c)) = cheap(pid, None) {
            let rollup = Rollup { file_pss: c.file_rss, private: 0, anon: c.anon };
            recorder.file_pss.last.insert(pid, (rollup, Instant::now(), FILE_PSS_INTERVAL));
        }
        Self::spawn(recorder)
    }

    fn spawn(mut recorder: Recorder) -> Self {
        recorder.sample(std::process::id());
        let state = Arc::new((Mutex::new(Sampling { recorder, stopping: false }), Condvar::new()));
        let worker = state.clone();
        let thread = std::thread::Builder::new().name("build-memory".into()).spawn(move || {
            let (lock, wake) = &*worker;
            let mut s = lock.lock().expect("memory sampler");
            while !s.stopping {
                s = wake.wait_timeout(s, SAMPLE_INTERVAL).expect("memory sampler wait").0;
                if s.stopping { break; }
                s.recorder.sample(std::process::id());
            }
            s.recorder.save(None);
        }).expect("start memory sampler");
        Self { state, thread: Some(thread) }
    }

    /// The module's memory as it begins: a module's sample, which walks only a process never walked or grown since its
    /// last walk; otherwise the last walk's (or a lane's fork) and the anonymous memory resident since.
    pub fn begin_module(&self, module: &str) -> Memory {
        let mut s = self.state.0.lock().expect("memory sampler");
        s.recorder.module = Some(module.into());
        s.recorder.module_peak = None;
        s.recorder.sample(std::process::id())
    }

    /// The module's memory as it ends, a module's sample as at its beginning, and its peak.
    pub fn end_module(&self) -> (Memory, Option<u64>) {
        let mut s = self.state.0.lock().expect("memory sampler");
        let memory = s.recorder.sample(std::process::id());
        (memory, s.recorder.module_peak)
    }
}

impl Drop for Tracker {
    fn drop(&mut self) {
        self.state.0.lock().expect("memory sampler").stopping = true;
        self.state.1.notify_one();
        self.thread.take().expect("sampler thread").join().expect("finish memory sampler");
    }
}

fn code(status: ExitStatus) -> i32 {
    use std::os::unix::process::ExitStatusExt;
    status.code().unwrap_or_else(|| 128 + status.signal().expect("command exit status"))
}

/// Sample the process tree of a stock build with the same accounting as the file board.
pub(crate) fn measure_command(out: &Path, args: &[String]) -> io::Result<i32> {
    fs::create_dir_all(out)?;
    let mut recorder = Recorder::new(out, false);
    let mut child = Command::new(&args[0]).args(&args[1..]).spawn()?;
    loop {
        recorder.sample(child.id());
        if let Some(status) = child.try_wait()? {
            recorder.save(Some((args, status)));
            return Ok(code(status));
        }
        std::thread::sleep(SAMPLE_INTERVAL);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Process `pid`'s row, its `smaps_rollup` walked when `walk`.
    fn read(pid: u32, parent: Option<u32>, file_pss: &mut FilePss, walk: bool) -> io::Result<Process> {
        match cheap(pid, parent)? {
            Ok(c) => process(c, file_pss, walk),
            Err(row) => Ok(row),
        }
    }

    /// Between boundaries a module's sampler walks a process it never walked or one that grew; a tree's sampler walks
    /// one it walked long enough ago; neither sooner than the process's interval.
    #[test]
    fn periodic_samples_walk_a_module_after_growth_and_a_tree_now_and_then() {
        let c = |anon: u64| Cheap { row: Process { pid: 7, name: String::new(), rss: None, private: None, shared_vm_with: None }, anon, file_rss: 0 };
        let (module, tree) = (true, false);
        let mut file_pss = FilePss::default();
        assert!(walks(&file_pss, &c(0), module));
        assert!(!walks(&file_pss, &c(0), tree));
        let rollup = Rollup { file_pss: 0, private: 400 << 20, anon: 1 << 30 };
        let at = |ago: Duration| (rollup, Instant::now() - ago, FILE_PSS_INTERVAL);
        file_pss.last.insert(7, at(FILE_PSS_INTERVAL * 2));
        assert!(!walks(&file_pss, &c(1 << 30), module));
        // Growth below a quarter of the private memory (100 MiB) does not count; above it does.
        assert!(!walks(&file_pss, &c((1 << 30) + (90 << 20)), module));
        assert!(walks(&file_pss, &c((1 << 30) + (110 << 20)), module));
        assert!(!walks(&file_pss, &c(1 << 30), tree));
        file_pss.last.insert(7, at(TREE_WALK_INTERVAL * 2));
        assert!(walks(&file_pss, &c(1 << 30), tree));
        file_pss.last.insert(7, at(Duration::ZERO));
        assert!(!walks(&file_pss, &c(2 << 30), module));
    }

    #[test]
    fn simultaneous_peak_is_attributed_to_the_sample_that_reached_it() {
        let mut peaks = Peaks::default();
        assert!(peaks.observe(100, 20, &Some("first".into()), 101, 7));
        assert!(peaks.observe(50, 60, &Some("second".into()), 101, 8));
        assert!(!peaks.observe(50, 60, &None, 102, 1));
        assert_eq!((peaks.peak_rss, peaks.parent_peak_rss, peaks.workers_peak_rss), (Some(120), 100, 60));
        assert_eq!((peaks.peak_module.as_deref(), peaks.peak_pid, peaks.peak_sample), (Some("first"), 101, 7));
    }

    /// Serialize `clone()` tests so `CLONE_VM` never runs concurrently with a private-VM `clone()` child.
    static CLONE_TEST_LOCK: Mutex<()> = Mutex::new(());

    const CHILD_TIMEOUT: Duration = Duration::from_secs(30);

    fn read_ack_or_fail(rx: &mut std::io::PipeReader, child: &mut leap_sys::process::ClonedChild, timeout: Duration) {
        use std::io::Read;
        use std::os::fd::AsRawFd;
        let deadline = Instant::now() + timeout;
        loop {
            match leap_sys::process::poll_read(rx.as_raw_fd(), 50) {
                Ok(true) => {
                    let mut byte = [0u8; 1];
                    let n = loop {
                        match rx.read(&mut byte) {
                            Ok(n) => break n,
                            Err(e) if e.kind() == io::ErrorKind::Interrupted => continue,
                            Err(e) => panic!("read child ack: {e}"),
                        }
                    };
                    assert_eq!(n, 1, "child closed ack pipe before writing (status: {:?})", child.try_wait());
                    return;
                }
                Ok(false) => {}
                Err(e) if e.kind() == io::ErrorKind::Interrupted => continue,
                Err(e) => panic!("poll child ack pipe: {e}"),
            }
            if let Some(status) = child.try_wait().expect("check child status") {
                panic!("dirty writer child exited before acknowledging memory write (wait status {status:#x})");
            }
            assert!(Instant::now() < deadline, "timed out waiting for dirty writer child ack");
        }
    }

    fn wait_child_or_fail(child: &mut leap_sys::process::ClonedChild, timeout: Duration) {
        let deadline = Instant::now() + timeout;
        loop {
            if let Some(status) = child.try_wait().expect("check child status") {
                assert_eq!(status, 0, "cloned child exited with non-zero wait status {status:#x}");
                return;
            }
            assert!(Instant::now() < deadline, "timed out waiting for cloned child {} to exit", child.pid());
            std::thread::sleep(Duration::from_millis(5));
        }
    }

    #[test]
    fn a_shared_mm_is_counted_once_and_a_fork_has_its_own_pss() {
        let _guard = CLONE_TEST_LOCK.lock().unwrap_or_else(|e| e.into_inner());
        let parent = std::process::id();
        for shared in [true, false] {
            let (mut child, mut tx) = leap_sys::process::clone_wait_child(shared).unwrap();
            let row = read(child.pid(), Some(parent), &mut FilePss::default(), true);
            let _ = tx.write_all(b"x");
            drop(tx);
            wait_child_or_fail(&mut child, CHILD_TIMEOUT);
            let row = row.unwrap();
            assert_eq!(row.shared_vm_with, shared.then_some(parent));
            assert_eq!(row.rss.unwrap() == 0, shared);
            assert_eq!(row.private.unwrap() == 0, shared);
        }
    }

    const WRITTEN: usize = 64 << 20;

    #[test]
    fn private_dirty_memory_grows_by_what_the_process_writes() {
        let _guard = CLONE_TEST_LOCK.lock().unwrap_or_else(|e| e.into_inner());
        let (mut child, mut req_tx, mut written_rx) = leap_sys::process::clone_dirty_writer_child(WRITTEN).unwrap();
        let mut file_pss = FilePss::default();
        let pid = child.pid();
        let mut private = |walk| read(pid, None, &mut file_pss, walk).unwrap().private.unwrap();
        let before = private(true);
        req_tx.write_all(b"x").unwrap();
        read_ack_or_fail(&mut written_rx, &mut child, CHILD_TIMEOUT);
        // Between walks, the anonymous memory resident since the last one counts as private dirty memory.
        let between = private(false);
        let after = private(true);
        let _ = req_tx.write_all(b"x");
        drop((req_tx, written_rx));
        wait_child_or_fail(&mut child, CHILD_TIMEOUT);
        let grown = WRITTEN as u64 * 9 / 10;
        assert!(between >= before + grown, "{before} {between}");
        assert!(after >= before + grown, "{before} {after}");
    }
}

/// Back each 2 MiB range of this process's heap (mimalloc's arenas, `[anon:mimalloc]`) that is nearly all resident with a
/// huge page, before it forks.
pub(crate) fn collapse_heap() {
    leap_sys::mmap::collapse_heap();
}
