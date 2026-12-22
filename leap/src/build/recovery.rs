//! Restart a file build after a module crashes. Replaying in a fresh process reconstructs the
//! kernel, parser and elaborator state before installing the failed module's checked stand-in.
use super::output::{self, Required};
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;
use std::fs;
use std::os::unix::process::ExitStatusExt;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::process::ExitStatus;
use std::time::Duration;
use crate::kernel::worker::{LOST_IDLE, LOST_IN_REQUEST};

const RECOVERY: &str = "LEAP_BUILD_RECOVERY";

/// The environment variables that make a build process a lane of another build (its stripe, the shared checkpoint
/// store, its recovery directory and its kernel worker), which a lane sets for itself and its Lean code reads, and a
/// dependency run sets for its build (the checkpoint store).
pub(crate) const LANE_VARIABLES: [&str; 6] =
    ["LEAP_BUILD_STRIPE", "LEAP_BUILD_CHECKPOINTS", RECOVERY, "LEAP_BUILD_KERNEL", "LEAP_BUILD_MODULE", super::partial::FAILURE_VAR];
type Failures = BTreeMap<String, Failure>;

#[derive(Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub(super) enum Phase {
    Build,
    Restore,
    StandIn,
    /// Converting stock's `.olean` of the module (`driver::from_olean`): a fault there builds the module from source.
    Olean,
}

#[derive(PartialEq, Eq, Serialize, Deserialize)]
struct Position {
    module: String,
    phase: Phase,
}

#[derive(Serialize, Deserialize)]
pub(super) enum Cause {
    Panic(String),
    Signal(i32),
    OutOfMemory,
}

impl Cause {
    pub fn stage(&self) -> &'static str {
        match self { Self::Panic(_) => "panic", Self::Signal(_) => "crash", Self::OutOfMemory => "oom" }
    }

    pub fn reason(&self) -> String {
        match self {
            Self::Panic(message) if message.trim().is_empty() => "build worker panicked without recording a diagnostic".into(),
            Self::Panic(message) => message.clone(),
            Self::Signal(sig) => format!("build worker terminated by {}", leap_sys::process::wait_status(*sig)),
            Self::OutOfMemory => "build worker ran out of memory".into(),
        }
    }
}

/// A module whose build lost its kernel process this often fails: its own Lean code ends that process.
const KERNEL_LOSSES: u32 = 3;

#[derive(Default, Serialize, Deserialize)]
pub(super) struct Failure {
    /// Whether the kernel process ended while a request of the module's build ran ([`LOST_IN_REQUEST`]): it builds
    /// again with a kernel process of its own.
    pub kernel_lost: bool,
    /// How often its build lost its kernel process ([`KERNEL_LOSSES`]).
    pub kernel_losses: u32,
    pub build: Option<Cause>,
    pub restore: Option<Cause>,
    pub stand_in: Option<Cause>,
    pub olean: Option<Cause>,
}

fn remove_if_present(path: &Path) -> std::io::Result<()> {
    match fs::remove_file(path) {
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(()),
        result => result,
    }
}

pub(crate) fn supervise(args: &[String]) -> i32 {
    output::supervise().unwrap_or_else(|e| output::fatal("open abstract Unix socket for build diagnostics", e));
    let status = run_build(args);
    output::finish();
    status
}

fn run_build(args: &[String]) -> i32 {
    let out = Path::new(&super::Inputs::parse(args).1[0]);
    output::create_dir_all(out);
    if std::env::var_os("LEAP_BUILD_STRIPE").is_some() {
        return supervise_worker(args, out);
    }
    // A build of more than one module runs in lanes, however many there are, so that each module's process starts from
    // the dependencies alone, as a `lean` process does: no module sees another's initializers or global state. A
    // dependency run's checkpoint store (`LEAP_BUILD_CHECKPOINTS`) is the lanes' too.
    let (inputs, rest) = super::Inputs::parse(args);
    let targets = super::targets(&rest[1..]);
    let (set, layout, loaded_plan) = if let super::Inputs::Plan { plan, .. } = &inputs {
        let (loaded, run_meta) = super::plan::Plan::load_for_run(plan);
        // A trimmed single-module run plan (`plan.modules.len() <= 1`) can never select more than one module
        // when `LEAP_BUILD_CHECKPOINTS` is unset, so go straight to `supervise_worker` without loading the full
        // dependency set index just to count selected modules.
        if std::env::var_os("LEAP_BUILD_CHECKPOINTS").is_none()
            && loaded.modules.len() <= 1
            && (targets.only.is_empty()
                || targets.only.iter().all(|m| loaded.modules.iter().any(|pm| pm.name == *m)))
        {
            drop((loaded, run_meta));
            return supervise_worker(args, out);
        }
        let set = super::deps::DependencySet::load(inputs.deps());
        let layout = super::layout::Layout::plan(&set, &loaded);
        (set, layout, Some((loaded, run_meta)))
    } else {
        inputs.layout_with_plan()
    };
    let (lanes, modules) = lanes::plan(&layout, &targets);
    if modules > 1 || std::env::var_os("LEAP_BUILD_CHECKPOINTS").is_some() {
        lanes::run(inputs, targets, set, layout, loaded_plan, out, lanes)
    } else {
        drop((set, layout, loaded_plan));
        crate::elab::return_freed_memory();
        supervise_worker(args, out)
    }
}

/// Build in a worker process the supervisor restarts after a crash.
fn supervise_worker(args: &[String], out: &Path) -> i32 {
    let work = out.join(format!(".recovery-{}", std::process::id()));
    fs::create_dir(&work).required("create", || work.clone());
    let work = WorkDir(work.canonicalize().expect("build recovery directory"));
    run(args, out, &work.0).required("recover build in", || work.0.clone())
}

struct WorkDir(PathBuf);

impl Drop for WorkDir {
    fn drop(&mut self) {
        if let Err(err) = fs::remove_dir_all(&self.0) {
            eprintln!("remove build recovery directory {}: {err}", self.0.display());
        }
    }
}

fn parse_oom_kill_counter(text: &str) -> Option<u64> {
    text.lines().find_map(|line| line.strip_prefix("oom_kill ")?.trim().parse().ok())
}

/// Tracks `oom_kill` counter increments in this process's cgroup v2 `memory.events` (falling back to global
/// `/proc/vmstat` only when cgroup v2 `memory.events` is unreadable). The counter is cgroup-scoped evidence of an OOM
/// kill, not kernel proof of a specific victim PID.
///
/// Each newly observed counter increment gets a monotonic sequence number. Recording a snapshot right before a lane
/// forks (`snapshot`) and consuming only the smallest unclaimed sequence number strictly greater than that lane's fork
/// snapshot (`consume_since`) enforces both a one-event-per-kill bound and causality: pre-fork kills of non-lane
/// processes or exiting workers cannot justify attributing a newly forked lane's external `SIGKILL`, while concurrent
/// genuine OOM kills can still be attributed in any reaping order.
struct OomTracker {
    source: PathBuf,
    initial: Option<u64>,
    high_water: Option<u64>,
    unclaimed: std::collections::VecDeque<u64>,
}

impl OomTracker {
    fn new() -> Self {
        let source = super::checkpoint::self_cgroup_v2_dir()
            .map(|dir| dir.join("memory.events"))
            .filter(|p| fs::read_to_string(p).ok().as_deref().and_then(parse_oom_kill_counter).is_some())
            .unwrap_or_else(|| PathBuf::from("/proc/vmstat"));
        Self::from_path(source)
    }

    fn from_path(source: PathBuf) -> Self {
        let initial = fs::read_to_string(&source).ok().as_deref().and_then(parse_oom_kill_counter);
        Self { source, initial, high_water: initial, unclaimed: std::collections::VecDeque::new() }
    }

    fn read_now(&self) -> Option<u64> {
        fs::read_to_string(&self.source).ok().as_deref().and_then(parse_oom_kill_counter)
    }

    fn refresh(&mut self) -> Option<u64> {
        let now = self.read_now()?;
        match self.high_water {
            Some(prev) if now > prev => {
                let start = (prev + 1).max(now.saturating_sub(1023));
                for seq in start..=now {
                    self.unclaimed.push_back(seq);
                }
                self.high_water = Some(now);
            }
            None => {
                self.initial = Some(now);
                self.high_water = Some(now);
            }
            _ => {}
        }
        Some(now)
    }

    /// Snapshot the current counter before forking a lane, keeping prior unclaimed events available for already-running
    /// lanes while ensuring the newly forked lane can only match increments strictly after this snapshot.
    fn snapshot(&mut self) -> Option<u64> {
        self.refresh()
    }

    /// Consume the earliest unclaimed `oom_kill` counter increment strictly after `at_fork` as evidence for a `SIGKILL`
    /// exit. Returns `false` if no eligible counter increment occurred since that fork.
    fn consume_since(&mut self, at_fork: Option<u64>) -> bool {
        let (Some(_), Some(at_fork)) = (self.refresh(), at_fork) else { return false };
        let Some(pos) = self.unclaimed.iter().position(|&seq| seq > at_fork) else { return false };
        self.unclaimed.remove(pos);
        true
    }

    /// Drop unclaimed events at or before `min_active_fork` that no live lane can match; when no lanes are live, clear
    /// all unclaimed events and advance the baseline.
    fn prune_before(&mut self, min_active_fork: Option<u64>) {
        match min_active_fork {
            Some(min_fork) => {
                while self.unclaimed.front().is_some_and(|&seq| seq <= min_fork) {
                    self.unclaimed.pop_front();
                }
            }
            None => self.sync_idle(),
        }
    }

    /// Re-sync the baseline when no lane processes are alive so unrelated kills outside a wave cannot carry over.
    fn sync_idle(&mut self) {
        self.unclaimed.clear();
        if let Some(now) = self.read_now() {
            self.high_water = Some(now);
            self.initial.get_or_insert(now);
        }
    }

    fn kills_since_start(&self) -> Option<u64> {
        self.initial.zip(self.read_now()).map(|(a, b)| b.saturating_sub(a)).filter(|&n| n > 0)
    }
}

fn read_committed_pos(work: &Path) -> Option<(Option<u64>, Option<u64>)> {
    let text = fs::read_to_string(work.join("committed.pos")).ok()?;
    let mut it = text.split_whitespace();
    let s: u64 = it.next()?.parse().ok()?;
    let t: u64 = it.next()?.parse().ok()?;
    Some((Some(s), Some(t)))
}

fn file_len_if_present(path: &Path) -> Option<u64> {
    fs::metadata(path).ok().map(|m| m.len())
}

fn restore_file_len(path: &Path, len: Option<u64>) -> std::io::Result<()> {
    match len {
        Some(n) => match fs::OpenOptions::new().write(true).open(path) {
            Ok(f) => f.set_len(n),
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(()),
            Err(e) => Err(e),
        },
        None => remove_if_present(path),
    }
}

/// Roll back any unpublished artifacts, messages, or appended per-lane status/trace rows written by an aborted lane
/// attempt (including a kill between `status.flush()` and `stripe.publish()`), so a retry leaves no duplicate or
/// partial rows or stale `.messages` files.
fn rollback_lane_attempt(
    lane_dir: &Path,
    top_out: &Path,
    module: &str,
    status_len: Option<u64>,
    trace_len: Option<u64>,
) -> std::io::Result<()> {
    restore_file_len(&lane_dir.join("status.jsonl"), status_len)?;
    restore_file_len(&lane_dir.join("trace.jsonl"), trace_len)?;
    remove_outputs(lane_dir, module)?;
    if top_out != lane_dir {
        remove_if_present(&top_out.join(format!("{module}.messages")))?;
    }
    Ok(())
}

#[derive(Debug, PartialEq, Eq)]
struct WorkerExit {
    code: i32,
    detail: Option<String>,
}

fn compact_cause(detail: &str) -> String {
    let mut lines = detail.lines().map(str::trim).filter(|l| !l.is_empty());
    match (lines.next(), lines.next()) {
        (Some(first), Some(second)) if first.starts_with("panicked at ") => format!("{first}: {second}"),
        (Some(first), _) => first.to_owned(),
        (None, _) => String::new(),
    }
}

fn run_worker_loop(worker: &mut Command, out: &Path, work: &Path, striped: bool) -> std::io::Result<WorkerExit> {
    let mut failures = Failures::new();
    let mut outside_kernel_losses = 0u32;
    let active_file = work.join("active.json");
    let panic_file = work.join("panic.txt");
    let mut oom_tracker = striped.then(OomTracker::new);
    loop {
        remove_if_present(&active_file)?;
        remove_if_present(&panic_file)?;
        remove_if_present(&work.join(super::partial::FAILURE_FILE))?;
        fs::write(work.join("skips.json"), serde_json::to_vec(&failures)?)?;
        let status_len = striped.then(|| file_len_if_present(&out.join("status.jsonl")));
        let trace_len = striped.then(|| file_len_if_present(&out.join("trace.jsonl")));
        let oom_at_spawn = oom_tracker.as_mut().and_then(|t| { t.sync_idle(); t.snapshot() });
        let result = worker.status()?;
        output::check();
        let oom_evidence = result.signal() == Some(libc::SIGKILL)
            && oom_tracker.as_mut().is_some_and(|t| t.consume_since(oom_at_spawn));
        if let Some(exit) = replay_after(
            result, oom_evidence, &panic_file, &active_file, &mut failures, &mut outside_kernel_losses, out,
        )? {
            return Ok(exit);
        }
        if let (Some(status_len), Some(trace_len)) = (status_len, trace_len) {
            restore_file_len(&out.join("status.jsonl"), status_len)?;
            restore_file_len(&out.join("trace.jsonl"), trace_len)?;
        }
    }
}

fn run(args: &[String], out: &Path, work: &Path) -> std::io::Result<i32> {
    let active_file = work.join("active.json");
    let mut worker = Command::new(std::env::current_exe()?);
    worker.arg("build-worker").args(args).env(RECOVERY, work).env(super::partial::FAILURE_VAR, work.join(super::partial::FAILURE_FILE));
    // The worker owns a live kernel process, so it must stop when its supervisor dies.
    leap_sys::process::die_with_parent_cmd(&mut worker);
    let striped = std::env::var_os("LEAP_BUILD_STRIPE").is_some();
    let exit = run_worker_loop(&mut worker, out, work, striped)?;
    if exit.code != 0 && let Some(stripe) = super::checkpoint::Stripe::from_env() {
        let (_, layout) = super::Inputs::parse(args).0.layout();
        let fallback_module = std::env::var("LEAP_BUILD_MODULE").ok().and_then(|s| s.parse().ok());
        abandon_lane(&stripe, &layout.names, &active_file, fallback_module, exit.code, exit.detail.as_deref());
    }
    Ok(exit.code)
}

/// The status row of `module`, which no lane built, for `reason`.
fn unbuilt_row(module: &str, reason: String) -> serde_json::Value {
    serde_json::json!({"module": module, "status": "failed", "stage": "lane", "command": null, "line": null, "kind": null,
        "reason": reason, "onStandIns": false})
}

/// A lane's supervisor, once the lane ended for good with `code` (and optional human-readable `detail`): it abandons
/// its work ([`Stripe::abandon`]), the module it was in (`active_file`'s position, or `fallback_module` if
/// `active_file` was absent) failing with the concrete cause so build output never hides why a lane died.
fn abandon_lane(
    stripe: &super::checkpoint::Stripe,
    names: &[String],
    active_file: &Path,
    fallback_module: Option<usize>,
    code: i32,
    detail: Option<&str>,
) {
    let i = stripe.index();
    let summary = match detail.map(compact_cause).filter(|d| !d.is_empty()) {
        Some(d) => format!("with exit code {code}: {d}"),
        None => format!("with exit code {code}"),
    };
    let position = fs::read(active_file).ok().and_then(|bytes| serde_json::from_slice::<Position>(&bytes).ok());
    let failed = position.and_then(|Position { module, .. }| {
        let k = names.iter().position(|n| *n == module)?;
        Some((k, unbuilt_row(&module, format!("lane {i} ended for good in this module, {summary}"))))
    }).or_else(|| {
        let k = fallback_module?;
        let module = names.get(k)?;
        Some((k, unbuilt_row(module, format!("lane {i} ended for good in this module, {summary}"))))
    });
    eprintln!("lane {i} ended for good {summary}: the other lanes take its modules");
    // A cache failure ends the build without a verdict on the module, which builds again or reports the failure as
    // the build's (`super::partial::EVICT_VAR`): no failed row for it.
    stripe.abandon(if code == super::partial::EXIT { None } else { failed });
}

/// Finalize a lane's terminal nonzero exit on claimed module `module`:
/// - If `module` was already published before the worker died (e.g. died after `stripe.publish()` and before signaling
///   completion), preserve its published outputs, messages, and per-lane status/trace rows while retiring the lane and
///   releasing any other unpublished claims.
/// - If `module` was not yet published, roll back any partial per-lane status/trace rows, outputs, and top-level
///   `.messages` before `abandon_lane` publishes the fallback failed row and releases unpublished claims.
#[allow(clippy::too_many_arguments)]
fn finalize_terminal_lane_exit(
    lanes: &Lanes,
    out: &Path,
    lane: usize,
    module: usize,
    active_file: &Path,
    status_len: Option<u64>,
    trace_len: Option<u64>,
    code: i32,
    detail: Option<&str>,
) -> std::io::Result<()> {
    let stripe = super::checkpoint::Stripe::lane(lanes.checkpoints.clone(), lane, lanes.count);
    let fallback = if stripe.published(module) {
        None
    } else {
        rollback_lane_attempt(&lanes.root.join(lane.to_string()), out, &lanes.names[module], status_len, trace_len)?;
        Some(module)
    };
    abandon_lane(&stripe, &lanes.names, active_file, fallback, code, detail);
    Ok(())
}

/// After a build process ended: its exit code and cause when the build ends with it, or none when the module it
/// faulted in is recorded and the build replays without it. `outside_kernel_losses` bounds replays when the kernel is
/// lost while `active_file` is absent so persistent startup/reconstruction loss exits finitely instead of looping.
#[allow(clippy::too_many_arguments)]
fn replay_after(result: ExitStatus, oom_evidence: bool, panic_file: &Path, active_file: &Path,
    failures: &mut Failures, outside_kernel_losses: &mut u32, out: &Path) -> std::io::Result<Option<WorkerExit>> {
    let code = result.code().unwrap_or_else(|| 128 + result.signal().unwrap_or(0));
    // A cache failure ends the build: no verdict on the module, which neither builds again nor stands in.
    if result.code() == Some(super::partial::EXIT) {
        let message = fs::read_to_string(panic_file.with_file_name(super::partial::FAILURE_FILE)).ok();
        return Ok(Some(WorkerExit { code, detail: Some(message.unwrap_or_else(|| "a cache failure".into())) }));
    }
    // A cancellation or an external kill still terminates the entire build.
    let cause = if oom_evidence { Cause::OutOfMemory } else { match (result.signal(), result.code()) {
        (Some(libc::SIGABRT), _) | (None, Some(101)) if panic_file.exists() => Cause::Panic(fs::read_to_string(panic_file)?),
        (Some(sig @ (libc::SIGSEGV | libc::SIGBUS | libc::SIGABRT | libc::SIGFPE | libc::SIGILL)), _) => Cause::Signal(sig),
        _ => {
            let detail = if !result.success() && code != NEXT_MODULE {
                eprintln!("file build worker terminated: {result}");
                Some(if let Some(sig) = result.signal() {
                    format!("build worker terminated by {}", leap_sys::process::wait_status(sig))
                } else {
                    format!("build worker terminated ({result})")
                })
            } else {
                None
            };
            return Ok(Some(WorkerExit { code, detail }));
        }
    }};
    // The kernel process the lane used ended: the lane runs again, and the module builds again, unless it was the
    // module's request that ended a kernel process of its own.
    let lost = match &cause {
        Cause::Panic(message) if message.contains(LOST_IN_REQUEST) => Some(true),
        Cause::Panic(message) if message.contains(LOST_IDLE) => Some(false),
        _ => None,
    };
    let bytes = match fs::read(active_file) {
        Ok(bytes) => bytes,
        Err(err) if err.kind() == std::io::ErrorKind::NotFound && lost.is_some() => {
            if *outside_kernel_losses < KERNEL_LOSSES {
                *outside_kernel_losses += 1;
                eprintln!(
                    "file build worker lost its kernel outside an active module ({}/{KERNEL_LOSSES}), replaying: {}",
                    *outside_kernel_losses,
                    cause.reason(),
                );
                return Ok(None);
            }
            let detail = format!("lost kernel outside an active module after {KERNEL_LOSSES} retries: {}", cause.reason());
            eprintln!("file build worker {detail}");
            return Ok(Some(WorkerExit { code, detail: Some(detail) }));
        }
        Err(err) if err.kind() == std::io::ErrorKind::NotFound => {
            eprintln!("file build worker crashed outside an active module: {}", cause.reason());
            return Ok(Some(WorkerExit { code, detail: Some(cause.reason()) }));
        }
        Err(err) => return Err(err),
    };
    let Position { module, phase } = serde_json::from_slice(&bytes)?;
    let failure = failures.entry(module.clone()).or_default();
    if let Some(in_request) = lost
        && !(in_request && failure.kernel_lost)
        && failure.kernel_losses < KERNEL_LOSSES
    {
        failure.kernel_losses += 1;
        eprintln!("module {module}: {}, building it again{}", cause.reason(), if in_request { " with a kernel process of its own" } else { "" });
        failure.kernel_lost |= in_request;
        remove_outputs(out, &module)?;
        return Ok(None);
    }
    let (slot, stage) = match phase {
        Phase::Build => (&mut failure.build, "build"),
        Phase::Restore => (&mut failure.restore, "checkpoint restore"),
        Phase::StandIn => (&mut failure.stand_in, "stand-in"),
        Phase::Olean => (&mut failure.olean, "stock .olean conversion"),
    };
    if slot.is_some() {
        let detail = format!("repeated fault during {stage}: {}", cause.reason());
        eprintln!("module {module}: {detail}");
        return Ok(Some(WorkerExit { code, detail: Some(detail) }));
    }
    eprintln!("module {module}: {} during {stage}, replaying file build: {}", cause.stage(), cause.reason());
    *slot = Some(cause);
    remove_outputs(out, &module)?;
    Ok(None)
}

/// A build's lanes: their number, the directory of their outputs, the checkpoints they share, and the build's module
/// names by build index.
pub(super) struct Lanes {
    pub count: usize,
    /// Maximum concurrent source-elaborating lanes (capped below `count` when extra slots exist only for lightweight stock `.olean` conversions).
    pub source_cap: usize,
    pub root: PathBuf,
    pub checkpoints: PathBuf,
    pub names: Vec<String>,
}

/// What the lanes' parent tracks of a lane (see [`fork_lanes`]).
#[derive(Default)]
struct Watch {
    /// The kernel session the zygote's kernel opened for it.
    kernel: Option<crate::kernel::worker::EndpointId>,
}

impl Watch {
    /// End the lane's kernel session: its running check is cancelled, and one whose lane ended before connecting to
    /// it would wait for that connection forever and keep its kernel process from retiring.
    fn kill_kernel(&self) {
        if let Some(kernel) = &self.kernel { kernel.cancel(); }
    }
}

/// A lane process's exit status after the module it built: the zygote forks the lane again for its next one.
pub(super) const NEXT_MODULE: i32 = 75;

/// End a lane's process with `code`, its output flushed: without the thread-local destructors and exit handlers that
/// `std::process::exit` runs, which would free the state the process shares with its zygote and so copy its pages.
pub(super) fn end_lane(code: i32) -> ! {
    use std::io::Write;
    let _ = (std::io::stdout().flush(), std::io::stderr().flush());
    leap_sys::stdio::flush_all();
    // Done with its module: the lanes' parent takes what it learned while this one's memory is unmapped.
    if code == NEXT_MODULE && let Some(mut done) = LANE_DONE.lock().unwrap_or_else(|e| e.into_inner()).take() {
        let _ = done.write_all(b"1");
    }
    leap_sys::process::exit_now(code)
}

pub(super) enum Fork {
    /// The lanes' parent, once every lane ended: the build's exit code.
    Parent(i32),
    /// A lane process, with its index.
    Lane(usize),
}

/// Lower the calling thread's scheduling priority below the zygote's and its kernel zygote's, once forked as a lane or a
/// lane's kernel worker, while single-threaded (the threads it starts inherit it): the zygote installs, releases and
/// forks serially for every lane, and a lane that shares its CPU otherwise holds up every lane waiting to be forked. A
/// build that runs at a lower priority already (`nice`, a background `leap cache complete`) keeps it: a process may not
/// raise its own.
pub(crate) fn yield_to_zygote() {
    const LANE: i32 = 10;
    let now = leap_sys::uv::getpriority(0).unwrap_or_else(|err| panic!("a lane's priority: {}", std::io::Error::from_raw_os_error(-err)));
    if now >= LANE { return; }
    let err = leap_sys::uv::setpriority(0, LANE);
    if err != 0 {
        panic!("lower a lane's priority: {}", std::io::Error::from_raw_os_error(-err));
    }
}

/// A process [`fork_child`] made, as each side sees it.
pub(crate) enum Forked {
    Child,
    /// The child's pid, and a pidfd that turns readable when it exits.
    Parent(libc::pid_t, std::os::fd::OwnedFd),
}

/// Ask Linux to terminate this forked child with `SIGKILL` when `parent` dies, and exit immediately if `parent` already died.
pub(crate) fn die_with_parent(parent: libc::pid_t) {
    if !leap_sys::process::set_pdeathsig_kill(parent) {
        leap_sys::process::exit_now(1);
    }
}

/// Fork this process (`what` names the child in a failure), the child dying with it: fork() copies only the calling
/// thread, so no other may run: the process's main thread waits for this one (the stack thread, `crate::stack::run`)
/// to end and holds no lock meanwhile, and the event loop of Lean's tasks, whose file descriptors the children would
/// share, does not exist.
pub(crate) fn fork_child(what: &str) -> Forked {
    assert!(!lean_rt::prims::uv::used(), "the event loop exists when forking {what}");
    super::startup_files::assert_no_background_prefetch(what);
    match leap_sys::process::fork_child_pidfd(what) {
        Err(err) => panic!("fork {what}: {err}"),
        Ok(None) => Forked::Child,
        Ok(Some((pid, pidfd))) => Forked::Parent(pid, pidfd),
    }
}

/// Whether the child whose pidfd is `pidfd` ([`fork_child`]) ended, which reaps it.
pub(crate) fn exited(pidfd: &std::os::fd::OwnedFd) -> bool {
    leap_sys::process::pidfd_exited(pidfd)
}

// Zero in the parent. A source lane can borrow unused source slots
// at its first substantial run of independent proofs.
static LANE_WIDTH: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);

/// In a lane's process: the write end of the pipe on which it tells its parent it is done ([`end_lane`]).
static LANE_DONE: std::sync::Mutex<Option<std::io::PipeWriter>> = std::sync::Mutex::new(None);

/// Maximum concurrent-OOM retries per module before failing permanently: attempt 1 retries at reduced concurrency,
/// attempt 2 retries strictly solo.
const MAX_OOM_RETRIES: u8 = 2;
/// How long a newly forked lane carries a decaying working-set reservation while its private pages materialize in
/// `memory.current`.
const RAMP_WINDOW: Duration = Duration::from_secs(10);
const LANE_RESERVE: u64 = 1280 << 20;
const OLEAN_LANE_RESERVE: u64 = 256 << 20;
const ADMISSION_MARGIN: u64 = super::checkpoint::LANE_MEMORY;
const HIGH_HEADROOM_POLL: Duration = Duration::from_millis(250);
const MAX_KERNEL_SESSION_THREADS: usize = 8;

/// Choose the kernel checker thread count for a newly forked lane session so wide phases use 1 thread per lane
/// while narrow and serial tail phases put idle cores to work checking large modules in parallel.
fn kernel_threads_for_lane(cores: usize, running: usize, ready_after_claim: usize, solo: bool) -> usize {
    let cap = cores.clamp(1, MAX_KERNEL_SESSION_THREADS);
    if solo {
        return cap;
    }
    let demand = running.saturating_add(1).saturating_add(ready_after_claim).max(1);
    (cores / demand).clamp(1, cap)
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum AdmitDecision {
    Allow,
    HoldCap,
    HoldMemory,
}

/// Admission and concurrency controller for [`fork_lanes`]: avoids burst-forking past a cgroup's headroom by reserving
/// working-set memory for recently forked lanes, while keeping high-headroom machines zero-stall.
struct AdmissionController {
    max_lanes: usize,
    max_source_lanes: usize,
    ramp_window: Duration,
    lane_reserve: u64,
    olean_reserve: u64,
    margin: u64,
    cached_high_avail: Option<(std::time::Instant, u64)>,
}

impl AdmissionController {
    fn new(max_lanes: usize) -> Self {
        Self::with_source_cap(max_lanes, max_lanes)
    }

    fn with_source_cap(max_lanes: usize, max_source_lanes: usize) -> Self {
        let max_lanes = max_lanes.max(1);
        Self {
            max_lanes,
            max_source_lanes: max_source_lanes.clamp(1, max_lanes),
            ramp_window: RAMP_WINDOW,
            lane_reserve: LANE_RESERVE,
            olean_reserve: OLEAN_LANE_RESERVE,
            margin: ADMISSION_MARGIN,
            cached_high_avail: None,
        }
    }

    fn pending_reserve(&self, now: std::time::Instant, running_forks: impl IntoIterator<Item = (std::time::Instant, bool)>) -> u64 {
        let total_ms = self.ramp_window.as_millis() as u64;
        if total_ms == 0 { return 0; }
        let mut reserved = 0u64;
        for (forked_at, is_olean) in running_forks {
            let age = now.saturating_duration_since(forked_at);
            if age < self.ramp_window {
                let remaining_ms = (self.ramp_window - age).as_millis() as u64;
                let base = if is_olean { self.olean_reserve } else { self.lane_reserve };
                reserved = reserved.saturating_add(base.saturating_mul(remaining_ms) / total_ms);
            }
        }
        reserved
    }

    fn admit(&self, now: std::time::Instant, running_forks: &[(std::time::Instant, bool)], leaving: usize, avail: u64) -> AdmitDecision {
        if running_forks.is_empty() {
            if leaving == 0 || avail >= self.margin {
                return AdmitDecision::Allow;
            }
            return AdmitDecision::HoldMemory;
        }
        if running_forks.len() + leaving >= self.max_lanes {
            return AdmitDecision::HoldCap;
        }
        let needed = self.pending_reserve(now, running_forks.iter().copied()).saturating_add(self.margin);
        if avail >= needed { AdmitDecision::Allow } else { AdmitDecision::HoldMemory }
    }

    fn on_oom(&mut self, active_at_kill: usize) -> usize {
        let reduced = ((active_at_kill * 2) / 3).min(active_at_kill.saturating_sub(1)).max(1);
        self.max_lanes = self.max_lanes.min(reduced).max(1);
        self.max_source_lanes = self.max_source_lanes.min(self.max_lanes).max(1);
        self.cached_high_avail = None;
        self.max_lanes
    }

    fn available_for_batch(&mut self, now: std::time::Instant, read_avail: impl FnOnce() -> u64) -> u64 {
        let fast_threshold = (self.max_lanes as u64 + 1)
            .saturating_mul(self.lane_reserve)
            .saturating_add(self.margin)
            .saturating_mul(2);
        if let Some((at, avail)) = self.cached_high_avail
            && avail >= fast_threshold
            && now.duration_since(at) < HIGH_HEADROOM_POLL
        {
            return avail;
        }
        let avail = read_avail();
        self.cached_high_avail = (avail >= fast_threshold).then_some((now, avail));
        avail
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum OomAction {
    RetryReduced { attempt: u8 },
    RetrySolo { attempt: u8 },
    FailPermanent,
}

fn plan_oom_retry(was_concurrent: bool, prior_retries: u8) -> OomAction {
    if !was_concurrent || prior_retries >= MAX_OOM_RETRIES {
        OomAction::FailPermanent
    } else if prior_retries + 1 >= MAX_OOM_RETRIES {
        OomAction::RetrySolo { attempt: prior_retries + 1 }
    } else {
        OomAction::RetryReduced { attempt: prior_retries + 1 }
    }
}

/// Maximum concurrent build registrations tracked in [`MachineLanePool`].
const MAX_CONCURRENT_BUILDS: usize = 16;
/// How often a build re-probes sibling build locks in [`MachineLanePool`].
const POOL_BUILD_POLL: Duration = Duration::from_millis(500);

/// Owned `flock`-backed machine source-lane slot. Dropping in the parent unlocks immediately (so brief helper forks
/// holding an inherited fd never stall peers); forked children must call [`Self::disarm`] before dropping so they
/// only close their duplicate fd without releasing the parent's lock.
pub(super) struct PoolSlot(Option<fs::File>);

impl PoolSlot {
    fn disarm(&mut self) {
        drop(self.0.take());
    }
}

impl Drop for PoolSlot {
    fn drop(&mut self) {
        if let Some(file) = self.0.take() {
            let _ = file.unlock();
        }
    }
}

/// Cross-process `flock`-backed machine source-lane pool shared under `cache_dir()/lane-slots`: keeps concurrent
/// `leap build` invocations (e.g. two worktrees on one 32 GiB VM) within the machine's memory budget while leaving
/// a solo build completely unthrottled. All locks are held by OS open file descriptions and auto-released on exit
/// or crash.
struct MachineLanePool {
    dir: PathBuf,
    solo_capacity: usize,
    cores: usize,
    max_slots: usize,
    total_mem: u64,
    build_idx: Option<usize>,
    build_lock: Option<fs::File>,
    cached_builds: Option<(std::time::Instant, usize)>,
    next_slot: usize,
}

impl Drop for MachineLanePool {
    fn drop(&mut self) {
        if let Some(file) = self.build_lock.take() {
            let _ = file.unlock();
        }
    }
}

/// Combined used-memory thresholds when multiple builds share a machine: keep concurrent peak anon comfortably
/// below stock's (~18.4 GiB) even after already-running heavy lanes finish ramping, on both 32 GiB and 64+ GiB
/// hosts.
const CONCURRENT_HIGH_USED: u64 = 9 << 30;
const CONCURRENT_MID_USED: u64 = 12 << 30;
const CONCURRENT_USED_CEILING: u64 = 14 << 30;

impl MachineLanePool {
    fn open(dir: PathBuf, solo_capacity: usize, cores: usize, total_mem: u64) -> Self {
        let solo_capacity = solo_capacity.max(1);
        let cores = cores.max(1);
        let max_slots = cores.max(solo_capacity);
        let (mut build_idx, mut build_lock) = (None, None);
        if fs::create_dir_all(&dir).is_ok() {
            for idx in 0..MAX_CONCURRENT_BUILDS {
                let path = dir.join(format!("build-{idx}"));
                if let Ok(file) = fs::OpenOptions::new().read(true).write(true).create(true).truncate(false).open(&path)
                    && file.try_lock().is_ok()
                {
                    build_idx = Some(idx);
                    build_lock = Some(file);
                    break;
                }
            }
        }
        let next_slot = (std::process::id() as usize) % max_slots;
        Self { dir, solo_capacity, cores, max_slots, total_mem, build_idx, build_lock, cached_builds: None, next_slot }
    }

    /// Number of active `leap build` supervisors currently holding a registration lock in `dir` (at least 1).
    fn active_builds(&mut self, now: std::time::Instant) -> usize {
        if let Some((at, count)) = self.cached_builds
            && now.duration_since(at) < POOL_BUILD_POLL
        {
            return count;
        }
        let mut count = usize::from(self.build_lock.is_some());
        for idx in 0..MAX_CONCURRENT_BUILDS {
            if self.build_idx == Some(idx) {
                continue;
            }
            let path = self.dir.join(format!("build-{idx}"));
            let Ok(file) = fs::OpenOptions::new().read(true).write(true).open(&path) else {
                continue;
            };
            if matches!(file.try_lock(), Err(fs::TryLockError::WouldBlock)) {
                count += 1;
            }
        }
        let count = count.max(1);
        self.cached_builds = Some((now, count));
        count
    }

    /// Machine-wide concurrent source-lane budget across `active_builds` live builds, scaled dynamically by both
    /// relative headroom (`avail / total_mem`) and absolute used RAM (`total_mem - avail`): up to 75% of cores
    /// (`6 + 6 = 12` on 16c, leaving cores for zygotes and kernel workers) while `avail >= 60%` RAM and
    /// `used <= 9 GiB`, stepping down to at most 8 slots at `avail >= 50%` and `used <= 12 GiB`,
    /// and 4 under more pressure, with at least one per build so concurrent builds make progress on both
    /// 32 GiB and 64+ GiB machines.
    fn effective_slots(solo_capacity: usize, cores: usize, total_mem: u64, active_builds: usize, avail: u64) -> usize {
        let solo_capacity = solo_capacity.max(1);
        let cores = cores.max(1);
        if active_builds <= 1 {
            return solo_capacity;
        }
        let shared_capacity = solo_capacity.min(8);
        let used = total_mem.saturating_sub(avail);
        let high = total_mem.saturating_mul(60) / 100;
        let mid = total_mem.saturating_mul(50) / 100;
        if avail >= high && used <= CONCURRENT_HIGH_USED {
            let high_cap = ((cores * 3) / 4).max(shared_capacity.min(cores));
            high_cap.min(shared_capacity.saturating_mul(active_builds)).max(active_builds)
        } else if avail >= mid && used <= CONCURRENT_MID_USED {
            shared_capacity.max(active_builds)
        } else {
            (shared_capacity / 2).max(active_builds)
        }
    }

    /// Per-build fair source-lane ceiling derived from the current `effective_slots` budget.
    fn fair_share(effective_slots: usize, active_builds: usize) -> usize {
        if active_builds <= 1 {
            effective_slots.max(1)
        } else {
            effective_slots.div_ceil(active_builds).max(1)
        }
    }

    /// Admission headroom margin: unchanged (`ADMISSION_MARGIN`) for a solo build; when concurrent builds share the
    /// host, enforces both at least 50% free RAM and a 14 GiB combined used-RAM ceiling so already-forked heavy
    /// lanes stay below stock's peak on 32 GiB and 64+ GiB machines alike without OOMs.
    fn admission_margin(total_mem: u64, active_builds: usize) -> u64 {
        if active_builds <= 1 {
            ADMISSION_MARGIN
        } else {
            total_mem
                .saturating_sub(CONCURRENT_USED_CEILING)
                .max(total_mem / 2)
                .max(ADMISSION_MARGIN)
        }
    }

    /// Close the registration fd in a forked child without unlocking the parent's `flock`.
    fn disarm_after_fork(mut self) {
        drop(self.build_lock.take());
    }

    /// Try to acquire one non-blocking machine-wide source-lane slot within `0..limit`.
    fn try_acquire_slot(&mut self, limit: usize) -> Option<PoolSlot> {
        PoolSlot::acquire(&self.dir, limit.clamp(1, self.max_slots), &mut self.next_slot)
    }
}

impl PoolSlot {
    fn acquire(dir: &Path, limit: usize, next: &mut usize) -> Option<Self> {
        let start = *next % limit;
        for offset in 0..limit {
            let idx = (start + offset) % limit;
            let path = dir.join(format!("slot-{idx}"));
            let Ok(file) = fs::OpenOptions::new().read(true).write(true).create(true).truncate(false).open(&path) else {
                continue;
            };
            if file.try_lock().is_ok() {
                *next = (idx + 1) % limit;
                return Some(PoolSlot(Some(file)));
            }
        }
        None
    }
}

/// Reserve actual free slots at the point of admission. Shorter modules
/// that ran alongside this one may have finished since the fork. The
/// supervisor and the readers use the same locks and release on exit.
pub(super) fn proof_slots(limit: usize, count: usize) -> Vec<PoolSlot> {
    let dir = crate::elab::lean_meta::cache_dir().join("lane-slots");
    let mut next = std::process::id() as usize;
    (0..count).map_while(|_| PoolSlot::acquire(&dir, limit, &mut next)).collect()
}

/// A lane's process, as its parent holds it: the lane's index, a pidfd readable once it exits, the read end of the
/// pipe readable once it is done with its module (a byte) or ends otherwise (none), and scheduling metadata.
struct LaneProcess {
    lane: usize,
    modules: Vec<usize>,
    is_olean: bool,
    olean_bytes: u64,
    pidfd: std::os::fd::OwnedFd,
    done: Option<std::io::PipeReader>,
    slot: Option<PoolSlot>,
    forked_at: std::time::Instant,
    was_concurrent: bool,
    solo: bool,
    oom_at_fork: Option<u64>,
    status_len: Option<u64>,
    trace_len: Option<u64>,
}

/// Share the scheduler's allocation between the module and its internal
/// jobs. A single-module build runs outside the forked lane scheduler.
pub(super) fn module_width() -> usize {
    match LANE_WIDTH.load(std::sync::atomic::Ordering::Relaxed) {
        0 => std::thread::available_parallelism().map_or(1, |n| n.get()),
        width => width,
    }
}

/// Whether this process is a lane forked by [`fork_lanes`].
pub(crate) fn in_lane() -> bool { LANE_WIDTH.load(std::sync::atomic::Ordering::Relaxed) != 0 }

/// Fork the lanes from this process, which holds the loaded dependencies they share, and supervise them: a lane's process
/// builds one module, which `zygote` claims for it after installing the modules it imports, and ends; the lane is forked
/// again for its next, and afresh to replay without a module it faulted in. The parent stays single-threaded and
/// samples the memory of the whole build into OUT. `startup` is the shared load's instructions and cycles, the build's
/// first unit.
pub(super) fn fork_lanes(lanes: &Lanes, out: &Path, startup: (u64, u64), track_mem: bool, zygote: &mut super::checkpoint::Zygote) -> Fork {
    leap_sys::allocator::configure_lane_allocator();
    let main = std::process::id();
    if crate::instr::enabled() {
        let unit = serde_json::json!({"unit": "startup", "module": null, "stage": "startup", "instructions": startup.0,
            "cycles": startup.1, "after": [], "resource": null});
        output::write(lanes.root.join("startup.jsonl"), output::trace_line(unit));
    }
    let mut recorder = track_mem.then(|| super::memory::Recorder::new(out, false));
    let mut oom_tracker = OomTracker::new();
    let cores = std::thread::available_parallelism().map_or(1, |n| n.get());
    let total_mem = super::checkpoint::total_memory();
    let pool_cap = lanes::plan_count(cores, total_mem, usize::MAX).max(lanes.source_cap);
    let mut lane_pool = MachineLanePool::open(crate::elab::lean_meta::cache_dir().join("lane-slots"), pool_cap, cores, total_mem);
    let mut admission = AdmissionController::with_source_cap(lanes.count, lanes.source_cap);
    let works: Vec<PathBuf> = (0..lanes.count).map(|i| {
        let work = lanes.root.join(format!(".recovery-{i}"));
        output::create_dir_all(&work);
        output::create_dir_all(lanes.root.join(i.to_string()));
        work
    }).collect();
    // Module failure state shared across lanes so bounded counters (`kernel_losses`, `olean`, etc.) follow a module
    // even when an OOM retry runs on a different lane.
    let mut failures = Failures::new();
    let mut oom_retries: rustc_hash::FxHashMap<usize, u8> = Default::default();
    // Missing-`active.json` kernel-loss counts keyed by module index so an unrelated module inheriting a lane
    // after an OOM requeue starts with its own independent budget, while any single module stays bounded.
    let mut outside_kernel_losses: rustc_hash::FxHashMap<usize, u32> = Default::default();
    let mut solo_retry: std::collections::VecDeque<usize> = Default::default();
    let mut solo_retry_set: rustc_hash::FxHashSet<usize> = Default::default();
    // The lanes' processes, by pid: each lane's index and a pidfd that turns readable when it exits.
    let mut running: rustc_hash::FxHashMap<libc::pid_t, LaneProcess> = Default::default();
    // The lanes' processes that said they are done with their module and are ending, their kernel sessions ended: each
    // lane forks again once its process is reaped.
    let mut leaving: rustc_hash::FxHashMap<libc::pid_t, LaneProcess> = Default::default();
    let mut watch: Vec<Watch> = (0..lanes.count).map(|_| Watch::default()).collect();
    let mut codes = vec![None; lanes.count];
    // The lanes between two processes, lowest index first.
    let mut idle: std::collections::BTreeSet<usize> = (0..lanes.count).collect();
    let mut lane_dirty = vec![true; lanes.count];
    let mut lane_had_skips = vec![false; lanes.count];
    let mut lane_externs_len = vec![usize::MAX; lanes.count];
    // In the lane: its index; in the parent: none, with the lane running.
    let fork = |i: usize, modules: Vec<usize>, is_olean: bool, olean_bytes: u64, kernel: Option<(String, crate::kernel::worker::EndpointId)>, mut slot: Option<PoolSlot>, failures: &Failures,
                dirty: &mut bool, had_skips: &mut bool, externs_stale: bool, solo: bool, width: usize,
                oom_tracker: &mut OomTracker,
                running: &mut rustc_hash::FxHashMap<libc::pid_t, LaneProcess>, watch: &mut Watch| -> Option<usize> {
        let work = &works[i];
        let module = modules[0];
        let mod_name = &lanes.names[module];
        let mod_failure = failures.get(mod_name);
        if *dirty || mod_failure.is_some() || *had_skips || modules.len() > 1 {
            for f in ["active.json", "panic.txt", "committed.pos", super::partial::FAILURE_FILE] { remove_if_present(&work.join(f)).expect("clear a lane's position"); }
            let skips = work.join("skips.json");
            if let Some(f) = mod_failure {
                let mut one = BTreeMap::new();
                one.insert(mod_name.as_str(), f);
                output::write(&skips, serde_json::to_vec(&one).expect("serialize skips"));
                *had_skips = true;
            } else if *had_skips || !skips.exists() {
                output::write(&skips, b"{}");
                *had_skips = false;
            }
            *dirty = false;
        }
        *watch = Watch { kernel: kernel.as_ref().map(|k| k.1) };
        let lane_dir = lanes.root.join(i.to_string());
        let status_len = file_len_if_present(&lane_dir.join("status.jsonl"));
        let trace_len = file_len_if_present(&lane_dir.join("trace.jsonl"));
        let oom_at_fork = oom_tracker.snapshot();
        let (done_read, done_write) = std::io::pipe().expect("a lane's pipe");
        super::memory::collapse_heap();
        crate::elab::lean_meta::report_zygote_profile::<crate::meta::Meta>();
        match fork_child("a lane") {
            Forked::Child => {
                LANE_WIDTH.store(if solo { 1 } else { width }, std::sync::atomic::Ordering::Relaxed);
                if externs_stale {
                    crate::elab::lean_meta::mark_externs_stale();
                }
                drop(done_read);
                if let Some(s) = slot.as_mut() { s.disarm(); }
                drop(slot);
                *LANE_DONE.lock().unwrap_or_else(|e| e.into_inner()) = Some(done_write);
                yield_to_zygote();
                // Each lane writes its own log, which the build's log takes whole once the lanes end: lanes writing to
                // one log interleave within lines.
                let log = fs::File::options().create(true).append(true).open(lanes.root.join(format!("{i}.log"))).required("open", || lanes.root.join(format!("{i}.log")));
                if let Err(e) = leap_sys::process::dup2(std::os::fd::AsRawFd::as_raw_fd(&log), libc::STDERR_FILENO) {
                    panic!("redirect a lane's log: {}", std::io::Error::from_raw_os_error(e));
                }
                leap_sys::process::set_env_var("LEAP_BUILD_STRIPE", format!("{i}/{}", lanes.count));
                leap_sys::process::set_env_var("LEAP_BUILD_CHECKPOINTS", &lanes.checkpoints);
                leap_sys::process::set_env_var(RECOVERY, work);
                leap_sys::process::set_env_var(super::partial::FAILURE_VAR, work.join(super::partial::FAILURE_FILE));
                if let Some((name, _)) = &kernel { leap_sys::process::set_env_var("LEAP_BUILD_KERNEL", name); }
                leap_sys::process::set_env_var("LEAP_BUILD_MODULE", module.to_string());
                if modules.len() > 1 {
                    let list: String = modules.iter().map(|k| k.to_string()).collect::<Vec<_>>().join(",");
                    leap_sys::process::set_env_var("LEAP_BUILD_MODULES", list);
                } else {
                    leap_sys::process::remove_env_var("LEAP_BUILD_MODULES");
                }
                Some(i)
            }
            Forked::Parent(pid, pidfd) => {
                drop(done_write);
                let was_concurrent = !running.is_empty();
                if was_concurrent {
                    for p in running.values_mut() { p.was_concurrent = true; }
                }
                running.insert(pid, LaneProcess {
                    lane: i,
                    modules,
                    is_olean,
                    olean_bytes,
                    pidfd,
                    done: Some(done_read),
                    slot,
                    forked_at: std::time::Instant::now(),
                    was_concurrent,
                    solo,
                    oom_at_fork,
                    status_len,
                    trace_len,
                });
                None
            }
        }
    };
    let try_wait_pid = |pid: libc::pid_t| -> Option<libc::c_int> {
        leap_sys::process::try_wait(pid)
            .unwrap_or_else(|e| panic!("wait for lane {pid}: {}", std::io::Error::from_raw_os_error(e)))
    };
    let reap_leaving = |leaving: &mut rustc_hash::FxHashMap<libc::pid_t, LaneProcess>,
                        idle: &mut std::collections::BTreeSet<usize>,
                        oom_tracker: &mut OomTracker,
                        outside_kernel_losses: &mut rustc_hash::FxHashMap<usize, u32>| -> bool {
        if leaving.is_empty() { return false; }
        let done_pids: Vec<(libc::pid_t, libc::c_int)> = leaving.keys().filter_map(|&pid| Some((pid, try_wait_pid(pid)?))).collect();
        let any = !done_pids.is_empty();
        for (pid, status) in done_pids {
            let process = leaving.remove(&pid).expect("a leaving lane process");
            if !(libc::WIFEXITED(status) && libc::WEXITSTATUS(status) == NEXT_MODULE) {
                eprintln!("lane {}'s process ended after its module with status {status:#x}", process.lane);
                if leap_sys::process::wait_status(status).signal() == Some(libc::SIGKILL) {
                    oom_tracker.consume_since(process.oom_at_fork);
                }
            }
            for &k in &process.modules { outside_kernel_losses.remove(&k); }
            idle.insert(process.lane);
        }
        any
    };
    let mut held_back = false;
    let mut next_sample = std::time::Instant::now();
    let (census, mut installs) = (super::census::file(), 0usize);
    loop {
        // Between processes: take what the ended lanes learned, reap any exiting lanes that finished, and fork a lane
        // for each ready module the memory admits whose imports are installed; then install what the lanes published,
        // pausing immediately whenever an exiting lane is reaped or another finishes.
        zygote.drain();
        zygote.poll_repacks();
        zygote.emit_progress();
        zygote.poll_restages();
        zygote.absorb();
        reap_leaving(&mut leaving, &mut idle, &mut oom_tracker, &mut outside_kernel_losses);
        let mut install_paused = false;
        for round in 0..2 {
            if round == 1 {
                zygote.set_active_lanes(running.len());
                install_paused = zygote.install(&mut || reap_leaving(&mut leaving, &mut idle, &mut oom_tracker, &mut outside_kernel_losses));
                if let Some(path) = &census {
                    if installs % 1000 == 0 { zygote.census(path, installs); }
                    installs += 1;
                }
                // The modules the user's cache has, the zygote publishes itself: only the modules to build fork a lane.
                while zygote.publish_cached() {
                    zygote.emit_progress();
                    zygote.set_active_lanes(running.len());
                    install_paused |= zygote.install(&mut || reap_leaving(&mut leaving, &mut idle, &mut oom_tracker, &mut outside_kernel_losses));
                }
                if zygote.poll_repacks() {
                    install_paused = true;
                }
                reap_leaving(&mut leaving, &mut idle, &mut oom_tracker, &mut outside_kernel_losses);
            }
            if running.values().any(|p| p.solo) {
                held_back = false;
                continue;
            }
            // Drain waiting solo-retry modules once all concurrent lanes have finished and unmapped their memory.
            while !solo_retry.is_empty() {
                if !running.is_empty() || !leaving.is_empty() {
                    held_back = false;
                    break;
                }
                let Some(&i) = idle.first() else { break };
                let k = solo_retry.pop_front().unwrap();
                solo_retry_set.remove(&k);
                if !zygote.claim_specific(i, k) {
                    continue;
                }
                idle.remove(&i);
                held_back = false;
                oom_tracker.sync_idle();
                let threads = kernel_threads_for_lane(cores, 0, 0, true);
                let kernel = match zygote.fork_kernel(i, threads) {
                    Ok(kernel) => kernel,
                    Err(why) => {
                        let code = end_without_kernel(&why, oom_tracker.kills_since_start(), lanes, out, &works, &mut running, &mut leaving, &mut watch);
                        if let Some(recorder) = &recorder { recorder.save(None); }
                        return Fork::Parent(code);
                    }
                };
                let cur_len = crate::elab::lean_meta::externs_reached_len();
                let externs_stale = lane_externs_len[i] != cur_len;
                lane_externs_len[i] = cur_len;
                let solo_is_olean = zygote.has_olean(k);
                let solo_slot = if solo_is_olean { None } else { lane_pool.try_acquire_slot(lane_pool.max_slots) };
                if let Some(i) = fork(i, vec![k], solo_is_olean, zygote.olean_size(k), kernel, solo_slot, &failures, &mut lane_dirty[i], &mut lane_had_skips[i], externs_stale, true, threads, &mut oom_tracker, &mut running, &mut watch[i]) {
                    for p in running.values_mut().chain(leaving.values_mut()) {
                        if let Some(s) = p.slot.as_mut() { s.disarm(); }
                    }
                    running.clear();
                    leaving.clear();
                    lane_pool.disarm_after_fork();
                    return Fork::Lane(i);
                }
                zygote.clear_kernel_lane_extra();
                break;
            }
            if !solo_retry.is_empty() || running.values().any(|p| p.solo) {
                continue;
            }
            if running.is_empty() && leaving.is_empty() {
                oom_tracker.sync_idle();
            }
            if round == 1 && !idle.is_empty() {
                zygote.maybe_run_deferred_multi_lane_warm();
            }
            let mut avail_batch: Option<u64> = None;
            let mut held_by_memory = false;
            let mut held_by_slot = false;
            let batch_now = std::time::Instant::now();
            let active_builds = lane_pool.active_builds(batch_now);
            let target_margin = MachineLanePool::admission_margin(lane_pool.total_mem, active_builds);
            if admission.margin != target_margin {
                admission.margin = target_margin;
                admission.cached_high_avail = None;
            }
            let pool_avail = if active_builds > 1 {
                *avail_batch.get_or_insert_with(|| admission.available_for_batch(batch_now, super::checkpoint::available_memory))
            } else {
                u64::MAX
            };
            let effective_slots = MachineLanePool::effective_slots(
                lane_pool.solo_capacity,
                lane_pool.cores,
                lane_pool.total_mem,
                active_builds,
                pool_avail,
            );
            let fair_source_cap = MachineLanePool::fair_share(effective_slots, active_builds).min(admission.max_source_lanes);
            while let Some(&i) = idle.first() {
                let now = std::time::Instant::now();
                let running_forks: Vec<(std::time::Instant, bool)> = running.values().map(|p| (p.forked_at, p.is_olean)).collect();
                let avail = if running_forks.is_empty() && leaving.is_empty() {
                    u64::MAX
                } else {
                    *avail_batch.get_or_insert_with(|| admission.available_for_batch(now, super::checkpoint::available_memory))
                };
                match admission.admit(now, &running_forks, leaving.len(), avail) {
                    AdmitDecision::Allow => {}
                    AdmitDecision::HoldCap => break,
                    AdmitDecision::HoldMemory => {
                        if !held_back { eprintln!("the build holds lanes back: memory is short"); }
                        held_by_memory = true;
                        break;
                    }
                }
                const MAX_INFLIGHT_OLEAN_BYTES: u64 = 96 << 20;
                const SMALL_OLEAN_BYTES: u64 = 4 << 20;
                const BATCH_ITEM_CAP: u64 = 1 << 20;
                const BATCH_TOTAL_CAP: u64 = 3 << 20;
                // While the previous kernel worker drains its sessions, count both workers' lanes
                // against the source limit, including lightweight conversions.
                if zygote.has_retired_kernel() && running.len() + leaving.len() >= admission.max_source_lanes {
                    break;
                }
                let inflight_bytes: u64 = running.values().chain(leaving.values()).map(|p| p.olean_bytes).sum();
                let heavy_full = running.len() >= 2 && inflight_bytes >= MAX_INFLIGHT_OLEAN_BYTES;
                let running_source = running.values().filter(|p| !p.is_olean).count()
                    + leaving.values().filter(|p| !p.is_olean).count();
                let mut acquired_slot: Option<PoolSlot> = None;
                let source_slot_blocked = if running_source >= fair_source_cap || heavy_full {
                    running_source >= fair_source_cap && active_builds > 1
                } else if running_source == 0 {
                    // Always allow at least one source lane per build, taking a pool slot if free so peers see it.
                    acquired_slot = lane_pool.try_acquire_slot(effective_slots);
                    false
                } else {
                    acquired_slot = lane_pool.try_acquire_slot(effective_slots);
                    acquired_slot.is_none()
                };
                let source_full = running_source >= fair_source_cap || heavy_full || source_slot_blocked;
                let claimed = if heavy_full {
                    zygote.claim_olean_within(i, SMALL_OLEAN_BYTES, |k| solo_retry_set.contains(&k))
                } else if source_full {
                    zygote.claim_olean(i, |k| solo_retry_set.contains(&k))
                } else {
                    zygote.claim(i, |k| solo_retry_set.contains(&k))
                };
                if !claimed {
                    drop(acquired_slot);
                    if source_slot_blocked && !zygote.done() {
                        held_by_slot = true;
                    }
                    break;
                }
                idle.remove(&i);
                let mod_k = zygote.modules_of(i)[0];
                let is_olean = zygote.has_olean(mod_k);
                if is_olean {
                    drop(acquired_slot.take());
                }
                let mod_bytes = zygote.olean_size(mod_k);
                let ready_after = zygote.ready_count(|k| solo_retry_set.contains(&k));
                if is_olean && mod_bytes <= BATCH_ITEM_CAP && failures.get(&lanes.names[mod_k]).is_none() && ready_after > 0 {
                    let other_idle = admission.max_lanes.saturating_sub(running.len() + leaving.len() + 1);
                    let max_batch = (1 + ready_after / (other_idle + 1)).min(8);
                    if max_batch > 1 {
                        zygote.extend_olean_batch(
                            i,
                            max_batch,
                            BATCH_ITEM_CAP,
                            BATCH_TOTAL_CAP,
                            |k| solo_retry_set.contains(&k) || failures.get(&lanes.names[k]).is_some(),
                        );
                    }
                }
                let batch_modules = zygote.modules_of(i).to_vec();
                let batch_bytes: u64 = batch_modules.iter().map(|&mk| zygote.olean_size(mk)).sum();
                let ready_after_batch = ready_after.saturating_sub(batch_modules.len().saturating_sub(1));
                // Keep wide phases at 1 checking thread per session,
                // and scale up to 4-8 threads only in narrow/tail phases (`demand <= 4`) or on very large `.olean`s.
                let demand = running.len().saturating_add(1).saturating_add(ready_after_batch);
                let threads = if demand <= 4 {
                    kernel_threads_for_lane(cores, running.len(), ready_after_batch, false)
                } else if is_olean && mod_bytes >= (32 << 20) {
                    (if demand <= 6 { 4 } else { 2 }).min(cores.max(1))
                } else {
                    1
                };
                        let kernel = match zygote.fork_kernel(i, threads) {
                    Ok(kernel) => kernel,
                    Err(why) => {
                        let code = end_without_kernel(&why, oom_tracker.kills_since_start(), lanes, out, &works, &mut running, &mut leaving, &mut watch);
                        if let Some(recorder) = &recorder { recorder.save(None); }
                        return Fork::Parent(code);
                    }
                };
                let cur_len = crate::elab::lean_meta::externs_reached_len();
                let externs_stale = lane_externs_len[i] != cur_len;
                lane_externs_len[i] = cur_len;
                let width = if is_olean || acquired_slot.is_none() || active_builds > 1 { 1 } else { effective_slots.min(cores) };
                if let Some(i) = fork(i, batch_modules, is_olean, batch_bytes, kernel, acquired_slot, &failures, &mut lane_dirty[i], &mut lane_had_skips[i], externs_stale, false, width, &mut oom_tracker, &mut running, &mut watch[i]) {
                    for p in running.values_mut().chain(leaving.values_mut()) {
                        if let Some(s) = p.slot.as_mut() { s.disarm(); }
                    }
                    running.clear();
                    leaving.clear();
                    lane_pool.disarm_after_fork();
                    return Fork::Lane(i);
                }
                zygote.clear_kernel_lane_extra();
            }
            held_back = held_by_memory || held_by_slot;
        }
        let wait_action = decide_loop_wait(
            install_paused,
            !idle.is_empty(),
            held_back,
            !running.is_empty(),
            !leaving.is_empty(),
            zygote.has_in_flight_repacks(),
        );
        match wait_action {
            LoopWaitAction::Finish => {
                // Every lane between processes with none ready, or ended for good: what is left unpublished, no lane can build.
                // The processes that said they are done are reaped first.
                zygote.emit_progress();
                assert!(idle.is_empty() || zygote.done(), "no lane running and no module ready while some are unpublished");
                for i in idle { codes[i].get_or_insert(0); }
                zygote.report_restores();
                if let Some(recorder) = &recorder { recorder.save(None); }
                return Fork::Parent(codes.into_iter().flatten().find(|&c| c != 0).unwrap_or(0));
            }
            LoopWaitAction::ContinueImmediately => continue,
            LoopWaitAction::PollNow | LoopWaitAction::PollWait => {}
        }
        let now = std::time::Instant::now();
        if let Some(recorder) = &mut recorder && now >= next_sample {
            next_sample = now + super::memory::SAMPLE_INTERVAL;
            recorder.sample(main);
        }
        // Wait for a lane to publish or end, or for the next sample tick, whichever comes first.
        use std::os::fd::AsRawFd;
        let dones: Vec<libc::pid_t> = running.iter().filter(|(_, p)| p.done.is_some()).map(|(&pid, _)| pid).collect();
        let mut fds: Vec<libc::pollfd> = std::iter::once(zygote.watch())
            .chain(dones.iter().map(|pid| running[pid].done.as_ref().expect("a done pipe").as_raw_fd()))
            .chain(running.values().chain(leaving.values()).map(|p| p.pidfd.as_raw_fd()))
            .chain(zygote.restage_pidfds().into_iter().flatten())
            .chain(zygote.repack_fds())
            .chain(std::iter::once(output::error_fd()))
            .map(|fd| libc::pollfd { fd, events: libc::POLLIN, revents: 0 }).collect();
        let timeout = match wait_action {
            LoopWaitAction::PollNow => 0,
            LoopWaitAction::PollWait => match (recorder.is_some(), held_back) {
                (true, _) => next_sample.saturating_duration_since(std::time::Instant::now()).as_millis() as libc::c_int,
                (false, true) => super::memory::SAMPLE_INTERVAL.as_millis() as libc::c_int,
                (false, false) => -1,
            },
            LoopWaitAction::Finish | LoopWaitAction::ContinueImmediately => unreachable!(),
        };
        if let Err(err) = leap_sys::process::poll_fds(&mut fds, timeout) {
            assert_eq!(err.kind(), std::io::ErrorKind::Interrupted, "wait for the lanes: {err}");
        }
        if fds.last().is_some_and(|fd| fd.revents != 0) { output::check(); }
        // A lane done with its module: the zygote takes what it learned and ends its kernel session now, and the lane
        // forks again once its process is reaped, so that an exiting process's memory never adds to a new one's. A pipe
        // that ends without its byte is a process that ended otherwise, which its exit status tells.
        for (k, &pid) in dones.iter().enumerate() {
            if fds[1 + k].revents == 0 { continue; }
            let mut byte = [0u8];
            let mut process = running.remove(&pid).expect("a lane process");
            let n = std::io::Read::read(&mut process.done.take().expect("a done pipe"), &mut byte).unwrap_or(0);
            if n == 1 {
                let i = process.lane;
                zygote.lane_ended(i);
                let _ = zygote.unclaim_all(i);
                // Its kernel session's memory goes with it, before another process takes the lane.
                std::mem::take(&mut watch[i]).kill_kernel();
                leaving.insert(pid, process);
            } else {
                running.insert(pid, process);
            }
        }
        // Each lane by its pid: the zygote's other children (kernel workers it replaced) are their owner's to reap.
        let ended: Vec<(libc::pid_t, libc::c_int)> = running.keys().chain(leaving.keys())
            .filter_map(|&pid| Some((pid, try_wait_pid(pid)?))).collect();
        let ended_batch_active = running.len();
        for (pid, status) in ended {
            if let Some(process) = leaving.remove(&pid) {
                if !(libc::WIFEXITED(status) && libc::WEXITSTATUS(status) == NEXT_MODULE) {
                    eprintln!("lane {}'s process ended after its module with status {status:#x}", process.lane);
                    if leap_sys::process::wait_status(status).signal() == Some(libc::SIGKILL) {
                        oom_tracker.consume_since(process.oom_at_fork);
                    }
                }
                for &k in &process.modules { outside_kernel_losses.remove(&k); }
                idle.insert(process.lane);
                continue;
            }
            let process = running.remove(&pid).expect("a lane process");
            let i = process.lane;
            lane_dirty[i] = true;
            watch[i].kill_kernel();
            let mut unpublished = Vec::new();
            let mut published_any = false;
            for &mk in &process.modules {
                if zygote.is_published(mk) {
                    outside_kernel_losses.remove(&mk);
                    published_any = true;
                } else {
                    unpublished.push(mk);
                }
            }
            let result = leap_sys::process::wait_status(status);
            if !result.success() { output::check(); }
            let oom_evidence = result.signal() == Some(libc::SIGKILL)
                && oom_tracker.consume_since(process.oom_at_fork);
            if unpublished.is_empty() {
                zygote.lane_ended(i);
                zygote.lane_free(i);
                idle.insert(i);
                continue;
            }
            let k = unpublished[0];
            for &trailing_k in &unpublished[1..] {
                zygote.unclaim_module(trailing_k);
            }
            zygote.retain_single_module(i, k);
            let (status_len, trace_len) = if published_any {
                read_committed_pos(&works[i]).unwrap_or((
                    file_len_if_present(&lanes.root.join(i.to_string()).join("status.jsonl")),
                    file_len_if_present(&lanes.root.join(i.to_string()).join("trace.jsonl")),
                ))
            } else {
                (process.status_len, process.trace_len)
            };
            if oom_evidence {
                let prior = oom_retries.get(&k).copied().unwrap_or(0);
                match plan_oom_retry(process.was_concurrent, prior) {
                    OomAction::RetryReduced { attempt } | OomAction::RetrySolo { attempt } => {
                        let solo_next = attempt >= MAX_OOM_RETRIES;
                        oom_retries.insert(k, attempt);
                        let new_cap = admission.on_oom(ended_batch_active.max(running.len() + 1));
                        let name = &lanes.names[k];
                        eprintln!(
                            "module {name}: build worker received SIGKILL with cgroup OOM counter evidence during concurrent build (attempt {attempt}/{MAX_OOM_RETRIES}); retrying {} (max lanes {new_cap})",
                            if solo_next { "solo" } else { "at reduced concurrency" },
                        );
                        for f in ["active.json", "panic.txt", "committed.pos"] {
                            remove_if_present(&works[i].join(f)).expect("clear a lane's position");
                        }
                        rollback_lane_attempt(&lanes.root.join(i.to_string()), out, name, status_len, trace_len)
                            .expect("rollback partial lane attempt");
                        let _ = zygote.unclaim_all(i);
                        if solo_next && solo_retry_set.insert(k) {
                            solo_retry.push_back(k);
                        }
                        idle.insert(i);
                        continue;
                    }
                    OomAction::FailPermanent => {}
                }
            }
            zygote.lane_ended(i);
            let outside = outside_kernel_losses.entry(k).or_insert(0);
            let replay = replay_after(
                result,
                oom_evidence,
                &works[i].join("panic.txt"),
                &works[i].join("active.json"),
                &mut failures,
                outside,
                &lanes.root.join(i.to_string()),
            ).expect("supervise a lane");
            match replay {
                Some(WorkerExit { code: NEXT_MODULE, .. }) => { outside_kernel_losses.remove(&k); let _ = zygote.unclaim_all(i); idle.insert(i); }
                Some(WorkerExit { code: super::partial::EXIT, detail }) => {
                    let _ = zygote.unclaim_all(i);
                    let detail = detail.unwrap_or_default();
                    finalize_terminal_lane_exit(lanes, out, i, k, &works[i].join("active.json"), status_len, trace_len, super::partial::EXIT, Some(&detail))
                        .expect("finalize terminal lane exit");
                    eprintln!("{detail}\nthe build stops on the cache failure");
                    let code = stop_lanes(&format!("stopped by a cache failure in {}: {detail}", lanes.names[k]), super::partial::EXIT, lanes, out, &works, &mut running, &mut leaving, &mut watch);
                    if let Some(recorder) = &recorder { recorder.save(None); }
                    return Fork::Parent(code);
                }
                Some(WorkerExit { code, detail }) => {
                    outside_kernel_losses.remove(&k);
                    let _ = zygote.unclaim_all(i);
                    if code != 0 {
                        finalize_terminal_lane_exit(
                            lanes,
                            out,
                            i,
                            k,
                            &works[i].join("active.json"),
                            status_len,
                            trace_len,
                            code,
                            detail.as_deref(),
                        ).expect("finalize terminal lane exit");
                    }
                    codes[i] = Some(code);
                }
                None => {
                    if !zygote.is_published(k) {
                        rollback_lane_attempt(&lanes.root.join(i.to_string()), out, &lanes.names[k], status_len, trace_len)
                            .expect("rollback partial lane attempt");
                    }
                    let cur_len = crate::elab::lean_meta::externs_reached_len();
                    let externs_stale = lane_externs_len[i] != cur_len;
                    lane_externs_len[i] = cur_len;
                    let is_olean = zygote.has_olean(k);
                    let ready_after = zygote.ready_count(|m| solo_retry_set.contains(&m));
                    let threads = kernel_threads_for_lane(cores, running.len(), ready_after, process.solo);
                    let kernel = match zygote.fork_kernel(i, threads) {
                        Ok(kernel) => kernel,
                        Err(why) => {
                            let code = end_without_kernel(&why, oom_tracker.kills_since_start(), lanes, out, &works, &mut running, &mut leaving, &mut watch);
                            if let Some(recorder) = &recorder { recorder.save(None); }
                            return Fork::Parent(code);
                        }
                    };
                    let replay_slot = if is_olean { None } else { process.slot };
                    if let Some(i) = fork(i, vec![k], is_olean, zygote.olean_size(k), kernel, replay_slot, &failures, &mut lane_dirty[i], &mut lane_had_skips[i], externs_stale, process.solo, 1, &mut oom_tracker, &mut running, &mut watch[i]) {
                        for p in running.values_mut().chain(leaving.values_mut()) {
                            if let Some(s) = p.slot.as_mut() { s.disarm(); }
                        }
                        running.clear();
                        leaving.clear();
                        lane_pool.disarm_after_fork();
                        return Fork::Lane(i);
                    }
                    zygote.clear_kernel_lane_extra();
                }
            }
        }
        let min_active = running.values().chain(leaving.values()).filter_map(|p| p.oom_at_fork).min();
        oom_tracker.prune_before(min_active);
    }
}

/// The build's exit code when its kernel process could not open a lane's kernel session.
const KERNEL_SESSION_LOST: i32 = 1;

/// End the build when its kernel process could not open a lane's kernel session (`why`): no lane can check a module.
/// Each running lane's process is killed and reaped, its kernel session cancelled and its work abandoned, the module it
/// was in failing; each lane done with its module is reaped. No lane checks or publishes anything after, and the build
/// exits with [`KERNEL_SESSION_LOST`]. `oom_kills_since_start`: cgroup OOM counter increments since the lanes started.
#[allow(clippy::too_many_arguments)]
fn end_without_kernel(why: &str, oom_kills_since_start: Option<u64>, lanes: &Lanes, out: &Path, works: &[PathBuf],
    running: &mut rustc_hash::FxHashMap<libc::pid_t, LaneProcess>, leaving: &mut rustc_hash::FxHashMap<libc::pid_t, LaneProcess>,
    watch: &mut [Watch]) -> i32 {
    let oom = oom_kills_since_start.filter(|&n| n > 0);
    let oom_note = oom.map_or(String::new(), |n| format!("; cgroup OOM counter recorded {n} kills since the lanes started"));
    let detail = format!("kernel process could not open a kernel session ({why}){oom_note}");
    eprintln!("error: the build's {detail}: the build stops");
    stop_lanes(&detail, KERNEL_SESSION_LOST, lanes, out, works, running, leaving, watch)
}

/// End the build with `code`, for `detail`: each running lane's process is killed and reaped, its kernel session
/// cancelled and its work abandoned, the module it was in failing for `detail`; each lane done with its module is
/// reaped. No lane checks or publishes anything after.
#[allow(clippy::too_many_arguments)]
fn stop_lanes(detail: &str, code: i32, lanes: &Lanes, out: &Path, works: &[PathBuf],
    running: &mut rustc_hash::FxHashMap<libc::pid_t, LaneProcess>, leaving: &mut rustc_hash::FxHashMap<libc::pid_t, LaneProcess>,
    watch: &mut [Watch]) -> i32 {
    for (pid, process) in running.drain() {
        std::mem::take(&mut watch[process.lane]).kill_kernel();
        leap_sys::process::kill_and_reap(pid);
        let _ = finalize_terminal_lane_exit(
            lanes,
            out,
            process.lane,
            process.modules[0],
            &works[process.lane].join("active.json"),
            process.status_len,
            process.trace_len,
            code,
            Some(detail),
        );
    }
    for (pid, _) in leaving.drain() {
        leap_sys::process::kill_and_reap(pid);
    }
    code
}

pub(super) fn remove_outputs(out: &Path, module: &str) -> std::io::Result<()> {
    for suffix in ["bin", "jsonl", "diff.json", "messages"] {
        remove_if_present(&out.join(format!("{module}.{suffix}")))?;
    }
    Ok(())
}

#[derive(Default)]
pub(super) struct Recovery {
    dir: Option<PathBuf>,
    failures: Failures,
}

impl Recovery {
    pub fn start() -> Self {
        let Some(dir) = std::env::var_os(RECOVERY).map(PathBuf::from) else { return Self::default() };
        let failures = serde_json::from_slice(&fs::read(dir.join("skips.json")).expect("read build recovery plan"))
            .expect("parse build recovery plan");
        let panic_file = dir.join("panic.txt");
        let report = std::panic::take_hook();
        std::panic::set_hook(Box::new(move |info| {
            if let Err(e) = fs::write(&panic_file, info.to_string()) {
                output::fatal(format_args!("record build worker panic ({info}) in {}", panic_file.display()), e);
            }
            report(info);
        }));
        Self { dir: Some(dir), failures }
    }

    pub fn failure(&self, module: &str) -> Option<&Failure> {
        self.failures.get(module)
    }

    pub fn active(&self) -> bool { self.dir.is_some() }

    pub fn replaying(&self) -> bool { !self.failures.is_empty() }

    pub fn enter(&self, module: &str, phase: Phase) {
        if let Some(dir) = &self.dir {
            remove_if_present(&dir.join("panic.txt")).expect("clear previous panic");
            let tmp = dir.join("next.json");
            output::write(&tmp, serde_json::to_vec(&Position { module: module.into(), phase }).unwrap());
            fs::rename(tmp, dir.join("active.json")).required("publish", || dir.join("active.json"));
        }
    }

    pub fn leave(&self) {
        if let Some(dir) = &self.dir {
            remove_if_present(&dir.join("active.json")).expect("clear build position");
        }
    }

    /// Record exact committed `status.jsonl` / `trace.jsonl` byte lengths after publishing a module inside a batched
    /// lane so an abnormal exit in a later module of the batch preserves already-published rows.
    pub fn record_committed(&self, lane_dir: &Path) {
        if let Some(dir) = &self.dir {
            let s = file_len_if_present(&lane_dir.join("status.jsonl")).unwrap_or(0);
            let t = file_len_if_present(&lane_dir.join("trace.jsonl")).unwrap_or(0);
            let tmp = dir.join("committed.pos.tmp");
            output::write(&tmp, format!("{s} {t}"));
            fs::rename(&tmp, dir.join("committed.pos")).required("publish", || dir.join("committed.pos"));
        }
    }
}

/// A build split over lanes, processes forked from the one that loaded the dependencies ([`super::fork_lanes`]), each
/// building the modules it claims and restoring the others from the lanes' shared checkpoints (`checkpoint::Lane`).
/// OUT gets the modules' outputs and their status rows in build order.
mod lanes {
    use super::super::output::{self, Required};
    use std::{fs, path::Path};

    const MAX_LANES: usize = 16;
    /// Source lane budget when part of the build converts stock modules.
    const MIXED_SOURCE_LANES: usize = 8;
    /// Maximum concurrent lanes when converting lightweight stock `.olean` files on 16+ core machines.
    const MAX_OLEAN_LANES: usize = 10;
    /// Memory reserved for the zygote, kernel worker, and headroom before dividing the remainder among lanes.
    const BASE_MEMORY: u64 = 1 << 30;
    /// The memory a lane needs: the largest of the three projects' full builds at 8 lanes, CompStark's, peaks at 9.5 GiB
    /// of Pss with a process per module, 1.2 GiB a lane, and its heaviest module's working set is 2.3 GiB more.
    const LANE_MEMORY: u64 = super::super::checkpoint::LANE_MEMORY;
    /// Working-set estimate for a stock `.olean` conversion lane.
    const OLEAN_LANE_MEMORY: u64 = 256 << 20;

    pub(super) fn plan_count(cores: usize, available: u64, modules: usize) -> usize {
        let by_memory = (available.saturating_sub(BASE_MEMORY) / LANE_MEMORY) as usize;
        MAX_LANES.min(cores).min(by_memory).min(modules).max(1)
    }

    /// Returns `(total_lanes, source_lane_cap)`. Mixed builds reserve the extra conversion slots
    /// for lightweight stock `.olean` files.
    pub(super) fn plan_counts(cores: usize, available: u64, modules: usize, olean_modules: usize) -> (usize, usize) {
        let source_cap = plan_count(cores, available, modules);
        if olean_modules == 0 {
            return (source_cap, source_cap);
        }
        let source_cap = source_cap.min(MIXED_SOURCE_LANES);
        let by_olean_memory = (available.saturating_sub(BASE_MEMORY) / OLEAN_LANE_MEMORY) as usize;
        let olean_cap = MAX_OLEAN_LANES.min(cores).min(by_olean_memory).min(modules).max(1);
        (source_cap.max(olean_cap), source_cap)
    }

    /// Lane counts and module count. Use `LEAP_BUILD_LANES` when set, otherwise as many lanes as the cores, the
    /// cgroup-aware available memory and the modules to build allow, up to [`MAX_LANES`] for source builds and
    /// [`MAX_OLEAN_LANES`] when converting stock `.olean` files.
    pub(super) fn plan(layout: &super::super::layout::Layout, targets: &super::super::Targets<'_>) -> ((usize, usize), usize) {
        let closure = layout.closure(&targets.only);
        let modules = closure.iter().filter(|&&taken| taken).count();
        if let Ok(lanes) = std::env::var("LEAP_BUILD_LANES") {
            let lanes = lanes.parse().expect("LEAP_BUILD_LANES: a number of lanes");
            return ((lanes, lanes), modules);
        }
        let olean_modules = closure.iter().enumerate()
            .filter(|&(k, &taken)| taken && layout.oleans.get(k).is_some_and(Option::is_some))
            .count();
        let cores = std::thread::available_parallelism().map_or(1, |n| n.get());
        let available = super::super::checkpoint::available_memory();
        (plan_counts(cores, available, modules, olean_modules), modules)
    }

    /// Returns the build's exit code.
    #[allow(clippy::type_complexity)]
    pub(super) fn run(
        inputs: super::super::Inputs,
        targets: super::super::Targets<'_>,
        set: super::super::deps::DependencySet,
        layout: super::super::layout::Layout,
        loaded_plan: Option<(super::super::plan::Plan, super::super::plan::RunPlanMeta)>,
        out: &Path,
        (lanes, source_cap): (usize, usize),
    ) -> i32 {
        let root = out.join("lanes");
        if root.exists() { fs::remove_dir_all(&root).expect("discard earlier lanes"); }
        output::create_dir_all(&root);
        let checkpoints = match std::env::var_os("LEAP_BUILD_CHECKPOINTS") {
            // A dependency run's store, which it resumes from: its published modules and their artifacts stay, the
            // claims and retirements of the lanes that left it go.
            Some(dir) => {
                let dir = std::path::PathBuf::from(dir);
                output::create_dir_all(dir.join("artifacts"));
                for e in fs::read_dir(&dir).expect("the checkpoint store").flatten() {
                    let name = e.file_name();
                    let name = name.to_string_lossy();
                    if name.starts_with("claim-") || name.starts_with("gone-") {
                        fs::remove_file(e.path()).expect("remove an earlier lane's claim");
                    }
                }
                // What an earlier build's lanes learned names objects at addresses of that build's processes: this
                // build's zygote takes only what its own lanes learn.
                match fs::remove_dir_all(dir.join("learned")) {
                    Err(e) if e.kind() != std::io::ErrorKind::NotFound => panic!("remove an earlier build's learned files: {e}"),
                    _ => {}
                }
                if !out.join("artifacts").exists() {
                    std::os::unix::fs::symlink(dir.join("artifacts"), out.join("artifacts")).required("link", || out.join("artifacts"));
                }
                dir
            }
            None => {
                let checkpoints = root.join("checkpoints");
                output::create_dir_all(&checkpoints);
                output::create_dir_all(out.join("artifacts"));
                std::os::unix::fs::symlink("../../artifacts", checkpoints.join("artifacts")).required("link", || checkpoints.join("artifacts"));
                checkpoints
            }
        };
        // The lanes elaborate in this process's file-build allocator, set up before any Lean object.
        lean_rt::obj::prepare_file_build_allocator();
        let mut selected = layout.closure(&targets.only);
        let mut lane_set = super::Lanes { count: lanes, source_cap, root: root.clone(), checkpoints, names: layout.names.clone() };
        let code = super::super::driver::build_lanes(&inputs, out, &targets, &mut lane_set, &mut selected, (set, layout, loaded_plan));
        // A startup-only build forks no lane: there are no rows, outputs or traces to collect.
        if targets.startup_only { return code; }
        let super::Lanes { checkpoints, names, .. } = lane_set;
        // Every lane ended: a module none published (every lane that could build it ended for good) still gets its row.
        super::super::checkpoint::publish_unbuilt(&checkpoints, &names, &selected,
            |module| super::unbuilt_row(module, "every lane ended before building it".into()));
        let mut stderr = std::io::stderr().lock();
        for i in 0..lanes {
            let Ok(mut log) = fs::File::open(root.join(format!("{i}.log"))) else { continue };
            std::io::copy(&mut log, &mut stderr).required("copy", || root.join(format!("{i}.log")));
        }
        drop(stderr);
        // Status rows in build order, from the checkpoints every lane published.
        let mut checkpoint_entries: Vec<(usize, std::path::PathBuf)> = fs::read_dir(&checkpoints).expect("lane checkpoints").filter_map(|e| {
            let e = e.ok()?;
            let k: usize = e.file_name().to_str()?.parse().ok()?;
            Some((k, e.path().join("status.json")))
        }).collect();
        checkpoint_entries.sort_unstable_by_key(|r| r.0);
        let rows: Vec<Option<String>> = if checkpoint_entries.len() >= 16 {
            super::super::par::map(&checkpoint_entries, |(_, p)| fs::read_to_string(p).ok())
        } else {
            checkpoint_entries.iter().map(|(_, p)| fs::read_to_string(p).ok()).collect()
        };
        let mut status_text = String::new();
        for text in rows.into_iter().flatten() {
            status_text.push_str(&text);
        }
        output::write(out.join("status.jsonl"), status_text);
        // Each module's outputs, from the lane that built it.
        for i in 0..lanes {
            let Ok(dir) = fs::read_dir(root.join(i.to_string())) else { continue };
            for e in dir.flatten() {
                let name = e.file_name();
                if !e.path().is_file() || !name.to_string_lossy().contains('.') || name == "status.jsonl" || name == "trace.jsonl" { continue; }
                let target = out.join(&name);
                if !target.exists() { let _ = fs::hard_link(e.path(), &target); }
            }
        }
        if crate::instr::enabled() { merge_traces(&root, out, lanes); }
        code
    }

    /// The lanes' `trace.jsonl` as one: the shared load the lanes are forked after, first, as `startup`; a lane process's
    /// own setup, the median of theirs, charged to every module as `lane-startup`; each module's units from the lane that
    /// built it, the last it wrote of each (a lane that faulted after writing a module's units writes them again when it
    /// replays), and the zygote's restore of each module it installed (`zygote.jsonl`); and a unit without cost for each
    /// that another waits on and none wrote (a module whose lane ended for good in it).
    fn merge_traces(root: &Path, out: &Path, lanes: usize) {
        use serde_json::Value;
        let mut startups: Vec<(u64, u64)> = Vec::new();
        let mut startups_sound = true;
        let mut units = Vec::new();
        for i in 0..lanes {
            let Ok(text) = fs::read_to_string(root.join(i.to_string()).join("trace.jsonl")) else { continue };
            for line in text.lines() {
                let unit: Value = serde_json::from_str(line).expect("lane trace unit");
                match unit["stage"].as_str() {
                    Some("startup") => {
                        startups_sound &= unit["countersSound"] != false;
                        startups.push((unit["instructions"].as_u64().expect("startup instructions"),
                            unit["cycles"].as_u64().expect("startup cycles")));
                    }
                    _ => units.push(unit),
                }
            }
        }
        for line in fs::read_to_string(root.join("zygote.jsonl")).expect("the zygote's trace").lines() {
            units.push(serde_json::from_str(line).expect("zygote trace unit"));
        }
        let mut text = fs::read_to_string(root.join("startup.jsonl")).expect("the lanes' shared startup unit");
        let last: std::collections::HashMap<String, usize> = units.iter().enumerate()
            .map(|(i, u)| (u["unit"].as_str().expect("a unit's name").to_owned(), i)).collect();
        let mut units: Vec<Value> = units.iter().enumerate().filter(|(i, u)| last[u["unit"].as_str().expect("a unit's name")] == *i)
            .map(|(_, u)| u.clone()).collect();
        let mut written: std::collections::HashSet<String> = units.iter().map(|u| u["unit"].as_str().expect("a unit's name").to_owned()).collect();
        written.insert("startup".into());
        let awaited: Vec<String> = units.iter().flat_map(|u| u["after"].as_array().into_iter().flatten())
            .map(|a| a.as_str().expect("a unit's name").to_owned()).collect();
        for name in awaited {
            if !written.insert(name.clone()) { continue; }
            let (module, stage) = name.rsplit_once('/').expect("a unit MODULE/STAGE");
            units.push(serde_json::json!({"unit": name, "module": module, "stage": stage, "instructions": 0, "cycles": 0,
                "after": [], "resource": null}));
        }
        startups.sort_unstable();
        let mut startup = startups.get(startups.len() / 2).map(|&(instructions, cycles)| serde_json::json!({"unit": "lane-startup",
            "module": null, "stage": "startup", "instructions": instructions, "cycles": cycles, "after": [], "resource": null,
            "perModule": true}));
        if let Some(unit) = &mut startup && !startups_sound { unit["countersSound"] = serde_json::json!(false); }
        for unit in startup.into_iter().chain(units) { text += &format!("{unit}\n"); }
        output::write(out.join("trace.jsonl"), text);
    }
}

/// What the lane supervisor does at the end of a scheduling pass after `Zygote::install` and lane admission.
#[derive(Debug, PartialEq, Eq)]
enum LoopWaitAction {
    /// No lanes or repacks remain and no install pass was paused: exit the supervisor loop.
    Finish,
    /// More installs are ready and no running/leaving lanes need non-blocking done-pipe or pid reaping.
    ContinueImmediately,
    /// Non-blocking `poll_fds(..., 0)` so finished lanes have their `done` pipe drained and pids reaped before the next install pass.
    PollNow,
    /// Normal blocking/timed `poll_fds` waiting for lane/watch/restage/repack activity or the next memory sample.
    PollWait,
}

fn decide_loop_wait(
    install_paused: bool,
    has_idle: bool,
    held_back: bool,
    has_running: bool,
    has_leaving: bool,
    has_in_flight_repacks: bool,
) -> LoopWaitAction {
    let continue_without_wait = install_paused && has_idle && !held_back;
    if !continue_without_wait && !has_running && !has_leaving && !has_in_flight_repacks {
        return LoopWaitAction::Finish;
    }
    if continue_without_wait {
        // When any lane is still in `running` or `leaving`, poll with timeout 0 instead of `continue`ing
        // past `poll_fds` so finished lanes have their `done` pipe drained, `lane_modules` cleared, and
        // zombie pids reaped before the next `install()` pass (avoiding pausing after every single module).
        return if !has_running && !has_leaving {
            LoopWaitAction::ContinueImmediately
        } else {
            LoopWaitAction::PollNow
        };
    }
    LoopWaitAction::PollWait
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A kernel process that cannot open a lane's session ends the build: every lane's process is killed and reaped, the
    /// module a running lane was in fails and its stripe is abandoned, and the build's code is nonzero.
    #[test]
    fn a_lost_kernel_session_ends_the_build_with_its_lanes() {
        let root = std::env::temp_dir().join(format!("leap-kernel-loss-{}", std::process::id()));
        let _ = fs::remove_dir_all(&root);
        let lanes = Lanes { count: 2, source_cap: 2, root: root.clone(), checkpoints: root.join("checkpoints"), names: vec!["A".into(), "B".into()] };
        fs::create_dir_all(&lanes.checkpoints).unwrap();
        let works: Vec<PathBuf> = (0..2).map(|i| {
            let work = root.join(format!(".recovery-{i}"));
            fs::create_dir_all(&work).unwrap();
            work
        }).collect();
        fs::write(works[0].join("active.json"), serde_json::to_vec(&Position { module: "B".into(), phase: Phase::Build }).unwrap()).unwrap();
        let child = || std::process::Command::new("sleep").arg("600").spawn().unwrap().id() as libc::pid_t;
        let process = |lane| LaneProcess { lane, modules: vec![1], is_olean: false, olean_bytes: 0, pidfd: fs::File::open("/dev/null").unwrap().into(), done: None, slot: None, forked_at: std::time::Instant::now(), was_concurrent: true, solo: false, oom_at_fork: None, status_len: None, trace_len: None };
        let (building, ending) = (child(), child());
        let mut running = rustc_hash::FxHashMap::default();
        running.insert(building, process(0));
        let mut leaving = rustc_hash::FxHashMap::default();
        leaving.insert(ending, process(1));
        let mut watch: Vec<Watch> = (0..2).map(|_| Watch::default()).collect();
        let code = end_without_kernel("open a kernel session for lane 0: kernel fork read: Connection reset by peer", None,
            &lanes, &root, &works, &mut running, &mut leaving, &mut watch);
        assert_ne!(code, 0);
        assert!(running.is_empty() && leaving.is_empty());
        for pid in [building, ending] {
            assert_eq!(leap_sys::process::try_wait(pid), Err(libc::ECHILD), "lane process {pid} reaped");
        }
        let row: serde_json::Value = serde_json::from_slice(&fs::read(lanes.checkpoints.join("1/status.json")).unwrap()).unwrap();
        assert_eq!(row["module"], "B");
        assert_eq!(row["status"], "failed");
        assert!(
            row["reason"].as_str().unwrap().contains("open a kernel session for lane 0: kernel fork read: Connection reset by peer"),
            "lost kernel session cause must appear in failed module row: {}",
            row["reason"],
        );
        assert!(lanes.checkpoints.join("gone-0").is_file());
        fs::remove_dir_all(&root).unwrap();
    }

    #[test]
    fn lanes_plan_respects_cgroup_budget_and_preserves_high_headroom() {
        let gib = 1u64 << 30;
        // Each additional lane needs another 1.5 GiB beyond the 1 GiB base.
        assert_eq!(lanes::plan_count(32, 64 * gib, 100), 16);
        assert_eq!(lanes::plan_count(16, 25 * gib, 100), 16);
        assert_eq!(lanes::plan_count(16, 25 * gib - 1, 100), 15);
        assert_eq!(lanes::plan_count(12, 32 * gib, 100), 12);
        assert_eq!(lanes::plan_count(8, 32 * gib, 100), 8);
        assert_eq!(lanes::plan_count(16, 13 * gib + (300 << 20), 100), 8);
        // Constrained 12.61 GiB slice steps below 8 lanes.
        assert_eq!(lanes::plan_count(8, 12 * gib + (624 << 20), 100), 7);
        // Tighter cgroups scale down monotonically and never drop below 1.
        assert_eq!(lanes::plan_count(8, 8 * gib, 100), 4);
        assert_eq!(lanes::plan_count(8, 6 * gib, 100), 3);
        assert_eq!(lanes::plan_count(8, 4 * gib, 100), 2);
        assert_eq!(lanes::plan_count(8, 2 * gib, 100), 1);
        assert_eq!(lanes::plan_count(8, 512 << 20, 100), 1);
        // Cores and module count still cap the lane count.
        assert_eq!(lanes::plan_count(4, 32 * gib, 100), 4);
        assert_eq!(lanes::plan_count(8, 32 * gib, 3), 3);
    }

    #[test]
    fn admission_burst_zero_stall_on_high_headroom_and_bounds_tight_cgroups() {
        let gib = 1u64 << 30;
        let t0 = std::time::Instant::now();

        // All planned lanes can start together when there is sufficient headroom.
        for (lanes, avail) in [(16, 26 * gib), (8, 11 * gib + (512 << 20))] {
            let ctrl = AdmissionController::new(lanes);
            let mut forks = Vec::new();
            for _ in 0..lanes {
                assert_eq!(ctrl.admit(t0, &forks, 0, avail), AdmitDecision::Allow);
                forks.push((t0, false));
            }
            assert_eq!(ctrl.admit(t0, &forks, 0, avail), AdmitDecision::HoldCap);
        }

        // Constrained cgroup (~8.5 GiB free after zygote): burst stops at 6 instead of admitting 7..8 blindly.
        let mut ctrl = AdmissionController::new(7);
        let mut forks = Vec::new();
        for _ in 0..6 {
            assert_eq!(ctrl.admit(t0, &forks, 0, 8 * gib + (512 << 20)), AdmitDecision::Allow);
            forks.push((t0, false));
        }
        assert_eq!(ctrl.admit(t0, &forks, 0, 8 * gib + (512 << 20)), AdmitDecision::HoldMemory);

        // Once ramp reservations decay and real memory stayed light, the 7th lane is admitted.
        let t_mid = t0 + RAMP_WINDOW / 2;
        assert_eq!(ctrl.admit(t_mid, &forks, 0, 9 * gib), AdmitDecision::Allow);
        // If running lanes actually consumed memory down to 1 GiB free, admission stays held even after RAMP_WINDOW.
        let t_late = t0 + RAMP_WINDOW + Duration::from_secs(1);
        assert_eq!(ctrl.admit(t_late, &forks, 0, gib), AdmitDecision::HoldMemory);

        // Forward progress: solo lane always admitted when nothing is running or leaving, even at 0 available.
        assert_eq!(ctrl.admit(t_late, &[], 0, 0), AdmitDecision::Allow);
        // Wait for exiting `leaving` lane to unmap when memory is below margin.
        assert_eq!(ctrl.admit(t_late, &[], 1, gib), AdmitDecision::HoldMemory);
        assert_eq!(ctrl.admit(t_late, &[], 1, 2 * gib), AdmitDecision::Allow);

        // OOM backoff tightens max_lanes monotonically down to 1.
        assert_eq!(ctrl.on_oom(6), 4);
        assert_eq!(ctrl.admit(t_late, &forks[..4], 0, 26 * gib), AdmitDecision::HoldCap);
        assert_eq!(ctrl.on_oom(4), 2);
        assert_eq!(ctrl.on_oom(2), 1);
        assert_eq!(ctrl.on_oom(1), 1);

        // Mixed builds can use extra conversion slots without admitting more source lanes.
        assert_eq!(lanes::plan_counts(16, 32 * gib, 100, 0), (16, 16));
        assert_eq!(lanes::plan_counts(16, 32 * gib, 100, 1), (10, 8));
        assert_eq!(lanes::plan_counts(16, 32 * gib, 100, 100), (10, 8));
        assert_eq!(lanes::plan_counts(8, 32 * gib, 100, 100), (8, 8));
        assert_eq!(lanes::plan_counts(16, 4 * gib, 100, 100), (10, 2));
        let mut mix = AdmissionController::with_source_cap(16, 8);
        let olean_forks: Vec<_> = (0..12).map(|_| (t0, true)).collect();
        assert_eq!(mix.admit(t0, &olean_forks, 0, 8 * gib), AdmitDecision::Allow);
        assert_eq!(mix.on_oom(12), 8);
        assert_eq!(mix.max_source_lanes, 8);
        assert_eq!(mix.on_oom(6), 4);
        assert_eq!(mix.max_source_lanes, 4);

        // Dynamic kernel thread sizing: wide phases stay 1 thread, narrow/tail/solo phases use idle cores up to 8.
        assert_eq!(kernel_threads_for_lane(16, 15, 50, false), 1);
        assert_eq!(kernel_threads_for_lane(16, 7, 0, false), 2);
        assert_eq!(kernel_threads_for_lane(16, 3, 0, false), 4);
        assert_eq!(kernel_threads_for_lane(16, 1, 0, false), 8);
        assert_eq!(kernel_threads_for_lane(16, 0, 0, false), 8);
        assert_eq!(kernel_threads_for_lane(16, 0, 0, true), 8);
        assert_eq!(kernel_threads_for_lane(4, 0, 0, false), 4);
    }

    #[test]
    fn oom_tracker_scopes_to_cgroup_and_consumes_one_kill_at_a_time() {
        let dir = std::env::temp_dir().join(format!("leap-oom-tracker-{}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();
        let ev = dir.join("memory.events");
        fs::write(&ev, "low 0\nhigh 0\nmax 0\noom 0\noom_kill 0\n").unwrap();
        let mut tracker = OomTracker::from_path(ev.clone());
        let f0 = tracker.snapshot();

        // External SIGKILL without cgroup OOM counter increment has no OOM evidence.
        assert!(!tracker.consume_since(f0));
        assert_eq!(tracker.kills_since_start(), None);

        // One counter increment credits at most one SIGKILL; a second external SIGKILL is rejected.
        fs::write(&ev, "low 0\nhigh 0\nmax 4\noom 1\noom_kill 1\n").unwrap();
        assert!(tracker.consume_since(f0));
        assert!(!tracker.consume_since(f0));
        assert_eq!(tracker.kills_since_start(), Some(1));

        // Two simultaneous counter increments credit two SIGKILLs, not three.
        let f1 = tracker.snapshot();
        fs::write(&ev, "low 0\nhigh 0\nmax 9\noom 3\noom_kill 3\n").unwrap();
        assert!(tracker.consume_since(f1));
        assert!(tracker.consume_since(f1));
        assert!(!tracker.consume_since(f1));
        assert_eq!(tracker.kills_since_start(), Some(3));

        // Stale kills outside a wave are cleared by sync_idle.
        fs::write(&ev, "low 0\nhigh 0\nmax 10\noom 4\noom_kill 4\n").unwrap();
        tracker.sync_idle();
        assert!(!tracker.consume_since(f1));

        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn oom_tracker_rejects_pre_fork_events_for_new_lanes_while_preserving_concurrent_ooms() {
        let dir = std::env::temp_dir().join(format!("leap-oom-interleave-{}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();
        let ev = dir.join("memory.events");
        fs::write(&ev, "oom_kill 0\n").unwrap();
        let mut tracker = OomTracker::from_path(ev.clone());

        // Lane 0 is active; a non-lane process (or exiting worker) is OOM-killed before Lane 1 forks.
        let lane0_fork = tracker.snapshot();
        fs::write(&ev, "oom_kill 1\n").unwrap();
        let lane1_fork = tracker.snapshot();
        assert_eq!(lane0_fork, Some(0));
        assert_eq!(lane1_fork, Some(1));

        // Lane 1 receives an external SIGKILL with no post-fork OOM increment: pre-fork event 1 MUST NOT credit it.
        assert!(!tracker.consume_since(lane1_fork));

        // Once Lane 0 finishes cleanly and no active lane precedes `lane1_fork`, pruning drops event 1.
        tracker.prune_before(lane1_fork);
        assert!(!tracker.consume_since(lane0_fork));

        // Concurrent genuine OOMs with staggered forks and out-of-order reaping still credit both lanes,
        // while preserving the one-event-per-kill bound against a third lane's external SIGKILL.
        let a_fork = tracker.snapshot();
        let c_fork = tracker.snapshot();
        fs::write(&ev, "oom_kill 2\n").unwrap(); // Lane A killed, not yet reaped.
        let b_fork = tracker.snapshot();
        fs::write(&ev, "oom_kill 3\n").unwrap(); // Lane B killed.
        // Reap Lane B first (takes seq 3), then Lane A (takes seq 2), then Lane C external SIGKILL (rejected).
        assert!(tracker.consume_since(b_fork));
        assert!(tracker.consume_since(a_fork));
        assert!(!tracker.consume_since(c_fork));

        // Reverse reaping order (Lane A before Lane B) also credits both without starving Lane B.
        let a2_fork = tracker.snapshot();
        fs::write(&ev, "oom_kill 4\n").unwrap(); // Lane A2 killed.
        let b2_fork = tracker.snapshot();
        fs::write(&ev, "oom_kill 5\n").unwrap(); // Lane B2 killed.
        assert!(tracker.consume_since(a2_fork)); // Takes earliest eligible seq 4, leaving seq 5 for B2.
        assert!(tracker.consume_since(b2_fork)); // Takes seq 5.
        assert!(!tracker.consume_since(a2_fork));

        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn rollback_lane_attempt_clears_flush_before_publish_window() {
        let dir = std::env::temp_dir().join(format!("leap-rollback-window-{}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        let lane_dir = dir.join("lanes/0");
        let top_out = dir.join("out");
        fs::create_dir_all(&lane_dir).unwrap();
        fs::create_dir_all(&top_out).unwrap();

        // Case 1: first module on a lane (status.jsonl and trace.jsonl absent before fork).
        let s0 = file_len_if_present(&lane_dir.join("status.jsonl"));
        let t0 = file_len_if_present(&lane_dir.join("trace.jsonl"));
        assert_eq!((s0, t0), (None, None));
        fs::write(lane_dir.join("status.jsonl"), "{\"module\":\"A\",\"status\":\"built\"}\n").unwrap();
        fs::write(lane_dir.join("trace.jsonl"), "{\"unit\":\"A/write\"}\n").unwrap();
        fs::write(lane_dir.join("A.messages"), "warning: stale\n").unwrap();
        fs::write(top_out.join("A.messages"), "warning: stale\n").unwrap();
        rollback_lane_attempt(&lane_dir, &top_out, "A", s0, t0).unwrap();
        assert!(!lane_dir.join("status.jsonl").exists());
        assert!(!lane_dir.join("trace.jsonl").exists());
        assert!(!lane_dir.join("A.messages").exists());
        assert!(!top_out.join("A.messages").exists());

        // Case 2: lane already completed module A; module B flushes a status/trace row (and partial bytes)
        // and writes .bin/.messages before being OOM-killed prior to stripe.publish().
        let row_a = "{\"module\":\"A\",\"status\":\"built\"}\n";
        let trace_a = "{\"unit\":\"A/write\"}\n";
        fs::write(lane_dir.join("status.jsonl"), row_a).unwrap();
        fs::write(lane_dir.join("trace.jsonl"), trace_a).unwrap();
        let s1 = file_len_if_present(&lane_dir.join("status.jsonl"));
        let t1 = file_len_if_present(&lane_dir.join("trace.jsonl"));
        fs::write(lane_dir.join("status.jsonl"), format!("{row_a}{{\"module\":\"B\",\"status\":\"built\"}}\n{{\"partial")).unwrap();
        fs::write(lane_dir.join("trace.jsonl"), format!("{trace_a}{{\"unit\":\"B/write\"}}\n")).unwrap();
        fs::write(lane_dir.join("B.bin"), b"partial").unwrap();
        fs::write(lane_dir.join("B.messages"), "warning: aborted\n").unwrap();
        fs::write(top_out.join("B.messages"), "warning: aborted\n").unwrap();

        rollback_lane_attempt(&lane_dir, &top_out, "B", s1, t1).unwrap();
        assert_eq!(fs::read_to_string(lane_dir.join("status.jsonl")).unwrap(), row_a);
        assert_eq!(fs::read_to_string(lane_dir.join("trace.jsonl")).unwrap(), trace_a);
        assert!(!lane_dir.join("B.bin").exists());
        assert!(!lane_dir.join("B.messages").exists());
        assert!(!top_out.join("B.messages").exists());

        let _ = fs::remove_dir_all(&dir);
    }
    #[test]
    fn oom_retry_policy_is_bounded_and_rejects_solo_exhaustion() {
        assert_eq!(plan_oom_retry(true, 0), OomAction::RetryReduced { attempt: 1 });
        assert_eq!(plan_oom_retry(true, 1), OomAction::RetrySolo { attempt: 2 });
        assert_eq!(plan_oom_retry(true, 2), OomAction::FailPermanent);
        // Genuine single-module exhaustion (already ran solo) never retries.
        assert_eq!(plan_oom_retry(false, 0), OomAction::FailPermanent);
        assert_eq!(plan_oom_retry(false, 1), OomAction::FailPermanent);
        assert_eq!(plan_oom_retry(false, 2), OomAction::FailPermanent);
    }

    /// A build process that ended on a cache failure ends the build: no replay, no stand-in, the failure's message as
    /// its cause.
    #[test]
    fn replay_after_ends_the_build_on_a_cache_failure() {
        let dir = std::env::temp_dir().join(format!("leap-replay-cache-{}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();
        let (panic_file, active_file, out) = (dir.join("panic.txt"), dir.join("active.json"), dir.join("out"));
        fs::write(&active_file, serde_json::to_vec(&Position { module: "M".into(), phase: Phase::Build }).unwrap()).unwrap();
        let message = "error: the leap cache: module M is not complete here and could not be completed: offline";
        fs::write(dir.join(super::super::partial::FAILURE_FILE), message).unwrap();
        let (mut failures, mut outside) = (Failures::new(), 0u32);
        // The status of a process that ended on a cache failure.
        let exit = std::process::Command::new("sh").arg("-c").arg(format!("exit {}", super::super::partial::EXIT)).status().unwrap();
        let ended = replay_after(exit, false, &panic_file, &active_file, &mut failures, &mut outside, &out).unwrap().unwrap();
        assert_eq!(ended.code, super::super::partial::EXIT);
        assert_eq!(ended.detail.as_deref(), Some(message));
        assert!(failures.is_empty(), "no fault recorded, so no stand-in");
        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn replay_after_distinguishes_external_kill_cancellation_oom_and_kernel_loss() {
        let dir = std::env::temp_dir().join(format!("leap-replay-after-{}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();
        let panic_file = dir.join("panic.txt");
        let active_file = dir.join("active.json");
        let out = dir.join("out");
        fs::create_dir_all(&out).unwrap();
        let write_active = || {
            fs::write(&active_file, serde_json::to_vec(&Position { module: "M".into(), phase: Phase::Build }).unwrap()).unwrap();
        };

        // External SIGKILL (oom_evidence = false) terminates the build with no retry.
        write_active();
        let mut failures = Failures::new();
        let mut outside = 0u32;
        let sigkill = leap_sys::process::wait_status(libc::SIGKILL);
        let ext_kill = replay_after(sigkill, false, &panic_file, &active_file, &mut failures, &mut outside, &out).unwrap().unwrap();
        assert_eq!(ext_kill.code, 128 + libc::SIGKILL);
        assert!(ext_kill.detail.as_deref().unwrap().contains("signal"), "{ext_kill:?}");
        assert!(failures.is_empty());

        // External SIGTERM cancellation terminates with no retry.
        let sigterm = leap_sys::process::wait_status(libc::SIGTERM);
        let ext_term = replay_after(sigterm, false, &panic_file, &active_file, &mut failures, &mut outside, &out).unwrap().unwrap();
        assert_eq!(ext_term.code, 128 + libc::SIGTERM);
        assert!(failures.is_empty());

        // SIGKILL with OOM counter evidence and partial outputs records Cause::OutOfMemory once and cleans partial outputs.
        fs::write(out.join("M.bin"), b"partial").unwrap();
        assert_eq!(replay_after(sigkill, true, &panic_file, &active_file, &mut failures, &mut outside, &out).unwrap(), None);
        assert!(matches!(failures.get("M").and_then(|f| f.build.as_ref()), Some(Cause::OutOfMemory)));
        assert!(!out.join("M.bin").exists());

        // A repeated OOM fault in the same phase terminates (never loops).
        let oom_rep = replay_after(sigkill, true, &panic_file, &active_file, &mut failures, &mut outside, &out).unwrap().unwrap();
        assert_eq!(oom_rep.code, 128 + libc::SIGKILL);
        assert!(oom_rep.detail.as_deref().unwrap().contains("out of memory"), "{oom_rep:?}");

        // SIGKILL with OOM counter evidence outside any active module terminates (never loops).
        let _ = fs::remove_file(&active_file);
        let mut fresh = Failures::new();
        let oom_out = replay_after(sigkill, true, &panic_file, &active_file, &mut fresh, &mut outside, &out).unwrap().unwrap();
        assert_eq!(oom_out.code, 128 + libc::SIGKILL);
        assert!(oom_out.detail.as_deref().unwrap().contains("out of memory"), "{oom_out:?}");

        // Kernel loss in request remains bounded (retries once with own kernel, then records permanent panic).
        write_active();
        let mut kfail = Failures::new();
        fs::write(&panic_file, format!("worker failed: {LOST_IN_REQUEST}")).unwrap();
        let abort_status = leap_sys::process::wait_status(libc::SIGABRT);
        assert_eq!(replay_after(abort_status, false, &panic_file, &active_file, &mut kfail, &mut outside, &out).unwrap(), None);
        assert!(kfail["M"].kernel_lost && kfail["M"].build.is_none());
        // Second LOST_IN_REQUEST with own kernel becomes permanent build failure (not infinite retry).
        assert_eq!(replay_after(abort_status, false, &panic_file, &active_file, &mut kfail, &mut outside, &out).unwrap(), None);
        assert!(kfail["M"].build.is_some());

        let _ = fs::remove_dir_all(&dir);
    }

    /// Persistent kernel loss (`LOST_IN_REQUEST` or `LOST_IDLE`) with missing `active.json` retries up to
    /// `KERNEL_LOSSES` times and then exits finitely, while keeping per-module retry budgets independent across
    /// OOM requeue so an unrelated module inheriting a lane never inherits an exhausted budget.
    #[test]
    fn replay_after_bounds_missing_active_kernel_loss_per_module_and_preserves_active_retry() {
        let dir = std::env::temp_dir().join(format!("leap-missing-active-{}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        let out = dir.join("out");
        fs::create_dir_all(&out).unwrap();
        let panic_file = dir.join("panic.txt");
        let active_file = dir.join("active.json");
        let abort_status = leap_sys::process::wait_status(libc::SIGABRT);

        // 1. Module 0 exhausts KERNEL_LOSSES missing-active LOST_IN_REQUEST retries and terminates finitely;
        //    an unrelated module 1 inheriting the lane starts with its own independent budget (0).
        let mut failures = Failures::new();
        let mut outside_by_module: rustc_hash::FxHashMap<usize, u32> = Default::default();
        fs::write(&panic_file, format!("A: a kernel process of its own: {LOST_IN_REQUEST} (LoadBootstrapImage EOF)")).unwrap();
        for expected in 1..=KERNEL_LOSSES {
            let count = outside_by_module.entry(0).or_insert(0);
            assert_eq!(
                replay_after(abort_status, false, &panic_file, &active_file, &mut failures, count, &out).unwrap(),
                None,
            );
            assert_eq!(*count, expected);
        }
        let count0 = outside_by_module.entry(0).or_insert(0);
        assert_eq!(
            replay_after(abort_status, false, &panic_file, &active_file, &mut failures, count0, &out).unwrap().map(|e| e.code),
            Some(128 + libc::SIGABRT),
        );
        // Unrelated module 1 inheriting the lane gets a fresh budget independent of module 0.
        let count1 = outside_by_module.entry(1).or_insert(0);
        assert_eq!(*count1, 0);
        assert_eq!(
            replay_after(abort_status, false, &panic_file, &active_file, &mut failures, count1, &out).unwrap(),
            None,
        );
        assert_eq!(*count1, 1);

        // 2. Persistent LOST_IDLE with missing active.json is bounded identically.
        let mut outside_idle = 0u32;
        fs::write(&panic_file, format!("worker lost: {LOST_IDLE}")).unwrap();
        for expected in 1..=KERNEL_LOSSES {
            assert_eq!(
                replay_after(abort_status, false, &panic_file, &active_file, &mut failures, &mut outside_idle, &out).unwrap(),
                None,
            );
            assert_eq!(outside_idle, expected);
        }
        assert_eq!(
            replay_after(abort_status, false, &panic_file, &active_file, &mut failures, &mut outside_idle, &out).unwrap().map(|e| e.code),
            Some(128 + libc::SIGABRT),
        );

        // 3. Active module: first LOST_IN_REQUEST triggers dedicated-kernel retry; second LOST_IN_REQUEST
        //    records permanent build failure; third terminates instead of looping.
        fs::write(&active_file, serde_json::to_vec(&Position { module: "M".into(), phase: Phase::Build }).unwrap()).unwrap();
        fs::write(&panic_file, format!("M: {LOST_IN_REQUEST}")).unwrap();
        let mut active_failures = Failures::new();
        let mut active_outside = 0u32;
        assert_eq!(
            replay_after(abort_status, false, &panic_file, &active_file, &mut active_failures, &mut active_outside, &out).unwrap(),
            None,
        );
        assert_eq!(active_outside, 0);
        assert!(active_failures["M"].kernel_lost && active_failures["M"].build.is_none());
        fs::write(&panic_file, format!("M: a kernel process of its own: {LOST_IN_REQUEST}")).unwrap();
        assert_eq!(
            replay_after(abort_status, false, &panic_file, &active_file, &mut active_failures, &mut active_outside, &out).unwrap(),
            None,
        );
        assert!(active_failures["M"].build.is_some());
        assert_eq!(
            replay_after(abort_status, false, &panic_file, &active_file, &mut active_failures, &mut active_outside, &out).unwrap().map(|e| e.code),
            Some(128 + libc::SIGABRT),
        );

        let _ = fs::remove_dir_all(&dir);
    }

    /// Exercises the `run()` supervisor loop end-to-end: transient missing-`active.json` kernel loss recovers on
    /// retry, persistent missing-`active.json` loss exits finitely after `KERNEL_LOSSES` retries with no outputs,
    /// and the 3-step active dedicated-kernel reconstruction failure records `build = Some(...)` cleanly.
    #[test]
    fn run_worker_loop_bounds_persistent_missing_active_loss_and_preserves_transient_retry() {
        let dir = std::env::temp_dir().join(format!("leap-run-loop-{}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        let out = dir.join("out");
        let work = dir.join("work");
        fs::create_dir_all(&out).unwrap();
        fs::create_dir_all(&work).unwrap();

        // Transient: fails once with LOST_IN_REQUEST and no active.json, succeeds on attempt 2.
        let count_ok = dir.join("count_ok");
        let mut cmd_ok = Command::new("sh");
        cmd_ok
            .arg("-c")
            .arg(format!(
                "n=$(cat '{c}' 2>/dev/null || echo 0); n=$((n+1)); echo $n > '{c}'; \
                 if [ $n -eq 1 ]; then printf '%s' '{msg}' > \"$LEAP_BUILD_RECOVERY/panic.txt\"; exit 101; fi; exit 0",
                c = count_ok.display(),
                msg = LOST_IN_REQUEST,
            ))
            .env(RECOVERY, &work);
        assert_eq!(run_worker_loop(&mut cmd_ok, &out, &work, false).unwrap().code, 0);
        assert_eq!(fs::read_to_string(&count_ok).unwrap().trim(), "2");

        // Persistent: always fails with LOST_IN_REQUEST and no active.json -> exits finitely with 101 after
        // KERNEL_LOSSES + 1 total runs, without writing any built artifact or cache entry.
        let count_fail = dir.join("count_fail");
        let mut cmd_fail = Command::new("sh");
        cmd_fail
            .arg("-c")
            .arg(format!(
                "n=$(cat '{c}' 2>/dev/null || echo 0); n=$((n+1)); echo $n > '{c}'; \
                 printf '%s' 'M: a kernel process of its own: {msg}' > \"$LEAP_BUILD_RECOVERY/panic.txt\"; exit 101",
                c = count_fail.display(),
                msg = LOST_IN_REQUEST,
            ))
            .env(RECOVERY, &work);
        let fail_exit = run_worker_loop(&mut cmd_fail, &out, &work, false).unwrap();
        assert_eq!(fail_exit.code, 101);
        assert!(fail_exit.detail.is_some());
        assert_eq!(fs::read_to_string(&count_fail).unwrap().trim(), (KERNEL_LOSSES + 1).to_string());
        assert!(fs::read_dir(&out).unwrap().next().is_none());

        // Active-module dedicated-kernel reconstruction failure handoff (attempt 1: Build LOST_IN_REQUEST ->
        // attempt 2: dedicated reconstruction under recovery.enter hits LOST_IN_REQUEST -> attempt 3: skips.json has
        // build=Some(...) so driver skips reconstruction and emits failed status).
        let count_recon = dir.join("count_recon");
        let work_recon = dir.join("work_recon");
        fs::create_dir_all(&work_recon).unwrap();
        let mut cmd_recon = Command::new("sh");
        cmd_recon
            .arg("-c")
            .arg(format!(
                "n=$(cat '{c}' 2>/dev/null || echo 0); n=$((n+1)); echo $n > '{c}'; \
                 if grep -q '\"build\":{{' \"$LEAP_BUILD_RECOVERY/skips.json\"; then exit 0; fi; \
                 printf '{{\"module\":\"M\",\"phase\":\"Build\"}}' > \"$LEAP_BUILD_RECOVERY/active.json\"; \
                 printf '%s' 'M: a kernel process of its own: {msg}' > \"$LEAP_BUILD_RECOVERY/panic.txt\"; exit 101",
                c = count_recon.display(),
                msg = LOST_IN_REQUEST,
            ))
            .env(RECOVERY, &work_recon);
        assert_eq!(run_worker_loop(&mut cmd_recon, &out, &work_recon, false).unwrap().code, 0);
        assert_eq!(fs::read_to_string(&count_recon).unwrap().trim(), "3");
        let skips: Failures = serde_json::from_slice(&fs::read(work_recon.join("skips.json")).unwrap()).unwrap();
        assert!(skips["M"].kernel_lost && skips["M"].build.is_some());

        let _ = fs::remove_dir_all(&dir);
    }

    /// Covers both terminal lane exit windows:
    /// 1. Unpublished (worker died after `status.flush()` / `trace` / `.messages` and before `stripe.publish()`):
    ///    rolls back partial per-lane status/trace, lane outputs, and top-level `.messages` before publishing the
    ///    fallback failed row (no artifact), releasing unpublished claims, and retiring the lane.
    /// 2. Published (worker died after `stripe.publish()` and before signaling completion, even with `active.json`
    ///    still present): preserves the published checkpoint row, outputs, messages, and per-lane status/trace rows
    ///    while releasing any other unpublished claims and retiring the lane.
    #[test]
    fn finalize_terminal_lane_exit_handles_unpublished_rollback_and_post_publish_preservation() {
        let dir = std::env::temp_dir().join(format!("leap-terminal-windows-{}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);

        // Window 1: unpublished death after status.flush() / trace / .messages, with active.json absent.
        let w1_root = dir.join("w1/lanes");
        let w1_lane = w1_root.join("0");
        let w1_cp = dir.join("w1/checkpoints");
        let w1_out = dir.join("w1/out");
        fs::create_dir_all(&w1_lane).unwrap();
        fs::create_dir_all(&w1_cp).unwrap();
        fs::create_dir_all(&w1_out).unwrap();
        let row_a = "{\"module\":\"A\",\"status\":\"built\"}\n";
        let trace_a = "{\"unit\":\"A/write\"}\n";
        fs::write(w1_lane.join("status.jsonl"), row_a).unwrap();
        fs::write(w1_lane.join("trace.jsonl"), trace_a).unwrap();
        let s1 = file_len_if_present(&w1_lane.join("status.jsonl"));
        let t1 = file_len_if_present(&w1_lane.join("trace.jsonl"));
        // Worker flushed B's status, trace, outputs, and top-level messages, then died before stripe.publish().
        fs::write(w1_lane.join("status.jsonl"), format!("{row_a}{{\"module\":\"B\",\"status\":\"built\"}}\n")).unwrap();
        fs::write(w1_lane.join("trace.jsonl"), format!("{trace_a}{{\"unit\":\"B/write\"}}\n")).unwrap();
        fs::write(w1_lane.join("B.bin"), b"unpublished").unwrap();
        fs::write(w1_lane.join("B.messages"), "warning: unpublished\n").unwrap();
        fs::write(w1_out.join("B.messages"), "warning: unpublished\n").unwrap();
        fs::write(w1_cp.join("claim-1"), b"0").unwrap();
        fs::write(w1_cp.join("claim-2"), b"0").unwrap();
        let lanes1 = Lanes { count: 2, source_cap: 2, root: w1_root, checkpoints: w1_cp.clone(), names: vec!["A".into(), "B".into(), "C".into()] };
        finalize_terminal_lane_exit(&lanes1, &w1_out, 0, 1, &dir.join("w1/missing-active.json"), s1, t1, 101, Some("panicked at foo.rs:1: boom")).unwrap();

        assert_eq!(fs::read_to_string(w1_lane.join("status.jsonl")).unwrap(), row_a);
        assert_eq!(fs::read_to_string(w1_lane.join("trace.jsonl")).unwrap(), trace_a);
        assert!(!w1_lane.join("B.bin").exists());
        assert!(!w1_lane.join("B.messages").exists());
        assert!(!w1_out.join("B.messages").exists());
        let row_b: serde_json::Value = serde_json::from_slice(&fs::read(w1_cp.join("1/status.json")).unwrap()).unwrap();
        assert_eq!(row_b["module"], "B");
        assert_eq!(row_b["status"], "failed");
        assert_eq!(row_b["stage"], "lane");
        assert!(row_b["reason"].as_str().unwrap().contains("panicked at foo.rs:1: boom"), "{}", row_b["reason"]);
        assert!(row_b.get("artifact").is_none());
        assert!(!w1_cp.join("claim-2").exists(), "unpublished claim must be released");
        assert!(w1_cp.join("gone-0").is_file(), "lane must be retired");

        // Window 2: post-publish death (worker died after stripe.publish() and before signaling completion,
        // even with active.json still on disk).
        let w2_root = dir.join("w2/lanes");
        let w2_lane = w2_root.join("0");
        let w2_cp = dir.join("w2/checkpoints");
        let w2_out = dir.join("w2/out");
        fs::create_dir_all(&w2_lane).unwrap();
        fs::create_dir_all(w2_cp.join("1")).unwrap();
        fs::create_dir_all(&w2_out).unwrap();
        let status_after = format!("{row_a}{{\"module\":\"B\",\"status\":\"built\",\"artifact\":\"deadbeef\"}}\n");
        let trace_after = format!("{trace_a}{{\"unit\":\"B/write\"}}\n");
        fs::write(w2_lane.join("status.jsonl"), &status_after).unwrap();
        fs::write(w2_lane.join("trace.jsonl"), &trace_after).unwrap();
        fs::write(w2_lane.join("B.bin"), b"published").unwrap();
        fs::write(w2_lane.join("B.messages"), "warning: published\n").unwrap();
        fs::write(w2_out.join("B.messages"), "warning: published\n").unwrap();
        let published_row = "{\"module\":\"B\",\"status\":\"built\",\"artifact\":\"deadbeef\"}\n";
        fs::write(w2_cp.join("1/status.json"), published_row).unwrap();
        fs::write(w2_cp.join("claim-1"), b"0").unwrap();
        fs::write(w2_cp.join("claim-2"), b"0").unwrap();
        let active_still_present = dir.join("w2/active.json");
        fs::write(&active_still_present, serde_json::to_vec(&Position { module: "B".into(), phase: Phase::Build }).unwrap()).unwrap();
        let lanes2 = Lanes { count: 2, source_cap: 2, root: w2_root, checkpoints: w2_cp.clone(), names: vec!["A".into(), "B".into(), "C".into()] };
        finalize_terminal_lane_exit(&lanes2, &w2_out, 0, 1, &active_still_present, s1, t1, 101, Some("panicked at foo.rs:1: boom")).unwrap();

        assert_eq!(fs::read_to_string(w2_cp.join("1/status.json")).unwrap(), published_row);
        assert_eq!(fs::read_to_string(w2_lane.join("status.jsonl")).unwrap(), status_after);
        assert_eq!(fs::read_to_string(w2_lane.join("trace.jsonl")).unwrap(), trace_after);
        assert_eq!(fs::read(w2_lane.join("B.bin")).unwrap(), b"published");
        assert_eq!(fs::read_to_string(w2_lane.join("B.messages")).unwrap(), "warning: published\n");
        assert_eq!(fs::read_to_string(w2_out.join("B.messages")).unwrap(), "warning: published\n");
        assert!(!w2_cp.join("claim-2").exists(), "other unpublished claim must still be released");
        assert!(w2_cp.join("gone-0").is_file(), "lane must be retired");

        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn proof_jobs_borrow_only_unoccupied_source_slots() {
        let dir = std::env::temp_dir().join(format!("leap-proof-slots-{}", std::process::id()));
        let mut pool = MachineLanePool::open(dir.clone(), 3, 8, 32 << 30);
        let owner = pool.try_acquire_slot(3).unwrap();
        let other = pool.try_acquire_slot(3).unwrap();
        let mut next = 0;
        let one = PoolSlot::acquire(&dir, 3, &mut next).unwrap();
        assert!(PoolSlot::acquire(&dir, 3, &mut next).is_none());
        drop(other);
        let two = PoolSlot::acquire(&dir, 3, &mut next).unwrap();
        assert!(pool.try_acquire_slot(3).is_none());
        drop((one, two));
        assert!(pool.try_acquire_slot(3).is_some());
        drop((owner, pool));
        std::fs::remove_dir_all(dir).unwrap();
    }

    #[test]
    fn machine_lane_pool_shares_slots_and_tightens_margin_for_concurrent_builds() {
        let dir = std::env::temp_dir().join(format!("leap-lane-pool-test-{}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        let gib = 1u64 << 30;
        let total = 32 * gib;
        let t0 = std::time::Instant::now();

        // Solo build keeps full capacity and unchanged ADMISSION_MARGIN.
        let mut p1 = MachineLanePool::open(dir.clone(), 8, 16, total);
        assert_eq!(p1.active_builds(t0), 1);
        assert_eq!(MachineLanePool::effective_slots(8, 16, total, 1, 10 * gib), 8);
        assert_eq!(MachineLanePool::effective_slots(16, 16, total, 1, 24 * gib), 16);
        assert_eq!(MachineLanePool::effective_slots(16, 16, total, 2, 24 * gib), 12);
        assert_eq!(MachineLanePool::effective_slots(16, 16, total, 2, 21 * gib), 8);
        assert_eq!(MachineLanePool::effective_slots(16, 16, total, 2, 18 * gib), 4);
        assert_eq!(MachineLanePool::fair_share(8, 1), 8);
        assert_eq!(MachineLanePool::admission_margin(total, 1), ADMISSION_MARGIN);

        // Two concurrent builds on 16c / 32 GiB:
        // - High headroom (>= 60% and <= 9 GiB used): 6+6 = 12 lanes (leaving cores for zygotes & kernel workers).
        // - Medium headroom (>= 50% and <= 12 GiB used): 4+4 = 8 lanes.
        // - Tight headroom (> 12 GiB used or < 50% avail): 2+2 = 4 lanes + 14 GiB used ceiling.
        let mut p2 = MachineLanePool::open(dir.clone(), 8, 16, total);
        let t1 = t0 + POOL_BUILD_POLL;
        assert_eq!(p1.active_builds(t1), 2);
        assert_eq!(p2.active_builds(t1), 2);
        let eff_high = MachineLanePool::effective_slots(8, 16, total, 2, 24 * gib);
        assert_eq!(eff_high, 12);
        assert_eq!(MachineLanePool::fair_share(eff_high, 2), 6);
        // On an 8-core machine, high headroom stays bounded at 8 total (4+4).
        assert_eq!(MachineLanePool::effective_slots(8, 8, total, 2, 24 * gib), 8);
        let eff_mid = MachineLanePool::effective_slots(8, 16, total, 2, 21 * gib);
        assert_eq!(eff_mid, 8);
        assert_eq!(MachineLanePool::fair_share(eff_mid, 2), 4);
        let eff_tight = MachineLanePool::effective_slots(8, 16, total, 2, 18 * gib);
        assert_eq!(eff_tight, 4);
        assert_eq!(MachineLanePool::fair_share(eff_tight, 2), 2);
        assert_eq!(MachineLanePool::admission_margin(total, 2), total - CONCURRENT_USED_CEILING);

        // On a 64 GiB machine, absolute used-RAM thresholds (9 / 12 / 14 GiB) still throttle below stock's peak.
        let total64 = 64 * gib;
        assert_eq!(MachineLanePool::effective_slots(8, 16, total64, 2, 56 * gib), 12); // 8 GiB used -> 6+6
        assert_eq!(MachineLanePool::effective_slots(8, 16, total64, 2, 53 * gib), 8);  // 11 GiB used -> 4+4
        assert_eq!(MachineLanePool::effective_slots(8, 16, total64, 2, 50 * gib), 4);  // 14 GiB used -> 2+2
        assert_eq!(MachineLanePool::admission_margin(total64, 2), total64 - CONCURRENT_USED_CEILING);

        // Under medium headroom (eff_mid = 8), two builds take 4 slots each; a 9th fails until one drops.
        let mut s1: Vec<PoolSlot> = (0..4).map(|_| p1.try_acquire_slot(eff_mid).expect("p1 slot")).collect();
        let s2: Vec<PoolSlot> = (0..4).map(|_| p2.try_acquire_slot(eff_mid).expect("p2 slot")).collect();
        assert!(p1.try_acquire_slot(eff_mid).is_none());
        assert!(p2.try_acquire_slot(eff_mid).is_none());
        drop(s1.pop());
        let reclaimed = p2.try_acquire_slot(eff_mid);
        assert!(reclaimed.is_some());
        drop(reclaimed);
        drop(s1);
        drop(s2);

        // Third concurrent build keeps >= 1 lane per build even under tight memory.
        let mut p3 = MachineLanePool::open(dir.clone(), 8, 16, total);
        let t2 = t1 + POOL_BUILD_POLL;
        assert_eq!(p1.active_builds(t2), 3);
        assert_eq!(p3.active_builds(t2), 3);
        let eff_3_tight = MachineLanePool::effective_slots(8, 16, total, 3, 12 * gib);
        assert_eq!(eff_3_tight, 4);
        assert_eq!(MachineLanePool::fair_share(eff_3_tight, 3), 2);

        // Once sibling builds exit, the remaining build returns to solo mode.
        drop(p2);
        drop(p3);
        let t3 = t2 + POOL_BUILD_POLL;
        assert_eq!(p1.active_builds(t3), 1);
        let all8: Vec<PoolSlot> = (0..8).map(|_| p1.try_acquire_slot(8).expect("solo slot")).collect();
        assert_eq!(all8.len(), 8);
        assert!(p1.try_acquire_slot(8).is_none());
        drop(all8);
        drop(p1);
        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn decide_loop_wait_drains_finished_lanes_nonblockingly_when_install_paused() {
        // When `install()` paused because a running lane finished, poll with timeout 0 instead of skipping `poll_fds`
        // so the lane's `done` pipe is drained and `lane_modules` cleared before the next install pass.
        assert_eq!(decide_loop_wait(true, true, false, true, false, false), LoopWaitAction::PollNow);
        assert_eq!(decide_loop_wait(true, true, false, false, true, false), LoopWaitAction::PollNow);
        // With no running/leaving lanes (e.g. deferred cached modules or repacks), continue immediately.
        assert_eq!(decide_loop_wait(true, true, false, false, false, false), LoopWaitAction::ContinueImmediately);
        assert_eq!(decide_loop_wait(true, true, false, false, false, true), LoopWaitAction::ContinueImmediately);
        // Normal exit when nothing is paused, running, leaving, or repacking.
        assert_eq!(decide_loop_wait(false, true, false, false, false, false), LoopWaitAction::Finish);
        // Blocking/timed poll when not continuing immediately.
        assert_eq!(decide_loop_wait(false, true, false, true, false, false), LoopWaitAction::PollWait);
        assert_eq!(decide_loop_wait(false, true, true, true, false, false), LoopWaitAction::PollWait);
        // Held-back or no idle lanes still poll instead of spinning.
        assert_eq!(decide_loop_wait(true, true, true, true, false, false), LoopWaitAction::PollWait);
        assert_eq!(decide_loop_wait(true, false, false, true, false, false), LoopWaitAction::PollWait);
    }
}
