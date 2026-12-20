//! User-mode instructions retired by the calling thread (`perf_event_open`),
//! counted as `bench/term-elab/instructions.c` counts stock Lean's, and the user and kernel cycles it spends: the
//! build's speed number weighs its work in cycles. Every counter reads how long it ran: one the kernel time-shared
//! with others undercounts, and [`multiplexed`] reports it.
use std::cell::{Cell, RefCell};
use std::os::fd::{AsRawFd, FromRawFd, OwnedFd};

enum CounterSlot {
    Unopened,
    Unavailable,
    Open(OwnedFd),
}

impl CounterSlot {
    fn read_or_open(&mut self, scope: Scope, event: Event) -> u64 {
        if matches!(self, Self::Unopened) {
            *self = match open_event(scope, event) {
                Some(fd) => Self::Open(fd),
                None => Self::Unavailable,
            };
        }
        match self {
            Self::Open(fd) => read_fd(fd.as_raw_fd()),
            _ => 0,
        }
    }
}

thread_local! {
    static FD: RefCell<CounterSlot> = const { RefCell::new(CounterSlot::Unopened) };
    /// A counter that also takes in the threads this one starts, once they end.
    static FD_THREADS: RefCell<CounterSlot> = const { RefCell::new(CounterSlot::Unopened) };
    /// Instructions of excluded spans so far, and the depth of the running ones.
    static EXCLUDED: Cell<u64> = const { Cell::new(0) };
    static EXCLUDING: Cell<u32> = const { Cell::new(0) };
    static BACKGROUND: Cell<u64> = const { Cell::new(0) };
    static BACKGROUND_CPU: Cell<[u64; 2]> = const { Cell::new([0; 2]) };
    static UNCHARGED: Cell<u64> = const { Cell::new(0) };
    static TOOLS: Cell<u64> = const { Cell::new(0) };
    static TOOLS_CYCLES: Cell<u64> = const { Cell::new(0) };
    static TOOLS_CPU: Cell<[u64; 2]> = const { Cell::new([0; 2]) };
    static CYCLES_THREADS: RefCell<CounterSlot> = const { RefCell::new(CounterSlot::Unopened) };
    static BACKGROUND_CYCLES: Cell<u64> = const { Cell::new(0) };
}

static MULTIPLEXED: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);
static ENABLED: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(true);

/// Disable hardware perf counter opens/reads and `getrusage` polling for non-profiled user builds.
pub fn disable() { ENABLED.store(false, std::sync::atomic::Ordering::Relaxed); }

/// Whether instruction/cycle counters are active.
#[inline(always)]
pub fn enabled() -> bool { ENABLED.load(std::sync::atomic::Ordering::Relaxed) }

/// Whether a counter read so far ran for less time than it was enabled: the processor's counters were time-shared, and
/// counts undercount.
pub fn multiplexed() -> bool { MULTIPLEXED.load(std::sync::atomic::Ordering::Relaxed) }

/// In a forked process: the inherited counters count the parent's thread, so this thread counts afresh from here.
pub fn after_fork() {
    for fd in [&FD, &FD_THREADS, &CYCLES_THREADS] {
        fd.with_borrow_mut(|slot| *slot = CounterSlot::Unopened);
    }
    for total in [&EXCLUDED, &BACKGROUND, &UNCHARGED, &TOOLS, &TOOLS_CYCLES, &BACKGROUND_CYCLES] { total.set(0); }
    EXCLUDING.set(0);
    BACKGROUND_CPU.set([0; 2]);
    TOOLS_CPU.set([0; 2]);
}

#[derive(Clone, Copy)]
enum Scope { Thread, Threads, ProcessTree }

/// User-mode instructions, or user and kernel cycles.
#[derive(Clone, Copy)]
enum Event { Instructions, Cycles }

fn open(scope: Scope) -> Option<OwnedFd> { open_event(scope, Event::Instructions) }

fn open_event(scope: Scope, event: Event) -> Option<OwnedFd> {
    let scope = match scope {
        Scope::Thread => leap_sys::perf::EventScope::Thread,
        Scope::Threads => leap_sys::perf::EventScope::Threads,
        Scope::ProcessTree => leap_sys::perf::EventScope::ProcessTree,
    };
    let event = match event {
        Event::Instructions => leap_sys::perf::EventKind::Instructions,
        Event::Cycles => leap_sys::perf::EventKind::Cycles,
    };
    leap_sys::perf::open_event(scope, event)
}

/// Instructions retired in user mode by this thread since the first call (0 if unavailable), without those of
/// excluded spans.
pub fn count() -> u64 {
    raw() - EXCLUDED.get()
}

/// Run `f` with its instructions excluded from [`count`]: work stock Lean does when it imports an environment
/// (building environment extension states), which the meta layer does on first use. Returns `f`'s result
/// and the instructions excluded.
pub fn excluding<T>(f: impl FnOnce() -> T) -> (T, u64) {
    if !enabled() { return (f(), 0); }
    let outer = EXCLUDING.get() == 0;
    EXCLUDING.set(EXCLUDING.get() + 1);
    let a = raw();
    let r = f();
    let d = raw() - a;
    EXCLUDING.set(EXCLUDING.get() - 1);
    if outer {
        EXCLUDED.set(EXCLUDED.get() + d);
    }
    (r, if outer { d } else { 0 })
}

/// Instructions retired in user mode by this thread and the threads it started and that have ended, since the
/// first call (0 if unavailable).
pub fn count_with_threads() -> u64 {
    if !enabled() { return 0; }
    FD_THREADS.with(|f| f.borrow_mut().read_or_open(Scope::Threads, Event::Instructions))
}

/// User and kernel cycles of this thread and the threads it started and that have ended, since the first call.
pub fn cycles_with_threads() -> u64 {
    if !enabled() { return 0; }
    CYCLES_THREADS.with(|f| f.borrow_mut().read_or_open(Scope::Threads, Event::Cycles))
}

/// Cycles reported by the build's checker process.
pub fn background_cycles() -> u64 { BACKGROUND_CYCLES.get() }

pub fn set_background_cycles(value: u64) { BACKGROUND_CYCLES.set(value); }

/// The cycles of the build thread, its checker threads, its separate kernel process and the native compiler's tools.
pub fn cycles_with_workers() -> u64 { cycles_with_threads() + background_cycles() + tools_cycles() }

/// Inherited instruction and cycle counters, including children that exec. Open them before starting any workers.
/// Sampling after joining them includes work performed by all of their descendants. Each takes one of the processor's
/// few counters in every thread it is inherited by, so only short-lived trees (a native compiler's) count this way.
pub struct ProcessTree(Option<OwnedFd>, Option<OwnedFd>);

impl ProcessTree {
    pub fn start() -> Self {
        if !enabled() { return Self(None, None); }
        Self(open(Scope::ProcessTree), open_event(Scope::ProcessTree, Event::Cycles))
    }

    pub fn count(&self) -> Option<u64> { self.0.as_ref().map(|fd| read_fd(fd.as_raw_fd())) }

    pub fn cycles(&self) -> Option<u64> { self.1.as_ref().map(|fd| read_fd(fd.as_raw_fd())) }
}

/// The user and kernel CPU time of this process, all its threads, in nanoseconds (getrusage): diagnostics beside the
/// instruction counts, which `trace.jsonl` records per unit and the speed number does not use. They take no hardware
/// counter: the build's instruction counters already use most of the processor's, and an event more makes the kernel
/// time-share them, which undercounts the instructions.
pub fn cpu_times() -> [u64; 2] { if !enabled() { return [0; 2]; } leap_sys::perf::rusage_nanos(false) }

/// The user and kernel CPU time of this process's children that ended and were waited for, in nanoseconds.
fn children_cpu_times() -> [u64; 2] { if !enabled() { return [0; 2]; } leap_sys::perf::rusage_nanos(true) }

/// [`cpu_times`] reported by the build's checker process.
pub fn background_cpu_times() -> [u64; 2] { BACKGROUND_CPU.get() }

pub fn set_background_cpu_times(value: [u64; 2]) { BACKGROUND_CPU.set(value); }

/// Instructions reported by the build's checker process, which the thread counter does not inherit: its latest total.
pub fn background() -> u64 { BACKGROUND.get() }

pub fn set_background(value: u64) { BACKGROUND.set(value); }

/// Instructions of the native compiler's tools this thread ran (opt, llc, the linker): processes of their own, which
/// the thread counter does not inherit. A total of its own, so that the checker process's reports, each its latest
/// total, do not replace it.
pub fn tools() -> u64 { TOOLS.get() }

/// User and kernel cycles of the native compiler's tools this thread ran, as [`tools`] counts their instructions.
pub fn tools_cycles() -> u64 { TOOLS_CYCLES.get() }

/// User and kernel CPU time of the native compiler's tools this thread ran, in nanoseconds, as [`tools`] counts their
/// instructions.
pub fn tools_cpu_times() -> [u64; 2] { TOOLS_CPU.get() }

/// Run `f`, which runs the native compiler's tools, charging their work to this thread's totals: their instructions
/// ([`tools`]), cycles ([`tools_cycles`]) and CPU time ([`tools_cpu_times`]), each without this thread's own. Returns
/// `f`'s result and its tools' instructions.
pub fn charged_tools<T>(f: impl FnOnce() -> T) -> (T, u64) {
    let tree = ProcessTree::start();
    let (own, own_cycles, children) = (raw(), cycles_with_threads(), children_cpu_times());
    let r = f();
    let instructions = tree.count().unwrap_or(0).saturating_sub(raw() - own);
    let cycles = tree.cycles().unwrap_or(0).saturating_sub(cycles_with_threads() - own_cycles);
    let (after, before) = (children_cpu_times(), TOOLS_CPU.get());
    TOOLS.set(TOOLS.get() + instructions);
    TOOLS_CYCLES.set(TOOLS_CYCLES.get() + cycles);
    TOOLS_CPU.set(std::array::from_fn(|i| before[i] + after[i].saturating_sub(children[i])));
    (r, instructions)
}

/// The build thread, its checker threads, its separate kernel process and the native compiler's tools, without
/// [`uncharged`] spans.
pub fn count_with_workers() -> u64 { count_with_threads() + background() + tools() - UNCHARGED.get() }

/// Run `f` without charging its instructions to [`count_with_workers`]: work a machine does once per content and
/// keeps (native code compiled for a module), which a build does or skips depending on what is cached. The span is
/// measured with the counter [`count_with_workers`] subtracts it from: another counter, time-shared differently, could
/// measure more than this one grew by.
pub fn uncharged<T>(f: impl FnOnce() -> T) -> T {
    if !enabled() { return f(); }
    let a = count_with_threads();
    let r = f();
    UNCHARGED.set(UNCHARGED.get() + (count_with_threads() - a));
    r
}

/// Instructions retired by this thread, including environment-extension preparation.
pub fn raw() -> u64 {
    if !enabled() { return 0; }
    FD.with(|f| f.borrow_mut().read_or_open(Scope::Thread, Event::Instructions))
}

fn read_fd(fd: i32) -> u64 {
    let Some((count, multiplexed)) = leap_sys::perf::read_event_fd(fd) else { return 0 };
    if multiplexed {
        MULTIPLEXED.store(true, std::sync::atomic::Ordering::Relaxed);
    }
    count
}

#[cfg(test)]
mod tests {
    use super::*;

    use std::fs::File;
    use std::io::Read;

    /// Kernel perf read format: count, time enabled and time running.
    fn read_counter(mut file: &File) -> [u64; 3] {
        let mut buf = [0u8; 24];
        file.read_exact(&mut buf).unwrap();
        std::array::from_fn(|i| u64::from_ne_bytes(buf[8 * i..8 * i + 8].try_into().unwrap()))
    }

    #[test]
    fn process_tree_counts_a_child_after_exec() {
        let tree = ProcessTree::start();
        let Some(start) = tree.count() else { return };
        let Some(fd) = open(Scope::Thread) else { return };
        let thread = File::from(fd);
        let parent = read_fd(thread.as_raw_fd());
        let status = std::process::Command::new("/bin/sh")
            .args(["-c", "i=0; while [ \"$i\" -lt 10000 ]; do i=$((i + 1)); done"])
            .status().unwrap();
        assert!(status.success());
        let own = read_fd(thread.as_raw_fd()) - parent;
        let total = tree.count().unwrap() - start;
        // Only these two counters matter. Other tests can set the global multiplexed flag.
        let tree_sample = read_counter(&File::from(tree.0.unwrap()));
        let thread_sample = read_counter(&thread);
        if tree_sample[2] < tree_sample[1] || thread_sample[2] < thread_sample[1] {
            eprintln!("time-shared counters: tree {tree_sample:?}, thread {thread_sample:?}");
            return;
        }
        assert!(total > own + 100_000, "{total} vs {own}, tree {tree_sample:?}, thread {thread_sample:?}");
    }

    #[test]
    fn counter_reads_match_libc_across_scheduling() {
        let Some(fd) = open(Scope::Thread) else { return };
        let file = File::from(fd);
        for i in 0..1000 {
            let before = read_counter(&file);
            let current = read_fd(file.as_raw_fd());
            let after = read_counter(&file);
            assert!(before[0] <= current && current <= after[0], "{before:?} <= {current} <= {after:?}");
            if i % 10 == 0 { std::thread::yield_now(); }
        }
        assert_eq!(read_fd(-1), 0);
    }
}
