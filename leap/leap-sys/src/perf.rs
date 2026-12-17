//! Instruction and cycle counters (`perf_event_open`) and process CPU times (`getrusage`).
use std::fs::File;
use std::io::Read;
use std::os::fd::{FromRawFd, OwnedFd};

/// Which threads or descendants a perf counter measures.
#[derive(Clone, Copy)]
pub enum EventScope {
    Thread,
    Threads,
    ProcessTree,
}

/// Hardware counter kind: user-mode instructions, or user and kernel cycles.
#[derive(Clone, Copy)]
pub enum EventKind {
    Instructions,
    Cycles,
}

/// Open a `perf_event_open` counter for `scope` and `event` with `PERF_FORMAT_TOTAL_TIME_ENABLED |
/// PERF_FORMAT_TOTAL_TIME_RUNNING` and `PERF_FLAG_FD_CLOEXEC`.
pub fn open_event(scope: EventScope, event: EventKind) -> Option<OwnedFd> {
    let mut attr = [0u8; 128];
    attr[0..4].copy_from_slice(&0u32.to_ne_bytes()); // PERF_TYPE_HARDWARE
    attr[4..8].copy_from_slice(&128u32.to_ne_bytes());
    let (config, exclude) = match event {
        EventKind::Instructions => (1u64, (1u64 << 5) | (1u64 << 6)), // PERF_COUNT_HW_INSTRUCTIONS, user mode
        EventKind::Cycles => (0, 1 << 6),                              // PERF_COUNT_HW_CPU_CYCLES, user + kernel
    };
    attr[8..16].copy_from_slice(&config.to_ne_bytes());
    attr[32..40].copy_from_slice(&3u64.to_ne_bytes()); // PERF_FORMAT_TOTAL_TIME_ENABLED | PERF_FORMAT_TOTAL_TIME_RUNNING
    let inherit = match scope {
        EventScope::Thread => 0,
        EventScope::Threads => (1u64 << 1) | (1u64 << 35),
        EventScope::ProcessTree => 1u64 << 1,
    };
    attr[40..48].copy_from_slice(&(exclude | inherit).to_ne_bytes());
    // SAFETY: `perf_event_open` reads `attr`, which outlives the call, and returns a fresh owned fd when >= 0.
    unsafe {
        let fd = libc::syscall(libc::SYS_perf_event_open, attr.as_ptr(), 0, -1, -1, 8) as i32; // PERF_FLAG_FD_CLOEXEC
        (fd >= 0).then(|| OwnedFd::from_raw_fd(fd))
    }
}

/// Read `(count, multiplexed)` from a counter opened by [`open_event`]. Returns `None` on short read or error.
pub fn read_event_fd(fd: i32) -> Option<(u64, bool)> {
    if fd < 0 {
        return None;
    }
    let mut v = [0u64; 3];
    // Perf reads need no pthread cancellation point. The libc read wrapper otherwise enables and
    // disables cancellation on every counter read once the process has created a thread.
    // SAFETY: SYS_read writes at most 24 bytes into `v`. The x86-64 instruction clobbers rcx/r11;
    // memory remains observable to the compiler because the kernel writes through the buffer pointer.
    #[cfg(target_arch = "x86_64")]
    let n: i64 = unsafe {
        let n;
        std::arch::asm!("syscall", inlateout("rax") libc::SYS_read => n,
            in("rdi") fd as i64, in("rsi") v.as_mut_ptr(), in("rdx") 24usize,
            lateout("rcx") _, lateout("r11") _, options(nostack));
        n
    };
    #[cfg(not(target_arch = "x86_64"))]
    let n = unsafe { libc::syscall(libc::SYS_read, fd, v.as_mut_ptr(), 24usize) };
    if n != 24 {
        return None;
    }
    Some((v[0], v[2] < v[1]))
}

/// User and kernel CPU time in nanoseconds for this process (`children == false`) or its reaped children
/// (`children == true`), via `getrusage`.
pub fn rusage_nanos(children: bool) -> [u64; 2] {
    let who = if children { libc::RUSAGE_CHILDREN } else { libc::RUSAGE_SELF };
    let mut usage = std::mem::MaybeUninit::<libc::rusage>::zeroed();
    // SAFETY: `getrusage` writes `usage`; when it returns 0, `usage` is initialized.
    let usage = unsafe {
        if libc::getrusage(who, usage.as_mut_ptr()) != 0 {
            return [0; 2];
        }
        usage.assume_init()
    };
    let nanos = |t: libc::timeval| t.tv_sec as u64 * 1_000_000_000 + t.tv_usec as u64 * 1_000;
    [nanos(usage.ru_utime), nanos(usage.ru_stime)]
}

/// A user-mode instruction counter of this thread and the processes it spawns after opening it, with this
/// thread's own count at the start, to tell the children's apart.
pub struct Counter {
    file: Option<File>,
    own_start: u64,
}

fn perf_open(inherit: bool) -> Option<File> {
    let mut attr = [0u8; 128];
    attr[4..8].copy_from_slice(&128u32.to_ne_bytes());
    attr[8..16].copy_from_slice(&1u64.to_ne_bytes()); // PERF_COUNT_HW_INSTRUCTIONS
    // exclude_kernel, exclude_hv, and inherit.
    let mut flags = (1u64 << 5) | (1u64 << 6);
    if inherit {
        flags |= 1 << 1;
    }
    attr[40..48].copy_from_slice(&flags.to_ne_bytes());
    // SAFETY: a `perf_event_attr` of its declared size, for this thread on any CPU, with no group; returns a fresh owned fd when >= 0.
    unsafe {
        let fd = libc::syscall(libc::SYS_perf_event_open, attr.as_ptr(), 0, -1, -1, 0) as i32;
        (fd >= 0).then(|| File::from_raw_fd(fd))
    }
}
fn perf_read(file: Option<&File>) -> u64 {
    let Some(mut f) = file else { return 0 };
    let mut buf = [0u8; 8];
    if f.read(&mut buf).ok() == Some(8) { u64::from_ne_bytes(buf) } else { 0 }
}
thread_local! {
    static OWN: Option<File> = perf_open(false);
}
fn own_count() -> u64 {
    OWN.with(|f| perf_read(f.as_ref()))
}
impl Counter {
    pub fn start() -> Counter {
        Counter { file: perf_open(true), own_start: own_count() }
    }
    /// The children's instructions so far.
    pub fn children(&self) -> u64 {
        let all = perf_read(self.file.as_ref());
        let own = own_count() - self.own_start;
        all.saturating_sub(own)
    }
    pub fn close(self) -> u64 {
        self.children()
    }
}
