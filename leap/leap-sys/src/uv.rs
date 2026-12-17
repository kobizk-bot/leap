//! The part of libuv 1.48's interface the runtime uses. Handles and requests are opaque: their memory comes from
//! `malloc` of `uv_handle_size`/`uv_req_size`, their user data through the `get_data`/`set_data` accessors.
#![allow(non_camel_case_types)]
use libc::{addrinfo, c_char, c_int, c_uint, c_void, size_t, sockaddr, sockaddr_in, sockaddr_in6, ssize_t};

pub type uv_loop_t = c_void;
pub type uv_handle_t = c_void;
pub type uv_req_t = c_void;
pub type uv_stream_t = c_void;

// `uv_handle_type`.
pub const UV_TCP: c_int = 12;
pub const UV_ASYNC: i32 = 1;
pub const UV_TIMER: c_int = 13;
pub const UV_UDP: c_int = 15;
pub const UV_SIGNAL: c_int = 16;
// `uv_req_type`.
pub const UV_CONNECT: c_int = 2;
pub const UV_WRITE: c_int = 3;
pub const UV_SHUTDOWN: c_int = 4;
pub const UV_UDP_SEND: c_int = 5;
pub const UV_GETADDRINFO: c_int = 8;
pub const UV_GETNAMEINFO: c_int = 9;
// `uv_run_mode`.
pub const UV_RUN_ONCE: c_int = 1;
pub const UV_RUN_NOWAIT: c_int = 2;
// `uv_loop_option`.
pub const UV_LOOP_BLOCK_SIGNAL: c_int = 0;
pub const UV_METRICS_IDLE_TIME: c_int = 1;
// Error codes beyond the negated `errno` values.
pub const UV_EOF: c_int = -4095;
pub const UV_ENOBUFS: c_int = -libc::ENOBUFS;
pub const UV_EAGAIN: c_int = -libc::EAGAIN;
pub const UV_ECANCELED: c_int = -libc::ECANCELED;
// `uv_udp_flags`.
pub const UV_UDP_PARTIAL: c_uint = 2;
// `uv_membership`.
pub const UV_LEAVE_GROUP: c_int = 0;
pub const UV_JOIN_GROUP: c_int = 1;

#[repr(C)]
pub struct uv_buf_t {
    pub base: *mut c_char,
    pub len: size_t,
}

#[repr(C)]
pub struct uv_cpu_times_s {
    pub user: u64,
    pub nice: u64,
    pub sys: u64,
    pub idle: u64,
    pub irq: u64,
}

#[repr(C)]
pub struct uv_cpu_info_t {
    pub model: *mut c_char,
    pub speed: c_int,
    pub cpu_times: uv_cpu_times_s,
}

#[repr(C)]
pub union uv_sockaddr_in {
    pub v4: sockaddr_in,
    pub v6: sockaddr_in6,
}

#[repr(C)]
pub struct uv_interface_address_t {
    pub name: *mut c_char,
    pub phys_addr: [c_char; 6],
    pub is_internal: c_int,
    pub address: uv_sockaddr_in,
    pub netmask: uv_sockaddr_in,
}

#[repr(C)]
pub struct uv_passwd_t {
    pub username: *mut c_char,
    pub uid: libc::c_ulong,
    pub gid: libc::c_ulong,
    pub shell: *mut c_char,
    pub homedir: *mut c_char,
}

#[repr(C)]
pub struct uv_group_t {
    pub groupname: *mut c_char,
    pub gid: libc::c_ulong,
    pub members: *mut *mut c_char,
}

#[repr(C)]
pub struct uv_utsname_t {
    pub sysname: [c_char; 256],
    pub release: [c_char; 256],
    pub version: [c_char; 256],
    pub machine: [c_char; 256],
}

#[repr(C)]
pub struct uv_timeval_t {
    pub tv_sec: libc::c_long,
    pub tv_usec: libc::c_long,
}

#[repr(C)]
pub struct uv_rusage_t {
    pub ru_utime: uv_timeval_t,
    pub ru_stime: uv_timeval_t,
    pub ru_maxrss: u64,
    pub ru_ixrss: u64,
    pub ru_idrss: u64,
    pub ru_isrss: u64,
    pub ru_minflt: u64,
    pub ru_majflt: u64,
    pub ru_nswap: u64,
    pub ru_inblock: u64,
    pub ru_oublock: u64,
    pub ru_msgsnd: u64,
    pub ru_msgrcv: u64,
    pub ru_nsignals: u64,
    pub ru_nvcsw: u64,
    pub ru_nivcsw: u64,
}

pub type uv_close_cb = extern "C" fn(*mut uv_handle_t);
pub type uv_timer_cb = extern "C" fn(*mut uv_handle_t);
pub type uv_async_cb = extern "C" fn(*mut uv_handle_t);
pub type uv_signal_cb = extern "C" fn(*mut uv_handle_t, c_int);
pub type uv_getaddrinfo_cb = extern "C" fn(*mut uv_req_t, c_int, *mut addrinfo);
pub type uv_getnameinfo_cb = extern "C" fn(*mut uv_req_t, c_int, *const c_char, *const c_char);
pub type uv_alloc_cb = extern "C" fn(*mut uv_handle_t, size_t, *mut uv_buf_t);
pub type uv_read_cb = extern "C" fn(*mut uv_stream_t, ssize_t, *const uv_buf_t);
pub type uv_write_cb = extern "C" fn(*mut uv_req_t, c_int);
pub type uv_connect_cb = extern "C" fn(*mut uv_req_t, c_int);
pub type uv_shutdown_cb = extern "C" fn(*mut uv_req_t, c_int);
pub type uv_connection_cb = extern "C" fn(*mut uv_stream_t, c_int);
pub type uv_udp_send_cb = extern "C" fn(*mut uv_req_t, c_int);
pub type uv_udp_recv_cb = extern "C" fn(*mut uv_handle_t, ssize_t, *const uv_buf_t, *const sockaddr, c_uint);

unsafe extern "C" {
    pub safe fn uv_version() -> c_uint;
    pub fn uv_strerror(err: c_int) -> *const c_char;
    pub safe fn uv_loop_size() -> usize;
    pub fn uv_loop_init(l: *mut uv_loop_t) -> c_int;
    pub fn uv_update_time(l: *mut uv_loop_t);
    pub fn uv_run(l: *mut uv_loop_t, mode: c_int) -> c_int;
    pub fn uv_loop_alive(l: *const uv_loop_t) -> c_int;
    pub fn uv_loop_configure(l: *mut uv_loop_t, option: c_int, ...) -> c_int;
    pub safe fn uv_handle_size(t: c_int) -> size_t;
    pub safe fn uv_req_size(t: c_int) -> size_t;
    pub fn uv_close(h: *mut uv_handle_t, cb: Option<uv_close_cb>);
    pub fn uv_async_init(l: *mut uv_loop_t, h: *mut uv_handle_t, cb: uv_async_cb) -> c_int;
    pub fn uv_async_send(h: *mut uv_handle_t) -> c_int;
    pub fn uv_is_closing(h: *const uv_handle_t) -> c_int;
    pub fn uv_handle_get_data(h: *const uv_handle_t) -> *mut c_void;
    pub fn uv_handle_set_data(h: *mut uv_handle_t, data: *mut c_void);
    pub fn uv_req_get_data(r: *const uv_req_t) -> *mut c_void;
    pub fn uv_req_set_data(r: *mut uv_req_t, data: *mut c_void);

    pub fn uv_timer_init(l: *mut uv_loop_t, h: *mut uv_handle_t) -> c_int;
    pub fn uv_timer_start(h: *mut uv_handle_t, cb: uv_timer_cb, timeout: u64, repeat: u64) -> c_int;
    pub fn uv_timer_stop(h: *mut uv_handle_t) -> c_int;

    pub fn uv_signal_init(l: *mut uv_loop_t, h: *mut uv_handle_t) -> c_int;
    pub fn uv_signal_start(h: *mut uv_handle_t, cb: uv_signal_cb, signum: c_int) -> c_int;
    pub fn uv_signal_start_oneshot(h: *mut uv_handle_t, cb: uv_signal_cb, signum: c_int) -> c_int;
    pub fn uv_signal_stop(h: *mut uv_handle_t) -> c_int;

    pub fn uv_getaddrinfo(l: *mut uv_loop_t, req: *mut uv_req_t, cb: uv_getaddrinfo_cb, node: *const c_char, service: *const c_char, hints: *const addrinfo) -> c_int;
    pub fn uv_freeaddrinfo(ai: *mut addrinfo);
    pub fn uv_getnameinfo(l: *mut uv_loop_t, req: *mut uv_req_t, cb: uv_getnameinfo_cb, addr: *const sockaddr, flags: c_int) -> c_int;

    pub fn uv_interface_addresses(addresses: *mut *mut uv_interface_address_t, count: *mut c_int) -> c_int;
    pub fn uv_free_interface_addresses(addresses: *mut uv_interface_address_t, count: c_int);

    pub fn uv_tcp_init(l: *mut uv_loop_t, h: *mut uv_handle_t) -> c_int;
    pub fn uv_tcp_bind(h: *mut uv_handle_t, addr: *const sockaddr, flags: c_uint) -> c_int;
    pub fn uv_tcp_connect(req: *mut uv_req_t, h: *mut uv_handle_t, addr: *const sockaddr, cb: uv_connect_cb) -> c_int;
    pub fn uv_tcp_getsockname(h: *const uv_handle_t, name: *mut sockaddr, len: *mut c_int) -> c_int;
    pub fn uv_tcp_getpeername(h: *const uv_handle_t, name: *mut sockaddr, len: *mut c_int) -> c_int;
    pub fn uv_tcp_nodelay(h: *mut uv_handle_t, enable: c_int) -> c_int;
    pub fn uv_tcp_keepalive(h: *mut uv_handle_t, enable: c_int, delay: c_uint) -> c_int;
    pub fn uv_listen(s: *mut uv_stream_t, backlog: c_int, cb: uv_connection_cb) -> c_int;
    pub fn uv_accept(server: *mut uv_stream_t, client: *mut uv_stream_t) -> c_int;
    pub fn uv_read_start(s: *mut uv_stream_t, alloc: uv_alloc_cb, read: uv_read_cb) -> c_int;
    pub fn uv_read_stop(s: *mut uv_stream_t) -> c_int;
    pub fn uv_write(req: *mut uv_req_t, s: *mut uv_stream_t, bufs: *const uv_buf_t, n: c_uint, cb: uv_write_cb) -> c_int;
    pub fn uv_try_write(s: *mut uv_stream_t, bufs: *const uv_buf_t, n: c_uint) -> c_int;
    pub fn uv_shutdown(req: *mut uv_req_t, s: *mut uv_stream_t, cb: uv_shutdown_cb) -> c_int;

    pub fn uv_udp_init(l: *mut uv_loop_t, h: *mut uv_handle_t) -> c_int;
    pub fn uv_udp_bind(h: *mut uv_handle_t, addr: *const sockaddr, flags: c_uint) -> c_int;
    pub fn uv_udp_connect(h: *mut uv_handle_t, addr: *const sockaddr) -> c_int;
    pub fn uv_udp_getsockname(h: *const uv_handle_t, name: *mut sockaddr, len: *mut c_int) -> c_int;
    pub fn uv_udp_getpeername(h: *const uv_handle_t, name: *mut sockaddr, len: *mut c_int) -> c_int;
    pub fn uv_udp_send(req: *mut uv_req_t, h: *mut uv_handle_t, bufs: *const uv_buf_t, n: c_uint, addr: *const sockaddr, cb: uv_udp_send_cb) -> c_int;
    pub fn uv_udp_recv_start(h: *mut uv_handle_t, alloc: uv_alloc_cb, recv: uv_udp_recv_cb) -> c_int;
    pub fn uv_udp_recv_stop(h: *mut uv_handle_t) -> c_int;
    pub fn uv_udp_set_broadcast(h: *mut uv_handle_t, on: c_int) -> c_int;
    pub fn uv_udp_set_ttl(h: *mut uv_handle_t, ttl: c_int) -> c_int;
    pub fn uv_udp_set_multicast_loop(h: *mut uv_handle_t, on: c_int) -> c_int;
    pub fn uv_udp_set_multicast_ttl(h: *mut uv_handle_t, ttl: c_int) -> c_int;
    pub fn uv_udp_set_multicast_interface(h: *mut uv_handle_t, interface_addr: *const c_char) -> c_int;
    pub fn uv_udp_set_membership(h: *mut uv_handle_t, multicast_addr: *const c_char, interface_addr: *const c_char, membership: c_int) -> c_int;

    pub fn uv_uptime(uptime: *mut f64) -> c_int;
    pub fn uv_cpu_info(info: *mut *mut uv_cpu_info_t, count: *mut c_int) -> c_int;
    pub fn uv_free_cpu_info(info: *mut uv_cpu_info_t, count: c_int);
    pub safe fn uv_get_free_memory() -> u64;
    pub safe fn uv_get_total_memory() -> u64;
    pub safe fn uv_get_constrained_memory() -> u64;
    pub safe fn uv_get_available_memory() -> u64;
    pub safe fn uv_hrtime() -> u64;
    pub fn uv_getrusage(rusage: *mut uv_rusage_t) -> c_int;
    pub fn uv_random(l: *mut uv_loop_t, req: *mut uv_req_t, buf: *mut c_void, len: size_t, flags: c_uint, cb: *const c_void) -> c_int;
    pub fn uv_get_process_title(buffer: *mut c_char, size: size_t) -> c_int;
    pub fn uv_set_process_title(title: *const c_char) -> c_int;
    pub fn uv_os_homedir(buffer: *mut c_char, size: *mut size_t) -> c_int;
    pub fn uv_os_tmpdir(buffer: *mut c_char, size: *mut size_t) -> c_int;
    pub fn uv_os_get_passwd(pwd: *mut uv_passwd_t) -> c_int;
    pub fn uv_os_free_passwd(pwd: *mut uv_passwd_t);
    pub fn uv_os_get_group(group: *mut uv_group_t, gid: libc::uid_t) -> c_int;
    pub fn uv_os_free_group(group: *mut uv_group_t);
    pub safe fn uv_os_getppid() -> libc::pid_t;
    pub fn uv_os_getpriority(pid: libc::pid_t, priority: *mut c_int) -> c_int;
    pub safe fn uv_os_setpriority(pid: libc::pid_t, priority: c_int) -> c_int;
    pub fn uv_os_setenv(name: *const c_char, value: *const c_char) -> c_int;
    pub fn uv_os_unsetenv(name: *const c_char) -> c_int;
    pub fn uv_os_gethostname(buffer: *mut c_char, size: *mut size_t) -> c_int;
    pub fn uv_os_uname(buffer: *mut uv_utsname_t) -> c_int;
}

// The safe interface: the runtime reaches libuv only through what follows, which keeps the invariants the
// calls above need. A `UvHandle` or `Req` exists only as made here; a pointer a callback receives is taken as libuv's.

use libc::{in6_addr, in_addr, sockaddr_storage, AF_INET, AF_INET6};
use std::cell::Cell;
use std::ffi::{CStr, CString};
use std::marker::PhantomData;

thread_local! {
    /// The thread's event loop, once an operation of this module has used it (null before).
    static LOOP: Cell<*mut uv_loop_t> = const { Cell::new(std::ptr::null_mut()) };
}

/// Whether this thread's event loop exists: an operation of this module has used it.
pub fn used() -> bool { !LOOP.with(|l| l.get()).is_null() }

/// The thread's event loop, made on first use. It lives as long as the process: its handles' memory is the runtime's.
pub fn uv_loop() -> *mut uv_loop_t {
    LOOP.with(|l| {
        if l.get().is_null() {
            // SAFETY: zeroed memory of libuv's loop size and alignment, initialized by libuv before any use.
            let p = unsafe {
                let p = std::alloc::alloc_zeroed(std::alloc::Layout::from_size_align(uv_loop_size(), 16).unwrap()) as *mut uv_loop_t;
                assert!(!p.is_null() && uv_loop_init(p) == 0, "libuv loop initialization");
                p
            };
            l.set(p);
        }
        l.get()
    })
}

/// Whether the thread's loop exists and has active handles or requests.
pub fn loop_alive() -> bool {
    // SAFETY: the thread's loop.
    used() && unsafe { uv_loop_alive(uv_loop()) } != 0
}

/// `uv_loop_configure` of the thread's loop: idle-time metrics, and blocking `SIGPROF`.
pub fn loop_configure(accumulate_idle_time: bool, block_sigprof: bool) -> i32 {
    // SAFETY: the thread's loop, with each option's arguments.
    unsafe {
        if accumulate_idle_time {
            let r = uv_loop_configure(uv_loop(), UV_METRICS_IDLE_TIME);
            if r != 0 { return r; }
        }
        if block_sigprof { uv_loop_configure(uv_loop(), UV_LOOP_BLOCK_SIGNAL, libc::SIGPROF) } else { 0 }
    }
}

/// Notify the async handle at `address` ([`UvHandle::addr`]), from any thread: its loop keeps the handle until it
/// delivers the notification.
pub fn async_send(address: usize) -> i32 {
    // SAFETY: an async handle, live until its notification is delivered.
    unsafe { uv_async_send(address as *mut uv_handle_t) }
}

/// Update the thread's loop's clock.
pub fn update_time() {
    // SAFETY: the thread's loop.
    unsafe { uv_update_time(uv_loop()) }
}

/// Run the thread's loop once in `mode` (`UV_RUN_ONCE` or `UV_RUN_NOWAIT`).
pub fn run_loop(mode: c_int) {
    // SAFETY: the thread's loop.
    unsafe { uv_run(uv_loop(), mode) };
}

/// libuv's text for error `code`.
pub fn strerror(code: i32) -> String {
    // SAFETY: libuv's static NUL-terminated text.
    unsafe { CStr::from_ptr(uv_strerror(code)) }.to_string_lossy().into_owned()
}

/// libuv's version, `major << 16 | minor << 8 | patch`.
pub fn version() -> u32 { uv_version() }

/// A libuv handle initialized on the thread's loop, closed (and its memory freed) by [`UvHandle::close`]. Its owner
/// closes it once, after which no copy is used: a handle's state ([`UvState`]) closes its handle when released.
#[derive(Clone, Copy)]
pub struct UvHandle(*mut uv_handle_t);

enum HandleInit {
    Plain(unsafe extern "C" fn(*mut uv_loop_t, *mut uv_handle_t) -> c_int),
    Async(uv_async_cb),
}

impl UvHandle {
    /// A new handle of type `t` initialized on the thread's loop, or libuv's error.
    fn new(t: c_int, init: HandleInit) -> Result<Self, i32> {
        // SAFETY: memory of the handle type's size, initialized by libuv, or freed when init fails.
        unsafe {
            let h = libc::malloc(uv_handle_size(t));
            let r = match init {
                HandleInit::Plain(f) => f(uv_loop(), h),
                HandleInit::Async(cb) => uv_async_init(uv_loop(), h, cb),
            };
            if r != 0 {
                libc::free(h);
                return Err(r);
            }
            Ok(UvHandle(h))
        }
    }
    pub fn timer() -> Result<Self, i32> { Self::new(UV_TIMER, HandleInit::Plain(uv_timer_init)) }
    pub fn signal() -> Result<Self, i32> { Self::new(UV_SIGNAL, HandleInit::Plain(uv_signal_init)) }
    pub fn tcp() -> Result<Self, i32> { Self::new(UV_TCP, HandleInit::Plain(uv_tcp_init)) }
    pub fn udp() -> Result<Self, i32> { Self::new(UV_UDP, HandleInit::Plain(uv_udp_init)) }

    /// An async handle on the thread's loop whose `cb` runs when another thread sends it a notification
    /// ([`async_send`]), or libuv's error.
    pub fn async_handle(cb: uv_async_cb) -> Result<Self, i32> {
        Self::new(UV_ASYNC, HandleInit::Async(cb))
    }

    /// The handle libuv passes a callback of a handle made here.
    pub fn of_callback(h: *mut uv_handle_t) -> Self { UvHandle(h) }

    /// The handle's address, to send it a notification from another thread ([`async_send`]).
    pub fn addr(self) -> usize { self.0 as usize }

    /// Give the handle `data`, which its callbacks read back with [`UvHandle::data`].
    pub fn set_data(self, data: *mut c_void) {
        // SAFETY: a live handle.
        unsafe { uv_handle_set_data(self.0, data) }
    }
    /// The data the handle was given.
    pub fn data(self) -> *mut c_void {
        // SAFETY: a live handle.
        unsafe { uv_handle_get_data(self.0) }
    }

    /// Close the handle, its memory freed once closed.
    pub fn close(self) {
        extern "C" fn free(h: *mut uv_handle_t) {
            // SAFETY: a closed handle's memory, from `malloc`.
            unsafe { libc::free(h) }
        }
        // SAFETY: a live handle, closed once.
        unsafe { uv_close(self.0, Some(free)) }
    }

    /// Start the timer against the current clock, including after time spent running Lean between polls.
    pub fn timer_start(self, cb: uv_timer_cb, timeout: u64, repeat: u64) -> i32 {
        // SAFETY: the thread's loop and a timer handle.
        unsafe {
            uv_update_time(uv_loop());
            uv_timer_start(self.0, cb, timeout, repeat)
        }
    }
    fn stop(self, f: unsafe extern "C" fn(*mut uv_handle_t) -> c_int) -> i32 {
        // SAFETY: a live handle of the kind `f` accepts.
        unsafe { f(self.0) }
    }
    fn set_int(self, f: unsafe extern "C" fn(*mut uv_handle_t, c_int) -> c_int, v: c_int) -> i32 {
        // SAFETY: a live handle of the kind `f` accepts.
        unsafe { f(self.0, v) }
    }
    pub fn timer_stop(self) -> i32 { self.stop(uv_timer_stop) }
    pub fn signal_start(self, cb: uv_signal_cb, signum: i32, oneshot: bool) -> i32 {
        // SAFETY: a signal handle.
        unsafe { if oneshot { uv_signal_start_oneshot(self.0, cb, signum) } else { uv_signal_start(self.0, cb, signum) } }
    }
    pub fn signal_stop(self) -> i32 { self.stop(uv_signal_stop) }

    pub fn read_start(self, alloc: uv_alloc_cb, read: uv_read_cb) -> i32 {
        // SAFETY: a stream (TCP) handle.
        unsafe { uv_read_start(self.0, alloc, read) }
    }
    pub fn read_stop(self) -> i32 { self.stop(uv_read_stop) }
    pub fn listen(self, backlog: i32, cb: uv_connection_cb) -> i32 {
        // SAFETY: a stream (TCP) handle.
        unsafe { uv_listen(self.0, backlog, cb) }
    }
    /// Accept a connection of the listening handle into `client`, a fresh handle of the same type.
    pub fn accept(self, client: UvHandle) -> i32 {
        // SAFETY: two stream (TCP) handles.
        unsafe { uv_accept(self.0, client.0) }
    }
    pub fn tcp_bind(self, addr: &SockAddr) -> i32 {
        // SAFETY: a TCP handle and a socket address libuv reads.
        unsafe { uv_tcp_bind(self.0, addr.as_ptr(), 0) }
    }
    pub fn tcp_nodelay(self, enable: bool) -> i32 { self.set_int(uv_tcp_nodelay, enable as c_int) }
    pub fn tcp_keepalive(self, enable: i32, delay: u32) -> i32 {
        // SAFETY: a TCP handle.
        unsafe { uv_tcp_keepalive(self.0, enable, delay) }
    }
    pub fn tcp_peername(self) -> Result<SockAddr, i32> { name(self.0, uv_tcp_getpeername) }
    pub fn tcp_sockname(self) -> Result<SockAddr, i32> { name(self.0, uv_tcp_getsockname) }

    pub fn udp_bind(self, addr: &SockAddr, flags: u32) -> i32 {
        // SAFETY: a UDP handle and a socket address libuv reads.
        unsafe { uv_udp_bind(self.0, addr.as_ptr(), flags) }
    }
    pub fn udp_connect(self, addr: &SockAddr) -> i32 {
        // SAFETY: a UDP handle and a socket address libuv reads.
        unsafe { uv_udp_connect(self.0, addr.as_ptr()) }
    }
    pub fn udp_recv_start(self, alloc: uv_alloc_cb, recv: uv_udp_recv_cb) -> i32 {
        // SAFETY: a UDP handle.
        unsafe { uv_udp_recv_start(self.0, alloc, recv) }
    }
    pub fn udp_recv_stop(self) -> i32 { self.stop(uv_udp_recv_stop) }
    pub fn udp_peername(self) -> Result<SockAddr, i32> { name(self.0, uv_udp_getpeername) }
    pub fn udp_sockname(self) -> Result<SockAddr, i32> { name(self.0, uv_udp_getsockname) }
    pub fn udp_set_broadcast(self, on: bool) -> i32 { self.set_int(uv_udp_set_broadcast, on as c_int) }
    pub fn udp_set_ttl(self, ttl: i32) -> i32 { self.set_int(uv_udp_set_ttl, ttl) }
    pub fn udp_set_multicast_loop(self, on: bool) -> i32 { self.set_int(uv_udp_set_multicast_loop, on as c_int) }
    pub fn udp_set_multicast_ttl(self, ttl: i32) -> i32 { self.set_int(uv_udp_set_multicast_ttl, ttl) }
    pub fn udp_set_multicast_interface(self, interface: &CStr) -> i32 {
        // SAFETY: a UDP handle and a NUL-terminated address text.
        unsafe { uv_udp_set_multicast_interface(self.0, interface.as_ptr()) }
    }
    pub fn udp_set_membership(self, multicast: &CStr, interface: Option<&CStr>, membership: i32) -> i32 {
        // SAFETY: a UDP handle and NUL-terminated address texts.
        unsafe { uv_udp_set_membership(self.0, multicast.as_ptr(), interface.map_or(std::ptr::null(), CStr::as_ptr), membership) }
    }
}

/// The address libuv's `name` query gives for handle `h`.
fn name(h: *mut uv_handle_t, name: unsafe extern "C" fn(*const uv_handle_t, *mut sockaddr, *mut c_int) -> c_int) -> Result<SockAddr, i32> {
    // SAFETY: an all-zero `sockaddr_storage` is valid; libuv writes a socket address of the family it names into it.
    unsafe {
        let mut sa: sockaddr_storage = std::mem::zeroed();
        let mut len = std::mem::size_of::<sockaddr_storage>() as c_int;
        let r = name(h, &mut sa as *mut _ as *mut sockaddr, &mut len);
        if r < 0 { return Err(r); }
        SockAddr::read(&sa as *const _ as *const sockaddr).ok_or(-libc::EAFNOSUPPORT)
    }
}

/// Point `buf`, the descriptor libuv passes an allocation callback, at `mem`, which stays where it is until the read
/// completes.
pub fn set_buf(buf: *mut uv_buf_t, mem: &mut [u8]) {
    // SAFETY: libuv's buffer descriptor.
    unsafe {
        (*buf).base = mem.as_mut_ptr() as *mut c_char;
        (*buf).len = mem.len();
    }
}

/// A request's data that holds the buffers the request writes, which stay where they are while it does.
pub trait Writes {
    fn bufs(&self) -> &[uv_buf_t];
}

/// A libuv request of its data `T`: the request's memory and the data, which its completion callback takes back with
/// [`Req::finish`]. A request libuv refuses releases both when dropped.
pub struct Req<T> {
    req: *mut uv_req_t,
    data: PhantomData<T>,
}

impl<T> Req<T> {
    /// A request of type `t` holding `data`.
    pub fn new(t: c_int, data: T) -> Self {
        // SAFETY: memory of the request type's size, its data slot given the boxed data.
        let req = unsafe {
            let req = libc::malloc(uv_req_size(t));
            uv_req_set_data(req, Box::into_raw(Box::new(data)) as *mut c_void);
            req
        };
        Req { req, data: PhantomData }
    }

    /// The data of request `req`, which libuv passes the completion callback of a `Req<T>` it took, the request
    /// freed.
    pub fn finish(req: *mut uv_req_t) -> T {
        std::mem::ManuallyDrop::new(Req::<T> { req, data: PhantomData }).release()
    }

    /// The data, the request's memory freed: once, by `finish` or by dropping a request libuv did not take.
    fn release(&mut self) -> T {
        // SAFETY: the data `new` boxed, and the request's memory, released once.
        unsafe {
            let data = *Box::from_raw(uv_req_get_data(self.req) as *mut T);
            libc::free(self.req);
            data
        }
    }

    /// The data while the request is ours.
    fn data(&mut self) -> &mut T {
        // SAFETY: the data `new` boxed, borrowed with the request.
        unsafe { &mut *(uv_req_get_data(self.req) as *mut T) }
    }

    /// Hand the request to libuv with `start`: its status, the request released when libuv refuses it.
    fn start(self, start: impl FnOnce(*mut uv_req_t) -> c_int) -> i32 {
        let r = start(self.req);
        if r >= 0 { std::mem::forget(self); }
        r
    }

    pub fn tcp_connect(self, h: UvHandle, addr: &SockAddr, cb: uv_connect_cb) -> i32 {
        // SAFETY: a connect request, a TCP handle and a socket address libuv reads.
        self.start(|r| unsafe { uv_tcp_connect(r, h.0, addr.as_ptr(), cb) })
    }
    pub fn shutdown(self, h: UvHandle, cb: uv_shutdown_cb) -> i32 {
        // SAFETY: a shutdown request and a stream (TCP) handle.
        self.start(|r| unsafe { uv_shutdown(r, h.0, cb) })
    }
    pub fn getaddrinfo(self, node: &CStr, service: &CStr, family: c_int, cb: uv_getaddrinfo_cb) -> i32 {
        // SAFETY: an all-zero `addrinfo` is valid hints; a getaddrinfo request, the thread's loop and NUL-terminated
        // names libuv reads.
        self.start(|r| unsafe {
            let mut hints: addrinfo = std::mem::zeroed();
            hints.ai_family = family;
            uv_getaddrinfo(uv_loop(), r, cb, node.as_ptr(), service.as_ptr(), &hints)
        })
    }
    pub fn getnameinfo(self, addr: &SockAddr, cb: uv_getnameinfo_cb) -> i32 {
        // SAFETY: a getnameinfo request, the thread's loop and a socket address libuv reads.
        self.start(|r| unsafe { uv_getnameinfo(uv_loop(), r, cb, addr.as_ptr(), 0) })
    }
}

impl<T: Writes> Req<T> {
    pub fn write(mut self, h: UvHandle, cb: uv_write_cb) -> i32 {
        let bufs = self.data().bufs();
        let (base, n) = (bufs.as_ptr(), bufs.len() as c_uint);
        // SAFETY: a write request, a stream (TCP) handle and the buffers its data holds.
        self.start(|r| unsafe { uv_write(r, h.0, base, n, cb) })
    }
    pub fn udp_send(mut self, h: UvHandle, addr: Option<&SockAddr>, cb: uv_udp_send_cb) -> i32 {
        let bufs = self.data().bufs();
        let (base, n) = (bufs.as_ptr(), bufs.len() as c_uint);
        // SAFETY: a send request, a UDP handle, the buffers its data holds and the optional destination.
        self.start(|r| unsafe { uv_udp_send(r, h.0, base, n, addr.map_or(std::ptr::null(), SockAddr::as_ptr), cb) })
    }
}

/// A request's data that holds the buffer the request fills, which stays where it is while it does.
pub trait Fills {
    fn buf(&mut self) -> &mut [u8];
}

impl<T: Fills> Req<T> {
    /// Fill the data's buffer with random bytes, `cb` called with the request when done.
    pub fn random(mut self, cb: extern "C" fn(*mut uv_req_t, c_int, *mut c_void, usize)) -> i32 {
        let bytes = self.data().buf();
        let (buf, len) = (bytes.as_mut_ptr(), bytes.len());
        // SAFETY: a random request, the thread's loop and the buffer its data holds.
        self.start(|r| unsafe { uv_random(uv_loop(), r, buf as *mut c_void, len, 0, cb as *const c_void) })
    }
}

impl<T> Drop for Req<T> {
    fn drop(&mut self) {
        drop(self.release());
    }
}

/// An IPv4 or IPv6 socket address.
#[derive(Clone, Copy)]
pub enum SockAddr {
    V4(sockaddr_in),
    V6(sockaddr_in6),
}

/// An IPv4 or IPv6 address.
#[derive(Clone, Copy)]
pub enum IpAddr {
    V4(in_addr),
    V6(in6_addr),
}

impl SockAddr {
    pub fn v4(addr: in_addr, port: u16) -> Self {
        SockAddr::V4(sockaddr_in { sin_family: AF_INET as libc::sa_family_t, sin_port: port.to_be(), sin_addr: addr, sin_zero: [0; 8] })
    }
    pub fn v6(addr: in6_addr, port: u16) -> Self {
        SockAddr::V6(sockaddr_in6 { sin6_family: AF_INET6 as libc::sa_family_t, sin6_port: port.to_be(), sin6_flowinfo: 0, sin6_addr: addr, sin6_scope_id: 0 })
    }
    /// The address and its port.
    pub fn parts(&self) -> (IpAddr, u16) {
        match self {
            SockAddr::V4(a) => (IpAddr::V4(a.sin_addr), u16::from_be(a.sin_port)),
            SockAddr::V6(a) => (IpAddr::V6(a.sin6_addr), u16::from_be(a.sin6_port)),
        }
    }
    fn as_ptr(&self) -> *const sockaddr {
        match self {
            SockAddr::V4(a) => a as *const sockaddr_in as *const sockaddr,
            SockAddr::V6(a) => a as *const sockaddr_in6 as *const sockaddr,
        }
    }
    /// The IPv4 or IPv6 socket address at `s`, another family's none.
    ///
    /// # Safety
    /// `s` points to a socket address of the family it names.
    unsafe fn read(s: *const sockaddr) -> Option<Self> {
        // SAFETY: the caller's.
        unsafe {
            match (*s).sa_family as i32 {
                AF_INET => Some(SockAddr::V4((s as *const sockaddr_in).read_unaligned())),
                AF_INET6 => Some(SockAddr::V6((s as *const sockaddr_in6).read_unaligned())),
                _ => None,
            }
        }
    }
    /// The socket address libuv passes a receive callback, if any.
    pub fn of_callback(s: *const sockaddr) -> Option<Self> {
        // SAFETY: libuv's sender address, of the family it names, or null.
        if s.is_null() { None } else { unsafe { Self::read(s) } }
    }
}

/// The addresses of the answers libuv passes a getaddrinfo callback, which are freed.
pub fn take_addrinfo(res: *mut addrinfo) -> Vec<IpAddr> {
    let mut out = Vec::new();
    let mut ai = res;
    // SAFETY: libuv's list of answers, each with a socket address of the family it names, freed once.
    unsafe {
        while !ai.is_null() {
            if !(*ai).ai_addr.is_null() && let Some(a) = SockAddr::read((*ai).ai_addr) { out.push(a.parts().0); }
            ai = (*ai).ai_next;
        }
        if !res.is_null() { uv_freeaddrinfo(res); }
    }
    out
}

/// The NUL-terminated text libuv passes a callback.
pub fn callback_text(p: *const c_char) -> String {
    String::from_utf8_lossy(&callback_text_bytes(p)).into_owned()
}

/// The text form of `a`.
pub fn ntop(a: IpAddr) -> CString {
    let text = match a {
        IpAddr::V4(x) => std::net::Ipv4Addr::from(u32::from_be(x.s_addr)).to_string(),
        IpAddr::V6(x) => std::net::Ipv6Addr::from(x.s6_addr).to_string(),
    };
    CString::new(text).expect("formatted IP address contains no NUL")
}
/// The IPv4 address `text` names.
pub fn pton_v4(text: &CStr) -> Option<in_addr> {
    let addr: std::net::Ipv4Addr = text.to_str().ok()?.parse().ok()?;
    Some(in_addr { s_addr: u32::from(addr).to_be() })
}
/// The IPv6 address `text` names.
pub fn pton_v6(text: &CStr) -> Option<in6_addr> {
    let addr: std::net::Ipv6Addr = text.to_str().ok()?.parse().ok()?;
    Some(in6_addr { s6_addr: addr.octets() })
}

/// A network interface's IPv4 or IPv6 address.
pub struct InterfaceAddress {
    pub name: Vec<u8>,
    pub phys_addr: [u8; 6],
    pub is_internal: bool,
    pub address: IpAddr,
    pub netmask: IpAddr,
}

/// The IPv4 and IPv6 addresses of the machine's interfaces.
pub fn interface_addresses() -> Result<Vec<InterfaceAddress>, i32> {
    let mut info: *mut uv_interface_address_t = std::ptr::null_mut();
    let mut count = 0;
    // SAFETY: libuv fills `info` with `count` entries, each address union read as the family it names, freed once.
    unsafe {
        let r = uv_interface_addresses(&mut info, &mut count);
        if r != 0 { return Err(r); }
        let mut out = Vec::new();
        for i in 0..count as usize {
            let it = &*info.add(i);
            let (address, netmask) = match it.address.v4.sin_family as i32 {
                AF_INET => (IpAddr::V4(it.address.v4.sin_addr), IpAddr::V4(it.netmask.v4.sin_addr)),
                AF_INET6 => (IpAddr::V6(it.address.v6.sin6_addr), IpAddr::V6(it.netmask.v6.sin6_addr)),
                _ => continue,
            };
            out.push(InterfaceAddress { name: CStr::from_ptr(it.name).to_bytes().to_vec(), phys_addr: it.phys_addr.map(|b| b as u8),
                is_internal: it.is_internal != 0, address, netmask });
        }
        uv_free_interface_addresses(info, count);
        Ok(out)
    }
}

// The process and the machine.

/// The bytes before the NUL of `buf`.
fn until_nul(buf: &[c_char]) -> Vec<u8> {
    buf.iter().take_while(|&&c| c != 0).map(|&c| c as u8).collect()
}
/// A text libuv writes into a buffer of `capacity` bytes, or its error.
fn buffered(f: unsafe extern "C" fn(*mut c_char, *mut size_t) -> c_int, capacity: usize) -> Result<Vec<u8>, i32> {
    let mut buf = vec![0 as c_char; capacity];
    loop {
        let mut size = buf.len();
        // SAFETY: a buffer of `size` bytes, which libuv writes a NUL-terminated text into.
        let r = unsafe { f(buf.as_mut_ptr(), &mut size) };
        if r == -libc::ENOBUFS && size > buf.len() {
            buf.resize(size, 0);
            continue;
        }
        return if r < 0 { Err(r) } else { Ok(until_nul(&buf)) };
    }
}
fn io_err(e: std::io::Error) -> i32 {
    -e.raw_os_error().unwrap_or(libc::EINVAL)
}
pub fn cwd() -> Result<Vec<u8>, i32> {
    use std::os::unix::ffi::OsStringExt;
    std::env::current_dir().map(|p| p.into_os_string().into_vec()).map_err(io_err)
}
pub fn homedir() -> Result<Vec<u8>, i32> { buffered(uv_os_homedir, libc::PATH_MAX as usize) }
pub fn tmpdir() -> Result<Vec<u8>, i32> { buffered(uv_os_tmpdir, libc::PATH_MAX as usize) }
pub fn hostname() -> Result<Vec<u8>, i32> { buffered(uv_os_gethostname, 256) }
pub fn exepath() -> Result<Vec<u8>, i32> {
    use std::os::unix::ffi::OsStringExt;
    std::env::current_exe().map(|p| p.into_os_string().into_vec()).map_err(io_err)
}
pub fn process_title() -> Result<Vec<u8>, i32> {
    let mut buf = [0 as c_char; 512];
    // SAFETY: a buffer of its length, which libuv writes a NUL-terminated text into.
    let r = unsafe { uv_get_process_title(buf.as_mut_ptr(), buf.len()) };
    if r < 0 { Err(r) } else { Ok(until_nul(&buf)) }
}
pub fn set_process_title(title: &CStr) -> i32 {
    // SAFETY: a NUL-terminated text.
    unsafe { uv_set_process_title(title.as_ptr()) }
}
pub fn chdir(dir: &CStr) -> i32 {
    use std::os::unix::ffi::OsStrExt;
    match std::env::set_current_dir(std::ffi::OsStr::from_bytes(dir.to_bytes())) {
        Ok(()) => 0,
        Err(e) => io_err(e),
    }
}
pub fn uptime() -> Result<f64, i32> {
    let mut t = 0.0;
    // SAFETY: a `double` libuv writes.
    let r = unsafe { uv_uptime(&mut t) };
    if r < 0 { Err(r) } else { Ok(t) }
}
pub fn getpid() -> i32 { std::process::id() as i32 }
pub fn getppid() -> i32 { uv_os_getppid() }
pub fn hrtime() -> u64 { uv_hrtime() }
pub fn free_memory() -> u64 { uv_get_free_memory() }
pub fn total_memory() -> u64 { uv_get_total_memory() }
pub fn constrained_memory() -> u64 { uv_get_constrained_memory() }
pub fn available_memory() -> u64 { uv_get_available_memory() }
pub fn getpriority(pid: i32) -> Result<i32, i32> {
    let mut p = 0;
    // SAFETY: an `int` libuv writes.
    let r = unsafe { uv_os_getpriority(pid, &mut p) };
    if r < 0 { Err(r) } else { Ok(p) }
}
pub fn setpriority(pid: i32, priority: i32) -> i32 { uv_os_setpriority(pid, priority) }

/// A CPU's model, speed and times (user, nice, sys, idle, irq).
pub struct CpuInfo {
    pub model: Vec<u8>,
    pub speed: i32,
    pub times: [u64; 5],
}
pub fn cpu_info() -> Result<Vec<CpuInfo>, i32> {
    let mut infos: *mut uv_cpu_info_t = std::ptr::null_mut();
    let mut count = 0;
    // SAFETY: libuv fills `infos` with `count` entries, freed once.
    unsafe {
        let r = uv_cpu_info(&mut infos, &mut count);
        if r < 0 { return Err(r); }
        let out = (0..count as usize).map(|i| {
            let c = &*infos.add(i);
            let t = &c.cpu_times;
            CpuInfo { model: CStr::from_ptr(c.model).to_bytes().to_vec(), speed: c.speed, times: [t.user, t.nice, t.sys, t.idle, t.irq] }
        }).collect();
        uv_free_cpu_info(infos, count);
        Ok(out)
    }
}

/// The user's name, uid and gid (unknown on platforms without them), shell and home directory.
pub struct Passwd {
    pub username: Vec<u8>,
    pub ids: Option<(u64, u64)>,
    pub shell: Option<Vec<u8>>,
    pub homedir: Option<Vec<u8>>,
}
pub fn passwd() -> Result<Passwd, i32> {
    let text = |p: *const c_char| (!p.is_null()).then(|| callback_text_bytes(p));
    // SAFETY: an all-zero `uv_passwd_t` libuv fills, its texts NUL-terminated or null, freed once.
    unsafe {
        let mut p: uv_passwd_t = std::mem::zeroed();
        let r = uv_os_get_passwd(&mut p);
        if r < 0 { return Err(r); }
        let out = Passwd { username: callback_text_bytes(p.username), ids: (p.uid != libc::c_ulong::MAX).then_some((p.uid as u64, p.gid as u64)),
            shell: text(p.shell), homedir: text(p.homedir) };
        uv_os_free_passwd(&mut p);
        Ok(out)
    }
}

/// A group's name, members and gid.
pub struct Group {
    pub name: Vec<u8>,
    pub members: Vec<Vec<u8>>,
    pub gid: u64,
}
pub fn group(gid: u64) -> Result<Option<Group>, i32> {
    // SAFETY: an all-zero `uv_group_t` libuv fills, its member list null-terminated, freed once.
    unsafe {
        let mut g: uv_group_t = std::mem::zeroed();
        let r = uv_os_get_group(&mut g, gid as libc::uid_t);
        if r == -libc::ENOENT { return Ok(None); }
        if r < 0 { return Err(r); }
        let mut members = Vec::new();
        let mut m = g.members;
        while !m.is_null() && !(*m).is_null() {
            members.push(callback_text_bytes(*m));
            m = m.add(1);
        }
        let out = Group { name: callback_text_bytes(g.groupname), members, gid: g.gid as u64 };
        uv_os_free_group(&mut g);
        Ok(Some(out))
    }
}

/// The NUL-terminated text at `p`, from libuv, as bytes.
fn callback_text_bytes(p: *const c_char) -> Vec<u8> {
    // SAFETY: libuv's NUL-terminated text.
    unsafe { CStr::from_ptr(p) }.to_bytes().to_vec()
}

/// The environment's (name, value) pairs.
pub fn environ() -> Result<Vec<(Vec<u8>, Vec<u8>)>, i32> {
    use std::os::unix::ffi::OsStringExt;
    Ok(std::env::vars_os().map(|(k, v)| (k.into_vec(), v.into_vec())).collect())
}
/// The value of environment variable `name`, if set.
pub fn getenv(name: &CStr) -> Result<Option<Vec<u8>>, i32> {
    use std::os::unix::ffi::{OsStrExt, OsStringExt};
    let bytes = name.to_bytes();
    if bytes.is_empty() || bytes.contains(&b'=') {
        return Err(-libc::EINVAL);
    }
    Ok(std::env::var_os(std::ffi::OsStr::from_bytes(bytes)).map(OsStringExt::into_vec))
}
pub fn setenv(name: &CStr, value: &CStr) -> i32 {
    // SAFETY: NUL-terminated texts.
    unsafe { uv_os_setenv(name.as_ptr(), value.as_ptr()) }
}
pub fn unsetenv(name: &CStr) -> i32 {
    // SAFETY: a NUL-terminated text.
    unsafe { uv_os_unsetenv(name.as_ptr()) }
}
/// The system's name, release, version and machine.
pub fn uname() -> Result<[Vec<u8>; 4], i32> {
    // SAFETY: an all-zero `uv_utsname_t` libuv fills.
    let (r, u) = unsafe {
        let mut u: uv_utsname_t = std::mem::zeroed();
        (uv_os_uname(&mut u), u)
    };
    if r < 0 { Err(r) } else { Ok([until_nul(&u.sysname), until_nul(&u.release), until_nul(&u.version), until_nul(&u.machine)]) }
}
pub fn getrusage() -> Result<uv_rusage_t, i32> {
    // SAFETY: an all-zero `uv_rusage_t` libuv fills.
    let (r, u) = unsafe {
        let mut u: uv_rusage_t = std::mem::zeroed();
        (uv_getrusage(&mut u), u)
    };
    if r < 0 { Err(r) } else { Ok(u) }
}
