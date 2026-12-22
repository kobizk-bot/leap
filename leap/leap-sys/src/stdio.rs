//! C stdio streams, as Lean's runtime keeps its file handles (`FILE *`): the buffering and the errors are libc's, so
//! that reads and writes behave as stock's.
use std::ffi::CStr;
use std::sync::Mutex;

/// Live output-capable [`Stream`] handles (`*mut libc::FILE` as `usize`) registered at open and
/// removed in [`Stream::drop`] before `fclose`. Holding this mutex during [`flush_all`] ensures
/// no concurrent `Drop` closes a stream while `flush_all` is inspecting or flushing it.
static OUTPUT_STREAMS: Mutex<Vec<usize>> = Mutex::new(Vec::new());

fn mode_writes(mode: &CStr) -> bool {
    mode.to_bytes().iter().any(|&b| matches!(b, b'w' | b'a' | b'+'))
}

fn register_output_stream(fp: *mut libc::FILE) {
    OUTPUT_STREAMS.lock().unwrap_or_else(|e| e.into_inner()).push(fp as usize);
}

fn unregister_output_stream(fp: *mut libc::FILE) {
    let mut streams = OUTPUT_STREAMS.lock().unwrap_or_else(|e| e.into_inner());
    if let Some(pos) = streams.iter().position(|&p| p == fp as usize) {
        streams.swap_remove(pos);
    }
}

/// Owned C stdio stream. libc serializes access to a FILE, and each I/O worker holds the stream
/// alive until its call returns. Whether it is a regular file's opened by path, whose calls cannot block indefinitely
/// ([`on_stream`]); the standard input and a child's pipes count as not.
pub struct Stream {
    fp: *mut libc::FILE,
    regular: bool,
    tracked: bool,
}

unsafe impl Send for Stream {}
unsafe impl Sync for Stream {}

// SAFETY (each block of this impl): `fp` is an open stream this value owns (or the process's standard input, never
// closed), and the buffers passed are as large as the lengths given with them.
impl Stream {
    /// The file at `path`, opened with `open(2)` flags `flags` (close-on-exec), as a stream of mode `mode`; else
    /// `errno`.
    pub fn open(path: &CStr, flags: i32, mode: &CStr, regular: bool) -> Result<Stream, i32> {
        unsafe {
            let fd = libc::open(path.as_ptr(), flags | libc::O_CLOEXEC, 0o666);
            if fd == -1 {
                return Err(errno());
            }
            let fp = libc::fdopen(fd, mode.as_ptr());
            if fp.is_null() {
                let error = errno();
                libc::close(fd);
                return Err(error);
            }
            let tracked = mode_writes(mode);
            if tracked {
                register_output_stream(fp);
            }
            Ok(Stream { fp, regular, tracked })
        }
    }
    /// The stream of descriptor `fd`, which it takes, in mode `mode`; not a regular file's.
    pub fn of_fd(fd: i32, mode: &CStr) -> Stream {
        let fp = unsafe { libc::fdopen(fd, mode.as_ptr()) };
        let tracked = !fp.is_null() && mode_writes(mode);
        if tracked {
            register_output_stream(fp);
        }
        Stream { fp, regular: false, tracked }
    }
    /// The process's standard input.
    pub fn stdin() -> Stream {
        Stream { fp: unsafe { stdin }, regular: false, tracked: false }
    }
    /// Write `b`: whether all of it was written, and `errno`.
    pub fn write(&self, b: &[u8]) -> (bool, i32) {
        let m = unsafe { libc::fwrite(b.as_ptr() as *const libc::c_void, 1, b.len(), self.fp) };
        (m == b.len(), errno())
    }
    /// `fflush`: its result and `errno`.
    pub fn flush(&self) -> (i32, i32) {
        flush_target(FlushTarget::Single(self.fp))
    }
    /// Read at most `n` bytes into `buf`: whether the stream is at its end (which is cleared), and `errno`.
    pub fn read(&self, buf: &mut Vec<u8>, n: usize) -> (bool, i32) {
        buf.resize(n, 0);
        unsafe {
            let m = libc::fread(buf.as_mut_ptr() as *mut libc::c_void, 1, n, self.fp);
            buf.truncate(m);
            let eof = m == 0 && libc::feof(self.fp) != 0;
            if eof {
                libc::clearerr(self.fp);
            }
            (eof, errno())
        }
    }
    /// The next line with its newline, empty at the end (which is cleared), or `errno` of a failed read.
    pub fn get_line(&self) -> (Vec<u8>, Option<i32>) {
        unsafe {
            let mut line: *mut libc::c_char = std::ptr::null_mut();
            let mut cap = 0usize;
            let n = libc::getline(&mut line, &mut cap, self.fp);
            let bytes = if n > 0 { std::slice::from_raw_parts(line as *const u8, n as usize).to_vec() } else { Vec::new() };
            libc::free(line as *mut libc::c_void);
            let failed = (libc::ferror(self.fp) != 0).then(errno);
            if failed.is_none() && libc::feof(self.fp) != 0 {
                libc::clearerr(self.fp);
            }
            (bytes, failed)
        }
    }
    /// The stream's file descriptor.
    pub fn fileno(&self) -> i32 {
        unsafe { libc::fileno(self.fp) }
    }
    /// Seek to the start: the result and `errno`.
    pub fn rewind(&self) -> (i32, i32) {
        (unsafe { libc::fseek(self.fp, 0, libc::SEEK_SET) }, errno())
    }
    /// Cut the file at the current position: the result and `errno`.
    pub fn truncate(&self) -> (i32, i32) {
        (unsafe { libc::ftruncate(libc::fileno(self.fp), libc::ftello(self.fp)) }, errno())
    }
    /// `flock` of the file with operation `op`: the result and `errno`.
    pub fn flock(&self, op: i32) -> (i32, i32) {
        (unsafe { libc::flock(libc::fileno(self.fp), op) }, errno())
    }
}

impl Drop for Stream {
    fn drop(&mut self) {
        if self.tracked {
            unregister_output_stream(self.fp);
        }
        // SAFETY: removed from `OUTPUT_STREAMS` first so `flush_all` cannot access `self.fp`
        // concurrently; the stream this value owns is closed once and standard input stays open.
        unsafe {
            if !self.fp.is_null() && self.fp != stdin {
                libc::fclose(self.fp);
            }
        }
    }
}

impl Stream {
    /// Whether the stream is a regular file's opened by path, whose calls cannot block indefinitely.
    pub fn is_regular(&self) -> bool {
        self.regular
    }
}

/// Flush libc's `stdout`/`stderr` and every tracked output-capable [`Stream`] whose lock can be
/// acquired without blocking (`ftrylockfile` + `fflush`). Streams currently held by another thread
/// (such as one blocked in a pipe read) are skipped instead of hanging exit; streams opened
/// directly by foreign code and left unclosed are not tracked here. Must not be called from a
/// signal handler.
pub fn flush_all() {
    drop(flush_all_locked());
}

/// Like [`flush_all`], returning the held `OUTPUT_STREAMS` mutex guard so callers such as
/// [`crate::process::fork_process`] can hold the registry lock across `fork()` and prevent a
/// forked child from inheriting a mutex locked by another thread.
pub(crate) fn flush_all_locked() -> std::sync::MutexGuard<'static, Vec<usize>> {
    let streams = OUTPUT_STREAMS.lock().unwrap_or_else(|e| e.into_inner());
    let _ = flush_target(FlushTarget::StdAndTracked(&streams));
    streams
}

enum FlushTarget<'a> {
    Single(*mut libc::FILE),
    StdAndTracked(&'a [usize]),
}

fn flush_target(target: FlushTarget<'_>) -> (i32, i32) {
    // SAFETY: each `FILE*` is live: `Single` comes from an owned `Stream`, while `StdAndTracked`
    // flushes libc's `stdout`/`stderr` and streams protected by the caller's `OUTPUT_STREAMS`
    // guard so `Stream::drop` cannot close them concurrently. `ftrylockfile` avoids blocking
    // behind another thread holding a stream's lock.
    unsafe {
        match target {
            FlushTarget::Single(fp) => (libc::fflush(fp), errno()),
            FlushTarget::StdAndTracked(streams) => {
                let try_flush = |fp: *mut libc::FILE| {
                    if !fp.is_null() && ftrylockfile(fp) == 0 {
                        let _ = libc::fflush(fp);
                        funlockfile(fp);
                    }
                };
                try_flush(stdout);
                try_flush(stderr);
                for &fp in streams {
                    try_flush(fp as *mut libc::FILE);
                }
                (0, 0)
            }
        }
    }
}

/// The calling thread's `errno`.
pub fn errno() -> i32 {
    std::io::Error::last_os_error().raw_os_error().unwrap_or(0)
}

unsafe extern "C" {
    static mut stdin: *mut libc::FILE;
    static mut stdout: *mut libc::FILE;
    static mut stderr: *mut libc::FILE;
    fn ftrylockfile(stream: *mut libc::FILE) -> libc::c_int;
    fn funlockfile(stream: *mut libc::FILE);
}
