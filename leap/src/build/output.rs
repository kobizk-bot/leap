#![forbid(unsafe_code)]
//! A lane cannot rely on its log, a checkpoint or even a new directory entry to report a full disk.
//! Linux abstract sockets carry complete diagnostics from workers to the supervisor and from there to the
//! CLI. Only the supervisor decides which warning to keep. A fatal build error takes precedence.

use std::io::{self, Write};
use std::os::linux::net::SocketAddrExt;
use std::os::unix::net::{SocketAddr, UnixDatagram};
use std::path::Path;
use std::sync::OnceLock;

const DESTINATION: &str = "LEAP_BUILD_ERROR_SOCKET";
const EXIT: i32 = 74;
const MAX_MESSAGE: usize = 8192;
pub(crate) const WARNING: &str = "warning: ";

pub(crate) struct Errors {
    socket: UnixDatagram,
    name: String,
}

impl Errors {
    fn open() -> io::Result<Self> {
        let name = std::fs::read_to_string("/proc/sys/kernel/random/uuid")?.trim().to_owned();
        let socket = UnixDatagram::bind_addr(&SocketAddr::from_abstract_name(&name)?)?;
        leap_sys::process::enable_dgram_passcred(&socket)?;
        socket.set_nonblocking(true)?;
        Ok(Self { socket, name })
    }

    pub(crate) fn for_build(cmd: &mut std::process::Command) -> io::Result<Self> {
        let errors = Self::open()?;
        cmd.env(DESTINATION, &errors.name);
        Ok(errors)
    }

    fn receive(&self) -> Option<String> {
        let mut buf = [0; MAX_MESSAGE];
        loop {
            match leap_sys::process::recv_same_uid_dgram(&self.socket, &mut buf) {
                Ok(Some(n)) => return Some(String::from_utf8_lossy(&buf[..n]).into_owned()),
                Ok(None) => continue,
                Err(e) if e.kind() == io::ErrorKind::Interrupted => continue,
                Err(e) if e.kind() == io::ErrorKind::WouldBlock => return None,
                Err(e) => return Some(format!("receive build error: {e}")),
            }
        }
    }

    pub(crate) fn diagnostic(&self) -> Option<String> {
        self.receive().map(|message| single_line(&message))
    }
}

fn single_line(message: &str) -> String {
    message.replace(char::is_control, " ")
}

struct Supervisor {
    pid: u32,
    errors: Errors,
    parent: Option<String>,
}

static SUPERVISOR: OnceLock<Supervisor> = OnceLock::new();
static CACHE_FAILURE: OnceLock<String> = OnceLock::new();

pub(super) fn supervise() -> io::Result<()> {
    let errors = Errors::open()?;
    let parent = std::env::var(DESTINATION).ok();
    leap_sys::process::set_env_var(DESTINATION, &errors.name);
    SUPERVISOR.set(Supervisor { pid: std::process::id(), errors, parent }).ok().expect("one build supervisor");
    Ok(())
}

fn supervisor() -> Option<&'static Supervisor> {
    SUPERVISOR.get().filter(|s| s.pid == std::process::id())
}

pub(super) fn error_fd() -> std::os::fd::RawFd {
    use std::os::fd::AsRawFd;
    supervisor().expect("the supervisor of the lanes").errors.socket.as_raw_fd()
}

pub(super) fn check() {
    if let Some(s) = supervisor() {
        while let Some(message) = s.errors.receive() {
            if message.starts_with(WARNING) {
                let _ = CACHE_FAILURE.set(message);
            } else {
                stop(s.parent.as_deref(), &message);
            }
        }
    }
}

pub(super) fn finish() {
    check();
    if let Some(s) = supervisor() && let Some(message) = CACHE_FAILURE.get() {
        report(s.parent.as_deref(), message);
    }
}

fn send(name: &str, message: &str) -> io::Result<()> {
    let socket = UnixDatagram::unbound()?;
    socket.set_nonblocking(true)?;
    let message = &message[..message.floor_char_boundary(MAX_MESSAGE)];
    socket.send_to_addr(message.as_bytes(), &SocketAddr::from_abstract_name(name)?)?;
    Ok(())
}

fn report(parent: Option<&str>, message: &str) {
    if !parent.is_some_and(|name| send(name, message).is_ok()) {
        let prefix = if message.starts_with(WARNING) { "" } else { "error: " };
        let _ = writeln!(io::stderr(), "{prefix}{}", single_line(message));
    }
}

fn stop(parent: Option<&str>, message: &str) -> ! {
    report(parent, message);
    // Children have a parent-death signal. Do not recover, synthesize failed modules or write any more output.
    leap_sys::process::exit_now(EXIT)
}

pub(crate) fn fatal(what: impl std::fmt::Display, error: io::Error) -> ! {
    let message = format!("{what}: {error}");
    fail_if_supervised(&message);
    stop(None, &message)
}

/// Make `dir`, a folder leap keeps files of its own in. One that cannot be made stops the process with an error that
/// says what to do ([`cache_folder_message`]).
pub(crate) fn create_cache_dir(dir: &Path) {
    std::fs::create_dir_all(dir).unwrap_or_else(|e| cache_folder_error(dir, e));
}

/// [`create_cache_dir`], for a folder that files are written in next: one that cannot be written stops the process too.
pub(crate) fn create_writable_cache_dir(dir: &Path) {
    match crate::elab::lean_meta::writable(dir) {
        Ok(true) => {}
        Ok(false) => cache_folder_error(dir, io::ErrorKind::PermissionDenied.into()),
        Err(e) => cache_folder_error(dir, e),
    }
}

/// Make the folders a native compilation into `lib` writes in, with the native cache `native`, and check that they can
/// be written, before it starts ([`cache_folder_error`]).
pub(crate) fn prepare_native_folders(native: &Path, lib: &Path) {
    let [objects, work] = lean_native::folders(native);
    for dir in [lib.parent().expect("a library's folder"), &objects, &work] {
        create_writable_cache_dir(dir);
    }
}

pub(crate) fn cache_folder_error(dir: &Path, error: io::Error) -> ! {
    let message = cache_folder_message(dir, &error, &crate::elab::lean_meta::cache_dir());
    fail_if_supervised(&message);
    stop(None, &message)
}

/// Why `dir` cannot be used, and what to do about what stands in the way: `dir` itself, or the nearest thing above it
/// that exists, a broken link among them. Removing it is advised only in leap's own cache `cache`, which leap makes
/// again: above that, or beside leap's binary, it can hold anything.
pub(crate) fn cache_folder_message(dir: &Path, error: &io::Error, cache: &Path) -> String {
    let at = dir.ancestors().find(|p| p.symlink_metadata().is_ok()).unwrap_or(dir);
    let remove = if at.starts_with(cache) { ", or remove it: leap makes it again when it needs it" } else { "" };
    format!("cannot use leap's folder {}: {error}. Make {} a folder your user can read and write{remove}", dir.display(), at.display())
}

/// Whether a child leap process ended with `status` after it reported why, as [`fatal`] and [`cache_folder_error`] do.
/// Its error is this process's: it ends here too, without another.
pub(crate) fn end_with_reported(status: std::process::ExitStatus) {
    if status.code() == Some(EXIT) {
        check();
        leap_sys::process::exit_now(EXIT);
    }
}

/// Abort a supervised build with a single diagnostic. An editor handles the error in its own session.
pub(crate) fn fail_if_supervised(message: &str) {
    if let Some(s) = supervisor() {
        check();
        stop(s.parent.as_deref(), message);
    }
    if let Ok(parent) = std::env::var(DESTINATION) {
        stop(Some(&parent), message);
    }
}

/// Preserve bad readings on the unit that used them, including the shared startup
/// and zygote work that runs outside any module's own counters.
pub(super) fn trace_line(mut unit: serde_json::Value) -> String {
    if !crate::instr::counters_sound() { unit["countersSound"] = serde_json::json!(false); }
    format!("{unit}\n")
}

pub(super) fn write(path: impl AsRef<Path>, data: impl AsRef<[u8]>) {
    let path = path.as_ref();
    std::fs::write(path, data).required("write", || path.to_owned());
}

pub(super) fn create_dir_all(path: impl AsRef<Path>) {
    let path = path.as_ref();
    std::fs::create_dir_all(path).required("create", || path.to_owned());
}

pub(super) trait Required<T> {
    fn required(self, what: &str, path: impl FnOnce() -> std::path::PathBuf) -> T;
}

impl<T> Required<T> for io::Result<T> {
    fn required(self, what: &str, path: impl FnOnce() -> std::path::PathBuf) -> T {
        self.unwrap_or_else(|e| fatal(format_args!("{what} {}", path().display()), e))
    }
}

/// A forked lane inherits the supervisor's decision. A failure in a lane or an image writer also tells the
/// supervisor, so it stops scheduling optional writes without changing which modules need to be built.
pub(crate) fn skip_cache_writes() -> bool { CACHE_FAILURE.get().is_some() }

/// Any failure to produce an optional cache entry, including loss of its writer, disables further writes.
pub(crate) fn cache_failure(path: &Path, error: impl std::fmt::Display) {
    let message = format!("{WARNING}write cache {}: {error}. Skipping further cache writes", path.display());
    if CACHE_FAILURE.set(message).is_ok() && supervisor().is_none() {
        report(std::env::var(DESTINATION).ok().as_deref(), CACHE_FAILURE.get().unwrap());
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn only_leaps_own_cache_is_named_for_removal() {
        let home = std::env::temp_dir().join(format!("leap-folder-message-{}", std::process::id()));
        let cache = home.join(".cache/leap");
        let dir = cache.join("native/toolchain");
        std::fs::create_dir_all(&home).unwrap();
        let message = || cache_folder_message(&dir, &io::ErrorKind::PermissionDenied.into(), &cache);
        let ends = |at: &Path, advice: &str| {
            let text = message();
            assert!(text.ends_with(&format!("Make {} a folder your user can read and write{advice}", at.display())), "{text}");
        };
        ends(&home, "");
        std::fs::create_dir(home.join(".cache")).unwrap();
        ends(&home.join(".cache"), "");
        std::fs::create_dir(&cache).unwrap();
        ends(&cache, ", or remove it: leap makes it again when it needs it");
        std::os::unix::fs::symlink(home.join("missing"), cache.join("native")).unwrap();
        ends(&cache.join("native"), ", or remove it: leap makes it again when it needs it");
        std::fs::remove_dir_all(&home).unwrap();
    }

    #[test]
    fn startup_preserves_bad_counters_across_a_lane_reset() {
        crate::instr::invalidate();
        let startup = trace_line(serde_json::json!({"unit": "startup", "instructions": 0}));
        crate::instr::after_fork();
        assert!(crate::instr::counters_sound());
        let unit: serde_json::Value = serde_json::from_str(&startup).unwrap();
        assert_eq!(unit["countersSound"], false);
    }

    #[test]
    fn diagnostic_is_one_line_and_rejects_truncated_datagrams() {
        let errors = Errors::open().unwrap();
        UnixDatagram::unbound().unwrap().send_to_addr(&[0; MAX_MESSAGE + 1], &errors.socket.local_addr().unwrap()).unwrap();
        send(&errors.name, "write a\n\x1b[2J: disk full").unwrap();
        assert_eq!(errors.diagnostic().as_deref(), Some("write a  [2J: disk full"));
    }
}
