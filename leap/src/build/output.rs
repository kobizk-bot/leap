#![forbid(unsafe_code)]
//! A failed build output is fatal to the whole build. A lane cannot rely on its log, a checkpoint or even a
//! new directory entry to report the error. Send the first diagnostic through the supervisor to the CLI using
//! Linux abstract sockets. Each datagram carries one complete message, even when several writers fail together.

use std::io::{self, Write};
use std::os::linux::net::SocketAddrExt;
use std::os::unix::net::{SocketAddr, UnixDatagram};
use std::sync::OnceLock;

const DESTINATION: &str = "LEAP_BUILD_ERROR_SOCKET";
const EXIT: i32 = 74;

pub(crate) struct Errors {
    socket: UnixDatagram,
    name: String,
}

impl Errors {
    fn open() -> io::Result<Self> {
        let name = std::fs::read_to_string("/proc/sys/kernel/random/uuid")?.trim().to_owned();
        let socket = UnixDatagram::bind_addr(&SocketAddr::from_abstract_name(&name)?)?;
        socket.set_nonblocking(true)?;
        Ok(Self { socket, name })
    }

    pub(crate) fn for_build(cmd: &mut std::process::Command) -> io::Result<Self> {
        let errors = Self::open()?;
        cmd.env(DESTINATION, &errors.name);
        Ok(errors)
    }

    pub(crate) fn receive(&self) -> Option<String> {
        let mut buf = [0; 8192];
        loop {
            match self.socket.recv(&mut buf) {
                Ok(n) => return Some(String::from_utf8_lossy(&buf[..n]).into_owned()),
                Err(e) if e.kind() == io::ErrorKind::Interrupted => continue,
                Err(e) if e.kind() == io::ErrorKind::WouldBlock => return None,
                Err(e) => return Some(format!("receive build error: {e}")),
            }
        }
    }
}

struct Supervisor {
    pid: u32,
    errors: Errors,
    parent: Option<String>,
}

static SUPERVISOR: OnceLock<Supervisor> = OnceLock::new();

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
    if let Some(s) = supervisor() && let Some(message) = s.errors.receive() {
        stop(s.parent.as_deref(), &message);
    }
}

fn send(name: &str, message: &str) -> io::Result<()> {
    let socket = UnixDatagram::unbound()?;
    socket.set_nonblocking(true)?;
    socket.send_to_addr(message.as_bytes(), &SocketAddr::from_abstract_name(name)?)?;
    Ok(())
}

fn stop(parent: Option<&str>, message: &str) -> ! {
    if !parent.is_some_and(|name| send(name, message).is_ok()) {
        let _ = writeln!(io::stderr(), "error: {message}");
    }
    // Children have a parent-death signal. Do not recover, synthesize failed modules or write any more output.
    leap_sys::process::exit_now(EXIT)
}

pub(crate) fn fatal(what: impl std::fmt::Display, error: io::Error) -> ! {
    let message = format!("{what}: {error}");
    if let Some(s) = supervisor() {
        check();
        stop(s.parent.as_deref(), &message);
    }
    stop(std::env::var(DESTINATION).ok().as_deref(), &message)
}

pub(super) trait Required<T> {
    fn required(self, what: &str) -> T;
}

impl<T> Required<T> for io::Result<T> {
    fn required(self, what: &str) -> T {
        self.unwrap_or_else(|e| fatal(what, e))
    }
}

/// An asynchronous image writer must keep serving kernel requests until its supervisor stops it. Notify the
/// supervisor before publishing the failed restage, even if the filesystem cannot hold an error marker.
pub(crate) fn report_full(path: &std::path::Path, e: &io::Error) {
    if matches!(e.kind(), io::ErrorKind::StorageFull | io::ErrorKind::QuotaExceeded)
        && let Ok(name) = std::env::var(DESTINATION)
    {
        let _ = send(&name, &format!("write kernel image {}: {e}", path.display()));
    }
}
