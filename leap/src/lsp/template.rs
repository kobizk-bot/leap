#![forbid(unsafe_code)]
//! The template of file workers over one dependency set (`leap-elab lsp-template`): a process that loads what every
//! file over the set loads before its own modules ([`LspBase`]) once, then forks a worker for each file opened over
//! it, which shares those pages with the template and its other workers copy-on-write, as the build's zygote forks
//! its lanes. A file's `lsp-worker` resolves its workspace, ensures the template of its base is listening
//! ([`ensure`]), hands the session metadata to the watchdog, and exits so the watchdog connects directly to the
//! template without keeping a per-file relay process alive.
use crate::build::lsp_env::{BaseSpec, LspBase};
use std::io::{Read, Write};
use std::os::linux::net::SocketAddrExt;
use std::os::unix::net::{SocketAddr, UnixListener, UnixStream};
use std::time::{Duration, Instant};

/// The environment variable the watchdog gives its workers its pid in: a template ends with the watchdog.
pub(crate) const WATCHDOG: &str = "LEAP_LSP_WATCHDOG";

/// How long a template whose workers all ended waits for another before it ends.
const IDLE: Duration = Duration::from_secs(60);

/// Single-byte connection header: probe (confirm the listener is up, do not fork) vs fork a file worker.
pub(crate) const CMD_PROBE: u8 = b'P';
pub(crate) const CMD_FORK: u8 = b'F';

/// What a template is started with: the base it loads, and the environment its workers elaborate in (the one the
/// `lsp-worker` that starts it has, which the template inherits).
#[derive(serde::Serialize, serde::Deserialize)]
struct Template {
    spec: BaseSpec,
    toolchain: Option<String>,
    src_search_path: Option<String>,
    watchdog: u32,
}

impl Template {
    /// The abstract socket the template listens at: one per watchdog and template.
    fn socket(&self) -> String {
        let key = blake3::hash(&serde_json::to_vec(self).expect("serialize a template"));
        format!("leap-lsp-template-{}-{}", self.watchdog, &key.to_hex()[..32])
    }
}

/// Where the template at socket `name`, or a worker it forked before the worker took its session, leaves the message
/// of the cache failure it ended on (`build::partial::fatal`): a failure that the watchdog's readers of the template
/// find by its socket.
pub(crate) fn failure_file(name: &str) -> std::path::PathBuf {
    std::env::temp_dir().join(format!("{name}.cache-failure"))
}

/// Where the template at socket `name` records the artifact of the cache failure it ended on, which the watchdog
/// evicts before it starts the file's worker again (`build::partial::EVICT_VAR`).
pub(crate) fn evict_file(name: &str) -> std::path::PathBuf {
    std::env::temp_dir().join(format!("{name}.cache-evict"))
}

/// The message of the cache failure the template at socket `name` ended on, if it did ([`failure_file`]).
pub(crate) fn cache_failure(name: &str) -> Option<String> {
    let message = std::fs::read_to_string(failure_file(name)).ok()?;
    Some(message.trim().strip_prefix("error: ").unwrap_or(message.trim()).to_owned())
}

pub(crate) fn address(name: &str) -> SocketAddr {
    SocketAddr::from_abstract_name(name).expect("an abstract socket name")
}

/// Probe whether the template at abstract socket `name` is already bound and listening.
fn probe(name: &str) -> bool {
    let Ok(mut stream) = UnixStream::connect_addr(&address(name)) else { return false };
    let _ = stream.write_all(&[CMD_PROBE]);
    true
}

/// Ensure the template of the base `spec` with the given toolchain and source search path overrides is bound and
/// listening, starting it when none runs (`on_start` tells, before it loads). Returns the abstract socket name for
/// the watchdog to connect to.
pub(crate) fn ensure(
    spec: BaseSpec,
    toolchain_override: Option<&std::path::Path>,
    src_search_override: Option<&str>,
    on_start: &mut dyn FnMut(),
) -> Result<String, String> {
    let watchdog: u32 = std::env::var(WATCHDOG).map_err(|_| format!("{WATCHDOG} is not set"))?.parse()
        .map_err(|e| format!("{WATCHDOG}: {e}"))?;
    let template = Template {
        spec,
        toolchain: toolchain_override.map(|p| p.to_string_lossy().into_owned()).or_else(|| std::env::var("LEAP_TOOLCHAIN").ok()),
        src_search_path: src_search_override.map(str::to_owned).or_else(|| std::env::var("LEAN_SRC_PATH").ok()),
        watchdog,
    };
    let name = template.socket();
    if probe(&name) {
        return Ok(name);
    }
    on_start();
    let exe = std::env::current_exe().map_err(|e| e.to_string())?;
    let mut cmd = std::process::Command::new(exe);
    // The template's cache failure is its own, not the failure file of the worker that starts it.
    let _ = std::fs::remove_file(failure_file(&name));
    let _ = std::fs::remove_file(evict_file(&name));
    cmd.arg("lsp-template")
        .env(crate::build::partial::FAILURE_VAR, failure_file(&name))
        .env(crate::build::partial::EVICT_VAR, evict_file(&name))
        .stdin(std::process::Stdio::piped())
        .stdout(std::process::Stdio::null())
        .stderr(std::process::Stdio::inherit());
    if let Some(tc) = toolchain_override {
        cmd.env("LEAP_TOOLCHAIN", tc).env_remove("LEAP_LEAN_PATH");
    }
    if let Some(src) = src_search_override {
        cmd.env("LEAN_SRC_PATH", src);
    }
    if crate::cli::is_verbose() {
        cmd.env("LEAP_VERBOSE", "1");
    }
    let mut child = cmd
        .spawn()
        .map_err(|e| format!("start the language server's template: {e}"))?;
    child.stdin.take().expect("the template's input").write_all(&serde_json::to_vec(&template).expect("serialize a template"))
        .map_err(|e| format!("start the language server's template: {e}"))?;
    // The template listens before it loads; one that finds its socket taken leaves it to the template there.
    loop {
        if probe(&name) {
            // Reaped once it ends, by the process that inherits it.
            std::mem::forget(child);
            return Ok(name);
        }
        if let Some(status) = child.try_wait().map_err(|e| e.to_string())? {
            if probe(&name) {
                return Ok(name);
            }
            if status.code() == Some(crate::build::partial::EXIT) {
                // Its artifacts, this worker's own: the watchdog evicts them and starts the file's worker again.
                if crate::build::partial::forward_failures(&evict_file(&name)) {
                    leap_sys::process::exit_now(crate::build::partial::EXIT);
                }
                return Err(cache_failure(&name).unwrap_or_else(|| "the leap cache: the language server's template ended on a cache failure".into()));
            }
            return Err(format!("the language server's template ended ({status}) before it listened"));
        }
        std::thread::sleep(Duration::from_millis(20));
    }
}

/// `lsp-template`: the template its input specifies. It listens at its socket first, so that the workers of its
/// base wait for it while it loads, then loads the base and forks a worker for each connection, until the watchdog
/// ends or no worker has run for [`IDLE`]. A base that does not load fails each connection with its error.
pub fn serve() -> i32 {
    lean_rt::obj::prepare_file_build_allocator();
    let mut input = Vec::new();
    if let Err(e) = std::io::stdin().read_to_end(&mut input) {
        eprintln!("leap-lsp-template: read the template: {e}");
        return 1;
    }
    let template: Template = match serde_json::from_slice(&input) {
        Ok(t) => t,
        Err(e) => {
            eprintln!("leap-lsp-template: invalid template: {e}");
            return 1;
        }
    };
    drop(input);
    let name = template.socket();
    let Ok(listener) = UnixListener::bind_addr(&address(&name)) else { return 0 };
    let mut base = match LspBase::load(template.spec, &mut |_| {}) {
        Ok(base) => base,
        Err((_, error)) => {
            fail_connections(listener, &error, evict_file(&name).is_file());
            return 1;
        }
    };
    base.prepare_forks();
    listener.set_nonblocking(true).expect("a nonblocking listener");
    let watchdog = template.watchdog;
    let mut workers: Vec<std::os::fd::OwnedFd> = Vec::new();
    let mut idle_since = Instant::now();
    let mut forks = 0usize;
    loop {
        match listener.accept() {
            Ok((mut stream, _)) => {
                let _ = stream.set_nonblocking(false);
                let _ = stream.set_read_timeout(Some(Duration::from_secs(5)));
                let mut cmd = [0u8; 1];
                if stream.read_exact(&mut cmd).is_err() || cmd[0] != CMD_FORK {
                    continue;
                }
                let _ = stream.set_read_timeout(None);
                forks += 1;
                let kernel = format!("leap-lsp-kernel-{}-{forks}", std::process::id());
                if let Err(e) = base.fork_kernel(&kernel) {
                    fail(stream, &format!("open a kernel session: {e}"));
                    continue;
                }
                match crate::build::recovery::fork_child("a file worker") {
                    crate::build::recovery::Forked::Child => {
                        drop(listener);
                        let code = match base.after_fork(&kernel) {
                            Ok(()) => super::worker::run_forked(base, stream),
                            Err(e) => {
                                fail(stream, &format!("connect to the kernel: {e}"));
                                1
                            }
                        };
                        std::process::exit(code);
                    }
                    crate::build::recovery::Forked::Parent(_, pidfd) => {
                        workers.push(pidfd);
                    }
                }
            }
            Err(e) if e.kind() == std::io::ErrorKind::WouldBlock => {
                if forks >= 1 {
                    base.absorb_learned();
                }
            }
            Err(e) => {
                eprintln!("leap-lsp-template: accept: {e}");
                return 1;
            }
        }
        workers.retain(|w| !crate::build::recovery::exited(w));
        if !workers.is_empty() {
            idle_since = Instant::now();
        }
        if !alive(watchdog) || idle_since.elapsed() > IDLE {
            base.absorb_learned();
            crate::elab::lean_meta::finish_run::<crate::meta::Meta>();
            return 0;
        }
        std::thread::sleep(Duration::from_millis(20));
    }
}

/// Whether the process `pid` runs: it exists and has not ended (an ended process its parent has not reaped yet is a
/// zombie, state `Z`).
fn alive(pid: u32) -> bool {
    std::fs::read_to_string(format!("/proc/{pid}/stat"))
        .is_ok_and(|stat| stat.rsplit_once(')').is_some_and(|(_, rest)| rest.trim_start().chars().next() != Some('Z')))
}

/// Fail the waiting connections. When the watchdog can evict a failed artifact it will immediately
/// start a fresh template, so release the name before notifying it. Otherwise keep serving the error.
fn fail_connections(listener: UnixListener, error: &str, retry: bool) {
    listener.set_nonblocking(true).expect("a nonblocking listener");
    if retry {
        let mut waiting = Vec::new();
        while let Ok((stream, _)) = listener.accept() { waiting.push(stream); }
        drop(listener);
        for stream in waiting { fail_waiting(stream, error); }
        return;
    }
    let start = Instant::now();
    while start.elapsed() < IDLE {
        match listener.accept() {
            Ok((stream, _)) => fail_waiting(stream, error),
            Err(_) => std::thread::sleep(Duration::from_millis(20)),
        }
    }
}

/// Tell the watchdog its session cannot open: `error`, as the first message of its stream.
fn fail_waiting(mut stream: UnixStream, error: &str) {
    let _ = stream.set_nonblocking(false);
    let _ = stream.set_read_timeout(Some(Duration::from_secs(2)));
    let mut cmd = [0u8; 1];
    if stream.read_exact(&mut cmd).is_ok() && cmd[0] == CMD_FORK { fail(stream, error); }
}

fn fail(mut stream: UnixStream, error: &str) {
    let _ = crate::lsp::jsonrpc::write_message(&mut stream, &super::jsonrpc::Message::notification(
        "$/leap/templateFailed",
        serde_json::json!({ "message": error }),
    ));
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A template is its base's: specifications equal but for their base's identity, as of a dependency set whose base
    /// changed in place at the same size, are two templates; equal ones, as before and after a change of the set past
    /// the base, are one.
    #[test]
    fn a_template_is_of_its_base_identity() {
        let template = |key: u8| Template {
            spec: BaseSpec {
                set_dir: "/set".into(),
                base: crate::build::lsp_env::BaseOf::Layer(3),
                base_key: [key; 32],
                roots: vec!["A".into()],
                build_modules: vec![],
                natives: Default::default(),
                precompiled: vec![],
            },
            toolchain: None,
            src_search_path: None,
            watchdog: 1,
        };
        assert_eq!(template(1).socket(), template(1).socket());
        assert_ne!(template(1).socket(), template(2).socket());
    }
}
