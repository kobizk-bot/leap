//! Lean 4.35 Language Server Protocol implementation (`ideas/language-server.md`).
//!
//! Architecture:
//! - Watchdog (`watchdog.rs`): owns client stdio JSON-RPC framing, `initialize`/`initialized`,
//!   per-file `leap-elab lsp-worker` process supervision, request routing, and clean shutdown.
//! - Worker (`worker.rs`): per-file process owning a `FileMap`, incremental elaboration session
//!   (`build::lsp_env::LspSession`), per-command snapshots, diagnostics, and `$/lean/fileProgress`.
//! - Template (`template.rs`): per-dependency-set process that loads the set once and forks each file's worker.
#![forbid(unsafe_code)]
pub mod file_map;
pub mod jsonrpc;
pub mod protocol;
pub mod refs;
pub mod template;
pub mod watchdog;
pub mod worker;

use std::fs::File;
use std::io::{self, BufWriter};
use std::sync::atomic::{AtomicBool, Ordering};

static LSP_CANCELLED: AtomicBool = AtomicBool::new(false);

/// Set cooperative cancellation for an in-flight LSP worker elaboration.
pub(crate) fn set_cancelled(cancelled: bool) {
    LSP_CANCELLED.store(cancelled, Ordering::Release);
}

/// Fast check polled by `Meta::over_heartbeats()` to abort stale elaborations immediately.
#[inline]
pub(crate) fn is_cancelled() -> bool {
    LSP_CANCELLED.load(Ordering::Relaxed)
}

/// Detach the JSON-RPC protocol stream from fd 1 (`stdout`) and redirect fd 1 -> fd 2 (`stderr`),
/// setting `FD_CLOEXEC` on the protocol handle so neither stray stdout writes nor child processes
/// can corrupt or hold open the LSP wire stream.
pub(crate) fn take_protocol_stdout() -> io::Result<BufWriter<File>> {
    use std::os::fd::AsFd;
    let dup = std::io::stdout().as_fd().try_clone_to_owned()?;
    let _ = leap_sys::process::dup2(2, 1);
    Ok(BufWriter::new(File::from(dup)))
}

/// Entry point for `lean --server`, `lake serve`, and `leap serve`.
pub fn serve(args: &[String], lake_mode: bool) -> i32 {
    watchdog::run(args, lake_mode)
}

/// Entry point for `leap-elab lsp-worker` and `lean --worker`.
pub fn worker(args: &[String]) -> i32 {
    worker::run(args)
}
