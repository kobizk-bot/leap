//! `leap-launch`: the start of every program executable `leap build` makes (`launch/format.rs`). It runs the program
//! with its arguments on the runtime its payload names (`leap-elab run-program EXECUTABLE ARG…`), in its own process.
#[path = "../launch/format.rs"]
mod format;

use std::os::unix::process::CommandExt;

fn main() {
    let exe = std::env::current_exe().expect("this executable");
    let payload = format::read(&exe).unwrap_or_else(|e| {
        eprintln!("error: {e}");
        std::process::exit(1)
    });
    let error = std::process::Command::new(&payload.runtime).arg("run-program").arg(&exe).args(std::env::args_os().skip(1)).exec();
    eprintln!("error: {}: {error}", payload.runtime);
    std::process::exit(1)
}
