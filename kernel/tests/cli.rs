use std::process::{Command, Stdio};

fn checker() -> Command {
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_leap-kernel"));
    cmd.stdin(Stdio::null()).env("KERNEL_THREADS", "1");
    cmd
}

#[test]
fn startup_error_is_not_a_verdict() {
    let result = checker().env("KERNEL_THREADS", "0").output().unwrap();
    assert_eq!(result.status.code(), Some(3));
}

#[test]
fn worker_panic_is_not_a_verdict() {
    // Writing the diagnostic to a closed pipe panics in the commit thread.
    let (reader, stderr) = std::io::pipe().unwrap();
    drop(reader);
    let result = checker().stderr(stderr).status().unwrap();
    assert_eq!(result.code(), Some(3));
}
