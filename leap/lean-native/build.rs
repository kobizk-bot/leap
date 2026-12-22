use std::path::PathBuf;
use std::process::Command;

#[cfg(target_arch = "x86_64")]
const RUSTLIB_BIN: &str = "lib/rustlib/x86_64-unknown-linux-gnu/bin";
#[cfg(target_arch = "aarch64")]
const RUSTLIB_BIN: &str = "lib/rustlib/aarch64-unknown-linux-gnu/bin";

fn main() {
    println!("cargo:rerun-if-changed=build.rs");
    let rustc = std::env::var_os("RUSTC").expect("RUSTC");

    let sysroot_out = Command::new(&rustc)
        .args(["--print", "sysroot"])
        .output()
        .expect("rustc --print sysroot");
    assert!(sysroot_out.status.success(), "rustc --print sysroot failed");
    let sysroot = String::from_utf8(sysroot_out.stdout)
        .expect("UTF-8 rustc sysroot")
        .trim()
        .to_owned();
    assert!(!sysroot.is_empty(), "empty rustc sysroot");
    let tools_dir = PathBuf::from(&sysroot).join(RUSTLIB_BIN);
    for tool in ["opt", "llc", "rust-lld"] {
        println!("cargo:rerun-if-changed={}", tools_dir.join(tool).display());
    }

    let rustc_v = Command::new(&rustc)
        .arg("-vV")
        .output()
        .expect("rustc -vV");
    assert!(rustc_v.status.success(), "rustc -vV failed");
    let rustc_v_str = String::from_utf8(rustc_v.stdout).expect("UTF-8 rustc -vV");
    let field = |prefix: &str| {
        rustc_v_str
            .lines()
            .find_map(|line| line.strip_prefix(prefix))
            .map(str::trim)
            .filter(|s| !s.is_empty())
            .unwrap_or_else(|| panic!("missing `{prefix}` in `rustc -vV`"))
    };
    let llvm_version = field("LLVM version:");
    let release = field("release:");
    let commit = field("commit-hash:");

    println!("cargo:rustc-env=LEAP_BUILD_LLVM_TOOLS={}", tools_dir.display());
    println!("cargo:rustc-env=LEAP_LLVM_VERSION=LLVM {llvm_version} (rustc {release} {commit})");
}
