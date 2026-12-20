//! Program executables (`launch/format.rs`): `leap build` makes one for each executable target ([`write_executable`]),
//! and leap-elab runs it (`run-program`, [`run_program`]) on the toolchain dependency set the program was built over,
//! installed as leap's toolchain: the runtime's own images and native code are that set's, so a run reads no stock
//! file. The program's dependency set is made once from the user cache's artifacts (`~/.cache/leap/sets/KEY`).
#[path = "launch/format.rs"]
mod format;

pub use format::Payload;
use crate::artifact::{Hash, hex, of_hex};
use crate::build::deps::DependencySet;
use std::path::{Path, PathBuf};

/// Write the program executable `file`: the `leap-launch` beside this binary, followed by `payload`.
pub fn write_executable(file: &Path, payload: &Payload) {
    use std::os::unix::fs::PermissionsExt;
    let launcher = std::env::current_exe().expect("this executable").with_file_name("leap-launch");
    let mut bytes = std::fs::read(&launcher).unwrap_or_else(|e| fail(&format!("{}: {e}", launcher.display())));
    format::append(&mut bytes, payload);
    std::fs::create_dir_all(file.parent().expect("the executable's directory")).unwrap_or_else(|e| fail(&format!("{}: {e}", file.display())));
    // Written beside its place and renamed into it, so that a running program's file is never rewritten in place.
    let staging = file.with_extension("tmp");
    std::fs::write(&staging, &bytes).unwrap_or_else(|e| fail(&format!("{}: {e}", staging.display())));
    std::fs::set_permissions(&staging, std::fs::Permissions::from_mode(0o755)).expect("make the executable executable");
    std::fs::rename(&staging, file).unwrap_or_else(|e| fail(&format!("{}: {e}", file.display())));
}

/// `run-program EXECUTABLE ARG…`: the program executable `exe` run with the arguments `args`, its exit status. Its
/// toolchain is the installed one only when that is the set it was built over, and it runs only on a set that has
/// leap's own LeapMeta (the runtime's images all artifacts).
pub fn run_program(exe: &Path, args: &[String]) -> i32 {
    run_program_with_env(exe, args, &[])
}

pub fn run_program_with_env(exe: &Path, args: &[String], env: &[(String, Option<String>)]) -> i32 {
    let payload = format::read(exe).unwrap_or_else(|e| fail(&e));
    let toolchain_dir = crate::cli::toolchain_set();
    let toolchain = DependencySet::load(&toolchain_dir);
    if hex(&toolchain.key()) != payload.toolchain {
        fail(&format!("{}: the toolchain it was built with is not the installed one ({}); rerun `leap build`",
            exe.display(), toolchain_dir.display()));
    }
    if !toolchain.names().any(|m| m == "LeapMeta") {
        fail(&format!("the installed toolchain set {} has no LeapMeta: a program runs on leap's own", toolchain_dir.display()));
    }
    let set = program_set(exe, &toolchain, &payload.modules, payload.base);
    crate::cli::use_toolchain(&toolchain_dir);
    let exe = std::path::absolute(exe).expect("an absolute path");
    let (code, _, output) = crate::cli::run_main_with_env(&set, &payload.root, args, &exe, &std::env::current_dir().expect("the current directory"), env);
    std::io::Write::write_all(&mut std::io::stdout(), &output).expect("print the program's output");
    code
}

/// The dependency set of `modules` (a `modules.txt`, the toolchain set's modules first), its first `base_layer` the set the
/// program's own modules were built over, made from the user cache's artifacts the first time and kept as a root of the
/// cache.
fn program_set(exe: &Path, toolchain: &DependencySet, modules: &str, base_layer: usize) -> PathBuf {
    let listed: Vec<(String, Hash)> = modules.lines().map(|line| {
        let (module, hash) = line.split_once(' ').unwrap_or_else(|| fail(&format!("{}: a malformed module list", exe.display())));
        (module.to_owned(), of_hex(hash).unwrap_or_else(|e| fail(&format!("{}: {module}'s artifact hash: {e}", exe.display()))))
    }).collect();
    let base: Vec<(String, Hash)> = toolchain.modules.iter().map(|m| (m.header.module.clone(), m.hash)).collect();
    if listed.len() < base.len() || listed[..base.len()] != base[..] {
        fail(&format!("{}: its modules are not over the installed toolchain's; rerun `leap build`", exe.display()));
    }
    let layers = crate::build::deps::Layers { toolchain: toolchain.modules.len(), base: base_layer };
    // Named by its modules and its layers over the toolchain.
    let mut key = blake3::Hasher::new();
    key.update(&DependencySet::key_of(listed.iter().map(|(_, h)| h)));
    key.update(layers.text().as_bytes());
    let key: Hash = *key.finalize().as_bytes();
    let cache = crate::elab::lean_meta::cache_dir();
    let dir = cache.join("sets").join(hex(&key));
    if !dir.join("modules.txt").is_file() {
        // Outside a leap command, a read-only home cache can hold no program set, and a sandboxed build's modules are in
        // its run's cache.
        if crate::elab::lean_meta::cache_base_dir().is_none()
            && let Ok(Some(home)) = crate::elab::lean_meta::read_only_home()
        {
            fail(&format!("{}: {} is read-only and lacks this program's modules: run it with `leap exe` in its workspace",
                exe.display(), home.display()));
        }
        let store = cache.join("artifacts");
        let own = &listed[base.len()..];
        // A run that caches apart from the read-only home cache took the modules the home cache had from there.
        if crate::elab::lean_meta::cache_base_dir().is_some() {
            let user = crate::build::user_cache::UserCache::open();
            for (_, h) in own {
                if !crate::artifact::path(&store, h).is_file() && crate::artifact::path(user.store(), h).is_file() {
                    user.fetch(h, &store);
                }
            }
        }
        if let Some((module, _)) = own.iter().find(|(_, h)| !crate::artifact::path(&store, h).is_file()) {
            fail(&format!("{}: {module}'s artifact is not in the user cache ({}); rerun `leap build`", exe.display(), store.display()));
        }
        std::fs::create_dir_all(dir.parent().expect("the sets' directory")).unwrap_or_else(|e| fail(&format!("{}: {e}", dir.display())));
        DependencySet::write(&dir, toolchain, &store, own, &toolchain.dir.join("head.jsonl"), Some(layers)).unwrap_or_else(|e| fail(&e));
    }
    // The cache keeps what a root names.
    let roots = cache.join("roots");
    let root = roots.join(hex(&key));
    std::fs::create_dir_all(&roots).unwrap_or_else(|e| fail(&format!("{}: {e}", roots.display())));
    if root.symlink_metadata().is_err() {
        std::os::unix::fs::symlink(&dir, &root).unwrap_or_else(|e| fail(&format!("{}: {e}", root.display())));
    }
    dir
}

fn fail(message: &str) -> ! {
    eprintln!("error: {message}");
    std::process::exit(1)
}
