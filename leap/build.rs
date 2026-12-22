use sha2::{Digest, Sha256};
use std::{fs, path::{Path, PathBuf}, process::Command};

fn bytes(hash: &mut blake3::Hasher, value: &[u8]) {
    hash.update(&(value.len() as u64).to_le_bytes());
    hash.update(value);
}

fn input(hash: &mut blake3::Hasher, path: &Path) {
    println!("cargo:rerun-if-changed={}", path.display());
    bytes(hash, path.as_os_str().as_encoded_bytes());
    if path.is_dir() {
        let mut entries: Vec<_> = fs::read_dir(path).unwrap().map(|e| e.unwrap().path()).collect();
        entries.sort();
        for entry in entries { input(hash, &entry); }
    } else {
        bytes(hash, &fs::read(path).unwrap());
    }
}

fn lean_sources(dir: &Path, sources: &mut Vec<PathBuf>) {
    println!("cargo:rerun-if-changed={}", dir.display());
    for entry in fs::read_dir(dir).unwrap() {
        let entry = entry.unwrap();
        let path = entry.path();
        if entry.file_type().unwrap().is_dir() {
            lean_sources(&path, sources);
        } else if path.extension().is_some_and(|ext| ext == "lean") {
            sources.push(path);
        }
    }
}

fn leapmeta_key(build_id: &mut blake3::Hasher) {
    let root = Path::new("lean-meta");
    let mut files = vec![root.join("LeapMeta.lean")];
    lean_sources(&root.join("LeapMeta"), &mut files);
    let mut sources: Vec<_> = files.into_iter().map(|file| {
        let relative = file.strip_prefix(root).unwrap();
        let name = relative.iter().map(|part| part.to_str().expect("UTF-8 Lean source path"))
            .collect::<Vec<_>>().join("/");
        (name, file)
    }).collect();
    sources.sort_unstable_by(|(a, _), (b, _)| a.cmp(b));

    // Keep the relative path, byte length and source framing in sync with bench/leapmeta-key.py.
    let mut key = Sha256::new();
    for (name, file) in sources {
        println!("cargo:rerun-if-changed={}", file.display());
        let source = fs::read(&file).unwrap();
        key.update(name.as_bytes());
        key.update(b"\0");
        key.update(source.len().to_string().as_bytes());
        key.update(b"\0");
        key.update(&source);
        bytes(build_id, file.as_os_str().as_encoded_bytes());
        bytes(build_id, &source);
    }
    println!("cargo:rustc-env=LEAP_META_KEY={:x}", key.finalize());
}

fn main() {
    // Cargo runs build scripts in the package root and can reuse the executable across checkouts.
    lean_version(Path::new("lean-meta/lean-toolchain"));
    // A build's native libraries link C code compiled against Lean's `lean.h`: it calls the runtime's C ABI
    // (`lean_rt::capi`) and mimalloc, which resolve against the executable's exports when the library is loaded, as do
    // the C definitions of `@[export]` declarations (`leap_call_export`).
    println!("cargo:rustc-link-arg-bins=-Wl,--export-dynamic-symbol=lean_*");
    println!("cargo:rustc-link-arg-bins=-Wl,--export-dynamic-symbol=mi_*");
    println!("cargo:rustc-link-arg-bins=-Wl,--export-dynamic-symbol=leap_call_export");
    let mut hash = blake3::Hasher::new();
    for path in ["build.rs", "Cargo.toml", "Cargo.lock", "src",
        "leap-sys/build.rs", "leap-sys/Cargo.toml", "leap-sys/src",
        "lean-rt/build.rs", "lean-rt/Cargo.toml", "lean-rt/Cargo.lock", "lean-rt/src",
        "../kernel/build.rs", "../kernel/Cargo.toml", "../kernel/Cargo.lock", "../kernel/src"]
    {
        input(&mut hash, Path::new(path));
    }
    leapmeta_key(&mut hash);
    toolchain(&mut hash);
    println!("cargo:rustc-env=LEAP_BUILD_ID={}", hash.finalize());
    // The images' startup caches (`startup/`: their extension entry index and the runtime's function directory) are
    // made by lean-rt's loader and the image index alone, so other changes to the binary keep them.
    let mut images = blake3::Hasher::new();
    for path in ["lean-rt/build.rs", "lean-rt/Cargo.toml", "lean-rt/Cargo.lock", "lean-rt/src", "src/elab/lean_meta/image_index.rs"] {
        input(&mut images, Path::new(path));
    }
    toolchain(&mut images);
    println!("cargo:rustc-env=LEAP_IMAGE_CACHE_ID={}", images.finalize());
    version_info();
}

/// Embed `LEAP_VERSION` and `LEAP_COMMIT` for `leap --version` / `lean --version`.
/// Kept outside `LEAP_BUILD_ID` so commit/tag metadata does not invalidate runtime caches.
fn version_info() {
    println!("cargo:rerun-if-env-changed=LEAP_VERSION");
    println!("cargo:rerun-if-env-changed=LEAP_COMMIT");

    let git = |args: &[&str]| -> Option<String> {
        let out = Command::new("git").args(args).output().ok()?;
        out.status.success().then(|| String::from_utf8_lossy(&out.stdout).trim().to_owned())
            .filter(|s| !s.is_empty())
    };
    if let Some(head_path) = git(&["rev-parse", "--git-path", "HEAD"]) {
        println!("cargo:rerun-if-changed={head_path}");
        if let Ok(head) = fs::read_to_string(&head_path)
            && let Some(sym) = head.trim().strip_prefix("ref: ")
            && let Some(ref_path) = git(&["rev-parse", "--git-path", sym])
            && Path::new(&ref_path).exists()
        {
            println!("cargo:rerun-if-changed={ref_path}");
        }
    }
    if let Some(packed) = git(&["rev-parse", "--git-path", "packed-refs"])
        && Path::new(&packed).exists()
    {
        println!("cargo:rerun-if-changed={packed}");
    }

    let env_non_empty = |k: &str| std::env::var(k).ok().map(|v| v.trim().to_owned()).filter(|v| !v.is_empty());
    let version = env_non_empty("LEAP_VERSION")
        .map(|v| v.strip_prefix('v').unwrap_or(&v).to_owned())
        .or_else(|| {
            let desc = git(&["describe", "--tags", "--match", "v*", "--long"])?;
            // Format: <tag>-<distance>-g<sha>
            let (before_sha, _) = desc.rsplit_once("-g")?;
            let (tag, dist) = before_sha.rsplit_once('-')?;
            let base = tag.strip_prefix('v').unwrap_or(tag);
            if dist == "0" {
                Some(base.to_owned())
            } else {
                Some(format!("{base}+{dist}"))
            }
        })
        .unwrap_or_else(|| env!("CARGO_PKG_VERSION").to_owned());
    let commit = env_non_empty("LEAP_COMMIT")
        .or_else(|| git(&["rev-parse", "--short=10", "HEAD"]))
        .unwrap_or_else(|| "unknown".to_owned());

    println!("cargo:rustc-env=LEAP_VERSION={version}");
    println!("cargo:rustc-env=LEAP_COMMIT={commit}");
}

/// The compiler and the build's configuration.
fn toolchain(hash: &mut blake3::Hasher) {
    let rustc = std::env::var_os("RUSTC").unwrap();
    let version = Command::new(rustc).arg("-vV").output().unwrap();
    assert!(version.status.success());
    bytes(hash, &version.stdout);
    for name in ["TARGET", "PROFILE", "OPT_LEVEL", "DEBUG", "CARGO_ENCODED_RUSTFLAGS", "RUSTFLAGS",
        "RUSTC_WRAPPER", "RUSTC_WORKSPACE_WRAPPER", "CARGO_INCREMENTAL"]
    {
        println!("cargo:rerun-if-env-changed={name}");
        bytes(hash, name.as_bytes());
        bytes(hash, std::env::var(name).unwrap_or_default().as_bytes());
    }
    let mut config: Vec<_> = std::env::vars().filter(|(key, _)| key.starts_with("CARGO_CFG_")
        || key.starts_with("CARGO_FEATURE_") || key.starts_with("CARGO_PROFILE_")).collect();
    config.sort();
    for (key, value) in config {
        println!("cargo:rerun-if-env-changed={key}");
        bytes(hash, key.as_bytes());
        bytes(hash, value.as_bytes());
    }
}

/// The Lean version leap targets, from its one source, `leap/lean-meta/lean-toolchain` (`leanprover/lean4:vX.Y.Z`), as
/// the crate's environment: LEAN_TOOLCHAIN, LEAN_VERSION (X.Y.Z), LEAN_VERSION_MAJOR, _MINOR and _PATCH, LEAN_ELAN (elan's
/// directory of the toolchain) and LEAN_GITHASH (the toolchain's `lean --githash`). Returns LEAN_ELAN.
fn lean_version(file: &std::path::Path) -> String {
    println!("cargo:rerun-if-changed={}", file.display());
    let toolchain = std::fs::read_to_string(file).unwrap_or_else(|e| panic!("{}: {e}", file.display())).trim().to_string();
    let version = toolchain.strip_prefix("leanprover/lean4:v").unwrap_or_else(|| panic!("{}: not leanprover/lean4:vX.Y.Z", file.display())).to_string();
    let parts: Vec<&str> = version.split('.').collect();
    assert!(parts.len() == 3 && parts.iter().all(|p| p.parse::<u64>().is_ok()), "{}: not a Lean release X.Y.Z: {version}", file.display());
    let elan = format!("leanprover--lean4---v{version}");
    let lean = std::path::PathBuf::from(std::env::var("HOME").unwrap()).join(".elan/toolchains").join(&elan).join("bin/lean");
    let githash = std::process::Command::new(&lean).arg("--githash").output().unwrap_or_else(|e| panic!("{}: {e}", lean.display()));
    assert!(githash.status.success(), "{} --githash failed", lean.display());
    let githash = String::from_utf8(githash.stdout).unwrap().trim().to_string();
    println!("cargo:rerun-if-changed={}", lean.display());
    for (name, value) in [("LEAN_TOOLCHAIN", toolchain.as_str()), ("LEAN_VERSION", version.as_str()), ("LEAN_VERSION_MAJOR", parts[0]),
        ("LEAN_VERSION_MINOR", parts[1]), ("LEAN_VERSION_PATCH", parts[2]), ("LEAN_ELAN", elan.as_str()), ("LEAN_GITHASH", githash.as_str())] {
        println!("cargo:rustc-env={name}={value}");
    }
    elan
}
