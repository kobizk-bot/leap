//! Lean 4.35's IR compiled ahead of time to native code through LLVM, for lean-rt (`lean_rt::native`): the emitter
//! ([`emit`]), and the steps from LLVM IR to a library. LLVM is the Rust toolchain's (`llvm-tools`: `opt`, `llc`,
//! `rust-lld`), pinned with it.
#![forbid(unsafe_code)]
pub mod emit;

use lean_rt::images::Images;
use lean_rt::obj::*;
use lean_rt::views::IrDecl;
use std::path::{Path, PathBuf};
use std::process::Command;
use lean_rt::native::hex;

/// The functions placed together in an environment's library (`lean_hot`), so that a run's code fills few pages: those
/// that ran in the workloads leap is measured on, as `LEAP_NATIVE=profile` reports them (`profile-env.sh`).
pub const HOT: &str = include_str!("../hot.txt");

/// The key of the toolchain's library for one binary (`binary`, the hash of its content, which includes this compiler,
/// the hot functions and the functions the runtime does not run from their IR), the modules `modules` (names and image
/// hashes) and whether the library profiles.
pub fn toolchain_key<S: AsRef<str>>(binary: &[u8], modules: impl IntoIterator<Item = (S, [u8; 32])>, profile: bool) -> String {
    let mut h = blake3::Hasher::new();
    h.update(binary);
    h.update(&[profile as u8]);
    for (name, image) in modules {
        h.update(name.as_ref().as_bytes());
        h.update(b"\n");
        h.update(&image);
    }
    hex(&h.finalize().as_bytes()[..16])
}

/// Compile the IR of the modules of `images` to the library `lib`, each function marking that it ran with `profile`
/// (`Rt::native_ran`), the hot functions ([`HOT`]) placed together otherwise, the modules' calls of one another's
/// functions direct (`emit::exported`). Each module's object file is kept in `dir/objects` by the hash of this compiler
/// and of its LLVM IR, so a module is compiled again only when what it compiles to changes. Says on stderr what it
/// compiled. `image_hash` names each module's image (its name and file) as the runtime loading the library does.
pub fn build_env(images: &Images, image_hash: &dyn Fn(&str, &Path) -> Result<[u8; 32], String>, profile: bool, indirect: rustc_hash::FxHashSet<String>,
                 dir: &Path, lib: &Path) -> Result<(), String> {
    let objects_dir = dir.join("objects");
    let work = dir.join("work");
    std::fs::create_dir_all(&objects_dir).map_err(|e| e.to_string())?;
    std::fs::create_dir_all(&work).map_err(|e| e.to_string())?;
    let id = compiler_id();
    let bin = tools();
    let modules: Vec<(String, Ref<'_, lean_rt::views::Name>, std::path::PathBuf, (usize, usize), Vec<Ref<'_, IrDecl>>)> = images.modules().iter().enumerate().filter_map(|(i, m)| {
        let decls: Vec<Ref<'_, IrDecl>> = Images::ir_decls(m)?.iter().collect();
        let name = images.module_name(i);
        (!decls.is_empty()).then(|| (lean_rt::name::to_string(name), name, m.path.clone(), (m.ir.begin, m.ir.size), decls))
    }).collect();
    let exported = emit::exported(&modules.iter().map(|m| (m.4.clone(), m.3)).collect::<Vec<_>>(), &indirect);
    let layout = emit::Layout { profile, hot: if profile { Default::default() } else { HOT.lines().map(String::from).collect() }, indirect, exported };
    let t = std::time::Instant::now();
    let mut objects = Vec::new();
    let mut symbols = Vec::new();
    let mut jobs = Vec::new();
    for (name, n, path, image, decls) in &modules {
        let image_hash = image_hash(name, path).map_err(|e| format!("{name}: {e}"))?;
        // A module's object depends on the functions of the others it calls directly: it is kept by its LLVM IR.
        let symbol = format!("leap_desc_{}", hex(&blake3::hash(name.as_bytes()).as_bytes()[..16]));
        let ll_text = emit::emit_module(*n, &image_hash, emit::Source::Image(image.0, image.1), decls, &symbol, &layout);
        let mut h = blake3::Hasher::new();
        h.update(&id);
        h.update(&[layout.profile as u8]);
        h.update(ll_text.as_bytes());
        let key = hex(&h.finalize().as_bytes()[..16]);
        let obj = objects_dir.join(format!("{key}.o"));
        if !used(&obj) {
            let ll = work.join(format!("{key}-{}.ll", std::process::id()));
            std::fs::write(&ll, ll_text).map_err(|e| e.to_string())?;
            jobs.push((name.clone(), ll, obj.clone()));
        }
        objects.push(obj);
        symbols.push(symbol);
    }
    let compiled = jobs.len();
    let jobs = std::sync::Mutex::new(jobs);
    let failed = std::sync::Mutex::new(Vec::new());
    let workers = std::thread::available_parallelism().map_or(4, |n| n.get());
    std::thread::scope(|s| {
        for _ in 0..workers {
            s.spawn(|| loop {
                let Some((name, ll, obj)) = jobs.lock().unwrap().pop() else { break };
                if let Err(e) = compile(&bin, &ll, &obj, layout.profile) {
                    failed.lock().unwrap().push(format!("{name}: {e}"));
                }
            });
        }
    });
    let failed = failed.into_inner().unwrap();
    if !failed.is_empty() {
        return Err(failed.join("\n"));
    }
    link(&bin, &work, &symbols, &objects, lib, layout.profile)?;
    prune(dir);
    eprintln!("[native] {}: {} modules, {compiled} compiled, in {:.0?}", lib.display(), objects.len(), t.elapsed());
    Ok(())
}

/// The code of a module the host built (a package's module that Lake precompiles), compiled from its IR declarations:
/// its LLVM IR, the key its library is kept by (this compiler and that IR), and its descriptor's symbol.
pub struct ModuleCode {
    pub ll: String,
    pub key: String,
    symbol: String,
}

/// Module `name`'s code from its IR declarations `decls`, the functions the runtime does not run from their IR
/// (`indirect`) called through its table.
pub fn module_code(name: Ref<'_, lean_rt::views::Name>, decls: &[Ref<'_, IrDecl>], indirect: rustc_hash::FxHashSet<String>) -> ModuleCode {
    let symbol = format!("leap_desc_{}", hex(&blake3::hash(lean_rt::name::to_string(name).as_bytes()).as_bytes()[..16]));
    let layout = emit::Layout { profile: false, hot: Default::default(), indirect, exported: Default::default() };
    let ll = emit::emit_module(name, &[0; 32], emit::Source::Declarations, decls, &symbol, &layout);
    let mut h = blake3::Hasher::new();
    h.update(&compiler_id());
    h.update(ll.as_bytes());
    ModuleCode { key: hex(&h.finalize().as_bytes()[..16]), ll, symbol }
}

/// Compile `code` to the library `lib`, its object kept in `dir/objects` by its key.
pub fn build_module(code: &ModuleCode, dir: &Path, lib: &Path) -> Result<(), String> {
    let bin = tools();
    let obj = object(&bin, &code.ll, &code.key, dir)?;
    link(&bin, &dir.join("work"), std::slice::from_ref(&code.symbol), &[obj], lib, false)
}

/// The C definitions of a module's `@[export]` declarations (`emit::emit_exports`): its LLVM IR and the key its library
/// is kept by (this compiler and that IR).
pub struct ExportCode {
    pub ll: String,
    pub key: String,
}

/// The C definitions of the `@[export]` declarations `exports` (each a declaration and its symbol), of IR declarations
/// among `decls`.
pub fn export_code(decls: &[Ref<'_, IrDecl>], exports: &[(Ref<'_, lean_rt::views::Name>, String)]) -> Result<ExportCode, String> {
    let ll = emit::emit_exports(decls, exports)?;
    let mut h = blake3::Hasher::new();
    h.update(&compiler_id());
    h.update(ll.as_bytes());
    Ok(ExportCode { key: hex(&h.finalize().as_bytes()[..16]), ll })
}

/// Compile `code` to the library `lib` (`lean_rt::capi::load_exports` loads it), its object kept in `dir/objects` by
/// its key.
pub fn build_exports(code: &ExportCode, dir: &Path, lib: &Path) -> Result<(), String> {
    let bin = tools();
    let obj = object(&bin, &code.ll, &code.key, dir)?;
    let tmp = lib.with_extension(format!("so.tmp{}", std::process::id()));
    run(Command::new(bin.join("rust-lld")).args(["-flavor", "gnu", "-shared", "--strip-all", "-o"]).arg(&tmp).arg(&obj))?;
    std::fs::rename(&tmp, lib).map_err(|e| e.to_string())
}

/// The object of LLVM IR `ll`, kept in `dir/objects` by `key`: compiled unless kept.
fn object(bin: &Path, ll: &str, key: &str, dir: &Path) -> Result<PathBuf, String> {
    let objects_dir = dir.join("objects");
    let work = dir.join("work");
    std::fs::create_dir_all(&objects_dir).map_err(|e| e.to_string())?;
    std::fs::create_dir_all(&work).map_err(|e| e.to_string())?;
    let obj = objects_dir.join(format!("{key}.o"));
    if !used(&obj) {
        let file = work.join(format!("{key}-{}.ll", std::process::id()));
        std::fs::write(&file, ll).map_err(|e| e.to_string())?;
        compile(bin, &file, &obj, false)?;
    }
    Ok(obj)
}

/// What the compiled code depends on besides a module's IR: this compiler and the runtime's native interface.
/// What the native cache (`dir` of [`build_env`]: the object files and the compiler's work files) may hold, in bytes.
const CACHE_BYTES: u64 = 12 << 30;

/// How long after its last use an entry is kept whatever the cache's size: a process that found a library or an object
/// uses it within that time (maps it or links it); a mapped library stays usable after its file is removed.
const KEEP_USED: std::time::Duration = std::time::Duration::from_secs(3600);

/// Whether the cache entry `path` exists, marking it used now (its modification time) if so.
pub fn used(path: &Path) -> bool {
    std::fs::File::open(path).is_ok_and(|f| {
        let _ = f.set_modified(std::time::SystemTime::now());
        true
    })
}

/// Bound the native cache in `dir` to [`CACHE_BYTES`]: remove the entries used least recently, but none used within
/// [`KEEP_USED`]. Several processes may prune at once; a file another one removed first is skipped.
pub fn prune(dir: &Path) {
    let mut entries = Vec::new();
    for sub in ["objects", "work"] {
        let Ok(rd) = std::fs::read_dir(dir.join(sub)) else { continue };
        for e in rd.flatten() {
            let Ok(m) = e.metadata() else { continue };
            if m.is_file() && let Ok(t) = m.modified() {
                entries.push((t, m.len(), e.path()));
            }
        }
    }
    let mut total: u64 = entries.iter().map(|e| e.1).sum();
    if total <= CACHE_BYTES { return; }
    entries.sort_unstable_by_key(|e| e.0);
    let now = std::time::SystemTime::now();
    for (t, size, path) in entries {
        if total <= CACHE_BYTES || now.duration_since(t).is_ok_and(|age| age < KEEP_USED) { break; }
        if std::fs::remove_file(&path).is_ok() { total -= size; }
    }
}

/// Remove the files in `dir` (libraries and what goes with them) unused for `age`, as [`used`] marks them: the libraries a
/// binary has built for toolchains it no longer runs with.
pub fn prune_libraries(dir: &Path, age: std::time::Duration) {
    let Ok(rd) = std::fs::read_dir(dir) else { return };
    let now = std::time::SystemTime::now();
    for e in rd.flatten() {
        if let Ok(m) = e.metadata() && m.is_file() && m.modified().is_ok_and(|t| now.duration_since(t).is_ok_and(|a| a > age)) {
            let _ = std::fs::remove_file(e.path());
        }
    }
}

/// Identify the emitter and the runtime interface its generated code uses.
pub fn compiler_id() -> [u8; 32] {
    let mut h = blake3::Hasher::new();
    h.update(include_bytes!("emit.rs"));
    h.update(include_bytes!("lib.rs"));
    h.update(include_bytes!("../../lean-rt/src/native/abi.rs"));
    h.update(include_bytes!("../../lean-rt/src/prog.rs"));
    h.update(&lean_rt::native::VERSION.to_le_bytes());
    h.update(&[lean_rt::native::CHECKED as u8, lean_rt::native::HEAP_CHECK as u8]);
    let (max_objs, max_scalar_words, max_ssize, has_usize) = emit::HOST_EXTERNAL_BOUNDS;
    h.update(&max_objs.to_le_bytes());
    h.update(&max_scalar_words.to_le_bytes());
    h.update(&max_ssize.to_le_bytes());
    h.update(&[has_usize as u8]);
    h.update(OPT.join(" ").as_bytes());
    *h.finalize().as_bytes()
}

const OPT: &[&str] = &["-O3", "-mtriple=x86_64-unknown-linux-gnu", "-mcpu=x86-64-v3"];
const LLC: &[&str] = &["-O3", "-mtriple=x86_64-unknown-linux-gnu", "-mcpu=x86-64-v3", "-relocation-model=pic", "-filetype=obj"];

/// Where the toolchain's LLVM tools are, found once per process.
/// A packaged release bundles `opt`, `llc` and `rust-lld` under `<release>/sysroot/lib/rustlib/x86_64-unknown-linux-gnu/bin`
/// beside `bin/leap-elab`; development builds outside a release fall back to `rustc --print sysroot`.
pub fn tools() -> PathBuf {
    static TOOLS: std::sync::OnceLock<PathBuf> = std::sync::OnceLock::new();
    TOOLS.get_or_init(|| {
        if let Ok(exe) = std::env::current_exe()
            && let Some(root) = exe.parent().and_then(|p| p.parent())
        {
            let bundled = root.join("sysroot/lib/rustlib/x86_64-unknown-linux-gnu/bin");
            if bundled.join("opt").is_file() {
                return bundled;
            }
        }
        let out = Command::new("rustc").args(["--print", "sysroot"]).output().expect("rustc");
        let sysroot = String::from_utf8(out.stdout).unwrap();
        PathBuf::from(sysroot.trim()).join("lib/rustlib/x86_64-unknown-linux-gnu/bin")
    }).clone()
}

pub fn run(cmd: &mut Command) -> Result<(), String> {
    let out = cmd.output().map_err(|e| format!("{cmd:?}: {e}"))?;
    if !out.status.success() {
        return Err(format!("{cmd:?} failed:\n{}", String::from_utf8_lossy(&out.stderr)));
    }
    Ok(())
}

/// Compile LLVM IR `ll` to the object file `obj`, through a temporary next to it, keeping frame pointers with
/// `frame_pointers` (a profiling library's, for perf's call graphs through native code).
pub fn compile(bin: &Path, ll: &Path, obj: &Path, frame_pointers: bool) -> Result<(), String> {
    let bc = ll.with_extension("bc");
    let tmp = obj.with_extension(format!("o.tmp{}", std::process::id()));
    run(Command::new(bin.join("opt")).args(OPT).arg(ll).arg("-o").arg(&bc))?;
    run(Command::new(bin.join("llc")).args(LLC).args(frame_pointers.then_some("-frame-pointer=all")).arg(&bc).arg("-o").arg(&tmp))?;
    std::fs::rename(&tmp, obj).map_err(|e| e.to_string())?;
    let _ = std::fs::remove_file(&bc);
    let _ = std::fs::remove_file(ll);
    Ok(())
}


/// Link the index of the modules `symbols` (compiled through `work`) and their `objects` into the library `lib`,
/// through a temporary next to it. A profiling library (`profile`) keeps its symbol table for perf; any other has none
/// (the loader needs only the dynamic symbols), so that the file is the code and data it maps.
pub fn link(bin: &Path, work: &Path, symbols: &[String], objects: &[PathBuf], lib: &Path, profile: bool) -> Result<(), String> {
    static LINKS: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
    let n = LINKS.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    let ll = work.join(format!("index-{}-{n}.ll", std::process::id()));
    std::fs::write(&ll, emit::emit_index(symbols)).map_err(|e| e.to_string())?;
    let index = ll.with_extension("o");
    compile(bin, &ll, &index, false)?;
    let tmp = lib.with_extension(format!("so.tmp{}-{n}", std::process::id()));
    run(Command::new(bin.join("rust-lld")).args(["-flavor", "gnu", "-shared", "--gc-sections"]).args((!profile).then_some("--strip-all")).arg("-o").arg(&tmp).arg(&index).args(objects))?;
    std::fs::rename(&tmp, lib).map_err(|e| e.to_string())?;
    let _ = std::fs::remove_file(&index);
    Ok(())
}

