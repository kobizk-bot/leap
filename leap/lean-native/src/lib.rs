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

/// The key of the toolchain's library for one binary (`binary`, the hash of its content, which includes this compiler
/// and the functions the runtime does not run from their IR), the modules `modules` (names and image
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

/// The folders below the native cache `dir` that a compilation writes in: the object files' and the compiler's work
/// files'. They exist before one starts.
pub fn folders(dir: &Path) -> [PathBuf; 2] { [dir.join("objects"), dir.join("work")] }

/// Compile the IR of the modules of `images` to the library `lib`, each function marking that it ran with `profile`
/// (`Rt::native_ran`), the modules' calls of one another's
/// functions direct (`emit::exported`). Each module's object file is kept in `dir/objects` by the hash of this compiler
/// and of its LLVM IR, so a module is compiled again only when what it compiles to changes. Says on stderr what it
/// compiled. `image_hash` names each module's image (its name and file) as the runtime loading the library does.
pub fn build_env(images: &Images, image_hash: &dyn Fn(&str, &Path) -> Result<[u8; 32], String>, profile: bool, indirect: rustc_hash::FxHashSet<String>,
                 dir: &Path, lib: &Path) -> Result<(), String> {
    let [objects_dir, work] = folders(dir);
    let id = compiler_id();
    let bin = tools();
    let modules: Vec<(String, Ref<'_, lean_rt::views::Name>, std::path::PathBuf, (usize, usize), Vec<Ref<'_, IrDecl>>)> = images.modules().iter().enumerate().filter_map(|(i, m)| {
        let decls: Vec<Ref<'_, IrDecl>> = Images::ir_decls(m)?.iter().collect();
        let name = images.module_name(i);
        (!decls.is_empty()).then(|| (lean_rt::name::to_string(name), name, m.path.clone(), (m.ir.begin, m.ir.size), decls))
    }).collect();
    let exported = emit::exported(&modules.iter().map(|m| (m.4.clone(), m.3)).collect::<Vec<_>>(), &indirect);
    let layout = emit::Layout { profile, indirect, exported };
    let t = std::time::Instant::now();
    let mut objects = Vec::new();
    let mut symbols = Vec::new();
    let mut all_prims = std::collections::BTreeSet::new();
    let mut jobs = Vec::new();
    for (name, n, path, image, decls) in &modules {
        let image_hash = image_hash(name, path).map_err(|e| format!("{name}: {e}"))?;
        // A module's object depends on the functions of the others it calls directly: it is kept by its LLVM IR.
        let symbol = format!("leap_desc_{}", hex(&blake3::hash(name.as_bytes()).as_bytes()[..16]));
        let emitted = emit::emit_module(*n, &image_hash, emit::Source::Image(image.0, image.1), decls, &symbol, &layout);
        all_prims.extend(emitted.prims);
        let ll_text = emitted.ll;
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
    let prims: Vec<(String, String)> = all_prims.into_iter().collect();
    link(&bin, &work, &symbols, &prims, &objects, lib, layout.profile)?;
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
    prims: Vec<(String, String)>,
}

/// Module `name`'s code from its IR declarations `decls`, the functions the runtime does not run from their IR
/// (`indirect`) called through its table.
pub fn module_code(name: Ref<'_, lean_rt::views::Name>, decls: &[Ref<'_, IrDecl>], indirect: rustc_hash::FxHashSet<String>) -> ModuleCode {
    let symbol = format!("leap_desc_{}", hex(&blake3::hash(lean_rt::name::to_string(name).as_bytes()).as_bytes()[..16]));
    let layout = emit::Layout { profile: false, indirect, exported: Default::default() };
    let emitted = emit::emit_module(name, &[0; 32], emit::Source::Declarations, decls, &symbol, &layout);
    let mut h = blake3::Hasher::new();
    h.update(&compiler_id());
    h.update(b"\0fast\0");
    h.update(LLC_FAST.join(" ").as_bytes());
    h.update(emitted.ll.as_bytes());
    ModuleCode { key: hex(&h.finalize().as_bytes()[..16]), ll: emitted.ll, symbol, prims: emitted.prims }
}

/// Compile `code` to the library `lib`, its object kept in `dir/objects` by its key.
pub fn build_module(code: &ModuleCode, dir: &Path, lib: &Path) -> Result<(), String> {
    let bin = tools();
    let obj = object(&bin, &code.ll, &code.key, dir)?;
    link(&bin, &dir.join("work"), std::slice::from_ref(&code.symbol), &code.prims, &[obj], lib, false)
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
    h.update(b"\0fast\0");
    h.update(LLC_FAST.join(" ").as_bytes());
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

/// The object of LLVM IR `ll` for a build-time precompiled module or export wrapper, kept in `dir/objects` by `key`:
/// compiled unless kept. Uses direct `llc -O1` (`LLC_FAST`) rather than `opt -O3` + `llc -O3` so build-time native
/// compilation avoids `alwaysinline` CFG expansion while preserving register allocation and `tailcc` tail calls.
fn object(bin: &Path, ll: &str, key: &str, dir: &Path) -> Result<PathBuf, String> {
    let [objects_dir, work] = folders(dir);
    let obj = objects_dir.join(format!("{key}.o"));
    if !used(&obj) {
        let file = work.join(format!("{key}-{}.ll", std::process::id()));
        std::fs::write(&file, ll).map_err(|e| e.to_string())?;
        compile_llc(bin, LLC_FAST, &file, &obj)?;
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

/// Identify the emitter, LLVM toolchain version, and runtime interface its generated code uses.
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
    h.update(LLC.join(" ").as_bytes());
    h.update(LLC_FAST.join(" ").as_bytes());
    h.update(LLC_INDEX.join(" ").as_bytes());
    h.update(env!("LEAP_LLVM_VERSION").as_bytes());
    *h.finalize().as_bytes()
}

#[cfg(target_arch = "x86_64")]
const OPT: &[&str] = &["-O3", "-mtriple=x86_64-unknown-linux-gnu", "-mcpu=x86-64-v3"];
#[cfg(target_arch = "x86_64")]
const LLC: &[&str] = &["-O3", "-mtriple=x86_64-unknown-linux-gnu", "-mcpu=x86-64-v3", "-relocation-model=pic", "-filetype=obj"];
#[cfg(target_arch = "x86_64")]
const LLC_FAST: &[&str] = &["-O1", "-mtriple=x86_64-unknown-linux-gnu", "-mcpu=x86-64-v3", "-relocation-model=pic", "-filetype=obj"];
#[cfg(target_arch = "x86_64")]
const LLC_INDEX: &[&str] = &["-O0", "-mtriple=x86_64-unknown-linux-gnu", "-mcpu=x86-64-v3", "-relocation-model=pic", "-filetype=obj"];
#[cfg(target_arch = "x86_64")]
const RUSTLIB_BIN: &str = "lib/rustlib/x86_64-unknown-linux-gnu/bin";

#[cfg(target_arch = "aarch64")]
const OPT: &[&str] = &["-O3", "-mtriple=aarch64-unknown-linux-gnu", "-mcpu=generic"];
#[cfg(target_arch = "aarch64")]
const LLC: &[&str] = &["-O3", "-mtriple=aarch64-unknown-linux-gnu", "-mcpu=generic", "-relocation-model=pic", "-filetype=obj"];
#[cfg(target_arch = "aarch64")]
const LLC_FAST: &[&str] = &["-O1", "-mtriple=aarch64-unknown-linux-gnu", "-mcpu=generic", "-relocation-model=pic", "-filetype=obj"];
#[cfg(target_arch = "aarch64")]
const LLC_INDEX: &[&str] = &["-O0", "-mtriple=aarch64-unknown-linux-gnu", "-mcpu=generic", "-relocation-model=pic", "-filetype=obj"];
#[cfg(target_arch = "aarch64")]
const RUSTLIB_BIN: &str = "lib/rustlib/aarch64-unknown-linux-gnu/bin";

fn has_llvm_tools(dir: &Path) -> bool {
    dir.join("opt").is_file() && dir.join("llc").is_file() && dir.join("rust-lld").is_file()
}

fn resolve_tools(exe: Option<&Path>, build_tools: &Path) -> PathBuf {
    if let Some(root) = exe.and_then(|e| e.parent()).and_then(|p| p.parent()) {
        let bundled = root.join("sysroot").join(RUSTLIB_BIN);
        if has_llvm_tools(&bundled) {
            return bundled;
        }
    }
    build_tools.to_path_buf()
}

/// Where the toolchain's LLVM tools are, found once per process.
/// A packaged release bundles `opt`, `llc` and `rust-lld` under `<release>/sysroot/` [`RUSTLIB_BIN`]
/// beside `bin/leap-elab`; development builds use the sysroot of the `rustc` that compiled the binary,
/// independent of `cwd`, `PATH`, `HOME`, or `rustup` state.
pub fn tools() -> PathBuf {
    static TOOLS: std::sync::OnceLock<PathBuf> = std::sync::OnceLock::new();
    TOOLS.get_or_init(|| {
        let exe = std::env::current_exe().ok();
        resolve_tools(exe.as_deref(), Path::new(env!("LEAP_BUILD_LLVM_TOOLS")))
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


/// Compile LLVM IR `ll` directly to `obj` with `llc` (no `opt` pass), through a temporary next to it.
fn compile_llc(bin: &Path, flags: &[&str], ll: &Path, obj: &Path) -> Result<(), String> {
    let tmp = obj.with_extension(format!("o.tmp{}", std::process::id()));
    run(Command::new(bin.join("llc")).args(flags).arg(ll).arg("-o").arg(&tmp))?;
    std::fs::rename(&tmp, obj).map_err(|e| e.to_string())?;
    let _ = std::fs::remove_file(ll);
    Ok(())
}

/// Link the index of the modules `symbols` (compiled through `work`) and their `objects` into the library `lib`,
/// through a temporary next to it. A profiling library (`profile`) keeps its symbol table for perf; any other has none
/// (the loader needs only the dynamic symbols), so that the file is the code and data it maps.
pub fn link(bin: &Path, work: &Path, symbols: &[String], prims: &[(String, String)], objects: &[PathBuf], lib: &Path, profile: bool) -> Result<(), String> {
    static LINKS: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
    let n = LINKS.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    let ll = work.join(format!("index-{}-{n}.ll", std::process::id()));
    std::fs::write(&ll, emit::emit_index(symbols, prims)).map_err(|e| e.to_string())?;
    let index = ll.with_extension("o");
    compile_llc(bin, LLC_INDEX, &ll, &index)?;
    let tmp = lib.with_extension(format!("so.tmp{}-{n}", std::process::id()));
    run(Command::new(bin.join("rust-lld")).args(["-flavor", "gnu", "-shared", "--gc-sections"]).args((!profile).then_some("--strip-all")).arg("-o").arg(&tmp).arg(&index).args(objects))?;
    std::fs::rename(&tmp, lib).map_err(|e| e.to_string())?;
    let _ = std::fs::remove_file(&index);
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use lean_rt::interp::{Host, R, Rt};
    use lean_rt::native::{Image, ModuleSource};
    use lean_rt::view::{Array, Nat, Opt, Str};
    use lean_rt::views::{IrArg, IrDecl, IrDeclInfo, IrExpr, IrFnBody, IrLitVal, IrParam, IrType, Name};

    struct TestHost;
    impl Host for TestHost {
        fn can_hold_local_handles(&self) -> bool { false }
        fn ext_tag(_: &mut Rt<Self>, _: Ref<'_>) -> R<usize> { unreachable!() }
        fn ext_proj<'a>(_: &mut Rt<Self>, _: Ref<'a>, _: usize) -> R<Ref<'a>> { unreachable!() }
        fn ext_sproj(_: &mut Rt<Self>, _: Ref<'_>, _: usize, _: usize) -> R<u64> { unreachable!() }
    }

    fn mk_decl_call(name: &str, callee: &str) -> Obj<IrDecl> {
        let p = Obj::<IrParam>::new(Obj::<Nat>::small(0), true, Obj::<IrType>::object());
        let xs: Obj<Array<IrParam>> = Obj::array([p.erase()].into_iter()).downcast().unwrap();
        let arg = Obj::<IrArg>::var(Obj::<Nat>::small(0));
        let ys: Obj<Array<IrArg>> = Obj::array([arg.erase()].into_iter()).downcast().unwrap();
        let e = Obj::<IrExpr>::fap(Obj::<Name>::of_str(callee), ys);
        let body = Obj::<IrFnBody>::vdecl(
            Obj::<Nat>::small(1),
            Obj::<IrType>::object(),
            e,
            Obj::<IrFnBody>::ret(Obj::<IrArg>::var(Obj::<Nat>::small(1))),
        );
        let none: Obj<Opt<Name>> = Obj::scalar(0).downcast().unwrap();
        let info = Obj::<IrDeclInfo>::new(none, Obj::<Nat>::small(0), Obj::<Nat>::small(1));
        Obj::<IrDecl>::fdecl(Obj::<Name>::of_str(name), xs, Obj::<IrType>::object(), body, info)
    }

    fn mk_decl_str_lit(name: &str, text: &str) -> Obj<IrDecl> {
        let p = Obj::<IrParam>::new(Obj::<Nat>::small(0), true, Obj::<IrType>::object());
        let xs: Obj<Array<IrParam>> = Obj::array([p.erase()].into_iter()).downcast().unwrap();
        let s = Obj::<Str>::string_of(text);
        let e = Obj::<IrExpr>::lit(Obj::<IrLitVal>::str_(s));
        let body = Obj::<IrFnBody>::vdecl(
            Obj::<Nat>::small(1),
            Obj::<IrType>::object(),
            e,
            Obj::<IrFnBody>::ret(Obj::<IrArg>::var(Obj::<Nat>::small(1))),
        );
        let none: Obj<Opt<Name>> = Obj::scalar(0).downcast().unwrap();
        let info = Obj::<IrDeclInfo>::new(none, Obj::<Nat>::small(0), Obj::<Nat>::small(1));
        Obj::<IrDecl>::fdecl(Obj::<Name>::of_str(name), xs, Obj::<IrType>::object(), body, info)
    }

    #[test]
    fn zero_reloc_lazy_tables_and_multi_rt_slot_absorption() {
        let dir = std::env::temp_dir().join(format!("leap-lazy-native-test-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(dir.join("work")).unwrap();

        let decl_a = mk_decl_call("ModA.greet", "ModB.suffix");
        let decl_b = mk_decl_str_lit("ModB.suffix", "hello-lazy-native");
        let decl_u = mk_decl_str_lit("ModUnused.never", "never-touched");

        // Treat each declaration's heap address as a single-object image range so we exercise
        // the `Source::Image` lazy `FunDesc` binary search path as well as lazy table init.
        let img_a = (decl_a.borrow().addr(), 64usize, [1u8; 32]);
        let img_b = (decl_b.borrow().addr(), 64usize, [2u8; 32]);
        let img_u = (decl_u.borrow().addr(), 64usize, [3u8; 32]);

        let layout = emit::Layout {
            profile: false,
            indirect: Default::default(),
            exported: Default::default(),
        };
        let bin = tools();
        let mods = [
            ("ModA", "leap_desc_test_a", img_a, decl_a.borrow()),
            ("ModB", "leap_desc_test_b", img_b, decl_b.borrow()),
            ("ModUnused", "leap_desc_test_u", img_u, decl_u.borrow()),
        ];
        let mut objects = Vec::new();
        let mut symbols = Vec::new();
        let mut all_prims = std::collections::BTreeSet::new();
        for (mname, sym, (begin, size, hash), decl) in mods {
            let emitted = emit::emit_module(
                Obj::<Name>::of_str(mname).borrow(),
                &hash,
                emit::Source::Image(begin, size),
                &[decl],
                sym,
                &layout,
            );
            all_prims.extend(emitted.prims);
            let ll_path = dir.join("work").join(format!("{sym}.ll"));
            let obj_path = dir.join("work").join(format!("{sym}.o"));
            std::fs::write(&ll_path, emitted.ll).unwrap();
            compile(&bin, &ll_path, &obj_path, false).unwrap();
            objects.push(obj_path);
            symbols.push(sym.to_owned());
        }
        let prims: Vec<(String, String)> = all_prims.into_iter().collect();
        let lib = dir.join("test_lazy.so");
        link(&bin, &dir.join("work"), &symbols, &prims, &objects, &lib, false).unwrap();

        // Verify zero dynamic relocations and hidden descriptors in the compiled shared object.
        let readelf = Command::new("readelf").args(["-r", "-W"]).arg(&lib).output().expect("readelf");
        assert!(readelf.status.success());
        let relocs = String::from_utf8_lossy(&readelf.stdout);
        assert!(relocs.contains("no relocations"), "expected zero dynamic relocations, got:\n{relocs}");
        let dynsyms = Command::new("readelf").args(["--dyn-syms", "-W"]).arg(&lib).output().expect("readelf");
        assert!(dynsyms.status.success());
        let syms = String::from_utf8_lossy(&dynsyms.stdout);
        assert!(syms.contains(lean_rt::native::INDEX_SYMBOL), "expected index symbol in dynsyms:\n{syms}");
        assert!(!syms.contains("leap_desc_test_"), "module descriptors must be hidden, got:\n{syms}");

        let setup_rt = || {
            let mut rt = Rt::new(TestHost);
            rt.add_ir_decl(decl_a.borrow());
            rt.add_ir_decl(decl_b.borrow());
            rt.add_ir_decl(decl_u.borrow());
            rt.finish_imports();
            let mut src = |n: Ref<'_, Name>| match lean_rt::name::to_string(n).as_str() {
                "ModA" => Some(ModuleSource::Image(Image { hash: img_a.2, begin: img_a.0, size: img_a.1 })),
                "ModB" => Some(ModuleSource::Image(Image { hash: img_b.2, begin: img_b.0, size: img_b.1 })),
                "ModUnused" => Some(ModuleSource::Image(Image { hash: img_u.2, begin: img_u.0, size: img_u.1 })),
                _ => None,
            };
            let loaded = rt.load_native(&lib, &mut src).expect("load_native");
            assert_eq!(loaded.modules, 3);
            assert_eq!(loaded.functions, 3);
            assert_eq!(rt.initialized_native_tables(), 0, "load_native must not eagerly initialize tables");
            rt
        };

        // First runtime: lazily resolves ModA.greet -> ModB.suffix and initializes only ModA & ModB.
        let mut rt1 = setup_rt();
        rt1.begin_learning();
        let f_greet1 = rt1.fun_id_of(Obj::<Name>::of_str("ModA.greet").borrow());
        let beats_before = lean_rt::obj::heartbeats();
        let res1 = rt1.call_values(f_greet1, vec![lean_rt::typed::Value::Obj(Obj::scalar(0))]).unwrap();
        assert_eq!(lean_rt::obj::heartbeats(), beats_before, "lazy table init must not charge heartbeats");
        assert_eq!(res1.borrow().str(), "hello-lazy-native");
        assert_eq!(rt1.initialized_native_tables(), 2, "ModUnused table must remain uninitialized");
        let learned = rt1.learned_slots();
        assert_eq!(learned.len(), 1, "cross-module slot resolution should be recorded");

        // Replacing an imported IR declaration invalidates its lazily resolved native code and relinks slots.
        let decl_b_new = mk_decl_str_lit("ModB.suffix", "replaced-ir-decl");
        rt1.replace_ir_decl(decl_b_new.borrow());
        let res1_replaced = rt1.call_values(f_greet1, vec![lean_rt::typed::Value::Obj(Obj::scalar(0))]).unwrap();
        assert_eq!(res1_replaced.borrow().str(), "replaced-ir-decl");

        // Second runtime (simulating a proof worker where `@modidx` is already nonzero):
        // starts with 0 tables and still lazily initializes its own per-thread tables on first call.
        let mut rt2 = setup_rt();
        let f_greet2 = rt2.fun_id_of(Obj::<Name>::of_str("ModA.greet").borrow());
        let res2 = rt2.call_values(f_greet2, vec![lean_rt::typed::Value::Obj(Obj::scalar(0))]).unwrap();
        assert_eq!(res2.borrow().str(), "hello-lazy-native");
        assert_eq!(rt2.initialized_native_tables(), 2);

        // Third runtime: absorbs learned slots before any execution (warming only ModA's table).
        let mut rt3 = setup_rt();
        assert_eq!(rt3.absorb_slots(&learned), 1);
        assert_eq!(rt3.initialized_native_tables(), 1, "absorbing ModA's slot warms only ModA");
        let f_greet3 = rt3.fun_id_of(Obj::<Name>::of_str("ModA.greet").borrow());
        let res3 = rt3.call_values(f_greet3, vec![lean_rt::typed::Value::Obj(Obj::scalar(0))]).unwrap();
        assert_eq!(res3.borrow().str(), "hello-lazy-native");
        assert_eq!(rt3.initialized_native_tables(), 2);

        // Fourth runtime: `Source::Declarations` (precompiled module) also uses zero relocs & lazy table init.
        let decl_pre = mk_decl_str_lit("ModPre.val", "precompiled-lazy");
        let pre_code = module_code(Obj::<Name>::of_str("ModPre").borrow(), &[decl_pre.borrow()], Default::default());
        let pre_lib = dir.join("test_pre.so");
        for folder in folders(&dir.join("pre_work")) { std::fs::create_dir_all(folder).unwrap(); }
        build_module(&pre_code, &dir.join("pre_work"), &pre_lib).unwrap();
        let pre_relocs = Command::new("readelf").args(["-r", "-W"]).arg(&pre_lib).output().expect("readelf");
        assert!(String::from_utf8_lossy(&pre_relocs.stdout).contains("no relocations"));
        let mut rt4 = Rt::new(TestHost);
        rt4.add_ir_decl(decl_pre.borrow());
        let loaded4 = rt4.load_native(&pre_lib, &mut |n| (lean_rt::name::to_string(n) == "ModPre").then_some(ModuleSource::Declarations)).unwrap();
        assert_eq!(loaded4.modules, 1);
        assert_eq!(loaded4.functions, 1);
        assert_eq!(rt4.initialized_native_tables(), 0);
        let f_pre = rt4.fun_id_of(Obj::<Name>::of_str("ModPre.val").borrow());
        let res4 = rt4.call_values(f_pre, vec![lean_rt::typed::Value::Obj(Obj::scalar(0))]).unwrap();
        assert_eq!(res4.borrow().str(), "precompiled-lazy");
        assert_eq!(rt4.initialized_native_tables(), 1);

        let _ = std::fs::remove_dir_all(&dir);
    }

    fn mk_decl_u64_call(name: &str, callee: &str, borrow: bool) -> Obj<IrDecl> {
        let p = Obj::<IrParam>::new(Obj::<Nat>::small(0), borrow, Obj::<IrType>::object());
        let xs: Obj<Array<IrParam>> = Obj::array([p.erase()].into_iter()).downcast().unwrap();
        let arg = Obj::<IrArg>::var(Obj::<Nat>::small(0));
        let ys: Obj<Array<IrArg>> = Obj::array([arg.erase()].into_iter()).downcast().unwrap();
        let e = Obj::<IrExpr>::fap(Obj::<Name>::of_str(callee), ys);
        let body = Obj::<IrFnBody>::vdecl(
            Obj::<Nat>::small(1),
            Obj::<IrType>::uint64(),
            e,
            Obj::<IrFnBody>::ret(Obj::<IrArg>::var(Obj::<Nat>::small(1))),
        );
        let none: Obj<Opt<Name>> = Obj::scalar(0).downcast().unwrap();
        let info = Obj::<IrDeclInfo>::new(none, Obj::<Nat>::small(0), Obj::<Nat>::small(1));
        Obj::<IrDecl>::fdecl(Obj::<Name>::of_str(name), xs, Obj::<IrType>::uint64(), body, info)
    }

    fn mk_extern_u64(name: &str, borrow: bool) -> Obj<IrDecl> {
        let p = Obj::<IrParam>::new(Obj::<Nat>::small(0), borrow, Obj::<IrType>::object());
        let xs: Obj<Array<IrParam>> = Obj::array([p.erase()].into_iter()).downcast().unwrap();
        let ext = Obj::scalar(0).downcast().unwrap();
        Obj::<IrDecl>::extern_(Obj::<Name>::of_str(name), xs, Obj::<IrType>::uint64(), ext)
    }

    #[test]
    fn direct_tailcc_call_rejects_incompatible_callee_inline_prim_at_load() {
        let dir = std::env::temp_dir().join(format!("leap-lazy-native-prim-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(dir.join("work")).unwrap();

        // ModA.call_b makes a direct `tailcc` call to exported ModB.hash_it, whose body only
        // inlines `Lean.Name.hash` (rule "B") and uses no module table, slots, or literals.
        let decl_a = mk_decl_u64_call("ModA.call_b", "ModB.hash_it", true);
        let decl_b = mk_decl_u64_call("ModB.hash_it", "Lean.Name.hash", true);
        let img_a = (decl_a.borrow().addr(), 64usize, [11u8; 32]);
        let img_b = (decl_b.borrow().addr(), 64usize, [12u8; 32]);

        let exported = emit::exported(
            &[
                (vec![decl_a.borrow()], (img_a.0, img_a.1)),
                (vec![decl_b.borrow()], (img_b.0, img_b.1)),
            ],
            &Default::default(),
        );
        assert!(exported.contains_key("ModB.hash_it"), "ModB.hash_it must be exported for direct tailcc");
        let layout = emit::Layout {
            profile: false,
            indirect: Default::default(),
            exported,
        };
        let bin = tools();
        let mods = [
            ("ModA", "leap_desc_prim_a", img_a, decl_a.borrow()),
            ("ModB", "leap_desc_prim_b", img_b, decl_b.borrow()),
        ];
        let mut objects = Vec::new();
        let mut symbols = Vec::new();
        let mut all_prims = std::collections::BTreeSet::new();
        for (mname, sym, (begin, size, hash), decl) in mods {
            let emitted = emit::emit_module(
                Obj::<Name>::of_str(mname).borrow(),
                &hash,
                emit::Source::Image(begin, size),
                &[decl],
                sym,
                &layout,
            );
            if mname == "ModB" {
                assert!(!emitted.ll.contains("%mod.tab = call preserve_mostcc ptr @lean_table"), "ModB.hash_it must not touch its table");
                assert!(emitted.prims.iter().any(|(n, r)| n == "Lean.Name.hash" && r == "B"));
            }
            all_prims.extend(emitted.prims);
            let ll_path = dir.join("work").join(format!("{sym}.ll"));
            let obj_path = dir.join("work").join(format!("{sym}.o"));
            std::fs::write(&ll_path, emitted.ll).unwrap();
            compile(&bin, &ll_path, &obj_path, false).unwrap();
            objects.push(obj_path);
            symbols.push(sym.to_owned());
        }
        let prims: Vec<(String, String)> = all_prims.into_iter().collect();
        let lib = dir.join("test_prim.so");
        link(&bin, &dir.join("work"), &symbols, &prims, &objects, &lib, false).unwrap();

        // Runtime declares `Lean.Name.hash` with an OWNED argument (`borrow = false`), violating rule "B".
        let bad_hash = mk_extern_u64("Lean.Name.hash", false);
        let mut rt = Rt::new(TestHost);
        rt.add_ir_decl(decl_a.borrow());
        rt.add_ir_decl(decl_b.borrow());
        rt.add_ir_decl(bad_hash.borrow());
        rt.finish_imports();
        let mut src = |n: Ref<'_, Name>| match lean_rt::name::to_string(n).as_str() {
            "ModA" => Some(ModuleSource::Image(Image { hash: img_a.2, begin: img_a.0, size: img_a.1 })),
            "ModB" => Some(ModuleSource::Image(Image { hash: img_b.2, begin: img_b.0, size: img_b.1 })),
            _ => None,
        };
        let err1 = rt.load_native(&lib, &mut src).expect_err("incompatible callee inline prim must be rejected");
        assert!(err1.contains("Lean.Name.hash"), "unexpected error: {err1}");
        // Failed check must not poison the runtime's positive cache: a second attempt must also fail.
        let err2 = rt.load_native(&lib, &mut src).expect_err("failed prim check must not be cached");
        assert!(err2.contains("Lean.Name.hash"), "unexpected error: {err2}");

        // Missing prim at first load must not be cached positively either: if added incompatibly later,
        // loading another library relying on the same rule must still reject it.
        let mut rt_missing = Rt::new(TestHost);
        rt_missing.add_ir_decl(decl_a.borrow());
        rt_missing.add_ir_decl(decl_b.borrow());
        rt_missing.load_native(&lib, &mut src).expect("missing prim skips check without caching");
        rt_missing.add_ir_decl(bad_hash.borrow());
        let lib2 = dir.join("test_prim_2.so");
        std::fs::copy(&lib, &lib2).unwrap();
        let err3 = rt_missing.load_native(&lib2, &mut src).expect_err("previously missing prim must be checked once registered");
        assert!(err3.contains("Lean.Name.hash"), "unexpected error: {err3}");

        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn simultaneous_first_calls_and_post_learning_descriptor_filtering() {
        let dir = std::env::temp_dir().join(format!("leap-lazy-native-mt-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(dir.join("work")).unwrap();

        let decl_a = mk_decl_call("ModMT.call", "ModMT.leaf");
        let decl_b = mk_decl_str_lit("ModMT.leaf", "mt-ok");
        let decl_late = mk_decl_call("ModLate.call", "ModMT.leaf");
        let img_a = (decl_a.borrow().addr(), 64usize, [21u8; 32]);
        let img_b = (decl_b.borrow().addr(), 64usize, [22u8; 32]);
        let img_late = (decl_late.borrow().addr(), 64usize, [23u8; 32]);
        // Mark the heap objects thread-safe so sibling test threads can borrow them cleanly.
        decl_a.borrow().mark_mt();
        decl_b.borrow().mark_mt();

        let layout = emit::Layout {
            profile: false,
            indirect: Default::default(),
            exported: Default::default(),
        };
        let bin = tools();
        let build_so = |name: &str, mods: &[(&str, &str, (usize, usize, [u8; 32]), Ref<'_, IrDecl>)]| {
            let mut objects = Vec::new();
            let mut symbols = Vec::new();
            let mut all_prims = std::collections::BTreeSet::new();
            for &(mname, sym, (begin, size, hash), decl) in mods {
                let emitted = emit::emit_module(
                    Obj::<Name>::of_str(mname).borrow(),
                    &hash,
                    emit::Source::Image(begin, size),
                    &[decl],
                    sym,
                    &layout,
                );
                all_prims.extend(emitted.prims);
                let ll_path = dir.join("work").join(format!("{sym}.ll"));
                let obj_path = dir.join("work").join(format!("{sym}.o"));
                std::fs::write(&ll_path, emitted.ll).unwrap();
                compile(&bin, &ll_path, &obj_path, false).unwrap();
                objects.push(obj_path);
                symbols.push(sym.to_owned());
            }
            let prims: Vec<(String, String)> = all_prims.into_iter().collect();
            let lib = dir.join(name);
            link(&bin, &dir.join("work"), &symbols, &prims, &objects, &lib, false).unwrap();
            lib
        };
        let lib1 = build_so("mt1.so", &[
            ("ModMT", "leap_desc_mt_a", img_a, decl_a.borrow()),
            ("ModMTLeaf", "leap_desc_mt_b", img_b, decl_b.borrow()),
        ]);
        let lib2 = build_so("mt2.so", &[
            ("ModLate", "leap_desc_mt_late", img_late, decl_late.borrow()),
        ]);

        // 1. Truly simultaneous first calls across 8 threads sharing the same `.so` and `@modidx`.
        let threads = 8;
        let barrier = std::sync::Barrier::new(threads);
        std::thread::scope(|s| {
            for _ in 0..threads {
                let lib1 = &lib1;
                let decl_a = lean_rt::obj::PublishedObj::pure(decl_a.borrow().to_owned()).unwrap();
                let decl_b = lean_rt::obj::PublishedObj::pure(decl_b.borrow().to_owned()).unwrap();
                let barrier = &barrier;
                s.spawn(move || {
                    let decl_a = decl_a.into_obj();
                    let decl_b = decl_b.into_obj();
                    let mut rt = Rt::new(TestHost);
                    rt.add_ir_decl(decl_a.borrow());
                    rt.add_ir_decl(decl_b.borrow());
                    rt.finish_imports();
                    let mut src = |n: Ref<'_, Name>| match lean_rt::name::to_string(n).as_str() {
                        "ModMT" => Some(ModuleSource::Image(Image { hash: img_a.2, begin: img_a.0, size: img_a.1 })),
                        "ModMTLeaf" => Some(ModuleSource::Image(Image { hash: img_b.2, begin: img_b.0, size: img_b.1 })),
                        _ => None,
                    };
                    rt.load_native(lib1, &mut src).unwrap();
                    assert_eq!(rt.initialized_native_tables(), 0);
                    let f = rt.fun_id_of(Obj::<Name>::of_str("ModMT.call").borrow());
                    barrier.wait();
                    let res = rt.call_values(f, vec![lean_rt::typed::Value::Obj(Obj::scalar(0))]).unwrap();
                    assert_eq!(res.borrow().str(), "mt-ok");
                    assert_eq!(rt.initialized_native_tables(), 2);
                });
            }
        });

        // 2. Post-`begin_learning` loaded modules must not leak their descriptor addresses via `learned_slots`.
        let mut rt = Rt::new(TestHost);
        rt.add_ir_decl(decl_a.borrow());
        rt.add_ir_decl(decl_b.borrow());
        rt.add_ir_decl(decl_late.borrow());
        rt.finish_imports();
        let mut src1 = |n: Ref<'_, Name>| match lean_rt::name::to_string(n).as_str() {
            "ModMT" => Some(ModuleSource::Image(Image { hash: img_a.2, begin: img_a.0, size: img_a.1 })),
            "ModMTLeaf" => Some(ModuleSource::Image(Image { hash: img_b.2, begin: img_b.0, size: img_b.1 })),
            _ => None,
        };
        rt.load_native(&lib1, &mut src1).unwrap();
        assert_eq!(rt.initialized_native_tables(), 0);
        rt.begin_learning();
        // Load `lib2` AFTER `begin_learning()`.
        let mut src2 = |n: Ref<'_, Name>| match lean_rt::name::to_string(n).as_str() {
            "ModLate" => Some(ModuleSource::Image(Image { hash: img_late.2, begin: img_late.0, size: img_late.1 })),
            _ => None,
        };
        rt.load_native(&lib2, &mut src2).unwrap();
        let f_inherited = rt.fun_id_of(Obj::<Name>::of_str("ModMT.call").borrow());
        let f_late = rt.fun_id_of(Obj::<Name>::of_str("ModLate.call").borrow());
        assert_eq!(rt.call_values(f_inherited, vec![lean_rt::typed::Value::Obj(Obj::scalar(0))]).unwrap().borrow().str(), "mt-ok");
        assert_eq!(rt.call_values(f_late, vec![lean_rt::typed::Value::Obj(Obj::scalar(0))]).unwrap().borrow().str(), "mt-ok");
        let learned = rt.learned_slots();
        // Only the inherited module (`ModMT`) may be exported; `ModLate` loaded post-fork is filtered out.
        assert_eq!(learned.len(), 1, "expected only inherited module slot, got {learned:?}");

        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn replace_ir_decl_invalidates_warmed_constant_and_pap_arity() {
        let dir = std::env::temp_dir().join(format!("leap-native-replace-warm-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(dir.join("work")).unwrap();

        let mk_nullary = |name: &str, e: Obj<IrExpr>| -> Obj<IrDecl> {
            let xs: Obj<Array<IrParam>> = Obj::array(std::iter::empty()).downcast().unwrap();
            let body = Obj::<IrFnBody>::vdecl(
                Obj::<Nat>::small(1),
                Obj::<IrType>::object(),
                e,
                Obj::<IrFnBody>::ret(Obj::<IrArg>::var(Obj::<Nat>::small(1))),
            );
            let none: Obj<Opt<Name>> = Obj::scalar(0).downcast().unwrap();
            let info = Obj::<IrDeclInfo>::new(none, Obj::<Nat>::small(0), Obj::<Nat>::small(1));
            Obj::<IrDecl>::fdecl(Obj::<Name>::of_str(name), xs, Obj::<IrType>::object(), body, info)
        };
        let mk_nullary_str = |name: &str, text: &str| {
            mk_nullary(name, Obj::<IrExpr>::lit(Obj::<IrLitVal>::str_(Obj::<Str>::string_of(text))))
        };
        let mk_const_caller = |name: &str, callee: &str| -> Obj<IrDecl> {
            let p = Obj::<IrParam>::new(Obj::<Nat>::small(0), true, Obj::<IrType>::object());
            let xs: Obj<Array<IrParam>> = Obj::array([p.erase()].into_iter()).downcast().unwrap();
            let ys: Obj<Array<IrArg>> = Obj::array(std::iter::empty()).downcast().unwrap();
            let e = Obj::<IrExpr>::fap(Obj::<Name>::of_str(callee), ys);
            let body = Obj::<IrFnBody>::vdecl(
                Obj::<Nat>::small(1),
                Obj::<IrType>::object(),
                e,
                Obj::<IrFnBody>::ret(Obj::<IrArg>::var(Obj::<Nat>::small(1))),
            );
            let none: Obj<Opt<Name>> = Obj::scalar(0).downcast().unwrap();
            let info = Obj::<IrDeclInfo>::new(none, Obj::<Nat>::small(0), Obj::<Nat>::small(1));
            Obj::<IrDecl>::fdecl(Obj::<Name>::of_str(name), xs, Obj::<IrType>::object(), body, info)
        };
        let mk_pap_target = |name: &str, arity: usize| -> Obj<IrDecl> {
            let params: Vec<_> = (0..arity)
                .map(|i| Obj::<IrParam>::new(Obj::<Nat>::small(i), true, Obj::<IrType>::object()).erase())
                .collect();
            let xs: Obj<Array<IrParam>> = Obj::array(params.into_iter()).downcast().unwrap();
            let body = Obj::<IrFnBody>::ret(Obj::<IrArg>::var(Obj::<Nat>::small(0)));
            let none: Obj<Opt<Name>> = Obj::scalar(0).downcast().unwrap();
            let info = Obj::<IrDeclInfo>::new(none, Obj::<Nat>::small(0), Obj::<Nat>::small(1));
            Obj::<IrDecl>::fdecl(Obj::<Name>::of_str(name), xs, Obj::<IrType>::object(), body, info)
        };
        let mk_pap_caller = |name: &str, callee: &str| -> Obj<IrDecl> {
            let p = Obj::<IrParam>::new(Obj::<Nat>::small(0), false, Obj::<IrType>::object());
            let xs: Obj<Array<IrParam>> = Obj::array([p.erase()].into_iter()).downcast().unwrap();
            let ys: Obj<Array<IrArg>> = Obj::array([Obj::<IrArg>::var(Obj::<Nat>::small(0)).erase()].into_iter()).downcast().unwrap();
            let e = Obj::<IrExpr>::pap(Obj::<Name>::of_str(callee), ys);
            let body = Obj::<IrFnBody>::vdecl(
                Obj::<Nat>::small(1),
                Obj::<IrType>::object(),
                e,
                Obj::<IrFnBody>::ret(Obj::<IrArg>::var(Obj::<Nat>::small(1))),
            );
            let none: Obj<Opt<Name>> = Obj::scalar(0).downcast().unwrap();
            let info = Obj::<IrDeclInfo>::new(none, Obj::<Nat>::small(0), Obj::<Nat>::small(1));
            Obj::<IrDecl>::fdecl(Obj::<Name>::of_str(name), xs, Obj::<IrType>::object(), body, info)
        };

        let decl_const_caller = mk_const_caller("ModConstCaller.get", "InterpConst.val");
        let decl_const_v1 = mk_nullary_str("InterpConst.val", "before-replace");
        let decl_const_v2 = mk_nullary_str("InterpConst.val", "after-replace");
        let decl_pap_caller = mk_pap_caller("ModPapCaller.make", "InterpPap.fn");
        let decl_pap_v1 = mk_pap_target("InterpPap.fn", 2);
        let decl_pap_v2 = mk_pap_target("InterpPap.fn", 3);

        let img_c = (decl_const_caller.borrow().addr(), 64usize, [41u8; 32]);
        let img_p = (decl_pap_caller.borrow().addr(), 64usize, [42u8; 32]);
        let layout = emit::Layout { profile: false, indirect: Default::default(), exported: Default::default() };
        let bin = tools();
        let mut objects = Vec::new();
        let mut symbols = Vec::new();
        let mut all_prims = std::collections::BTreeSet::new();
        for (mname, sym, (begin, size, hash), decl) in [
            ("ModConstCaller", "leap_desc_const_caller", img_c, decl_const_caller.borrow()),
            ("ModPapCaller", "leap_desc_pap_caller", img_p, decl_pap_caller.borrow()),
        ] {
            let emitted = emit::emit_module(
                Obj::<Name>::of_str(mname).borrow(),
                &hash,
                emit::Source::Image(begin, size),
                &[decl],
                sym,
                &layout,
            );
            all_prims.extend(emitted.prims);
            let ll_path = dir.join("work").join(format!("{sym}.ll"));
            let obj_path = dir.join("work").join(format!("{sym}.o"));
            std::fs::write(&ll_path, emitted.ll).unwrap();
            compile(&bin, &ll_path, &obj_path, false).unwrap();
            objects.push(obj_path);
            symbols.push(sym.to_owned());
        }
        let prims: Vec<(String, String)> = all_prims.into_iter().collect();
        let lib = dir.join("test_replace_warm.so");
        link(&bin, &dir.join("work"), &symbols, &prims, &objects, &lib, false).unwrap();

        lean_rt::prim! {
            fn shared_string(_rt) -> Obj<Str> {
                let s = Obj::<Str>::string_of("shared");
                s.mark_mt();
                Ok(s)
            }
        }
        let make_shared = mk_nullary_str("InterpConst.makeShared", "shared");
        let setup_rt = || {
            let mut rt = Rt::new(TestHost);
            rt.over_typed("InterpConst.makeShared", shared_string());
            rt.add_ir_decl(make_shared.borrow());
            rt.add_ir_decl(decl_const_caller.borrow());
            rt.add_ir_decl(decl_const_v1.borrow());
            rt.add_ir_decl(decl_pap_caller.borrow());
            rt.add_ir_decl(decl_pap_v1.borrow());
            rt.finish_imports();
            let mut src = |n: Ref<'_, Name>| match lean_rt::name::to_string(n).as_str() {
                "ModConstCaller" => Some(ModuleSource::Image(Image { hash: img_c.2, begin: img_c.0, size: img_c.1 })),
                "ModPapCaller" => Some(ModuleSource::Image(Image { hash: img_p.2, begin: img_p.0, size: img_p.1 })),
                _ => None,
            };
            rt.load_native(&lib, &mut src).unwrap();
            rt
        };

        // 1. Learn both cross-module slots (targeting interpreted declarations, so `had_native == false`).
        let mut rt1 = setup_rt();
        rt1.begin_learning();
        let f_get1 = rt1.fun_id_of(Obj::<Name>::of_str("ModConstCaller.get").borrow());
        let f_make1 = rt1.fun_id_of(Obj::<Name>::of_str("ModPapCaller.make").borrow());
        assert_eq!(rt1.call_values(f_get1, vec![lean_rt::typed::Value::Obj(Obj::scalar(0))]).unwrap().borrow().str(), "before-replace");
        let cl1 = rt1.call_values(f_make1, vec![lean_rt::typed::Value::Obj(Obj::scalar(0))]).unwrap();
        assert_eq!(cl1.borrow().closure().unwrap().arity(), 2);
        let learned = rt1.learned_slots();
        assert_eq!(learned.len(), 2);

        // 2. Fresh runtime: compute `InterpConst.val` directly, warm both caller tables via `absorb_slots`
        // (prefilling cached constant + PAP arity), then replace both interpreted targets BEFORE first caller invocation.
        let mut rt2 = setup_rt();
        let f_const2 = rt2.fun_id_of(Obj::<Name>::of_str("InterpConst.val").borrow());
        let v_direct = rt2.call_values(f_const2, vec![]).unwrap();
        assert_eq!(v_direct.borrow().str(), "before-replace");
        assert_eq!(rt2.absorb_slots(&learned), 2);

        rt2.replace_ir_decl(decl_const_v2.borrow());
        rt2.replace_ir_decl(decl_pap_v2.borrow());

        let f_get2 = rt2.fun_id_of(Obj::<Name>::of_str("ModConstCaller.get").borrow());
        let f_make2 = rt2.fun_id_of(Obj::<Name>::of_str("ModPapCaller.make").borrow());
        let res_const = rt2.call_values(f_get2, vec![lean_rt::typed::Value::Obj(Obj::scalar(0))]).unwrap();
        assert_eq!(res_const.borrow().str(), "after-replace", "warmed constant slot must be invalidated on replace_ir_decl");
        let cl2 = rt2.call_values(f_make2, vec![lean_rt::typed::Value::Obj(Obj::scalar(0))]).unwrap();
        assert_eq!(cl2.borrow().closure().unwrap().arity(), 3, "warmed PAP arity must be invalidated on replace_ir_decl");

        // A shared constant owns one reference and each native call must own another.
        let args = Obj::array(std::iter::empty()).downcast().unwrap();
        let shared = mk_nullary("InterpConst.val", Obj::<IrExpr>::fap(Obj::<Name>::of_str("InterpConst.makeShared"), args));
        rt2.replace_ir_decl(shared.borrow());
        let mut read = || rt2.call_values(f_get2, vec![lean_rt::typed::Value::Obj(Obj::scalar(0))]).unwrap();
        let first = read();
        assert_eq!(first.borrow().ref_count(), -2);
        let second = read();
        assert!(first.borrow().same(second.borrow()));
        assert_eq!(first.borrow().ref_count(), -3);
        drop(second);
        assert_eq!(first.borrow().ref_count(), -2);

        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn native_inline_int_nat_ofnat_and_string_ops_match_prims() {
        let dir = std::env::temp_dir().join(format!("leap-native-int-str-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(dir.join("work")).unwrap();

        let mk_wrap = |name: &str, callee: &str, params: &[(bool, Obj<IrType>)], ret_ty: Obj<IrType>| -> Obj<IrDecl> {
            let ps: Vec<_> = params.iter().enumerate()
                .map(|(i, (borrow, ty))| Obj::<IrParam>::new(Obj::<Nat>::small(i), *borrow, ty.clone()).erase())
                .collect();
            let xs: Obj<Array<IrParam>> = Obj::array(ps.into_iter()).downcast().unwrap();
            let args: Vec<_> = (0..params.len())
                .map(|i| Obj::<IrArg>::var(Obj::<Nat>::small(i)).erase())
                .collect();
            let ys: Obj<Array<IrArg>> = Obj::array(args.into_iter()).downcast().unwrap();
            let e = Obj::<IrExpr>::fap(Obj::<Name>::of_str(callee), ys);
            let res_var = Obj::<Nat>::small(params.len());
            let body = Obj::<IrFnBody>::vdecl(
                res_var.clone(),
                ret_ty.clone(),
                e,
                Obj::<IrFnBody>::ret(Obj::<IrArg>::var(res_var)),
            );
            let none: Obj<Opt<Name>> = Obj::scalar(0).downcast().unwrap();
            let info = Obj::<IrDeclInfo>::new(none, Obj::<Nat>::small(0), Obj::<Nat>::small(1));
            Obj::<IrDecl>::fdecl(Obj::<Name>::of_str(name), xs, ret_ty, body, info)
        };

        let obj = || Obj::<IrType>::object();
        let u8t = || Obj::<IrType>::uint8();
        let u32t = || Obj::<IrType>::uint32();
        let uszt = || Obj::<IrType>::usize();
        let decls = vec![
            mk_wrap("T.intOfNat", "Int.ofNat", &[(false, obj())], obj()),
            mk_wrap("T.intNegSucc", "Int.negSucc", &[(false, obj())], obj()),
            mk_wrap("T.intNatAbs", "Int.natAbs", &[(true, obj())], obj()),
            mk_wrap("T.intNeg", "Int.neg", &[(true, obj())], obj()),
            mk_wrap("T.intDecNonneg", "Int.decNonneg", &[(true, obj())], u8t()),
            mk_wrap("T.intDecEq", "Int.decEq", &[(true, obj()), (true, obj())], u8t()),
            mk_wrap("T.intDecLt", "Int.decLt", &[(true, obj()), (true, obj())], u8t()),
            mk_wrap("T.intDecLe", "Int.decLe", &[(true, obj()), (true, obj())], u8t()),
            mk_wrap("T.intAdd", "Int.add", &[(true, obj()), (true, obj())], obj()),
            mk_wrap("T.intSub", "Int.sub", &[(true, obj()), (true, obj())], obj()),
            mk_wrap("T.intMul", "Int.mul", &[(true, obj()), (true, obj())], obj()),
            mk_wrap("T.natDecEq", "Nat.decEq", &[(true, obj()), (true, obj())], u8t()),
            mk_wrap("T.natDecLt", "Nat.decLt", &[(true, obj()), (true, obj())], u8t()),
            mk_wrap("T.natDecLe", "Nat.decLe", &[(true, obj()), (true, obj())], u8t()),
            mk_wrap("T.usizeOfNatLT", "USize.ofNatLT", &[(true, obj()), (true, obj())], uszt()),
            mk_wrap("T.usizeOfNat32", "USize.ofNat32", &[(true, obj()), (true, obj())], uszt()),
            mk_wrap("T.strAppend", "String.append", &[(false, obj()), (true, obj())], obj()),
            mk_wrap("T.strPush", "String.push", &[(false, obj()), (false, u32t())], obj()),
        ];

        let min_addr = decls.iter().map(|d| d.borrow().addr()).min().unwrap();
        let max_addr = decls.iter().map(|d| d.borrow().addr()).max().unwrap();
        let img = (min_addr, max_addr - min_addr + 64, [77u8; 32]);
        let layout = emit::Layout { profile: true, indirect: Default::default(), exported: Default::default() };
        let refs: Vec<Ref<'_, IrDecl>> = decls.iter().map(Obj::borrow).collect();
        let emitted = emit::emit_module(
            Obj::<Name>::of_str("ModIntStr").borrow(),
            &img.2,
            emit::Source::Image(img.0, img.1),
            &refs,
            "leap_desc_int_str",
            &layout,
        );
        // Verify the inline LLVM paths were emitted.
        assert!(emitted.ll.contains("@llvm.sadd.with.overflow.i32"));
        assert!(emitted.ll.contains("@llvm.memcpy.p0.p0.i64"));

        let bin = tools();
        let ll_path = dir.join("work/mod.ll");
        let obj_path = dir.join("work/mod.o");
        std::fs::write(&ll_path, emitted.ll).unwrap();
        compile(&bin, &ll_path, &obj_path, false).unwrap();
        let lib = dir.join("test_int_str.so");
        link(&bin, &dir.join("work"), &["leap_desc_int_str".into()], &emitted.prims, &[obj_path], &lib, false).unwrap();

        let mut rt = Rt::new(TestHost);
        lean_rt::externs::register(&mut rt);
        for d in &decls {
            rt.add_ir_decl(d.borrow());
        }
        rt.finish_imports();
        let mut src = |n: Ref<'_, Name>| match lean_rt::name::to_string(n).as_str() {
            "ModIntStr" => Some(ModuleSource::Image(Image { hash: img.2, begin: img.0, size: img.1 })),
            _ => None,
        };
        rt.load_native(&lib, &mut src).unwrap();

        let call = |rt: &mut Rt<TestHost>, name: &str, args: Vec<lean_rt::typed::Value>| -> Obj {
            let f = rt.fun_id_of(Obj::<Name>::of_str(name).borrow());
            rt.call_values(f, args).unwrap()
        };
        let call_word = |rt: &mut Rt<TestHost>, name: &str, args: Vec<lean_rt::typed::Value>| -> u64 {
            let f = rt.fun_id_of(Obj::<Name>::of_str(name).borrow());
            rt.call_values_scalar(f, args).unwrap()
        };

        let i = |v: i64| lean_rt::typed::Value::Obj(Obj::<lean_rt::containers::Int>::of_i64(v).erase());
        let n = |v: u64| lean_rt::typed::Value::Obj(Obj::<Nat>::of_u64(v).erase());
        let big_n = Obj::<Nat>::of_big(num_bigint::BigInt::from(1u128 << 64));
        let big_n2 = Obj::<Nat>::of_big((num_bigint::BigInt::from(1u128 << 64)) + 5u64);
        let big_i = Obj::<lean_rt::containers::Int>::of_i64(i32::MAX as i64 + 10);

        let vo = lean_rt::typed::Value::Obj;
        // Int.ofNat (small, mid 2^31 -> slow, big 2^64 -> fast identity).
        assert_eq!(lean_rt::prims::num::int_big(call(&mut rt, "T.intOfNat", vec![n(0)]).borrow()), num_bigint::BigInt::from(0));
        assert_eq!(lean_rt::prims::num::int_big(call(&mut rt, "T.intOfNat", vec![n(i32::MAX as u64)]).borrow()), num_bigint::BigInt::from(i32::MAX));
        assert_eq!(lean_rt::prims::num::int_big(call(&mut rt, "T.intOfNat", vec![n(i32::MAX as u64 + 1)]).borrow()), num_bigint::BigInt::from(i32::MAX as i64 + 1));
        let big_int_res = call(&mut rt, "T.intOfNat", vec![vo(big_n.clone().erase())]);
        assert_eq!(big_int_res.borrow().addr(), big_n.borrow().addr(), "Int.ofNat on big Nat must reuse object");
        assert_eq!(lean_rt::prims::num::int_big(big_int_res.borrow()), num_bigint::BigInt::from(1u128 << 64));

        // Int.negSucc (0, i32::MAX -> i32::MIN, i32::MAX + 1 -> slow).
        assert_eq!(lean_rt::prims::num::int_big(call(&mut rt, "T.intNegSucc", vec![n(0)]).borrow()), num_bigint::BigInt::from(-1));
        assert_eq!(lean_rt::prims::num::int_big(call(&mut rt, "T.intNegSucc", vec![n(i32::MAX as u64)]).borrow()), num_bigint::BigInt::from(i32::MIN));
        assert_eq!(lean_rt::prims::num::int_big(call(&mut rt, "T.intNegSucc", vec![n(i32::MAX as u64 + 1)]).borrow()), num_bigint::BigInt::from(i32::MIN as i64 - 1));

        // Int.natAbs & Int.neg & Int.decNonneg.
        assert_eq!(lean_rt::prims::num::big(call(&mut rt, "T.intNatAbs", vec![i(-42)]).borrow()), num_bigint::BigInt::from(42));
        assert_eq!(lean_rt::prims::num::big(call(&mut rt, "T.intNatAbs", vec![i(i32::MIN as i64)]).borrow()), num_bigint::BigInt::from(2147483648u64));
        assert_eq!(lean_rt::prims::num::big(call(&mut rt, "T.intNatAbs", vec![vo(big_i.clone().erase())]).borrow()), num_bigint::BigInt::from(i32::MAX as u64 + 10));

        assert_eq!(lean_rt::prims::num::int_big(call(&mut rt, "T.intNeg", vec![i(-9)]).borrow()), num_bigint::BigInt::from(9));
        assert_eq!(lean_rt::prims::num::int_big(call(&mut rt, "T.intNeg", vec![i(i32::MIN as i64)]).borrow()), num_bigint::BigInt::from(2147483648i64));
        assert_eq!(lean_rt::prims::num::int_big(call(&mut rt, "T.intNeg", vec![vo(big_i.clone().erase())]).borrow()), num_bigint::BigInt::from(-(i32::MAX as i64 + 10)));

        assert_eq!(call_word(&mut rt, "T.intDecNonneg", vec![i(0)]), 1);
        assert_eq!(call_word(&mut rt, "T.intDecNonneg", vec![i(-1)]), 0);
        assert_eq!(call_word(&mut rt, "T.intDecNonneg", vec![i(i32::MIN as i64)]), 0);
        assert_eq!(call_word(&mut rt, "T.intDecNonneg", vec![vo(big_i.clone().erase())]), 1);

        // Int.decEq / Int.decLt / Int.decLe / Int.add / Int.sub / Int.mul.
        assert_eq!(call_word(&mut rt, "T.intDecEq", vec![i(-5), i(-5)]), 1);
        assert_eq!(call_word(&mut rt, "T.intDecEq", vec![i(-5), vo(big_i.clone().erase())]), 0);
        assert_eq!(call_word(&mut rt, "T.intDecEq", vec![vo(big_i.clone().erase()), vo(big_i.clone().erase())]), 1);
        assert_eq!(call_word(&mut rt, "T.intDecLt", vec![i(i32::MIN as i64), i(i32::MAX as i64)]), 1);
        assert_eq!(call_word(&mut rt, "T.intDecLt", vec![i(0), i(-1)]), 0);
        assert_eq!(call_word(&mut rt, "T.intDecLt", vec![i(0), vo(big_i.clone().erase())]), 1);
        assert_eq!(call_word(&mut rt, "T.intDecLe", vec![i(-1), i(-1)]), 1);
        assert_eq!(call_word(&mut rt, "T.intDecLe", vec![vo(big_i.clone().erase()), i(0)]), 0);
        assert_eq!(lean_rt::prims::num::int_big(call(&mut rt, "T.intAdd", vec![i(i32::MAX as i64), i(1)]).borrow()), num_bigint::BigInt::from(i32::MAX as i64 + 1));
        assert_eq!(lean_rt::prims::num::int_big(call(&mut rt, "T.intSub", vec![i(i32::MIN as i64), i(1)]).borrow()), num_bigint::BigInt::from(i32::MIN as i64 - 1));
        assert_eq!(lean_rt::prims::num::int_big(call(&mut rt, "T.intMul", vec![i(100_000), i(-100_000)]).borrow()), num_bigint::BigInt::from(-10_000_000_000i64));

        // Nat.decEq / Nat.decLt / Nat.decLe with mixed small/big.
        assert_eq!(call_word(&mut rt, "T.natDecEq", vec![n(5), vo(big_n.clone().erase())]), 0);
        assert_eq!(call_word(&mut rt, "T.natDecEq", vec![vo(big_n.clone().erase()), vo(big_n.clone().erase())]), 1);
        assert_eq!(call_word(&mut rt, "T.natDecLt", vec![n(5), vo(big_n.clone().erase())]), 1);
        assert_eq!(call_word(&mut rt, "T.natDecLt", vec![vo(big_n.clone().erase()), n(5)]), 0);
        assert_eq!(call_word(&mut rt, "T.natDecLt", vec![vo(big_n.clone().erase()), vo(big_n2.clone().erase())]), 1);
        assert_eq!(call_word(&mut rt, "T.natDecLe", vec![n(5), vo(big_n.clone().erase())]), 1);
        assert_eq!(call_word(&mut rt, "T.natDecLe", vec![vo(big_n.clone().erase()), n(5)]), 0);

        // USize.ofNatLT / USize.ofNat32 (small and big).
        assert_eq!(call_word(&mut rt, "T.usizeOfNatLT", vec![n(12345), n(0)]), 12345);
        assert_eq!(call_word(&mut rt, "T.usizeOfNatLT", vec![vo(big_n2.clone().erase()), n(0)]), 5);
        assert_eq!(call_word(&mut rt, "T.usizeOfNat32", vec![n(99), n(0)]), 99);

        // String.append & String.push: grow -> in-place fast path -> shared copy -> self-append -> UTF-8.
        let s = Obj::<Str>::string_of("hi");
        let s = call(&mut rt, "T.strAppend", vec![vo(s.erase()), vo(Obj::<Str>::string_of(" ").erase())]);
        let addr_after_grow = s.borrow().addr();
        let s = call(&mut rt, "T.strAppend", vec![vo(s.erase()), vo(Obj::<Str>::string_of("α").erase())]);
        assert_eq!(s.borrow().str(), "hi α");
        assert_eq!(s.borrow().downcast::<Str>().unwrap().char_count(), 4);
        // Push ASCII in place (reusing spare capacity from growth) and non-ASCII via slow path.
        let s = call(&mut rt, "T.strPush", vec![vo(s.erase()), lean_rt::typed::Value::Scalar(b'!' as u64)]);
        assert_eq!(s.borrow().str(), "hi α!");
        assert_eq!(s.borrow().downcast::<Str>().unwrap().char_count(), 5);
        assert_eq!(s.borrow().addr(), addr_after_grow, "in-place append/push should reuse exclusive buffer");
        let s = call(&mut rt, "T.strPush", vec![vo(s.erase()), lean_rt::typed::Value::Scalar('λ' as u64)]);
        assert_eq!(s.borrow().str(), "hi α!λ");
        assert_eq!(s.borrow().downcast::<Str>().unwrap().char_count(), 6);
        // Self-append (`s ++ s`) must not alias memcpy.
        let s_dup = s.clone();
        let s_self = call(&mut rt, "T.strAppend", vec![vo(s.erase()), vo(s_dup.clone())]);
        assert_eq!(s_self.borrow().str(), "hi α!λhi α!λ");
        assert_eq!(s_dup.borrow().str(), "hi α!λ");
        // Tracked fileName observation on inline String.append and String.push.
        let tracked = Obj::<Str>::string_of("f.lean");
        rt.track_file_name(tracked.borrow().addr());
        let _ = call(&mut rt, "T.strAppend", vec![vo(Obj::<Str>::string_of("pre:").erase()), vo(tracked.clone().erase())]);
        assert!(rt.clear_file_name(), "inline String.append must observe tracked fileName");
        let tracked_push = call(&mut rt, "T.strAppend", vec![vo(Obj::<Str>::string_of("g").erase()), vo(Obj::<Str>::string_of(".lean").erase())]);
        let tracked_push_addr = tracked_push.borrow().addr();
        rt.track_file_name(tracked_push_addr);
        let pushed_tracked = call(&mut rt, "T.strPush", vec![vo(tracked_push), lean_rt::typed::Value::Scalar(b'!' as u64)]);
        assert_eq!(pushed_tracked.borrow().addr(), tracked_push_addr, "inline String.push should run in place");
        assert!(rt.clear_file_name(), "inline String.push must observe tracked fileName");

        assert_eq!(rt.native_ran().len(), decls.len(), "every wrapper must execute as native code");

        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn native_inline_expr_ops_match_ir() {
        let dir = std::env::temp_dir().join(format!("leap-native-expr-ops-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(dir.join("work")).unwrap();

        let mk_wrap = |name: &str, callee: &str, params: &[(bool, Obj<IrType>)], ret_ty: Obj<IrType>| -> Obj<IrDecl> {
            let ps: Vec<_> = params.iter().enumerate()
                .map(|(i, (borrow, ty))| Obj::<IrParam>::new(Obj::<Nat>::small(i), *borrow, ty.clone()).erase())
                .collect();
            let xs: Obj<Array<IrParam>> = Obj::array(ps.into_iter()).downcast().unwrap();
            let args: Vec<_> = (0..params.len())
                .map(|i| Obj::<IrArg>::var(Obj::<Nat>::small(i)).erase())
                .collect();
            let ys: Obj<Array<IrArg>> = Obj::array(args.into_iter()).downcast().unwrap();
            let e = Obj::<IrExpr>::fap(Obj::<Name>::of_str(callee), ys);
            let res_var = Obj::<Nat>::small(params.len());
            let body = Obj::<IrFnBody>::vdecl(
                res_var.clone(),
                ret_ty.clone(),
                e,
                Obj::<IrFnBody>::ret(Obj::<IrArg>::var(res_var)),
            );
            let none: Obj<Opt<Name>> = Obj::scalar(0).downcast().unwrap();
            let info = Obj::<IrDeclInfo>::new(none, Obj::<Nat>::small(0), Obj::<Nat>::small(1));
            Obj::<IrDecl>::fdecl(Obj::<Name>::of_str(name), xs, ret_ty, body, info)
        };

        let obj = || Obj::<IrType>::object();
        let tobj = || Obj::<IrType>::tobject();
        let u8t = || Obj::<IrType>::uint8();
        let erased = || Obj::<IrType>::erased();
        let decls = vec![
            mk_wrap("T.cleanup", "Lean.Expr.cleanupAnnotations", &[(true, obj())], obj()),
            mk_wrap("T.consumeTypeAnn", "Lean.Expr.consumeTypeAnnotations", &[(false, obj())], obj()),
            mk_wrap("T.consumeMData", "Lean.Expr.consumeMData", &[(true, obj())], obj()),
            mk_wrap("T.appFnCleanup", "Lean.Expr.appFnCleanup", &[(true, obj()), (false, erased())], obj()),
            mk_wrap("T.getAppFn", "Lean.Expr.getAppFn", &[(true, obj())], obj()),
            mk_wrap("T.getAppFn'", "Lean.Expr.getAppFn'", &[(true, obj())], obj()),
            mk_wrap("T.getAppNumArgs", "Lean.Expr.getAppNumArgs", &[(true, obj())], tobj()),
            mk_wrap("T.getAppNumArgs'", "Lean.Expr.getAppNumArgs'", &[(true, obj())], tobj()),
            mk_wrap("T.isConstOf", "Lean.Expr.isConstOf", &[(true, obj()), (true, tobj())], u8t()),
            mk_wrap("T.isAppOf", "Lean.Expr.isAppOf", &[(true, obj()), (true, tobj())], u8t()),
            mk_wrap("T.isAppOfArity", "Lean.Expr.isAppOfArity", &[(true, obj()), (true, tobj()), (false, tobj())], u8t()),
            mk_wrap("T.isAppOfArity'", "Lean.Expr.isAppOfArity'", &[(true, obj()), (true, tobj()), (false, tobj())], u8t()),
        ];

        // Self-recursive definition of an inlineable Lean.Expr function must keep its tail-self loop (`br label %start`).
        let self_rec_get_app_fn = mk_wrap("Lean.Expr.getAppFn", "Lean.Expr.getAppFn", &[(true, obj())], obj());
        let self_rec_emitted = emit::emit_module(
            Obj::<Name>::of_str("ModSelfRec").borrow(),
            &[99u8; 32],
            emit::Source::Declarations,
            &[self_rec_get_app_fn.borrow()],
            "leap_desc_self_rec",
            &emit::Layout { profile: false, indirect: Default::default(), exported: Default::default() },
        );
        assert!(self_rec_emitted.ll.contains("br label %start"), "self-recursive getAppFn must keep tail-self jump");
        assert!(self_rec_emitted.prims.is_empty(), "self-recursive getAppFn must not inline itself");

        let min_addr = decls.iter().map(|d| d.borrow().addr()).min().unwrap();
        let max_addr = decls.iter().map(|d| d.borrow().addr()).max().unwrap();
        let img = (min_addr, max_addr - min_addr + 64, [88u8; 32]);
        let layout = emit::Layout { profile: true, indirect: Default::default(), exported: Default::default() };
        let refs: Vec<Ref<'_, IrDecl>> = decls.iter().map(Obj::borrow).collect();
        let emitted = emit::emit_module(
            Obj::<Name>::of_str("ModExprOps").borrow(),
            &img.2,
            emit::Source::Image(img.0, img.1),
            &refs,
            "leap_desc_expr_ops",
            &layout,
        );
        assert_eq!(emitted.prims.len(), 12, "all 12 Expr forms must register check_prims rules: {:?}", emitted.prims);

        let bin = tools();
        let ll_path = dir.join("work/mod.ll");
        let obj_path = dir.join("work/mod.o");
        std::fs::write(&ll_path, emitted.ll).unwrap();
        compile(&bin, &ll_path, &obj_path, false).unwrap();
        let lib = dir.join("test_expr_ops.so");
        link(&bin, &dir.join("work"), &["leap_desc_expr_ops".into()], &emitted.prims, &[obj_path], &lib, false).unwrap();

        thread_local! {
            static SLOW_CALLS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
        }
        let take_slow = || SLOW_CALLS.with(|c| c.replace(0));

        // Sentinel objects returned by slow-path stubs so tests can tell fast path from fallback.
        let slow_expr = Obj::ctor(0, [Obj::<Nat>::small(999).erase()], 8);
        let slow_expr_addr = slow_expr.borrow().addr();
        thread_local! {
            static SLOW_SENTINEL: std::cell::RefCell<Option<Obj>> = const { std::cell::RefCell::new(None) };
        }
        SLOW_SENTINEL.with(|c| *c.borrow_mut() = Some(slow_expr));

        lean_rt::prim! {
            fn stub_owned1(_rt, _e: Obj) -> Obj {
                SLOW_CALLS.with(|c| c.set(c.get() + 1));
                Ok(SLOW_SENTINEL.with(|c| c.borrow().as_ref().unwrap().clone()))
            }
        }
        lean_rt::prim! {
            fn stub_borrow_erased(_rt, _e: Ref<'_>, _h: Obj) -> Obj {
                SLOW_CALLS.with(|c| c.set(c.get() + 1));
                Ok(SLOW_SENTINEL.with(|c| c.borrow().as_ref().unwrap().clone()))
            }
        }
        lean_rt::prim! {
            fn stub_borrow1(_rt, _e: Ref<'_>) -> Obj {
                SLOW_CALLS.with(|c| c.set(c.get() + 1));
                Ok(SLOW_SENTINEL.with(|c| c.borrow().as_ref().unwrap().clone()))
            }
        }
        lean_rt::prim! {
            fn stub_num_args(_rt, _e: Ref<'_>) -> Obj<Nat> {
                SLOW_CALLS.with(|c| c.set(c.get() + 1));
                Ok(Obj::<Nat>::small(777))
            }
        }
        lean_rt::prim! {
            fn stub_bool_bb(_rt, _e: Ref<'_>, _n: Ref<'_>) -> bool {
                SLOW_CALLS.with(|c| c.set(c.get() + 1));
                Ok(true)
            }
        }
        lean_rt::prim! {
            fn stub_bool_bbo(_rt, _e: Ref<'_>, _n: Ref<'_>, _a: Obj) -> bool {
                SLOW_CALLS.with(|c| c.set(c.get() + 1));
                Ok(true)
            }
        }

        let mut rt = Rt::new(TestHost);
        rt.over_typed("Lean.Expr.cleanupAnnotations", stub_borrow1());
        rt.over_typed("Lean.Expr.consumeTypeAnnotations", stub_owned1());
        rt.over_typed("Lean.Expr.consumeMData", stub_borrow1());
        rt.over_typed("Lean.Expr.appFnCleanup", stub_borrow_erased());
        rt.over_typed("Lean.Expr.getAppFn", stub_borrow1());
        rt.over_typed("Lean.Expr.getAppFn'", stub_borrow1());
        rt.over_typed("Lean.Expr.getAppNumArgs", stub_num_args());
        rt.over_typed("Lean.Expr.getAppNumArgs'", stub_num_args());
        rt.over_typed("Lean.Expr.isConstOf", stub_bool_bb());
        rt.over_typed("Lean.Expr.isAppOf", stub_bool_bb());
        rt.over_typed("Lean.Expr.isAppOfArity", stub_bool_bbo());
        rt.over_typed("Lean.Expr.isAppOfArity'", stub_bool_bbo());
        for d in &decls {
            rt.add_ir_decl(d.borrow());
        }
        rt.finish_imports();
        let mut src = |n: Ref<'_, Name>| match lean_rt::name::to_string(n).as_str() {
            "ModExprOps" => Some(ModuleSource::Image(Image { hash: img.2, begin: img.0, size: img.1 })),
            _ => None,
        };
        rt.load_native(&lib, &mut src).expect("all 12 Expr prim rules must verify");

        let call = |rt: &mut Rt<TestHost>, name: &str, args: Vec<lean_rt::typed::Value>| -> Obj {
            let f = rt.fun_id_of(Obj::<Name>::of_str(name).borrow());
            rt.call_values(f, args).unwrap()
        };
        let call_word = |rt: &mut Rt<TestHost>, name: &str, args: Vec<lean_rt::typed::Value>| -> u64 {
            let f = rt.fun_id_of(Obj::<Name>::of_str(name).borrow());
            rt.call_values_scalar(f, args).unwrap()
        };
        let vo = lean_rt::typed::Value::Obj;

        // Plain Expr constructors matching Lean.Expr layout.
        let mk_bvar = |i: usize| Obj::ctor(0, [Obj::<Nat>::small(i).erase()], 8);
        let mk_const = |n: Obj<Name>| Obj::ctor(4, [n.erase(), Obj::scalar(0)], 8);
        let mk_app = |f: Obj, a: Obj| Obj::ctor(5, [f, a], 8);
        let mk_mdata = |e: Obj| Obj::ctor(10, [Obj::scalar(0), e], 8);
        let mk_ext = || Obj::external_word(1, 42);

        let b0 = mk_bvar(0);
        let n_foo = Obj::<Name>::of_str("Foo.bar");
        let n_foo_fresh = Obj::<Name>::of_str("Foo.bar");
        assert_ne!(n_foo.borrow().addr(), n_foo_fresh.borrow().addr());
        let n_other = Obj::<Name>::of_str("Foo.baz");
        let n_anon: Obj<Name> = Obj::scalar(0).downcast().unwrap();

        let c_foo = mk_const(n_foo.clone());
        let c_anon = mk_const(n_anon.clone());
        let app1 = mk_app(c_foo.clone(), b0.clone());
        let app2 = mk_app(app1.clone(), b0.clone());
        let app3 = mk_app(app2.clone(), b0.clone());
        let app_anon = mk_app(c_anon.clone(), b0.clone());
        let md_b0 = mk_mdata(b0.clone());
        let md_md_c = mk_mdata(mk_mdata(c_foo.clone()));
        let app_md = mk_app(mk_mdata(c_foo.clone()), b0.clone());
        let md_app2 = mk_mdata(mk_app(mk_mdata(mk_app(mk_mdata(c_foo.clone()), b0.clone())), b0.clone()));

        let e_out = mk_app(mk_const(Obj::<Name>::of_str("outParam")), b0.clone());
        let e_semi = mk_app(mk_const(Obj::<Name>::of_str("semiOutParam")), b0.clone());
        let e_opt = mk_app(mk_app(mk_const(Obj::<Name>::of_str("optParam")), b0.clone()), b0.clone());
        let e_auto = mk_app(mk_app(mk_const(Obj::<Name>::of_str("autoParam")), b0.clone()), b0.clone());
        // `outParam` wrapped in `mdata` inside `app` is NOT an annotation (isOutParam uses isAppOfArity).
        let e_app_md_out = mk_app(mk_mdata(mk_const(Obj::<Name>::of_str("outParam"))), b0.clone());
        let ext = mk_ext();
        let app_ext = mk_app(ext.clone(), b0.clone());
        let app2_ext = mk_app(app_ext.clone(), b0.clone());
        let md_ext = mk_mdata(ext.clone());

        // 1. cleanupAnnotations & consumeTypeAnnotations fast paths (same pointer, 0 slow calls).
        for e in [&b0, &c_foo, &app1, &app2, &app3, &app_anon, &e_app_md_out] {
            let r1 = call(&mut rt, "T.cleanup", vec![vo(e.clone())]);
            assert_eq!(r1.borrow().addr(), e.borrow().addr());
            assert_eq!(take_slow(), 0);
            let r2 = call(&mut rt, "T.consumeTypeAnn", vec![vo(e.clone())]);
            assert_eq!(r2.borrow().addr(), e.borrow().addr());
            assert_eq!(take_slow(), 0);
        }
        // mdata: slow for cleanupAnnotations, fast identity for consumeTypeAnnotations.
        assert_eq!(call(&mut rt, "T.cleanup", vec![vo(md_b0.clone())]).borrow().addr(), slow_expr_addr);
        assert_eq!(take_slow(), 1);
        assert_eq!(call(&mut rt, "T.consumeTypeAnn", vec![vo(md_b0.clone())]).borrow().addr(), md_b0.borrow().addr());
        assert_eq!(take_slow(), 0);
        // Annotations & externals: slow path for both.
        for e in [&e_out, &e_semi, &e_opt, &e_auto, &ext, &app_ext, &app2_ext] {
            assert_eq!(call(&mut rt, "T.cleanup", vec![vo(e.clone())]).borrow().addr(), slow_expr_addr);
            assert_eq!(take_slow(), 1);
            assert_eq!(call(&mut rt, "T.consumeTypeAnn", vec![vo(e.clone())]).borrow().addr(), slow_expr_addr);
            assert_eq!(take_slow(), 1);
        }

        // 2. appFnCleanup: shared and exclusive fast paths + slow fallbacks.
        let r_shared = call(&mut rt, "T.appFnCleanup", vec![vo(app2.clone()), vo(Obj::scalar(0))]);
        assert_eq!(r_shared.borrow().addr(), app1.borrow().addr());
        assert_eq!(take_slow(), 0);
        let excl_app = mk_app(c_foo.clone(), b0.clone());
        let r_excl = call(&mut rt, "T.appFnCleanup", vec![vo(excl_app), vo(Obj::scalar(0))]);
        assert_eq!(r_excl.borrow().addr(), c_foo.borrow().addr());
        assert_eq!(take_slow(), 0);
        for e in [&ext, &app_ext, &mk_app(md_b0.clone(), b0.clone()), &mk_app(e_out.clone(), b0.clone())] {
            assert_eq!(call(&mut rt, "T.appFnCleanup", vec![vo(e.clone()), vo(Obj::scalar(0))]).borrow().addr(), slow_expr_addr);
            assert_eq!(take_slow(), 1);
        }

        // 3. consumeMData.
        assert_eq!(call(&mut rt, "T.consumeMData", vec![vo(b0.clone())]).borrow().addr(), b0.borrow().addr());
        assert_eq!(take_slow(), 0);
        assert_eq!(call(&mut rt, "T.consumeMData", vec![vo(md_md_c.clone())]).borrow().addr(), c_foo.borrow().addr());
        assert_eq!(take_slow(), 0);
        for e in [&ext, &md_ext] {
            assert_eq!(call(&mut rt, "T.consumeMData", vec![vo(e.clone())]).borrow().addr(), slow_expr_addr);
            assert_eq!(take_slow(), 1);
        }

        // 4. getAppFn & getAppFn'.
        assert_eq!(call(&mut rt, "T.getAppFn", vec![vo(app3.clone())]).borrow().addr(), c_foo.borrow().addr());
        assert_eq!(take_slow(), 0);
        assert_eq!(call(&mut rt, "T.getAppFn", vec![vo(app_md.clone())]).borrow().addr(), app_md.borrow().field(0).addr());
        assert_eq!(take_slow(), 0);
        assert_eq!(call(&mut rt, "T.getAppFn'", vec![vo(md_app2.clone())]).borrow().addr(), c_foo.borrow().addr());
        assert_eq!(take_slow(), 0);
        for e in [&ext, &app_ext] {
            assert_eq!(call(&mut rt, "T.getAppFn", vec![vo(e.clone())]).borrow().addr(), slow_expr_addr);
            assert_eq!(take_slow(), 1);
            assert_eq!(call(&mut rt, "T.getAppFn'", vec![vo(e.clone())]).borrow().addr(), slow_expr_addr);
            assert_eq!(take_slow(), 1);
        }
        assert_eq!(call(&mut rt, "T.getAppFn'", vec![vo(md_ext.clone())]).borrow().addr(), slow_expr_addr);
        assert_eq!(take_slow(), 1);

        // 5. getAppNumArgs & getAppNumArgs'.
        assert_eq!(call(&mut rt, "T.getAppNumArgs", vec![vo(b0.clone())]).borrow().downcast::<Nat>().unwrap().small(), Some(0));
        assert_eq!(take_slow(), 0);
        assert_eq!(call(&mut rt, "T.getAppNumArgs", vec![vo(app3.clone())]).borrow().downcast::<Nat>().unwrap().small(), Some(3));
        assert_eq!(take_slow(), 0);
        assert_eq!(call(&mut rt, "T.getAppNumArgs", vec![vo(md_app2.clone())]).borrow().downcast::<Nat>().unwrap().small(), Some(0));
        assert_eq!(take_slow(), 0);
        assert_eq!(call(&mut rt, "T.getAppNumArgs'", vec![vo(md_app2.clone())]).borrow().downcast::<Nat>().unwrap().small(), Some(2));
        assert_eq!(take_slow(), 0);
        for e in [&ext, &app_ext] {
            assert_eq!(call(&mut rt, "T.getAppNumArgs", vec![vo(e.clone())]).borrow().downcast::<Nat>().unwrap().small(), Some(777));
            assert_eq!(take_slow(), 1);
            assert_eq!(call(&mut rt, "T.getAppNumArgs'", vec![vo(e.clone())]).borrow().downcast::<Nat>().unwrap().small(), Some(777));
            assert_eq!(take_slow(), 1);
        }
        assert_eq!(call(&mut rt, "T.getAppNumArgs'", vec![vo(md_ext.clone())]).borrow().downcast::<Nat>().unwrap().small(), Some(777));
        assert_eq!(take_slow(), 1);

        // 6. isConstOf & isAppOf.
        assert_eq!(call_word(&mut rt, "T.isConstOf", vec![vo(c_foo.clone()), vo(n_foo.clone().erase())]), 1);
        assert_eq!(call_word(&mut rt, "T.isConstOf", vec![vo(c_foo.clone()), vo(n_foo_fresh.clone().erase())]), 1);
        assert_eq!(call_word(&mut rt, "T.isConstOf", vec![vo(c_foo.clone()), vo(n_other.clone().erase())]), 0);
        assert_eq!(call_word(&mut rt, "T.isConstOf", vec![vo(c_foo.clone()), vo(n_anon.clone().erase())]), 0);
        assert_eq!(call_word(&mut rt, "T.isConstOf", vec![vo(c_anon.clone()), vo(n_anon.clone().erase())]), 1);
        assert_eq!(call_word(&mut rt, "T.isConstOf", vec![vo(app1.clone()), vo(n_foo.clone().erase())]), 0);
        assert_eq!(take_slow(), 0);
        assert_eq!(call_word(&mut rt, "T.isConstOf", vec![vo(ext.clone()), vo(n_foo.clone().erase())]), 1);
        assert_eq!(take_slow(), 1);

        assert_eq!(call_word(&mut rt, "T.isAppOf", vec![vo(c_foo.clone()), vo(n_foo_fresh.clone().erase())]), 1);
        assert_eq!(call_word(&mut rt, "T.isAppOf", vec![vo(app3.clone()), vo(n_foo_fresh.clone().erase())]), 1);
        assert_eq!(call_word(&mut rt, "T.isAppOf", vec![vo(app3.clone()), vo(n_other.clone().erase())]), 0);
        assert_eq!(call_word(&mut rt, "T.isAppOf", vec![vo(app_md.clone()), vo(n_foo.clone().erase())]), 0);
        assert_eq!(call_word(&mut rt, "T.isAppOf", vec![vo(b0.clone()), vo(n_foo.clone().erase())]), 0);
        assert_eq!(take_slow(), 0);
        for e in [&ext, &app_ext] {
            assert_eq!(call_word(&mut rt, "T.isAppOf", vec![vo(e.clone()), vo(n_foo.clone().erase())]), 1);
            assert_eq!(take_slow(), 1);
        }

        // 7. isAppOfArity & isAppOfArity'.
        let nat = |k: usize| vo(Obj::<Nat>::small(k).erase());
        let big_nat = Obj::<Nat>::of_big(num_bigint::BigInt::from(1u128 << 64));
        assert_eq!(call_word(&mut rt, "T.isAppOfArity", vec![vo(c_foo.clone()), vo(n_foo_fresh.clone().erase()), nat(0)]), 1);
        assert_eq!(call_word(&mut rt, "T.isAppOfArity", vec![vo(c_foo.clone()), vo(n_foo.clone().erase()), nat(1)]), 0);
        assert_eq!(call_word(&mut rt, "T.isAppOfArity", vec![vo(app3.clone()), vo(n_foo_fresh.clone().erase()), nat(3)]), 1);
        assert_eq!(call_word(&mut rt, "T.isAppOfArity", vec![vo(app3.clone()), vo(n_foo.clone().erase()), nat(2)]), 0);
        assert_eq!(call_word(&mut rt, "T.isAppOfArity", vec![vo(app3.clone()), vo(n_foo.clone().erase()), nat(4)]), 0);
        assert_eq!(call_word(&mut rt, "T.isAppOfArity", vec![vo(app3.clone()), vo(n_other.clone().erase()), nat(3)]), 0);
        assert_eq!(call_word(&mut rt, "T.isAppOfArity", vec![vo(md_app2.clone()), vo(n_foo.clone().erase()), nat(2)]), 0);
        // App(EXTERNAL, b0) with arity 0 is immediately false without touching EXTERNAL.
        assert_eq!(call_word(&mut rt, "T.isAppOfArity", vec![vo(app_ext.clone()), vo(n_foo.clone().erase()), nat(0)]), 0);
        assert_eq!(call_word(&mut rt, "T.isAppOfArity'", vec![vo(md_app2.clone()), vo(n_foo_fresh.clone().erase()), nat(2)]), 1);
        assert_eq!(call_word(&mut rt, "T.isAppOfArity'", vec![vo(md_app2.clone()), vo(n_foo.clone().erase()), nat(1)]), 0);
        assert_eq!(call_word(&mut rt, "T.isAppOfArity'", vec![vo(md_app2.clone()), vo(n_other.clone().erase()), nat(2)]), 0);
        assert_eq!(take_slow(), 0);
        // Slow paths: big Nat arity (owned) and EXTERNAL.
        assert_eq!(call_word(&mut rt, "T.isAppOfArity", vec![vo(app3.clone()), vo(n_foo.clone().erase()), vo(big_nat.clone().erase())]), 1);
        assert_eq!(take_slow(), 1);
        assert_eq!(call_word(&mut rt, "T.isAppOfArity'", vec![vo(app3.clone()), vo(n_foo.clone().erase()), vo(big_nat.erase())]), 1);
        assert_eq!(take_slow(), 1);
        for (e, k) in [(&ext, 0), (&ext, 1), (&app_ext, 1)] {
            assert_eq!(call_word(&mut rt, "T.isAppOfArity", vec![vo(e.clone()), vo(n_foo.clone().erase()), nat(k)]), 1);
            assert_eq!(take_slow(), 1);
            assert_eq!(call_word(&mut rt, "T.isAppOfArity'", vec![vo(e.clone()), vo(n_foo.clone().erase()), nat(k)]), 1);
            assert_eq!(take_slow(), 1);
        }
        assert_eq!(call_word(&mut rt, "T.isAppOfArity'", vec![vo(md_ext.clone()), vo(n_foo.clone().erase()), nat(0)]), 1);
        assert_eq!(take_slow(), 1);

        assert_eq!(rt.native_ran().len(), decls.len(), "every wrapper must execute as native code");

        SLOW_SENTINEL.with(|c| *c.borrow_mut() = None);
        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn precompiled_module_fast_codegen_preserves_tail_calls_and_exports() {
        use lean_rt::views::{IrAlt, IrCtorInfo};

        let dir = std::env::temp_dir().join(format!("leap-native-fast-precompile-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();

        // Tail-recursive countdown: `def T.countdown (n : Nat) : Nat := if n == 0 then 0 else T.countdown (n - 1)`.
        // Running 250_000 iterations verifies `LLC_FAST` (`llc -O1` without `opt`) preserves `tailcc` TCO.
        let p0 = Obj::<IrParam>::new(Obj::<Nat>::small(0), false, Obj::<IrType>::object()).erase();
        let params: Obj<Array<IrParam>> = Obj::array([p0].into_iter()).downcast().unwrap();
        let v0 = || Obj::<IrArg>::var(Obj::<Nat>::small(0)).erase();
        let v1 = || Obj::<IrArg>::var(Obj::<Nat>::small(1)).erase();
        let v3 = || Obj::<IrArg>::var(Obj::<Nat>::small(3)).erase();
        let v4 = || Obj::<IrArg>::var(Obj::<Nat>::small(4)).erase();
        let zero_args: Obj<Array<IrArg>> = Obj::array([v0(), v1()].into_iter()).downcast().unwrap();
        let sub_args: Obj<Array<IrArg>> = Obj::array([v0(), v3()].into_iter()).downcast().unwrap();
        let rec_args: Obj<Array<IrArg>> = Obj::array([v4()].into_iter()).downcast().unwrap();
        let false_info = Obj::<IrCtorInfo>::new(
            Obj::<Name>::of_str("Bool.false"),
            Obj::<Nat>::small(0),
            Obj::<Nat>::small(0),
            Obj::<Nat>::small(0),
            Obj::<Nat>::small(0),
        );
        let true_info = Obj::<IrCtorInfo>::new(
            Obj::<Name>::of_str("Bool.true"),
            Obj::<Nat>::small(1),
            Obj::<Nat>::small(0),
            Obj::<Nat>::small(0),
            Obj::<Nat>::small(0),
        );
        // False branch: v3 := 1; v4 := Nat.sub v0 v3; v5 := T.countdown v4; ret v5
        let rec_branch = Obj::<IrFnBody>::vdecl(
            Obj::<Nat>::small(3),
            Obj::<IrType>::object(),
            Obj::<IrExpr>::lit(Obj::<IrLitVal>::num_(Obj::<Nat>::small(1))),
            Obj::<IrFnBody>::vdecl(
                Obj::<Nat>::small(4),
                Obj::<IrType>::object(),
                Obj::<IrExpr>::fap(Obj::<Name>::of_str("Nat.sub"), sub_args),
                Obj::<IrFnBody>::vdecl(
                    Obj::<Nat>::small(5),
                    Obj::<IrType>::object(),
                    Obj::<IrExpr>::fap(Obj::<Name>::of_str("T.countdown"), rec_args),
                    Obj::<IrFnBody>::ret(Obj::<IrArg>::var(Obj::<Nat>::small(5))),
                ),
            ),
        );
        let done_branch = Obj::<IrFnBody>::ret(Obj::<IrArg>::var(Obj::<Nat>::small(1)));
        let alts: Obj<Array<IrAlt>> = Obj::array([
            Obj::<IrAlt>::ctor_(false_info, rec_branch).erase(),
            Obj::<IrAlt>::ctor_(true_info, done_branch).erase(),
        ].into_iter()).downcast().unwrap();
        let body = Obj::<IrFnBody>::vdecl(
            Obj::<Nat>::small(1),
            Obj::<IrType>::object(),
            Obj::<IrExpr>::lit(Obj::<IrLitVal>::num_(Obj::<Nat>::small(0))),
            Obj::<IrFnBody>::vdecl(
                Obj::<Nat>::small(2),
                Obj::<IrType>::uint8(),
                Obj::<IrExpr>::fap(Obj::<Name>::of_str("Nat.decEq"), zero_args),
                Obj::<IrFnBody>::case(Obj::<Name>::of_str("Bool"), Obj::<Nat>::small(2), Obj::<IrType>::uint8(), alts),
            ),
        );
        let none: Obj<Opt<Name>> = Obj::scalar(0).downcast().unwrap();
        let info = Obj::<IrDeclInfo>::new(none, Obj::<Nat>::small(0), Obj::<Nat>::small(1));
        let decl = Obj::<IrDecl>::fdecl(Obj::<Name>::of_str("T.countdown"), params, Obj::<IrType>::object(), body, info);

        let mod_name = Obj::<Name>::of_str("ModFastPrecompile");
        let code = module_code(mod_name.borrow(), &[decl.borrow()], Default::default());
        let lib = dir.join("mod.so");
        for folder in folders(&dir) { std::fs::create_dir_all(folder).unwrap(); }
        build_module(&code, &dir, &lib).unwrap();

        let exp_name = Obj::<Name>::of_str("T.countdown");
        let exp = export_code(&[decl.borrow()], &[(exp_name.borrow(), "test_fast_countdown".into())]).unwrap();
        let exp_lib = dir.join("mod.exports.so");
        build_exports(&exp, &dir, &exp_lib).unwrap();
        assert!(exp_lib.is_file());

        let mut rt = Rt::new(TestHost);
        lean_rt::externs::register(&mut rt);
        rt.add_ir_decl(decl.borrow());
        rt.finish_imports();
        let mut src = |n: Ref<'_, Name>| (lean_rt::name::to_string(n) == "ModFastPrecompile").then_some(ModuleSource::Declarations);
        let loaded = rt.load_native(&lib, &mut src).unwrap();
        assert_eq!(loaded.functions, 1);

        let f = rt.fun_id_of(exp_name.borrow());
        let out = rt.call_values(f, vec![lean_rt::typed::Value::Obj(Obj::<Nat>::of_u64(250_000).erase())]).unwrap();
        assert_eq!(out.borrow().downcast::<Nat>().unwrap().small(), Some(0));

        let _ = std::fs::remove_dir_all(&dir);
    }

    /// Calls whose arguments do not all fit in registers, in tail position and with values live across them, of
    /// functions of 5 to 13 parameters: on AArch64 these are the calls the emitter pads and shims
    /// (`emit::tail_shimmed`), the module's stubs' own (two words more) among them.
    #[test]
    fn calls_with_stack_arguments_keep_every_argument_and_live_value() {
        use lean_rt::views::IrCtorInfo;

        let nat = |n: usize| Obj::<Nat>::small(n);
        let args = |xs: &[usize]| -> Obj<Array<IrArg>> {
            Obj::array(xs.iter().map(|&x| Obj::<IrArg>::var(nat(x)).erase())).downcast().unwrap()
        };
        let call = |f: &str, xs: &[usize]| Obj::<IrExpr>::fap(Obj::<Name>::of_str(f), args(xs));
        let tuple = |xs: &[usize]| {
            Obj::<IrExpr>::ctor_(Obj::<IrCtorInfo>::new(Obj::<Name>::of_str("T.mk"), nat(0), nat(xs.len()), nat(0), nat(0)), args(xs))
        };
        // The function `name` of `params` borrowed parameters, which binds `lets` to the variables after them and
        // returns the last.
        let decl = |name: &str, params: usize, lets: Vec<Obj<IrExpr>>| {
            let last = params + lets.len() - 1;
            let ret = Obj::<IrFnBody>::ret(Obj::<IrArg>::var(nat(last)));
            let body = lets.into_iter().enumerate().rev().fold(ret, |b, (i, e)| Obj::<IrFnBody>::vdecl(nat(params + i), Obj::<IrType>::object(), e, b));
            let ps: Obj<Array<IrParam>> = Obj::array((0..params).map(|i| Obj::<IrParam>::new(nat(i), true, Obj::<IrType>::object()).erase())).downcast().unwrap();
            let none: Obj<Opt<Name>> = Obj::scalar(0).downcast().unwrap();
            Obj::<IrDecl>::fdecl(Obj::<Name>::of_str(name), ps, Obj::<IrType>::object(), body, Obj::<IrDeclInfo>::new(none, nat(0), nat(1)))
        };
        let widths = 5..=13usize;
        let mut decls = Vec::new();
        for n in widths.clone() {
            let (wide, wrap) = (format!("T.wide{n}"), format!("T.wrap{n}"));
            let mixed: Vec<usize> = (0..n).map(|i| [0, 1, 2][i % 3]).collect();
            let swapped: Vec<usize> = (0..n).map(|i| [1, 0][i % 2]).collect();
            decls.push(decl(&wide, n, vec![tuple(&(0..n).collect::<Vec<_>>())]));
            // Small enough to be inlined into `T.user`, where its tail call is no longer one.
            decls.push(decl(&wrap, 2, vec![Obj::<IrExpr>::lit(Obj::<IrLitVal>::num_(nat(7))), call(&wide, &mixed)]));
            decls.push(decl(&format!("T.user{n}"), 2, vec![call(&wrap, &[0, 1]), call(&wrap, &[1, 0]), call(&wide, &swapped), tuple(&[2, 3, 4, 0, 1])]));
        }
        let refs: Vec<_> = decls.iter().map(|d| d.borrow()).collect();
        let through_stubs: rustc_hash::FxHashSet<String> = widths.clone().flat_map(|n| [format!("T.wide{n}"), format!("T.wrap{n}")]).collect();
        let dir = std::env::temp_dir().join(format!("leap-native-stack-arguments-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        for (k, (indirect, optimized)) in [(Default::default(), true), (through_stubs.clone(), true), (Default::default(), false), (through_stubs, false)].into_iter().enumerate() {
            let code = module_code(Obj::<Name>::of_str("ModWide").borrow(), &refs, indirect);
            let work = dir.join(k.to_string());
            for folder in folders(&work) { std::fs::create_dir_all(folder).unwrap(); }
            let lib = work.join("mod.so");
            if optimized {
                let (ll, obj) = (work.join("mod.ll"), work.join("mod.o"));
                std::fs::write(&ll, &code.ll).unwrap();
                compile(&tools(), &ll, &obj, false).unwrap();
                link(&tools(), &work.join("work"), std::slice::from_ref(&code.symbol), &code.prims, &[obj], &lib, false).unwrap();
            } else {
                build_module(&code, &work, &lib).unwrap();
            }
            let mut rt = Rt::new(TestHost);
            for d in &refs { rt.add_ir_decl(*d); }
            rt.finish_imports();
            let loaded = rt.load_native(&lib, &mut |n| (lean_rt::name::to_string(n) == "ModWide").then_some(ModuleSource::Declarations)).unwrap();
            assert_eq!(loaded.functions, decls.len());
            for n in widths.clone() {
                let f = rt.fun_id_of(Obj::<Name>::of_str(&format!("T.user{n}")).borrow());
                // Twice: a slot's first call goes through its stub.
                for _ in 0..2 {
                    let (x, y) = (1001usize, 2002usize);
                    let out = rt.call_values(f, vec![lean_rt::typed::Value::Obj(Obj::scalar(x)), lean_rt::typed::Value::Obj(Obj::scalar(y))]).unwrap();
                    let fields = |o: Ref<'_>| (0..o.num_objs()).map(|i| o.field(i).unbox()).collect::<Vec<_>>();
                    let out = out.borrow();
                    let mixed = |x, y| (0..n).map(|i| [x, y, 7][i % 3]).collect::<Vec<_>>();
                    assert_eq!(fields(out.field(0)), mixed(x, y), "variant {k}, {n} arguments");
                    assert_eq!(fields(out.field(1)), mixed(y, x), "variant {k}, {n} arguments");
                    assert_eq!(fields(out.field(2)), (0..n).map(|i| [y, x][i % 2]).collect::<Vec<_>>(), "variant {k}, {n} arguments");
                    assert_eq!((out.field(3).unbox(), out.field(4).unbox()), (x, y), "variant {k}, {n} arguments");
                }
            }
        }
        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn resolve_tools_uses_complete_bundle_else_build_sysroot() {
        let dir = std::env::temp_dir().join(format!("lean-native-tools-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        let bundled = dir.join("sysroot").join(RUSTLIB_BIN);
        let build_tools = dir.join("build-sysroot").join(RUSTLIB_BIN);
        std::fs::create_dir_all(&bundled).unwrap();
        for tool in ["opt", "llc", "rust-lld"] {
            std::fs::write(bundled.join(tool), b"").unwrap();
        }
        let exe = dir.join("bin/leap-elab");
        assert_eq!(resolve_tools(Some(&exe), &build_tools), bundled);

        // Missing any required tool skips the incomplete bundle and falls back to the build-time sysroot.
        std::fs::remove_file(bundled.join("llc")).unwrap();
        assert_eq!(resolve_tools(Some(&exe), &build_tools), build_tools);
        assert_eq!(resolve_tools(None, &build_tools), build_tools);

        // The embedded build-time sysroot and LLVM version from build.rs are populated and valid.
        let embedded = Path::new(env!("LEAP_BUILD_LLVM_TOOLS"));
        assert!(has_llvm_tools(embedded), "expected llvm-tools in {}", embedded.display());
        assert!(env!("LEAP_LLVM_VERSION").starts_with("LLVM "));

        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn native_inline_array_set_and_push_handle_exclusive_shared_and_oob() {
        let dir = std::env::temp_dir().join(format!("leap-native-array-ops-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(dir.join("work")).unwrap();

        let mk_wrap = |name: &str, callee: &str, params: &[(bool, Obj<IrType>)], ret_ty: Obj<IrType>| -> Obj<IrDecl> {
            let ps: Vec<_> = params.iter().enumerate()
                .map(|(i, (borrow, ty))| Obj::<IrParam>::new(Obj::<Nat>::small(i), *borrow, ty.clone()).erase())
                .collect();
            let xs: Obj<Array<IrParam>> = Obj::array(ps.into_iter()).downcast().unwrap();
            let args: Vec<_> = (0..params.len())
                .map(|i| Obj::<IrArg>::var(Obj::<Nat>::small(i)).erase())
                .collect();
            let ys: Obj<Array<IrArg>> = Obj::array(args.into_iter()).downcast().unwrap();
            let e = Obj::<IrExpr>::fap(Obj::<Name>::of_str(callee), ys);
            let res_var = Obj::<Nat>::small(params.len());
            let body = Obj::<IrFnBody>::vdecl(
                res_var.clone(),
                ret_ty.clone(),
                e,
                Obj::<IrFnBody>::ret(Obj::<IrArg>::var(res_var)),
            );
            let none: Obj<Opt<Name>> = Obj::scalar(0).downcast().unwrap();
            let info = Obj::<IrDeclInfo>::new(none, Obj::<Nat>::small(0), Obj::<Nat>::small(1));
            Obj::<IrDecl>::fdecl(Obj::<Name>::of_str(name), xs, ret_ty, body, info)
        };

        let obj = || Obj::<IrType>::object();
        let tobj = || Obj::<IrType>::tobject();
        let uszt = || Obj::<IrType>::usize();
        let erased = || Obj::<IrType>::erased();
        let decls = vec![
            mk_wrap("T.push", "Array.push", &[(false, erased()), (false, obj()), (false, obj())], obj()),
            mk_wrap("T.uset", "Array.uset", &[(false, erased()), (false, obj()), (false, uszt()), (false, obj()), (false, erased())], obj()),
            mk_wrap("T.set", "Array.set", &[(false, erased()), (false, obj()), (true, tobj()), (false, obj()), (false, erased())], obj()),
            mk_wrap("T.setBang", "Array.set!", &[(false, erased()), (false, obj()), (true, tobj()), (false, obj())], obj()),
        ];

        let min_addr = decls.iter().map(|d| d.borrow().addr()).min().unwrap();
        let max_addr = decls.iter().map(|d| d.borrow().addr()).max().unwrap();
        let img = (min_addr, max_addr - min_addr + 64, [55u8; 32]);
        let layout = emit::Layout { profile: true, indirect: Default::default(), exported: Default::default() };
        let refs: Vec<Ref<'_, IrDecl>> = decls.iter().map(Obj::borrow).collect();
        let emitted = emit::emit_module(
            Obj::<Name>::of_str("ModArrayOps").borrow(),
            &img.2,
            emit::Source::Image(img.0, img.1),
            &refs,
            "leap_desc_array_ops",
            &layout,
        );

        let bin = tools();
        let ll_path = dir.join("work/mod.ll");
        let obj_path = dir.join("work/mod.o");
        std::fs::write(&ll_path, emitted.ll).unwrap();
        compile(&bin, &ll_path, &obj_path, false).unwrap();
        let lib = dir.join("test_array_ops.so");
        link(&bin, &dir.join("work"), &["leap_desc_array_ops".into()], &emitted.prims, &[obj_path], &lib, false).unwrap();

        let mut rt = Rt::new(TestHost);
        lean_rt::externs::register(&mut rt);
        for d in &decls {
            rt.add_ir_decl(d.borrow());
        }
        rt.finish_imports();
        let mut src = |n: Ref<'_, Name>| match lean_rt::name::to_string(n).as_str() {
            "ModArrayOps" => Some(ModuleSource::Image(Image { hash: img.2, begin: img.0, size: img.1 })),
            _ => None,
        };
        rt.load_native(&lib, &mut src).unwrap();

        let call = |rt: &mut Rt<TestHost>, name: &str, args: Vec<lean_rt::typed::Value>| -> Obj {
            let f = rt.fun_id_of(Obj::<Name>::of_str(name).borrow());
            rt.call_values(f, args).unwrap()
        };
        let vo = lean_rt::typed::Value::Obj;
        let vs = lean_rt::typed::Value::Scalar;
        let er = || vo(Obj::scalar(0));

        let x = Obj::ctor(0, [Obj::scalar(10)], 0);
        let y = Obj::ctor(0, [Obj::scalar(20)], 0);
        let z = Obj::ctor(0, [Obj::scalar(30)], 0);
        let w = Obj::ctor(0, [Obj::scalar(40)], 0);

        // Push: grow from empty -> in-place -> shared copy.
        let mut arr = Obj::<Array<Any>>::empty_with_capacity(0).erase();
        arr = call(&mut rt, "T.push", vec![er(), vo(arr), vo(x.clone())]);
        let arr_grown = call(&mut rt, "T.push", vec![er(), vo(arr), vo(y.clone())]);
        let shared = arr_grown.clone();
        let arr_shared = call(&mut rt, "T.push", vec![er(), vo(arr_grown), vo(z.clone())]);
        assert_ne!(arr_shared.borrow().addr(), shared.borrow().addr());
        assert_eq!(shared.borrow().array_size(), 2);
        assert_eq!(arr_shared.borrow().array_size(), 3);

        // uset: exclusive in-place + shared direct ARRAY_SET helper.
        let excl_addr = arr_shared.borrow().addr();
        let arr_excl = call(&mut rt, "T.uset", vec![er(), vo(arr_shared), vs(1), vo(w.clone()), er()]);
        assert_eq!(arr_excl.borrow().addr(), excl_addr);
        assert!(arr_excl.borrow().array_get(1).same(w.borrow()));

        // arr_excl is [x, w, z]; shared set at index 1 replaces w with y.
        let hold = arr_excl.clone();
        let y_rc_before = y.borrow().ref_count();
        let w_rc_before = w.borrow().ref_count();
        let z_rc_before = z.borrow().ref_count();
        let arr_sh_set = call(&mut rt, "T.uset", vec![er(), vo(arr_excl), vs(1), vo(y.clone()), er()]);
        assert_ne!(arr_sh_set.borrow().addr(), hold.borrow().addr());
        assert!(arr_sh_set.borrow().array_get(1).same(y.borrow()));
        assert!(hold.borrow().array_get(1).same(w.borrow()));
        assert_eq!(y.borrow().ref_count(), y_rc_before + 1);
        assert_eq!(w.borrow().ref_count(), w_rc_before);
        assert_eq!(z.borrow().ref_count(), z_rc_before + 1);

        // set (Nat index): shared in-bounds + exclusive in-bounds.
        let hold2 = arr_sh_set.clone();
        let arr_nat_set = call(&mut rt, "T.set", vec![er(), vo(arr_sh_set), vo(Obj::<Nat>::small(0).erase()), vo(z.clone()), er()]);
        assert_ne!(arr_nat_set.borrow().addr(), hold2.borrow().addr());
        assert!(arr_nat_set.borrow().array_get(0).same(z.borrow()));

        // set: out-of-bounds and big-Nat indices fall back to slot (`a_fset`) and return unchanged array.
        let big_idx = Obj::<Nat>::of_big(num_bigint::BigInt::from(1u128 << 64));
        let arr_oob = call(&mut rt, "T.set", vec![er(), vo(arr_nat_set), vo(big_idx.clone().erase()), vo(x.clone()), er()]);
        assert_eq!(arr_oob.borrow().array_size(), 3);
        let arr_oob2 = call(&mut rt, "T.set", vec![er(), vo(arr_oob), vo(Obj::<Nat>::small(99).erase()), vo(x.clone()), er()]);
        assert_eq!(arr_oob2.borrow().array_size(), 3);

        // set!: in-bounds succeeds via inline/ARRAY_SET, while out-of-bounds reaches `a_set`'s `eprintln` slow path.
        let arr_bang_ok = call(&mut rt, "T.setBang", vec![er(), vo(arr_oob2), vo(Obj::<Nat>::small(2).erase()), vo(x.clone())]);
        assert!(arr_bang_ok.borrow().array_get(2).same(x.borrow()));
        let f_bang = rt.fun_id_of(Obj::<Name>::of_str("T.setBang").borrow());
        let oob_err = rt.call_values(f_bang, vec![er(), vo(arr_bang_ok.clone()), vo(Obj::<Nat>::small(99).erase()), vo(x.clone())])
            .err().expect("Array.set! out-of-bounds must fall back to eprintln");
        assert!(oob_err.0.contains("IO.FS.Stream.ofHandle"), "unexpected trap: {}", oob_err.0);
        let big_err = rt.call_values(f_bang, vec![er(), vo(arr_bang_ok.clone()), vo(big_idx.erase()), vo(x.clone())])
            .err().expect("Array.set! big-Nat index must fall back to eprintln");
        assert!(big_err.0.contains("IO.FS.Stream.ofHandle"), "unexpected trap: {}", big_err.0);

        drop((shared, hold, hold2, arr_bang_ok));
        assert_eq!(x.borrow().ref_count(), 1);
        assert_eq!(y.borrow().ref_count(), 1);
        assert_eq!(z.borrow().ref_count(), 1);
        assert_eq!(w.borrow().ref_count(), 1);
        assert_eq!(rt.native_ran().len(), decls.len());

        // Exclusive in-place `push`, `uset`, `set`, and `set!` must clear the cooperative
        // visitation mark (`cs_sz & 1`) so a subsequent `mark_task_shared` visits new children.
        let mut tracked = Obj::<Array<Any>>::empty_with_capacity(4).erase();
        tracked = call(&mut rt, "T.push", vec![er(), vo(tracked), vo(x.clone())]);
        let tracked_addr = tracked.borrow().addr();

        let t_push = Obj::new_thunk_in(Obj::scalar(0), 7);
        let t_uset = Obj::new_thunk_in(Obj::scalar(0), 7);
        let t_set = Obj::new_thunk_in(Obj::scalar(0), 7);
        let t_bang = Obj::new_thunk_in(Obj::scalar(0), 7);
        for t in [&t_push, &t_uset, &t_set, &t_bang] {
            assert!(!t.borrow().is_task_shared_cell());
            assert_eq!(t.borrow().cell_context(), 7);
        }

        tracked.borrow().mark_task_shared();
        tracked = call(&mut rt, "T.push", vec![er(), vo(tracked), vo(t_push.clone())]);
        assert_eq!(tracked.borrow().addr(), tracked_addr);
        tracked.borrow().mark_task_shared();
        assert!(t_push.borrow().is_task_shared_cell(), "native Array.push must forget_children");
        assert_eq!(t_push.borrow().cell_context(), lean_rt::obj::ESCAPED_CONTEXT);

        tracked = call(&mut rt, "T.uset", vec![er(), vo(tracked), vs(0), vo(t_uset.clone()), er()]);
        assert_eq!(tracked.borrow().addr(), tracked_addr);
        tracked.borrow().mark_task_shared();
        assert!(t_uset.borrow().is_task_shared_cell(), "native Array.uset must forget_children");
        assert_eq!(t_uset.borrow().cell_context(), lean_rt::obj::ESCAPED_CONTEXT);

        tracked = call(&mut rt, "T.set", vec![er(), vo(tracked), vo(Obj::<Nat>::small(0).erase()), vo(t_set.clone()), er()]);
        assert_eq!(tracked.borrow().addr(), tracked_addr);
        tracked.borrow().mark_task_shared();
        assert!(t_set.borrow().is_task_shared_cell(), "native Array.set must forget_children");
        assert_eq!(t_set.borrow().cell_context(), lean_rt::obj::ESCAPED_CONTEXT);

        tracked = call(&mut rt, "T.setBang", vec![er(), vo(tracked), vo(Obj::<Nat>::small(0).erase()), vo(t_bang.clone())]);
        assert_eq!(tracked.borrow().addr(), tracked_addr);
        tracked.borrow().mark_task_shared();
        assert!(t_bang.borrow().is_task_shared_cell(), "native Array.set! must forget_children");
        assert_eq!(t_bang.borrow().cell_context(), lean_rt::obj::ESCAPED_CONTEXT);

        drop((tracked, t_push, t_uset, t_set, t_bang));
        let _ = std::fs::remove_dir_all(&dir);
    }
}

