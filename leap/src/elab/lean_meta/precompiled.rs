//! Native code for the build's modules that Lake precompiles (`precompileModules` on their library or package), as
//! stock compiles them to shared libraries and loads them into their importers. A module's library is compiled from its
//! IR declarations (`lean_native::module_code`) and kept by the module artifact, its local call routing and the toolchain's
//! library: the first process that imports the
//! module builds it, its compile charged to that process's work as stock's build pays it, and every importer loads it. A dependency's module that Lake precompiled (stock's shared library for it beside its olean) gets its native code
//! the same way in the processes that import it. No other module gets native code beyond the toolchain's library.
#![forbid(unsafe_code)]
use super::{MetaHost, NativeMode, cache_dir, native_mode};
use crate::core::Core;
use lean_rt::interp::Rt;
use lean_rt::native::ModuleSource;
use lean_rt::obj::{Any, Ref};
use lean_rt::view::Array;
use lean_rt::views::{IrDecl, IrDeclView, Name};
use rustc_hash::FxHashSet;
use std::cell::RefCell;

thread_local! {
    /// The build's modules that Lake precompiles, by name.
    static PRECOMPILED: RefCell<FxHashSet<String>> = RefCell::new(FxHashSet::default());
    /// The precompiled modules whose library this process has loaded.
    static LOADED: RefCell<FxHashSet<String>> = RefCell::new(FxHashSet::default());
    /// The shared library of each precompiled module's library's link inputs (`set_natives`), and those loaded.
    static NATIVES: RefCell<rustc_hash::FxHashMap<String, std::path::PathBuf>> = RefCell::new(Default::default());
    static NATIVES_LOADED: RefCell<FxHashSet<std::path::PathBuf>> = RefCell::new(FxHashSet::default());
    /// When set, limits eager startup `precompiled::install` to modules in the target's actual import closure
    /// so unrelated dependencies loaded only for shared `startup/` caches never run native constructors.
    static STARTUP_SCOPE: RefCell<Option<FxHashSet<String>>> = RefCell::new(None);
}

/// The shared library of the link inputs of each module's library (`moreLinkObjs`, `moreLinkLibs`, `extern_lib`s), which
/// its native code links as Lake links them into the library's shared library: loaded, its symbols global, before the
/// module's code.
pub fn set_natives(files: impl IntoIterator<Item = (String, std::path::PathBuf)>) {
    NATIVES.with(|n| *n.borrow_mut() = files.into_iter().collect());
}

/// Load the shared library of `module`'s library's link inputs, once per process, its symbols global so that the
/// module's code resolves its library's. Its own calls bind at their first call: the C code of a library calls back the
/// `@[export]` functions of the library's modules (lean-cvc5's `except_ok_u16`), which each module's exports library
/// defines, and the library loads with its first precompiled module, possibly before the module that declares one.
fn load_natives(module: &str) {
    let Some(file) = NATIVES.with(|n| n.borrow().get(module).cloned()) else { return };
    if !NATIVES_LOADED.with(|l| l.borrow_mut().insert(file.clone())) { return; }
    if let Err(error) = lean_rt::capi::load_global_lazy(&file) {
        panic!("loading the link inputs of {module}'s library ({}): {error}", file.display());
    }
    if std::env::var_os("LEAP_NATIVE_REPORT").is_some() {
        eprintln!("[native] {module}'s library's link inputs: {} loaded", file.display());
    }
}

/// The build's modules that Lake precompiles.
pub fn set_precompiled(modules: impl IntoIterator<Item = String>) {
    PRECOMPILED.with(|p| *p.borrow_mut() = modules.into_iter().collect());
}

/// Whether Lake precompiles build module `module`.
pub(crate) fn is_precompiled(module: &str) -> bool {
    PRECOMPILED.with(|p| p.borrow().contains(module))
}

/// Limit eager startup precompiled installation to `scope` (`None` permits all loaded modules).
pub fn set_startup_scope(scope: Option<FxHashSet<String>>) {
    STARTUP_SCOPE.with(|s| *s.borrow_mut() = scope);
}

/// Whether `module` is permitted for eager startup native installation.
pub(super) fn in_startup_scope(module: &str) -> bool {
    STARTUP_SCOPE.with(|s| s.borrow().as_ref().is_none_or(|allowed| allowed.contains(module)))
}

/// Give the runtime the native code of build module `module`, of IR declarations `decls` (an array, borrowed), when
/// Lake precompiles it.
pub(super) fn load<C: Core>(rt: &mut Rt<MetaHost<C>>, module: &str, name: Ref<'_, Name>, decls: Ref<'_, Array<Any>>, exports: &[(Ref<'_, Name>, String)], content: [u8; 32]) {
    if PRECOMPILED.with(|p| p.borrow().contains(module)) { install(rt, module, name, decls, exports, content); }
}

/// The `@[export]` declarations of a module's IR entries `entries` (`Lean.exportAttr`'s, borrowed), with their symbols.
pub(super) fn exports<'a>(entries: Option<Ref<'a>>) -> Vec<(Ref<'a, Name>, String)> {
    let Some(es) = entries else { return Vec::new() };
    (0..es.array_size()).map(|k| {
        let p = es.array_get(k);
        let decl = p.field(0).downcast::<Name>().expect("export declaration name");
        let sym = p.field(1).downcast::<Name>().expect("export symbol name");
        (decl, lean_rt::name::to_string(sym))
    }).collect()
}

/// Per-directory cache of `.so` filenames for [`stock_precompiled`] so startup scans each directory at most once
/// instead of calling `read_dir` for every imported module.
#[derive(Default)]
pub(super) struct StockPrecompiledCache {
    so_files: rustc_hash::FxHashMap<std::path::PathBuf, Vec<String>>,
}

impl StockPrecompiledCache {
    pub(super) fn contains(&mut self, olean: &std::path::Path, module: &str) -> bool {
        // Leap `.oleap` artifacts live in content-addressed stores (`artifacts/<hex>.oleap`),
        // never alongside stock Lake `PACKAGE_MODULE.so` shared libraries.
        if olean.extension() == Some(std::ffi::OsStr::new("oleap")) {
            return false;
        }
        let Some(dir) = (0..module.split('.').count()).try_fold(olean, |p, _| p.parent()) else { return false };
        let files = match self.so_files.get(dir) {
            Some(files) => files,
            None => {
                let list: Vec<String> = std::fs::read_dir(dir)
                    .map(|entries| {
                        entries
                            .flatten()
                            .filter_map(|e| {
                                let name = e.file_name().into_string().ok()?;
                                name.ends_with(".so").then_some(name)
                            })
                            .collect()
                    })
                    .unwrap_or_default();
                self.so_files.entry(dir.to_path_buf()).or_insert(list)
            }
        };
        if files.is_empty() {
            return false;
        }
        let suffix = format!("_{}.so", module.replace('.', "_"));
        files.iter().any(|n| n.ends_with(&suffix))
    }
}

/// Whether Lake precompiled the module `module` whose olean is at `olean` (with or without its extension): stock's
/// shared library for it, `PACKAGE_MODULE.so` with the name's components joined by `_`, lies in the library directory.
#[cfg(test)]
pub(super) fn stock_precompiled(olean: &std::path::Path, module: &str) -> bool {
    let Some(dir) = (0..module.split('.').count()).try_fold(olean, |p, _| p.parent()) else { return false };
    let suffix = format!("_{}.so", module.replace('.', "_"));
    std::fs::read_dir(dir).is_ok_and(|entries| entries.flatten().any(|e| e.file_name().to_str().is_some_and(|n| n.ends_with(&suffix))))
}

/// Build library `lib` with `build` unless a process has: under an exclusive lock on its lock file, so that the lanes
/// that import a module at once build its library once, the others waiting for it, not each its own copy.
fn build_once(lib: &std::path::Path, build: impl FnOnce()) {
    if lean_native::used(lib) { return; }
    let dir = lib.parent().expect("the precompiled libraries' directory");
    crate::build::output::prepare_native_folders(dir.parent().expect("the native cache"), lib);
    let path = lib.with_extension("lock");
    let lock = std::fs::File::options().create(true).append(true).open(&path).unwrap_or_else(|e| crate::build::output::cache_folder_error(dir, e));
    lock.lock().unwrap_or_else(|e| panic!("lock {}: {e}", path.display()));
    if !lean_native::used(lib) {
        build();
        // The library is there for whoever comes next: the lock is not taken again for it.
        let _ = std::fs::remove_file(&path);
    }
}

/// Give the runtime the native code of module `module`, of IR declarations `decls` (an array, borrowed) in entries of
/// content hash `content`: once per process, building its library first when no process has.
pub(super) fn install<C: Core>(rt: &mut Rt<MetaHost<C>>, module: &str, name: Ref<'_, Name>, decls: Ref<'_, Array<Any>>, exports: &[(Ref<'_, Name>, String)], content: [u8; 32]) {
    let Some(toolchain) = rt.host.native_lib.clone() else { return };
    if native_mode() == NativeMode::Off || LOADED.with(|l| l.borrow().contains(module)) { return; }
    LOADED.with(|l| l.borrow_mut().insert(module.to_string()));
    // Only local function bodies can have direct callers in this library. A build lane can
    // see them before their IR heads are installed, so consult the registered replacements
    // even for names missing from the runtime's function directory.
    let decls: Vec<_> = decls.iter().map(|d| d.downcast::<IrDecl>().expect("an IR declaration")).collect();
    // Module code can call the host fold projection just like the toolchain library.
    let mut indirect = FxHashSet::from_iter([lean_rt::ir::FOLD_RESULT.to_owned()]);
    let mut key = blake3::Hasher::new_derive_key("leap precompiled module v1");
    key.update(toolchain.file_name().expect("the toolchain library's file").as_encoded_bytes());
    key.update(module.as_bytes());
    key.update(&content);
    for decl in &decls {
        if let IrDeclView::Fdecl(f) = decl.view()
            && !rt.runs_from_ir(f.f())
        {
            let name = lean_rt::name::to_string(f.f());
            key.update(&(name.len() as u64).to_le_bytes());
            key.update(name.as_bytes());
            indirect.insert(name);
        }
    }
    // A run that caches in its workspace loads the home cache's libraries alone and builds none: one in its own cache
    // the project could have put there. A module without one runs from its IR.
    let base = super::cache_base_dir();
    let dir = base.clone().unwrap_or_else(cache_dir).join("native");
    let lib = dir.join("precompiled").join(format!("{}.so", lean_rt::native::hex(&key.finalize().as_bytes()[..16])));
    if base.is_some() && !lean_native::used(&lib) { return; }
    if base.is_none() { build_once(&lib, || {
        // The compile's own instructions are this thread's; its tools' (opt, llc, the linker) are charged with them.
        let own = crate::instr::raw();
        let ((), tools) = crate::instr::charged_tools(|| {
            let code = lean_native::module_code(name, &decls, indirect);
            lean_native::build_module(&code, &dir, &lib).unwrap_or_else(|e| panic!("native code for {module}: {e}"));
        });
        if std::env::var_os("LEAP_NATIVE_REPORT").is_some() {
            eprintln!("[native] {module} (precompiled): compiled in {:.3} G instructions here and {:.3} G in its tools",
                (crate::instr::raw() - own) as f64 / 1e9, tools as f64 / 1e9);
        }
    }); }
    if !exports.is_empty() {
        let code = lean_native::export_code(&decls, exports).unwrap_or_else(|e| panic!("{module}'s @[export] declarations: {e}"));
        let lib = dir.join("precompiled").join(format!("{}.exports.so", code.key));
        if base.is_some() && !lean_native::used(&lib) { return; }
        if base.is_none() { build_once(&lib, || {
            crate::instr::charged_tools(|| lean_native::build_exports(&code, &dir, &lib))
                .0.unwrap_or_else(|e| panic!("{module}'s @[export] declarations: {e}"));
        }); }
        lean_rt::capi::load_exports(&lib).unwrap_or_else(|e| panic!("{module}'s @[export] declarations: {e}"));
    }
    load_natives(module);
    let loaded = rt.load_native(&lib, &mut |n| (n.to_string() == module).then_some(ModuleSource::Declarations))
        .unwrap_or_else(|e| panic!("native code for {module}: {e}"));
    if std::env::var_os("LEAP_NATIVE_REPORT").is_some() {
        eprintln!("[native] {module} (precompiled): {} functions installed at load", loaded.functions);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn stock_precompiled_cache_matches_direct_scan() {
        let root = std::env::temp_dir().join(format!("leap-stock-precompiled-cache-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        let sub = root.join("Foo");
        std::fs::create_dir_all(&sub).unwrap();
        let olean_hit = sub.join("Bar.olean");
        let olean_miss = sub.join("Baz.olean");
        std::fs::write(&olean_hit, b"").unwrap();
        std::fs::write(&olean_miss, b"").unwrap();
        std::fs::write(root.join("pkg_Foo_Bar.so"), b"").unwrap();
        std::fs::write(root.join("unrelated.txt"), b"").unwrap();

        let mut cache = StockPrecompiledCache::default();
        assert_eq!(cache.contains(&olean_hit, "Foo.Bar"), stock_precompiled(&olean_hit, "Foo.Bar"));
        assert!(cache.contains(&olean_hit, "Foo.Bar"));
        assert_eq!(cache.contains(&olean_miss, "Foo.Baz"), stock_precompiled(&olean_miss, "Foo.Baz"));
        assert!(!cache.contains(&olean_miss, "Foo.Baz"));
        assert_eq!(cache.so_files.len(), 1);
        assert_eq!(cache.so_files[&root], vec!["pkg_Foo_Bar.so"]);

        // `.oleap` artifacts must short-circuit without walking parent directories or caching `read_dir` results.
        let mut oleap_cache = StockPrecompiledCache::default();
        let artifacts = root.join("artifacts");
        std::fs::create_dir_all(&artifacts).unwrap();
        let oleap = artifacts.join("0123456789abcdef.oleap");
        std::fs::write(&oleap, b"").unwrap();
        assert!(!oleap_cache.contains(&oleap, "Foo.Bar"));
        assert!(oleap_cache.so_files.is_empty());
        let _ = std::fs::remove_dir_all(&root);
    }

    #[test]
    fn startup_scope_excludes_unrelated_precompiled_dependencies() {
        set_startup_scope(None);
        assert!(in_startup_scope("DepA"));
        assert!(in_startup_scope("DepB"));

        let scope: FxHashSet<String> = ["DepB".to_string()].into_iter().collect();
        set_startup_scope(Some(scope));
        assert!(!in_startup_scope("DepA"));
        assert!(in_startup_scope("DepB"));

        set_startup_scope(None);
    }
}
