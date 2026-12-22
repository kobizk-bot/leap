//! Native code compiled from IR ahead of time (`lean-native`), loaded next to the interpreter.
//!
//! A built library is a shared object holding the native code of modules, each described by a [`Desc`]. Native code
//! keeps the object model and calling conventions of `INTERFACE.md`: every value is a word, a function takes its
//! arguments as its IR declaration says. It reaches the runtime through a [`NativeCtx`] it is passed as its first
//! argument: the entry points of the runtime it needs out of line (calls of functions without native code, closure
//! application, allocation, release, external objects), and per module a table, made when the module's code first
//! runs:
//!
//! - for each callee (a slot), the native code to call (the callee's own, or the module's stub for slot `k`, which
//!   calls it through [`Rt::call`]), its function id, and a constant's cached value (or for a stub, whether it ran:
//!   the externs native code calls are those it reaches, `Rt::externs_reached`). A slot starts pointing at its stub,
//!   and is resolved on its first use from the callee name the code passes;
//! - the module's string and big-number literals, as persistent objects.
//!
//! A function gets native code only when it runs from its IR (not a primitive, not replaced by the host) and its
//! signature is the one compiled, and only from a module whose image is the one compiled. A trap in native code
//! (a failure of the runtime, never a Lean exception) sets `trapped`; native code returns at once after any call
//! that set it, and the interpreter's entry turns it back into the [`Trap`].
#![deny(unsafe_code)]
use crate::interp::{Host, Kind, Rt, Trap};
use crate::obj::*;
use std::hash::BuildHasher;

/// Output path of the startup working-set capture for a release helper build.
pub const BUNDLE_STARTUP_CAPTURE: &str = "LEAP_BUNDLE_STARTUP_CAPTURE";

mod abi;
pub use abi::*;

/// The most modules native code is loaded for in one process.
const MAX_MODULES: usize = 1 << 14;
/// Direct-mapped cache size for `image_ranges` lookups (power of two).
const RANGE_CACHE_BITS: u32 = 12;
const RANGE_CACHE_LEN: usize = 1 << RANGE_CACHE_BITS;
/// Direct-mapped cache size for `(decl_addr -> image native)` lookups (power of two).
const DECL_CACHE_BITS: u32 = 11;
const DECL_CACHE_LEN: usize = 1 << DECL_CACHE_BITS;

#[derive(Clone, Copy)]
struct DeclCacheEntry {
    decl_addr: usize,
    module: u32,
    /// 0 = empty, 1 = miss, 2 = hit (`has_params = false`), 3 = hit (`has_params = true`).
    state: u8,
    native: Option<NativeFn>,
}

impl DeclCacheEntry {
    const EMPTY: Self = Self { decl_addr: 0, module: 0, state: 0, native: None };
}


/// The hash of a module's IR image: its `.ir` and `.ir.sig`, or its `.olean` for a module outside the module system
/// (`path` without extension, as [`crate::images::Module::path`]).
pub fn image_hash(path: &std::path::Path) -> std::io::Result<[u8; 32]> {
    let mut h = blake3::Hasher::new();
    let parts: &[&str] = if path.with_extension("ir").exists() { &["ir", "ir.sig"] } else { &["olean"] };
    for ext in parts {
        h.update_reader(std::fs::File::open(path.with_extension(ext))?)?;
    }
    Ok(*h.finalize().as_bytes())
}

/// Image hashes by the identity of their files, kept in a file so that a process hashes only the images that changed.
pub struct HashCache {
    file: std::path::PathBuf,
    known: rustc_hash::FxHashMap<String, (String, [u8; 32])>,
    added: bool,
}

impl HashCache {
    pub fn open(file: std::path::PathBuf) -> HashCache {
        let mut known = rustc_hash::FxHashMap::default();
        for l in std::fs::read_to_string(&file).unwrap_or_default().lines() {
            let mut it = l.splitn(3, ' ');
            if let (Some(id), Some(h), Some(p)) = (it.next(), it.next(), it.next())
                && let Some(h) = unhex(h)
            {
                known.insert(p.to_string(), (id.to_string(), h));
            }
        }
        HashCache { file, known, added: false }
    }

    /// [`image_hash`] of the image at `path`.
    pub fn hash(&mut self, path: &std::path::Path) -> std::io::Result<[u8; 32]> {
        let parts: &[&str] = if path.with_extension("ir").exists() { &["ir", "ir.sig"] } else { &["olean"] };
        let mut id = String::new();
        for ext in parts {
            let m = std::fs::metadata(path.with_extension(ext))?;
            id += &hex(&crate::region::file_identity(&m));
        }
        let key = path.display().to_string();
        if let Some((known, h)) = self.known.get(&key)
            && *known == id
        {
            return Ok(*h);
        }
        let h = image_hash(path)?;
        self.known.insert(key, (id, h));
        self.added = true;
        Ok(h)
    }

    /// The hash of the content of the file at `path`, such as an executable's.
    pub fn file(&mut self, path: &std::path::Path) -> std::io::Result<[u8; 32]> {
        let id = hex(&crate::region::file_identity(&std::fs::metadata(path)?));
        let key = path.display().to_string();
        if let Some((known, h)) = self.known.get(&key)
            && *known == id
        {
            return Ok(*h);
        }
        let mut h = blake3::Hasher::new();
        h.update_reader(std::fs::File::open(path)?)?;
        let h = *h.finalize().as_bytes();
        self.known.insert(key, (id, h));
        self.added = true;
        Ok(h)
    }

    /// Write the hashes computed, replacing the file.
    pub fn save(&self) {
        if !self.added { return; }
        let mut out = String::new();
        for (p, (id, h)) in &self.known {
            out += &format!("{id} {} {p}\n", hex(h));
        }
        let tmp = self.file.with_extension(format!("tmp{}", std::process::id()));
        if std::fs::write(&tmp, out).is_ok() {
            let _ = std::fs::rename(&tmp, &self.file);
        }
    }
}

/// `b` in lowercase hexadecimal.
pub fn hex(b: &[u8]) -> String {
    const DIGITS: &[u8; 16] = b"0123456789abcdef";
    let mut s = Vec::with_capacity(2 * b.len());
    for &x in b {
        s.push(DIGITS[(x >> 4) as usize]);
        s.push(DIGITS[(x & 15) as usize]);
    }
    String::from_utf8(s).unwrap()
}

fn unhex(s: &str) -> Option<[u8; 32]> {
    let mut h = [0u8; 32];
    if s.len() != 64 { return None; }
    for (i, b) in h.iter_mut().enumerate() {
        *b = u8::from_str_radix(s.get(2 * i..2 * i + 2)?, 16).ok()?;
    }
    Some(h)
}

/// The process's dense module indices, by immutable library descriptor address.
static MODULES: std::sync::Mutex<rustc_hash::FxHashMap<usize, u64>> =
    std::sync::Mutex::new(rustc_hash::FxHashMap::with_hasher(rustc_hash::FxBuildHasher));

fn module_index(d: LoadedDesc) -> u64 {
    let mut modules = MODULES.lock().unwrap();
    // Reserve index 0 as the uninitialized sentinel (`State::tables[0]` is always null).
    let next = modules.len() + 1;
    *modules.entry(d.addr()).or_insert_with(|| {
        assert!(next < MAX_MODULES, "too many native modules");
        let index = next as u64;
        d.set_index(index);
        index
    })
}

/// A loaded module: its descriptor, where its IR image is mapped, its per-thread call/literal table
/// (allocated lazily when the module's native code first runs), and its library and position in the
/// library's index.
struct Module {
    desc: LoadedDesc,
    begin: usize,
    table: Option<Box<[u64]>>,
    library: usize,
    position: usize,
}

/// A mapped IR image range owned by one loaded native module, kept sorted by `begin` for O(log M)
/// lazy `FunDesc` lookup on first call/resolve.
#[derive(Clone, Copy)]
struct ImageRange {
    begin: usize,
    end: usize,
    module: usize,
}

/// A loaded native library and the slot count of each of its modules, by module position. Previously resolved slots
/// are read lazily from disk on the library's first module table init and merged back on [`Rt::save_resolved_slots`].
struct Library {
    path: std::path::PathBuf,
    /// Any descriptor identifies the mapped library to the dynamic loader.
    first: Option<LoadedDesc>,
    /// The number of slots of each of its modules, by position.
    nslots: Vec<usize>,
    resolved_slots: Option<Vec<Box<[u32]>>>,
    resolved_loaded: bool,
}

/// Where persisted resolved native slots are read from and written to.
#[derive(Clone, Debug, Default)]
pub struct SlotsCache {
    /// Trusted directories searched in order when reading persisted resolved slots.
    pub read_dirs: Vec<std::path::PathBuf>,
    /// Writable directory where newly resolved slots are persisted, or `None` to never write
    /// (e.g. an isolated run whose run cache is project-writable).
    pub write_dir: Option<std::path::PathBuf>,
}

/// Relocatable filename for the slots of library `lib` resolved under function directory `key`:
/// native libraries loaded by leap are content-addressed by their filename (`<key>.so`).
fn slots_filename(lib: &std::path::Path, key: &blake3::Hash) -> std::ffi::OsString {
    let mut name = lib.file_name().expect("a library file").to_os_string();
    name.push(format!(".slots-{}", hex(&key.as_bytes()[..16])));
    name
}

/// Read persisted resolved slots for `lib` from the first matching directory in `cache.read_dirs`.
fn read_resolved_for(
    cache: &SlotsCache,
    lib: &std::path::Path,
    key: &blake3::Hash,
    nslots: &[usize],
) -> Option<Vec<Box<[u32]>>> {
    let file = slots_filename(lib, key);
    for dir in &cache.read_dirs {
        if let Some(r) = read_resolved(&dir.join(&file), nslots) {
            return Some(r);
        }
    }
    None
}

/// Write merged resolved slots to `path` atomically, ignoring write failures and cleaning up any temp file.
fn write_resolved(path: &std::path::Path, resolved: &[Box<[u32]>]) {
    if let Some(parent) = path.parent()
        && std::fs::create_dir_all(parent).is_err()
    {
        return;
    }
    let payload = bincode::serialize(resolved).expect("encode resolved slots");
    let tmp = path.with_extension(format!("tmp{}", std::process::id()));
    let mut bytes = blake3::hash(&payload).as_bytes().to_vec();
    bytes.extend(payload);
    if std::fs::write(&tmp, bytes).is_ok() && std::fs::rename(&tmp, path).is_ok() {
        return;
    }
    let _ = std::fs::remove_file(&tmp);
}

/// The resolved slots kept at `path`, when they are intact and of a library with modules of `nslots` slots (none kept
/// for a module whose list is empty).
fn read_resolved(path: &std::path::Path, nslots: &[usize]) -> Option<Vec<Box<[u32]>>> {
    let bytes = std::fs::read(path).ok()?;
    let (checksum, payload) = bytes.split_at_checked(32)?;
    if checksum != blake3::hash(payload).as_bytes() { return None; }
    let resolved: Vec<Box<[u32]>> = bincode::deserialize(payload).ok()?;
    (resolved.len() == nslots.len() && resolved.iter().zip(nslots).all(|(r, &n)| r.is_empty() || r.len() == n)).then_some(resolved)
}

/// A runtime's native code: the context, the modules' tables and the trap native code raised.
pub struct State {
    pub ctx: std::rc::Rc<NativeCtx>,
    tables: std::rc::Rc<[std::cell::Cell<*mut u64>]>,
    /// The loaded libraries and modules, and module position by descriptor address.
    libraries: Vec<Library>,
    modules: Vec<Module>,
    by_desc: rustc_hash::FxHashMap<usize, usize>,
    /// Sorted non-overlapping IR image address ranges of loaded image modules, for lazy `FunDesc` lookup.
    image_ranges: Vec<ImageRange>,
    /// Direct-mapped cache of `partition_point(|r| r.end <= decl_addr)` indices in `image_ranges`
    /// (`u16::MAX` = empty), turning both repeated module hits and non-native module gap misses into O(1) lookups.
    range_cache: Box<[std::cell::Cell<u16>]>,
    /// Direct-mapped cache of `lookup_image_native_at(decl_addr)` outcomes (both hits — including 0-arity
    /// functions not cached in `entry_native` — and misses), cleared when new image ranges are loaded.
    decl_cache: Box<[std::cell::Cell<DeclCacheEntry>]>,
    /// The modules by the address of their initialized table, for the module of a slot.
    by_table: std::collections::BTreeMap<usize, usize>,
    /// Last-hit `(table_begin, table_end, module_idx)` for `slot_at`/`resolve_slot` (tables never move or shrink).
    last_table: std::cell::Cell<(usize, usize, usize)>,
    /// Distinct `(prim_name, rule)` pairs already validated for this runtime.
    checked_prims: rustc_hash::FxHashSet<(&'static [u8], &'static [u8])>,
    pub trap: Option<Trap>,
    /// The native code of a module compiled from its declarations whose function has no declaration yet, by function.
    pub(crate) pending_named: rustc_hash::FxHashMap<u32, (NativeFn, bool)>,
    /// Slots resolved during this process (`(desc_addr, slot_k, fn_id + 1)`), so `save_resolved_slots`
    /// and `learned_slots`/`absorb_slots` work cleanly even when a child lazily initializes tables after `fork`.
    newly_resolved: Vec<(usize, u32, u32)>,
    /// Inherited or newly loaded module descriptor addresses whose per-thread call/literal table was
    /// initialized in this process, so a zygote can share warm tables across future forked lanes even when
    /// every slot came from persisted `resolved_slots` without calling [`Rt::resolve_slot`].
    newly_initialized: Vec<usize>,
}

impl State {
    fn new<H: Host>() -> Box<State> {
        let tables: std::rc::Rc<[std::cell::Cell<*mut u64>]> =
            (0..MAX_MODULES).map(|_| std::cell::Cell::new(std::ptr::null_mut())).collect();
        let ctx = std::rc::Rc::new(NativeCtx {
            trapped: std::cell::Cell::new(0),
            rt: std::cell::Cell::new(std::ptr::null_mut()),
            tables: tables.as_ptr() as *mut *mut u64,
            call: n_call::<H>,
            apply: n_apply::<H>,
            constant: n_constant::<H>,
            pap: n_pap::<H>,
            alloc_ctor: n_alloc_ctor,
            free: n_free,
            free_cell: n_free_cell,
            ext_tag: n_ext_tag::<H>,
            ext_proj: n_ext_proj::<H>,
            ext_sproj: n_ext_sproj::<H>,
            trap: n_trap::<H>,
            first: n_first::<H>,
            name_node: n_name_node,
            name_cmp: n_name_cmp,
            app_data: n_app_data,
            heads: small_lists().0,
            beats: small_lists().1,
            expr_app: n_expr_app::<H>,
            live: n_live,
            name_eq: n_name_eq,
            pop_check: n_pop_check,
            cell_context: std::cell::Cell::new(&ESCAPED_CONTEXT),
            addr_uses: crate::obj::addr_uses_cell(),
            impure: crate::obj::impure_epoch_cell(),
            file_name_ptr: std::cell::Cell::new(0),
            file_name_observed: std::cell::Cell::new(0),
            init_table: n_init_table::<H>,
            array_set: n_array_set,
            array_push: n_array_push,
        });
        Box::new(State {
            ctx,
            tables,
            libraries: Vec::new(),
            modules: Vec::new(),
            by_desc: Default::default(),
            image_ranges: Vec::new(),
            range_cache: (0..RANGE_CACHE_LEN).map(|_| std::cell::Cell::new(u16::MAX)).collect(),
            decl_cache: (0..DECL_CACHE_LEN).map(|_| std::cell::Cell::new(DeclCacheEntry::EMPTY)).collect(),
            by_table: Default::default(),
            last_table: std::cell::Cell::new((0, 0, 0)),
            checked_prims: Default::default(),
            trap: None,
            pending_named: Default::default(),
            newly_resolved: Vec::new(),
            newly_initialized: Vec::new(),
        })
    }
}

/// A module's IR image as the runtime loaded it: the hash of its files ([`image_hash`]) and its mapped address range.
pub struct Image {
    pub hash: [u8; 32],
    pub begin: usize,
    pub size: usize,
}

/// Where a library's module comes from, as the host knows it: an IR image (its native code matched by the image's
/// hash and its declarations' offsets), or the declarations of a module the host built, which the library was
/// chosen for (its native code matched by function name).
pub enum ModuleSource {
    Image(Image),
    Declarations,
}

/// The process's resident bytes.
pub fn resident() -> usize {
    std::fs::read_to_string("/proc/self/statm").ok().and_then(|s| s.split(' ').nth(1)?.parse::<usize>().ok()).unwrap_or(0) * leap_sys::mmap::page_size()
}

/// The resident bytes of the mappings of the file `lib` (native code and data the run touched).
pub fn mapped_resident(lib: &std::path::Path) -> usize {
    let name = lib.canonicalize().unwrap_or(lib.to_path_buf()).display().to_string();
    let smaps = std::fs::read_to_string("/proc/self/smaps").unwrap_or_default();
    let mut ours = false;
    let mut kb = 0;
    for l in smaps.lines() {
        if let Some(first) = l.split_whitespace().next() && first.contains('-') && !first.ends_with(':') {
            ours = l.ends_with(&name);
        } else if ours && let Some(v) = l.strip_prefix("Rss:") {
            kb += v.trim().trim_end_matches(" kB").trim().parse::<usize>().unwrap_or(0);
        }
    }
    kb * 1024
}

/// What [`Rt::load_native`] did.
#[derive(Debug, Default)]
pub struct Loaded {
    pub modules: usize,
    /// Functions exposed by matched modules (indexed lazily for image-backed modules; installed eagerly for precompiled modules).
    pub functions: usize,
    /// Resident bytes the process gained mapping the library, before installing its code.
    pub resident_open: usize,
    /// Modules whose image is not the one compiled, or not loaded.
    pub stale: Vec<String>,
}

/// The table of a module of descriptor `d` mapped at `begin`, its slots starting at their stubs or at the callees an
/// earlier run under the same function directory resolved them to (`resolved`).
fn cached_big_int_lit(s: &str) -> u64 {
    static BIG_INTS: std::sync::OnceLock<std::sync::Mutex<rustc_hash::FxHashMap<Box<str>, u64>>> =
        std::sync::OnceLock::new();
    let cache = BIG_INTS.get_or_init(Default::default);
    if let Some(&raw) = cache.lock().unwrap().get(s) {
        return raw;
    }
    let raw = crate::obj::cached_big_int(s.parse().expect("a numeral")).addr() as u64;
    let mut guard = cache.lock().unwrap();
    *guard.entry(s.into()).or_insert(raw)
}

fn static_string_cache() -> &'static std::sync::Mutex<rustc_hash::FxHashMap<&'static str, u64>> {
    static STRS: std::sync::OnceLock<std::sync::Mutex<rustc_hash::FxHashMap<&'static str, u64>>> =
        std::sync::OnceLock::new();
    STRS.get_or_init(Default::default)
}

/// Pre-computed words for a resolved native call/literal slot: pre-fills arity, non-extern primitive
/// dispatch, already-computed persistent constant values, and non-prim stub flags so forked lanes avoid
/// CoW-dirtying shared zygote table pages on first use.
#[derive(Clone, Copy)]
struct ResolvedSlot {
    native: Option<NativeFn>,
    word1: u64,
    const_val: Option<u64>,
    mark_ran: bool,
}

impl ResolvedSlot {
    fn for_fun<H: Host>(rt: &mut Rt<H>, f: u32) -> Self {
        let native = rt.resolve_slot_native(f);
        let (arity, is_extern, is_prim, is_missing) = rt.fns.quick_slot_meta(f as usize);
        let mut word1 = f as u64 + 1;
        if arity > 0 {
            word1 |= (arity as u64) << 32;
        }
        if is_prim && !is_extern {
            word1 |= PRIM_BIT;
        }
        let const_val = if arity == 0 { rt.persistent_const_value(f) } else { None };
        let mark_ran = const_val.is_some() || (native.is_none() && !is_prim && !is_missing && arity > 0);
        Self { native, word1, const_val, mark_ran }
    }

    fn write(self, table: &mut [u64], i: usize, stub: Option<u64>) {
        if let Some(n) = self.native {
            table[i] = n.direct();
        } else if let Some(stub) = stub {
            table[i] = stub;
        }
        table[i + 1] = self.word1;
        if let Some(v) = self.const_val {
            table[i + 2] = v;
        }
        if self.mark_ran {
            table[i + 3] = 1;
        }
    }
}

fn make_table<H: Host>(
    rt: &mut Rt<H>,
    d: LoadedDesc,
    begin: usize,
    lib_idx: usize,
    position: usize,
    prefill: bool,
) -> Box<[u64]> {
    let ns = d.nslots();
    let lits = d.lits();
    let mut table = vec![0u64; SLOT_WORDS * ns + lits.len()].into_boxed_slice();
    let resolved_len = rt.native.as_ref().unwrap().libraries[lib_idx]
        .resolved_slots
        .as_ref()
        .map_or(0, |v| v[position].len());
    for k in 0..ns {
        let stub = d.slot_stub(k);
        table[SLOT_WORDS * k] = stub;
        if k >= resolved_len {
            continue;
        }
        // Borrow persisted resolved slots without mutating inherited buffers (preserves COW pages in forked lanes).
        let w = rt.native.as_ref().unwrap().libraries[lib_idx]
            .resolved_slots.as_ref().unwrap()[position][k];
        if w != 0 {
            if prefill {
                ResolvedSlot::for_fun(rt, w - 1).write(&mut table, SLOT_WORDS * k, Some(stub));
            } else {
                table[SLOT_WORDS * k] = rt.resolve_slot_native(w - 1).map_or(stub, NativeFn::direct);
                table[SLOT_WORDS * k + 1] = w as u64;
            }
        }
    }
    let mut str_guard = None;
    for (j, l) in lits.iter().enumerate() {
        table[SLOT_WORDS * ns + j] = if l.kind == 2 {
            (begin + l.len as usize) as u64
        } else {
            let s = std::str::from_utf8(l.bytes()).expect("UTF-8 literal");
            if l.kind == 0 {
                let guard = str_guard.get_or_insert_with(|| static_string_cache().lock().unwrap());
                *guard.entry(s).or_insert_with(|| cached_string(s).addr() as u64)
            } else {
                cached_big_int_lit(s)
            }
        };
    }
    table
}

impl<H: Host> Rt<H> {
    /// Drop the code pages faulted by startup initializers before forking workers. A worker
    /// maps back only the native code it actually runs.
    pub fn release_native_code_pages(&self) {
        if let Some(st) = &self.native {
            for lib in &st.libraries {
                if let Some(desc) = lib.first { desc.release_library_code(); }
            }
        }
    }

    /// Load the native code of the library at `lib` for the functions of modules whose IR image `source` gives as the
    /// one compiled. Library-wide inline-primitive assumptions are validated up front before admitting any module.
    /// Image-backed modules are indexed by their IR address range without touching `lean_funs` or `lean_lazy` pages;
    /// each module's call/literal table is initialized lazily on first use.
    pub fn load_native(&mut self, lib: &std::path::Path, source: &mut dyn FnMut(Ref<'_, crate::views::Name>) -> Option<ModuleSource>) -> Result<Loaded, String> {
        if self.native.is_none() {
            let st = State::new::<H>();
            st.ctx.file_name_ptr.set(self.file_name_ptr as u64);
            st.ctx.file_name_observed.set(self.file_name_observed as u64);
            self.native = Some(st);
        }
        let before = resident();
        let (modules, lib_prims) = Index::load(lib)?;
        let mut loaded = Loaded { resident_open: resident().saturating_sub(before), ..Loaded::default() };
        let mut found = Vec::new();
        for (i, &d) in modules.iter().enumerate() {
            let name = decode_name(d.name());
            match source(name) {
                Some(ModuleSource::Image(im)) if Some(&im.hash) == d.image_hash() => found.push((d, Some(im), i)),
                Some(ModuleSource::Declarations) => found.push((d, None, i)),
                _ => loaded.stale.push(crate::name::to_string(name)),
            }
        }
        if !found.is_empty() {
            let mut checked = std::mem::take(&mut self.native.as_mut().unwrap().checked_prims);
            let res = self.check_prims(lib_prims, &mut checked);
            self.native.as_mut().unwrap().checked_prims = checked;
            res?;
        }
        let library = self.native.as_ref().unwrap().libraries.len();
        let nslots: Vec<usize> = modules.iter().map(LoadedDesc::nslots).collect();
        self.native.as_mut().unwrap().libraries.push(Library {
            path: lib.to_path_buf(),
            first: modules.first().copied(),
            nslots,
            resolved_slots: None,
            // Capture the IR needed to resolve slots even when a previous run saved them
            // beside the library. Saving still merges the slots learned by this build.
            resolved_loaded: std::env::var_os(BUNDLE_STARTUP_CAPTURE).is_some(),
        });
        let mut new_ranges: Vec<(usize, usize)> = Vec::new();
        let mut decl_installed = 0usize;
        for (d, im, position) in found {
            if let Some(im) = im {
                let st = self.native.as_mut().unwrap();
                if !st.by_desc.contains_key(&d.addr()) {
                    let m_idx = st.modules.len();
                    st.by_desc.insert(d.addr(), m_idx);
                    st.modules.push(Module {
                        desc: d,
                        begin: im.begin,
                        table: None,
                        library,
                        position,
                    });
                    if im.size > 0 && d.nfuns() > 0 {
                        let end = im.begin.saturating_add(im.size);
                        st.image_ranges.push(ImageRange {
                            begin: im.begin,
                            end,
                            module: m_idx,
                        });
                        new_ranges.push((im.begin, end));
                    }
                }
                loaded.functions += d.nfuns();
                loaded.modules += 1;
            } else {
                // Precompiled module matched by function name: small, eager by name.
                for fd in d.funs() {
                    let n = fd.native();
                    let f = self.fun_id_encoded(fd.name().expect("a function's name"));
                    let fun = &self.fns[f as usize];
                    if fun.head.is_some() && matches!(fun.kind, Kind::Ir) && !fun.host {
                        self.set_native(f, n, fd.nparams > 0);
                        loaded.functions += 1;
                        decl_installed += 1;
                    } else if fun.head.is_some() && (fun.host || matches!(fun.kind, Kind::Expand(_))) {
                        self.set_fallback_native(f, n);
                    } else {
                        self.native.as_mut().unwrap().pending_named.insert(f, (n, fd.nparams > 0));
                    }
                }
                let st = self.native.as_mut().unwrap();
                if !st.by_desc.contains_key(&d.addr()) {
                    let m_idx = st.modules.len();
                    st.by_desc.insert(d.addr(), m_idx);
                    st.modules.push(Module {
                        desc: d,
                        begin: 0,
                        table: None,
                        library,
                        position,
                    });
                }
                loaded.modules += 1;
            }
        }
        if !new_ranges.is_empty() {
            let st = self.native.as_mut().unwrap();
            st.image_ranges.sort_unstable_by_key(|r| r.begin);
            for slot in st.range_cache.iter() {
                slot.set(u16::MAX);
            }
            for slot in st.decl_cache.iter() {
                slot.set(DeclCacheEntry::EMPTY);
            }
            new_ranges.sort_unstable_by_key(|&(begin, _)| begin);
            self.reset_ir_entries_in_ranges(&new_ranges);
        }
        // Slots resolved before point at stubs, which reach the new native code too; linking them skips the stub.
        if decl_installed > 0 {
            self.link_native();
        }
        Ok(loaded)
    }

    /// Look up the native function for an IR declaration address `decl_addr` in a loaded image module.
    #[inline]
    pub(crate) fn lookup_image_native_at(&self, decl_addr: usize) -> Option<(usize, NativeFn, bool)> {
        let st = self.native.as_ref()?;
        let ranges = &st.image_ranges;
        if ranges.is_empty() {
            return None;
        }
        let dslot = ((decl_addr as u64 >> 4).wrapping_mul(0x9e37_79b9_7f4a_7c15) >> (64 - DECL_CACHE_BITS)) as usize;
        let cached_decl = st.decl_cache[dslot].get();
        if cached_decl.state != 0 && cached_decl.decl_addr == decl_addr {
            return match cached_decl.state {
                1 => None,
                2 => Some((cached_decl.module as usize, cached_decl.native.unwrap(), false)),
                _ => Some((cached_decl.module as usize, cached_decl.native.unwrap(), true)),
            };
        }
        let slot = ((decl_addr as u64 >> 13).wrapping_mul(0x9e37_79b9_7f4a_7c15) >> (64 - RANGE_CACHE_BITS)) as usize;
        let cached = st.range_cache[slot].get() as usize;
        let r = if cached != u16::MAX as usize
            && cached < ranges.len()
            && decl_addr >= ranges[cached].begin
            && decl_addr < ranges[cached].end
        {
            &ranges[cached]
        } else if cached != u16::MAX as usize
            && cached <= ranges.len()
            && (cached == ranges.len() || decl_addr < ranges[cached].begin)
            && (cached == 0 || decl_addr >= ranges[cached - 1].end)
        {
            st.decl_cache[dslot].set(DeclCacheEntry { decl_addr, module: 0, state: 1, native: None });
            return None;
        } else {
            let i = ranges.partition_point(|r| r.end <= decl_addr);
            if i < u16::MAX as usize {
                st.range_cache[slot].set(i as u16);
            }
            let Some(r) = ranges.get(i) else {
                st.decl_cache[dslot].set(DeclCacheEntry { decl_addr, module: 0, state: 1, native: None });
                return None;
            };
            if decl_addr < r.begin {
                st.decl_cache[dslot].set(DeclCacheEntry { decl_addr, module: 0, state: 1, native: None });
                return None;
            }
            r
        };
        let Some(off) = u32::try_from(decl_addr - r.begin).ok() else {
            st.decl_cache[dslot].set(DeclCacheEntry { decl_addr, module: 0, state: 1, native: None });
            return None;
        };
        let funs = st.modules[r.module].desc.funs();
        let Ok(j) = funs.binary_search_by_key(&off, |fd| fd.decl) else {
            st.decl_cache[dslot].set(DeclCacheEntry { decl_addr, module: 0, state: 1, native: None });
            return None;
        };
        let fd = &funs[j];
        let native = fd.native();
        let has_params = fd.nparams > 0;
        if let Ok(module) = u32::try_from(r.module) {
            st.decl_cache[dslot].set(DeclCacheEntry {
                decl_addr,
                module,
                state: if has_params { 3 } else { 2 },
                native: Some(native),
            });
        }
        Some((r.module, native, has_params))
    }

    /// Lazily initialize the per-thread call/literal table for the module described by `desc_addr` on first use.
    pub(crate) fn ensure_table(&mut self, desc_addr: usize) -> *mut u64 {
        self.ensure_table_with(desc_addr, false)
    }

    /// Initialize the per-thread call/literal table for `desc_addr`. When `prefill` is true (zygote pre-warming
    /// and post-fork absorption), resolved slots are pre-populated with arity, primitive, constant, and stub-ran
    /// metadata so forked lanes share the table pages read-only via CoW.
    fn ensure_table_with(&mut self, desc_addr: usize, prefill: bool) -> *mut u64 {
        let m_idx = *self.native.as_ref().expect("native state").by_desc.get(&desc_addr)
            .expect("a loaded native module descriptor");
        if let Some(table) = self.native.as_mut().unwrap().modules[m_idx].table.as_mut() {
            let ptr = table.as_mut_ptr();
            let mi = module_index(self.native.as_ref().unwrap().modules[m_idx].desc);
            self.native.as_ref().unwrap().tables[mi as usize].set(ptr);
            return ptr;
        }
        let (d, begin, lib_idx, position) = {
            let m = &self.native.as_ref().unwrap().modules[m_idx];
            (m.desc, m.begin, m.library, m.position)
        };
        if !self.native.as_ref().unwrap().libraries[lib_idx].resolved_loaded {
            let key = self.directory_key;
            let slots_cache = &self.slots_cache;
            let st = self.native.as_mut().unwrap();
            let lib = &mut st.libraries[lib_idx];
            lib.resolved_loaded = true;
            lib.resolved_slots = key.as_ref().and_then(|k| read_resolved_for(slots_cache, &lib.path, k, &lib.nslots));
        }
        let mut table = make_table(self, d, begin, lib_idx, position, prefill);
        let ptr = table.as_mut_ptr();
        let mi = module_index(d);
        let st = self.native.as_mut().unwrap();
        st.tables[mi as usize].set(ptr);
        st.by_table.insert(ptr as usize, m_idx);
        st.modules[m_idx].table = Some(table);
        st.newly_initialized.push(desc_addr);
        ptr
    }

    /// Pre-initialize call/literal tables in the zygote for every loaded native module that has persisted
    /// resolved slots on disk (i.e. modules executed by prior builds), then drop the temporary `resolved_slots`
    /// buffers so forked lanes inherit the hot tables read-only via CoW instead of each allocating private copies.
    pub fn warm_native_tables(&mut self) -> usize {
        let Some(nlibs) = self.native.as_ref().map(|st| st.libraries.len()) else { return 0 };
        let key = self.directory_key;
        let mut warmed = 0usize;
        for lib_idx in 0..nlibs {
            let need_load = !self.native.as_ref().unwrap().libraries[lib_idx].resolved_loaded;
            if need_load {
                let slots_cache = &self.slots_cache;
                let st = self.native.as_mut().unwrap();
                let lib = &mut st.libraries[lib_idx];
                lib.resolved_loaded = true;
                lib.resolved_slots = key.as_ref().and_then(|k| read_resolved_for(slots_cache, &lib.path, k, &lib.nslots));
            }
            let to_warm: Vec<usize> = {
                let st = self.native.as_ref().unwrap();
                let Some(resolved) = st.libraries[lib_idx].resolved_slots.as_ref() else { continue };
                st.modules.iter()
                    .filter(|m| m.library == lib_idx && m.table.is_none() && resolved[m.position].iter().any(|&w| w != 0))
                    .map(|m| m.desc.addr())
                    .collect()
            };
            for desc_addr in to_warm {
                self.ensure_table_with(desc_addr, true);
                warmed += 1;
            }
            // Every module with nonzero persisted slots now has its table initialized; remaining modules
            // have empty persisted slot lists, so drop the transient deserialized buffer before fork.
            self.native.as_mut().unwrap().libraries[lib_idx].resolved_slots = None;
        }
        warmed
    }

    /// Resolve native code for a pure-IR function `f` from loaded image modules.
    pub(crate) fn resolve_image_native(&mut self, f: u32) -> Option<(NativeFn, bool)> {
        let decl_addr = self.fns.quick_decl_addr(f as usize)?;
        let (_, n, has_params) = self.lookup_image_native_at(decl_addr)?;
        Some((n, has_params))
    }

    /// Resolve fallback native code for a host-replaced or expanded function `f` on first `call_ir`.
    pub(crate) fn resolve_fallback_native(&mut self, f: u32) -> Option<NativeFn> {
        if let Some(&n) = self.fallback_native.get(&f) {
            return Some(n);
        }
        let decl_addr = self.fns.quick_decl_addr(f as usize)?;
        let (_, n, _) = self.lookup_image_native_at(decl_addr)?;
        self.set_fallback_native(f, n);
        Some(n)
    }

    /// Whether `f` (assumed `Kind::Ir` and `!host`) has native code in a loaded image module.
    #[inline]
    pub(crate) fn has_image_native(&self, f: u32) -> bool {
        let Some(decl_addr) = self.fns.quick_decl_addr(f as usize) else { return false };
        self.lookup_image_native_at(decl_addr).is_some()
    }

    /// Resolve native code for a call slot or closure entry targeting `f` (caching `Entry::Native` when parameterized).
    pub(crate) fn resolve_slot_native(&mut self, f: u32) -> Option<NativeFn> {
        if let Some(n) = self.entry_native(f) {
            return Some(n);
        }
        if let Some(n) = self.fns.quick_native(f as usize) {
            return Some(n);
        }
        let is_ir = match self.fns.quick_is_pure_ir(f as usize) {
            Some(b) => b,
            None => {
                let fun = &self.fns[f as usize];
                matches!(fun.kind, Kind::Ir) && !fun.host
            }
        };
        if !is_ir {
            return None;
        }
        let (n, has_params) = self.resolve_image_native(f)?;
        if has_params {
            self.cache_entry_native(f, n);
        }
        Some(n)
    }

    /// Install the native code of `f`, whose declaration was just added, if a precompiled module registered it by name.
    pub(crate) fn native_for_added(&mut self, f: u32, _d_addr: usize) {
        let Some(st) = self.native.as_mut() else { return };
        if st.pending_named.is_empty() {
            return;
        }
        let fun = &self.fns[f as usize];
        if fun.host || matches!(fun.kind, Kind::Expand(_)) {
            if let Some((n, _)) = st.pending_named.remove(&f) {
                self.set_fallback_native(f, n);
            }
            return;
        }
        if !matches!(fun.kind, Kind::Ir) {
            return;
        }
        if let Some((n, params)) = st.pending_named.remove(&f) {
            self.set_native(f, n, params);
        }
    }

    /// The functions with an IR declaration that the runtime does not run from it (primitives, host replacements,
    /// expansions of replaced functions), by name, sorted: native code calls them through its module's table.
    pub fn not_from_ir(&self) -> Vec<String> {
        let mut v: Vec<String> = self.fns.iter().filter(|f| f.head.is_some() && (f.host || !matches!(f.kind, Kind::Ir)))
            .map(|f| f.name().to_string()).collect();
        v.sort_unstable();
        v
    }

    /// Whether the runtime runs the function named `name` from its IR declaration (see [`Rt::not_from_ir`]).
    pub fn runs_from_ir(&mut self, name: Ref<'_, crate::views::Name>) -> bool {
        match self.find_name(name) {
            Some(f) => {
                let f = &self.fns[f as usize];
                if f.head.is_some() {
                    !f.host && matches!(f.kind, Kind::Ir)
                } else {
                    // Placeholder registered before its IR declaration is added (e.g. `fun_id_of`):
                    // matches the `None` branch once an `Fdecl` is installed.
                    !f.host && matches!(f.kind, Kind::Ir | Kind::Missing)
                }
            }
            // Not registered yet: as it would be once its declaration is added.
            None => {
                let (kind, host) = self.registered_kind(name);
                !host && !kind.is_prim()
            }
        }
    }

    /// The functions that ran from their IR in this run (the interpreter prepared their code), by name, with the address
    /// of their declaration and whether they have native code now (installed after they ran).
    pub fn ran_from_ir(&self) -> Vec<(String, usize, bool)> {
        self.fns.iter().enumerate()
            .filter(|(_, f)| f.code.is_some() && matches!(f.kind, Kind::Ir) && !f.host)
            .map(|(id, f)| (f.name().to_string(), f.head.as_ref().map_or(0, |h| h.source_addr()), f.native.is_some() || self.has_image_native(id as u32)))
            .collect()
    }


    /// Resolve `(table_begin, module_idx)` for `slot`, using the 1-entry last-table cache before `by_table`.
    #[inline]
    fn table_of_slot(st: &State, slot: usize) -> (usize, usize) {
        let (begin, end, m) = st.last_table.get();
        if slot >= begin && slot < end {
            return (begin, m);
        }
        let (&at, &m) = st.by_table.range(..=slot).next_back().expect("a slot of a module's table");
        let table = st.modules[m].table.as_ref().expect("initialized module table");
        st.last_table.set((at, at + 8 * table.len(), m));
        (at, m)
    }

    /// The module and slot word offset of the table word at `slot`.
    fn slot_at(&mut self, slot: usize) -> (&mut Module, usize) {
        let st = self.native.as_mut().expect("native state");
        let (at, m) = Self::table_of_slot(st, slot);
        let offset = slot - at;
        let table = st.modules[m].table.as_ref().expect("initialized module table");
        debug_assert!(offset % (8 * SLOT_WORDS) == 0 && offset < 8 * table.len());
        (&mut st.modules[m], offset / 8)
    }

    /// Resolve the slot at `slot` on its first use from its callee's `name`: the callee is registered if new, and the
    /// slot points at the callee's native code if it has any. The slot's function.
    pub(crate) fn resolve_slot(&mut self, slot: usize, name: SlotName) -> u32 {
        let f = match name {
            SlotName::Image(offset) => {
                let st = self.native.as_ref().expect("native state");
                let (_, m) = Self::table_of_slot(st, slot);
                let name = st.modules[m].image_object(offset).downcast::<crate::views::Name>().expect("a slot's callee name");
                match self.find_name(name) {
                    Some(f) => f,
                    None => {
                        let encoded = encode_name(name);
                        self.fun_id_of(decode_name(&encoded))
                    }
                }
            }
            SlotName::Named(lean_hash, encoded) => {
                let hash = rustc_hash::FxBuildHasher.hash_one(lean_hash);
                self.find_hashed(hash, |candidate| encoded_is(encoded, candidate))
                    .unwrap_or_else(|| self.fun_id_of(decode_name(encoded)))
            }
        };
        let native = self.resolve_slot_native(f);
        let (m, i) = self.slot_at(slot);
        let desc_addr = m.desc.addr();
        let slot_k = (i / SLOT_WORDS) as u32;
        let table = m.table.as_mut().expect("initialized module table");
        table[i + 1] = f as u64 + 1;
        if let Some(n) = native {
            table[i] = n.direct();
        }
        self.native.as_mut().expect("native state").newly_resolved.push((desc_addr, slot_k, f + 1));
        f
    }

    /// The function named `name` (borrowed, in memory that may be unmapped later), registered under a lasting copy of
    /// the name if it is new.
    pub(crate) fn fun_of_name_in_region(&mut self, name: Ref<'_, crate::views::Name>) -> u32 {
        match self.find_name(name) {
            Some(f) => f,
            None => self.fun_id_of(decode_name(&encode_name(name))),
        }
    }

    /// Look up a function by [`encode_name`]'s bytes without allocating a temporary `Name`.
    pub(crate) fn find_encoded(&self, bytes: &[u8]) -> Option<u32> {
        let lean_hash = encoded_name_hash(bytes);
        let hash = rustc_hash::FxBuildHasher.hash_one(lean_hash);
        self.find_hashed(hash, |candidate| encoded_is(bytes, candidate))
    }

    /// Look up or register a function by [`encode_name`]'s bytes without allocating counted objects.
    pub(crate) fn fun_id_encoded(&mut self, bytes: &[u8]) -> u32 {
        self.find_encoded(bytes).unwrap_or_else(|| self.fun_id_of(decode_name(bytes)))
    }

    /// Cache the constant value `v` of the slot at `slot`'s function.
    pub(crate) fn cache_constant(&mut self, slot: usize, v: u64) {
        let (m, i) = self.slot_at(slot);
        let table = m.table.as_mut().expect("initialized module table");
        table[i + 2] = v;
        table[i + 3] = 1;
    }

    /// Cache the callee's arity in bits 32..47 of `slot[1]` for inline `Pap`.
    pub(crate) fn cache_pap_arity(&mut self, slot: usize, arity: usize) {
        if arity > 0 && arity <= 0xffff {
            let (m, i) = self.slot_at(slot);
            let table = m.table.as_mut().expect("initialized module table");
            if ((table[i + 1] >> 32) & 0xffff) == 0 {
                table[i + 1] |= (arity as u64) << 32;
            }
        }
    }

    /// Mark the slot at `slot` as calling a primitive ([`PRIM_BIT`]).
    pub(crate) fn mark_prim_slot(&mut self, slot: usize) {
        let (m, i) = self.slot_at(slot);
        let table = m.table.as_mut().expect("initialized module table");
        table[i + 1] |= PRIM_BIT;
    }

    /// Validate library-wide inline primitive assumptions before admitting any native code.
    /// Only rules that resolve and pass verification are recorded in `checked`.
    fn check_prims(&self, prims: &'static [PrimDesc], checked: &mut rustc_hash::FxHashSet<(&'static [u8], &'static [u8])>) -> Result<(), String> {
        for p in prims {
            let (name, rule) = p.name_and_rule();
            if checked.contains(&(name, rule)) {
                continue;
            }
            let Some(f) = self.find_encoded(name) else { continue };
            // A host form: the function must be one the interpreter runs the same form for.
            if let Some(form) = rule.strip_prefix(b"H:") {
                if self.builtin(f).map(|b| format!("{b:?}")).as_deref().map(str::as_bytes) != Some(form) {
                    return Err(format!("native code runs {} as {}, which this runtime does not", self.name_of(f), String::from_utf8_lossy(form)));
                }
                checked.insert((name, rule));
                continue;
            }
            // How the primitive takes its arguments: its typed signature, or, for one not typed yet, its declaration's.
            use crate::typed::Pass;
            let passes: Vec<Pass> = match self.signature(f) {
                Some(sig) => sig.params.to_vec(),
                None => {
                    let Some(h) = &self.fns[f as usize].head else { continue };
                    h.params.iter().map(Pass::of).collect()
                }
            };
            let ok = if rule == b"B" {
                passes.iter().all(|p| *p != Pass::Owned)
            } else {
                rule.len() <= passes.len() && rule.iter().zip(&passes).all(|(r, p)| match r {
                    b'b' => *p != Pass::Owned,
                    b'o' => *p == Pass::Owned,
                    _ => true,
                })
            };
            if !ok {
                return Err(format!("native code runs {} inline, which here does not take its arguments as {}", self.name_of(f), String::from_utf8_lossy(rule)));
            }
            checked.insert((name, rule));
        }
        Ok(())
    }

    /// Number of loaded native modules whose per-thread call/literal table has been initialized.
    pub fn initialized_native_tables(&self) -> usize {
        self.native.as_ref().map_or(0, |st| st.modules.iter().filter(|m| m.table.is_some()).count())
    }

    /// The functions of a profiling build's library that ran, by name.
    pub fn native_ran(&self) -> Vec<String> {
        let Some(st) = self.native.as_ref() else { return Vec::new() };
        let mut out = Vec::new();
        for m in &st.modules {
            for (k, fd) in m.desc.funs().iter().enumerate() {
                if m.desc.ran(k) == Some(true) {
                    let name = m.image_object(fd.decl as usize).field(0).downcast::<crate::views::Name>().expect("a declaration's name");
                    out.push(crate::name::to_string(name));
                }
            }
        }
        out
    }

    /// Keep the slots this run resolved to imported functions for the next runs under the same function directory, with
    /// those kept before (see [`Library`]): for each library with a slot resolved anew, merged into what the file holds
    /// now (the build's other processes keep theirs too), written only when that gains a slot.
    pub fn save_resolved_slots(&self) {
        let (Some(st), Some(key), Some(write_dir)) =
            (self.native.as_ref(), self.directory_key.as_ref(), self.slots_cache.write_dir.as_deref())
        else { return };
        if st.newly_resolved.is_empty() { return; }
        let imported = self.fns.imported_len() as u64;
        // By library: each slot resolved anew, as its module's position, the slot and its function plus one.
        let mut anew: Vec<Vec<(usize, usize, u32)>> = vec![Vec::new(); st.libraries.len()];
        for &(desc_addr, k, w) in &st.newly_resolved {
            if w == 0 || (w as u64) > imported { continue; }
            let Some(&m_idx) = st.by_desc.get(&desc_addr) else { continue };
            let m = &st.modules[m_idx];
            let k = k as usize;
            let lib = &st.libraries[m.library];
            if k >= lib.nslots[m.position] { continue; }
            anew[m.library].push((m.position, k, w));
        }
        for (lib, anew) in st.libraries.iter().zip(anew) {
            if anew.is_empty() { continue; }
            let path = write_dir.join(slots_filename(&lib.path, key));
            let mut resolved = read_resolved_for(&self.slots_cache, &lib.path, key, &lib.nslots)
                .unwrap_or_else(|| vec![Box::default(); lib.nslots.len()]);
            let mut gained = false;
            for (position, k, w) in anew {
                let r = &mut resolved[position];
                if r.is_empty() { *r = vec![0; lib.nslots[position]].into_boxed_slice(); }
                if r[k] != w { r[k] = w; gained = true; }
            }
            if !gained { continue; }
            write_resolved(&path, &resolved);
        }
    }

    /// The slots resolved so far in this process, of [`Rt::learned_slots`]'s count.
    pub(crate) fn resolved_count(&self) -> usize {
        self.native.as_ref().map_or(0, |st| st.newly_resolved.len())
    }

    /// The tables initialized so far in this process, of [`Rt::learned_tables`]'s count.
    pub(crate) fn initialized_tables_count(&self) -> usize {
        self.native.as_ref().map_or(0, |st| st.newly_initialized.len())
    }

    /// Number of native modules loaded so far in this process, snapshotted at [`Rt::begin_learning`]
    /// so post-fork `dlopen`s never export uninherited descriptor addresses to the parent.
    pub(crate) fn loaded_modules_count(&self) -> usize {
        self.native.as_ref().map_or(0, |st| st.modules.len())
    }

    /// Descriptor addresses of native modules loaded before `fork` whose call/literal table this process
    /// initialized since [`Rt::begin_learning`], for [`Rt::absorb_tables`].
    pub fn learned_tables(&self) -> Vec<usize> {
        let (Some(st), Some(l)) = (self.native.as_ref(), self.learning.as_ref()) else { return Vec::new() };
        st.newly_initialized[l.tables_at_fork..]
            .iter()
            .copied()
            .filter(|desc_addr| st.by_desc.get(desc_addr).is_some_and(|&m_idx| m_idx < l.modules_at_fork))
            .collect()
    }

    /// Initialize in this process the call/literal tables that forked processes initialized ([`Rt::learned_tables`]),
    /// so subsequent forked processes inherit them read-only via CoW. Returns the number of newly initialized tables.
    pub fn absorb_tables(&mut self, tables: &[usize]) -> usize {
        if self.native.is_none() { return 0; }
        let mut added = 0usize;
        for &desc_addr in tables {
            let need = {
                let st = self.native.as_ref().unwrap();
                let Some(&m_idx) = st.by_desc.get(&desc_addr) else { continue };
                st.modules[m_idx].table.is_none()
            };
            if need {
                self.ensure_table_with(desc_addr, true);
                added += 1;
            }
        }
        added
    }

    /// The slots this process resolved to imported functions since [`Rt::begin_learning`] in modules already
    /// loaded before the fork, for the process it was forked from ([`Rt::absorb_slots`]): an imported function
    /// has the same id in both, and a library loaded before `fork` keeps each module's descriptor address even
    /// when its call table is initialized lazily after `fork`.
    pub fn learned_slots(&self) -> Vec<(usize, u32, u32)> {
        let (Some(st), Some(l)) = (self.native.as_ref(), self.learning.as_ref()) else { return Vec::new() };
        let imported = self.fns.imported_len() as u64;
        st.newly_resolved[l.slots_at_fork..]
            .iter()
            .copied()
            .filter(|&(desc_addr, _, w)| {
                w != 0
                    && (w as u64) <= imported
                    && st.by_desc.get(&desc_addr).is_some_and(|&m_idx| m_idx < l.modules_at_fork)
            })
            .collect()
    }

    /// Resolve in this process's tables the slots that processes forked from it resolved ([`Rt::learned_slots`]), so
    /// that the processes forked next inherit them, and keep them for [`Rt::save_resolved_slots`]. A slot outside the
    /// libraries this process loaded, or resolved here already, is left. Returns the slots resolved.
    pub fn absorb_slots(&mut self, slots: &[(usize, u32, u32)]) -> usize {
        if self.native.is_none() { return 0; }
        let imported = self.fns.imported_len() as u64;
        let mut resolved = 0;
        for &(desc_addr, k_u32, w) in slots {
            if w == 0 || (w as u64) > imported { continue; }
            let (m_idx, nslots, initialized) = {
                let st = self.native.as_ref().unwrap();
                let Some(&m_idx) = st.by_desc.get(&desc_addr) else { continue };
                let m = &st.modules[m_idx];
                (m_idx, st.libraries[m.library].nslots[m.position], m.table.is_some())
            };
            let k = k_u32 as usize;
            if k >= nslots { continue; }
            if !initialized {
                self.ensure_table_with(desc_addr, true);
            }
            let already = self.native.as_ref().unwrap().modules[m_idx]
                .table.as_ref().unwrap()[SLOT_WORDS * k + 1] != 0;
            if already { continue; }
            let entry = ResolvedSlot::for_fun(self, w - 1);
            let st = self.native.as_mut().unwrap();
            let table = st.modules[m_idx].table.as_mut().unwrap();
            entry.write(table, SLOT_WORDS * k, None);
            st.newly_resolved.push((desc_addr, k_u32, w));
            resolved += 1;
        }
        resolved
    }

    /// Invalidate all cached metadata in initialized native slots targeting `f` after its declaration
    /// was replaced ([`Rt::replace_ir_decl`]), resetting direct pointers, PAP arities, primitive flags,
    /// cached constants, and stub-ran flags without touching unrelated slots.
    pub(crate) fn relink_native_for(&mut self, f: u32) {
        let Some(nmods) = self.native.as_ref().map(|st| st.modules.len()) else { return };
        let target_w = f as u64 + 1;
        let mut hits: Vec<(usize, usize, u64)> = Vec::new();
        for m_idx in 0..nmods {
            let m = &self.native.as_ref().unwrap().modules[m_idx];
            let Some(table) = m.table.as_deref() else { continue };
            let nslots = m.desc.nslots();
            for k in 0..nslots {
                if (table[SLOT_WORDS * k + 1] & 0xffff_ffff) == target_w {
                    hits.push((m_idx, k, m.desc.slot_stub(k)));
                }
            }
        }
        if hits.is_empty() { return; }
        let native = self.resolve_slot_native(f);
        let st = self.native.as_mut().unwrap();
        for (m_idx, k, stub) in hits {
            let table = st.modules[m_idx].table.as_mut().unwrap();
            let i = SLOT_WORDS * k;
            table[i] = native.map_or(stub, NativeFn::direct);
            table[i + 1] = target_w;
            table[i + 2] = 0;
            table[i + 3] = 0;
        }
    }

    /// Point every resolved slot in initialized module tables at its callee's native code, or at the slot's stub.
    pub(crate) fn link_native(&mut self) {
        let Some(nmods) = self.native.as_ref().map(|st| st.modules.len()) else { return };
        for m_idx in 0..nmods {
            let (d, nslots) = {
                let m = &self.native.as_ref().unwrap().modules[m_idx];
                if m.table.is_none() {
                    continue;
                }
                (m.desc, m.desc.nslots())
            };
            for k in 0..nslots {
                let w = self.native.as_ref().unwrap().modules[m_idx]
                    .table.as_ref().unwrap()[SLOT_WORDS * k + 1] & 0xffff_ffff;
                if w == 0 { continue; }
                let target = self.resolve_slot_native(w as u32 - 1).map_or(d.slot_stub(k), NativeFn::direct);
                let cur = self.native.as_ref().unwrap().modules[m_idx]
                    .table.as_ref().unwrap()[SLOT_WORDS * k];
                if cur != target {
                    self.native.as_mut().unwrap().modules[m_idx]
                        .table.as_mut().unwrap()[SLOT_WORDS * k] = target;
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::name::{eq, hash, mk_num, mk_str};
    use crate::views::Name;

    #[test]
    fn encoded_lookup_matches_decoded_name() {
        let anonymous = Obj::<Name>::anonymous_impl();
        let mut name = Obj::<Name>::anonymous_impl();
        for i in 0..10 {
            name = mk_num(mk_str(name, "α.name"), i);
        }
        let other = mk_num(mk_str(Obj::<Name>::anonymous_impl(), "α.name"), 9);
        // One component, the number u64::MAX: its LEB128 bytes.
        let mut encoded_number = vec![1, 0];
        encoded_number.extend([0xff; 9]);
        encoded_number.push(1);
        for bytes in [encode_name(anonymous.borrow()), encode_name(name.borrow()), encode_name(other.borrow()), encoded_number] {
            let decoded = decode_name_obj(&bytes);
            assert!(eq(decode_name(&bytes), decoded.borrow()));
            let slot = encode_slot_name_of(decoded.borrow());
            assert_eq!(u64::from_le_bytes(slot[1..9].try_into().unwrap()), hash(decoded.borrow()));
            for candidate in [anonymous.borrow(), name.borrow(), other.borrow(), decoded.borrow()] {
                assert_eq!(encoded_is(&bytes, candidate), eq(decoded.borrow(), candidate));
            }
        }
    }

    #[test]
    fn runs_from_ir_agrees_across_unloaded_fun_id_placeholders() {
        use crate::interp::{Host, Own, R, Rt};

        struct DummyHost;
        impl Host for DummyHost {
            fn can_hold_local_handles(&self) -> bool { false }
            fn ext_tag(_: &mut Rt<Self>, _: Ref<'_>) -> R<usize> { unreachable!() }
            fn ext_proj<'a>(_: &mut Rt<Self>, _: Ref<'a>, _: usize) -> R<Ref<'a>> { unreachable!() }
            fn ext_sproj(_: &mut Rt<Self>, _: Ref<'_>, _: usize, _: usize) -> R<u64> { unreachable!() }
        }
        fn dummy_prim(_rt: &mut Rt<DummyHost>, _args: &[u64]) -> R<u64> {
            Ok(1)
        }

        let mut rt = Rt::new(DummyHost);
        let plain = mk_str(Obj::<Name>::anonymous_impl(), "Test.plain");
        let prim_name = mk_str(Obj::<Name>::anonymous_impl(), "Test.prim");
        let host_name = mk_str(Obj::<Name>::anonymous_impl(), "Test.host");
        rt.prim("Test.prim", dummy_prim, Own::Borrow);
        rt.over("Test.host", dummy_prim, Own::Borrow);

        // Before any `fun_id_of` placeholder is inserted (`find_name == None`).
        assert!(rt.runs_from_ir(plain.borrow()));
        assert!(!rt.runs_from_ir(prim_name.borrow()));
        assert!(!rt.runs_from_ir(host_name.borrow()));

        // After `fun_id_of` inserts `head = None` placeholders (`Kind::Missing` for `plain`).
        let plain_id = rt.fun_id_of(plain.borrow());
        let prim_id = rt.fun_id_of(prim_name.borrow());
        let host_id = rt.fun_id_of(host_name.borrow());
        assert!(rt.fns[plain_id as usize].head.is_none());
        assert!(matches!(rt.fns[plain_id as usize].kind, Kind::Missing));
        assert!(rt.runs_from_ir(plain.borrow()), "unloaded Kind::Missing placeholder must still run from IR");
        assert!(!rt.runs_from_ir(prim_name.borrow()));
        assert!(!rt.runs_from_ir(host_name.borrow()));

        // An unloaded `Kind::Alias` placeholder (e.g. an exported extern) must not run from IR.
        rt.export(plain_id, prim_id);
        assert!(matches!(rt.fns[plain_id as usize].kind, Kind::Alias(_)));
        assert!(!rt.runs_from_ir(plain.borrow()));
        assert!(!rt.runs_from_ir(host_name.borrow()));
        let _ = host_id;
    }

    #[test]
    fn resolved_slots_use_trusted_dirs_and_never_touch_readonly_dist() {
        use std::os::unix::fs::PermissionsExt;

        let root = std::env::temp_dir().join(format!("leap-native-slots-ro-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        let dist_native = root.join("dist/bin/native");
        let dist_slots = root.join("dist/programs/native-slots");
        let cache_slots = root.join("cache/native-slots");
        let untrusted_slots = root.join("run-cache/native-slots");
        std::fs::create_dir_all(&dist_native).unwrap();
        let lib = dist_native.join("0123456789abcdef.so");
        std::fs::write(&lib, b"fake-so").unwrap();
        let key = blake3::hash(b"dir-key");
        let nslots = [3usize, 2usize];

        // Pre-bundled sidecar lives in `programs/native-slots` (relocatable across install paths).
        let bundled = vec![vec![11u32, 0, 12].into_boxed_slice(), Box::default()];
        let bundled_path = dist_slots.join(slots_filename(&lib, &key));
        write_resolved(&bundled_path, &bundled);

        // Lock down the distribution directories read-only.
        std::fs::set_permissions(&lib, std::fs::Permissions::from_mode(0o444)).unwrap();
        std::fs::set_permissions(&bundled_path, std::fs::Permissions::from_mode(0o444)).unwrap();
        std::fs::set_permissions(&dist_native, std::fs::Permissions::from_mode(0o555)).unwrap();
        std::fs::set_permissions(&dist_slots, std::fs::Permissions::from_mode(0o555)).unwrap();

        let normal = SlotsCache {
            read_dirs: vec![cache_slots.clone(), dist_slots.clone()],
            write_dir: Some(cache_slots.clone()),
        };
        let from_bundled = read_resolved_for(&normal, &lib, &key, &nslots).expect("read bundled slots");
        assert_eq!(from_bundled, bundled);

        // Writing updated slots goes strictly into `cache_slots` and never touches `dist_native` or `dist_slots`.
        let merged = vec![vec![11u32, 13, 12].into_boxed_slice(), vec![21, 0].into_boxed_slice()];
        let cache_path = cache_slots.join(slots_filename(&lib, &key));
        write_resolved(&cache_path, &merged);
        assert!(cache_path.is_file(), "slots sidecar written to cache dir");
        assert_eq!(read_resolved_for(&normal, &lib, &key, &nslots).expect("read cached slots"), merged);

        // Isolated run: reads only trusted base + bundled dirs, ignores any untrusted run-cache file, writes nothing.
        let poisoned = vec![vec![999u32, 999, 999].into_boxed_slice(), vec![999, 999].into_boxed_slice()];
        write_resolved(&untrusted_slots.join(slots_filename(&lib, &key)), &poisoned);
        let isolated = SlotsCache {
            read_dirs: vec![dist_slots.clone()],
            write_dir: None,
        };
        assert_eq!(read_resolved_for(&isolated, &lib, &key, &nslots).expect("isolated read"), bundled);
        assert!(isolated.write_dir.is_none());

        // Only the original `.so` exists in `dist_native`.
        let dist_entries: Vec<_> = std::fs::read_dir(&dist_native).unwrap().map(|e| e.unwrap().file_name()).collect();
        assert_eq!(dist_entries.len(), 1);

        std::fs::set_permissions(&dist_native, std::fs::Permissions::from_mode(0o755)).unwrap();
        std::fs::set_permissions(&dist_slots, std::fs::Permissions::from_mode(0o755)).unwrap();
        std::fs::set_permissions(&lib, std::fs::Permissions::from_mode(0o644)).unwrap();
        std::fs::set_permissions(&bundled_path, std::fs::Permissions::from_mode(0o644)).unwrap();
        let _ = std::fs::remove_dir_all(&root);
    }
}
