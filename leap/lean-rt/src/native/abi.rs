//! The generated native code's data layout and calling convention, and the runtime's side of it: the native tier's
//! unsafe code. A library is leap's own output (`lean-native`), trusted as the interpreter trusts the IR it runs: its
//! descriptors hold what [`Desc`] says, its code keeps the calling convention, and its names are [`encode_name`]'s.
#![allow(unsafe_code)]

use super::Module;
use crate::interp::{Host, Rt, Trap};
use crate::name::Comp;
use crate::obj::*;
use crate::views::Name;

/// The bit in a slot's function word (fid + 1) that identifies a runtime or host primitive.
/// Native code calls that primitive through `call` at the call site, without the slot's stub.
pub const PRIM_BIT: u64 = 1 << 63;

/// Whether this runtime checks reference counts (`rc-check`): native code for it is compiled checked as well
/// (`lean-native`), its libraries kept apart from the others by the compiler's hash.
pub const CHECKED: bool = cfg!(feature = "rc-check");

/// Whether this runtime checks its free lists (`heap-check`): native code for it checks each cell it takes from one
/// (`NativeCtx::pop_check`), its libraries kept apart from the others by the compiler's hash.
pub const HEAP_CHECK: bool = cfg!(feature = "heap-check");

/// The version of the descriptor layout and of the native calling convention; a library of another is refused.
pub const VERSION: u64 = 25;

/// The symbol of a library's index of module descriptors.
pub const INDEX_SYMBOL: &str = "leap_native_index";

/// The words of a slot in a module's table: the code a call runs (the callee's native code, or the slot's stub), the
/// callee's function id plus one (0 while unresolved; [`PRIM_BIT`] set for a primitive), a cached constant and whether
/// it is cached or, for a call, whether its stub ran.
pub const SLOT_WORDS: usize = 4;

/// An external object's header `other` byte when it carries what the host knows of it as a constructor value
/// (`crate::obj::alloc_external_fields`): its tag plus one at byte `layout::EXTERNAL_TAG` and up to `EXTERNAL_FIELD_COUNT`
/// of its fields from byte `layout::EXTERNAL_FIELDS`, each borrowed from the host, 0 where it knows none. Native code
/// reads them without calling the host.
pub const EXTERNAL_FIELDS: u8 = 2;
pub const EXTERNAL_FIELD_COUNT: usize = 4;

/// What native code is passed: the field offsets are part of the calling convention (`lean-native` emits them).
/// Fields mutated while native code runs (`trapped`, `rt`, `cell_context`, `file_name_ptr`, `file_name_observed`)
/// use `Cell` (`#[repr(transparent)]`, identical layout) so callbacks re-entering `Rt<H>` never invalidate the
/// `NativeCtx` pointer under Stacked Borrows.
#[repr(C)]
pub struct NativeCtx {
    /// Nonzero after a trap, until the interpreter's entry takes it.
    pub trapped: std::cell::Cell<u64>,
    /// The `Rt<H>` running.
    pub rt: std::cell::Cell<*mut ()>,
    /// By module index, the module's table.
    pub tables: *mut *mut u64,
    /// `call(ctx, fid, args, n)`: [`crate::interp::Rt::call`].
    pub call: unsafe extern "C" fn(*mut NativeCtx, u64, *const u64, u64) -> u64,
    /// `apply(ctx, closure, args, n)`: [`crate::interp::Rt::apply`], the closure and arguments owned.
    pub apply: unsafe extern "C" fn(*mut NativeCtx, Obj, *const Obj, u64) -> u64,
    /// `constant(ctx, slot, name)`: the value of the nullary function of the slot (whose callee is `name`), cached there
    /// once it is the declaration's constant value.
    pub constant: unsafe extern "C" fn(*mut NativeCtx, *mut u64, *const u8) -> u64,
    /// `pap(ctx, slot, name, args, n)`: a closure of the slot's function with the `n` owned arguments.
    pub pap: unsafe extern "C" fn(*mut NativeCtx, *mut u64, *const u8, *const Obj, u64) -> u64,
    /// `alloc_ctor(tag, objects, scalar bytes)`: a new constructor object, owned.
    pub alloc_ctor: unsafe extern "C" fn(u64, u64, u64) -> Obj,
    /// `free(o)`: releases the owned `o` (native code calls it when the count is 1, checked code for every `dec`).
    pub free: extern "C" fn(Obj),
    /// `del`: the cell alone, whose fields native code took over, so no value.
    pub free_cell: unsafe extern "C" fn(u64),
    /// `ext_tag(ctx, o)`, `ext_proj(ctx, o, i)`, `ext_sproj(ctx, o, n, off)`: the host's meaning of the borrowed external
    /// object `o`; `ext_proj`'s result is borrowed from `o`.
    pub ext_tag: unsafe extern "C" fn(*mut NativeCtx, Ref<'_>) -> u64,
    pub ext_proj: unsafe extern "C" fn(*mut NativeCtx, Ref<'_>, u64) -> u64,
    pub ext_sproj: unsafe extern "C" fn(*mut NativeCtx, Ref<'_>, u64, u64) -> u64,
    /// `trap(ctx, message, length)`.
    pub trap: unsafe extern "C" fn(*mut NativeCtx, *const u8, u64),
    /// `first(ctx, slot, name)`: the stub of a slot runs for the first time: resolve the slot, record its callee among
    /// the externs reached, and give its function id.
    pub first: unsafe extern "C" fn(*mut NativeCtx, *mut u64, *const u8) -> u64,
    /// The runtime's name and expression helpers of the host forms (`Bi::for_host`): `name_node(parent, component,
    /// kind)`, `name_cmp(a, b)` (`Name.quickCmp` as 0, 1, 2), `app_data(f, a)` (`Expr.mkAppData`).
    pub name_node: extern "C" fn(Obj, Obj, u64) -> Obj,
    pub name_cmp: extern "C" fn(Ref<'_, Name>, Ref<'_, Name>) -> u64,
    pub app_data: extern "C" fn(u64, u64) -> u64,
    /// The runtime thread's small-object free lists and heartbeat count (`obj::small_lists`), which native code pops
    /// and counts as `alloc_ctor` does, calling it when a list is empty.
    pub heads: *mut *mut u8,
    pub beats: *mut u64,
    /// `expr_app(ctx, f, a)`: `Expr.app._override` on owned arguments ([`crate::interp::Rt::expr_app`]), for those of the host.
    pub expr_app: unsafe extern "C" fn(*mut NativeCtx, Obj, Obj) -> u64,
    /// `live(o)`: the runtime's `check_live`, which [`CHECKED`] code calls before it changes an object's count or
    /// reads or writes the object.
    pub live: extern "C" fn(Ref<'_>),
    /// `name_eq(a, b)`: `Name.beq` of two names of the same cached hash, which the code of the form compares inline
    /// otherwise.
    pub name_eq: extern "C" fn(Ref<'_, Name>, Ref<'_, Name>) -> u64,
    /// `pop_check(cell, class)`: under [`HEAP_CHECK`], that the cell of `8 * class` bytes native code takes from its
    /// free list holds what freeing it left (`obj::heap_check`).
    pub pop_check: unsafe extern "C" fn(u64, u64),
    /// The host's current cell context (`Host::cell_context`), set for each entry into native code: a cell of that
    /// context takes a value as it is (`ST.Prim.Ref.put`'s inline form), any other converts it.
    pub cell_context: std::cell::Cell<*const usize>,
    /// The runtime thread's count of objects whose address Lean code took (`obj::addr_uses`), which native code's
    /// inline `ptrAddrUnsafe` increments.
    pub addr_uses: *mut u64,
    /// The runtime thread's `impure_epoch` counter (`obj::impure_epoch`), which native code increments when
    /// allocating an `ST.Ref` inline.
    pub impure: *mut u64,
    /// Address of the active module's tracked `fileName` string object (0 when inactive), and a nonzero flag native
    /// inline string operations set when they inspect it.
    pub file_name_ptr: std::cell::Cell<u64>,
    pub file_name_observed: std::cell::Cell<u64>,
    /// `init_table(ctx, desc)`: initialize the module's per-thread table on first use and return its pointer.
    pub init_table: unsafe extern "C" fn(*mut NativeCtx, *const Desc) -> *mut u64,
    /// `array_set(arr, i, v)`: `Array.set`/`Array.uset` on a shared in-bounds array, bypassing `call_slot`/`n_call`.
    pub array_set: extern "C" fn(Obj<crate::view::Array<Any>>, u64, Obj) -> Obj<crate::view::Array<Any>>,
    /// `array_push(arr, v)`: `Array.push` when shared or at capacity, bypassing `call_slot`/`n_call`.
    pub array_push: extern "C" fn(Obj<crate::view::Array<Any>>, Obj) -> Obj<crate::view::Array<Any>>,
}

/// A function's native code: the entry native code calls (`tailcc`, the context then the arguments as words) and the
/// adapter of its arity the interpreter calls it through (the context, that entry and a pointer to the argument words).
#[derive(Clone, Copy)]
pub struct NativeFn {
    direct: *const (),
    adapter: Adapter,
}

impl NativeFn {
    /// The entry native code calls, as a table's word.
    pub(crate) fn direct(self) -> u64 {
        self.direct as u64
    }
}

pub type Adapter = unsafe extern "C" fn(*mut NativeCtx, *const (), *const u64) -> u64;

/// A library's index of module descriptors and deduplicated inline-primitive rules,
/// using self-relative offsets so loading relocates nothing.
#[repr(C)]
pub struct Index {
    pub version: u64,
    pub n: u64,
    /// Self-relative offset to `[i64; n]`, where each element is a self-relative offset to a [`Desc`].
    pub modules: i64,
    /// Deduplicated inline-primitive assumptions across the library, checked once at load.
    pub nprims: u64,
    /// Self-relative offset to `[PrimDesc; nprims]`.
    pub prims: i64,
}

/// A module's native code. Every field and array refers to code and data by self-relative offsets ([`rel`]),
/// so loading the library performs zero dynamic relocations and keeps descriptor pages read-only.
#[repr(C)]
pub struct Desc {
    /// Self-relative offset to the module's process-wide index (`@modidx` in `.bss`, written lazily on first use).
    pub index: i64,
    /// Self-relative offsets to the module's name ([`encode_name`]) and the hash of its IR image
    /// ([`super::image_hash`]).
    pub name: i64,
    pub image_hash: i64,
    pub nfuns: u64,
    /// Self-relative offset to `[FunDesc; nfuns]` (sorted by `decl` for `Source::Image`).
    pub funs: i64,
    pub nslots: u64,
    /// Self-relative offset to `[i64; nslots]` (each slot's stub, or 0 for a slot only applied partially / as constant).
    pub slot_stubs: i64,
    pub nlits: u64,
    /// Self-relative offset to `[LitDesc; nlits]`.
    pub lits: i64,
    /// In a profiling build, self-relative offset to `[u8; nfuns]` in `.bss`; 0 otherwise.
    pub hits: i64,
}

#[repr(C)]
pub struct FunDesc {
    /// The function's IR declaration: its offset in the module's IR image (a module compiled from an image).
    pub decl: u32,
    pub nparams: u32,
    /// The function's code and its arity's adapter ([`NativeFn`]), self-relative ([`rel32`]).
    pub direct: i32,
    pub adapter: i32,
    /// The function's name ([`encode_name`], self-relative) in a module compiled from its declarations, which it is
    /// installed by; 0 in a module compiled from an image.
    pub name: i32,
}

/// The address the self-relative offset `*p` refers to (null for offset 0).
/// Uses exposed provenance because self-relative offsets span separate ELF globals/sections.
fn rel(p: &i64) -> *const u8 {
    if *p == 0 {
        std::ptr::null()
    } else {
        std::ptr::with_exposed_provenance((p as *const i64 as usize).wrapping_add_signed(*p as isize))
    }
}

/// [`rel`] of a 32-bit offset.
fn rel32(p: &i32) -> *const u8 {
    if *p == 0 {
        std::ptr::null()
    } else {
        std::ptr::with_exposed_provenance((p as *const i32 as usize).wrapping_add_signed(*p as isize))
    }
}

/// A function native code runs inline in its common case, and how it must take its arguments: by argument, `b`
/// borrowed, `o` owned, `-` either (NUL-terminated), `B` for every object argument borrowed, or `H:` and a host form
/// (`Bi::for_host`) the interpreter must run for it too.
#[repr(C)]
pub struct PrimDesc {
    pub name: i64,
    pub rule: i64,
}

/// A literal: the object at offset `len` of the module's IR image (kind 2), or one made from `bytes`: a string (kind 0,
/// UTF-8) or a natural number (kind 1, decimal digits).
#[repr(C)]
pub struct LitDesc {
    pub kind: u64,
    pub bytes: i64,
    pub len: u64,
}

/// A name as bytes: the number of components, then each from the root, as LEB128 numbers: a string's length times two
/// plus one and its UTF-8 text, or 0 and the number.
pub fn encode_name(n: Ref<'_, crate::views::Name>) -> Vec<u8> {
    let mut out = Vec::new();
    encode_name_into(n, &mut out);
    out
}

/// Encode `n` in [`encode_name`]'s format into `out`, clearing `out` first without allocating a component `Vec`.
pub(crate) fn encode_name_into(mut n: Ref<'_, crate::views::Name>, out: &mut Vec<u8>) {
    use crate::views::NameView;
    let mut cs: smallvec::SmallVec<[crate::name::Comp<'_>; 8]> = smallvec::SmallVec::new();
    loop {
        match n.view() {
            NameView::Anonymous => break,
            NameView::Str(x) => {
                cs.push(crate::name::Comp::Str(x.str().as_str()));
                n = x.pre();
            }
            NameView::Num(x) => {
                let k = x.i().small().map_or(u64::MAX, |v| v as u64);
                cs.push(crate::name::Comp::Num(k));
                n = x.pre();
            }
        }
    }
    out.clear();
    put_uleb(out, cs.len() as u64);
    for c in cs.into_iter().rev() {
        match c {
            crate::name::Comp::Str(s) => {
                put_uleb(out, 2 * s.len() as u64 + 1);
                out.extend_from_slice(s.as_bytes());
            }
            crate::name::Comp::Num(k) => {
                out.push(0);
                put_uleb(out, k);
            }
        }
    }
}

/// Lean's `Name.hash` of an [`encode_name`] byte slice without allocating a `Name` or re-checking UTF-8.
pub(crate) fn encoded_name_hash(bytes: &[u8]) -> u64 {
    let mut at = 0;
    let count = get_uleb(bytes, &mut at);
    let mut h = 1723u64;
    for _ in 0..count {
        let tag = get_uleb(bytes, &mut at);
        let k = if tag & 1 == 1 {
            let len = (tag >> 1) as usize;
            let s = &bytes[at..at + len];
            at += len;
            crate::name::string_hash(s)
        } else {
            get_uleb(bytes, &mut at)
        };
        h = crate::name::mix_hash(h, k);
    }
    h
}

fn put_uleb(v: &mut Vec<u8>, mut x: u64) {
    loop {
        let b = (x & 0x7f) as u8;
        x >>= 7;
        if x == 0 { v.push(b); return; }
        v.push(b | 0x80);
    }
}

/// The LEB128 number at `bytes[*at..]`, `*at` moved past it.
fn get_uleb(bytes: &[u8], at: &mut usize) -> u64 {
    let (mut x, mut shift) = (0u64, 0);
    loop {
        let b = bytes[*at];
        *at += 1;
        x |= ((b & 0x7f) as u64) << shift;
        if b & 0x80 == 0 { return x; }
        shift += 7;
    }
}

/// The components of [`encode_name`]'s `bytes`, from the root, and the length of the encoding.
pub fn encoded_components(bytes: &[u8]) -> (smallvec::SmallVec<[Comp<'_>; 8]>, usize) {
    let mut at = 0;
    let count = get_uleb(bytes, &mut at);
    let mut cs = smallvec::SmallVec::new();
    for _ in 0..count {
        let h = get_uleb(bytes, &mut at);
        if h & 1 == 1 {
            let len = (h >> 1) as usize;
            cs.push(Comp::Str(std::str::from_utf8(&bytes[at..at + len]).expect("a name component in UTF-8")));
            at += len;
        } else {
            cs.push(Comp::Num(get_uleb(bytes, &mut at)));
        }
    }
    (cs, at)
}

/// A call slot's callee name, as native code passes it on the slot's first use: `1`, the name's Lean hash
/// (little-endian) and [`encode_name`]'s bytes, so that the runtime finds the callee without hashing its components;
/// or, for a name in the IR image a module is compiled from, [`encode_image_slot_name`].
pub fn encode_slot_name_of(name: Ref<'_, Name>) -> Vec<u8> {
    let mut v = vec![1];
    v.extend(crate::name::hash(name).to_le_bytes());
    v.extend(encode_name(name));
    v
}

/// A call slot's callee name that is the object at `offset` in the module's IR image: `0` and the offset
/// (little-endian).
pub fn encode_image_slot_name(offset: u64) -> Vec<u8> {
    let mut v = vec![0];
    v.extend(offset.to_le_bytes());
    v
}

/// The persistent name of [`encode_name`]'s `bytes`.
pub fn decode_name(bytes: &[u8]) -> Ref<'static, Name> {
    let mut n = crate::name::anonymous();
    for c in encoded_components(bytes).0 {
        n = match c {
            Comp::Str(s) => crate::name::cached_name_str(n, s),
            Comp::Num(k) => crate::name::cached_name_num(n, k as usize),
        };
    }
    n
}

/// [`decode_name`] as an ordinary (owned, releasable) object, for lookups.
pub(crate) fn decode_name_obj(bytes: &[u8]) -> Obj<Name> {
    let mut n = Obj::<Name>::anonymous_impl();
    for c in encoded_components(bytes).0 {
        n = match c {
            Comp::Str(s) => crate::name::mk_str(n, s),
            Comp::Num(k) => crate::name::mk_num(n, k),
        };
    }
    n
}

/// Whether [`encode_name`]'s `bytes` are `name`. Components arrive in root-first order, while Lean names link toward
/// the root: they are compared in Lean's order.
pub(crate) fn encoded_is(bytes: &[u8], mut name: Ref<'_, Name>) -> bool {
    use crate::views::NameView;
    enum RawComp<'a> { Str(&'a [u8]), Num(u64) }
    let mut at = 0;
    let count = get_uleb(bytes, &mut at);
    let mut cs: smallvec::SmallVec<[RawComp<'_>; 8]> = smallvec::SmallVec::new();
    for _ in 0..count {
        let h = get_uleb(bytes, &mut at);
        if h & 1 == 1 {
            let len = (h >> 1) as usize;
            cs.push(RawComp::Str(&bytes[at..at + len]));
            at += len;
        } else {
            cs.push(RawComp::Num(get_uleb(bytes, &mut at)));
        }
    }
    for component in cs.iter().rev() {
        name = match (component, name.view()) {
            (RawComp::Str(text), NameView::Str(x)) if x.str().bytes() == *text => x.pre(),
            (RawComp::Num(number), NameView::Num(x)) if x.i().to_machine::<u64>() == Some(*number) => x.pre(),
            _ => return false,
        };
    }
    name.is_scalar()
}

/// The bytes of [`encode_name`]'s encoding at `p`, in a library's data.
///
/// # Safety
/// `p` points to an encoding in data that stays mapped.
pub(crate) unsafe fn encoded_at(p: *const u8) -> &'static [u8] {
    // SAFETY: the caller's: `p` points to a self-delimiting name encoding in permanent `.rodata`.
    unsafe {
        let mut at = 0usize;
        let uleb = |at: &mut usize| {
            let (mut x, mut shift) = (0u64, 0);
            loop {
                let b = *p.add(*at);
                *at += 1;
                x |= ((b & 0x7f) as u64) << shift;
                if b & 0x80 == 0 { return x; }
                shift += 7;
            }
        };
        for _ in 0..uleb(&mut at) {
            let h = uleb(&mut at);
            if h & 1 == 1 { at += (h >> 1) as usize; } else { uleb(&mut at); }
        }
        std::slice::from_raw_parts(p, at)
    }
}

enum Advice { ReadOnTouch, ReleaseCode }

/// Advise the segments of the permanently loaded native library containing `addr`.
fn advise_library(addr: usize, advice: Advice) {
    unsafe extern "C" fn each(info: *mut libc::dl_phdr_info, _: usize, data: *mut libc::c_void) -> libc::c_int {
        // SAFETY: `dl_iterate_phdr` passes a loaded object's program headers and our live request.
        // Leap links position-independent code with self-relative references. Only whole pages
        // of file-backed, non-writable executable segments can be discarded and refaulted.
        unsafe {
            let (info, phdrs) = (&*info, std::slice::from_raw_parts((*info).dlpi_phdr, (*info).dlpi_phnum as usize));
            let (at, advice) = &*data.cast::<(usize, Advice)>();
            let page = leap_sys::mmap::page_size();
            let loads = || phdrs.iter().filter(|h| h.p_type == libc::PT_LOAD);
            if !loads().any(|h| (info.dlpi_addr as usize + h.p_vaddr as usize..info.dlpi_addr as usize + (h.p_vaddr + h.p_memsz) as usize).contains(at)) {
                return 0;
            }
            for h in loads() {
                let start = info.dlpi_addr as usize + h.p_vaddr as usize;
                let (begin, end, mode) = match advice {
                    Advice::ReadOnTouch => (start & !(page - 1), start + h.p_memsz as usize, libc::MADV_RANDOM),
                    Advice::ReleaseCode => {
                        if h.p_flags & (libc::PF_X | libc::PF_W) != libc::PF_X { continue; }
                        (start.next_multiple_of(page), (start + h.p_filesz as usize) & !(page - 1), libc::MADV_DONTNEED)
                    }
                };
                if begin < end { libc::madvise(begin as *mut libc::c_void, end - begin, mode); }
            }
            1
        }
    }
    let mut request = (addr, advice);
    // SAFETY: `each` borrows the request only during this synchronous traversal.
    unsafe { libc::dl_iterate_phdr(Some(each), std::ptr::from_mut(&mut request).cast()) };
}

/// A validated, slice-backed view of one module [`Desc`] inside a permanently loaded native library.
#[derive(Clone, Copy)]
pub(crate) struct LoadedDesc {
    raw_addr: usize,
    index: &'static std::sync::atomic::AtomicU64,
    name: &'static [u8],
    image_hash: Option<&'static [u8; 32]>,
    funs: &'static [FunDesc],
    slot_stubs: &'static [i64],
    lits: &'static [LitDesc],
    hits: Option<&'static [std::sync::atomic::AtomicU8]>,
}

impl LoadedDesc {
    pub(crate) fn release_library_code(self) { advise_library(self.addr(), Advice::ReleaseCode); }
    pub(crate) fn addr(&self) -> usize { self.raw_addr }
    pub(crate) fn name(&self) -> &'static [u8] { self.name }
    pub(crate) fn image_hash(&self) -> Option<&'static [u8; 32]> { self.image_hash }
    pub(crate) fn set_index(&self, index: u64) {
        self.index.store(index, std::sync::atomic::Ordering::Relaxed);
    }
    pub(crate) fn nfuns(&self) -> usize { self.funs.len() }
    pub(crate) fn funs(&self) -> &'static [FunDesc] { self.funs }
    pub(crate) fn nslots(&self) -> usize { self.slot_stubs.len() }
    pub(crate) fn slot_stub(&self, k: usize) -> u64 { rel(&self.slot_stubs[k]) as u64 }
    pub(crate) fn lits(&self) -> &'static [LitDesc] { self.lits }
    pub(crate) fn ran(&self, k: usize) -> Option<bool> {
        Some(self.hits?[k].load(std::sync::atomic::Ordering::Relaxed) != 0)
    }
}

impl Index {
    /// Load the native library at `lib` for good (a library is never unloaded), verify its [`VERSION`],
    /// and decode all module descriptors and library-wide inline-primitive rules into safe slice-backed views.
    pub(crate) fn load(lib: &std::path::Path) -> Result<(Vec<LoadedDesc>, &'static [PrimDesc]), String> {
        let path = std::ffi::CString::new(lib.as_os_str().as_encoded_bytes()).map_err(|e| e.to_string())?;
        let sym = std::ffi::CString::new(INDEX_SYMBOL).unwrap();
        // SAFETY: `lib` is a native library leap compiled; its `INDEX_SYMBOL` points to an `Index`
        // whose slices and descriptors live in permanent library segments for the process lifetime.
        unsafe {
            let h = libc::dlopen(path.as_ptr(), libc::RTLD_NOW | libc::RTLD_LOCAL);
            if h.is_null() {
                let e = std::ffi::CStr::from_ptr(libc::dlerror()).to_string_lossy().into_owned();
                return Err(format!("loading {}: {e}", lib.display()));
            }
            let p = libc::dlsym(h, sym.as_ptr()) as *const Index;
            if p.is_null() {
                return Err(format!("{} has no {INDEX_SYMBOL}", lib.display()));
            }
            // Builds run scattered parts of the library. Avoid reading ahead across unused functions.
            advise_library(p as usize, Advice::ReadOnTouch);
            let index = &*p;
            if index.version != VERSION {
                return Err(format!("{} is of native version {}, not {VERSION}", lib.display(), index.version));
            }
            let nprims = index.nprims as usize;
            let prims: &'static [PrimDesc] = if nprims == 0 || index.prims == 0 {
                &[]
            } else {
                let prims_ptr: *const PrimDesc = std::ptr::with_exposed_provenance(
                    (p as usize + std::mem::offset_of!(Index, prims)).wrapping_add_signed(index.prims as isize),
                );
                std::slice::from_raw_parts(prims_ptr, nprims)
            };
            let nmods = index.n as usize;
            if nmods == 0 {
                return Ok((Vec::new(), prims));
            }
            let mods_ptr: *const i64 = std::ptr::with_exposed_provenance(
                (p as usize + std::mem::offset_of!(Index, modules)).wrapping_add_signed(index.modules as isize),
            );
            let mut out = Vec::with_capacity(nmods);
            for i in 0..nmods {
                let slot = mods_ptr.add(i);
                let dp: *const Desc = std::ptr::with_exposed_provenance(
                    (slot as usize).wrapping_add_signed(*slot as isize),
                );
                let d = &*dp;
                let raw_rel = |field_off: usize, rel_off: i64| -> *const u8 {
                    if rel_off == 0 {
                        std::ptr::null()
                    } else {
                        std::ptr::with_exposed_provenance((dp as usize + field_off).wrapping_add_signed(rel_off as isize))
                    }
                };
                let index_ptr = raw_rel(std::mem::offset_of!(Desc, index), d.index) as *const std::sync::atomic::AtomicU64;
                let name_ptr = raw_rel(std::mem::offset_of!(Desc, name), d.name);
                let hash_ptr = raw_rel(std::mem::offset_of!(Desc, image_hash), d.image_hash) as *const [u8; 32];
                let funs_ptr = raw_rel(std::mem::offset_of!(Desc, funs), d.funs) as *const FunDesc;
                let stubs_ptr = raw_rel(std::mem::offset_of!(Desc, slot_stubs), d.slot_stubs) as *const i64;
                let lits_ptr = raw_rel(std::mem::offset_of!(Desc, lits), d.lits) as *const LitDesc;
                let hits_ptr = raw_rel(std::mem::offset_of!(Desc, hits), d.hits) as *const std::sync::atomic::AtomicU8;
                let nfuns = d.nfuns as usize;
                let nslots = d.nslots as usize;
                let nlits = d.nlits as usize;
                out.push(LoadedDesc {
                    raw_addr: dp as usize,
                    index: &*index_ptr,
                    name: encoded_at(name_ptr),
                    image_hash: hash_ptr.as_ref(),
                    funs: if nfuns == 0 { &[] } else { std::slice::from_raw_parts(funs_ptr, nfuns) },
                    slot_stubs: if nslots == 0 { &[] } else { std::slice::from_raw_parts(stubs_ptr, nslots) },
                    lits: if nlits == 0 { &[] } else { std::slice::from_raw_parts(lits_ptr, nlits) },
                    hits: (!hits_ptr.is_null()).then(|| {
                        if nfuns == 0 { &[] } else { std::slice::from_raw_parts(hits_ptr, nfuns) }
                    }),
                });
            }
            Ok((out, prims))
        }
    }
}

impl FunDesc {
    /// The function's native code.
    pub(crate) fn native(&self) -> NativeFn {
        let adapter = rel32(&self.adapter);
        assert!(!adapter.is_null(), "a function's adapter");
        // SAFETY: the adapter of the function's arity, which `lean-native` emits with the `Adapter` signature.
        NativeFn { direct: rel32(&self.direct) as *const (), adapter: unsafe { std::mem::transmute::<*const u8, Adapter>(adapter) } }
    }
    /// The function's name, in a module compiled from its declarations.
    pub(crate) fn name(&self) -> Option<&'static [u8]> {
        let p = rel32(&self.name);
        // SAFETY: a function's name is an encoding in its library's data.
        (!p.is_null()).then(|| unsafe { encoded_at(p) })
    }
}

impl LitDesc {
    /// The bytes of a literal made from them (kinds 0 and 1).
    pub(crate) fn bytes(&self) -> &'static [u8] {
        // SAFETY: the literal's `len` bytes, in its library's data.
        unsafe { std::slice::from_raw_parts(rel(&self.bytes), self.len as usize) }
    }
}

impl PrimDesc {
    pub(crate) fn name_and_rule(&self) -> (&'static [u8], &'static [u8]) {
        // SAFETY: an inline primitive's name encoding and NUL-terminated rule in permanent library data.
        unsafe {
            (encoded_at(rel(&self.name)), std::ffi::CStr::from_ptr(rel(&self.rule) as *const std::ffi::c_char).to_bytes())
        }
    }
}

impl Module {
    /// The object at `offset` in the module's IR image, which stays mapped while its native code is loaded.
    pub(super) fn image_object(&self, offset: usize) -> Ref<'_> {
        assert!(self.begin != 0, "a module compiled from an image");
        // SAFETY: an offset the module's code or descriptor gives into the image its native code was compiled from.
        unsafe { Ref::from_word((self.begin + offset) as u64) }
    }
}

/// A slot's callee name as native code passes it ([`encode_slot_name_of`], [`encode_image_slot_name`]).
pub(crate) enum SlotName {
    /// The object at an offset of the module's IR image.
    Image(usize),
    /// A name, its Lean hash and its encoding.
    Named(u64, &'static [u8]),
}

/// The runtime of the native code running with `ctx`.
///
/// # Safety
/// `ctx` is the context native code was entered with ([`Rt::call_native`]), whose `rt` is the innermost live runtime.
unsafe fn rt<'a, H: Host>(ctx: *mut NativeCtx) -> &'a mut Rt<H> {
    // SAFETY: the caller's.
    unsafe { &mut *((*ctx).rt.get() as *mut Rt<H>) }
}

/// Raise trap `t` for native code: 0, with `ctx.trapped` set.
#[cold]
#[inline(never)]
fn raise<H: Host>(rt: &mut Rt<H>, t: Trap) -> u64 {
    let st = rt.native.as_mut().expect("native state");
    if st.trap.is_none() { st.trap = Some(t); }
    st.ctx.trapped.set(1);
    0
}

/// The word native code gets from a runtime call: its value, or 0 after raising its trap. A call with an object result
/// (never 0) shows a trap by its result alone, so a value never comes with the trap flag set.
fn ok<H: Host>(rt: &mut Rt<H>, r: Result<u64, Trap>) -> u64 {
    match r {
        Ok(v) => {
            debug_assert_eq!(rt.native.as_ref().expect("native state").ctx.trapped.get(), 0, "a runtime call's value with a trap raised");
            v
        }
        Err(t) => raise(rt, t),
    }
}

pub(super) unsafe extern "C" fn n_call<H: Host>(ctx: *mut NativeCtx, f: u64, args: *const u64, n: u64) -> u64 {
    // SAFETY: native code's context, and its `n` argument words.
    let (rt, a) = unsafe { (rt::<H>(ctx), std::slice::from_raw_parts(args, n as usize)) };
    let r = rt.call_from_native(f as u32, a);
    ok(rt, r)
}

pub(super) unsafe extern "C" fn n_apply<H: Host>(ctx: *mut NativeCtx, c: Obj, args: *const Obj, n: u64) -> u64 {
    // SAFETY: native code's context, and its `n` owned arguments, which `Rt::apply_words` takes over with the closure.
    let (rt, r) = unsafe {
        let rt = rt::<H>(ctx);
        let a = std::slice::from_raw_parts(args as *const u64, n as usize);
        #[cfg(not(feature = "rc-check"))]
        if !c.borrow().is_scalar()
            && !rt.trace
            && rt.profile.is_none()
            && let Some((fun, arity, fixed)) = c.borrow().closure_info()
            && fixed + a.len() == arity
            && arity <= 16
        {
            use crate::interp::Entry;
            let ent = match rt.entry_copy(fun) {
                Entry::Slow => rt.native_entry(fun).map_or(Entry::Slow, Entry::Native),
                e => e,
            };
            if matches!(ent, Entry::Native(_) | Entry::Prim(_, _) | Entry::Ir(_)) {
                let mut buf = [std::mem::MaybeUninit::<u64>::uninit(); 16];
                let slice: &[u64] = if fixed == 0 {
                    if c.is_exclusive() { c.del(); } else { drop(c); }
                    a
                } else {
                    c.take_closure_captures_uninit(&mut buf[..fixed]);
                    let ptr = buf.as_mut_ptr() as *mut u64;
                    std::ptr::copy_nonoverlapping(a.as_ptr(), ptr.add(fixed), a.len());
                    std::slice::from_raw_parts(ptr, arity)
                };
                return match ent {
                    Entry::Native(nf) => (nf.adapter)(ctx, nf.direct, slice.as_ptr()),
                    Entry::Prim(pf, owned) => {
                        let r = rt.call_prim_fast(fun, pf, owned, slice);
                        ok(rt, r)
                    }
                    Entry::Ir(code) => {
                        let r = rt.call_ir_fast(fun, code, slice);
                        ok(rt, r)
                    }
                    _ => unreachable!(),
                };
            }
        }
        let r = rt.apply_words(c, a).map(|v| v.into_raw() as u64);
        (rt, r)
    };
    ok(rt, r)
}

pub(super) unsafe extern "C" fn n_constant<H: Host>(ctx: *mut NativeCtx, slot: *mut u64, name: *const u8) -> u64 {
    // SAFETY: native code's context, a slot of its module's table and the slot's callee name.
    let (rt, f) = unsafe {
        let rt = rt::<H>(ctx);
        let f = slot_fun(rt, slot, name);
        (rt, f)
    };
    let r = rt.call(f, &[]);
    // A native slot hit loads the word without retaining it. Shared constants
    // must go through the runtime to acquire a reference on every call.
    if r.is_ok() && let Some(v) = rt.persistent_const_value(f) {
        rt.cache_constant(slot as usize, v);
    }
    ok(rt, r)
}

pub(super) unsafe extern "C" fn n_pap<H: Host>(ctx: *mut NativeCtx, slot: *mut u64, name: *const u8, args: *const Obj, n: u64) -> u64 {
    // SAFETY: as `n_constant`; and the `n` owned arguments, which the closure takes over.
    let (rt, a, f) = unsafe {
        let rt = rt::<H>(ctx);
        let a = std::slice::from_raw_parts(args as *const u64, n as usize);
        let f = slot_fun(rt, slot, name);
        (rt, a, f)
    };
    let r = rt.partial_application(f, a);
    if r.is_ok() && let Some(arity) = rt.arity(f) {
        rt.cache_pap_arity(slot as usize, arity);
    }
    ok(rt, r)
}

pub(super) unsafe extern "C" fn n_first<H: Host>(ctx: *mut NativeCtx, slot: *mut u64, name: *const u8) -> u64 {
    // SAFETY: as `n_constant`.
    let (rt, f) = unsafe {
        let rt = rt::<H>(ctx);
        let f = slot_fun(rt, slot, name);
        (rt, f)
    };
    let fun = &rt.fns[f as usize];
    if fun.kind.is_prim() {
        if fun.head.as_ref().is_some_and(|h| h.is_extern()) {
            rt.externs_reached.insert(f);
        }
        rt.mark_prim_slot(slot as usize);
    }
    f as u64
}

/// The function of a slot, resolved on its first use ([`Rt::resolve_slot`]).
///
/// # Safety
/// `slot` and `name` are a slot of a loaded module's table and its callee name.
unsafe fn slot_fun<H: Host>(rt: &mut Rt<H>, slot: *mut u64, name: *const u8) -> u32 {
    // SAFETY: the caller's: the slot's function word and callee name (tag byte, then offset or hash + encoding).
    unsafe {
        let w = *slot.add(1);
        if w != 0 {
            return ((w & 0xffff_ffff) - 1) as u32;
        }
        let word = |p: *const u8| u64::from_le(p.cast::<u64>().read_unaligned());
        let slot_name = if *name == 0 {
            SlotName::Image(word(name.add(1)) as usize)
        } else {
            SlotName::Named(word(name.add(1)), encoded_at(name.add(9)))
        };
        rt.resolve_slot(slot as usize, slot_name)
    }
}

pub(super) unsafe extern "C" fn n_init_table<H: Host>(ctx: *mut NativeCtx, desc: *const Desc) -> *mut u64 {
    // SAFETY: native code's context and its module's permanent `Desc` pointer.
    let rt = unsafe { rt::<H>(ctx) };
    rt.ensure_table(desc as usize)
}

pub(super) unsafe extern "C" fn n_alloc_ctor(tag: u64, objs: u64, scalars: u64) -> Obj {
    // SAFETY: a constructor of the shape native code asks for, which it initializes.
    unsafe { Obj::from_word(alloc_ctor(tag as u8, objs as usize, scalars as usize) as u64) }
}

pub(super) extern "C" fn n_free(o: Obj) {
    drop(o)
}

pub(super) extern "C" fn n_live(o: Ref<'_>) {
    o.check_live("native code's use")
}

pub(super) unsafe extern "C" fn n_pop_check(cell: u64, class: u64) {
    #[cfg(feature = "heap-check")]
    // SAFETY: a cell native code took from the free list of its class.
    unsafe { crate::obj::heap_check::taking(cell as *mut u8, class as usize) }
    #[cfg(not(feature = "heap-check"))]
    let _ = (cell, class);
}

pub(super) unsafe extern "C" fn n_free_cell(o: u64) {
    // SAFETY: a cell whose fields native code took over.
    unsafe { free_cell(std::ptr::with_exposed_provenance_mut(o as usize)) }
}

pub(super) unsafe extern "C" fn n_ext_tag<H: Host>(ctx: *mut NativeCtx, o: Ref<'_>) -> u64 {
    // SAFETY: native code's context.
    let rt = unsafe { rt::<H>(ctx) };
    let r = H::ext_tag(rt, o).map(|t| t as u64);
    ok(rt, r)
}

pub(super) unsafe extern "C" fn n_ext_proj<H: Host>(ctx: *mut NativeCtx, o: Ref<'_>, i: u64) -> u64 {
    // SAFETY: native code's context.
    let rt = unsafe { rt::<H>(ctx) };
    let r = H::ext_proj(rt, o, i as usize).map(|v| v.addr() as u64);
    ok(rt, r)
}

pub(super) unsafe extern "C" fn n_expr_app<H: Host>(ctx: *mut NativeCtx, f: Obj, a: Obj) -> u64 {
    // SAFETY: native code's context.
    let rt = unsafe { rt::<H>(ctx) };
    // Rt::expr_app takes both arguments over.
    let r = rt.expr_app(f, a).map(|v| v.into_raw() as u64);
    ok(rt, r)
}

pub(super) unsafe extern "C" fn n_ext_sproj<H: Host>(ctx: *mut NativeCtx, o: Ref<'_>, n: u64, off: u64) -> u64 {
    // SAFETY: native code's context.
    let rt = unsafe { rt::<H>(ctx) };
    let r = H::ext_sproj(rt, o, n as usize, off as usize);
    ok(rt, r)
}

pub(super) unsafe extern "C" fn n_trap<H: Host>(ctx: *mut NativeCtx, msg: *const u8, len: u64) {
    // SAFETY: native code's context and its message's `len` bytes.
    let (rt, m) = unsafe { (rt::<H>(ctx), std::slice::from_raw_parts(msg, len as usize)) };
    raise(rt, Trap(String::from_utf8_lossy(m).into_owned()));
}

pub(super) extern "C" fn n_name_node(p: Obj, c: Obj, kind: u64) -> Obj {
    let p = p.downcast::<Name>().expect("Name parent");
    if kind == 1 {
        crate::name::str_node(p, c.downcast().expect("Name string component"))
    } else {
        crate::name::num_node(p, c.downcast().expect("Name numeral component"))
    }.erase()
}

pub(super) extern "C" fn n_name_cmp(a: Ref<'_, Name>, b: Ref<'_, Name>) -> u64 {
    match crate::name::quick_cmp(a, b) {
        std::cmp::Ordering::Less => 0,
        std::cmp::Ordering::Equal => 1,
        std::cmp::Ordering::Greater => 2,
    }
}

pub(super) extern "C" fn n_name_eq(a: Ref<'_, Name>, b: Ref<'_, Name>) -> u64 {
    u64::from(crate::name::eq(a, b))
}

pub(super) extern "C" fn n_app_data(f: u64, a: u64) -> u64 {
    crate::prog::expr_app_data(f, a)
}

pub(super) extern "C" fn n_array_set(arr: Obj<crate::view::Array<Any>>, i: u64, v: Obj) -> Obj<crate::view::Array<Any>> {
    arr.set(i as usize, v)
}

pub(super) extern "C" fn n_array_push(arr: Obj<crate::view::Array<Any>>, v: Obj) -> Obj<crate::view::Array<Any>> {
    arr.push(v)
}

impl<H: Host> Rt<H> {
    /// Run native code through its adapter on `args`, as the interpreter calls a function. Native code reaches the
    /// runtime through `ctx.rt`, which holds a pointer derived from this call's `&mut self` while it runs and the outer
    /// native call's again once it returns: the callbacks of native code always use the innermost live reference.
    #[inline]
    pub(crate) fn call_native(&mut self, n: NativeFn, args: &[u64]) -> Result<u64, Trap> {
        let context = H::cell_context(self) as *const usize;
        // Derive `ctx` before `me` so borrowing `self.native` does not invalidate `me` under Stacked Borrows;
        // `State.ctx` is an `Rc<NativeCtx>` with `Cell` fields, so callbacks re-entering `&mut Rt<H>` do not retag it.
        let ctx = std::rc::Rc::as_ptr(&self.native.as_ref().expect("native state").ctx) as *mut NativeCtx;
        let me = self as *mut Rt<H> as *mut ();
        // SAFETY: native code of a loaded library, through the adapter of its arity, on the argument words of its
        // declaration; `ctx` points to `State.ctx`, which outlives the call.
        unsafe {
            let outer = (*ctx).rt.replace(me);
            let outer_context = (*ctx).cell_context.replace(context);
            let r = (n.adapter)(ctx, n.direct, args.as_ptr());
            (*ctx).rt.set(outer);
            (*ctx).cell_context.set(outer_context);
            if (*ctx).trapped.get() != 0 {
                (*ctx).trapped.set(0);
                let st = self.native.as_mut().expect("native state");
                return Err(st.trap.take().unwrap_or_else(|| Trap("trap in native code".into())));
            }
            Ok(r)
        }
    }
}
