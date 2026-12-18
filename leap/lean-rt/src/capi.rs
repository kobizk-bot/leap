//! The C ABI of Lean's runtime (`lean.h`) for C code compiled against stock's header and linked into a build's native
//! library: the out-of-line functions its inline code calls. lean-rt's objects are `lean.h`'s ([`crate::layout`]), so
//! the inline functions read and write them as they are. The executable exports these, and mimalloc's `mi_malloc` and
//! `mi_free`, which `lean.h` calls inline, for the library to resolve when it is loaded.
use crate::obj::*;
use crate::prims::{num, string};
use crate::view::Array;
use num_bigint::BigInt;
use std::ffi::{c_char, c_void, CStr};

pub type FinalizeFn = unsafe extern "C" fn(*mut c_void);
pub type ForeachFn = unsafe extern "C" fn(*mut c_void, O);

/// `lean_external_class`: the finalizer and the traversal of a C external object's data.
#[repr(C)]
pub struct ExternalClass {
    pub finalize: FinalizeFn,
    pub foreach: ForeachFn,
}

/// The registered C classes, at most [`CLASS_SLOTS`]: a C external object's kind is a slot's address, which tells it
/// from a host's kind word (an index below 256, or a handle's word of `lean_meta`, whose low byte is no multiple of 8).
static CLASSES: [std::sync::OnceLock<ExternalClass>; CLASS_SLOTS] = [const { std::sync::OnceLock::new() }; CLASS_SLOTS];
const CLASS_SLOTS: usize = 256;

/// The C class registered at kind address `kind`, if any.
pub fn c_class(kind: usize) -> Option<&'static ExternalClass> {
    let base = CLASSES.as_ptr() as usize;
    let end = base + size_of_val(&CLASSES);
    if kind < base || kind >= end {
        return None;
    }
    let i = (kind - base) / size_of::<std::sync::OnceLock<ExternalClass>>();
    CLASSES[i].get().filter(|c| (*c as *const ExternalClass as usize) == kind)
}

#[unsafe(no_mangle)]
pub extern "C" fn lean_register_external_class(finalize: FinalizeFn, foreach: ForeachFn) -> *const ExternalClass {
    static CLAIMED: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
    let i = CLAIMED.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    assert!(i < CLASS_SLOTS, "more than {CLASS_SLOTS} C external classes");
    CLASSES[i].get_or_init(|| ExternalClass { finalize, foreach }) as *const ExternalClass
}

/// An object of `sz` bytes whose header the caller sets (`lean_set_st_header`), with its size in `m_cs_sz` as `lean.h`
/// under mimalloc keeps it.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn lean_alloc_object(sz: usize) -> O {
    let sz = sz.next_multiple_of(8);
    unsafe {
        let o = raw_alloc(sz);
        (*o).cs_sz = std::sync::atomic::AtomicU16::new(u16::try_from(sz).unwrap_or(0));
        o
    }
}

/// `lean_alloc_small_object`'s allocation, counted as Lean's runtime counts it (`lean_alloc_object` is not).
#[unsafe(no_mangle)]
pub unsafe extern "C" fn lean_alloc_small_object_core(sz: u32) -> O {
    crate::obj::count_object();
    unsafe { lean_alloc_object(sz as usize) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn lean_free_object(o: O) {
    unsafe { free_cell(o) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn lean_inc_ref_cold(o: O) {
    inc_n(o, 1)
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn lean_dec_ref_cold(o: O) {
    // SAFETY: C runtime calls `lean_dec_ref_cold` to release one owned reference.
    drop(unsafe { Obj::from_word(o as u64) })
}

/// `lean_inc_ref_n` beyond `LEAN_RC_INC_MAX` references (`lean_mk_array`'s of its element): all `n` of them, and a
/// count they would overflow an internal panic.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn lean_inc_ref_huge_n(o: O, n: usize) {
    let count = unsafe { Ref::from_word(o as u64) }.ref_count().unsigned_abs() as u64;
    match u32::try_from(n) {
        Ok(n) if count + n as u64 <= i32::MAX as u64 => inc_n(o, n),
        _ => lean_internal_panic_rc_overflow(),
    }
}

/// The heartbeat of a `lean_alloc_small_object` beyond the small sizes, which `lean.h` counts before allocating.
#[unsafe(no_mangle)]
pub extern "C" fn lean_inc_heartbeat() {
    crate::obj::count_object();
}

/// Stock's internal panic: the message on standard error, then exit status 1 (the process's `_exit`, as a lane ends).
#[unsafe(no_mangle)]
pub unsafe extern "C" fn lean_internal_panic(msg: *const c_char) -> ! {
    internal_panic(&unsafe { CStr::from_ptr(msg) }.to_string_lossy())
}

fn internal_panic(msg: &str) -> ! {
    eprintln!("INTERNAL PANIC: {msg}");
    leap_sys::process::exit_now(1)
}

#[unsafe(no_mangle)]
pub extern "C" fn lean_internal_panic_out_of_memory() -> ! { internal_panic("out of memory") }
#[unsafe(no_mangle)]
pub extern "C" fn lean_internal_panic_unreachable() -> ! { internal_panic("unreachable code has been reached") }
#[unsafe(no_mangle)]
pub extern "C" fn lean_internal_panic_rc_overflow() -> ! { internal_panic("reference counter overflowed") }
#[unsafe(no_mangle)]
pub extern "C" fn lean_internal_panic_overflow() -> ! { internal_panic("integer overflow in runtime computation") }

#[unsafe(no_mangle)]
pub unsafe extern "C" fn lean_mk_string(s: *const c_char) -> O {
    string::mk_string_from_bytes(unsafe { CStr::from_ptr(s) }.to_bytes())
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn lean_mk_string_from_bytes(s: *const c_char, n: usize) -> O {
    string::mk_string_from_bytes(unsafe { std::slice::from_raw_parts(s as *const u8, n) })
}

/// `s ++ t`: `s` owned, `t` borrowed.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn lean_string_append(s: O, t: O) -> O {
    crate::interp::observe_str_capi(s as usize);
    crate::interp::observe_str_capi(t as usize);
    // SAFETY: the C ABI passes `s` owned and `t` borrowed, both strings; `push_str` handles aliasing.
    unsafe { Obj::from_word(s as u64).cast::<crate::view::Str>().push_str(Ref::from_word(t as u64).cast()).into_raw() }
}

/// Cold path of inline `lean_string_push`: `s` owned, `c` Unicode scalar value.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn lean_string_push_cold(s: O, c: u32) -> O {
    crate::interp::observe_str_capi(s as usize);
    let ch = char::from_u32(c).unwrap_or('\u{fffd}');
    // SAFETY: the C ABI passes `s` as an owned string object.
    unsafe { Obj::from_word(s as u64).cast::<crate::view::Str>().push_char(ch).into_raw() }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn lean_array_push(a: O, v: O) -> O {
    // SAFETY: the C ABI passes `a`, an array, and `v` owned.
    unsafe { Obj::from_word(a as u64).cast::<Array<Any>>().push(Obj::from_word(v as u64)).into_raw() }
}

/// `Array.get!` out of bounds: the default, `d`, owned, as stock's panic returns it with panics not aborting.
#[unsafe(no_mangle)]
pub extern "C" fn lean_array_get_panic(d: O) -> O {
    eprintln!("PANIC: index out of bounds");
    d
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn lean_notify_assert(file: *const c_char, line: i32, condition: *const c_char) {
    let s = |p: *const c_char| unsafe { CStr::from_ptr(p) }.to_string_lossy().into_owned();
    panic!("{}:{line}: assertion violation: {}", s(file), s(condition));
}

unsafe fn parse(s: *const c_char) -> BigInt {
    let s = unsafe { CStr::from_ptr(s) }.to_str().expect("a decimal numeral");
    s.parse().unwrap_or_else(|_| panic!("not a decimal numeral: {s}"))
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn lean_cstr_to_nat(s: *const c_char) -> O {
    num::mk_nat(unsafe { parse(s) })
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn lean_cstr_to_int(s: *const c_char) -> O {
    num::mk_int(unsafe { parse(s) })
}

#[unsafe(no_mangle)]
pub extern "C" fn lean_big_usize_to_nat(n: usize) -> O {
    num::mk_nat(BigInt::from(n))
}

#[unsafe(no_mangle)]
pub extern "C" fn lean_big_uint64_to_nat(n: u64) -> O {
    num::mk_nat(BigInt::from(n))
}

#[unsafe(no_mangle)]
pub extern "C" fn lean_big_int_to_int(n: i32) -> O {
    num::mk_int(BigInt::from(n))
}

#[unsafe(no_mangle)]
pub extern "C" fn lean_big_int64_to_int(n: i64) -> O {
    num::mk_int(BigInt::from(n))
}

/// The low bits of a big `Nat`, borrowed, as `lean_usize_of_nat` takes them.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn lean_usize_of_big_nat(o: O) -> usize {
    num::nat_u64(unsafe { Ref::from_word(o as u64) }) as usize
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn lean_uint64_of_big_nat(o: O) -> u64 {
    num::nat_u64(unsafe { Ref::from_word(o as u64) })
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn lean_uint32_of_big_nat(o: O) -> u32 {
    num::nat_u64(unsafe { Ref::from_word(o as u64) }) as u32
}

/// The runtime that called the C code running on this thread, for the Lean functions it applies and the `@[export]`
/// declarations it calls, and the first trap they raised.
pub struct Current {
    previous: Option<(*mut (), Apply, Call)>,
}

type Apply = unsafe fn(*mut (), O, &[O]) -> crate::interp::R<O>;
type Call = unsafe fn(*mut (), *const u8, &[u64]) -> crate::interp::R<u64>;

thread_local! {
    static CURRENT: std::cell::Cell<Option<(*mut (), Apply, Call)>> = const { std::cell::Cell::new(None) };
    static TRAPPED: std::cell::RefCell<Option<crate::interp::Trap>> = const { std::cell::RefCell::new(None) };
}

impl Current {
    pub fn enter(rt: *mut (), apply: Apply, call: Call) -> Current {
        Current { previous: CURRENT.with(|c| c.replace(Some((rt, apply, call)))) }
    }
    /// End the call into C: its trap, if Lean code it ran raised one.
    pub fn leave(self) -> crate::interp::R<()> {
        CURRENT.with(|c| c.set(self.previous));
        match TRAPPED.with(|t| t.borrow_mut().take()) {
            Some(t) => Err(t),
            None => Ok(()),
        }
    }
}

/// The result of Lean code C code ran: a trap is the C call's, and the code gets the box of 0.
fn ran<T: From<O>>(r: crate::interp::R<T>) -> T {
    r.unwrap_or_else(|t| {
        TRAPPED.with(|cell| { cell.borrow_mut().get_or_insert(t); });
        T::from(bx(0))
    })
}

fn current() -> (*mut (), Apply, Call) {
    CURRENT.with(|c| c.get()).expect("C code ran Lean code outside a Lean runtime's call into C")
}

unsafe fn apply(f: O, args: &[O]) -> O {
    let (rt, apply, _) = current();
    ran(unsafe { apply(rt, f, args) })
}

/// The C definition of an `@[export]` declaration (`lean_native::export_code`) calls the declaration here: the one named
/// `name` (`native::encode_name`'s bytes), with the `n` words at `args` as its parameters take them, on the runtime whose
/// call into C runs on this thread.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn leap_call_export(name: *const u8, args: *const u64, n: u32) -> u64 {
    let (rt, _, call) = current();
    unsafe {
        let args = if n == 0 { &[][..] } else { std::slice::from_raw_parts(args, n as usize) };
        ran(call(rt, name, args).map(Word)).0
    }
}

/// A Lean value's word, as C gets it.
struct Word(u64);
impl From<O> for Word {
    fn from(o: O) -> Word { Word(o as u64) }
}

fn dlerror_string() -> String {
    // SAFETY: `dlerror` returns null or a NUL-terminated error string from the last dynamic-linker call.
    unsafe {
        let e = libc::dlerror();
        if e.is_null() { String::new() } else { CStr::from_ptr(e).to_string_lossy().into_owned() }
    }
}

/// A loaded shared library, closed when dropped (`Lean.Dynlib`).
pub struct Dynlib(*mut c_void);

impl Dynlib {
    pub fn load(path: &str) -> Result<Self, String> {
        let p = std::ffi::CString::new(path).unwrap_or_default();
        // SAFETY: `p` is a NUL-terminated path.
        let h = unsafe { libc::dlopen(p.as_ptr(), libc::RTLD_LAZY | libc::RTLD_GLOBAL) };
        if h.is_null() { Err(dlerror_string()) } else { Ok(Self(h)) }
    }

    pub fn get(&self, name: &str) -> Option<DynlibSymbol> {
        let n = std::ffi::CString::new(name).unwrap_or_default();
        // SAFETY: `self.0` is an open library handle and `n` is NUL-terminated; `dlerror` distinguishes missing from null.
        unsafe {
            libc::dlerror();
            let sym = libc::dlsym(self.0, n.as_ptr());
            if !libc::dlerror().is_null() { None } else { Some(DynlibSymbol(sym)) }
        }
    }
}

impl Drop for Dynlib {
    fn drop(&mut self) {
        // SAFETY: `self.0` came from `dlopen` and is closed once.
        unsafe { libc::dlclose(self.0) };
    }
}

/// A symbol's address in a loaded library (`Lean.Dynlib.Symbol`).
pub struct DynlibSymbol(#[allow(dead_code)] *mut c_void);

/// Load a shared library with global symbol visibility (`RTLD_GLOBAL`), lazily when `lazy` is true.
fn load_library(lib: &std::path::Path, lazy: bool) -> Result<(), String> {
    let path = std::ffi::CString::new(lib.as_os_str().as_encoded_bytes()).map_err(|e| e.to_string())?;
    let flags = (if lazy { libc::RTLD_LAZY } else { libc::RTLD_NOW }) | libc::RTLD_GLOBAL;
    if unsafe { libc::dlopen(path.as_ptr(), flags) }.is_null() {
        return Err(format!("loading {}: {}", lib.display(), dlerror_string()));
    }
    Ok(())
}

/// Load the C definitions of `@[export]` declarations at `lib` (`lean_native::build_exports`), their symbols global so
/// that the C code a build's native libraries hold resolves them.
pub fn load_exports(lib: &std::path::Path) -> Result<(), String> {
    load_library(lib, false)
}

/// Load a shared library of link inputs with global lazy symbol binding (`RTLD_LAZY | RTLD_GLOBAL`).
pub fn load_global_lazy(lib: &std::path::Path) -> Result<(), String> {
    load_library(lib, true)
}

/// Initialize the linked CaDiCaL external class once before any `lean_cadical_*` call.
pub fn ensure_cadical_init() {
    static INIT: std::sync::Once = std::sync::Once::new();
    INIT.call_once(|| {
        unsafe extern "C" {
            fn initialize_cadical();
        }
        // SAFETY: `initialize_cadical` is linked from `cadical.cpp.o` and registers one C external class.
        unsafe { initialize_cadical(); }
    });
}

/// Resolve an exported C symbol in this process (initializing CaDiCaL on first `lean_cadical_*` lookup).
pub fn symbol_address(name: &str) -> Option<usize> {
    if name.starts_with("lean_cadical_") {
        ensure_cadical_init();
    }
    let sym = std::ffi::CString::new(name).ok()?;
    // SAFETY: `sym` is a valid NUL-terminated C string passed to `dlsym(RTLD_DEFAULT, ...)`.
    let p = unsafe { libc::dlsym(libc::RTLD_DEFAULT, sym.as_ptr()) };
    (!p.is_null()).then_some(p as usize)
}

macro_rules! lean_apply_fns {
    ($( $name:ident ( $($arg:ident),+ ) );* $(;)?) => {
        $(
            #[unsafe(no_mangle)]
            pub unsafe extern "C" fn $name(f: O, $($arg: O),+) -> O {
                unsafe { apply(f, &[$($arg),+]) }
            }
        )*
    };
}

lean_apply_fns! {
    lean_apply_1(a1);
    lean_apply_2(a1, a2);
    lean_apply_3(a1, a2, a3);
    lean_apply_4(a1, a2, a3, a4);
}
#[unsafe(no_mangle)]
pub unsafe extern "C" fn lean_apply_n(f: O, n: u32, args: *const O) -> O {
    unsafe { apply(f, std::slice::from_raw_parts(args, n as usize)) }
}

/// Call the C function at `p` with integer-class arguments `a` (unboxed scalars and object pointers in 64-bit
/// registers and stack slots, as the System V ABI passes them), returning its 64-bit result; none for more than 16.
pub unsafe fn call_c(p: usize, a: &[u64]) -> Option<u64> {
    use std::mem::transmute as t;
    type W = u64;
    unsafe {
        Some(match *a {
            [] => t::<usize, extern "C" fn() -> W>(p)(),
            [a0] => t::<usize, extern "C" fn(W) -> W>(p)(a0),
            [a0, a1] => t::<usize, extern "C" fn(W, W) -> W>(p)(a0, a1),
            [a0, a1, a2] => t::<usize, extern "C" fn(W, W, W) -> W>(p)(a0, a1, a2),
            [a0, a1, a2, a3] => t::<usize, extern "C" fn(W, W, W, W) -> W>(p)(a0, a1, a2, a3),
            [a0, a1, a2, a3, a4] => t::<usize, extern "C" fn(W, W, W, W, W) -> W>(p)(a0, a1, a2, a3, a4),
            [a0, a1, a2, a3, a4, a5] => t::<usize, extern "C" fn(W, W, W, W, W, W) -> W>(p)(a0, a1, a2, a3, a4, a5),
            [a0, a1, a2, a3, a4, a5, a6] => t::<usize, extern "C" fn(W, W, W, W, W, W, W) -> W>(p)(a0, a1, a2, a3, a4, a5, a6),
            [a0, a1, a2, a3, a4, a5, a6, a7] => t::<usize, extern "C" fn(W, W, W, W, W, W, W, W) -> W>(p)(a0, a1, a2, a3, a4, a5, a6, a7),
            [a0, a1, a2, a3, a4, a5, a6, a7, a8] => t::<usize, extern "C" fn(W, W, W, W, W, W, W, W, W) -> W>(p)(a0, a1, a2, a3, a4, a5, a6, a7, a8),
            [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9] => t::<usize, extern "C" fn(W, W, W, W, W, W, W, W, W, W) -> W>(p)(a0, a1, a2, a3, a4, a5, a6, a7, a8, a9),
            [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10] => t::<usize, extern "C" fn(W, W, W, W, W, W, W, W, W, W, W) -> W>(p)(a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10),
            [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11] => t::<usize, extern "C" fn(W, W, W, W, W, W, W, W, W, W, W, W) -> W>(p)(a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11),
            [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12] => t::<usize, extern "C" fn(W, W, W, W, W, W, W, W, W, W, W, W, W) -> W>(p)(a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12),
            [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13] => t::<usize, extern "C" fn(W, W, W, W, W, W, W, W, W, W, W, W, W, W) -> W>(p)(a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13),
            [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14] => t::<usize, extern "C" fn(W, W, W, W, W, W, W, W, W, W, W, W, W, W, W) -> W>(p)(a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14),
            [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15] => t::<usize, extern "C" fn(W, W, W, W, W, W, W, W, W, W, W, W, W, W, W, W) -> W>(p)(a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15),
            _ => return None,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    unsafe extern "C" fn finalize(_: *mut c_void) {}
    unsafe extern "C" fn foreach(_: *mut c_void, _: O) {}

    #[test]
    fn only_registered_classes_are_c_classes() {
        let class = lean_register_external_class(finalize, foreach);
        let c = Obj::external_word(class as usize, 0);
        assert!(c_class(c.borrow().external_word().unwrap().0).is_some_and(|k| std::ptr::eq(k, class)));
        // A handle's kind word: its kind, owner and store id.
        let handle = Obj::external_word(1 | 3 << 8 | 5 << 32, 0);
        assert!(c_class(handle.borrow().external_word().unwrap().0).is_none());
        let host = Obj::external_word(73, 0);
        assert!(c_class(host.borrow().external_word().unwrap().0).is_none());
    }

    #[test]
    fn string_push_cold_grows_and_copies_shared() {
        unsafe {
            let s = Obj::<crate::view::Str>::string_of("hi");
            let shared = s.clone();
            let s = Obj::from_word(lean_string_push_cold(s.into_raw(), '!' as u32) as u64).cast::<crate::view::Str>();
            let s = Obj::from_word(lean_string_push_cold(s.into_raw(), 'λ' as u32) as u64).cast::<crate::view::Str>();
            assert_eq!(s.borrow().as_str(), "hi!λ");
            assert_eq!(shared.borrow().as_str(), "hi");
        }
    }

    #[cfg(not(miri))]
    #[test]
    fn cadical_in_process() {
        ensure_cadical_init();
        unsafe extern "C" {
            fn lean_cadical_signature(u: O) -> O;
            fn lean_cadical_solver_new() -> O;
            fn lean_cadical_solver_add(s: O, lit: u32) -> O;
            fn lean_cadical_solver_clause(s: O, lits: O) -> O;
            fn lean_cadical_solver_set(s: O, opt: O, val: u32) -> u8;
            fn lean_cadical_solver_get(s: O, opt: O) -> u32;
            fn lean_cadical_solver_solve(s: O) -> u8;
            fn lean_cadical_solver_val(s: O, lit: u32) -> u32;
        }
        unsafe {
            let sig = Obj::from_word(lean_cadical_signature(bx(0)) as u64).cast::<crate::view::Str>();
            assert!(sig.borrow().as_str().contains("cadical"), "unexpected CaDiCaL signature: {}", sig.borrow().as_str());

            let sp = lean_cadical_solver_new();
            let opt = Obj::<crate::view::Str>::string_of("quiet").into_raw();
            assert_eq!(lean_cadical_solver_set(sp, opt, 1), 1);
            assert_eq!(lean_cadical_solver_get(sp, opt) as i32, 1);
            drop(Obj::from_word(opt as u64));

            // Clause [1] via `add`, then [-1, 2] via `clause` (Array Int32) -> SAT with x1 = 1, x2 = 2.
            for lit in [1u32, 0] {
                let _ = Obj::from_word(lean_cadical_solver_add(sp, lit) as u64);
            }
            let clause = Obj::<Array<Any>>::array_of([Obj::scalar((-1i32) as u32 as usize), Obj::scalar(2)].into_iter()).into_raw();
            let _ = Obj::from_word(lean_cadical_solver_clause(sp, clause) as u64);
            drop(Obj::from_word(clause as u64));

            let status = lean_cadical_solver_solve(sp);
            assert_eq!(status, 0, "expected SolveResult.sat (0), got {status}");
            assert_eq!(lean_cadical_solver_val(sp, 1) as i32, 1);
            assert_eq!(lean_cadical_solver_val(sp, 2) as i32, 2);
            drop(Obj::from_word(sp as u64));
        }
    }
}
