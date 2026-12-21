//! References, thunks, tasks, `IO` and the rest of the runtime the meta code reaches.
//!
//! `IO` actions take the world token (an erased argument) and return `EST.Out.ok a` (tag 0) or
//! `EST.Out.error e` (tag 1);
//! `BaseIO` actions, which cannot fail, return their value directly.
#![forbid(unsafe_code)]
use crate::interp::{Host, R, Rt};
use crate::obj::*;
use crate::containers::{ByteArray, External, ExternalKind};
use crate::typed::Erased;
use crate::view::{Nat, Opt, Str};

#[path = "sharecommon.rs"]
mod sharecommon;

/// `EST.Out.ok v`, the result of an `IO`, `EIO` or `CoreM` primitive. A `BaseIO` primitive returns `v` itself (`Unit`
/// as `Obj::scalar(0)`): Lean would take the wrapper for its value.
pub fn io_ok(v: Obj) -> Obj {
    Obj::ctor(0, [v], 0)
}
pub fn io_error_msg(msg: &str) -> Obj {
    // `IO.Error.userError (msg : String)` is constructor 18 of `IO.Error`.
    Obj::ctor(1, [Obj::ctor(18, [Obj::string(msg)], 0)], 0)
}

/// Allocate a cell owned by this native invocation. Images and escaped cells have no owner.
pub(crate) fn cell<H: Host>(rt: &mut Rt<H>, tag: u8, value: Obj, function: Obj) -> Obj {
    Obj::new_cell_in(tag, value, function, *H::cell_context(rt))
}

/// A forced `Thunk` holding `value`, in no native context.
pub fn pure_thunk(value: Obj) -> Obj {
    Obj::new_cell_in(THUNK, value, Obj::scalar(0), 0)
}

/// Consume a value for storage in a cell that can outlive this native invocation.
pub(crate) fn stored<H: Host>(rt: &mut Rt<H>, target: Ref<'_>, value: Obj) -> R<Obj> {
    if target.object_kind() == ObjKind::Task { return retain_stored(rt, target.addr(), value, bx(0) as usize); }
    // A cell reachable from a cached global constant outlives every native invocation.
    if !target.is_persistent() && target.cell_context() == *H::cell_context(rt) { return Ok(value); }
    let previous = target.cell_value_addr();
    // An emptied cell (`ST.Ref.take`) replaces what was taken from it.
    let previous = if previous == 0 { rt.taken.remove(&target.addr()).unwrap_or(bx(0) as usize) } else { previous };
    let result = retain_stored(rt, target.addr(), value, previous);
    target.set_cell_context(ESCAPED_CONTEXT);
    result
}

/// Convert an owned value for storage outside its current native context.
fn retain_stored<H: Host>(rt: &mut Rt<H>, target: usize, value: Obj, previous: usize) -> R<Obj> {
    H::retain_cell_value(rt, target, value.borrow(), previous)
}

// `ST.Ref`: `(σ α : erased) (r : @& Ref) ... (world)`.
crate::prim! {
    pub(crate) fn ref_mk(rt, _s: Erased, _t: Erased, v: Obj, _w: Erased) -> Obj {
        let obj = cell(rt, REF, v, Obj::scalar(0));
        rt.note_ref_created(obj.borrow().addr());
        Ok(obj)
    }
}
crate::prim! {
    pub(crate) fn ref_get(rt, _s: Erased, _t: Erased, r: Ref, _w: Erased) -> Obj {
        if r.is_persistent() || r.is_shared_cell() {
            mark_impure();
        }
        Ok(r.read_ref_cell(false))
    }
}
crate::prim! {
    pub(crate) fn ref_put(rt, _s: Erased, _t: Erased, r: Ref, v: Obj, _w: Erased) -> Obj {
        ref_set(rt, r, v)?;
        Ok(Obj::scalar(0))
    }
}

/// Store an owned value with the same escaped-cell handling as `ST.Prim.Ref.put`.
pub fn ref_set<H: Host>(rt: &mut Rt<H>, reference: Ref<'_>, value: Obj) -> R<()> {
    rt.check_shared_ref_write(reference)?;
    mark_impure();
    rt.note_ref_before_write(reference);
    if reference.is_shared_cell() {
        let previous = rt.taken.remove(&reference.addr()).unwrap_or(bx(0) as usize);
        let value = retain_stored(rt, reference.addr(), value, previous)?;
        reference.put_shared_ref(value);
        return Ok(());
    }
    let value = stored(rt, reference, value)?;
    reference.set_local_ref(value);
    Ok(())
}
/// Replace a cell's value, transferring its previous reference to the caller.
pub fn swap_ref<H: Host>(rt: &mut Rt<H>, reference: Ref<'_>, value: Obj) -> R<Obj> {
    rt.check_shared_ref_write(reference)?;
    mark_impure();
    rt.note_ref_before_write(reference);
    if reference.is_shared_cell() {
        let previous = reference.read_ref_cell(false);
        let value = retain_stored(rt, reference.addr(), value, previous.borrow().addr())?;
        return Ok(reference.swap_shared_ref(value));
    }
    let value = stored(rt, reference, value)?;
    Ok(reference.swap_local_ref(value))
}

crate::prim! {
    pub(crate) fn ref_swap(rt, _s: Erased, _t: Erased, r: Ref, v: Obj, _w: Erased) -> Obj {
        swap_ref(rt, r, v)
    }
}
crate::prim! {
    pub(crate) fn ref_take(rt, _s: Erased, _t: Erased, r: Ref, _w: Erased) -> Obj {
        rt.check_shared_ref_write(r)?;
        mark_impure();
        rt.note_ref_before_write(r);
        let value = r.read_ref_cell(true);
        // A converted cell's next write replaces what this takes (`Ref.modify` takes, then puts).
        if r.is_shared_cell() || r.cell_context() == ESCAPED_CONTEXT {
            rt.taken.insert(r.addr(), value.borrow().addr());
        }
        Ok(value)
    }
}
crate::prim! {
    pub(crate) fn ref_ptr_eq(rt, _s: Erased, _t: Erased, r1: Ref, r2: Ref, _w: Erased) -> bool {
        Ok(r1.same(r2))
    }
}

// Thunks: the value, or null while the closure (taking `Unit`) has not run.
crate::prim! {
    pub(crate) fn thunk_mk(rt, _t: Erased, f: Obj) -> Obj {
        let context = *H::cell_context(rt);
        Ok(if rt.import_thunks { Obj::new_imported_thunk(f, context) } else { Obj::new_thunk_in(f, context) })
    }
}
crate::prim! {
    pub(crate) fn thunk_pure(rt, _t: Erased, v: Obj) -> Obj {
        Ok(cell(rt, THUNK, v, Obj::scalar(0)))
    }
}
pub fn thunk_force<H: Host>(rt: &mut Rt<H>, t: Ref<'_>) -> R<Obj> {
    mark_impure();
    if let Some(v) = t.thunk_value_owned() { return Ok(v); }
    if t.is_shared_cell() || t.is_task_shared_cell() || t.is_imported_thunk() {
        return force_shared_thunk(rt, t);
    }
    let f = t.thunk_take_local_closure();
    let v = rt.apply_obj::<Obj>(f, [Obj::scalar(0)])?;
    let v = stored(rt, t, v)?;
    Ok(t.thunk_set_local_value(v))
}

#[cold]
fn force_shared_thunk<H: Host>(rt: &mut Rt<H>, thunk: Ref<'_>) -> R<Obj> {
    loop {
        if let Some(v) = thunk.thunk_value_owned() { return Ok(v); }
        let shared = thunk.is_shared_cell();
        let local = shared && rt.reader_forces_locally(thunk)?;
        let function = if shared {
            let Some(f) = thunk.thunk_take_shared_closure() else {
                std::thread::yield_now();
                continue;
            };
            if local {
                // Release the slot before calling Lean. A nested force or
                // reference operation must never wait for this evaluation.
                thunk.thunk_restore_shared_closure(f.clone());
                let apply = |rt: &mut Rt<H>| rt.apply_obj::<Obj>(f, [Obj::scalar(0)]);
                return if thunk.is_imported_thunk() { rt.with_imported_thunks(apply) } else { apply(rt) };
            }
            f
        } else {
            thunk.thunk_take_local_closure()
        };
        // A shared thunk can be forced by any reader (Lean's lean_thunk_get_core).
        // Keep the closure for a retry if the application traps.
        let result = rt.initialize_shared(|rt| {
            let apply = |rt: &mut Rt<H>| rt.apply_obj::<Obj>(function.clone(), [Obj::scalar(0)]);
            let value = if thunk.is_imported_thunk() { rt.with_imported_thunks(apply) } else { apply(rt) }?;
            if shared { retain_stored(rt, thunk.addr(), value, bx(0) as usize) } else { stored(rt, thunk, value) }
        });
        let now_shared = thunk.is_shared_cell();
        match result {
            Ok(value) => return Ok(if now_shared {
                thunk.thunk_publish_shared_value(value)
            } else {
                thunk.thunk_set_local_value(value)
            }),
            Err(error) => {
                thunk.thunk_restore_closure(function);
                return Err(error);
            }
        }
    }
}
crate::prim! {
    pub(crate) fn thunk_get(rt, _t: Erased, t: Ref) -> Obj {
        thunk_force(rt, t)
    }
}

crate::prim! {
    /// `IO.getRandomBytes (n)`: deterministic bytes (they seed `IO.stdGenRef`), so that runs repeat.
    pub(crate) fn random_bytes(rt, n: usize, _w: Erased) -> Obj {
        let bytes: Vec<u8> = (0..n).map(|i| (i as u8).wrapping_mul(151).wrapping_add(17)).collect();
        Ok(io_ok(Obj::<ByteArray>::of_slice(&bytes).erase()))
    }
}
/// `f (u : Unit) : Nat`, a constant.
macro_rules! konst {
    ($(#[$m:meta])* $name:ident, $n:expr) => {
        crate::prim! {
            $(#[$m])*
            pub(crate) fn $name(rt, _u: Obj) -> Obj {
                Ok(Obj::<Nat>::of_u64($n).erase())
            }
        }
    };
}
konst!(
    /// The Lean version's numbers (`leap/lean-meta/lean-toolchain`).
    version_major, number(env!("LEAN_VERSION_MAJOR"))
);
konst!(version_minor, number(env!("LEAN_VERSION_MINOR")));
konst!(
    /// The patch version of a Lean release (X.Y.0), and the defaults of a Lean built without memory or heartbeat limits.
    zero_nat, 0
);
const _: () = assert!(number(env!("LEAN_VERSION_PATCH")) == 0, "Lean.version.patch is zero_nat");

/// The decimal number `s`, at compile time.
const fn number(s: &str) -> u64 {
    let (b, mut i, mut n) = (s.as_bytes(), 0, 0);
    while i < b.len() {
        n = n * 10 + (b[i] - b'0') as u64;
        i += 1;
    }
    n
}
konst!(closure_max_args, 16);
konst!(max_ctor_num_objs, 255);
konst!(max_ctor_scalars_size, 1023);
konst!(max_ctor_tag, 243);
konst!(
    /// `USize`'s and the platform's number of bits.
    word_bits, 64
);
crate::prim! {
    /// The default of a verbose Lean.
    pub(crate) fn true_(rt, _u: Obj) -> bool {
        Ok(true)
    }
}
// `IO`.
crate::prim! {
    pub(crate) fn heartbeats(rt, _w: Erased) -> Obj {
        Ok(Obj::<Nat>::of_u64(H::heartbeats(rt)).erase())
    }
}
crate::prim! {
    pub(crate) fn set_heartbeats(rt, n: Obj, _w: Erased) -> Obj {
        let n = n.borrow();
        H::set_heartbeats(rt, if n.is_scalar() { n.unbox() as u64 } else { u64::MAX });
        Ok(Obj::scalar(0))
    }
}
/// The clock shared with interpreted IO.monoNanosNow.
pub fn nanos() -> u64 {
    use std::sync::OnceLock;
    static START: OnceLock<std::time::Instant> = OnceLock::new();
    START.get_or_init(std::time::Instant::now).elapsed().as_nanos() as u64
}
crate::prim! {
    pub(crate) fn mono_nanos(rt, _w: Erased) -> Obj {
        Ok(Obj::<Nat>::of_u64(nanos()).erase())
    }
}
crate::prim! {
    pub(crate) fn mono_ms(rt, _w: Erased) -> Obj {
        Ok(Obj::<Nat>::of_u64(nanos() / 1_000_000).erase())
    }
}
crate::prim! {
    pub(crate) fn get_tid(rt, _w: Erased) -> u64 {
        Ok(0)
    }
}
crate::prim! {
    /// `panicCore [@& Inhabited α] (msg)`: `msg` on the standard error stream, the default value; with
    /// `setExitOnPanic`, `msg` on the process's standard error and the process ends.
    pub(crate) fn panic_fn(rt, _t: Erased, default: Ref, msg: Obj) -> Obj {
        rt.observe_str(msg.borrow().addr());
        if rt.io.exit_on_panic {
            eprintln!("{}", msg.borrow().str());
            std::process::exit(1);
        }
        super::io::eprintln(rt, msg.borrow().str())?;
        Ok(default.to_owned())
    }
}
crate::prim! {
    /// `dbgTrace (msg) (f)`: `msg` on the standard error stream, then `f ()`.
    pub(crate) fn dbg_trace(rt, _t: Erased, msg: Obj, f: Obj) -> Obj {
        rt.check_reader_side_effect()?;
        rt.observe_str(msg.borrow().addr());
        super::io::eprintln(rt, msg.borrow().str())?;
        rt.apply_obj(f, [Obj::scalar(0)])
    }
}
crate::prim! {
    /// `dbgTraceIfShared (s : @&) (a)`: `a`, after a message when it is shared.
    pub(crate) fn dbg_trace_if_shared(rt, _t: Erased, s: Ref, a: Obj) -> Obj {
        rt.check_reader_side_effect()?;
        if !a.borrow().is_scalar() && a.borrow().is_shared() {
            rt.observe_str(s.addr());
            super::io::eprintln(rt, &format!("shared RC {}", s.str()))?;
        }
        Ok(a)
    }
}
crate::prim! {
    pub(crate) fn dbg_stack_trace(rt, _t: Erased, f: Obj) -> Obj {
        rt.check_reader_side_effect()?;
        rt.apply_obj(f, [Obj::scalar(0)])
    }
}
crate::prim! {
    pub(crate) fn ptr_addr(rt, _t: Erased, a: Ref) -> usize {
        crate::obj::note_addr_use();
        Ok(a.addr())
    }
}
crate::prim! {
    pub(crate) fn share_common_quick(rt, _t: Erased, a: Ref) -> Obj {
        sharecommon::quick(a)
    }
}
crate::prim! {
    /// `ShareCommon.State.shareCommon (factory : @&) (s) (a)`.
    pub(crate) fn share_common_state(rt, _t: Erased, factory: Ref, s: Obj, a: Obj) -> Obj {
        sharecommon::state(rt, factory, s, a)
    }
}
crate::prim! {
    pub(crate) fn share_common_eq(rt, a: Ref, b: Ref) -> bool {
        rt.observe_str(a.addr());
        rt.observe_str(b.addr());
        Ok(a.share_eq(b))
    }
}
crate::prim! {
    pub(crate) fn share_common_hash(rt, a: Ref) -> u64 {
        rt.observe_str(a.addr());
        Ok(a.share_hash())
    }
}
crate::prim! {
    /// `Void.mk (x : Empty)`, which no value reaches.
    pub(crate) fn void_mk(rt, _t: Erased, _x: Obj) -> Erased {
        Ok(Erased)
    }
}
crate::prim! {
    pub(crate) fn name_eq(rt) for crate::overrides::NameBeq => (a, b) -> bool {
        Ok(crate::name::eq(a, b))
    }
}
crate::prim! {
    pub(crate) fn initializing(rt, _w: Erased) -> bool {
        Ok(rt.initializing > 0)
    }
}
crate::prim! {
    /// `false` (`isStage0`, `version.getIsRelease`, the platform tests).
    pub(crate) fn konst_false(rt, _u: Obj) -> bool {
        Ok(false)
    }
}
crate::prim! {
    pub(crate) fn githash(rt, _u: Obj) -> Obj {
        Ok(Obj::string(env!("LEAN_GITHASH")))
    }
}
crate::prim! {
    pub(crate) fn empty_string(rt, _u: Obj) -> Obj {
        Ok(Obj::string(""))
    }
}
crate::prim! {
    pub(crate) fn max_small_nat(rt, _u: Obj) -> Obj {
        Ok(Obj::scalar(super::num::MAX_SMALL_NAT as usize))
    }
}
crate::prim! {
    /// `Lean.profileit (category : @&) (opts : @&) (fn : Unit → α) (decl)`: run `fn`.
    pub(crate) fn profileit(rt, _t: Erased, category: Ref, _opts: Ref, f: Obj, _decl: Obj) -> Obj {
        let start = rt.categories.as_ref().map(|p| {
            let name = category.str().to_owned();
            (name, (p.clock)(), rt.meter.as_ref().map_or([0; 2], |m| m.totals()))
        });
        let result = rt.apply_obj(f, [Obj::scalar(0)]);
        if let Some((name, start, before)) = start {
            let after = rt.meter.as_ref().map_or([0; 2], |m| m.totals());
            let profile = rt.categories.as_mut().expect("category profile");
            let elapsed = (profile.clock)() - start;
            let total = profile.totals.entry(name).or_default();
            total[0] += 1;
            total[1] += elapsed;
            for i in 0..2 { total[i + 2] += after[i] - before[i]; }
        }
        result
    }
}
crate::prim! {
    /// `sorryAx`, which no run reaches.
    pub(crate) fn sorry(rt, _t: Erased, _synthetic: u8) -> Obj {
        crate::interp::trap("executed 'sorry'")
    }
}
crate::prim! {
    /// `isExclusiveUnsafe (a : @& α)`: whether `a` is a scalar or an object with a single reference (Lean 4.37 `lean.h`).
    pub(crate) fn is_exclusive_obj(rt, _t: Erased, a: Ref) -> bool {
        Ok(a.is_scalar() || !a.is_shared())
    }
}
crate::prim! {
    /// `isScalarObj (a : α)`: whether `a` is a boxed scalar.
    pub(crate) fn is_scalar_obj(rt, _t: Erased, a: Obj) -> bool {
        Ok(a.borrow().is_scalar())
    }
}

// `Runtime`: marks that tell Lean's runtime how a value is shared; one thread runs here.
crate::prim! {
    /// `Runtime.markMultiThreaded (a)`: share the value as for a scheduled task.
    pub(crate) fn mark_multi_threaded(rt, _t: Erased, a: Obj, _w: Erased) -> Obj {
        a.borrow().mark_task_shared();
        Ok(a)
    }
}
crate::prim! {
    /// `Runtime.markPersistent (a)`: `a`, never released.
    pub(crate) fn runtime_mark_persistent(rt, _t: Erased, a: Obj, _w: Erased) -> Obj {
        a.mark_persistent();
        Ok(a)
    }
}
crate::prim! {
    /// `Runtime.forget (a)`: `a` is never released.
    pub(crate) fn forget(rt, _t: Erased, a: Obj, _w: Erased) -> Obj {
        std::mem::forget(a);
        Ok(Obj::scalar(0))
    }
}
crate::prim! {
    /// `Runtime.hold (a : @&)`: keeps `a` alive until here.
    pub(crate) fn hold(rt, _t: Erased, _a: Ref, _w: Erased) -> Obj {
        Ok(Obj::scalar(0))
    }
}

// `Lean.Shell` and `System.Platform`: stock's build (Lean 4.35.0, release, x86-64 Linux, multi-threaded).
crate::prim! {
    pub(crate) fn konst_true(rt, _u: Obj) -> bool {
        Ok(true)
    }
}
crate::prim! {
    /// `Lean.Internal.enableDebug (tag : @&)`: the C++ code's debug tags, which a release build ignores.
    pub(crate) fn enable_debug(rt, _tag: Ref, _w: Erased) -> Obj {
        rt.check_reader_side_effect()?;
        Ok(Obj::scalar(0))
    }
}
crate::prim! {
    /// `Lean.Internal.setExitOnPanic (exit)`.
    pub(crate) fn set_exit_on_panic(rt, exit: u8, _w: Erased) -> Obj {
        rt.check_reader_side_effect()?;
        rt.io.exit_on_panic = exit != 0;
        Ok(Obj::scalar(0))
    }
}
crate::prim! {
    /// `Lean.Internal.setMaxHeartbeat`, `setMaxMemory` and `setThreadStackSize`: limits of stock's C++ kernel,
    /// allocator and threads, none of which runs here.
    pub(crate) fn set_runtime_limit(rt, _n: usize, _w: Erased) -> Obj {
        Ok(Obj::scalar(0))
    }
}
crate::prim! {
    /// `Lean.Internal.getBelieverTrustLevel`.
    pub(crate) fn believer_trust_level(rt, _u: Obj) -> u32 {
        Ok(1024)
    }
}
crate::prim! {
    /// `Lean.Internal.getOptionOverrides`: the options given on the command line, none.
    pub(crate) fn option_overrides(rt, _u: Obj) -> Obj {
        let empty = rt.find_str("Lean.Options.empty").ok_or_else(|| crate::interp::Trap("Lean.Options.empty is not loaded".into()))?;
        rt.call_values(empty, vec![])
    }
}
crate::prim! {
    /// `System.Platform.Internal.getHardwareConcurrency`: the processors online.
    pub(crate) fn hardware_concurrency(rt, _u: Obj) -> u32 {
        Ok(std::thread::available_parallelism().map_or(1, |n| n.get()) as u32)
    }
}
crate::prim! {
    /// `Lean.libUVVersionFn`.
    pub(crate) fn libuv_version(rt, _u: Obj) -> Obj {
        Ok(Obj::<Nat>::of_u64(leap_sys::uv::version() as u64).erase())
    }
}
crate::prim! {
    /// `getObjTagNat (x : @& α) : Nat`.
    pub(crate) fn obj_tag_nat(rt, _a: Erased, x: Ref) -> Obj<Nat> {
        Ok(Obj::of_u64(if x.is_scalar() { x.unbox() as u64 } else { x.tag() as u64 }))
    }
}
crate::prim! {
    /// `Lean.displayCumulativeProfilingTimes`: the times stock's C++ code accumulates, none here.
    pub(crate) fn display_cumulative_profiling_times(rt, _w: Erased) -> Obj {
        Ok(Obj::scalar(0))
    }
}
crate::prim! {
    /// `Lean.runModInitCore (sym : @&)`: whether the executable has module initializer `sym`, which runs; none here,
    /// so the initializers are interpreted.
    pub(crate) fn run_mod_init_core(rt, _sym: Ref, _w: Erased) -> Obj {
        rt.check_reader_side_effect()?;
        Ok(io_ok(Obj::scalar(0)))
    }
}
/// `f (u : Unit) : String`, a constant of stock's build.
macro_rules! konst_str {
    ($(#[$m:meta])* $name:ident, $s:expr) => {
        crate::prim! {
            $(#[$m])*
            pub(crate) fn $name(rt, _u: Obj) -> Obj {
                Ok(Obj::string($s))
            }
        }
    };
}
konst_str!(
    /// `System.Platform.getTarget`.
    platform_target, "x86_64-unknown-linux-gnu"
);
konst_str!(
    /// `Lean.Internal.getBuildType`.
    build_type, "Release"
);
konst_str!(
    /// `Lean.Compiler.FFI.getLeancExtraFlags`.
    leanc_extra_flags, " -fstack-clash-protection -ffp-contract=off -fdata-sections -ffunction-sections -fPIC -fvisibility=hidden"
);
konst_str!(
    /// `Lean.Compiler.FFI.getLeancInternalFlags`.
    leanc_internal_flags, "--sysroot ROOT -nostdinc -isystem ROOT/include/clang"
);
konst_str!(
    /// `Lean.Compiler.FFI.getBuiltinInternalLinkerFlags`.
    internal_linker_flags, "--sysroot ROOT -L ROOT/lib -L ROOT/lib/glibc -lc -lc_nonshared -Wl,--as-needed -l:ld.so -Wl,--no-as-needed -lpthread_nonshared -Wl,--as-needed -Wl,-Bstatic -lgmp -lunwind -luv -lssl -lcrypto -Wl,-Bdynamic -Wl,--no-as-needed -fuse-ld=lld"
);
crate::prim! {
    /// `Lean.Compiler.FFI.getBuiltinLinkerFlags (linkStatic)`.
    pub(crate) fn linker_flags(rt, link_static: u8) -> Obj {
        Ok(Obj::string(if link_static != 0 {
            "  -Wl,--start-group -lleancpp -lLean -Wl,--end-group -lStd -Wl,--start-group -lInit -lleanrt -Wl,--end-group -lcadical -Wl,-Bstatic -lc++ -lc++abi -Wl,-Bdynamic -lLake -lLeanExport -Wl,--as-needed -lgmp -luv -lssl -lcrypto -lpthread -ldl -lrt -Wl,--no-as-needed -Wl,--gc-sections -lm -ldl -pthread"
        } else {
            "  -lcadical -Wl,-Bstatic -lc++ -lc++abi -Wl,-Bdynamic -Wl,--as-needed -lLake_shared -Wl,--no-as-needed -Wl,-Bsymbolic -Wl,--as-needed -lgmp -luv -lssl -lcrypto -lpthread -ldl -lrt -Wl,--no-as-needed -Wl,--gc-sections -lm -ldl -pthread"
        }))
    }
}
konst!(
    /// `Lean.openSSLVersionFn`: OpenSSL 4.1.0's `OPENSSL_VERSION_NUMBER`.
    openssl_version, 0x4010_0000
);
konst!(
    /// `Lean.openSSLLinkedVersionFn`: OpenSSL 4.1.0's `OpenSSL_version_num()`.
    openssl_linked_version, 0x4010_0000
);

// `Lean.Dynlib`: shared libraries, loaded with `RTLD_GLOBAL` as stock loads them.
pub const K_DYNLIB: usize = 206;
pub const K_DYNLIB_SYMBOL: usize = 207;
pub(crate) use crate::capi::{Dynlib, DynlibSymbol};
impl ExternalKind for Dynlib {
    const KIND: usize = K_DYNLIB;
}
impl ExternalKind for DynlibSymbol {
    const KIND: usize = K_DYNLIB_SYMBOL;
}
crate::prim! {
    /// `Dynlib.load (path : @&)`.
    pub(crate) fn dynlib_load(rt, path: Ref<Str>, _w: Erased) -> Obj {
        rt.check_reader_side_effect()?;
        match Dynlib::load(path.as_str()) {
            Ok(lib) => Ok(io_ok(Obj::<External<Dynlib>>::new(lib).erase())),
            Err(e) => Ok(io_error_msg(&format!("error loading library, {e}"))),
        }
    }
}
crate::prim! {
    /// `Dynlib.get? (dynlib name : @&)`: the symbol, if the library has it.
    pub(crate) fn dynlib_get(rt, lib: Ref<External<Dynlib>>, name: Ref<Str>) -> Obj<Opt<Any>> {
        Ok(match lib.get().get(name.as_str()) {
            Some(sym) => Obj::some(Obj::<External<DynlibSymbol>>::new(sym).erase()),
            None => Obj::none(),
        })
    }
}
crate::prim! {
    /// `Dynlib.Symbol.runAsInit (sym : @&)`: a module initializer compiled against stock's C runtime, whose objects
    /// are not this runtime's.
    pub(crate) fn dynlib_run_as_init(rt, _lib: Ref, _sym: Ref, _w: Erased) -> Obj {
        crate::interp::trap("running a native module initializer of a shared library: it is compiled against stock Lean's C runtime")
    }
}
