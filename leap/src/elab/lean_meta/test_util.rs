//! Typed fixture builders and IR-vs-override comparison helpers for `lean_meta` unit tests.
#![forbid(unsafe_code)]
use lean_rt::interp::{Host, Kind, Own, Rt};
use lean_rt::obj::{Obj, ObjKind, Ref};
use lean_rt::typed::{Typed, Value};
use lean_rt::views as lean;

/// An empty `PersistentHashMap` root node (`Node.entries (Array.replicate 32 Entry.null)`).
pub(super) fn empty_phm() -> Obj {
    Obj::ctor(0, [Obj::array((0..32).map(|_| Obj::scalar(2)))], 0)
}

/// Disable any host override on `f` so calls run its Lean IR directly.
pub(super) fn force_ir<H: Host>(rt: &mut Rt<H>, f: u32) {
    rt.fns[f as usize].kind = Kind::Ir;
    rt.fns[f as usize].host = false;
}

/// Call `native` as the implementation of `f` on `args`, returning an owned object, restoring `f`'s kind afterwards.
pub(super) fn call_prim_obj<H: Host>(rt: &mut Rt<H>, f: u32, native: Typed<H>, args: Vec<Value>) -> Obj {
    let prev_kind = std::mem::replace(&mut rt.fns[f as usize].kind, Kind::prim(native.imp, Own::Typed(native.sig)));
    let prev_host = std::mem::replace(&mut rt.fns[f as usize].host, true);
    let out = rt.call_values(f, args).unwrap();
    rt.fns[f as usize].kind = prev_kind;
    rt.fns[f as usize].host = prev_host;
    out
}

/// Call `native` as the implementation of `f` on `args`, returning a scalar word, restoring `f`'s kind afterwards.
pub(super) fn call_prim_scalar<H: Host>(rt: &mut Rt<H>, f: u32, native: Typed<H>, args: Vec<Value>) -> u64 {
    let prev_kind = std::mem::replace(&mut rt.fns[f as usize].kind, Kind::prim(native.imp, Own::Typed(native.sig)));
    let prev_host = std::mem::replace(&mut rt.fns[f as usize].host, true);
    let out = rt.call_values_scalar(f, args).unwrap();
    rt.fns[f as usize].kind = prev_kind;
    rt.fns[f as usize].host = prev_host;
    out
}

/// Deep structural equality of plain Lean objects (scalars, ctors, arrays, closures, strings, big numbers).
pub(super) fn same_obj(a: Ref<'_>, b: Ref<'_>) -> bool {
    if a.same(b) {
        return true;
    }
    if a.is_scalar() || b.is_scalar() {
        return false;
    }
    match (a.object_kind(), b.object_kind()) {
        (ObjKind::Array, ObjKind::Array) => {
            a.array_size() == b.array_size()
                && (0..a.array_size()).all(|i| same_obj(a.array_get(i), b.array_get(i)))
        }
        (ObjKind::String, ObjKind::String) => a.bytes() == b.bytes(),
        (ObjKind::BigNum, ObjKind::BigNum) => a.big_number() == b.big_number(),
        (ObjKind::Closure, ObjKind::Closure) => {
            let (Some(ca), Some(cb)) = (a.closure(), b.closure()) else { return false };
            ca.fun_id() == cb.fun_id()
                && ca.arity() == cb.arity()
                && ca.fixed() == cb.fixed()
                && (0..ca.fixed()).all(|i| same_obj(ca.arg(i).unwrap(), cb.arg(i).unwrap()))
        }
        (ObjKind::Ctor(ta), ObjKind::Ctor(tb)) if ta == tb => {
            let n = a.num_objs();
            if n != b.num_objs() {
                return false;
            }
            if !(0..n).all(|i| same_obj(a.field(i), b.field(i))) {
                return false;
            }
            if ta == 0 && n == 5 {
                let bytes = if a.field(1).object_kind() == ObjKind::Array { 6 } else { 1 };
                for off in 0..bytes {
                    if a.scalar_field::<u8>(5, off) != b.scalar_field::<u8>(5, off) {
                        return false;
                    }
                }
            }
            true
        }
        _ => false,
    }
}

/// Build a Lean `Name` from dot-separated components, optionally overwriting its cached hash for collision tests.
pub(super) fn named_with_hash(name: &str, hash: Option<u64>) -> Obj {
    let mut n = Obj::<lean::Name>::of_str(name).erase();
    if let Some(h) = hash {
        n.set_scalar_field::<u64>(2, 0, h);
    }
    n
}
