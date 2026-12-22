//! Lean's LLVM bindings (`library/llvm.cpp`) as stock builds them, without LLVM: the backend reports itself missing,
//! and every binding fails as stock's assertion does.
#![forbid(unsafe_code)]
use crate::interp::R;
use crate::obj::*;
use crate::typed::{Erased, Value};

fn unavailable<T>() -> R<T> {
    crate::interp::trap("Please build a version of Lean4 with -DLLVM=ON to invoke the LLVM backend function.")
}

crate::prim! {
    pub(crate) fn unavailable_erased_tobject_usize_usize_void__tagged(rt, _a0: Erased, _a1: Obj, _a2: usize, _a3: usize, _a4: Erased) -> Obj {
        unavailable()
    }
}
crate::prim! {
    pub(crate) fn unavailable_erased_tobject_usize_void__tagged(rt, _a0: Erased, _a1: Obj, _a2: usize, _a3: Erased) -> Obj {
        unavailable()
    }
}
crate::prim! {
    pub(crate) fn unavailable_erased_tobject_usize_void__usize(rt, _a0: Erased, _a1: Obj, _a2: usize, _a3: Erased) -> usize {
        unavailable()
    }
}
crate::prim! {
    pub(crate) fn unavailable_usize_bobject_void__usize(rt, _a0: usize, _a1: Ref, _a2: Erased) -> usize {
        unavailable()
    }
}
crate::prim! {
    pub(crate) fn unavailable_usize_object_object_void__usize(rt, _a0: usize, _a1: Obj, _a2: Obj, _a3: Erased) -> usize {
        unavailable()
    }
}
crate::prim! {
    pub(crate) fn unavailable_usize_u64_void__usize(rt, _a0: usize, _a1: u64, _a2: Erased) -> usize {
        unavailable()
    }
}
crate::prim! {
    pub(crate) fn unavailable_usize_usize_bobject_bobject_bobject_void__usize(rt, _a0: usize, _a1: usize, _a2: Ref, _a3: Ref, _a4: Ref, _a5: Erased) -> usize {
        unavailable()
    }
}
crate::prim! {
    pub(crate) fn unavailable_usize_usize_bobject_object_void__usize(rt, _a0: usize, _a1: usize, _a2: Ref, _a3: Obj, _a4: Erased) -> usize {
        unavailable()
    }
}
crate::prim! {
    pub(crate) fn unavailable_usize_usize_bobject_u8_void__usize(rt, _a0: usize, _a1: usize, _a2: Ref, _a3: u8, _a4: Erased) -> usize {
        unavailable()
    }
}
crate::prim! {
    pub(crate) fn unavailable_usize_usize_bobject_usize_void__usize(rt, _a0: usize, _a1: usize, _a2: Ref, _a3: usize, _a4: Erased) -> usize {
        unavailable()
    }
}
crate::prim! {
    pub(crate) fn unavailable_usize_usize_bobject_void__tagged(rt, _a0: usize, _a1: usize, _a2: Ref, _a3: Erased) -> Obj {
        unavailable()
    }
}
crate::prim! {
    pub(crate) fn unavailable_usize_usize_bobject_void__tobject(rt, _a0: usize, _a1: usize, _a2: Ref, _a3: Erased) -> Obj {
        unavailable()
    }
}
crate::prim! {
    pub(crate) fn unavailable_usize_usize_bobject_void__usize(rt, _a0: usize, _a1: usize, _a2: Ref, _a3: Erased) -> usize {
        unavailable()
    }
}
crate::prim! {
    pub(crate) fn unavailable_usize_usize_u64_u8_void__usize(rt, _a0: usize, _a1: usize, _a2: u64, _a3: u8, _a4: Erased) -> usize {
        unavailable()
    }
}
crate::prim! {
    pub(crate) fn unavailable_usize_usize_u64_usize_usize_object_void__usize(rt, _a0: usize, _a1: usize, _a2: u64, _a3: usize, _a4: usize, _a5: Obj, _a6: Erased) -> usize {
        unavailable()
    }
}
crate::prim! {
    pub(crate) fn unavailable_usize_usize_u64_usize_void__tagged(rt, _a0: usize, _a1: usize, _a2: u64, _a3: usize, _a4: Erased) -> Obj {
        unavailable()
    }
}
crate::prim! {
    pub(crate) fn unavailable_usize_usize_u64_void__tagged(rt, _a0: usize, _a1: usize, _a2: u64, _a3: Erased) -> Obj {
        unavailable()
    }
}
crate::prim! {
    pub(crate) fn unavailable_usize_usize_u64_void__usize(rt, _a0: usize, _a1: usize, _a2: u64, _a3: Erased) -> usize {
        unavailable()
    }
}
crate::prim! {
    pub(crate) fn unavailable_usize_usize_u8_void__tagged(rt, _a0: usize, _a1: usize, _a2: u8, _a3: Erased) -> Obj {
        unavailable()
    }
}
crate::prim! {
    pub(crate) fn unavailable_usize_usize_usize_bobject_u64_void__tagged(rt, _a0: usize, _a1: usize, _a2: usize, _a3: Ref, _a4: u64, _a5: Erased) -> Obj {
        unavailable()
    }
}
crate::prim! {
    pub(crate) fn unavailable_usize_usize_usize_object_void__usize(rt, _a0: usize, _a1: usize, _a2: usize, _a3: Obj, _a4: Erased) -> usize {
        unavailable()
    }
}
crate::prim! {
    pub(crate) fn unavailable_usize_usize_usize_usize_bobject_object_void__usize(rt, _a0: usize, _a1: usize, _a2: usize, _a3: usize, _a4: Ref, _a5: Obj, _a6: Erased) -> usize {
        unavailable()
    }
}
crate::prim! {
    pub(crate) fn unavailable_usize_usize_usize_usize_object_void__usize(rt, _a0: usize, _a1: usize, _a2: usize, _a3: usize, _a4: Obj, _a5: Erased) -> usize {
        unavailable()
    }
}
crate::prim! {
    pub(crate) fn unavailable_usize_usize_usize_usize_u64_void__usize(rt, _a0: usize, _a1: usize, _a2: usize, _a3: usize, _a4: u64, _a5: Erased) -> usize {
        unavailable()
    }
}
crate::prim! {
    pub(crate) fn unavailable_usize_usize_usize_usize_usize_void__usize(rt, _a0: usize, _a1: usize, _a2: usize, _a3: usize, _a4: usize, _a5: Erased) -> usize {
        unavailable()
    }
}
crate::prim! {
    pub(crate) fn unavailable_usize_usize_usize_usize_void__tagged(rt, _a0: usize, _a1: usize, _a2: usize, _a3: usize, _a4: Erased) -> Obj {
        unavailable()
    }
}
crate::prim! {
    pub(crate) fn unavailable_usize_usize_usize_void__tagged(rt, _a0: usize, _a1: usize, _a2: usize, _a3: Erased) -> Obj {
        unavailable()
    }
}
crate::prim! {
    pub(crate) fn unavailable_usize_usize_usize_void__usize(rt, _a0: usize, _a1: usize, _a2: usize, _a3: Erased) -> usize {
        unavailable()
    }
}
crate::prim! {
    pub(crate) fn unavailable_usize_usize_void__object(rt, _a0: usize, _a1: usize, _a2: Erased) -> Obj {
        unavailable()
    }
}
crate::prim! {
    pub(crate) fn unavailable_usize_usize_void__tagged(rt, _a0: usize, _a1: usize, _a2: Erased) -> Obj {
        unavailable()
    }
}
crate::prim! {
    pub(crate) fn unavailable_usize_usize_void__tobject(rt, _a0: usize, _a1: usize, _a2: Erased) -> Obj {
        unavailable()
    }
}
crate::prim! {
    pub(crate) fn unavailable_usize_usize_void__u64(rt, _a0: usize, _a1: usize, _a2: Erased) -> u64 {
        unavailable()
    }
}
crate::prim! {
    pub(crate) fn unavailable_usize_usize_void__u8(rt, _a0: usize, _a1: usize, _a2: Erased) -> u8 {
        unavailable()
    }
}
crate::prim! {
    pub(crate) fn unavailable_usize_usize_void__usize(rt, _a0: usize, _a1: usize, _a2: Erased) -> usize {
        unavailable()
    }
}
crate::prim! {
    pub(crate) fn unavailable_usize_void__usize(rt, _a0: usize, _a1: Erased) -> usize {
        unavailable()
    }
}
crate::prim! {
    pub(crate) fn unavailable_void__object(rt, _a0: Erased) -> Obj {
        unavailable()
    }
}
crate::prim! {
    pub(crate) fn unavailable_void__usize(rt, _a0: Erased) -> usize {
        unavailable()
    }
}
crate::prim! {
    /// `Lean.LLVM.llvmInitializeTargetInfo`: nothing to initialize.
    pub(crate) fn initialize_target_info(rt, _w: Erased) -> Obj {
        Ok(Obj::scalar(0))
    }
}
crate::prim! {
    /// `Lean.initLLVM`: the initializer of `Lean.Compiler.IR.EmitLLVM`, which has run with its module's.
    pub(crate) fn init_llvm(rt, _w: Erased) -> Obj<crate::view::IoResult<Any>> {
        Ok(Obj::<crate::view::IoResult<Any>>::ok(Obj::scalar(0)))
    }
}
crate::prim! {
    /// `Lean.emitLLVM (env modName filepath)`: Lean's `Lean.IR.emitLLVM`, through the bindings above.
    pub(crate) fn emit_llvm(rt, env: Obj, module: Obj, path: Obj, _w: Erased) -> Obj {
        rt.check_reader_side_effect()?;
        let f = rt.find_str("Lean.IR.emitLLVM").ok_or_else(|| crate::interp::Trap("Lean.IR.emitLLVM is not loaded".into()))?;
        rt.call_values(f, vec![Value::Obj(env), Value::Obj(module), Value::Obj(path), Value::Scalar(bx(0) as u64)])
    }
}
