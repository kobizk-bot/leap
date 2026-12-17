//! Lean's C runtime, as primitives of the interpreter.
pub mod array;
pub mod compacted;
pub mod io;
pub mod json;
pub mod llvm;
pub mod num;
pub mod string;
pub mod sys;
pub mod uv;

use crate::interp::{Host, Rt};

/// The runtime's externs ([`crate::externs`]).
pub fn register<H: Host>(rt: &mut Rt<H>) {
    crate::externs::register(rt);
}
