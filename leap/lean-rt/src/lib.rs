//! Lean 4.35's runtime for leap: the object model, compacted `.olean`/`.ir` images, and an interpreter
//! of the IR stock Lean compiles meta code to (see `leap/META.md`).
pub mod calls;
pub mod capi;
pub mod containers;
pub mod externs;
pub mod interp;
pub mod load;
pub mod ir;
pub mod name;
pub mod native;
pub mod learned;
pub mod prepared;
pub mod images;
pub mod inline;
pub mod layout;
pub mod obj;
pub mod overrides;
pub mod ownership;
pub mod prog;
pub mod prims;
pub mod region;
pub(crate) mod segv;
pub mod tasks;
pub mod typed;
pub mod view;
pub mod views;
pub mod verified;
