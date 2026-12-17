//! The object layout: where each part of a Lean object lies, in bytes from the object's address. The runtime's
//! accessors (`obj`) and the native code `lean-native` emits read and write objects through these alone.
use crate::obj::Header;

/// The header ([`Header`]): the reference count, the byte size of a small constructor, `other` (a constructor's
/// object fields, other kinds' flags) and the tag.
pub const RC: u64 = 0;
pub const CS_SZ: u64 = 4;
pub const OTHER: u64 = 6;
pub const TAG: u64 = 7;
pub const HEADER: u64 = 8;

/// The header of a new object as one word.
pub const fn header_word(rc: i32, cs_sz: u16, other: u8, tag: u8) -> u64 {
    (rc as u32 as u64) | (cs_sz as u64) << 32 | (other as u64) << 48 | (tag as u64) << 56
}

/// A constructor's word `i`: its object fields, then its `USize` fields.
pub const fn ctor_word(i: u64) -> u64 {
    HEADER + 8 * i
}
/// A constructor's scalar at byte `off` past its first `n` words (the IR's `sproj[n, off]` and `sset`).
pub const fn ctor_scalar(n: u64, off: u64) -> u64 {
    HEADER + 8 * n + off
}

/// An array (`Array`) and a scalar array (`ByteArray`, `FloatArray`): the size, the capacity, then the elements.
pub const ARRAY_SIZE: u64 = 8;
pub const ARRAY_CAPACITY: u64 = 16;
pub const ARRAY_DATA: u64 = 24;

/// A string: the byte size with the terminator, the capacity, the length in characters, then the bytes.
pub const STRING_SIZE: u64 = 8;
pub const STRING_CAPACITY: u64 = 16;
pub const STRING_LENGTH: u64 = 24;
pub const STRING_DATA: u64 = 32;

/// A closure: the function, the arity and the number of fixed arguments (16 bits each), then the fixed arguments.
pub const CLOSURE_FUN: u64 = 8;
pub const CLOSURE_ARITY: u64 = 16;
pub const CLOSURE_FIXED: u64 = 18;
pub const CLOSURE_ARGS: u64 = 24;

/// A cell (a reference, promise, thunk or task): the value, the function, then the context.
pub const CELL_VALUE: u64 = 8;
pub const CELL_FUN: u64 = 16;
pub const CELL_CONTEXT: u64 = 24;

/// An external object: its kind and data; one that carries fields for native code also its tag plus one, then the
/// fields.
pub const EXTERNAL_KIND: u64 = 8;
pub const EXTERNAL_DATA: u64 = 16;
pub const EXTERNAL_TAG: u64 = 24;
pub const EXTERNAL_FIELDS: u64 = 32;

const _: () = {
    assert!(std::mem::offset_of!(Header, rc) as u64 == RC);
    assert!(std::mem::offset_of!(Header, cs_sz) as u64 == CS_SZ);
    assert!(std::mem::offset_of!(Header, other) as u64 == OTHER);
    assert!(std::mem::offset_of!(Header, tag) as u64 == TAG);
    assert!(std::mem::size_of::<Header>() as u64 == HEADER);
};
