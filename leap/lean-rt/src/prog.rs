//! The form a function body runs in: the decoded IR ([`Code`]) flattened into an array of operations.
//!
//! Blocks and join points become ranges of the array and jumps become operation indices; `case` becomes a table
//! from constructor tag to alternative. Argument lists live in a side array, a variable each, and so do join point
//! parameters; an erased argument is the frame's last variable, which holds the box of 0. Types are reduced to what the operations need: the scalar width of `sproj`, `sset`,
//! `box` and `unbox`, and literals are decided into their value word when flattened.
use crate::ir::*;
use crate::obj::*;

/// A case table entry for a tag no alternative covers.
pub const NONE: u32 = u32::MAX;

/// A scalar type's width: what `sproj`, `sset`, `box` and `unbox` read, write or allocate.
#[derive(serde::Serialize, serde::Deserialize, Clone, Copy, Debug, PartialEq)]
#[repr(u8)]
pub enum Sc {
    U8,
    U16,
    U32,
    U64,
    USize,
    Float,
    Float32,
    /// Not a scalar (an object, or erased): `box`/`unbox` are the identity.
    Obj,
}

pub fn sc(t: &Ty) -> Sc {
    match t {
        Ty::U8 => Sc::U8,
        Ty::U16 => Sc::U16,
        Ty::U32 => Sc::U32,
        Ty::U64 => Sc::U64,
        Ty::USize => Sc::USize,
        Ty::Float => Sc::Float,
        Ty::Float32 => Sc::Float32,
        _ => Sc::Obj,
    }
}

/// A primitive that runs inline in its common case, with the result and the reference counting of lean-rt's primitive
/// there: `Nat` operations on small numbers, fixed-width unsigned operations (of `bits` bits), `mixHash`, array reads
/// and updates, `ST.Ref` reads. Each mirrors the primitive of its name in `prims/`, and changes with it.
#[derive(serde::Serialize, serde::Deserialize, Clone, Copy, Debug, PartialEq)]
pub enum Bi {
    NatAdd,
    NatSub,
    NatMul,
    NatDiv,
    NatMod,
    NatLand,
    NatLor,
    NatXor,
    NatShr,
    NatEq,
    NatLt,
    NatLe,
    IntOfNat,
    IntNegSucc,
    IntNatAbs,
    IntNeg,
    IntDecNonneg,
    IntEq,
    IntLt,
    IntLe,
    IntAdd,
    IntSub,
    IntMul,
    NameEq,
    NameLt,
    NameCmp,
    NameLexCmp,
    NameLexLt,
    /// Lean's JSON string-body parser, consuming its accumulator and input cursor.
    JsonString,
    /// Lean's name constructors, consuming their parent and string or numeral.
    NameStr,
    NameNum,
    Add(u8),
    Sub(u8),
    Mul(u8),
    Land(u8),
    Lor(u8),
    Xor(u8),
    Shl(u8),
    Shr(u8),
    Eq(u8),
    Lt(u8),
    Le(u8),
    ToNat(u8),
    /// A conversion between unsigned widths: the low `bits` bits.
    Trunc(u8),
    MixHash,
    /// `Lean.Expr.data` of a constructor object: the `u64` Lean stored after its object fields when it built it, as
    /// the host's override of `Lean.Expr.data` reads it (its first branch); a handle goes to the override.
    ExprData,
    /// The low 32 bits of `Expr.data`, including native expression views.
    ExprHash,
    /// Whether a bit range in `Expr.data` is nonzero.
    ExprHas { shift: u8, width: u8 },
    ExprIs(u8),
    ExprIsAtomic,
    ExprIsAppOf,
    /// The head of an application spine, optionally stripping metadata.
    ExprAppFn { mdata: bool },
    ExprAppNumArgs { mdata: bool },
    ExprMkAppData,
    /// Lean's application constructor, with its computed data field.
    ExprApp,
    /// `Expr.cleanupAnnotations`, using the runtime's expression views.
    ExprCleanup,
    ArraySize,
    ArrayUSize,
    /// `Array.insertIdx.loop`: rotate the element at `j` into position `i`.
    ArrayInsert,
    /// `Array.getInternal` and `Array.uget` (owned element), their `Borrowed` forms, by a `Nat` or a `USize` index.
    Get { owned: bool, usize: bool },
    /// `Array.get!Internal` and `Array.get!InternalBorrowed`, in bounds.
    GetD { owned: bool },
    Push,
    /// `Array.set`, `Array.set!`, and `Array.setIfInBounds` (by a `Nat` index, in bounds) and `Array.uset` (by a `USize` index).
    Set { usize: bool },
    /// `Array.swap` and `Array.swapIfInBounds`.
    Swap,
    /// `ptrAddrUnsafe`: the address of its (borrowed) argument.
    PtrAddr,
    RefGet,
    RefTake,
    RefPut,
    RefSwap,
    /// `String.decEq`.
    StrEq,
    /// `String.append`.
    StrAppend,
    /// `String.push`.
    StrPush,
    /// `String.Pos.Raw.atEnd` / `String.Internal.atEnd`.
    StrAtEnd,
    /// `String.Pos.Raw.get`, `String.Internal.get`, `String.Pos.Raw.get'`, `String.decodeChar` (ASCII fast path).
    StrGet { has_proof: bool },
    /// `String.Pos.Raw.next`, `String.Internal.next`, `String.Pos.Raw.next'`, `String.Pos.next` (ASCII fast path).
    StrNext { has_proof: bool },
    /// `String.utf8ByteSize` (`string: true`) and `ByteArray.size` (`string: false`).
    BytesSize { string: bool },
    /// `String.getUTF8Byte`, `ByteArray.get`, and `ByteArray.uget`.
    ByteGet { string: bool, usize: bool },
    /// `UIntN.ofNat` / `USize.ofNat` on small naturals.
    OfNat(u8),
    /// `Lean.Expr.eqv` / `Lean.Expr.equal`: pointer equality and non-external hash inequality inline.
    ExprEqv,
}

impl Bi {
    /// Whether the primitive consumes its owned arguments itself (`Own::Decl`), as the inline form does.
    pub fn consumes(self) -> bool {
        matches!(self, Bi::Push | Bi::Set { .. } | Bi::Swap | Bi::ExprApp | Bi::ExprCleanup | Bi::ArrayInsert | Bi::NameStr | Bi::NameNum | Bi::JsonString | Bi::RefPut | Bi::RefSwap | Bi::ByteGet { string: true, .. } | Bi::IntOfNat | Bi::IntNegSucc | Bi::StrAppend | Bi::StrPush)
    }
    /// Whether it takes at most two arguments, kept directly in the operation instead of a side array.
    pub fn two_args(self) -> bool {
        !matches!(self, Bi::Get { .. } | Bi::GetD { .. } | Bi::Push | Bi::Set { .. } | Bi::Swap | Bi::RefGet | Bi::RefTake | Bi::RefPut | Bi::RefSwap | Bi::ArrayInsert | Bi::StrGet { has_proof: true } | Bi::StrNext { has_proof: true } | Bi::ByteGet { .. })
    }

    pub(crate) fn bool_args(self) -> Option<usize> {
        match self {
            Bi::ExprHas { .. } | Bi::ExprIs(_) | Bi::ExprIsAtomic | Bi::IntDecNonneg => Some(1),
            Bi::ExprIsAppOf => Some(2),
            Bi::NatEq | Bi::NatLt | Bi::NatLe | Bi::IntEq | Bi::IntLt | Bi::IntLe | Bi::NameEq | Bi::NameLt | Bi::NameLexLt | Bi::Eq(_) | Bi::Lt(_) | Bi::Le(_) | Bi::StrEq | Bi::StrAtEnd | Bi::ExprEqv => Some(2),
            _ => None,
        }
    }
}

impl Bi {
    /// Whether the form also runs in place of the host's replacement of its function: it mirrors the replacement's
    /// branch for plain Lean objects, and leaves external objects to the replacement. The interpreter and native code
    /// run exactly these forms for replaced functions.
    pub fn for_host(self) -> bool {
        matches!(self, Bi::ExprData | Bi::ExprMkAppData | Bi::ExprApp | Bi::ExprEqv | Bi::NameStr | Bi::NameNum | Bi::NameLt | Bi::NameCmp)
    }
}

/// The inline form of the primitive named `name`, if it has one.
pub fn builtin(name: &str) -> Option<Bi> {
    Some(match name {
        "Nat.add" => Bi::NatAdd,
        "Nat.sub" => Bi::NatSub,
        "Nat.mul" => Bi::NatMul,
        "Nat.div" => Bi::NatDiv,
        "Nat.mod" => Bi::NatMod,
        "Nat.land" => Bi::NatLand,
        "Nat.lor" => Bi::NatLor,
        "Nat.xor" => Bi::NatXor,
        "Nat.shiftRight" => Bi::NatShr,
        "Nat.decEq" | "Nat.beq" => Bi::NatEq,
        "Nat.decLt" | "Nat.blt" => Bi::NatLt,
        "Nat.decLe" | "Nat.ble" => Bi::NatLe,
        "Int.ofNat" => Bi::IntOfNat,
        "Int.negSucc" => Bi::IntNegSucc,
        "Int.natAbs" => Bi::IntNatAbs,
        "Int.neg" => Bi::IntNeg,
        "Int.decNonneg" => Bi::IntDecNonneg,
        "Int.decEq" => Bi::IntEq,
        "Int.decLt" => Bi::IntLt,
        "Int.decLe" => Bi::IntLe,
        "Int.add" => Bi::IntAdd,
        "Int.sub" => Bi::IntSub,
        "Int.mul" => Bi::IntMul,
        "Lean.Name.beq" => Bi::NameEq,
        "Lean.Name.quickLt" => Bi::NameLt,
        "_private.Lean.Data.Name.0.Lean.Name.quickCmpImpl" => Bi::NameCmp,
        "Lean.Name.str._override" => Bi::NameStr,
        "Lean.Name.num._override" => Bi::NameNum,
        "Array.size" => Bi::ArraySize,
        "Array.usize" => Bi::ArrayUSize,
        "mixHash" => Bi::MixHash,
        "Lean.Expr.data" => Bi::ExprData,
        "Lean.Expr.hash" | "Lean.ExprStructEq.hash" => Bi::ExprHash,
        "Lean.Expr.mkAppData" => Bi::ExprMkAppData,
        "Lean.Expr.app._override" => Bi::ExprApp,
        "Lean.Expr.cleanupAnnotations" => Bi::ExprCleanup,
        "Array.getInternal" => Bi::Get { owned: true, usize: false },
        "Array.getInternalBorrowed" => Bi::Get { owned: false, usize: false },
        "Array.uget" => Bi::Get { owned: true, usize: true },
        "Array.ugetBorrowed" => Bi::Get { owned: false, usize: true },
        "Array.get!Internal" => Bi::GetD { owned: true },
        "Array.get!InternalBorrowed" => Bi::GetD { owned: false },
        "Array.push" => Bi::Push,
        "Array.set" | "Array.set!" | "Array.setIfInBounds" => Bi::Set { usize: false },
        "Array.uset" => Bi::Set { usize: true },
        "Array.swap" | "Array.swapIfInBounds" => Bi::Swap,
        "ptrAddrUnsafe" => Bi::PtrAddr,
        "ST.Prim.Ref.get" => Bi::RefGet,
        "ST.Prim.Ref.take" => Bi::RefTake,
        "ST.Prim.Ref.put" => Bi::RefPut,
        "ST.Prim.Ref.swap" => Bi::RefSwap,
        "String.decEq" => Bi::StrEq,
        "String.append" => Bi::StrAppend,
        "String.push" => Bi::StrPush,
        "String.Pos.Raw.atEnd" | "String.Internal.atEnd" => Bi::StrAtEnd,
        "String.Pos.Raw.get" | "String.Internal.get" => Bi::StrGet { has_proof: false },
        "String.Pos.Raw.get'" | "String.decodeChar" => Bi::StrGet { has_proof: true },
        "String.Pos.Raw.next" | "String.Internal.next" => Bi::StrNext { has_proof: false },
        "String.Pos.Raw.next'" | "String.Pos.next" => Bi::StrNext { has_proof: true },
        "String.utf8ByteSize" => Bi::BytesSize { string: true },
        "ByteArray.size" => Bi::BytesSize { string: false },
        "String.getUTF8Byte" => Bi::ByteGet { string: true, usize: false },
        "ByteArray.get" => Bi::ByteGet { string: false, usize: false },
        "ByteArray.uget" => Bi::ByteGet { string: false, usize: true },
        "Lean.Expr.eqv" | "Lean.Expr.equal" => Bi::ExprEqv,
        _ => {
            let (t, op) = name.split_once('.')?;
            let bits = match t {
                "UInt8" => 8,
                "UInt16" => 16,
                "UInt32" => 32,
                "UInt64" | "USize" => 64,
                _ => return None,
            };
            match op {
                "add" => Bi::Add(bits),
                "sub" => Bi::Sub(bits),
                "mul" => Bi::Mul(bits),
                "land" => Bi::Land(bits),
                "lor" => Bi::Lor(bits),
                "xor" => Bi::Xor(bits),
                "shiftLeft" => Bi::Shl(bits),
                "shiftRight" => Bi::Shr(bits),
                "decEq" => Bi::Eq(bits),
                "decLt" => Bi::Lt(bits),
                "decLe" => Bi::Le(bits),
                "toNat" => Bi::ToNat(bits),
                "ofNat" | "ofNatLT" => Bi::OfNat(bits),
                "ofNat32" if t == "USize" => Bi::OfNat(64),
                "toUInt8" => Bi::Trunc(8),
                "toUInt16" => Bi::Trunc(16),
                "toUInt32" => Bi::Trunc(32),
                "toUInt64" | "toUSize" => Bi::Trunc(64),
                _ => return None,
            }
        }
    })
}

const MAX_SMALL_NAT: u64 = (usize::MAX >> 1) as u64;

/// `lean_expr_mk_app_data`: the computed data of `Expr.app f a`.
pub fn expr_app_data(f: u64, a: u64) -> u64 {
    let depth = (((f >> 32) & 255).max((a >> 32) & 255) + 1).min(255);
    let range = (f >> 44).max(a >> 44);
    let h = crate::name::mix_hash32(f as u32, a as u32) as u64;
    ((f | a) & (15 << 40)) | h | (depth << 32) | (range << 44)
}

/// `mk_nat_u64` where it gives a boxed scalar.
#[inline(always)]
fn small_nat(r: u64) -> Option<u64> {
    if r <= MAX_SMALL_NAT { Some(bx(r as usize) as u64) } else { None }
}

/// Fast path for the hottest pure scalar forms (`Nat`/word arithmetic and comparisons) without touching objects.
/// Returns `Some(result)` when `bi` was decided here (either `Some(value)` or `None` to fall back to the primitive),
/// or `None` when `bi` must be dispatched to [`eval_bi`].
#[inline(always)]
pub fn eval_bi_scalar_fast(bi: Bi, a: [u64; 2]) -> Option<Option<u64>> {
    let mask = |bits: u8, x: u64| if bits == 64 { x } else { x & ((1u64 << bits) - 1) };
    let nat2 = |a: [u64; 2]| {
        if a[0] & 1 == 1 && a[1] & 1 == 1 { Some((a[0] >> 1, a[1] >> 1)) } else { None }
    };
    Some(match bi {
        Bi::NatAdd => nat2(a).and_then(|(x, y)| x.checked_add(y)).and_then(small_nat),
        Bi::NatSub => nat2(a).and_then(|(x, y)| small_nat(x.saturating_sub(y))),
        Bi::NatEq => if a[0] & 1 == 1 || a[1] & 1 == 1 { Some((a[0] == a[1]) as u64) } else { None },
        Bi::NatLt => nat2(a).map(|(x, y)| (x < y) as u64),
        Bi::NatLe => nat2(a).map(|(x, y)| (x <= y) as u64),
        Bi::Add(b) => Some(mask(b, a[0].wrapping_add(a[1]))),
        Bi::Sub(b) => Some(mask(b, a[0].wrapping_sub(a[1]))),
        Bi::Eq(_) => Some((a[0] == a[1]) as u64),
        Bi::Lt(_) => Some((a[0] < a[1]) as u64),
        Bi::Le(_) => Some((a[0] <= a[1]) as u64),
        Bi::ToNat(_) => small_nat(a[0]),
        Bi::Trunc(b) => Some(mask(b, a[0])),
        Bi::OfNat(b) => if a[0] & 1 == 1 { Some(mask(b, a[0] >> 1)) } else { None },
        _ => return None,
    })
}

/// Fast path for the hottest Boolean forms in [`Op::BiCase`].
#[inline(always)]
pub fn eval_bi_bool_fast(bi: Bi, a: [u64; 2]) -> Option<Option<u64>> {
    let nat2 = |a: [u64; 2]| {
        if a[0] & 1 == 1 && a[1] & 1 == 1 { Some((a[0] >> 1, a[1] >> 1)) } else { None }
    };
    Some(match bi {
        Bi::NatEq => if a[0] & 1 == 1 || a[1] & 1 == 1 { Some((a[0] == a[1]) as u64) } else { None },
        Bi::NatLt => nat2(a).map(|(x, y)| (x < y) as u64),
        Bi::NatLe => nat2(a).map(|(x, y)| (x <= y) as u64),
        Bi::Eq(_) => Some((a[0] == a[1]) as u64),
        Bi::Lt(_) => Some((a[0] < a[1]) as u64),
        Bi::Le(_) => Some((a[0] <= a[1]) as u64),
        Bi::NameEq => {
            if a[0] == a[1] { Some(1) }
            else if (a[0] | a[1]) & 1 == 1 { Some(0) }
            else { return None }
        }
        _ => return None,
    })
}

/// The value of scalar form `bi` on its first two argument words `a`, where it runs inline; out of line so the
/// interpreter loop stays compact.
#[inline(never)]
pub fn eval_bi(bi: Bi, a: [u64; 2]) -> Option<u64> {
    let mask = |bits: u8, x: u64| if bits == 64 { x } else { x & ((1u64 << bits) - 1) };
    let nat2 = |a: [u64; 2]| {
        if a[0] & 1 == 1 && a[1] & 1 == 1 { Some((a[0] >> 1, a[1] >> 1)) } else { None }
    };
    match bi {
        Bi::NatAdd => nat2(a).and_then(|(x, y)| x.checked_add(y)).and_then(small_nat),
        Bi::NatSub => nat2(a).and_then(|(x, y)| small_nat(x.saturating_sub(y))),
        Bi::NatMul => nat2(a).and_then(|(x, y)| x.checked_mul(y)).and_then(small_nat),
        Bi::NatDiv => nat2(a).and_then(|(x, y)| small_nat(if y == 0 { 0 } else { x / y })),
        Bi::NatMod => nat2(a).and_then(|(x, y)| small_nat(if y == 0 { x } else { x % y })),
        Bi::NatLand => nat2(a).and_then(|(x, y)| small_nat(x & y)),
        Bi::NatLor => nat2(a).and_then(|(x, y)| small_nat(x | y)),
        Bi::NatXor => nat2(a).and_then(|(x, y)| small_nat(x ^ y)),
        Bi::NatShr => nat2(a).and_then(|(x, y)| small_nat(if y >= 64 { 0 } else { x >> y })),
        Bi::NatEq => {
            if a[0] & 1 == 1 || a[1] & 1 == 1 { Some((a[0] == a[1]) as u64) } else { None }
        }
        Bi::NatLt => {
            if (a[0] & a[1]) & 1 == 1 {
                Some((a[0] < a[1]) as u64)
            } else if (a[0] | a[1]) & 1 == 1 {
                Some(a[0] & 1)
            } else {
                None
            }
        }
        Bi::NatLe => {
            if (a[0] & a[1]) & 1 == 1 {
                Some((a[0] <= a[1]) as u64)
            } else if (a[0] | a[1]) & 1 == 1 {
                Some(a[0] & 1)
            } else {
                None
            }
        }
        Bi::IntOfNat => {
            if (a[0] & 1 == 0) || (a[0] >> 32) == 0 { Some(a[0]) } else { None }
        }
        Bi::IntNegSucc => {
            if (a[0] & 0xFFFF_FFFF_0000_0001) == 1 {
                Some(bx((!((a[0] >> 1) as i32)) as u32 as usize) as u64)
            } else {
                None
            }
        }
        Bi::IntNatAbs => {
            if a[0] & 1 == 1 {
                Some(bx(((a[0] >> 1) as u32 as i32).unsigned_abs() as usize) as u64)
            } else {
                None
            }
        }
        Bi::IntNeg => {
            if a[0] & 1 == 1 {
                ((a[0] >> 1) as u32 as i32).checked_neg().map(|r| bx(r as u32 as usize) as u64)
            } else {
                None
            }
        }
        Bi::IntDecNonneg => {
            if a[0] & 1 == 1 { Some(u64::from(((a[0] >> 1) as u32 as i32) >= 0)) } else { None }
        }
        Bi::IntEq => {
            if (a[0] | a[1]) & 1 == 1 { Some(u64::from(a[0] == a[1])) } else { None }
        }
        Bi::IntLt => {
            if (a[0] & a[1]) & 1 == 1 {
                Some(u64::from(((a[0] >> 1) as u32 as i32) < ((a[1] >> 1) as u32 as i32)))
            } else {
                None
            }
        }
        Bi::IntLe => {
            if (a[0] & a[1]) & 1 == 1 {
                Some(u64::from(((a[0] >> 1) as u32 as i32) <= ((a[1] >> 1) as u32 as i32)))
            } else {
                None
            }
        }
        Bi::IntAdd => {
            if (a[0] & a[1]) & 1 == 1 {
                ((a[0] >> 1) as u32 as i32).checked_add((a[1] >> 1) as u32 as i32).map(|r| bx(r as u32 as usize) as u64)
            } else {
                None
            }
        }
        Bi::IntSub => {
            if (a[0] & a[1]) & 1 == 1 {
                ((a[0] >> 1) as u32 as i32).checked_sub((a[1] >> 1) as u32 as i32).map(|r| bx(r as u32 as usize) as u64)
            } else {
                None
            }
        }
        Bi::IntMul => {
            if (a[0] & a[1]) & 1 == 1 {
                ((a[0] >> 1) as u32 as i32).checked_mul((a[1] >> 1) as u32 as i32).map(|r| bx(r as u32 as usize) as u64)
            } else {
                None
            }
        }
        Bi::NameEq | Bi::NameLt | Bi::NameCmp | Bi::NameLexLt | Bi::NameLexCmp
        | Bi::StrEq | Bi::StrAtEnd | Bi::StrGet { has_proof: false } | Bi::StrNext { has_proof: false }
        | Bi::BytesSize { .. } => {
            // SAFETY: builtin arguments are borrowed objects for the call.
            unsafe {
                match bi {
                    Bi::StrEq => {
                        if a[0] == a[1] { return Some(1); }
                        let (x, y): (Ref<'_, crate::view::Str>, Ref<'_, crate::view::Str>) = (Ref::from_word(a[0]).cast(), Ref::from_word(a[1]).cast());
                        Some(u64::from(x.bytes() == y.bytes()))
                    }
                    Bi::StrAtEnd => {
                        if a[1] & 1 == 0 { return Some(1); }
                        let s: Ref<'_, crate::view::Str> = Ref::from_word(a[0]).cast();
                        Some(u64::from((a[1] >> 1) as usize >= s.bytes().len()))
                    }
                    Bi::StrGet { .. } => {
                        if a[1] & 1 == 0 { return None; }
                        let s: Ref<'_, crate::view::Str> = Ref::from_word(a[0]).cast();
                        let b = s.bytes();
                        let i = (a[1] >> 1) as usize;
                        if i < b.len() && b[i] < 128 { Some(b[i] as u64) } else { None }
                    }
                    Bi::StrNext { .. } => {
                        if a[1] & 1 == 0 { return None; }
                        let s: Ref<'_, crate::view::Str> = Ref::from_word(a[0]).cast();
                        let b = s.bytes();
                        let i = (a[1] >> 1) as usize;
                        if i < b.len() && b[i] < 128 { small_nat((i + 1) as u64) } else { None }
                    }
                    Bi::BytesSize { string: true } => {
                        let s: Ref<'_, crate::view::Str> = Ref::from_word(a[0]).cast();
                        small_nat(s.bytes().len() as u64)
                    }
                    Bi::BytesSize { string: false } => {
                        let ba: Ref<'_, crate::containers::ByteArray> = Ref::from_word(a[0]).cast();
                        small_nat(ba.as_slice().len() as u64)
                    }
                    _ => {
                        let (x, y): (Ref<'_, crate::views::Name>, Ref<'_, crate::views::Name>) = (Ref::from_word(a[0]).cast(), Ref::from_word(a[1]).cast());
                        let code = |o: std::cmp::Ordering| match o {
                            std::cmp::Ordering::Less => 0,
                            std::cmp::Ordering::Equal => 1,
                            std::cmp::Ordering::Greater => 2,
                        };
                        Some(match bi {
                            Bi::NameEq => u64::from(crate::name::eq(x, y)),
                            Bi::NameLt => u64::from(crate::name::quick_cmp(x, y).is_lt()),
                            Bi::NameCmp => code(crate::name::quick_cmp(x, y)),
                            Bi::NameLexLt => u64::from(crate::name::cmp(x, y).is_lt()),
                            _ => code(crate::name::cmp(x, y)),
                        })
                    }
                }
            }
        }
        Bi::JsonString => {
            // SAFETY: the builtin's arguments, its accumulator and input, given owned.
            let (acc, input) = unsafe { (Obj::from_word(a[0]), Obj::from_word(a[1])) };
            Some(crate::prims::json::string_body(acc, input).into_raw() as u64)
        }
        Bi::NameStr | Bi::NameNum => {
            // SAFETY: the builtin hands over a `Name` and a `Str` or `Nat`.
            Some(unsafe {
                let p = Obj::from_word(a[0]).cast();
                let c = Obj::from_word(a[1]);
                if bi == Bi::NameStr { crate::name::str_node(p, c.cast()) } else { crate::name::num_node(p, c.cast()) }
            }.into_raw() as u64)
        }
        Bi::Add(b) => Some(mask(b, a[0].wrapping_add(a[1]))),
        Bi::Sub(b) => Some(mask(b, a[0].wrapping_sub(a[1]))),
        Bi::Mul(b) => Some(mask(b, a[0].wrapping_mul(a[1]))),
        Bi::Land(b) => Some(mask(b, a[0] & a[1])),
        Bi::Lor(b) => Some(mask(b, a[0] | a[1])),
        Bi::Xor(b) => Some(mask(b, a[0] ^ a[1])),
        Bi::Shl(b) => Some(mask(b, a[0] << (a[1] % b as u64) as u32)),
        Bi::Shr(b) => Some(mask(b, a[0] >> (a[1] % b as u64))),
        Bi::Eq(_) => Some((a[0] == a[1]) as u64),
        Bi::Lt(_) => Some((a[0] < a[1]) as u64),
        Bi::Le(_) => Some((a[0] <= a[1]) as u64),
        Bi::ToNat(_) => small_nat(a[0]),
        Bi::Trunc(b) => Some(mask(b, a[0])),
        Bi::OfNat(b) => if a[0] & 1 == 1 { Some(mask(b, a[0] >> 1)) } else { None },
        Bi::MixHash => Some(crate::name::mix_hash(a[0], a[1])),
        Bi::PtrAddr => {
            crate::obj::note_addr_use();
            Some(a[1])
        }
        Bi::ExprData | Bi::ExprHash | Bi::ExprEqv => {
            if bi == Bi::ExprEqv && a[0] == a[1] {
                return Some(1);
            }
            // SAFETY: Lean `Expr` object(s) borrowed for the call; external handles return `None` to dispatch to the host override.
            let (r, p) = unsafe { (Ref::from_word(a[0]), if bi == Bi::ExprEqv { Some(Ref::from_word(a[1])) } else { None }) };
            if let Some(p) = p {
                if !r.is_external() && !p.is_external() {
                    let d0 = r.scalar_field::<u64>(r.num_objs(), 0);
                    let d1 = p.scalar_field::<u64>(p.num_objs(), 0);
                    if d0 as u32 != d1 as u32 { return Some(0); }
                }
                None
            } else {
                (!r.is_external()).then(|| {
                    let data = r.scalar_field::<u64>(r.num_objs(), 0);
                    if bi == Bi::ExprHash { data as u32 as u64 } else { data }
                })
            }
        }
        Bi::ExprMkAppData => Some(expr_app_data(a[0], a[1])),
        Bi::ArraySize | Bi::ArrayUSize => {
            // SAFETY: an `Array` object borrowed for the call.
            let n = unsafe { Ref::from_word(a[1]) }.array_size();
            Some(if bi == Bi::ArraySize { bx(n) as u64 } else { n as u64 })
        }
        _ => unreachable!("{bi:?} is not a scalar inline form"),
    }
}

/// The value of array or reference form `bi` on argument words `a`, where it runs inline; out of line, so as not to
/// weigh on the interpreter's loop.
#[inline(never)]
pub fn eval_bi_obj(bi: Bi, a: &[u64]) -> Option<u64> {
    match bi {
        Bi::Get { owned, usize } => {
            let i = if usize { a[2] as usize } else { (a[2] >> 1) as usize };
            // SAFETY: an in-bounds `Array` read; `owned` retains a reference for the caller.
            let x = unsafe { Ref::from_word(a[1]) }.array_get(i);
            Some(if owned { x.to_owned().into_raw() as u64 } else { x.addr() as u64 })
        }
        Bi::GetD { owned } => {
            let i = if a[3] & 1 == 1 { (a[3] >> 1) as usize } else { usize::MAX };
            // SAFETY: an `Array` object borrowed for the call.
            let arr = unsafe { Ref::from_word(a[2]) };
            if i < arr.array_size() {
                let x = arr.array_get(i);
                Some(if owned { x.to_owned().into_raw() as u64 } else { x.addr() as u64 })
            } else {
                // Both `Array.get!Internal` and `Array.get!InternalBorrowed` report the panic: the primitive's path.
                None
            }
        }
        Bi::Push => {
            let (arr, v): (Obj<crate::view::Array<Any>>, Obj) = unsafe { (Obj::from_word(a[1]).cast(), Obj::from_word(a[2])) };
            Some(arr.push(v).into_raw() as u64)
        }
        Bi::Set { usize } => {
            let i = if usize {
                a[2] as usize
            } else if a[2] & 1 == 1 {
                (a[2] >> 1) as usize
            } else {
                return None;
            };
            // SAFETY: `a[1]` is an owned `Array` and `a[3]` is an owned element; check bounds before taking ownership
            // so out-of-bounds falls back to the callee (preserving `Array.set!`'s panic message) without dropping them.
            unsafe {
                if !usize && i >= Ref::from_word(a[1]).array_size() {
                    return None;
                }
                let (arr, v): (Obj<crate::view::Array<Any>>, Obj) = (Obj::from_word(a[1]).cast(), Obj::from_word(a[3]));
                Some(arr.set(i, v).into_raw() as u64)
            }
        }
        Bi::Swap => {
            if a[2] & 1 == 0 || a[3] & 1 == 0 {
                return None;
            }
            let arr: Obj<crate::view::Array<Any>> = unsafe { Obj::from_word(a[1]).cast() };
            Some(arr.swap((a[2] >> 1) as usize, (a[3] >> 1) as usize).into_raw() as u64)
        }
        Bi::ArrayInsert => {
            if a[0] & 1 == 0 || a[2] & 1 == 0 { return None; }
            let (i, j) = ((a[0] >> 1) as usize, (a[2] >> 1) as usize);
            if i >= j { return Some(a[1]); }
            // SAFETY: `a[1]` is an owned array; if `j` is out of bounds we hand it back untouched via `into_raw`.
            let arr: Obj<crate::view::Array<Any>> = unsafe { Obj::from_word(a[1]).cast() };
            if j >= arr.borrow().len() {
                let _ = arr.into_raw();
                return None;
            }
            Some(arr.rotate_insert(i, j).into_raw() as u64)
        }
        Bi::RefGet | Bi::RefTake | Bi::StrGet { has_proof: true } | Bi::StrNext { has_proof: true } | Bi::ByteGet { .. } => {
            // SAFETY: builtin arguments are valid Lean objects for the call.
            unsafe {
                match bi {
                    Bi::RefGet => Some(Ref::from_word(a[2]).read_ref_cell(false).into_raw() as u64),
                    Bi::RefTake => {
                        let reference = Ref::from_word(a[2]);
                        if crate::interp::ref_undo_watching()
                            || (reference.is_shared_cell() && crate::interp::ref_cross_runtime()) {
                            return None;
                        }
                        Some(reference.read_ref_cell(true).into_raw() as u64)
                    }
                    Bi::StrGet { .. } => {
                        if a[1] & 1 == 0 { return None; }
                        let s: Ref<'_, crate::view::Str> = Ref::from_word(a[0]).cast();
                        let b = s.bytes();
                        let i = (a[1] >> 1) as usize;
                        if i < b.len() && b[i] < 128 { Some(b[i] as u64) } else { None }
                    }
                    Bi::StrNext { .. } => {
                        if a[1] & 1 == 0 { return None; }
                        let s: Ref<'_, crate::view::Str> = Ref::from_word(a[0]).cast();
                        let b = s.bytes();
                        let i = (a[1] >> 1) as usize;
                        if i < b.len() && b[i] < 128 { small_nat((i + 1) as u64) } else { None }
                    }
                    Bi::ByteGet { string: true, .. } => {
                        // `String.getUTF8Byte` consumes `p` (a[1]); scalars need no drop, big nats fall back.
                        if a[1] & 1 == 0 { return None; }
                        let s: Ref<'_, crate::view::Str> = Ref::from_word(a[0]).cast();
                        let b = s.bytes();
                        let i = (a[1] >> 1) as usize;
                        if i < b.len() { Some(b[i] as u64) } else { None }
                    }
                    Bi::ByteGet { string: false, usize } => {
                        let i = if usize { a[1] as usize } else if a[1] & 1 == 1 { (a[1] >> 1) as usize } else { return None };
                        let ba: Ref<'_, crate::containers::ByteArray> = Ref::from_word(a[0]).cast();
                        let b = ba.as_slice();
                        if i < b.len() { Some(b[i] as u64) } else { None }
                    }
                    _ => unreachable!(),
                }
            }
        }
        Bi::RefPut | Bi::RefSwap => None,
        _ => unreachable!("{bi:?} is a scalar inline form"),
    }
}

/// Full-width fallback for operations whose variable indices, counts, or constructor metadata exceed compact [`Op`]
/// limits (`u16` / `u8`). Empty for typical Lean functions.
#[derive(serde::Serialize, serde::Deserialize, Clone, Copy, Debug)]
pub enum WideOp {
    Ctor { x: u32, cidx: u32, size: u32, scalar: u32, a: u32 },
    CtorRet { cidx: u32, size: u32, scalar: u32, a: u32 },
    Reset { x: u32, n: u32, y: u32 },
    Reuse { x: u32, y: u32, cidx: u32, size: u32, scalar: u32, upd: bool, a: u32 },
    Proj { x: u32, i: u32, y: u32 },
    UProj { x: u32, i: u32, y: u32 },
    SProj { x: u32, n: u32, off: u32, y: u32, sc: Sc },
    Fap { x: u32, f: u32, a: u32, n: u32 },
    Pap { x: u32, f: u32, a: u32, n: u32 },
    Ap { x: u32, c: u32, a: u32, n: u32 },
    Tail { f: u32, a: u32, n: u32 },
    TailAp { c: u32, a: u32, n: u32 },
    Box { x: u32, y: u32, sc: Sc },
    Unbox { x: u32, y: u32, sc: Sc },
    Val { x: u32, v: u64 },
    Constant { x: u32, f: u32 },
    IsShared { x: u32, y: u32 },
    Set { x: u32, i: u32, y: u32 },
    SetTag { x: u32, c: u32 },
    USet { x: u32, i: u32, y: u32 },
    SSet { x: u32, n: u32, off: u32, y: u32, sc: Sc },
    Inc { x: u32, n: u32 },
    Incs { a: u32, n: u32 },
    Dec { x: u32 },
    Decs { a: u32, n: u32 },
    Del { x: u32 },
    Ret { y: u32 },
    Jmp { to: u32, a: u32, n: u32 },
    Case { y: u32, t: u32, len: u32 },
    CaseU { y: u32, t: u32, len: u32 },
    Bi { x: u32, bi: Bi, a: u32, n: u32, f: u32 },
    TailSelf { a: u32, n: u32 },
}

/// A compact 16-byte operation. `x` is the variable defined or updated, `a` the start of an argument list of `n` in
/// [`Prog::args`]. Operands exceeding compact limits spill to [`Op::Wide`].
#[derive(serde::Serialize, serde::Deserialize, Clone, Copy, Debug)]
pub enum Op {
    /// A constructor with fields: `cidx`, object fields `size`, scalar area `scalar` bytes.
    Ctor { x: u16, cidx: u8, size: u8, scalar: u16, a: u32 },
    /// A 1-object-field constructor with no scalar bytes.
    Ctor1 { x: u16, y0: u16, cidx: u8 },
    /// A 2-object-field constructor with no scalar bytes.
    Ctor2 { x: u16, y0: u16, y1: u16, cidx: u8 },
    /// Allocate a constructor and return it immediately.
    CtorRet { cidx: u8, size: u8, scalar: u16, a: u32 },
    /// Allocate a 1-object-field constructor with no scalar bytes and return it immediately.
    CtorRet1 { y0: u16, cidx: u8 },
    /// Allocate a 2-object-field constructor with no scalar bytes and return it immediately.
    CtorRet2 { y0: u16, y1: u16, cidx: u8 },
    Reset { x: u16, n: u16, y: u16 },
    Reuse { x: u16, y: u16, cidx: u8, size: u8, upd: bool, scalar: u16, a: u32 },
    Proj { x: u16, i: u16, y: u16 },
    /// Two consecutive borrowed projections, evaluated in order.
    ProjPair { first: [u16; 3], second: [u16; 3] },
    UProj { x: u16, i: u16, y: u16 },
    SProj { x: u16, n: u16, off: u16, y: u16, sc: Sc },
    Fap { x: u16, n: u16, f: u32, a: u32 },
    Pap { x: u16, n: u16, f: u32, a: u32 },
    Ap { x: u16, c: u16, n: u16, a: u32 },
    Box { x: u16, y: u16, sc: Sc },
    Unbox { x: u16, y: u16, sc: Sc },
    /// A value known when flattened: a literal, or a constructor without fields.
    Val { x: u16, v: u64 },
    /// A nullary call: cached IR constants are read directly; unresolved or native functions are invoked.
    Constant { x: u16, f: u32 },
    /// Two consecutive small (non-pointer, `<= u32::MAX`) constant assignments.
    ValPair { x: u16, y: u16, first: u32, second: u32 },
    /// Return a literal or constructor without fields directly.
    ValRet { v: u64 },
    IsShared { x: u16, y: u16 },
    /// Compute `isShared` and branch directly on its Boolean result, keeping the result variable live.
    SharedCase { x: u16, y: u16, t0: u32, t1: u32 },
    Set { x: u16, i: u16, y: u16 },
    SetTag { x: u16, c: u8 },
    USet { x: u16, i: u16, y: u16 },
    SSet { x: u16, n: u16, off: u16, y: u16, sc: Sc },
    Inc { x: u16, n: u16 },
    /// `inc` of two variables without touching `args`.
    Inc2 { x0: u16, n0: u16, x1: u16, n1: u16 },
    /// `inc` of the `n` pairs (variable, count) from `a`.
    Incs { a: u32, n: u16 },
    /// `proj` and `inc` of the result.
    ProjInc { x: u16, i: u16, y: u16, n: u16 },
    /// `proj`, `inc` of the result and `dec` of the source constructor.
    TakeProj { x: u16, i: u16, y: u16, n: u16 },
    Dec { x: u16 },
    /// `dec` of two variables without touching `args`.
    Dec2 { x0: u16, x1: u16 },
    /// `dec` of three variables without touching `args`.
    Dec3 { x0: u16, x1: u16, x2: u16 },
    /// `dec` of the `n` variables from `a`.
    Decs { a: u32, n: u16 },
    Del { x: u16 },
    Ret { y: u16 },
    /// Continue at `to` without moving arguments.
    Jump { to: u32 },
    /// Assign one join-point parameter, then continue at `to`.
    MoveJump { to: u32, x: u16, y: u16 },
    /// Assign two join-point parameters without touching `args`, then continue at `to`.
    Move2Jump { to: u32, x0: u16, y0: u16, x1: u16, y1: u16 },
    /// Assign the jump's `n` destination/source pairs from `args[a..]`, then continue at `to`.
    Jmp { to: u32, a: u32, n: u16 },
    /// Continue at `tables[t + tag]`, `tables[t + len]` for a tag past the table (`NONE`: no alternative).
    Case { y: u16, len: u16, t: u32 },
    /// `case` on an object with `len == 1`: tag 0 goes to `t0`, any other tag goes to `def`.
    Case1 { y: u16, t0: u32, def: u32 },
    /// Exhaustive 2-way `case` on an object: tag 0 goes to `t0`, tag 1 goes to `t1`.
    Case2 { y: u16, t0: u32, t1: u32 },
    /// `case` on a scalar.
    CaseU { y: u16, len: u16, t: u32 },
    /// `case` on a scalar with `len == 1`: 0 goes to `t0`, any other value goes to `def`.
    Case1U { y: u16, t0: u32, def: u32 },
    /// Exhaustive 2-way `case` on a scalar: 0 goes to `t0`, 1 goes to `t1`.
    Case2U { y: u16, t0: u32, t1: u32 },
    /// A call of primitive `f` that runs inline when its arguments allow ([`Bi`]), and as a call otherwise.
    Bi { x: u16, n: u8, bi: Bi, f: u32, a: u32 },
    /// A reference read or take, with its cell variable directly in the operation.
    RefRead { x: u16, reference: u16, take: bool, n: u8, f: u32, a: u32 },
    /// A reference write through the host's escaped-value retention path (`reference = args[a+2]`, `value = args[a+3]`).
    RefWrite { x: u16, swap: bool, f: u32, a: u32 },
    /// An array read with its argument variables kept directly in the operation (`flags`: bit 0 `owned`, bit 1 `usize`).
    ArrayGet { x: u16, erased: u16, array: u16, index: u16, flags: u8, f: u32 },
    /// An operation with its `n` arguments `y` and `z` (`y` again for one argument).
    Bi2 { x: u16, y: u16, z: u16, n: u8, bi: Bi, f: u32 },
    /// A Boolean operation followed by its case dispatch (`tables[t..t+3] = [t0, t1, f]`); the Boolean stays in `x`.
    BiCase { x: u16, y: u16, z: u16, bi: Bi, t: u32 },
    /// A call of the function itself in tail position: apply the destination/source pairs and start over.
    TailSelf { a: u32, n: u16 },
    /// A call followed immediately by returning its result.
    Tail { f: u32, a: u32, n: u16 },
    Unreachable,
    /// A closure application whose result is returned directly.
    TailAp { c: u16, n: u16, a: u32 },
    /// Retain a value before a direct call.
    IncFap { x: u16, value: u16, count: u8, n: u8, f: u32, a: u32 },
    /// Load a small literal into `z`, add it to `y` at word width, then move the self call's arguments (`args[a + 2*n] = f`).
    TailAdd { x: u16, y: u16, z: u16, step: u16, n: u8, a: u32 },
    /// Index into [`Prog::wide`] for an operation whose operands exceeded compact limits.
    Wide { idx: u32 },
}

const _: () = assert!(std::mem::size_of::<Op>() == 16);

/// A flattened function body.
pub struct Prog {
    pub ops: Vec<Op>,
    pub args: Vec<u32>,
    /// Operation indices into `ops` for case alternatives; [`NONE`] denotes a missing alternative.
    pub tables: Vec<u32>,
    /// Full-width fallback operations referenced by [`Op::Wide`].
    pub wide: Vec<WideOp>,
    /// The frame size: one more than the largest variable index, and the variable of erased arguments.
    pub nvars: u32,
    /// The number of parameters, which are the first variables, in order.
    pub np: u32,
    /// Whether an argument is erased: the frame's last variable then holds the box of 0.
    pub erased: bool,
}

#[inline(always)]
fn u16_opt(v: u32) -> Option<u16> { u16::try_from(v).ok() }
#[inline(always)]
fn u8_opt(v: u32) -> Option<u8> { u8::try_from(v).ok() }

struct Fl<'a> {
    f: u32,
    /// The inline form of a call of each function, if any.
    bi: &'a dyn Fn(u32) -> Option<Bi>,
    code: &'a Code,
    p: Prog,
    tables: Vec<u32>,
    /// The start of each join point, once emitted.
    jp_at: Vec<u32>,
}

impl Fl<'_> {
    fn arg(&mut self, a: &Arg) {
        self.p.args.push(match a {
            Arg::Var(v) => *v,
            Arg::Erased => {
                self.p.erased = true;
                self.code.nvars + 1
            }
        });
    }
    fn args(&mut self, a: &[Arg]) -> u32 {
        let s = self.p.args.len() as u32;
        for a in a {
            self.arg(a);
        }
        s
    }
    fn op(&mut self, o: Op) -> u32 {
        self.p.ops.push(o);
        self.p.ops.len() as u32 - 1
    }
    fn wide(&mut self, w: WideOp) -> Op {
        let idx = self.p.wide.len() as u32;
        self.p.wide.push(w);
        Op::Wide { idx }
    }

    /// Emit block `b` at the end of the operations, the blocks it branches to after it; its start.
    fn block(&mut self, b: &Block) -> u32 {
        let start = self.p.ops.len() as u32;
        let n = b.instrs.len();
        // An inlined function can forward its result through a return-only join point.
        let returned = match &*b.term {
            Term::Ret(a) => Some(a),
            Term::Jmp(j, args) => {
                let jp = &self.code.jps[*j as usize];
                if jp.body.instrs.is_empty() {
                    match &*jp.body.term {
                        Term::Ret(Arg::Var(v)) => jp.params.iter().position(|p| p.x == *v).map(|i| &args[i]),
                        Term::Ret(a @ Arg::Erased) => Some(a),
                        _ => None,
                    }
                } else { None }
            }
            _ => None,
        };
        for (k, ins) in b.instrs.iter().enumerate() {
            match ins {
                Instr::VDecl(x, ty, e) => {
                    if let Expr::Fap(g, ys) = e
                        && *g == self.f
                        && k + 1 == n
                        && matches!(returned, Some(Arg::Var(r)) if r == x)
                    {
                        let (a, n) = self.moves(ys.iter().enumerate().map(|(i, y)| (i as u32, y)));
                        // A loop's index update and back edge must belong to this same block.
                        if let [.., Op::Val { x: lit, v }, Op::Bi2 { x, bi: Bi::Add(64), y, z, n: 2, f }] =
                            self.p.ops[start as usize..]
                            && lit == z
                            && let Ok(step) = u16::try_from(v)
                            && let Ok(n8) = u8::try_from(n)
                        {
                            self.p.args.push(f);
                            self.p.ops.pop();
                            self.replace_last(Op::TailAdd { x, y, z, step, n: n8, a });
                        } else if let Some(n16) = u16_opt(n) {
                            self.op(Op::TailSelf { a, n: n16 });
                        } else {
                            let w = self.wide(WideOp::TailSelf { a, n });
                            self.op(w);
                        }
                        return start;
                    }
                    let tail = k + 1 == n && matches!(returned, Some(Arg::Var(r)) if r == x);
                    // Leave a projection followed by an increment to `inc`'s ownership fusion.
                    if let Expr::Proj(i, y) = e
                        && !matches!(b.instrs.get(k + 1), Some(Instr::Inc(v, ..)) if v == x)
                        && let (Some(x16), Some(i16), Some(y16)) = (u16_opt(*x), u16_opt(*i), u16_opt(*y))
                        && let Some(Op::Proj { x: prior, i: field, y: source }) = self.last(start)
                    {
                        self.replace_last(Op::ProjPair { first: [prior, field, source], second: [x16, i16, y16] });
                    } else if matches!(e, Expr::Lit(_) | Expr::Ctor(_, _)) && !tail {
                        let small_non_lit_ptr = match e {
                            Expr::Ctor(info, _) => info.size == 0 && info.usize == 0 && info.ssize == 0,
                            Expr::Lit(Lit::Num(n)) => !ty.is_obj() || n.is_scalar(),
                            Expr::Lit(Lit::Str(_)) => false,
                            _ => false,
                        };
                        self.vdecl(start, *x, ty, e, false);
                        let end = self.p.ops.len();
                        if small_non_lit_ptr
                            && k > 0
                            && end >= start as usize + 2
                            && let (Op::Val { x, v: first }, Op::Val { x: y, v: second }) = (self.p.ops[end - 2], self.p.ops[end - 1])
                            && let (Ok(first), Ok(second)) = (u32::try_from(first), u32::try_from(second))
                        {
                            let prev_is_non_ptr = match &b.instrs[k - 1] {
                                Instr::VDecl(_, _, Expr::Ctor(info, _)) => info.size == 0 && info.usize == 0 && info.ssize == 0,
                                Instr::VDecl(_, pty, Expr::Lit(Lit::Num(n))) => !pty.is_obj() || n.is_scalar(),
                                _ => false,
                            };
                            if prev_is_non_ptr {
                                self.p.ops.pop();
                                self.replace_last(Op::ValPair { x, y, first, second });
                            }
                        }
                    } else {
                        self.vdecl(start, *x, ty, e, tail);
                    }
                }
                Instr::Set(x, i, y) => {
                    let y = match y {
                        Arg::Var(v) => *v,
                        Arg::Erased => {
                            self.p.erased = true;
                            self.code.nvars + 1
                        }
                    };
                    let o = if let (Some(x), Some(i), Some(y)) = (u16_opt(*x), u16_opt(*i), u16_opt(y)) {
                        Op::Set { x, i, y }
                    } else {
                        self.wide(WideOp::Set { x: *x, i: *i, y })
                    };
                    self.op(o);
                }
                Instr::SetTag(x, c) => {
                    let o = if let (Some(x), Some(c)) = (u16_opt(*x), u8_opt(*c)) {
                        Op::SetTag { x, c }
                    } else {
                        self.wide(WideOp::SetTag { x: *x, c: *c })
                    };
                    self.op(o);
                }
                Instr::USet(x, i, y) => {
                    let o = if let (Some(x), Some(i), Some(y)) = (u16_opt(*x), u16_opt(*i), u16_opt(*y)) {
                        Op::USet { x, i, y }
                    } else {
                        self.wide(WideOp::USet { x: *x, i: *i, y: *y })
                    };
                    self.op(o);
                }
                Instr::SSet(x, nn, off, y, ty) => {
                    let sc = sc(ty);
                    let o = if let (Some(x), Some(n), Some(off), Some(y)) = (u16_opt(*x), u16_opt(*nn), u16_opt(*off), u16_opt(*y)) {
                        Op::SSet { x, n, off, y, sc }
                    } else {
                        self.wide(WideOp::SSet { x: *x, n: *nn, off: *off, y: *y, sc })
                    };
                    self.op(o);
                }
                Instr::Inc(x, k, _) => self.emit_inc(start, *x, *k),
                Instr::Dec(x, _, _) => self.emit_dec(start, *x),
                Instr::Del(x) => {
                    let o = if let Some(x) = u16_opt(*x) { Op::Del { x } } else { self.wide(WideOp::Del { x: *x }) };
                    self.op(o);
                }
            }
        }
        if let Some(a) = returned {
            let y = match a {
                Arg::Var(v) => *v,
                Arg::Erased => { self.p.erased = true; self.code.nvars + 1 }
            };
            match self.last(start) {
                Some(Op::Ctor { x, cidx, size, scalar, a }) if x as u32 == y => {
                    self.replace_last(Op::CtorRet { cidx, size, scalar, a });
                }
                Some(Op::Ctor1 { x, y0, cidx }) if x as u32 == y => {
                    self.replace_last(Op::CtorRet1 { y0, cidx });
                }
                Some(Op::Ctor2 { x, y0, y1, cidx }) if x as u32 == y => {
                    self.replace_last(Op::CtorRet2 { y0, y1, cidx });
                }
                Some(Op::Wide { idx }) if matches!(self.p.wide[idx as usize], WideOp::Ctor { x, .. } if x == y) => {
                    if let WideOp::Ctor { cidx, size, scalar, a, .. } = self.p.wide[idx as usize] {
                        self.p.wide[idx as usize] = WideOp::CtorRet { cidx, size, scalar, a };
                    }
                }
                Some(Op::Val { x, v }) if x as u32 == y => self.replace_last(Op::ValRet { v }),
                Some(Op::Wide { idx }) if matches!(self.p.wide[idx as usize], WideOp::Val { x, .. } if x == y) => {
                    if let WideOp::Val { v, .. } = self.p.wide[idx as usize] {
                        self.replace_last(Op::ValRet { v });
                    }
                }
                _ => {
                    let o = if let Some(y) = u16_opt(y) { Op::Ret { y } } else { self.wide(WideOp::Ret { y }) };
                    self.op(o);
                }
            }
            return start;
        }
        match &*b.term {
            Term::Ret(a) => {
                let y = match a {
                    Arg::Var(v) => *v,
                    Arg::Erased => {
                        self.p.erased = true;
                        self.code.nvars + 1
                    }
                };
                let o = if let Some(y) = u16_opt(y) { Op::Ret { y } } else { self.wide(WideOp::Ret { y }) };
                self.op(o);
            }
            Term::Unreachable => {
                self.op(Op::Unreachable);
            }
            Term::Jmp(j, ys) => {
                let jp = &self.code.jps[*j as usize];
                let (a, n) = self.moves(jp.params.iter().zip(ys).map(|(p, y)| (p.x, y)));
                if n == 0 && self.jp_at[*j as usize] == NONE {
                    self.join_point(*j);
                } else {
                    // Reclaim `args` before emitting `join_point` so no zero-arg op inside the join point
                    // can record an `a` past the truncated end of `self.p.args`.
                    let inline_move = match n {
                        1 if let (Some(x), Some(y)) = (u16_opt(self.p.args[a as usize]), u16_opt(self.p.args[a as usize + 1])) => {
                            self.p.args.truncate(a as usize);
                            Some((x, y, None))
                        }
                        2 if let (Some(x0), Some(y0), Some(x1), Some(y1)) = (
                            u16_opt(self.p.args[a as usize]), u16_opt(self.p.args[a as usize + 1]),
                            u16_opt(self.p.args[a as usize + 2]), u16_opt(self.p.args[a as usize + 3]),
                        ) => {
                            self.p.args.truncate(a as usize);
                            Some((x0, y0, Some((x1, y1))))
                        }
                        _ => None,
                    };
                    let at = self.op(Op::Unreachable);
                    let to = self.join_point(*j);
                    self.p.ops[at as usize] = match (n, inline_move) {
                        (0, _) => Op::Jump { to },
                        (_, Some((x, y, None))) => Op::MoveJump { to, x, y },
                        (_, Some((x0, y0, Some((x1, y1))))) => Op::Move2Jump { to, x0, y0, x1, y1 },
                        _ if let Some(n16) = u16_opt(n) => Op::Jmp { to, a, n: n16 },
                        _ => self.wide(WideOp::Jmp { to, a, n }),
                    };
                }
            }
            Term::Case(_, x, ty, alts) => {
                // The first alternative in order that covers a tag, as the tree's `case` picks it.
                let max = alts.iter().filter_map(|(c, _, _)| *c).max().map_or(0, |m| m as usize + 1);
                enum CaseKind {
                    Shared(u16, u16),
                    Bi(u16, Bi, u16, u16, u32),
                    Plain,
                }
                let kind = match self.last(start) {
                    Some(Op::IsShared { x: value, y }) if value as u32 == *x && *ty == Ty::U8 && (1..=2).contains(&max) => {
                        CaseKind::Shared(value, y)
                    }
                    Some(Op::Bi2 { x: value, bi, y, z, n, f }) if value as u32 == *x && *ty == Ty::U8 && (1..=2).contains(&max) && bi.bool_args() == Some(n as usize) => {
                        CaseKind::Bi(value, bi, y, z, f)
                    }
                    _ => CaseKind::Plain,
                };
                let at = match kind {
                    CaseKind::Shared(..) | CaseKind::Bi(..) => self.p.ops.len() - 1,
                    CaseKind::Plain => self.op(Op::Unreachable) as usize,
                };
                let mut starts = Vec::with_capacity(alts.len());
                for (_, _, blk) in alts {
                    starts.push(self.block(blk));
                }
                let pick_tag = |tag: usize| -> u32 {
                    let pick = alts.iter().zip(&starts).find(|((c, _, _), _)| match c {
                        Some(c) => tag < max && *c as usize == tag,
                        None => true,
                    });
                    match pick {
                        Some((_, &s)) => match self.p.ops[s as usize] {
                            Op::Jump { to } => to,
                            _ => s,
                        },
                        None => NONE,
                    }
                };
                match kind {
                    CaseKind::Shared(value, y) => {
                        self.p.ops[at] = Op::SharedCase { x: value, y, t0: pick_tag(0), t1: pick_tag(1) };
                    }
                    CaseKind::Bi(value, bi, y, z, f) => {
                        let t = self.tables.len() as u32;
                        self.tables.extend([pick_tag(0), pick_tag(1), f]);
                        self.p.ops[at] = Op::BiCase { x: value, bi, y, z, t };
                    }
                    CaseKind::Plain => {
                        let is_obj = ty.is_obj();
                        if let Some(y16) = u16_opt(*x) {
                            if max == 1 {
                                let (t0, def) = (pick_tag(0), pick_tag(1));
                                self.p.ops[at] = if is_obj { Op::Case1 { y: y16, t0, def } } else { Op::Case1U { y: y16, t0, def } };
                            } else if max == 2 && pick_tag(2) == NONE {
                                let (t0, t1) = (pick_tag(0), pick_tag(1));
                                self.p.ops[at] = if is_obj { Op::Case2 { y: y16, t0, t1 } } else { Op::Case2U { y: y16, t0, t1 } };
                            } else if let Some(len16) = u16_opt(max as u32) {
                                let t = self.tables.len() as u32;
                                for tag in 0..=max {
                                    self.tables.push(pick_tag(tag));
                                }
                                self.p.ops[at] = if is_obj { Op::Case { y: y16, t, len: len16 } } else { Op::CaseU { y: y16, t, len: len16 } };
                            } else {
                                let t = self.tables.len() as u32;
                                for tag in 0..=max {
                                    self.tables.push(pick_tag(tag));
                                }
                                self.p.ops[at] = self.wide(if is_obj { WideOp::Case { y: *x, t, len: max as u32 } } else { WideOp::CaseU { y: *x, t, len: max as u32 } });
                            }
                        } else {
                            let t = self.tables.len() as u32;
                            for tag in 0..=max {
                                self.tables.push(pick_tag(tag));
                            }
                            self.p.ops[at] = self.wide(if is_obj { WideOp::Case { y: *x, t, len: max as u32 } } else { WideOp::CaseU { y: *x, t, len: max as u32 } });
                        }
                    }
                }
            }
        }
        start
    }

    /// The last operation emitted, if it belongs to the block starting at `start`.
    fn last(&self, start: u32) -> Option<Op> {
        if self.p.ops.len() as u32 > start { self.p.ops.last().copied() } else { None }
    }

    fn moves<'b>(&mut self, assignments: impl Iterator<Item = (u32, &'b Arg)>) -> (u32, u32) {
        let moves = assignments.map(|(x, y)| (x, match y {
            Arg::Var(y) => *y,
            Arg::Erased => { self.p.erased = true; self.code.nvars + 1 }
        })).collect();
        let a = self.p.args.len() as u32;
        let moves = sequential_moves(moves, self.code.nvars);
        let n = moves.len() as u32;
        for (x, y) in moves { self.p.args.extend([x, y]); }
        (a, n)
    }

    fn replace_last(&mut self, o: Op) {
        *self.p.ops.last_mut().unwrap() = o;
    }

    /// `inc x k`, fused with the operation before it: the projection defining `x`, or other increments.
    fn emit_inc(&mut self, start: u32, x: u32, k: u32) {
        let end = self.p.args.len() as u32;
        match self.last(start) {
            Some(Op::Proj { x: px, i, y }) if px as u32 == x && let Some(k16) = u16_opt(k) => {
                self.replace_last(Op::ProjInc { x: px, i, y, n: k16 });
            }
            Some(Op::Inc { x: y, n }) => {
                if let (Some(x16), Some(k16)) = (u16_opt(x), u16_opt(k)) {
                    self.replace_last(Op::Inc2 { x0: y, n0: n, x1: x16, n1: k16 });
                } else {
                    self.replace_last(Op::Incs { a: end, n: 2 });
                    self.p.args.extend([y as u32, n as u32, x, k]);
                }
            }
            Some(Op::Inc2 { x0, n0, x1, n1 }) => {
                self.replace_last(Op::Incs { a: end, n: 3 });
                self.p.args.extend([x0 as u32, n0 as u32, x1 as u32, n1 as u32, x, k]);
            }
            Some(Op::Incs { a, n }) if a + 2 * n as u32 == end && let Some(next) = n.checked_add(1) => {
                self.replace_last(Op::Incs { a, n: next });
                self.p.args.extend([x, k]);
            }
            _ => {
                let o = if let (Some(x), Some(n)) = (u16_opt(x), u16_opt(k)) {
                    Op::Inc { x, n }
                } else {
                    self.wide(WideOp::Inc { x, n: k })
                };
                self.op(o);
            }
        }
    }

    /// `dec x`, fused with decrements before it.
    fn emit_dec(&mut self, start: u32, x: u32) {
        let end = self.p.args.len() as u32;
        match self.last(start) {
            Some(Op::ProjInc { x: result, i, y, n }) if x == y as u32 && result != y && n > 0 => {
                self.replace_last(Op::TakeProj { x: result, i, y, n });
            }
            Some(Op::Dec { x: y }) => {
                if let Some(x16) = u16_opt(x) {
                    self.replace_last(Op::Dec2 { x0: y, x1: x16 });
                } else {
                    self.replace_last(Op::Decs { a: end, n: 2 });
                    self.p.args.extend([y as u32, x]);
                }
            }
            Some(Op::Dec2 { x0, x1 }) => {
                if let Some(x2) = u16_opt(x) {
                    self.replace_last(Op::Dec3 { x0, x1, x2 });
                } else {
                    self.replace_last(Op::Decs { a: end, n: 3 });
                    self.p.args.extend([x0 as u32, x1 as u32, x]);
                }
            }
            Some(Op::Dec3 { x0, x1, x2 }) => {
                self.replace_last(Op::Decs { a: end, n: 4 });
                self.p.args.extend([x0 as u32, x1 as u32, x2 as u32, x]);
            }
            Some(Op::Decs { a, n }) if a + n as u32 == end && let Some(next) = n.checked_add(1) => {
                self.replace_last(Op::Decs { a, n: next });
                self.p.args.push(x);
            }
            _ => {
                let o = if let Some(x) = u16_opt(x) { Op::Dec { x } } else { self.wide(WideOp::Dec { x }) };
                self.op(o);
            }
        }
    }

    fn join_point(&mut self, j: u32) -> u32 {
        if self.jp_at[j as usize] != NONE {
            return self.jp_at[j as usize];
        }
        let code = self.code;
        let s = self.block(&code.jps[j as usize].body);
        self.jp_at[j as usize] = s;
        s
    }

    fn vdecl(&mut self, start: u32, x: u32, ty: &Ty, e: &Expr, tail: bool) {
        let o = match e {
            Expr::Ctor(info, ys) => {
                if info.size == 0 && info.usize == 0 && info.ssize == 0 {
                    let v = bx(info.cidx as usize) as u64;
                    if let Some(x) = u16_opt(x) { Op::Val { x, v } } else { self.wide(WideOp::Val { x, v }) }
                } else {
                    let scalar = 8 * info.usize + info.ssize;
                    if scalar == 0
                        && info.cidx <= MAX_CTOR_TAG as u32
                        && let Some(x16) = u16_opt(x)
                    {
                        let arg_var = |fl: &mut Self, a: &Arg| -> u32 {
                            match a {
                                Arg::Var(v) => *v,
                                Arg::Erased => { fl.p.erased = true; fl.code.nvars + 1 }
                            }
                        };
                        if info.size == 1 && ys.len() == 1 {
                            let y0 = arg_var(self, &ys[0]);
                            if let Some(y0) = u16_opt(y0) {
                                self.op(Op::Ctor1 { x: x16, y0, cidx: info.cidx as u8 });
                                return;
                            }
                        } else if info.size == 2 && ys.len() == 2 {
                            let y0 = arg_var(self, &ys[0]);
                            let y1 = arg_var(self, &ys[1]);
                            if let (Some(y0), Some(y1)) = (u16_opt(y0), u16_opt(y1)) {
                                self.op(Op::Ctor2 { x: x16, y0, y1, cidx: info.cidx as u8 });
                                return;
                            }
                        }
                    }
                    let a = self.args(ys);
                    if let (Some(x), Some(cidx), Some(size), Some(scalar)) = (u16_opt(x), u8_opt(info.cidx), u8_opt(info.size), u16_opt(scalar)) {
                        Op::Ctor { x, cidx, size, scalar, a }
                    } else {
                        self.wide(WideOp::Ctor { x, cidx: info.cidx, size: info.size, scalar, a })
                    }
                }
            }
            Expr::Reset(nn, y) => {
                if let (Some(x), Some(n), Some(y)) = (u16_opt(x), u16_opt(*nn), u16_opt(*y)) {
                    Op::Reset { x, n, y }
                } else {
                    self.wide(WideOp::Reset { x, n: *nn, y: *y })
                }
            }
            Expr::Reuse(y, info, upd, ys) => {
                let a = self.args(ys);
                let scalar = 8 * info.usize + info.ssize;
                if let (Some(x), Some(y), Some(cidx), Some(size), Some(scalar)) = (u16_opt(x), u16_opt(*y), u8_opt(info.cidx), u8_opt(info.size), u16_opt(scalar)) {
                    Op::Reuse { x, y, cidx, size, scalar, upd: *upd, a }
                } else {
                    self.wide(WideOp::Reuse { x, y: *y, cidx: info.cidx, size: info.size, scalar, upd: *upd, a })
                }
            }
            Expr::Proj(i, y) => {
                if let (Some(x), Some(i), Some(y)) = (u16_opt(x), u16_opt(*i), u16_opt(*y)) {
                    Op::Proj { x, i, y }
                } else {
                    self.wide(WideOp::Proj { x, i: *i, y: *y })
                }
            }
            Expr::UProj(i, y) => {
                if let (Some(x), Some(i), Some(y)) = (u16_opt(x), u16_opt(*i), u16_opt(*y)) {
                    Op::UProj { x, i, y }
                } else {
                    self.wide(WideOp::UProj { x, i: *i, y: *y })
                }
            }
            Expr::SProj(nn, off, y) => {
                let sc = sc(ty);
                if let (Some(x), Some(n), Some(off), Some(y)) = (u16_opt(x), u16_opt(*nn), u16_opt(*off), u16_opt(*y)) {
                    Op::SProj { x, n, off, y, sc }
                } else {
                    self.wide(WideOp::SProj { x, n: *nn, off: *off, y: *y, sc })
                }
            }
            Expr::Fap(g, ys) => {
                let a = self.args(ys);
                let n = ys.len() as u32;
                match (self.bi)(*g) {
                    Some(Bi::Get { owned, usize }) if ys.len() == 4
                        && let (Some(x), Some(erased), Some(array), Some(index)) = (
                            u16_opt(x), u16_opt(self.p.args[a as usize]),
                            u16_opt(self.p.args[a as usize + 1]), u16_opt(self.p.args[a as usize + 2]),
                        ) =>
                    {
                        if a as usize + 4 == self.p.args.len() { self.p.args.truncate(a as usize); }
                        Op::ArrayGet { x, erased, array, index, flags: (owned as u8) | ((usize as u8) << 1), f: *g }
                    }
                    Some(bi @ (Bi::RefGet | Bi::RefTake)) if ys.len() == 4
                        && let (Some(x), Some(reference)) = (u16_opt(x), u16_opt(self.p.args[a as usize + 2])) =>
                    {
                        Op::RefRead { x, reference, take: bi == Bi::RefTake, a, n: 4, f: *g }
                    }
                    Some(bi @ (Bi::RefPut | Bi::RefSwap)) if ys.len() == 5
                        && let Some(x) = u16_opt(x) =>
                    {
                        Op::RefWrite { x, swap: bi == Bi::RefSwap, a, f: *g }
                    }
                    Some(bi) if bi.two_args() && (1..=2).contains(&ys.len())
                        && let (Some(x), Some(y), Some(z)) = (
                            u16_opt(x), u16_opt(self.p.args[a as usize]),
                            u16_opt(self.p.args[a as usize + ys.len() - 1]),
                        ) =>
                    {
                        if a as usize + ys.len() == self.p.args.len() { self.p.args.truncate(a as usize); }
                        Op::Bi2 { x, bi, y, z, n: ys.len() as u8, f: *g }
                    }
                    Some(bi) => {
                        if let (Some(x), Some(n8)) = (u16_opt(x), u8_opt(n)) {
                            Op::Bi { x, bi, a, n: n8, f: *g }
                        } else {
                            self.wide(WideOp::Bi { x, bi, a, n, f: *g })
                        }
                    }
                    None if ys.is_empty() => {
                        if let Some(x) = u16_opt(x) { Op::Constant { x, f: *g } } else { self.wide(WideOp::Constant { x, f: *g }) }
                    }
                    None if tail => {
                        if let Some(n16) = u16_opt(n) { Op::Tail { f: *g, a, n: n16 } } else { self.wide(WideOp::Tail { f: *g, a, n }) }
                    }
                    None => {
                        if let Some(Op::Inc { x: value, n: count }) = self.last(start)
                            && let (Some(x16), Some(count8), Some(n8)) = (u16_opt(x), u8_opt(count as u32), u8_opt(n))
                        {
                            self.replace_last(Op::IncFap { x: x16, f: *g, a, n: n8, value, count: count8 });
                            return;
                        }
                        if let (Some(x), Some(n16)) = (u16_opt(x), u16_opt(n)) {
                            Op::Fap { x, f: *g, a, n: n16 }
                        } else {
                            self.wide(WideOp::Fap { x, f: *g, a, n })
                        }
                    }
                }
            }
            Expr::Pap(g, ys) => {
                let a = self.args(ys);
                let n = ys.len() as u32;
                if let (Some(x), Some(n16)) = (u16_opt(x), u16_opt(n)) {
                    Op::Pap { x, f: *g, a, n: n16 }
                } else {
                    self.wide(WideOp::Pap { x, f: *g, a, n })
                }
            }
            Expr::Ap(c, ys) => {
                let a = self.args(ys);
                let n = ys.len() as u32;
                if tail {
                    if let (Some(c), Some(n16)) = (u16_opt(*c), u16_opt(n)) {
                        Op::TailAp { c, a, n: n16 }
                    } else {
                        self.wide(WideOp::TailAp { c: *c, a, n })
                    }
                } else if let (Some(x), Some(c), Some(n16)) = (u16_opt(x), u16_opt(*c), u16_opt(n)) {
                    Op::Ap { x, c, a, n: n16 }
                } else {
                    self.wide(WideOp::Ap { x, c: *c, a, n })
                }
            }
            Expr::Box(sty, y) => {
                let sc = sc(sty);
                if let (Some(x), Some(y)) = (u16_opt(x), u16_opt(*y)) {
                    Op::Box { x, y, sc }
                } else {
                    self.wide(WideOp::Box { x, y: *y, sc })
                }
            }
            Expr::Unbox(y) => {
                let sc = sc(ty);
                if let (Some(x), Some(y)) = (u16_opt(x), u16_opt(*y)) {
                    Op::Unbox { x, y, sc }
                } else {
                    self.wide(WideOp::Unbox { x, y: *y, sc })
                }
            }
            Expr::Lit(Lit::Str(s)) => {
                let v = s.addr() as u64;
                if let Some(x) = u16_opt(x) { Op::Val { x, v } } else { self.wide(WideOp::Val { x, v }) }
            }
            Expr::Lit(Lit::Num(n)) => {
                let v = if ty.is_obj() { n.addr() as u64 } else { n.to_u64_wrapping() };
                if let Some(x) = u16_opt(x) { Op::Val { x, v } } else { self.wide(WideOp::Val { x, v }) }
            }
            Expr::IsShared(y) => {
                if let (Some(x), Some(y)) = (u16_opt(x), u16_opt(*y)) {
                    Op::IsShared { x, y }
                } else {
                    self.wide(WideOp::IsShared { x, y: *y })
                }
            }
        };
        self.op(o);
    }
}

/// Remove identities and break assignment cycles using one otherwise unused frame word.
fn sequential_moves(mut pending: Vec<(u32, u32)>, temporary: u32) -> Vec<(u32, u32)> {
    pending.retain(|(x, y)| x != y);
    let mut moves = Vec::with_capacity(pending.len());
    while !pending.is_empty() {
        if let Some(i) = pending.iter().position(|(x, _)| !pending.iter().any(|(_, y)| x == y)) {
            moves.push(pending.swap_remove(i));
        } else {
            let save = pending[0].0;
            moves.push((temporary, save));
            for (_, y) in &mut pending { if *y == save { *y = temporary; } }
        }
    }
    moves
}

/// The flattened form of function `f`'s body.
pub fn flatten(f: u32, mut code: Code, bi: &dyn Fn(u32) -> Option<Bi>) -> Prog {
    renumber(&mut code);
    let code = &code;
    let mut fl = Fl {
        f,
        bi,
        code,
        p: Prog { ops: Vec::new(), args: Vec::new(), tables: Vec::new(), wide: Vec::new(), nvars: code.nvars + 2, np: code.params.len() as u32, erased: false },
        tables: Vec::new(),
        jp_at: vec![NONE; code.jps.len()],
    };
    fl.block(&code.body);
    fl.p.tables = fl.tables;
    fl.p
}

/// Number parameters first, in order, followed by the variables encountered in the body and join points.
/// Only variables present in the code reserve frame slots; calls write arguments to the callee's first slots.
fn renumber(code: &mut Code) {
    let mut map = vec![u32::MAX; code.nvars as usize];
    for (i, &p) in code.params.iter().enumerate() {
        map[p as usize] = i as u32;
    }
    let mut next = code.params.len() as u32;
    let mut m = |x: &mut u32| {
        let mapped = &mut map[*x as usize];
        if *mapped == u32::MAX { *mapped = next; next += 1; }
        *x = *mapped;
    };
    fn arg(a: &mut Arg, m: &mut impl FnMut(&mut u32)) {
        if let Arg::Var(x) = a { m(x); }
    }
    fn block(b: &mut Block, m: &mut impl FnMut(&mut u32)) {
        for ins in &mut b.instrs {
            match ins {
                Instr::VDecl(x, _, e) => {
                    m(x);
                    match e {
                        Expr::Ctor(_, ys) | Expr::Fap(_, ys) | Expr::Pap(_, ys) => ys.iter_mut().for_each(|a| arg(a, m)),
                        Expr::Reuse(y, _, _, ys) => {
                            m(y);
                            ys.iter_mut().for_each(|a| arg(a, m));
                        }
                        Expr::Ap(y, ys) => {
                            m(y);
                            ys.iter_mut().for_each(|a| arg(a, m));
                        }
                        Expr::Reset(_, y) | Expr::Proj(_, y) | Expr::UProj(_, y) | Expr::SProj(_, _, y) | Expr::Box(_, y) | Expr::Unbox(y) | Expr::IsShared(y) => m(y),
                        Expr::Lit(_) => {}
                    }
                }
                Instr::Set(x, _, y) => {
                    m(x);
                    arg(y, m);
                }
                Instr::SetTag(x, _) | Instr::Inc(x, _, _) | Instr::Dec(x, _, _) | Instr::Del(x) => m(x),
                Instr::USet(x, _, y) | Instr::SSet(x, _, _, y, _) => {
                    m(x);
                    m(y);
                }
            }
        }
        match &mut *b.term {
            Term::Case(_, x, _, alts) => {
                m(x);
                for (_, _, b) in alts { block(b, m); }
            }
            Term::Ret(a) => arg(a, m),
            Term::Jmp(_, ys) => ys.iter_mut().for_each(|a| arg(a, m)),
            Term::Unreachable => {}
        }
    }
    block(&mut code.body, &mut m);
    for jp in &mut code.jps {
        for p in &mut jp.params {
            m(&mut p.x);
        }
        block(&mut jp.body, &mut m);
    }
    for p in &mut code.params {
        m(p);
    }
    code.nvars = next;
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn taking_an_address_is_counted() {
        let before = crate::obj::addr_uses();
        assert_eq!(eval_bi(Bi::PtrAddr, [0, 0x1000]), Some(0x1000));
        assert_eq!(crate::obj::addr_uses(), before + 1);
    }

    #[test]
    fn sequential_assignments_preserve_cycles_duplicates_and_unchanged_variables() {
        for n in 1usize..=6 {
            let radix = n + 1;
            for mut pattern in 0..radix.pow(n as u32) {
                let mut parallel = Vec::new();
                for x in 0..n {
                    parallel.push((x as u32, (pattern % radix) as u32));
                    pattern /= radix;
                }
                let before: Vec<_> = (0..n + 2).map(|i| 100 + i).collect();
                let mut after = before.clone();
                for (x, y) in sequential_moves(parallel.clone(), (n + 1) as u32) { after[x as usize] = after[y as usize]; }
                for (x, y) in parallel { assert_eq!(after[x as usize], before[y as usize]); }
                assert_eq!(after[n], before[n]);
            }
        }
    }

    #[test]
    fn self_tail_assignment_cycles_keep_the_erased_argument() {
        let code = Code {
            params: vec![0, 1, 2], nvars: 4,
            body: Block {
                instrs: vec![Instr::VDecl(3, Ty::Object, Expr::Fap(7, vec![Arg::Var(1), Arg::Var(0), Arg::Erased]))],
                term: Box::new(Term::Ret(Arg::Var(3))),
            },
            jps: vec![],
        };
        let p = flatten(7, code, &|_| None);
        assert!(p.erased);
        let mut frame = vec![11, 22, 33, 0, 0, bx(0) as u64];
        let Op::TailSelf { a, n } = p.ops[0] else { panic!("self tail loop"); };
        for _ in 0..3 {
            for pair in p.args[a as usize..(a + 2 * n as u32) as usize].chunks_exact(2) { frame[pair[0] as usize] = frame[pair[1] as usize]; }
            assert_eq!(frame[2], bx(0) as u64);
            assert_eq!(frame[p.nvars as usize - 1], bx(0) as u64);
        }
        assert_eq!(&frame[..2], &[22, 11]);
    }

    #[test]
    fn move_jump_to_fresh_zero_arg_op_join_point_keeps_args_in_bounds() {
        for n_moves in [1usize, 2] {
            let params: Vec<Param> = (0..n_moves)
                .map(|i| Param { x: (i + 2) as u32, borrow: false, ty: Ty::U64 })
                .collect();
            let jmp_args: Vec<Arg> = (0..n_moves).map(|i| Arg::Var(i as u32)).collect();
            let code = Code {
                params: (0..n_moves as u32).collect(),
                nvars: 6,
                body: Block { instrs: vec![], term: Box::new(Term::Jmp(0, jmp_args)) },
                jps: vec![JoinPoint {
                    params,
                    body: Block {
                        // A scalar-only constructor has `size == 0` and records `a = args.len()` without pushing.
                        instrs: vec![Instr::VDecl(
                            5,
                            Ty::Object,
                            Expr::Ctor(CtorInfo { cidx: 0, size: 0, usize: 0, ssize: 8 }, vec![]),
                        )],
                        term: Box::new(Term::Ret(Arg::Var(5))),
                    },
                }],
            };
            let p = flatten(1, code, &|_| None);
            if n_moves == 1 {
                assert!(matches!(p.ops[0], Op::MoveJump { .. }));
            } else {
                assert!(matches!(p.ops[0], Op::Move2Jump { .. }));
            }
            for op in &p.ops {
                if let Op::Ctor { a, size, .. } | Op::CtorRet { a, size, .. } = *op {
                    assert!(a as usize + size as usize <= p.args.len(), "op {op:?} exceeds args len {}", p.args.len());
                }
            }
        }
    }

    #[test]
    fn return_only_join_points_preserve_tail_calls() {
        let code = Code {
            params: vec![0], nvars: 3,
            body: Block {
                instrs: vec![Instr::VDecl(1, Ty::U64, Expr::Fap(42, vec![Arg::Var(0)]))],
                term: Box::new(Term::Jmp(0, vec![Arg::Var(1)])),
            },
            jps: vec![JoinPoint {
                params: vec![Param { x: 2, borrow: true, ty: Ty::U64 }],
                body: Block { instrs: vec![], term: Box::new(Term::Ret(Arg::Var(2))) },
            }],
        };
        let p = flatten(7, code, &|_| None);
        assert!(matches!(p.ops[0], Op::Tail { f: 42, .. }));
        assert!(matches!(p.ops[1], Op::Ret { y: 1 }));
        assert_eq!(p.ops.len(), 2);
    }

    #[test]
    fn array_insertion_preserves_shared_sources_and_suffixes() {
        for n in 1..16 {
            for j in 0..n {
                for i in 0..=n {
                    let initial: Vec<_> = (0..n).map(Obj::scalar).collect();
                    let original = Obj::array(initial.iter().cloned());
                    let held = original.clone();
                    let actual = unsafe { Obj::from_word(eval_bi_obj(Bi::ArrayInsert, &[bx(i) as u64, original.into_raw() as u64, bx(j) as u64]).unwrap()) };
                    let mut expected: Vec<_> = (0..n).collect();
                    if i < j { let v = expected.remove(j); expected.insert(i, v); }
                    assert_eq!(actual.borrow().array_size(), n);
                    for k in 0..n {
                        assert_eq!(actual.borrow().array_get(k).unbox(), expected[k]);
                        assert_eq!(held.borrow().array_get(k).unbox(), k);
                    }
                }
            }
        }
    }

    #[test]
    fn array_insertion_moves_owned_references_without_releasing_them() {
        let a = Obj::string("a");
        let b = Obj::string("b");
        let original = Obj::array([a.clone(), b.clone(), a.clone()].into_iter());
        let held = original.clone();
        let actual = unsafe { Obj::from_word(eval_bi_obj(Bi::ArrayInsert, &[bx(0) as u64, original.into_raw() as u64, bx(2) as u64]).unwrap()) };
        assert_eq!([actual.borrow().array_get(0).addr(), actual.borrow().array_get(1).addr(), actual.borrow().array_get(2).addr()], [a.borrow().addr(), a.borrow().addr(), b.borrow().addr()]);
        assert_eq!([held.borrow().array_get(0).addr(), held.borrow().array_get(1).addr(), held.borrow().array_get(2).addr()], [a.borrow().addr(), b.borrow().addr(), a.borrow().addr()]);
        assert_eq!(a.borrow().ref_count(), 5);
        assert_eq!(b.borrow().ref_count(), 3);
        drop(actual);
        assert_eq!(a.borrow().ref_count(), 3);
        assert_eq!(b.borrow().ref_count(), 2);
        drop(held);
    }
}

#[cfg(test)]
mod bi_tests {
    use super::*;

    #[test]
    fn inline_string_bytes_ofnat_and_expr_eqv() {
        let s1 = Obj::<crate::view::Str>::string_of("abc");
        let s2 = Obj::<crate::view::Str>::string_of("abc");
        let s3 = Obj::<crate::view::Str>::string_of("abd");
        let u = Obj::<crate::view::Str>::string_of("αb");
        assert_eq!(eval_bi(Bi::StrEq, [s1.borrow().addr() as u64, s1.borrow().addr() as u64]), Some(1));
        assert_eq!(eval_bi(Bi::StrEq, [s1.borrow().addr() as u64, s2.borrow().addr() as u64]), Some(1));
        assert_eq!(eval_bi(Bi::StrEq, [s1.borrow().addr() as u64, s3.borrow().addr() as u64]), Some(0));
        assert_eq!(eval_bi(Bi::StrAtEnd, [s1.borrow().addr() as u64, bx(2) as u64]), Some(0));
        assert_eq!(eval_bi(Bi::StrAtEnd, [s1.borrow().addr() as u64, bx(3) as u64]), Some(1));
        assert_eq!(eval_bi(Bi::StrGet { has_proof: false }, [s1.borrow().addr() as u64, bx(1) as u64]), Some(b'b' as u64));
        assert_eq!(eval_bi(Bi::StrGet { has_proof: false }, [u.borrow().addr() as u64, bx(0) as u64]), None);
        assert_eq!(eval_bi(Bi::StrNext { has_proof: false }, [s1.borrow().addr() as u64, bx(1) as u64]), Some(bx(2) as u64));
        assert_eq!(eval_bi(Bi::StrNext { has_proof: false }, [u.borrow().addr() as u64, bx(0) as u64]), None);
        assert_eq!(eval_bi(Bi::BytesSize { string: true }, [s1.borrow().addr() as u64, 0]), Some(bx(3) as u64));
        assert_eq!(eval_bi_obj(Bi::StrGet { has_proof: true }, &[s1.borrow().addr() as u64, bx(2) as u64, bx(0) as u64]), Some(b'c' as u64));
        assert_eq!(eval_bi_obj(Bi::StrNext { has_proof: true }, &[s1.borrow().addr() as u64, bx(0) as u64, bx(0) as u64]), Some(bx(1) as u64));
        assert_eq!(eval_bi_obj(Bi::ByteGet { string: true, usize: false }, &[s1.borrow().addr() as u64, bx(1) as u64, bx(0) as u64]), Some(b'b' as u64));

        let ba = Obj::<crate::containers::ByteArray>::of_slice(&[10, 20, 30]);
        assert_eq!(eval_bi(Bi::BytesSize { string: false }, [ba.borrow().addr() as u64, 0]), Some(bx(3) as u64));
        assert_eq!(eval_bi_obj(Bi::ByteGet { string: false, usize: false }, &[ba.borrow().addr() as u64, bx(1) as u64, bx(0) as u64]), Some(20));
        assert_eq!(eval_bi_obj(Bi::ByteGet { string: false, usize: true }, &[ba.borrow().addr() as u64, 2, bx(0) as u64]), Some(30));

        assert_eq!(eval_bi(Bi::OfNat(8), [bx(257) as u64, 0]), Some(1));
        assert_eq!(eval_bi(Bi::OfNat(32), [bx(0x1_0000_0005) as u64, 0]), Some(5));
        assert_eq!(builtin("USize.ofNatLT"), Some(Bi::OfNat(64)));
        assert_eq!(builtin("USize.ofNat32"), Some(Bi::OfNat(64)));
        assert_eq!(builtin("UInt8.ofNatLT"), Some(Bi::OfNat(8)));
        assert_eq!(builtin("String.append"), Some(Bi::StrAppend));
        assert_eq!(builtin("String.push"), Some(Bi::StrPush));

        // Mixed small/big Nat comparisons.
        let big_nat = Obj::<crate::view::Nat>::of_big(num_bigint::BigInt::from(1u128 << 64));
        let big_w = big_nat.borrow().addr() as u64;
        assert_eq!(eval_bi(Bi::NatLt, [bx(42) as u64, big_w]), Some(1));
        assert_eq!(eval_bi(Bi::NatLt, [big_w, bx(42) as u64]), Some(0));
        assert_eq!(eval_bi(Bi::NatLt, [big_w, big_w]), None);
        assert_eq!(eval_bi(Bi::NatLe, [bx(42) as u64, big_w]), Some(1));
        assert_eq!(eval_bi(Bi::NatLe, [big_w, bx(42) as u64]), Some(0));
        assert_eq!(eval_bi(Bi::NatLe, [big_w, big_w]), None);

        // Int inline builtins across zero, negative, i32 boundaries, overflow, and big ints.
        let si = |v: i32| bx(v as u32 as usize) as u64;
        let big_int = Obj::<crate::containers::Int>::of_i64(i32::MAX as i64 + 1);
        let big_iw = big_int.borrow().addr() as u64;

        assert_eq!(eval_bi(Bi::IntOfNat, [bx(0) as u64, 0]), Some(si(0)));
        assert_eq!(eval_bi(Bi::IntOfNat, [bx(i32::MAX as usize) as u64, 0]), Some(si(i32::MAX)));
        assert_eq!(eval_bi(Bi::IntOfNat, [bx(i32::MAX as usize + 1) as u64, 0]), None);
        assert_eq!(eval_bi(Bi::IntOfNat, [big_w, 0]), Some(big_w));

        assert_eq!(eval_bi(Bi::IntNegSucc, [bx(0) as u64, 0]), Some(si(-1)));
        assert_eq!(eval_bi(Bi::IntNegSucc, [bx(i32::MAX as usize) as u64, 0]), Some(si(i32::MIN)));
        assert_eq!(eval_bi(Bi::IntNegSucc, [bx(i32::MAX as usize + 1) as u64, 0]), None);
        assert_eq!(eval_bi(Bi::IntNegSucc, [big_w, 0]), None);

        assert_eq!(eval_bi(Bi::IntNatAbs, [si(0), 0]), Some(bx(0) as u64));
        assert_eq!(eval_bi(Bi::IntNatAbs, [si(-42), 0]), Some(bx(42) as u64));
        assert_eq!(eval_bi(Bi::IntNatAbs, [si(i32::MIN), 0]), Some(bx(2147483648) as u64));
        assert_eq!(eval_bi(Bi::IntNatAbs, [big_iw, 0]), None);

        assert_eq!(eval_bi(Bi::IntNeg, [si(0), 0]), Some(si(0)));
        assert_eq!(eval_bi(Bi::IntNeg, [si(-7), 0]), Some(si(7)));
        assert_eq!(eval_bi(Bi::IntNeg, [si(i32::MAX), 0]), Some(si(-i32::MAX)));
        assert_eq!(eval_bi(Bi::IntNeg, [si(i32::MIN), 0]), None);
        assert_eq!(eval_bi(Bi::IntNeg, [big_iw, 0]), None);

        assert_eq!(eval_bi(Bi::IntDecNonneg, [si(0), 0]), Some(1));
        assert_eq!(eval_bi(Bi::IntDecNonneg, [si(i32::MAX), 0]), Some(1));
        assert_eq!(eval_bi(Bi::IntDecNonneg, [si(-1), 0]), Some(0));
        assert_eq!(eval_bi(Bi::IntDecNonneg, [si(i32::MIN), 0]), Some(0));
        assert_eq!(eval_bi(Bi::IntDecNonneg, [big_iw, 0]), None);

        assert_eq!(eval_bi(Bi::IntEq, [si(-5), si(-5)]), Some(1));
        assert_eq!(eval_bi(Bi::IntEq, [si(-5), si(5)]), Some(0));
        assert_eq!(eval_bi(Bi::IntEq, [si(5), big_iw]), Some(0));
        assert_eq!(eval_bi(Bi::IntEq, [big_iw, si(5)]), Some(0));
        assert_eq!(eval_bi(Bi::IntEq, [big_iw, big_iw]), None);

        assert_eq!(eval_bi(Bi::IntLt, [si(-1), si(0)]), Some(1));
        assert_eq!(eval_bi(Bi::IntLt, [si(i32::MIN), si(i32::MAX)]), Some(1));
        assert_eq!(eval_bi(Bi::IntLt, [si(0), si(-1)]), Some(0));
        assert_eq!(eval_bi(Bi::IntLt, [si(0), big_iw]), None);
        assert_eq!(eval_bi(Bi::IntLe, [si(-1), si(-1)]), Some(1));
        assert_eq!(eval_bi(Bi::IntLe, [si(0), si(-1)]), Some(0));

        assert_eq!(eval_bi(Bi::IntAdd, [si(-3), si(10)]), Some(si(7)));
        assert_eq!(eval_bi(Bi::IntAdd, [si(i32::MAX), si(1)]), None);
        assert_eq!(eval_bi(Bi::IntSub, [si(3), si(10)]), Some(si(-7)));
        assert_eq!(eval_bi(Bi::IntSub, [si(i32::MIN), si(1)]), None);
        assert_eq!(eval_bi(Bi::IntMul, [si(-6), si(7)]), Some(si(-42)));
        assert_eq!(eval_bi(Bi::IntMul, [si(100_000), si(100_000)]), None);

        let mut e1 = Obj::ctor(0, [Obj::scalar(0)], 8);
        e1.set_scalar_field(1, 0, 0x0000_0000_1111_2222u64);
        let mut e2 = Obj::ctor(0, [Obj::scalar(0)], 8);
        e2.set_scalar_field(1, 0, 0x0000_0000_3333_4444u64);
        let mut e3 = Obj::ctor(0, [Obj::scalar(0)], 8);
        e3.set_scalar_field(1, 0, 0x0000_0000_1111_2222u64);
        assert_eq!(eval_bi(Bi::ExprEqv, [e1.borrow().addr() as u64, e1.borrow().addr() as u64]), Some(1));
        assert_eq!(eval_bi(Bi::ExprEqv, [e1.borrow().addr() as u64, e2.borrow().addr() as u64]), Some(0));
        assert_eq!(eval_bi(Bi::ExprEqv, [e1.borrow().addr() as u64, e3.borrow().addr() as u64]), None);
    }

    #[test]
    fn inline_array_get_and_set_fall_back_out_of_bounds() {
        let big_nat = Obj::<crate::view::Nat>::of_big(num_bigint::BigInt::from(1u128 << 100));
        let big_w = big_nat.borrow().addr() as u64;
        let arr = Obj::array([Obj::string("a"), Obj::string("b")].into_iter());
        let def = Obj::string("d");
        let val = Obj::string("v");
        let arr_w = arr.borrow().addr() as u64;
        let def_w = def.borrow().addr() as u64;
        let val_w = val.borrow().addr() as u64;
        for owned in [true, false] {
            assert_eq!(eval_bi_obj(Bi::GetD { owned }, &[0, def_w, arr_w, bx(2) as u64]), None);
            assert_eq!(eval_bi_obj(Bi::GetD { owned }, &[0, def_w, arr_w, bx(9) as u64]), None);
            assert_eq!(eval_bi_obj(Bi::GetD { owned }, &[0, def_w, arr_w, big_w]), None);
        }
        assert_eq!(eval_bi_obj(Bi::Set { usize: false }, &[0, arr_w, bx(2) as u64, val_w]), None);
        assert_eq!(eval_bi_obj(Bi::Set { usize: false }, &[0, arr_w, bx(9) as u64, val_w]), None);
        assert_eq!(eval_bi_obj(Bi::Set { usize: false }, &[0, arr_w, big_w, val_w]), None);
        assert_eq!(arr.borrow().ref_count(), 1);
        assert_eq!(val.borrow().ref_count(), 1);
    }
}
