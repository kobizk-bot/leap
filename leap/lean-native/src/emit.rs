//! A module's IR as LLVM IR text, against lean-rt's object model and native calling convention (`lean_rt::native`).
//!
//! Every IR variable is a stack slot (`alloca i64`) that LLVM promotes to registers; every value is an `i64` word
//! (objects, boxed scalars, and unboxed scalars zero-extended, floats as their bits). A function is `tailcc`, takes
//! the context then its arguments, and returns a word; a call in tail position is a guaranteed tail call and a call of
//! the function itself in tail position a jump to its start, so that tail recursion runs in constant stack as in the
//! interpreter. Calls of the module's own functions, and in the toolchain's library of those its other modules compile
//! ([`Layout::exported`]), are direct; calls of other functions go through the module's table
//! (`lean_rt::native::SLOT_WORDS` words a callee), which the loader points at the callee's native code or at the
//! slot's stub into the runtime. LLVM inlines only the
//! runtime's fast paths: reference counting, constructor field access, `case` tags, and the common case of `Nat`,
//! fixed-width and `Array` primitives; everything else is a call into the runtime. Reference counts follow lean-rt's
//! object header: a positive count is the owning thread's, zero marks a persistent object, and a negative one an
//! object shared across threads (its count negated), which inc changes atomically, as stock's `lean_inc_ref` does, and
//! dec leaves to the runtime's release, which frees it on its last reference. Every count read is an atomic monotonic
//! load, since another thread may change a shared count;
//! writes of a positive count stay plain, the owning thread's alone.
use lean_rt::ir::*;
use lean_rt::name::{NameKey, NameMap, NameRef, to_string as name_string};
use lean_rt::native::{NativeCtx, SLOT_WORDS, encode_image_slot_name, encode_name, encode_slot_name_of, EXTERNAL_FIELDS, EXTERNAL_FIELD_COUNT};
use lean_rt::layout;
use lean_rt::obj::*;
use lean_rt::views::{IrDecl, Name};
use lean_rt::prog::{Bi, builtin};
use rustc_hash::{FxHashMap, FxHashSet};
use std::fmt::Write;

// Generated code tests the trap word through the context pointer itself.
const _: () = assert!(std::mem::offset_of!(NativeCtx, trapped) == 0);

// Offsets of `NativeCtx`'s other fields.
const TABLES: u32 = std::mem::offset_of!(NativeCtx, tables) as u32;
const CALL: u32 = std::mem::offset_of!(NativeCtx, call) as u32;
const APPLY: u32 = std::mem::offset_of!(NativeCtx, apply) as u32;
const CONSTANT: u32 = std::mem::offset_of!(NativeCtx, constant) as u32;
const PAP: u32 = std::mem::offset_of!(NativeCtx, pap) as u32;
const ALLOC_CTOR: u32 = std::mem::offset_of!(NativeCtx, alloc_ctor) as u32;
const FREE: u32 = std::mem::offset_of!(NativeCtx, free) as u32;
const FREE_CELL: u32 = std::mem::offset_of!(NativeCtx, free_cell) as u32;
const EXT_TAG: u32 = std::mem::offset_of!(NativeCtx, ext_tag) as u32;
const EXT_PROJ: u32 = std::mem::offset_of!(NativeCtx, ext_proj) as u32;
const EXT_SPROJ: u32 = std::mem::offset_of!(NativeCtx, ext_sproj) as u32;
const TRAP: u32 = std::mem::offset_of!(NativeCtx, trap) as u32;
const FIRST: u32 = std::mem::offset_of!(NativeCtx, first) as u32;
const NAME_NODE: u32 = std::mem::offset_of!(NativeCtx, name_node) as u32;
const NAME_CMP: u32 = std::mem::offset_of!(NativeCtx, name_cmp) as u32;
const NAME_EQ: u32 = std::mem::offset_of!(NativeCtx, name_eq) as u32;
const CELL_CONTEXT: u32 = std::mem::offset_of!(NativeCtx, cell_context) as u32;
const HEADS: u32 = std::mem::offset_of!(NativeCtx, heads) as u32;
const BEATS: u32 = std::mem::offset_of!(NativeCtx, beats) as u32;
const ADDR_USES: u32 = std::mem::offset_of!(NativeCtx, addr_uses) as u32;
const IMPURE: u32 = std::mem::offset_of!(NativeCtx, impure) as u32;
const EXPR_APP: u32 = std::mem::offset_of!(NativeCtx, expr_app) as u32;
const LIVE: u32 = std::mem::offset_of!(NativeCtx, live) as u32;
const POP_CHECK: u32 = std::mem::offset_of!(NativeCtx, pop_check) as u32;
const FILE_NAME_PTR: u32 = std::mem::offset_of!(NativeCtx, file_name_ptr) as u32;
const FILE_NAME_OBSERVED: u32 = std::mem::offset_of!(NativeCtx, file_name_observed) as u32;
const INIT_TABLE: u32 = std::mem::offset_of!(NativeCtx, init_table) as u32;
const ARRAY_SET: u32 = std::mem::offset_of!(NativeCtx, array_set) as u32;
const ARRAY_PUSH: u32 = std::mem::offset_of!(NativeCtx, array_push) as u32;

/// Code for a runtime that checks reference counts (`rc-check`, [`lean_rt::native::CHECKED`]): the same code, inline
/// forms, counting and allocation included, with an object's liveness checked before native code changes its count,
/// reads or writes its header or fields, and at function entry.
const CHECKED: bool = lean_rt::native::CHECKED;

// The prelude's `lean_inc` and `lean_dec` read and write the count at the object's address.
const _: () = assert!(layout::RC == 0);

const MAX_SMALL_NAT: u64 = (usize::MAX >> 1) as u64;

/// A callee of the module.
struct Slot {
    name: Obj<Name>,
    /// The arguments of its full applications, when it has any (its stub's arity).
    arity: Option<usize>,
}

#[derive(Default)]
struct Slots {
    slots: Vec<Slot>,
    by_name: NameMap<u32>,
}

impl Resolve for Slots {
    fn fun(&mut self, name: Ref<'_, Name>) -> u32 {
        if let Some(&k) = self.by_name.get(&NameRef(name)) {
            return k;
        }
        let k = self.slots.len() as u32;
        let owned = name.to_owned();
        let key = NameKey::from_owned(owned.clone());
        self.slots.push(Slot { name: owned, arity: None });
        self.by_name.insert(key, k);
        k
    }
}

/// An operation native code runs inline in its common case, the function's call being the fallback.
#[derive(Clone, Copy, PartialEq, Debug)]
enum Form {
    /// `Nat` and fixed-width operations on scalars, `Array` sizes and reads by index.
    Bi(Bi),
    PtrAddr,
    NameEq,
    StrEq,
    /// `String.append` in place when exclusive with spare capacity.
    StrAppend,
    /// `String.push` of an ASCII character in place when exclusive with spare capacity.
    StrPush,
    /// `String.Pos.Raw.next` and `get` (and their variants taking a proof) at an ASCII byte, and `atEnd`.
    StrNext,
    StrGet,
    StrAtEnd,
    RefGet,
    RefTake,
    /// `ST.Prim.Ref.put` into a cell of the current cell context, which takes the value as it is.
    RefPut,
    /// `ST.Prim.Ref.swap` on a cell of the current cell context, returning its previous value.
    RefSwap,
    /// `Lean.Expr.eqv` / `Lean.Expr.equal`: pointer equality and non-external hash inequality inline.
    ExprEqv,
    /// `ByteArray.size` and, with `string`, `String.utf8ByteSize`.
    BytesSize { string: bool },
    /// `ByteArray.get` (`usize`: `ByteArray.uget`) and, with `string`, `String.getUTF8Byte`: the byte at an index
    /// the caller's proof keeps within the bytes.
    ByteGet { string: bool, usize: bool },
    Push,
    Set { usize: bool },
    ArraySwap,
    GetD { owned: bool },
    /// `UIntN.ofNat` of a small number.
    OfNat(u8),
    MixHash,
    /// `Lean.Name.hash` (`mix_zero: false`) or `deriving Hashable` 1-field Name wrapper (`mixHash 0 (hash n)`).
    NameHash { mix_zero: bool },
    /// `Lean.Expr.hash` / `Lean.ExprStructEq.hash` on non-external expressions.
    ExprHash,
    /// `Lean.Expr.hasFVar` / `hasLooseBVars` / `has*MVar` / `hasLevelParam` on non-external expressions.
    ExprHas { shift: u8, width: u8 },
    /// `Lean.Expr.isBVar`..`isProj` on non-external expressions.
    ExprIs(u8),
    /// `Lean.Expr.isAtomic` on non-external expressions.
    ExprIsAtomic,
    /// `Lean.Expr.cleanupAnnotations` (`strip_mdata: true`) and `Lean.Expr.consumeTypeAnnotations` (`strip_mdata: false`):
    /// zero-RC identity return when not an annotation or external handle.
    ExprCleanup { strip_mdata: bool },
    /// `Lean.Expr.consumeMData`: strip plain `mdata` wrappers inline.
    ExprConsumeMData,
    /// `Lean.Expr.appFnCleanup`: project `app.fn` and return it when unannotated.
    ExprAppFnCleanup,
    /// `Lean.Expr.getAppFn` / `getAppFn'`: walk plain `app` (and `mdata` when `mdata`) spine inline.
    ExprAppFn { mdata: bool },
    /// `Lean.Expr.getAppNumArgs` / `getAppNumArgs'`: count plain `app` (skipping `mdata` when `mdata`) spine inline.
    ExprAppNumArgs { mdata: bool },
    /// `Lean.Expr.isConstOf`: check plain `const` tag and name inline.
    ExprIsConstOf,
    /// `Lean.Expr.isAppOf`: walk plain `app` spine and check head `const` name inline.
    ExprIsAppOf,
    /// `Lean.Expr.isAppOfArity` / `isAppOfArity'`: peel `arity` plain `app`s (skipping `mdata` when `mdata`) and check head `const` name inline.
    ExprIsAppOfArity { mdata: bool },
    /// `Lean.Expr.mkData` for small `looseBVarRange`.
    ExprMkData,
    /// `Lean.Level.mkData` for small `depth`.
    LevelMkData,
    /// `Lean.Level.beq`: pointer equality and non-external hash/zero inequality inline.
    LevelBeq,
    /// `Lean.Expr.hasLooseBVar`: fast reject when `i >= looseBVarRange` on non-external expressions.
    ExprHasLooseBVar,
    /// `Array.pop` on an exclusive array.
    ArrayPop,
    /// `Array.mkEmpty` / `Array.emptyWithCapacity` for small capacities (`<= 61`).
    ArrayMkEmpty,
    /// `ST.Prim.Ref.ptrEq`: pointer equality.
    RefPtrEq,
    /// `ST.Prim.mkRef`: inline 32-byte `REF` cell allocation.
    RefMk,
    /// `Array.propagateMark`: fast no-op when source array is not marked linear.
    ArrayPropagateMark,
    /// `Lean.Expr.fvar._override` / `Lean.mkFVar` / `Lean.Expr.mvar._override` / `Lean.mkMVar`.
    ExprVar { tag: u8, salt: u64, flag_bit: u32 },
    /// `Lean.Expr.const._override` / `Lean.mkConst` for empty universe level list (`List.nil`).
    ExprConst,
    /// `Lean.Expr.lam._override` (tag 6) and `Lean.Expr.forallE._override` (tag 7) on plain `Expr` children.
    ExprBinding(u8),
    /// A form that runs in place of a host replacement (`Bi::for_host`), as the interpreter runs it.
    Host(Bi),
}

impl Form {
    /// What the function must take owned or borrowed, by argument (`b` borrowed, `o` owned, `-` either), or `B` for
    /// every object argument borrowed: the loader checks it against the primitive's typed signature (`Rt::signature`;
    /// its declaration's for one not typed yet). Forms reading scalars only have no requirement.
    fn rule(self) -> Option<String> {
        if let Form::Host(bi) = self {
            return Some(format!("H:{bi:?}"));
        }
        Some(match self {
            Form::Bi(
                Bi::ArraySize | Bi::ArrayUSize | Bi::Get { .. } | Bi::NatEq | Bi::NatLt | Bi::NatLe
                | Bi::IntNatAbs | Bi::IntNeg | Bi::IntDecNonneg | Bi::IntEq | Bi::IntLt | Bi::IntLe
                | Bi::IntAdd | Bi::IntSub | Bi::IntMul
            ) | Form::PtrAddr | Form::NameEq | Form::ExprEqv | Form::StrEq
            | Form::StrNext | Form::StrGet | Form::StrAtEnd | Form::RefGet | Form::RefTake | Form::GetD { .. }
            | Form::BytesSize { .. } | Form::ByteGet { string: false, .. }
            | Form::NameHash { .. } | Form::ExprHash | Form::ExprHas { .. } | Form::ExprIs(_) | Form::ExprIsAtomic
            | Form::ExprCleanup { strip_mdata: true }
            | Form::ExprConsumeMData | Form::ExprAppFn { .. } | Form::ExprAppNumArgs { .. }
            | Form::ExprIsConstOf | Form::ExprIsAppOf
            | Form::LevelBeq | Form::ExprHasLooseBVar | Form::ArrayMkEmpty | Form::RefPtrEq => "B",
            Form::Bi(Bi::IntOfNat | Bi::IntNegSucc) | Form::ExprCleanup { strip_mdata: false } => "o",
            Form::ExprAppFnCleanup => "b-",
            Form::ExprIsAppOfArity { .. } => "bbo",
            Form::StrAppend => "ob",
            Form::StrPush => "o-",
            Form::ByteGet { string: true, .. } => "bo-",
            Form::ExprMkData => "-o-----",
            Form::LevelMkData => "-o--",
            Form::ArrayPop => "-o",
            Form::Push => "-oo",
            Form::RefPut | Form::RefSwap => "--bo-",
            Form::RefMk => "--o-",
            Form::ArrayPropagateMark => "--bo",
            Form::ExprVar { .. } => "o",
            Form::ExprConst => "oo",
            Form::ExprBinding(_) => "ooo-",
            Form::Set { .. } => "-o-o",
            Form::ArraySwap => "-o--",
            _ => return None,
        }.to_string())
    }
}

/// The inline form of a call of `name` on `nargs` arguments. The scalar forms are Lean core's functions of those names,
/// whatever implements them; the forms on objects mirror the runtime's primitives of the name, and the functions must
/// take their arguments as [`Form::rule`] says.
fn inline_form(name: &str, nargs: usize) -> Option<Form> {
    match name {
        "String.decEq" if nargs == 2 => return Some(Form::StrEq),
        "String.append" if nargs == 2 => return Some(Form::StrAppend),
        "String.push" if nargs == 2 => return Some(Form::StrPush),
        "Lean.Name.hash" | "Lean.instHashableName.hash" if nargs == 1 => return Some(Form::NameHash { mix_zero: false }),
        "Lean.instHashableFVarId.hash" | "Lean.instHashableMVarId.hash"
        | "Lean.instHashableLMVarId.hash" if nargs == 1 => return Some(Form::NameHash { mix_zero: true }),
        "Lean.instBEqName.beq" | "Lean.instBEqFVarId.beq"
        | "Lean.instBEqMVarId.beq" | "Lean.instBEqLMVarId.beq" if nargs == 2 => return Some(Form::NameEq),
        "Lean.Expr.hash" | "Lean.ExprStructEq.hash" if nargs == 1 => return Some(Form::ExprHash),
        "Lean.Expr.hasFVar" if nargs == 1 => return Some(Form::ExprHas { shift: 40, width: 1 }),
        "Lean.Expr.hasExprMVar" if nargs == 1 => return Some(Form::ExprHas { shift: 41, width: 1 }),
        "Lean.Expr.hasLevelMVar" if nargs == 1 => return Some(Form::ExprHas { shift: 42, width: 1 }),
        "Lean.Expr.hasMVar" if nargs == 1 => return Some(Form::ExprHas { shift: 41, width: 2 }),
        "Lean.Expr.hasLevelParam" if nargs == 1 => return Some(Form::ExprHas { shift: 43, width: 1 }),
        "Lean.Expr.hasLooseBVars" if nargs == 1 => return Some(Form::ExprHas { shift: 44, width: 20 }),
        "Lean.Expr.isBVar" if nargs == 1 => return Some(Form::ExprIs(0)),
        "Lean.Expr.isFVar" if nargs == 1 => return Some(Form::ExprIs(1)),
        "Lean.Expr.isMVar" if nargs == 1 => return Some(Form::ExprIs(2)),
        "Lean.Expr.isSort" if nargs == 1 => return Some(Form::ExprIs(3)),
        "Lean.Expr.isConst" if nargs == 1 => return Some(Form::ExprIs(4)),
        "Lean.Expr.isApp" if nargs == 1 => return Some(Form::ExprIs(5)),
        "Lean.Expr.isLambda" if nargs == 1 => return Some(Form::ExprIs(6)),
        "Lean.Expr.isForall" if nargs == 1 => return Some(Form::ExprIs(7)),
        "Lean.Expr.isLet" if nargs == 1 => return Some(Form::ExprIs(8)),
        "Lean.Expr.isLit" if nargs == 1 => return Some(Form::ExprIs(9)),
        "Lean.Expr.isMData" if nargs == 1 => return Some(Form::ExprIs(10)),
        "Lean.Expr.isProj" if nargs == 1 => return Some(Form::ExprIs(11)),
        "Lean.Expr.isAtomic" if nargs == 1 => return Some(Form::ExprIsAtomic),
        "Lean.Expr.cleanupAnnotations" if nargs == 1 => return Some(Form::ExprCleanup { strip_mdata: true }),
        "Lean.Expr.consumeTypeAnnotations" if nargs == 1 => return Some(Form::ExprCleanup { strip_mdata: false }),
        "Lean.Expr.consumeMData" if nargs == 1 => return Some(Form::ExprConsumeMData),
        "Lean.Expr.appFnCleanup" if nargs == 2 => return Some(Form::ExprAppFnCleanup),
        "Lean.Expr.getAppFn" if nargs == 1 => return Some(Form::ExprAppFn { mdata: false }),
        "Lean.Expr.getAppFn'" if nargs == 1 => return Some(Form::ExprAppFn { mdata: true }),
        "Lean.Expr.getAppNumArgs" if nargs == 1 => return Some(Form::ExprAppNumArgs { mdata: false }),
        "Lean.Expr.getAppNumArgs'" if nargs == 1 => return Some(Form::ExprAppNumArgs { mdata: true }),
        "Lean.Expr.isConstOf" if nargs == 2 => return Some(Form::ExprIsConstOf),
        "Lean.Expr.isAppOf" if nargs == 2 => return Some(Form::ExprIsAppOf),
        "Lean.Expr.isAppOfArity" if nargs == 3 => return Some(Form::ExprIsAppOfArity { mdata: false }),
        "Lean.Expr.isAppOfArity'" if nargs == 3 => return Some(Form::ExprIsAppOfArity { mdata: true }),
        "Lean.Expr.mkData" if nargs == 7 => return Some(Form::ExprMkData),
        "Lean.Level.mkData" if nargs == 4 => return Some(Form::LevelMkData),
        "Lean.Level.beq" if nargs == 2 => return Some(Form::LevelBeq),
        "Lean.Expr.hasLooseBVar" if nargs == 2 => return Some(Form::ExprHasLooseBVar),
        "Array.pop" if nargs == 2 => return Some(Form::ArrayPop),
        "Array.mkEmpty" | "Array.emptyWithCapacity" if nargs == 2 && !CHECKED && !lean_rt::native::HEAP_CHECK => return Some(Form::ArrayMkEmpty),
        "Array.propagateMark" if nargs == 4 => return Some(Form::ArrayPropagateMark),
        "ST.Prim.Ref.ptrEq" if nargs == 5 => return Some(Form::RefPtrEq),
        "ST.Prim.mkRef" if nargs == 4 && !CHECKED && !lean_rt::native::HEAP_CHECK => return Some(Form::RefMk),
        "Lean.Expr.fvar._override" | "Lean.mkFVar" if nargs == 1 && !CHECKED && !lean_rt::native::HEAP_CHECK => {
            return Some(Form::ExprVar { tag: 1, salt: 13, flag_bit: 40 });
        }
        "Lean.Expr.mvar._override" | "Lean.mkMVar" if nargs == 1 && !CHECKED && !lean_rt::native::HEAP_CHECK => {
            return Some(Form::ExprVar { tag: 2, salt: 17, flag_bit: 41 });
        }
        "Lean.Expr.const._override" | "Lean.mkConst" if nargs == 2 && !CHECKED && !lean_rt::native::HEAP_CHECK => {
            return Some(Form::ExprConst);
        }
        "Lean.Expr.lam._override" if nargs == 4 && !CHECKED && !lean_rt::native::HEAP_CHECK => {
            return Some(Form::ExprBinding(6));
        }
        "Lean.Expr.forallE._override" if nargs == 4 && !CHECKED && !lean_rt::native::HEAP_CHECK => {
            return Some(Form::ExprBinding(7));
        }
        "Lean.Expr.eqv" | "Lean.Expr.equal" if nargs == 2 => return Some(Form::ExprEqv),
        "String.Pos.Raw.next" | "String.Internal.next" if nargs == 2 => return Some(Form::StrNext),
        "String.Pos.Raw.next'" | "String.Pos.next" if nargs == 3 => return Some(Form::StrNext),
        "String.Pos.Raw.get" | "String.Internal.get" if nargs == 2 => return Some(Form::StrGet),
        "String.Pos.Raw.get'" | "String.decodeChar" if nargs == 3 => return Some(Form::StrGet),
        "String.Pos.Raw.atEnd" | "String.Internal.atEnd" if nargs == 2 => return Some(Form::StrAtEnd),
        "ByteArray.size" if nargs == 1 => return Some(Form::BytesSize { string: false }),
        "String.utf8ByteSize" if nargs == 1 => return Some(Form::BytesSize { string: true }),
        "ByteArray.get" if nargs == 3 => return Some(Form::ByteGet { string: false, usize: false }),
        "ByteArray.uget" if nargs == 3 => return Some(Form::ByteGet { string: false, usize: true }),
        "String.getUTF8Byte" if nargs == 3 => return Some(Form::ByteGet { string: true, usize: false }),
        "UInt8.ofNat" | "UInt16.ofNat" | "UInt32.ofNat" | "UInt64.ofNat" | "USize.ofNat" if nargs == 1 => {
            let bits = match name { "UInt8.ofNat" => 8, "UInt16.ofNat" => 16, "UInt32.ofNat" => 32, _ => 64 };
            return Some(Form::OfNat(bits));
        }
        "UInt8.ofNatLT" | "UInt16.ofNatLT" | "UInt32.ofNatLT" | "UInt64.ofNatLT" | "USize.ofNatLT" | "USize.ofNat32" if nargs == 2 => {
            let bits = match name { "UInt8.ofNatLT" => 8, "UInt16.ofNatLT" => 16, "UInt32.ofNatLT" => 32, _ => 64 };
            return Some(Form::OfNat(bits));
        }
        _ => {}
    }
    let bi = builtin(name)?;
    Some(match bi {
        Bi::NatAdd | Bi::NatSub | Bi::NatMul | Bi::NatDiv | Bi::NatMod | Bi::NatLand | Bi::NatLor | Bi::NatXor | Bi::NatShr | Bi::NatEq | Bi::NatLt | Bi::NatLe
        | Bi::IntEq | Bi::IntLt | Bi::IntLe | Bi::IntAdd | Bi::IntSub | Bi::IntMul if nargs == 2 => Form::Bi(bi),
        Bi::IntOfNat | Bi::IntNegSucc | Bi::IntNatAbs | Bi::IntNeg | Bi::IntDecNonneg if nargs == 1 => Form::Bi(bi),
        Bi::Add(_) | Bi::Sub(_) | Bi::Mul(_) | Bi::Land(_) | Bi::Lor(_) | Bi::Xor(_) | Bi::Shl(_) | Bi::Shr(_)
        | Bi::Eq(_) | Bi::Lt(_) | Bi::Le(_) if nargs == 2 => Form::Bi(bi),
        Bi::ToNat(_) | Bi::Trunc(_) if nargs == 1 => Form::Bi(bi),
        Bi::ArraySize | Bi::ArrayUSize if nargs == 2 => Form::Bi(bi),
        Bi::Get { .. } if nargs >= 3 => Form::Bi(bi),
        Bi::PtrAddr if nargs == 2 => Form::PtrAddr,
        Bi::NameEq if nargs == 2 => Form::NameEq,
        Bi::RefGet if nargs == 4 => Form::RefGet,
        Bi::RefTake if nargs == 4 => Form::RefTake,
        Bi::RefPut if nargs == 5 => Form::RefPut,
        Bi::RefSwap if nargs == 5 => Form::RefSwap,
        Bi::Push if nargs == 3 => Form::Push,
        Bi::Set { usize } if nargs >= 4 => Form::Set { usize },
        Bi::Swap if nargs >= 4 => Form::ArraySwap,
        Bi::GetD { owned } if nargs == 4 => Form::GetD { owned },
        Bi::MixHash if nargs == 2 => Form::MixHash,
        Bi::ExprData if nargs == 1 => Form::Host(bi),
        Bi::ExprMkAppData | Bi::ExprApp | Bi::NameStr | Bi::NameNum | Bi::NameLt | Bi::NameCmp if nargs == 2 => Form::Host(bi),
        _ => return None,
    })
}

struct Lits {
    items: Vec<(u64, String)>,
    by_text: FxHashMap<(u64, String), u32>,
}

impl Lits {
    fn get(&mut self, kind: u64, s: String) -> u32 {
        if let Some(&j) = self.by_text.get(&(kind, s.clone())) {
            return j;
        }
        let j = self.items.len() as u32;
        self.items.push((kind, s.clone()));
        self.by_text.insert((kind, s), j);
        j
    }
}

/// Whether a `tailcc` signature of `words` 8-byte parameters (the context included) gets one more, unused. LLVM's
/// AArch64 lowering has a callee own and pop its stack-argument area rounded up to 16 bytes, while a non-tail caller
/// passing an odd number of stack words reserves only those and may keep a spill slot in the 8 bytes after them, which
/// the callee's own tail calls then overwrite. On aarch64 every `tailcc` signature passes an even number of words on the
/// stack (the first 8 words go in registers). LLVM may drop the parameter again from a private function whose address is
/// not taken (`@stub.N`), which only tail calls reach: those round the area up as the callee does.
fn tail_padded(words: usize) -> bool {
    cfg!(target_arch = "aarch64") && words > 8 && (words - 8) % 2 == 1
}

/// Whether a non-tail call of a `tailcc` callee of `words` 8-byte parameters (padding included) goes through
/// `@leap.tshim.N` instead. On AArch64 a `tailcc` callee pops its stack arguments, and LLVM may place a spill reload
/// between the call and the caller's re-reserving `sub sp`, where the reload's frame offset is off by the popped bytes
/// (llvm/llvm-project#247777). The shim, a C-convention function that makes the `tailcc` call and returns, has nothing
/// live across that call; its own caller pops a C call's arguments itself. A tail call of such a callee stays direct, so
/// the function that makes it is `noinline` ([`Fun::wide_tail`]): inlined where its own call is not a tail call, its tail
/// call would become a non-tail one without a shim.
fn tail_shimmed(words: usize) -> bool {
    cfg!(target_arch = "aarch64") && words > 8
}

/// The shim of [`tail_shimmed`] calls of `words` words.
fn tail_shim_def(words: usize) -> String {
    let params: String = (1..words).map(|i| format!(", i64 %a{i}")).collect();
    format!("define linkonce_odr hidden i64 @leap.tshim.{words}(ptr %f, ptr %ctx{params}) noinline nounwind {{\n  %r = notail call tailcc i64 %f(ptr %ctx{params})\n  ret i64 %r\n}}\n")
}

/// An LLVM string constant's body.
fn bytes_lit(b: &[u8]) -> String {
    let mut s = String::with_capacity(b.len());
    for &c in b {
        if c.is_ascii_graphic() && c != b'"' && c != b'\\' || c == b' ' {
            s.push(c as char);
        } else {
            let _ = write!(s, "\\{c:02X}");
        }
    }
    s
}

struct Fun<'a> {
    out: String,
    tmp: u32,
    label: u32,
    code: &'a Code,
    /// This function's position in the module, which names its globals.
    fi: usize,
    /// The slots of the functions called directly, with the callee's symbol ([`direct_symbol`]) and arity.
    direct: &'a FxHashMap<u32, (String, usize)>,
    /// This function's slot, for calls of itself.
    me: u32,
    name: String,
    nparams: usize,
    nslots: usize,
    slots: &'a [Slot],
    lits: &'a mut Lits,
    prims: &'a mut Vec<(String, String)>,
    /// The word counts of the `tailcc` call shims this module's code uses ([`tail_shimmed`]).
    shims: &'a mut std::collections::BTreeSet<usize>,
    /// Whether the function makes a tail call whose non-tail form takes a shim ([`tail_shimmed`]).
    wide_tail: bool,
    /// The words of the argument buffer runtime calls take.
    buf: usize,
    /// Where the module's IR image is mapped, and its size.
    image: (usize, usize),
    /// Variables provably never external across the function (created by ctor/reuse/pap/box, mutated in place, or
    /// projected beyond any host external layout).
    always_plain: FxHashSet<u32>,
    /// The variables an enclosing `case` read the tag of as objects of a type the host never represents: their
    /// projections read their fields.
    plain: Vec<u32>,
    /// Whether a call's null object result reaches the `nullres` block: a trap's result, or one that is no object.
    null: bool,
    /// Whether the function accesses its module's slot/literal table (loaded once in `entry:`).
    used_table: bool,
}

impl Fun<'_> {
    fn t(&mut self) -> String {
        self.tmp += 1;
        format!("%t{}", self.tmp)
    }
    fn l(&mut self) -> String {
        self.label += 1;
        format!("l{}", self.label)
    }
    fn line(&mut self, s: &str) {
        self.out.push_str("  ");
        self.out.push_str(s);
        self.out.push('\n');
    }
    fn begin(&mut self, label: &str) {
        let _ = writeln!(self.out, "{label}:");
    }
    fn rd(&mut self, x: u32) -> String {
        let t = self.t();
        self.line(&format!("{t} = load i64, ptr %v{x}"));
        t
    }
    fn arg(&mut self, a: &Arg) -> String {
        match a {
            Arg::Var(x) => self.rd(*x),
            Arg::Erased => "1".into(),
        }
    }
    fn wr(&mut self, x: u32, v: &str) {
        self.line(&format!("store i64 {v}, ptr %v{x}"));
    }
    /// The address of byte `off` of object `o`.
    fn at(&mut self, o: &str, off: u64) -> String {
        let p = self.t();
        self.line(&format!("{p} = inttoptr i64 {o} to ptr"));
        if off == 0 {
            return p;
        }
        let q = self.t();
        self.line(&format!("{q} = getelementptr i8, ptr {p}, i64 {off}"));
        q
    }
    fn load(&mut self, ty: &str, o: &str, off: u64) -> String {
        let p = self.at(o, off);
        let v = self.t();
        self.line(&format!("{v} = load {ty}, ptr {p}"));
        if ty == "i64" {
            return v;
        }
        let w = self.t();
        self.line(&format!("{w} = zext {ty} {v} to i64"));
        w
    }
    /// Clear the cooperative visitation mark on an exclusive change to a compound's children.
    fn forget_children(&mut self, o: &str) {
        let raw = self.load("i16", o, layout::CS_SZ);
        let plus_one = self.t();
        self.line(&format!("{plus_one} = add i64 {raw}, 1"));
        let size = self.t();
        self.line(&format!("{size} = and i64 {plus_one}, -2"));
        self.store("i16", o, layout::CS_SZ, &size);
    }
    /// The signed reference count of object `o`, which another thread may update.
    fn load_rc(&mut self, o: &str) -> String {
        let p = self.at(o, layout::RC);
        let v = self.t();
        self.line(&format!("{v} = load atomic i32, ptr {p} monotonic, align 4"));
        v
    }
    fn store(&mut self, ty: &str, o: &str, off: u64, v: &str) {
        let p = self.at(o, off);
        let v = if ty == "i64" { v.to_string() } else {
            let w = self.t();
            self.line(&format!("{w} = trunc i64 {v} to {ty}"));
            w
        };
        self.line(&format!("store {ty} {v}, ptr {p}"));
    }
    /// The runtime entry point at `off` of the context.
    fn rt_fn(&mut self, off: u32) -> String {
        let p = self.t();
        self.line(&format!("{p} = getelementptr i8, ptr %ctx, i64 {off}"));
        let f = self.t();
        self.line(&format!("{f} = load ptr, ptr {p}"));
        f
    }
    /// Continue only when the call that gave `r` raised no trap: a call with an object result (`obj`) gives null after
    /// one (a trap returns 0, and no object or boxed scalar is 0), any other sets the context's flag.
    fn check_result(&mut self, r: &str, obj: bool) {
        if !obj { return self.check(); }
        let c = self.t();
        self.line(&format!("{c} = icmp eq i64 {r}, 0"));
        let ok = self.l();
        self.line(&format!("br i1 {c}, label %nullres, label %{ok}, !prof !0"));
        self.null = true;
        self.begin(&ok);
    }
    /// Continue only when no trap was raised.
    fn check(&mut self) {
        let p = self.t();
        self.line(&format!("{p} = load i64, ptr %ctx"));
        let c = self.t();
        self.line(&format!("{c} = icmp ne i64 {p}, 0"));
        let ok = self.l();
        self.line(&format!("br i1 {c}, label %trap, label %{ok}, !prof !0"));
        self.begin(&ok);
    }
    /// The word `i` of the module's table (loaded once per function in `entry:`).
    fn table(&mut self, i: usize) -> String {
        self.used_table = true;
        let p = self.t();
        self.line(&format!("{p} = getelementptr i64, ptr %mod.tab, i64 {i}"));
        p
    }
    /// A call of the runtime's function `name` (one of [`COLD`]) on `args`, through its thunk.
    fn cold(&mut self, name: &str, ret: &str, args: &str) -> Option<String> {
        let sep = if args.is_empty() { "" } else { ", " };
        if ret == "void" {
            self.line(&format!("call preserve_mostcc void @cold.{name}(ptr %ctx{sep}{args})"));
            return None;
        }
        let r = self.t();
        self.line(&format!("{r} = call preserve_mostcc {ret} @cold.{name}(ptr %ctx{sep}{args})"));
        Some(r)
    }
    /// Store `vs` in the argument buffer.
    fn fill_buf(&mut self, vs: &[String]) {
        self.buf = self.buf.max(vs.len().max(1));
        for (i, v) in vs.iter().enumerate() {
            let p = self.t();
            self.line(&format!("{p} = getelementptr i64, ptr %buf, i64 {i}"));
            self.line(&format!("store i64 {v}, ptr {p}"));
        }
    }
    fn is_scalar(&mut self, o: &str) -> String {
        let a = self.t();
        self.line(&format!("{a} = and i64 {o}, 1"));
        let c = self.t();
        self.line(&format!("{c} = icmp ne i64 {a}, 0"));
        c
    }
    fn bx(&mut self, v: &str) -> String {
        let a = self.t();
        self.line(&format!("{a} = shl i64 {v}, 1"));
        let b = self.t();
        self.line(&format!("{b} = or i64 {a}, 1"));
        b
    }
    fn unbx(&mut self, v: &str) -> String {
        let a = self.t();
        self.line(&format!("{a} = lshr i64 {v}, 1"));
        a
    }
    fn inc_n(&mut self, o: &str, n: u32) {
        self.live(o);
        self.line(&format!("call void @lean_inc(i64 {o}, i32 {n})"));
    }
    fn dec_obj(&mut self, o: &str) {
        self.live(o);
        self.line(&format!("call void @lean_dec(ptr %ctx, i64 {o})"));
    }
    /// With [`CHECKED`], that `o` (an object or a scalar) is not freed.
    fn live(&mut self, o: &str) {
        if CHECKED {
            let f = self.rt_fn(LIVE);
            self.line(&format!("call void {f}(i64 {o})"));
        }
    }
    /// A value of type `ty` from either of two branches.
    fn phi(&mut self, a: (&str, &str), b: (&str, &str)) -> String {
        let r = self.t();
        self.line(&format!("{r} = phi i64 [ {}, %{} ], [ {}, %{} ]", a.0, a.1, b.0, b.1));
        r
    }
    /// The current block's label, for a `phi`: the last label begun.
    fn cur(&self) -> String {
        let start = self.out.rfind(":\n").expect("a block");
        let line = self.out[..start].rfind('\n').map_or(0, |i| i + 1);
        self.out[line..start].to_string()
    }
    #[inline]
    fn is_plain(&self, y: u32) -> bool {
        self.always_plain.contains(&y) || self.plain.contains(&y)
    }
    /// `proj[i] o`, the host's for an external object: `@cold.ext_proj` checks `EXTERNAL_FIELDS` before asking the host.
    fn proj(&mut self, o: &str, i: u32) -> String {
        self.live(o);
        let tg = self.load("i8", o, layout::TAG);
        let c = self.t();
        self.line(&format!("{c} = icmp eq i64 {tg}, {EXTERNAL}"));
        let (ext, own, done) = (self.l(), self.l(), self.l());
        self.line(&format!("br i1 {c}, label %{ext}, label %{own}, !prof !0"));
        self.begin(&ext);
        let ve = self.cold("ext_proj", "i64", &format!("i64 {o}, i64 {i}")).unwrap();
        self.check();
        let ext_end = self.cur();
        self.line(&format!("br label %{done}"));
        self.begin(&own);
        let vo = self.load("i64", o, layout::ctor_word(i as u64));
        self.line(&format!("br label %{done}"));
        self.begin(&done);
        self.phi((&ve, &ext_end), (&vo, &own))
    }
    /// The constructor tag of a value of a type the host never represents (none of [`HOST_CASED`]): the object's
    /// own, or the boxed scalar's.
    fn plain_tag(&mut self, v: &str) -> String {
        self.live(v);
        let s = self.is_scalar(v);
        let (sc, ob, done) = (self.l(), self.l(), self.l());
        self.line(&format!("br i1 {s}, label %{sc}, label %{ob}"));
        self.begin(&sc);
        let ts = self.unbx(v);
        self.line(&format!("br label %{done}"));
        self.begin(&ob);
        let tg = self.load("i8", v, layout::TAG);
        self.line(&format!("br label %{done}"));
        self.begin(&done);
        self.phi((&ts, &sc), (&tg, &ob))
    }
    /// The constructor tag of a value of an object type, the host's for an external object.
    fn obj_tag(&mut self, v: &str) -> String {
        self.live(v);
        let s = self.is_scalar(v);
        let (sc, ob, ext, done) = (self.l(), self.l(), self.l(), self.l());
        self.line(&format!("br i1 {s}, label %{sc}, label %{ob}"));
        self.begin(&sc);
        let ts = self.unbx(v);
        self.line(&format!("br label %{done}"));
        self.begin(&ob);
        let tg = self.load("i8", v, layout::TAG);
        let c = self.t();
        self.line(&format!("{c} = icmp eq i64 {tg}, {EXTERNAL}"));
        let ob_end = self.l();
        self.line(&format!("br i1 {c}, label %{ext}, label %{ob_end}, !prof !0"));
        self.begin(&ext);
        let te = self.cold("ext_tag", "i64", &format!("i64 {v}")).unwrap();
        self.check();
        let ext_end = self.cur();
        self.line(&format!("br label %{done}"));
        self.begin(&ob_end);
        self.line(&format!("br label %{done}"));
        self.begin(&done);
        let r = self.t();
        self.line(&format!("{r} = phi i64 [ {ts}, %{sc} ], [ {te}, %{ext_end} ], [ {tg}, %{ob_end} ]"));
        r
    }
    /// Raise a trap with message `msg` and return.
    fn trap(&mut self, msg: &str) {
        self.tmp += 1;
        let g = format!("@msg.{}.{}", self.fi, self.tmp);
        self.cold("trap", "void", &format!("ptr {g}, i64 {}", msg.len()));
        self.line("ret i64 0");
        MSGS.with(|m| m.borrow_mut().push((g, msg.as_bytes().to_vec())));
    }
    /// A constructor object, its header set and its scalar area zeroed, as `obj::alloc_ctor` makes it: a small one from
    /// the thread's free list when it has a cell (`obj::small_lists`), else from the runtime.
    fn alloc_ctor(&mut self, tag: u32, objs: u32, scalars: u32) -> String {
        let sz = (8 + 8 * objs as u64 + scalars as u64 + 7) & !7;
        if sz > lean_rt::obj::SMALL_BYTES as u64 {
            let f = self.rt_fn(ALLOC_CTOR);
            let o = self.t();
            self.line(&format!("{o} = call i64 {f}(i64 {tag}, i64 {objs}, i64 {scalars})"));
            return o;
        }
        let hp = self.t();
        self.line(&format!("{hp} = getelementptr i8, ptr %ctx, i64 {HEADS}"));
        let heads = self.t();
        self.line(&format!("{heads} = load ptr, ptr {hp}"));
        let list = self.t();
        self.line(&format!("{list} = getelementptr ptr, ptr {heads}, i64 {}", sz / 8));
        let cell = self.t();
        self.line(&format!("{cell} = load ptr, ptr {list}"));
        let none = self.t();
        self.line(&format!("{none} = icmp eq ptr {cell}, null"));
        let (fast, slow, done) = (self.l(), self.l(), self.l());
        self.line(&format!("br i1 {none}, label %{slow}, label %{fast}, !prof !0"));
        self.begin(&fast);
        if lean_rt::native::HEAP_CHECK {
            let f = self.rt_fn(POP_CHECK);
            let w = self.t();
            self.line(&format!("{w} = ptrtoint ptr {cell} to i64"));
            self.line(&format!("call void {f}(i64 {w}, i64 {})", sz / 8));
        }
        let next = self.t();
        self.line(&format!("{next} = load ptr, ptr {cell}"));
        self.line(&format!("store ptr {next}, ptr {list}"));
        let bp = self.t();
        self.line(&format!("{bp} = getelementptr i8, ptr %ctx, i64 {BEATS}"));
        let beats = self.t();
        self.line(&format!("{beats} = load ptr, ptr {bp}"));
        let b = self.t();
        self.line(&format!("{b} = load i64, ptr {beats}"));
        let b1 = self.t();
        self.line(&format!("{b1} = add i64 {b}, 1"));
        self.line(&format!("store i64 {b1}, ptr {beats}"));
        // The header: count 1, byte size, object fields, tag.
        let header = layout::header_word(1, sz as u16, objs as u8, tag as u8);
        self.line(&format!("store i64 {}, ptr {cell}", header as i64));
        for w in (1 + objs as u64)..(sz / 8) {
            let p = self.t();
            self.line(&format!("{p} = getelementptr i64, ptr {cell}, i64 {w}"));
            self.line(&format!("store i64 0, ptr {p}"));
        }
        let o_fast = self.t();
        self.line(&format!("{o_fast} = ptrtoint ptr {cell} to i64"));
        self.line(&format!("br label %{done}"));
        self.begin(&slow);
        let o_slow = self.cold("alloc_ctor", "i64", &format!("i64 {tag}, i64 {objs}, i64 {scalars}")).unwrap();
        self.line(&format!("br label %{done}"));
        self.begin(&done);
        self.phi((&o_fast, &fast), (&o_slow, &slow))
    }

    /// A call of slot `k` on argument words `vs`, through the table.
    fn call_slot(&mut self, k: u32, vs: &[String], tail: bool) -> String {
        self.call_slot_as(k, vs, tail, false)
    }

    /// [`Self::call_slot`] of a callee whose result is an object when `obj` (its trap shows in the result).
    fn call_slot_as(&mut self, k: u32, vs: &[String], tail: bool, obj: bool) -> String {
        if let Some((sym, nparams)) = self.direct.get(&k)
            && *nparams == vs.len()
        {
            let r = self.t();
            let mut args: Vec<String> = std::iter::once("ptr %ctx".to_string()).chain(vs.iter().map(|v| format!("i64 {v}"))).collect();
            if tail_padded(args.len()) { args.push("i64 0".into()); }
            if !tail && tail_shimmed(args.len()) {
                self.shims.insert(args.len());
                self.line(&format!("{r} = call i64 @leap.tshim.{}(ptr {sym}, {})", args.len(), args.join(", ")));
            } else {
                self.wide_tail |= tail_shimmed(args.len());
                self.line(&format!("{r} = {}call tailcc i64 {sym}({})", if tail { "tail " } else { "" }, args.join(", ")));
            }
            if !tail {
                self.check_result(&r, obj);
            }
            return r;
        }
        // A primitive callee (`lean_rt::native::PRIM_BIT`, set when its stub first ran) is called through the
        // runtime here, without its stub.
        let wp = self.table(SLOT_WORDS * k as usize + 1);
        let w = self.t();
        self.line(&format!("{w} = load i64, ptr {wp}"));
        let bit = self.t();
        self.line(&format!("{bit} = icmp slt i64 {w}, 0"));
        let (prim, code) = (self.l(), self.l());
        self.line(&format!("br i1 {bit}, label %{prim}, label %{code}"));
        self.begin(&prim);
        let fid = self.t();
        self.line(&format!("{fid} = and i64 {w}, {}", 0xffff_ffffi64));
        let fid1 = self.t();
        self.line(&format!("{fid1} = sub i64 {fid}, 1"));
        self.fill_buf(vs);
        let cf = self.rt_fn(CALL);
        let rp = self.t();
        self.line(&format!("{rp} = call i64 {cf}(ptr %ctx, i64 {fid1}, ptr %buf, i64 {})", vs.len()));
        let prim_end = if tail {
            self.line(&format!("ret i64 {rp}"));
            None
        } else {
            self.check_result(&rp, obj);
            let e = self.cur();
            Some(e)
        };
        let join = self.l();
        if prim_end.is_some() {
            self.line(&format!("br label %{join}"));
        }
        self.begin(&code);
        let p = self.table(SLOT_WORDS * k as usize);
        let f = self.t();
        self.line(&format!("{f} = load ptr, ptr {p}"));
        let r = self.t();
        let mut args: Vec<String> = std::iter::once("ptr %ctx".to_string()).chain(vs.iter().map(|v| format!("i64 {v}"))).collect();
        if tail_padded(args.len()) { args.push("i64 0".into()); }
        if !tail && tail_shimmed(args.len()) {
            self.shims.insert(args.len());
            self.line(&format!("{r} = call i64 @leap.tshim.{}(ptr {f}, {})", args.len(), args.join(", ")));
        } else {
            self.wide_tail |= tail_shimmed(args.len());
            self.line(&format!("{r} = {}call tailcc i64 {f}({})", if tail { "tail " } else { "" }, args.join(", ")));
        }
        let Some(prim_end) = prim_end else { return r };
        self.check_result(&r, obj);
        let code_end = self.cur();
        self.line(&format!("br label %{join}"));
        self.begin(&join);
        self.phi((&rp, &prim_end), (&r, &code_end))
    }

    /// The value of the nullary function of slot `k`.
    fn constant(&mut self, k: u32) -> String {
        let slot = self.table(SLOT_WORDS * k as usize);
        let rp = self.table(SLOT_WORDS * k as usize + 3);
        let ready = self.t();
        self.line(&format!("{ready} = load i64, ptr {rp}"));
        let c = self.t();
        self.line(&format!("{c} = icmp ne i64 {ready}, 0"));
        let (hit, miss, done) = (self.l(), self.l(), self.l());
        self.line(&format!("br i1 {c}, label %{hit}, label %{miss}"));
        self.begin(&hit);
        let vp = self.table(SLOT_WORDS * k as usize + 2);
        let vh = self.t();
        self.line(&format!("{vh} = load i64, ptr {vp}"));
        self.line(&format!("br label %{done}"));
        self.begin(&miss);
        let vm = self.cold("constant", "i64", &format!("ptr {slot}, ptr @slot.name.{k}")).unwrap();
        self.check();
        let miss_end = self.cur();
        self.line(&format!("br label %{done}"));
        self.begin(&done);
        self.phi((&vh, &hit), (&vm, &miss_end))
    }

    /// Mark `NativeCtx::file_name_observed` if the string object `s` is the active tracked `fileName`.
    fn observe_str(&mut self, s: &str) {
        let p = self.t();
        self.line(&format!("{p} = getelementptr i8, ptr %ctx, i64 {FILE_NAME_PTR}"));
        let tracked = self.t();
        self.line(&format!("{tracked} = load i64, ptr {p}"));
        let hit = self.t();
        self.line(&format!("{hit} = icmp eq i64 {s}, {tracked}"));
        let (mark, cont) = (self.l(), self.l());
        self.line(&format!("br i1 {hit}, label %{mark}, label %{cont}"));
        self.begin(&mark);
        let op = self.t();
        self.line(&format!("{op} = getelementptr i8, ptr %ctx, i64 {FILE_NAME_OBSERVED}"));
        self.line(&format!("store i64 1, ptr {op}"));
        self.line(&format!("br label %{cont}"));
        self.begin(&cont);
    }

    /// An inline form on argument words `vs`, calling slot `k` where it does not apply.
    fn inline(&mut self, bi: Bi, k: u32, vs: &[String]) -> String {
        let mask = |bits: u8| if bits == 64 { u64::MAX } else { (1u64 << bits) - 1 };
        let bin = |me: &mut Self, op: &str, bits: u8| {
            let r = me.t();
            me.line(&format!("{r} = {op} i64 {}, {}", vs[0], vs[1]));
            if bits == 64 { r } else {
                let m = me.t();
                me.line(&format!("{m} = and i64 {r}, {}", mask(bits)));
                m
            }
        };
        let cmp = |me: &mut Self, pred: &str| {
            let c = me.t();
            me.line(&format!("{c} = icmp {pred} i64 {}, {}", vs[0], vs[1]));
            let r = me.t();
            me.line(&format!("{r} = zext i1 {c} to i64"));
            r
        };
        match bi {
            Bi::Add(b) => bin(self, "add", b),
            Bi::Sub(b) => bin(self, "sub", b),
            Bi::Mul(b) => bin(self, "mul", b),
            Bi::Land(b) => bin(self, "and", b),
            Bi::Lor(b) => bin(self, "or", b),
            Bi::Xor(b) => bin(self, "xor", b),
            Bi::Shl(b) | Bi::Shr(b) => {
                let s = self.t();
                self.line(&format!("{s} = urem i64 {}, {b}", vs[1]));
                let r = self.t();
                self.line(&format!("{r} = {} i64 {}, {s}", if matches!(bi, Bi::Shl(_)) { "shl" } else { "lshr" }, vs[0]));
                if b == 64 { r } else {
                    let m = self.t();
                    self.line(&format!("{m} = and i64 {r}, {}", mask(b)));
                    m
                }
            }
            Bi::Eq(_) => cmp(self, "eq"),
            Bi::Lt(_) => cmp(self, "ult"),
            Bi::Le(_) => cmp(self, "ule"),
            Bi::Trunc(b) => {
                if b == 64 { vs[0].clone() } else {
                    let m = self.t();
                    self.line(&format!("{m} = and i64 {}, {}", vs[0], mask(b)));
                    m
                }
            }
            Bi::ArraySize | Bi::ArrayUSize => {
                self.checked_array(&vs[1]);
                let n = self.load("i64", &vs[1], layout::ARRAY_SIZE);
                if bi == Bi::ArraySize { self.bx(&n) } else { n }
            }
            Bi::Get { owned, usize } => {
                self.checked_array(&vs[1]);
                let i = if usize { vs[2].clone() } else { self.unbx(&vs[2]) };
                let off = self.t();
                self.line(&format!("{off} = shl i64 {i}, 3"));
                let base = self.at(&vs[1], layout::ARRAY_DATA);
                let p = self.t();
                self.line(&format!("{p} = getelementptr i8, ptr {base}, i64 {off}"));
                let x = self.t();
                self.line(&format!("{x} = load i64, ptr {p}"));
                if owned { self.inc_n(&x, 1); }
                x
            }
            _ => {
                // Forms with a fallback: the common case in `fast`, else the primitive.
                let (fast, slow, done) = (self.l(), self.l(), self.l());
                match bi {
                    Bi::NatEq | Bi::NatLt | Bi::NatLe | Bi::IntEq | Bi::IntLt | Bi::IntLe | Bi::IntAdd | Bi::IntSub | Bi::IntMul => {
                        self.live(&vs[0]);
                        self.live(&vs[1]);
                    }
                    Bi::IntOfNat | Bi::IntNegSucc | Bi::IntNatAbs | Bi::IntNeg | Bi::IntDecNonneg => {
                        self.live(&vs[0]);
                    }
                    _ => {}
                }
                let cond = match bi {
                    Bi::ToNat(_) => {
                        let c = self.t();
                        self.line(&format!("{c} = icmp ule i64 {}, {MAX_SMALL_NAT}", vs[0]));
                        c
                    }
                    Bi::NatEq | Bi::NatLt | Bi::NatLe | Bi::IntEq => {
                        let o = self.t();
                        self.line(&format!("{o} = or i64 {}, {}", vs[0], vs[1]));
                        self.is_scalar(&o)
                    }
                    Bi::IntOfNat => {
                        // A big `Nat` (non-scalar MPZ > 2^63-1) or a small `Nat <= i32::MAX` (hi 32 bits == 0) is already a canonical `Int`.
                        let lo = self.t();
                        self.line(&format!("{lo} = and i64 {}, 1", vs[0]));
                        let big = self.t();
                        self.line(&format!("{big} = icmp eq i64 {lo}, 0"));
                        let hi = self.t();
                        self.line(&format!("{hi} = lshr i64 {}, 32", vs[0]));
                        let small = self.t();
                        self.line(&format!("{small} = icmp eq i64 {hi}, 0"));
                        let ok = self.t();
                        self.line(&format!("{ok} = or i1 {big}, {small}"));
                        ok
                    }
                    Bi::IntNegSucc => {
                        // Scalar (`bit 0 == 1`) with `0 <= n <= i32::MAX` (`bits 32..63 == 0`).
                        let m = self.t();
                        self.line(&format!("{m} = and i64 {}, -4294967295", vs[0]));
                        let c = self.t();
                        self.line(&format!("{c} = icmp eq i64 {m}, 1"));
                        c
                    }
                    Bi::IntNatAbs | Bi::IntDecNonneg => self.is_scalar(&vs[0]),
                    Bi::IntNeg => {
                        // Scalar and not `i32::MIN` (`((0x8000_0000u64) << 1) | 1 == 4294967297`), whose negation overflows `i32`.
                        let sc = self.is_scalar(&vs[0]);
                        let not_min = self.t();
                        self.line(&format!("{not_min} = icmp ne i64 {}, 4294967297", vs[0]));
                        let ok = self.t();
                        self.line(&format!("{ok} = and i1 {sc}, {not_min}"));
                        ok
                    }
                    _ => {
                        let a = self.t();
                        self.line(&format!("{a} = and i64 {}, {}", vs[0], vs[1]));
                        self.is_scalar(&a)
                    }
                };
                self.line(&format!("br i1 {cond}, label %{fast}, label %{slow}"));
                self.begin(&fast);
                let (x, y) = if matches!(
                    bi,
                    Bi::ToNat(_) | Bi::NatEq | Bi::NatLt | Bi::NatLe
                    | Bi::IntOfNat | Bi::IntNegSucc | Bi::IntNatAbs | Bi::IntNeg | Bi::IntDecNonneg
                    | Bi::IntEq | Bi::IntLt | Bi::IntLe | Bi::IntAdd | Bi::IntSub | Bi::IntMul
                ) {
                    (String::new(), String::new())
                } else {
                    (self.unbx(&vs[0]), self.unbx(&vs[1]))
                };
                // A result that may not be small branches to `slow` too.
                let v = match bi {
                    Bi::NatEq | Bi::IntEq => {
                        let c = self.t();
                        self.line(&format!("{c} = icmp eq i64 {}, {}", vs[0], vs[1]));
                        let r = self.t();
                        self.line(&format!("{r} = zext i1 {c} to i64"));
                        r
                    }
                    Bi::NatLt | Bi::NatLe => {
                        let both_w = self.t();
                        self.line(&format!("{both_w} = and i64 {}, {}", vs[0], vs[1]));
                        let both = self.is_scalar(&both_w);
                        let c = self.t();
                        self.line(&format!("{c} = icmp {} i64 {}, {}", if bi == Bi::NatLt { "ult" } else { "ule" }, vs[0], vs[1]));
                        let a_sc = self.is_scalar(&vs[0]);
                        let res = self.t();
                        self.line(&format!("{res} = select i1 {both}, i1 {c}, i1 {a_sc}"));
                        let r = self.t();
                        self.line(&format!("{r} = zext i1 {res} to i64"));
                        r
                    }
                    Bi::IntOfNat => vs[0].clone(),
                    Bi::IntNegSucc => {
                        let u = self.unbx(&vs[0]);
                        let u32v = self.t();
                        self.line(&format!("{u32v} = trunc i64 {u} to i32"));
                        let inv = self.t();
                        self.line(&format!("{inv} = xor i32 {u32v}, -1"));
                        let z = self.t();
                        self.line(&format!("{z} = zext i32 {inv} to i64"));
                        self.bx(&z)
                    }
                    Bi::IntNatAbs => {
                        let u = self.unbx(&vs[0]);
                        let s32 = self.t();
                        self.line(&format!("{s32} = trunc i64 {u} to i32"));
                        let neg = self.t();
                        self.line(&format!("{neg} = sub i32 0, {s32}"));
                        let is_neg = self.t();
                        self.line(&format!("{is_neg} = icmp slt i32 {s32}, 0"));
                        let abs32 = self.t();
                        self.line(&format!("{abs32} = select i1 {is_neg}, i32 {neg}, i32 {s32}"));
                        let abs64 = self.t();
                        self.line(&format!("{abs64} = zext i32 {abs32} to i64"));
                        self.bx(&abs64)
                    }
                    Bi::IntNeg => {
                        let u = self.unbx(&vs[0]);
                        let s32 = self.t();
                        self.line(&format!("{s32} = trunc i64 {u} to i32"));
                        let neg = self.t();
                        self.line(&format!("{neg} = sub i32 0, {s32}"));
                        let z = self.t();
                        self.line(&format!("{z} = zext i32 {neg} to i64"));
                        self.bx(&z)
                    }
                    Bi::IntDecNonneg => {
                        let u = self.unbx(&vs[0]);
                        let s32 = self.t();
                        self.line(&format!("{s32} = trunc i64 {u} to i32"));
                        let c = self.t();
                        self.line(&format!("{c} = icmp sge i32 {s32}, 0"));
                        let r = self.t();
                        self.line(&format!("{r} = zext i1 {c} to i64"));
                        r
                    }
                    Bi::IntLt | Bi::IntLe => {
                        let ua = self.unbx(&vs[0]);
                        let ub = self.unbx(&vs[1]);
                        let sa = self.t();
                        let sb = self.t();
                        self.line(&format!("{sa} = trunc i64 {ua} to i32"));
                        self.line(&format!("{sb} = trunc i64 {ub} to i32"));
                        let c = self.t();
                        self.line(&format!("{c} = icmp {} i32 {sa}, {sb}", if bi == Bi::IntLt { "slt" } else { "sle" }));
                        let r = self.t();
                        self.line(&format!("{r} = zext i1 {c} to i64"));
                        r
                    }
                    Bi::IntAdd | Bi::IntSub | Bi::IntMul => {
                        let ua = self.unbx(&vs[0]);
                        let ub = self.unbx(&vs[1]);
                        let sa = self.t();
                        let sb = self.t();
                        self.line(&format!("{sa} = trunc i64 {ua} to i32"));
                        self.line(&format!("{sb} = trunc i64 {ub} to i32"));
                        let op = match bi { Bi::IntAdd => "sadd", Bi::IntSub => "ssub", _ => "smul" };
                        let w = self.t();
                        let r32 = self.t();
                        let ov = self.t();
                        self.line(&format!("{w} = call {{ i32, i1 }} @llvm.{op}.with.overflow.i32(i32 {sa}, i32 {sb})"));
                        self.line(&format!("{r32} = extractvalue {{ i32, i1 }} {w}, 0"));
                        self.line(&format!("{ov} = extractvalue {{ i32, i1 }} {w}, 1"));
                        let fit = self.l();
                        self.line(&format!("br i1 {ov}, label %{slow}, label %{fit}"));
                        self.begin(&fit);
                        let z = self.t();
                        self.line(&format!("{z} = zext i32 {r32} to i64"));
                        self.bx(&z)
                    }
                    Bi::NatSub => {
                        let c = self.t();
                        self.line(&format!("{c} = icmp ugt i64 {x}, {y}"));
                        let d = self.t();
                        self.line(&format!("{d} = sub i64 {x}, {y}"));
                        let r = self.t();
                        self.line(&format!("{r} = select i1 {c}, i64 {d}, i64 0"));
                        self.bx(&r)
                    }
                    Bi::NatDiv | Bi::NatMod => {
                        let z = self.t();
                        self.line(&format!("{z} = icmp eq i64 {y}, 0"));
                        // Divide by 1 where the divisor is 0, so as not to trap; the result is then chosen.
                        let d = self.t();
                        self.line(&format!("{d} = select i1 {z}, i64 1, i64 {y}"));
                        let q = self.t();
                        self.line(&format!("{q} = {} i64 {x}, {d}", if bi == Bi::NatDiv { "udiv" } else { "urem" }));
                        let r = self.t();
                        self.line(&format!("{r} = select i1 {z}, i64 {}, i64 {q}", if bi == Bi::NatDiv { "0".to_string() } else { x.clone() }));
                        self.bx(&r)
                    }
                    Bi::NatLand | Bi::NatLor | Bi::NatXor => {
                        let op = match bi { Bi::NatLand => "and", Bi::NatLor => "or", _ => "xor" };
                        let r = self.t();
                        self.line(&format!("{r} = {op} i64 {x}, {y}"));
                        self.bx(&r)
                    }
                    Bi::NatShr => {
                        let big = self.t();
                        self.line(&format!("{big} = icmp uge i64 {y}, 63"));
                        let cy = self.t();
                        self.line(&format!("{cy} = select i1 {big}, i64 0, i64 {y}"));
                        let sh = self.t();
                        self.line(&format!("{sh} = lshr i64 {x}, {cy}"));
                        let r = self.t();
                        self.line(&format!("{r} = select i1 {big}, i64 0, i64 {sh}"));
                        self.bx(&r)
                    }
                    Bi::NatAdd | Bi::NatMul => {
                        let r = self.t();
                        let o = self.t();
                        let w = self.t();
                        let op = if bi == Bi::NatAdd { "uadd" } else { "umul" };
                        self.line(&format!("{w} = call {{ i64, i1 }} @llvm.{op}.with.overflow.i64(i64 {x}, i64 {y})"));
                        self.line(&format!("{r} = extractvalue {{ i64, i1 }} {w}, 0"));
                        self.line(&format!("{o} = extractvalue {{ i64, i1 }} {w}, 1"));
                        let big = self.t();
                        self.line(&format!("{big} = icmp ugt i64 {r}, {MAX_SMALL_NAT}"));
                        let bad = self.t();
                        self.line(&format!("{bad} = or i1 {o}, {big}"));
                        let fit = self.l();
                        self.line(&format!("br i1 {bad}, label %{slow}, label %{fit}"));
                        self.begin(&fit);
                        self.bx(&r)
                    }
                    Bi::ToNat(_) => self.bx(&vs[0]),
                    _ => unreachable!("{bi:?}"),
                };
                let fast_end = self.cur();
                self.line(&format!("br label %{done}"));
                self.begin(&slow);
                let s = self.call_slot(k, vs, false);
                let slow_end = self.cur();
                self.line(&format!("br label %{done}"));
                self.begin(&done);
                self.phi((&v, &fast_end), (&s, &slow_end))
            }
        }
    }

    /// An inline form on objects (or `mixHash`) on argument words `vs`, calling slot `k` where it does not apply.
    fn inline_obj(&mut self, form: Form, k: u32, vs: &[String]) -> String {
        match form {
            Form::Push | Form::Set { .. } | Form::ArrayPop => self.checked_array(&vs[1]),
            Form::GetD { .. } | Form::ArrayPropagateMark => self.checked_array(&vs[2]),
            _ => {}
        }
        match form {
            Form::NameHash { mix_zero } => {
                let n = &vs[0];
                let s = self.is_scalar(n);
                let (sc, ob, done) = (self.l(), self.l(), self.l());
                self.line(&format!("br i1 {s}, label %{sc}, label %{ob}"));
                self.begin(&sc);
                self.line(&format!("br label %{done}"));
                self.begin(&ob);
                self.live(n);
                let h = self.load("i64", n, layout::ctor_scalar(2, 0));
                self.line(&format!("br label %{done}"));
                self.begin(&done);
                let raw = self.phi(("1723", &sc), (&h, &ob));
                return if mix_zero { self.mix_hash("0", &raw) } else { raw };
            }
            Form::ExprHash | Form::ExprHas { .. } | Form::ExprIs(_) | Form::ExprIsAtomic => {
                let o = &vs[0];
                self.live(o);
                let tg = self.load("i8", o, layout::TAG);
                let ext = self.t();
                self.line(&format!("{ext} = icmp eq i64 {tg}, {EXTERNAL}"));
                let (fast, slow, done) = (self.l(), self.l(), self.l());
                self.line(&format!("br i1 {ext}, label %{slow}, label %{fast}, !prof !1"));
                self.begin(&fast);
                let v = match form {
                    Form::ExprHash => {
                        let d = self.expr_data(o);
                        let h = self.t();
                        self.line(&format!("{h} = and i64 {d}, 4294967295"));
                        h
                    }
                    Form::ExprHas { shift, width } => {
                        let d = self.expr_data(o);
                        let mask = ((1u64 << width) - 1) << shift;
                        let m = self.t();
                        self.line(&format!("{m} = and i64 {d}, {mask}"));
                        let c = self.t();
                        self.line(&format!("{c} = icmp ne i64 {m}, 0"));
                        let r = self.t();
                        self.line(&format!("{r} = zext i1 {c} to i64"));
                        r
                    }
                    Form::ExprIs(expected) => {
                        let c = self.t();
                        self.line(&format!("{c} = icmp eq i64 {tg}, {expected}"));
                        let r = self.t();
                        self.line(&format!("{r} = zext i1 {c} to i64"));
                        r
                    }
                    Form::ExprIsAtomic => {
                        let c1 = self.t();
                        self.line(&format!("{c1} = icmp ule i64 {tg}, 4"));
                        let c2 = self.t();
                        self.line(&format!("{c2} = icmp eq i64 {tg}, 9"));
                        let c = self.t();
                        self.line(&format!("{c} = or i1 {c1}, {c2}"));
                        let r = self.t();
                        self.line(&format!("{r} = zext i1 {c} to i64"));
                        r
                    }
                    _ => unreachable!(),
                };
                let fast_end = self.cur();
                self.line(&format!("br label %{done}"));
                self.begin(&slow);
                let s = self.call_slot(k, vs, false);
                let slow_end = self.cur();
                self.line(&format!("br label %{done}"));
                self.begin(&done);
                return self.phi((&v, &fast_end), (&s, &slow_end));
            }
            Form::PtrAddr => {
                // `obj::note_addr_use`, through the context's pointer to the thread's count.
                let cp = self.t();
                self.line(&format!("{cp} = getelementptr i8, ptr %ctx, i64 {ADDR_USES}"));
                let cell = self.t();
                self.line(&format!("{cell} = load ptr, ptr {cp}"));
                let n = self.t();
                self.line(&format!("{n} = load i64, ptr {cell}"));
                let n1 = self.t();
                self.line(&format!("{n1} = add i64 {n}, 1"));
                self.line(&format!("store i64 {n1}, ptr {cell}"));
                return vs[1].clone();
            }
            Form::BytesSize { string } => {
                // `lean_byte_array_size`, `lean_string_utf8_byte_size`: the size field, a string's without its
                // terminator.
                if string { self.observe_str(&vs[0]); }
                let n = self.load("i64", &vs[0], if string { layout::STRING_SIZE } else { layout::ARRAY_SIZE });
                let size = if string {
                    let m = self.t();
                    self.line(&format!("{m} = sub i64 {n}, 1"));
                    m
                } else {
                    n
                };
                return self.bx(&size);
            }
            Form::ByteGet { string, usize } => {
                // `lean_byte_array_fget`, `lean_byte_array_uget`, `lean_string_get_byte_fast`: the byte at the index,
                // which the caller's proof keeps within the bytes; a boxed index that is not a small number goes to
                // the runtime.
                let (b, p) = (&vs[0], &vs[1]);
                if string { self.observe_str(b); }
                let data = if string { layout::STRING_DATA } else { layout::ARRAY_DATA };
                if usize {
                    let base = self.at(b, data);
                    let q = self.t();
                    self.line(&format!("{q} = getelementptr i8, ptr {base}, i64 {p}"));
                    let c8 = self.t();
                    self.line(&format!("{c8} = load i8, ptr {q}"));
                    let c = self.t();
                    self.line(&format!("{c} = zext i8 {c8} to i64"));
                    return c;
                }
                let (fast, slow, done) = (self.l(), self.l(), self.l());
                let small = self.is_scalar(p);
                self.line(&format!("br i1 {small}, label %{fast}, label %{slow}"));
                self.begin(&fast);
                let i = self.unbx(p);
                let base = self.at(b, data);
                let q = self.t();
                self.line(&format!("{q} = getelementptr i8, ptr {base}, i64 {i}"));
                let c8 = self.t();
                self.line(&format!("{c8} = load i8, ptr {q}"));
                let c = self.t();
                self.line(&format!("{c} = zext i8 {c8} to i64"));
                self.line(&format!("br label %{done}"));
                self.begin(&slow);
                let r = self.call_slot(k, vs, false);
                let slow_end = self.cur();
                self.line(&format!("br label %{done}"));
                self.begin(&done);
                return self.phi((&c, &fast), (&r, &slow_end));
            }
            Form::StrAtEnd => {
                // `lean_string_utf8_at_end`: a position past the bytes; one that is not a small number is.
                let (s, p) = (&vs[0], &vs[1]);
                self.observe_str(s);
                let small = self.is_scalar(p);
                let i = self.unbx(p);
                let n = self.load("i64", s, layout::STRING_SIZE);
                let len = self.t();
                self.line(&format!("{len} = sub i64 {n}, 1"));
                let past = self.t();
                self.line(&format!("{past} = icmp uge i64 {i}, {len}"));
                let r = self.t();
                self.line(&format!("{r} = select i1 {small}, i1 {past}, i1 true"));
                let v = self.t();
                self.line(&format!("{v} = zext i1 {r} to i64"));
                return v;
            }
            Form::StrNext | Form::StrGet => {
                // `lean_string_utf8_next` and `lean_string_utf8_get` at a small position of an ASCII byte; elsewhere
                // the runtime.
                let (s, p) = (&vs[0], &vs[1]);
                self.observe_str(s);
                let (inside, byte, slow, done) = (self.l(), self.l(), self.l(), self.l());
                let small = self.is_scalar(p);
                self.line(&format!("br i1 {small}, label %{inside}, label %{slow}"));
                self.begin(&inside);
                let i = self.unbx(p);
                let n = self.load("i64", s, layout::STRING_SIZE);
                let len = self.t();
                self.line(&format!("{len} = sub i64 {n}, 1"));
                let within = self.t();
                self.line(&format!("{within} = icmp ult i64 {i}, {len}"));
                self.line(&format!("br i1 {within}, label %{byte}, label %{slow}"));
                self.begin(&byte);
                let bytes = self.at(s, layout::STRING_DATA);
                let q = self.t();
                self.line(&format!("{q} = getelementptr i8, ptr {bytes}, i64 {i}"));
                let c8 = self.t();
                self.line(&format!("{c8} = load i8, ptr {q}"));
                let c = self.t();
                self.line(&format!("{c} = zext i8 {c8} to i64"));
                let ascii = self.t();
                self.line(&format!("{ascii} = icmp ult i64 {c}, 128"));
                let v = if form == Form::StrNext {
                    let j = self.t();
                    self.line(&format!("{j} = add i64 {i}, 1"));
                    self.bx(&j)
                } else {
                    c.clone()
                };
                self.line(&format!("br i1 {ascii}, label %{done}, label %{slow}"));
                self.begin(&slow);
                let r = self.call_slot(k, vs, false);
                let slow_end = self.cur();
                self.line(&format!("br label %{done}"));
                self.begin(&done);
                return self.phi((&v, &byte), (&r, &slow_end));
            }
            Form::StrEq => {
                // `lean_string_eq`: the same object, else strings of the same size and bytes.
                let (a, b) = (&vs[0], &vs[1]);
                self.observe_str(a);
                self.observe_str(b);
                let (sizes, bytes, done) = (self.l(), self.l(), self.l());
                let entry = self.cur();
                let same = self.t();
                self.line(&format!("{same} = icmp eq i64 {a}, {b}"));
                self.line(&format!("br i1 {same}, label %{done}, label %{sizes}"));
                self.begin(&sizes);
                let na = self.load("i64", a, layout::STRING_SIZE);
                let nb = self.load("i64", b, layout::STRING_SIZE);
                let equal = self.t();
                self.line(&format!("{equal} = icmp eq i64 {na}, {nb}"));
                self.line(&format!("br i1 {equal}, label %{bytes}, label %{done}"));
                self.begin(&bytes);
                let pa = self.at(a, layout::STRING_DATA);
                let pb = self.at(b, layout::STRING_DATA);
                let c = self.t();
                self.line(&format!("{c} = call i32 @memcmp(ptr {pa}, ptr {pb}, i64 {na})"));
                let z = self.t();
                self.line(&format!("{z} = icmp eq i32 {c}, 0"));
                let r = self.t();
                self.line(&format!("{r} = zext i1 {z} to i64"));
                self.line(&format!("br label %{done}"));
                self.begin(&done);
                let v = self.t();
                self.line(&format!("{v} = phi i64 [ 1, %{entry} ], [ 0, %{sizes} ], [ {r}, %{bytes} ]"));
                return v;
            }
            Form::StrAppend => {
                // `lean_string_append`: in place when `s` is exclusive, distinct from `t`, and has room for `t`.
                let (s, t) = (&vs[0], &vs[1]);
                self.observe_str(s);
                self.observe_str(t);
                self.live(s);
                self.live(t);
                let (check_cap, fast, slow, done) = (self.l(), self.l(), self.l(), self.l());
                let distinct = self.t();
                self.line(&format!("{distinct} = icmp ne i64 {s}, {t}"));
                let rc = self.load_rc(s);
                let excl = self.t();
                self.line(&format!("{excl} = icmp eq i32 {rc}, 1"));
                let ok1 = self.t();
                self.line(&format!("{ok1} = and i1 {distinct}, {excl}"));
                self.line(&format!("br i1 {ok1}, label %{check_cap}, label %{slow}, !prof !2"));
                self.begin(&check_cap);
                let s_size = self.load("i64", s, layout::STRING_SIZE);
                let s_cap = self.load("i64", s, layout::STRING_CAPACITY);
                let t_size = self.load("i64", t, layout::STRING_SIZE);
                let avail = self.t();
                self.line(&format!("{avail} = sub i64 {s_cap}, {s_size}"));
                let t_len = self.t();
                self.line(&format!("{t_len} = sub i64 {t_size}, 1"));
                let fits = self.t();
                self.line(&format!("{fits} = icmp uge i64 {avail}, {t_len}"));
                self.line(&format!("br i1 {fits}, label %{fast}, label %{slow}, !prof !2"));
                self.begin(&fast);
                let s_len = self.t();
                self.line(&format!("{s_len} = sub i64 {s_size}, 1"));
                let s_data = self.at(s, layout::STRING_DATA);
                let dst = self.t();
                self.line(&format!("{dst} = getelementptr i8, ptr {s_data}, i64 {s_len}"));
                let t_data = self.at(t, layout::STRING_DATA);
                self.line(&format!("call void @llvm.memcpy.p0.p0.i64(ptr {dst}, ptr {t_data}, i64 {t_size}, i1 false)"));
                let new_size = self.t();
                self.line(&format!("{new_size} = add i64 {s_size}, {t_len}"));
                self.store("i64", s, layout::STRING_SIZE, &new_size);
                let s_chars = self.load("i64", s, layout::STRING_LENGTH);
                let t_chars = self.load("i64", t, layout::STRING_LENGTH);
                let new_chars = self.t();
                self.line(&format!("{new_chars} = add i64 {s_chars}, {t_chars}"));
                self.store("i64", s, layout::STRING_LENGTH, &new_chars);
                let fast_end = self.cur();
                self.line(&format!("br label %{done}"));
                self.begin(&slow);
                let r = self.call_slot(k, vs, false);
                let slow_end = self.cur();
                self.line(&format!("br label %{done}"));
                self.begin(&done);
                return self.phi((s, &fast_end), (&r, &slow_end));
            }
            Form::StrPush => {
                // `lean_string_push`: in place for an ASCII byte when `s` is exclusive and has at least one spare byte.
                // The runtime primitive (`string_ensure_capacity(r, 5)`) reserves 5 bytes ahead for a worst-case
                // 4-byte UTF-8 sequence plus NUL, whereas an ASCII byte (`c < 128`) only needs one byte past the
                // existing NUL (`size < capacity`); strings carry no heartbeat so the earlier reuse is unobservable.
                let (s, c) = (&vs[0], &vs[1]);
                self.observe_str(s);
                self.live(s);
                let (check_cap, fast, slow, done) = (self.l(), self.l(), self.l(), self.l());
                let ascii = self.t();
                self.line(&format!("{ascii} = icmp ult i64 {c}, 128"));
                let rc = self.load_rc(s);
                let excl = self.t();
                self.line(&format!("{excl} = icmp eq i32 {rc}, 1"));
                let ok1 = self.t();
                self.line(&format!("{ok1} = and i1 {ascii}, {excl}"));
                self.line(&format!("br i1 {ok1}, label %{check_cap}, label %{slow}, !prof !2"));
                self.begin(&check_cap);
                let s_size = self.load("i64", s, layout::STRING_SIZE);
                let s_cap = self.load("i64", s, layout::STRING_CAPACITY);
                let fits = self.t();
                self.line(&format!("{fits} = icmp ult i64 {s_size}, {s_cap}"));
                self.line(&format!("br i1 {fits}, label %{fast}, label %{slow}, !prof !2"));
                self.begin(&fast);
                let s_len = self.t();
                self.line(&format!("{s_len} = sub i64 {s_size}, 1"));
                let s_data = self.at(s, layout::STRING_DATA);
                let p0 = self.t();
                self.line(&format!("{p0} = getelementptr i8, ptr {s_data}, i64 {s_len}"));
                let c8 = self.t();
                self.line(&format!("{c8} = trunc i64 {c} to i8"));
                self.line(&format!("store i8 {c8}, ptr {p0}"));
                let p1 = self.t();
                self.line(&format!("{p1} = getelementptr i8, ptr {s_data}, i64 {s_size}"));
                self.line(&format!("store i8 0, ptr {p1}"));
                let new_size = self.t();
                self.line(&format!("{new_size} = add i64 {s_size}, 1"));
                self.store("i64", s, layout::STRING_SIZE, &new_size);
                let s_chars = self.load("i64", s, layout::STRING_LENGTH);
                let new_chars = self.t();
                self.line(&format!("{new_chars} = add i64 {s_chars}, 1"));
                self.store("i64", s, layout::STRING_LENGTH, &new_chars);
                let fast_end = self.cur();
                self.line(&format!("br label %{done}"));
                self.begin(&slow);
                let r = self.call_slot(k, vs, false);
                let slow_end = self.cur();
                self.line(&format!("br label %{done}"));
                self.begin(&done);
                return self.phi((s, &fast_end), (&r, &slow_end));
            }
            Form::NameEq => return self.name_eq(&vs[0], &vs[1]),
            Form::ExprCleanup { strip_mdata } => {
                let o = &vs[0];
                let (ok, slow, done) = (self.l(), self.l(), self.l());
                self.branch_if_unannotated(o, strip_mdata, &ok, &slow);
                self.begin(&ok);
                if strip_mdata {
                    // `Lean.Expr.cleanupAnnotations` borrows `e` in Lean 4.37; return an owned reference.
                    self.inc_n(o, 1);
                }
                let ok_end = self.cur();
                self.line(&format!("br label %{done}"));
                self.begin(&slow);
                let s = self.call_slot(k, vs, false);
                let slow_end = self.cur();
                self.line(&format!("br label %{done}"));
                self.begin(&done);
                return self.phi((o, &ok_end), (&s, &slow_end));
            }
            Form::ExprAppFnCleanup => {
                let e = &vs[0];
                self.live(e);
                let tg = self.load("i8", e, layout::TAG);
                let is_app = self.t();
                self.line(&format!("{is_app} = icmp eq i64 {tg}, 5"));
                let (got_app, ok, slow, done) = (self.l(), self.l(), self.l(), self.l());
                self.line(&format!("br i1 {is_app}, label %{got_app}, label %{slow}, !prof !2"));
                self.begin(&got_app);
                let f = self.load("i64", e, layout::ctor_word(0));
                self.branch_if_unannotated(&f, true, &ok, &slow);
                self.begin(&ok);
                // `Lean.Expr.appFnCleanup` borrows `e` in Lean 4.37; retain `f` without releasing `e`.
                self.inc_n(&f, 1);
                let ok_end = self.cur();
                self.line(&format!("br label %{done}"));
                self.begin(&slow);
                let s = self.call_slot(k, vs, false);
                let slow_end = self.cur();
                self.line(&format!("br label %{done}"));
                self.begin(&done);
                return self.phi((&f, &ok_end), (&s, &slow_end));
            }
            Form::ExprConsumeMData => {
                let e = &vs[0];
                let entry = self.cur();
                let (lp, peel, check_ext, fast, slow, done) = (self.l(), self.l(), self.l(), self.l(), self.l(), self.l());
                let cur = self.t();
                let next = self.t();
                self.line(&format!("br label %{lp}"));
                self.begin(&lp);
                self.line(&format!("{cur} = phi i64 [ {e}, %{entry} ], [ {next}, %{peel} ]"));
                self.live(&cur);
                let tg = self.load("i8", &cur, layout::TAG);
                let is_md = self.t();
                self.line(&format!("{is_md} = icmp eq i64 {tg}, 10"));
                self.line(&format!("br i1 {is_md}, label %{peel}, label %{check_ext}, !prof !0"));
                self.begin(&peel);
                let p = self.at(&cur, layout::ctor_word(1));
                self.line(&format!("{next} = load i64, ptr {p}"));
                self.line(&format!("br label %{lp}"));
                self.begin(&check_ext);
                let is_ext = self.t();
                self.line(&format!("{is_ext} = icmp eq i64 {tg}, {EXTERNAL}"));
                self.line(&format!("br i1 {is_ext}, label %{slow}, label %{fast}, !prof !0"));
                self.begin(&fast);
                self.inc_n(&cur, 1);
                let fast_end = self.cur();
                self.line(&format!("br label %{done}"));
                self.begin(&slow);
                let s = self.call_slot(k, vs, false);
                let slow_end = self.cur();
                self.line(&format!("br label %{done}"));
                self.begin(&done);
                return self.phi((&cur, &fast_end), (&s, &slow_end));
            }
            Form::ExprAppFn { mdata } => {
                let e = &vs[0];
                let entry = self.cur();
                let (lp, peel_app, fast, slow, done) = (self.l(), self.l(), self.l(), self.l(), self.l());
                let cur = self.t();
                let next_app = self.t();
                let (peel_md, next_md) = if mdata { (Some(self.l()), Some(self.t())) } else { (None, None) };
                self.line(&format!("br label %{lp}"));
                self.begin(&lp);
                if let (Some(pmd), Some(nmd)) = (&peel_md, &next_md) {
                    self.line(&format!("{cur} = phi i64 [ {e}, %{entry} ], [ {next_app}, %{peel_app} ], [ {nmd}, %{pmd} ]"));
                } else {
                    self.line(&format!("{cur} = phi i64 [ {e}, %{entry} ], [ {next_app}, %{peel_app} ]"));
                }
                self.live(&cur);
                let tg = self.load("i8", &cur, layout::TAG);
                if let Some(pmd) = &peel_md {
                    self.line(&format!("switch i64 {tg}, label %{fast} [ i64 5, label %{peel_app}  i64 10, label %{pmd}  i64 {EXTERNAL}, label %{slow} ]"));
                } else {
                    self.line(&format!("switch i64 {tg}, label %{fast} [ i64 5, label %{peel_app}  i64 {EXTERNAL}, label %{slow} ]"));
                }
                self.begin(&peel_app);
                let pa = self.at(&cur, layout::ctor_word(0));
                self.line(&format!("{next_app} = load i64, ptr {pa}"));
                self.line(&format!("br label %{lp}"));
                if let (Some(pmd), Some(nmd)) = (&peel_md, &next_md) {
                    self.begin(pmd);
                    let pm = self.at(&cur, layout::ctor_word(1));
                    self.line(&format!("{nmd} = load i64, ptr {pm}"));
                    self.line(&format!("br label %{lp}"));
                }
                self.begin(&fast);
                self.inc_n(&cur, 1);
                let fast_end = self.cur();
                self.line(&format!("br label %{done}"));
                self.begin(&slow);
                let s = self.call_slot(k, vs, false);
                let slow_end = self.cur();
                self.line(&format!("br label %{done}"));
                self.begin(&done);
                return self.phi((&cur, &fast_end), (&s, &slow_end));
            }
            Form::ExprAppNumArgs { mdata } => {
                let e = &vs[0];
                let entry = self.cur();
                let (lp, peel_app, fast, slow, done) = (self.l(), self.l(), self.l(), self.l(), self.l());
                let (cur, cnt, next_app, cnt_next) = (self.t(), self.t(), self.t(), self.t());
                let (peel_md, next_md) = if mdata { (Some(self.l()), Some(self.t())) } else { (None, None) };
                self.line(&format!("br label %{lp}"));
                self.begin(&lp);
                if let (Some(pmd), Some(nmd)) = (&peel_md, &next_md) {
                    self.line(&format!("{cur} = phi i64 [ {e}, %{entry} ], [ {next_app}, %{peel_app} ], [ {nmd}, %{pmd} ]"));
                    self.line(&format!("{cnt} = phi i64 [ 0, %{entry} ], [ {cnt_next}, %{peel_app} ], [ {cnt}, %{pmd} ]"));
                } else {
                    self.line(&format!("{cur} = phi i64 [ {e}, %{entry} ], [ {next_app}, %{peel_app} ]"));
                    self.line(&format!("{cnt} = phi i64 [ 0, %{entry} ], [ {cnt_next}, %{peel_app} ]"));
                }
                self.live(&cur);
                let tg = self.load("i8", &cur, layout::TAG);
                if let Some(pmd) = &peel_md {
                    self.line(&format!("switch i64 {tg}, label %{fast} [ i64 5, label %{peel_app}  i64 10, label %{pmd}  i64 {EXTERNAL}, label %{slow} ]"));
                } else {
                    self.line(&format!("switch i64 {tg}, label %{fast} [ i64 5, label %{peel_app}  i64 {EXTERNAL}, label %{slow} ]"));
                }
                self.begin(&peel_app);
                let pa = self.at(&cur, layout::ctor_word(0));
                self.line(&format!("{next_app} = load i64, ptr {pa}"));
                self.line(&format!("{cnt_next} = add i64 {cnt}, 1"));
                self.line(&format!("br label %{lp}"));
                if let (Some(pmd), Some(nmd)) = (&peel_md, &next_md) {
                    self.begin(pmd);
                    let pm = self.at(&cur, layout::ctor_word(1));
                    self.line(&format!("{nmd} = load i64, ptr {pm}"));
                    self.line(&format!("br label %{lp}"));
                }
                self.begin(&fast);
                let res = self.bx(&cnt);
                let fast_end = self.cur();
                self.line(&format!("br label %{done}"));
                self.begin(&slow);
                let s = self.call_slot(k, vs, false);
                let slow_end = self.cur();
                self.line(&format!("br label %{done}"));
                self.begin(&done);
                return self.phi((&res, &fast_end), (&s, &slow_end));
            }
            Form::ExprIsConstOf => {
                let (e, n) = (&vs[0], &vs[1]);
                self.live(e);
                let tg = self.load("i8", e, layout::TAG);
                let (check_name, ret_false, slow, done) = (self.l(), self.l(), self.l(), self.l());
                self.line(&format!("switch i64 {tg}, label %{ret_false} [ i64 4, label %{check_name}  i64 {EXTERNAL}, label %{slow} ]"));
                self.begin(&check_name);
                let c = self.load("i64", e, layout::ctor_word(0));
                let eq = self.name_eq(&c, n);
                let name_end = self.cur();
                self.line(&format!("br label %{done}"));
                self.begin(&ret_false);
                self.line(&format!("br label %{done}"));
                self.begin(&slow);
                let s = self.call_slot(k, vs, false);
                let slow_end = self.cur();
                self.line(&format!("br label %{done}"));
                self.begin(&done);
                let v = self.t();
                self.line(&format!("{v} = phi i64 [ {eq}, %{name_end} ], [ 0, %{ret_false} ], [ {s}, %{slow_end} ]"));
                return v;
            }
            Form::ExprIsAppOf => {
                let (e, n) = (&vs[0], &vs[1]);
                let entry = self.cur();
                let (lp, peel_app, check_name, ret_false, slow, done) = (self.l(), self.l(), self.l(), self.l(), self.l(), self.l());
                let (cur, next_app) = (self.t(), self.t());
                self.line(&format!("br label %{lp}"));
                self.begin(&lp);
                self.line(&format!("{cur} = phi i64 [ {e}, %{entry} ], [ {next_app}, %{peel_app} ]"));
                self.live(&cur);
                let tg = self.load("i8", &cur, layout::TAG);
                self.line(&format!("switch i64 {tg}, label %{ret_false} [ i64 5, label %{peel_app}  i64 4, label %{check_name}  i64 {EXTERNAL}, label %{slow} ]"));
                self.begin(&peel_app);
                let pa = self.at(&cur, layout::ctor_word(0));
                self.line(&format!("{next_app} = load i64, ptr {pa}"));
                self.line(&format!("br label %{lp}"));
                self.begin(&check_name);
                let c = self.load("i64", &cur, layout::ctor_word(0));
                let eq = self.name_eq(&c, n);
                let name_end = self.cur();
                self.line(&format!("br label %{done}"));
                self.begin(&ret_false);
                self.line(&format!("br label %{done}"));
                self.begin(&slow);
                let s = self.call_slot(k, vs, false);
                let slow_end = self.cur();
                self.line(&format!("br label %{done}"));
                self.begin(&done);
                let v = self.t();
                self.line(&format!("{v} = phi i64 [ {eq}, %{name_end} ], [ 0, %{ret_false} ], [ {s}, %{slow_end} ]"));
                return v;
            }
            Form::ExprIsAppOfArity { mdata } => {
                let (e, n, arity) = (&vs[0], &vs[1], &vs[2]);
                let (start, lp, check_rem, need_app, peel_app, at_zero, check_name, ret_false, slow, done) =
                    (self.l(), self.l(), self.l(), self.l(), self.l(), self.l(), self.l(), self.l(), self.l(), self.l());
                let is_sc = self.is_scalar(arity);
                self.line(&format!("br i1 {is_sc}, label %{start}, label %{slow}, !prof !2"));
                self.begin(&start);
                let rem0 = self.unbx(arity);
                let start_end = self.cur();
                let (cur, rem, next_app, rem_dec) = (self.t(), self.t(), self.t(), self.t());
                let (peel_md, not_md, next_md) = if mdata {
                    (Some(self.l()), Some(self.l()), Some(self.t()))
                } else {
                    (None, None, None)
                };
                self.line(&format!("br label %{lp}"));
                self.begin(&lp);
                if let (Some(pmd), Some(nmd)) = (&peel_md, &next_md) {
                    self.line(&format!("{cur} = phi i64 [ {e}, %{start_end} ], [ {next_app}, %{peel_app} ], [ {nmd}, %{pmd} ]"));
                    self.line(&format!("{rem} = phi i64 [ {rem0}, %{start_end} ], [ {rem_dec}, %{peel_app} ], [ {rem}, %{pmd} ]"));
                } else {
                    self.line(&format!("{cur} = phi i64 [ {e}, %{start_end} ], [ {next_app}, %{peel_app} ]"));
                    self.line(&format!("{rem} = phi i64 [ {rem0}, %{start_end} ], [ {rem_dec}, %{peel_app} ]"));
                }
                self.live(&cur);
                let tg = self.load("i8", &cur, layout::TAG);
                if let (Some(pmd), Some(nmd_lbl), Some(nmd)) = (&peel_md, &not_md, &next_md) {
                    let is_md = self.t();
                    self.line(&format!("{is_md} = icmp eq i64 {tg}, 10"));
                    self.line(&format!("br i1 {is_md}, label %{pmd}, label %{nmd_lbl}, !prof !0"));
                    self.begin(pmd);
                    let pm = self.at(&cur, layout::ctor_word(1));
                    self.line(&format!("{nmd} = load i64, ptr {pm}"));
                    self.line(&format!("br label %{lp}"));
                    self.begin(nmd_lbl);
                }
                let is_ext = self.t();
                self.line(&format!("{is_ext} = icmp eq i64 {tg}, {EXTERNAL}"));
                self.line(&format!("br i1 {is_ext}, label %{slow}, label %{check_rem}, !prof !0"));
                self.begin(&check_rem);
                let is_zero = self.t();
                self.line(&format!("{is_zero} = icmp eq i64 {rem}, 0"));
                self.line(&format!("br i1 {is_zero}, label %{at_zero}, label %{need_app}"));
                self.begin(&need_app);
                let is_app = self.t();
                self.line(&format!("{is_app} = icmp eq i64 {tg}, 5"));
                self.line(&format!("br i1 {is_app}, label %{peel_app}, label %{ret_false}"));
                self.begin(&peel_app);
                let pa = self.at(&cur, layout::ctor_word(0));
                self.line(&format!("{next_app} = load i64, ptr {pa}"));
                self.line(&format!("{rem_dec} = sub i64 {rem}, 1"));
                self.line(&format!("br label %{lp}"));
                self.begin(&at_zero);
                let is_const = self.t();
                self.line(&format!("{is_const} = icmp eq i64 {tg}, 4"));
                self.line(&format!("br i1 {is_const}, label %{check_name}, label %{ret_false}"));
                self.begin(&check_name);
                let c = self.load("i64", &cur, layout::ctor_word(0));
                let eq = self.name_eq(&c, n);
                let name_end = self.cur();
                self.line(&format!("br label %{done}"));
                self.begin(&ret_false);
                self.line(&format!("br label %{done}"));
                self.begin(&slow);
                let s = self.call_slot(k, vs, false);
                let slow_end = self.cur();
                self.line(&format!("br label %{done}"));
                self.begin(&done);
                let v = self.t();
                self.line(&format!("{v} = phi i64 [ {eq}, %{name_end} ], [ 0, %{ret_false} ], [ {s}, %{slow_end} ]"));
                return v;
            }
            Form::ExprEqv => {
                // Identical pointer => true; two non-external expressions with unequal 32-bit hashes => false.
                let (a, b) = (&vs[0], &vs[1]);
                let (check_ext, hashes, call, done) = (self.l(), self.l(), self.l(), self.l());
                let entry = self.cur();
                let same = self.t();
                self.line(&format!("{same} = icmp eq i64 {a}, {b}"));
                self.line(&format!("br i1 {same}, label %{done}, label %{check_ext}"));
                self.begin(&check_ext);
                let ea = self.is_external(a);
                let eb = self.is_external(b);
                let either_ext = self.t();
                self.line(&format!("{either_ext} = or i1 {ea}, {eb}"));
                self.line(&format!("br i1 {either_ext}, label %{call}, label %{hashes}"));
                self.begin(&hashes);
                let da = self.expr_data(a);
                let db = self.expr_data(b);
                let ha = self.t();
                let hb = self.t();
                self.line(&format!("{ha} = trunc i64 {da} to i32"));
                self.line(&format!("{hb} = trunc i64 {db} to i32"));
                let equal = self.t();
                self.line(&format!("{equal} = icmp eq i32 {ha}, {hb}"));
                let hashes_end = self.cur();
                self.line(&format!("br i1 {equal}, label %{call}, label %{done}"));
                self.begin(&call);
                let r = self.call_slot(k, vs, false);
                let call_end = self.cur();
                self.line(&format!("br label %{done}"));
                self.begin(&done);
                let v = self.t();
                self.line(&format!("{v} = phi i64 [ 1, %{entry} ], [ 0, %{hashes_end} ], [ {r}, %{call_end} ]"));
                return v;
            }
            Form::MixHash => return self.mix_hash(&vs[0], &vs[1]),
            Form::RefPtrEq => {
                let c = self.t();
                self.line(&format!("{c} = icmp eq i64 {}, {}", vs[2], vs[3]));
                let r = self.t();
                self.line(&format!("{r} = zext i1 {c} to i64"));
                return r;
            }
            Form::LevelBeq => {
                let (a, b) = (&vs[0], &vs[1]);
                let (check_sc, one_sc, check_ext, hashes, call, done) = (self.l(), self.l(), self.l(), self.l(), self.l(), self.l());
                let entry = self.cur();
                let same = self.t();
                self.line(&format!("{same} = icmp eq i64 {a}, {b}"));
                self.line(&format!("br i1 {same}, label %{done}, label %{check_sc}"));
                self.begin(&check_sc);
                let ab = self.t();
                self.line(&format!("{ab} = or i64 {a}, {b}"));
                let any_sc = self.is_scalar(&ab);
                self.line(&format!("br i1 {any_sc}, label %{one_sc}, label %{check_ext}"));
                self.begin(&one_sc);
                let a_sc = self.is_scalar(a);
                let other = self.t();
                self.line(&format!("{other} = select i1 {a_sc}, i64 {b}, i64 {a}"));
                let o_ext = self.is_external(&other);
                let one_sc_end = self.cur();
                self.line(&format!("br i1 {o_ext}, label %{call}, label %{done}"));
                self.begin(&check_ext);
                let ea = self.is_external(a);
                let eb = self.is_external(b);
                let either_ext = self.t();
                self.line(&format!("{either_ext} = or i1 {ea}, {eb}"));
                self.line(&format!("br i1 {either_ext}, label %{call}, label %{hashes}"));
                self.begin(&hashes);
                let da = self.expr_data(a);
                let db = self.expr_data(b);
                let ha = self.t();
                let hb = self.t();
                self.line(&format!("{ha} = trunc i64 {da} to i32"));
                self.line(&format!("{hb} = trunc i64 {db} to i32"));
                let equal = self.t();
                self.line(&format!("{equal} = icmp eq i32 {ha}, {hb}"));
                let hashes_end = self.cur();
                self.line(&format!("br i1 {equal}, label %{call}, label %{done}"));
                self.begin(&call);
                let r = self.call_slot(k, vs, false);
                let call_end = self.cur();
                self.line(&format!("br label %{done}"));
                self.begin(&done);
                let v = self.t();
                self.line(&format!("{v} = phi i64 [ 1, %{entry} ], [ 0, %{one_sc_end} ], [ 0, %{hashes_end} ], [ {r}, %{call_end} ]"));
                return v;
            }
            Form::ExprHasLooseBVar => {
                let (e, idx) = (&vs[0], &vs[1]);
                let (check_ext, check_range, call, done) = (self.l(), self.l(), self.l(), self.l());
                let is_sc = self.is_scalar(idx);
                self.line(&format!("br i1 {is_sc}, label %{check_ext}, label %{call}, !prof !2"));
                self.begin(&check_ext);
                let ext = self.is_external(e);
                self.line(&format!("br i1 {ext}, label %{call}, label %{check_range}, !prof !1"));
                self.begin(&check_range);
                let d = self.expr_data(e);
                let range = self.t();
                self.line(&format!("{range} = lshr i64 {d}, 44"));
                let i = self.unbx(idx);
                let oob = self.t();
                self.line(&format!("{oob} = icmp uge i64 {i}, {range}"));
                let range_end = self.cur();
                self.line(&format!("br i1 {oob}, label %{done}, label %{call}"));
                self.begin(&call);
                let r = self.call_slot(k, vs, false);
                let call_end = self.cur();
                self.line(&format!("br label %{done}"));
                self.begin(&done);
                return self.phi(("0", &range_end), (&r, &call_end));
            }
            Form::ExprMkData => {
                let (h, range, depth, fvar, mvar, lmvar, param) = (&vs[0], &vs[1], &vs[2], &vs[3], &vs[4], &vs[5], &vs[6]);
                let (check_r, fast, slow, done) = (self.l(), self.l(), self.l(), self.l());
                let is_sc = self.is_scalar(range);
                self.line(&format!("br i1 {is_sc}, label %{check_r}, label %{slow}, !prof !2"));
                self.begin(&check_r);
                let r = self.unbx(range);
                let ok_r = self.t();
                self.line(&format!("{ok_r} = icmp ule i64 {r}, 1048575"));
                self.line(&format!("br i1 {ok_r}, label %{fast}, label %{slow}, !prof !2"));
                self.begin(&fast);
                let h32 = self.t();
                self.line(&format!("{h32} = and i64 {h}, 4294967295"));
                let d32 = self.t();
                self.line(&format!("{d32} = and i64 {depth}, 4294967295"));
                let dgt = self.t();
                self.line(&format!("{dgt} = icmp ugt i64 {d32}, 255"));
                let dcap = self.t();
                self.line(&format!("{dcap} = select i1 {dgt}, i64 255, i64 {d32}"));
                let ds = self.t();
                self.line(&format!("{ds} = shl i64 {dcap}, 32"));
                let fs = self.t();
                self.line(&format!("{fs} = shl i64 {fvar}, 40"));
                let ms = self.t();
                self.line(&format!("{ms} = shl i64 {mvar}, 41"));
                let lms = self.t();
                self.line(&format!("{lms} = shl i64 {lmvar}, 42"));
                let ps = self.t();
                self.line(&format!("{ps} = shl i64 {param}, 43"));
                let rs = self.t();
                self.line(&format!("{rs} = shl i64 {r}, 44"));
                let o1 = self.t();
                let o2 = self.t();
                let o3 = self.t();
                let o4 = self.t();
                let o5 = self.t();
                let o6 = self.t();
                self.line(&format!("{o1} = or i64 {h32}, {ds}"));
                self.line(&format!("{o2} = or i64 {o1}, {fs}"));
                self.line(&format!("{o3} = or i64 {o2}, {ms}"));
                self.line(&format!("{o4} = or i64 {o3}, {lms}"));
                self.line(&format!("{o5} = or i64 {o4}, {ps}"));
                self.line(&format!("{o6} = or i64 {o5}, {rs}"));
                self.line(&format!("br label %{done}"));
                self.begin(&slow);
                let s = self.call_slot(k, vs, false);
                let slow_end = self.cur();
                self.line(&format!("br label %{done}"));
                self.begin(&done);
                return self.phi((&o6, &fast), (&s, &slow_end));
            }
            Form::LevelMkData => {
                let (h, depth, mvar, param) = (&vs[0], &vs[1], &vs[2], &vs[3]);
                let (check_d, fast, slow, done) = (self.l(), self.l(), self.l(), self.l());
                let is_sc = self.is_scalar(depth);
                self.line(&format!("br i1 {is_sc}, label %{check_d}, label %{slow}, !prof !2"));
                self.begin(&check_d);
                let d = self.unbx(depth);
                let ok_d = self.t();
                self.line(&format!("{ok_d} = icmp ult i64 {d}, 16777216"));
                self.line(&format!("br i1 {ok_d}, label %{fast}, label %{slow}, !prof !2"));
                self.begin(&fast);
                let h32 = self.t();
                self.line(&format!("{h32} = and i64 {h}, 4294967295"));
                let ms = self.t();
                self.line(&format!("{ms} = shl i64 {mvar}, 32"));
                let ps = self.t();
                self.line(&format!("{ps} = shl i64 {param}, 33"));
                let ds = self.t();
                self.line(&format!("{ds} = shl i64 {d}, 40"));
                let o1 = self.t();
                let o2 = self.t();
                let o3 = self.t();
                self.line(&format!("{o1} = or i64 {h32}, {ms}"));
                self.line(&format!("{o2} = or i64 {o1}, {ps}"));
                self.line(&format!("{o3} = or i64 {o2}, {ds}"));
                self.line(&format!("br label %{done}"));
                self.begin(&slow);
                let s = self.call_slot(k, vs, false);
                let slow_end = self.cur();
                self.line(&format!("br label %{done}"));
                self.begin(&done);
                return self.phi((&o3, &fast), (&s, &slow_end));
            }
            Form::ArrayMkEmpty => {
                let c = &vs[1];
                let (check_cap, try_pop, fast, slow, done) = (self.l(), self.l(), self.l(), self.l(), self.l());
                let is_sc = self.is_scalar(c);
                self.line(&format!("br i1 {is_sc}, label %{check_cap}, label %{slow}, !prof !2"));
                self.begin(&check_cap);
                let cap = self.unbx(c);
                let ok_cap = self.t();
                self.line(&format!("{ok_cap} = icmp ule i64 {cap}, 61"));
                self.line(&format!("br i1 {ok_cap}, label %{try_pop}, label %{slow}, !prof !2"));
                self.begin(&try_pop);
                let hp = self.t();
                self.line(&format!("{hp} = getelementptr i8, ptr %ctx, i64 {HEADS}"));
                let heads = self.t();
                self.line(&format!("{heads} = load ptr, ptr {hp}, !invariant.load !3"));
                let cls = self.t();
                self.line(&format!("{cls} = add i64 {cap}, 3"));
                let slot = self.t();
                self.line(&format!("{slot} = getelementptr ptr, ptr {heads}, i64 {cls}"));
                let cell = self.t();
                self.line(&format!("{cell} = load ptr, ptr {slot}"));
                let none = self.t();
                self.line(&format!("{none} = icmp eq ptr {cell}, null"));
                self.line(&format!("br i1 {none}, label %{slow}, label %{fast}, !prof !0"));
                self.begin(&fast);
                let next = self.t();
                self.line(&format!("{next} = load ptr, ptr {cell}"));
                self.line(&format!("store ptr {next}, ptr {slot}"));
                let hdr_word: u64 = ((ARRAY as u64) << 56) | 1;
                self.line(&format!("store i64 {hdr_word}, ptr {cell}"));
                let sz_p = self.t();
                self.line(&format!("{sz_p} = getelementptr i8, ptr {cell}, i64 {}", layout::ARRAY_SIZE));
                self.line(&format!("store i64 0, ptr {sz_p}"));
                let cap_p = self.t();
                self.line(&format!("{cap_p} = getelementptr i8, ptr {cell}, i64 {}", layout::ARRAY_CAPACITY));
                self.line(&format!("store i64 {cap}, ptr {cap_p}"));
                let w = self.t();
                self.line(&format!("{w} = ptrtoint ptr {cell} to i64"));
                self.line(&format!("br label %{done}"));
                self.begin(&slow);
                let s = self.call_slot(k, vs, false);
                let slow_end = self.cur();
                self.line(&format!("br label %{done}"));
                self.begin(&done);
                return self.phi((&w, &fast), (&s, &slow_end));
            }
            Form::Push => {
                let (arr, val) = (&vs[1], &vs[2]);
                let (fast, slow, done) = (self.l(), self.l(), self.l());
                let rc = self.load_rc(arr);
                let e = self.t();
                self.line(&format!("{e} = icmp eq i32 {rc}, 1"));
                let n = self.load("i64", arr, layout::ARRAY_SIZE);
                let cap = self.load("i64", arr, layout::ARRAY_CAPACITY);
                let room = self.t();
                self.line(&format!("{room} = icmp ult i64 {n}, {cap}"));
                let c = self.t();
                self.line(&format!("{c} = and i1 {e}, {room}"));
                self.line(&format!("br i1 {c}, label %{fast}, label %{slow}, !prof !2"));
                self.begin(&fast);
                self.forget_children(arr);
                let off = self.t();
                self.line(&format!("{off} = shl i64 {n}, 3"));
                let base = self.at(arr, layout::ARRAY_DATA);
                let p = self.t();
                self.line(&format!("{p} = getelementptr i8, ptr {base}, i64 {off}"));
                self.line(&format!("store i64 {val}, ptr {p}"));
                let n1 = self.t();
                self.line(&format!("{n1} = add i64 {n}, 1"));
                self.store("i64", arr, layout::ARRAY_SIZE, &n1);
                let fast_end = self.cur();
                self.line(&format!("br label %{done}"));
                self.begin(&slow);
                let f = self.rt_fn(ARRAY_PUSH);
                let s = self.t();
                self.line(&format!("{s} = call i64 {f}(i64 {arr}, i64 {val})"));
                let slow_end = self.cur();
                self.line(&format!("br label %{done}"));
                self.begin(&done);
                return self.phi((arr, &fast_end), (&s, &slow_end));
            }
            Form::Set { usize } => {
                let (arr, idx, val) = (&vs[1], &vs[2], &vs[3]);
                let (check_inb, inbounds, fast, shared, oob, done) =
                    (self.l(), self.l(), self.l(), self.l(), self.l(), self.l());
                if !usize {
                    let sc = self.is_scalar(idx);
                    self.line(&format!("br i1 {sc}, label %{check_inb}, label %{oob}, !prof !2"));
                    self.begin(&check_inb);
                }
                let i = if usize { idx.clone() } else { self.unbx(idx) };
                let n = self.load("i64", arr, layout::ARRAY_SIZE);
                let inb = self.t();
                self.line(&format!("{inb} = icmp ult i64 {i}, {n}"));
                self.line(&format!("br i1 {inb}, label %{inbounds}, label %{oob}, !prof !2"));
                self.begin(&inbounds);
                let rc = self.load_rc(arr);
                let e = self.t();
                self.line(&format!("{e} = icmp eq i32 {rc}, 1"));
                self.line(&format!("br i1 {e}, label %{fast}, label %{shared}"));
                self.begin(&fast);
                self.forget_children(arr);
                let off = self.t();
                self.line(&format!("{off} = shl i64 {i}, 3"));
                let base = self.at(arr, layout::ARRAY_DATA);
                let p = self.t();
                self.line(&format!("{p} = getelementptr i8, ptr {base}, i64 {off}"));
                let old = self.t();
                self.line(&format!("{old} = load i64, ptr {p}"));
                self.dec_obj(&old);
                self.line(&format!("store i64 {val}, ptr {p}"));
                let fast_end = self.cur();
                self.line(&format!("br label %{done}"));
                self.begin(&shared);
                let f = self.rt_fn(ARRAY_SET);
                let sh = self.t();
                self.line(&format!("{sh} = call i64 {f}(i64 {arr}, i64 {i}, i64 {val})"));
                let shared_end = self.cur();
                self.line(&format!("br label %{done}"));
                self.begin(&oob);
                let sl = self.call_slot(k, vs, false);
                let oob_end = self.cur();
                self.line(&format!("br label %{done}"));
                self.begin(&done);
                let res = self.t();
                self.line(&format!("{res} = phi i64 [ {arr}, %{fast_end} ], [ {sh}, %{shared_end} ], [ {sl}, %{oob_end} ]"));
                return res;
            }
            Form::ArrayPop => {
                let a = &vs[1];
                let (fast, nonempty, slow, done) = (self.l(), self.l(), self.l(), self.l());
                let rc = self.load_rc(a);
                let excl = self.t();
                self.line(&format!("{excl} = icmp eq i32 {rc}, 1"));
                self.line(&format!("br i1 {excl}, label %{fast}, label %{slow}, !prof !2"));
                self.begin(&fast);
                let n = self.load("i64", a, layout::ARRAY_SIZE);
                let has = self.t();
                self.line(&format!("{has} = icmp ne i64 {n}, 0"));
                self.line(&format!("br i1 {has}, label %{nonempty}, label %{done}, !prof !2"));
                self.begin(&nonempty);
                let n1 = self.t();
                self.line(&format!("{n1} = sub i64 {n}, 1"));
                self.store("i64", a, layout::ARRAY_SIZE, &n1);
                let off = self.t();
                self.line(&format!("{off} = shl i64 {n1}, 3"));
                let base = self.at(a, layout::ARRAY_DATA);
                let p = self.t();
                self.line(&format!("{p} = getelementptr i8, ptr {base}, i64 {off}"));
                let old = self.t();
                self.line(&format!("{old} = load i64, ptr {p}"));
                self.dec_obj(&old);
                let nonempty_end = self.cur();
                self.line(&format!("br label %{done}"));
                self.begin(&slow);
                let s = self.call_slot(k, vs, false);
                let slow_end = self.cur();
                self.line(&format!("br label %{done}"));
                self.begin(&done);
                let v = self.t();
                self.line(&format!("{v} = phi i64 [ {a}, %{fast} ], [ {a}, %{nonempty_end} ], [ {s}, %{slow_end} ]"));
                return v;
            }
            Form::ArrayPropagateMark => {
                let (xs, ys) = (&vs[2], &vs[3]);
                let other = self.load("i8", xs, layout::OTHER);
                let masked = self.t();
                self.line(&format!("{masked} = and i64 {other}, {}", LINEAR_MARK));
                let unmarked = self.t();
                self.line(&format!("{unmarked} = icmp eq i64 {masked}, 0"));
                let entry = self.cur();
                let (slow, done) = (self.l(), self.l());
                self.line(&format!("br i1 {unmarked}, label %{done}, label %{slow}, !prof !2"));
                self.begin(&slow);
                let s = self.call_slot(k, vs, false);
                let slow_end = self.cur();
                self.line(&format!("br label %{done}"));
                self.begin(&done);
                return self.phi((ys, &entry), (&s, &slow_end));
            }
            Form::RefMk => {
                let o = self.alloc_ctor(REF as u32, 3, 0);
                self.store("i8", &o, layout::OTHER, &CELL_CONTEXT_MARK.to_string());
                let ip = self.t();
                self.line(&format!("{ip} = getelementptr i8, ptr %ctx, i64 {IMPURE}"));
                let imp = self.t();
                self.line(&format!("{imp} = load ptr, ptr {ip}, !invariant.load !3"));
                let iv = self.t();
                self.line(&format!("{iv} = load i64, ptr {imp}"));
                let iv1 = self.t();
                self.line(&format!("{iv1} = add i64 {iv}, 1"));
                self.line(&format!("store i64 {iv1}, ptr {imp}"));
                self.store("i64", &o, layout::CELL_VALUE, &vs[2]);
                self.store("i64", &o, layout::CELL_FUN, "1");
                let cp = self.t();
                self.line(&format!("{cp} = getelementptr i8, ptr %ctx, i64 {CELL_CONTEXT}"));
                let cur_p = self.t();
                self.line(&format!("{cur_p} = load ptr, ptr {cp}"));
                let cur = self.t();
                self.line(&format!("{cur} = load i64, ptr {cur_p}"));
                self.store("i64", &o, layout::CELL_CONTEXT, &cur);
                return o;
            }
            Form::ExprVar { tag, salt, flag_bit } => {
                let n = &vs[0];
                let s = self.is_scalar(n);
                let (sc, ob, got_h) = (self.l(), self.l(), self.l());
                self.line(&format!("br i1 {s}, label %{sc}, label %{ob}, !prof !0"));
                self.begin(&sc);
                self.line(&format!("br label %{got_h}"));
                self.begin(&ob);
                let h_raw = self.load("i64", n, layout::ctor_scalar(2, 0));
                self.line(&format!("br label %{got_h}"));
                self.begin(&got_h);
                let nh = self.phi(("1723", &sc), (&h_raw, &ob));
                let h1 = self.mix_hash("0", &nh);
                let h2 = self.mix_hash(&salt.to_string(), &h1);
                let h32 = self.t();
                self.line(&format!("{h32} = and i64 {h2}, 4294967295"));
                let data = self.t();
                self.line(&format!("{data} = or i64 {h32}, {}", 1u64 << flag_bit));
                let o = self.alloc_ctor(tag as u32, 1, 8);
                self.store("i64", &o, layout::ctor_word(0), n);
                self.store("i64", &o, layout::ctor_scalar(1, 0), &data);
                return o;
            }
            Form::ExprConst => {
                let (n, us) = (&vs[0], &vs[1]);
                let is_nil = self.t();
                self.line(&format!("{is_nil} = icmp eq i64 {us}, 1"));
                let (fast, slow, done) = (self.l(), self.l(), self.l());
                self.line(&format!("br i1 {is_nil}, label %{fast}, label %{slow}, !prof !2"));
                self.begin(&fast);
                let s = self.is_scalar(n);
                let (sc, ob, got_h) = (self.l(), self.l(), self.l());
                self.line(&format!("br i1 {s}, label %{sc}, label %{ob}, !prof !0"));
                self.begin(&sc);
                self.line(&format!("br label %{got_h}"));
                self.begin(&ob);
                let h_raw = self.load("i64", n, layout::ctor_scalar(2, 0));
                self.line(&format!("br label %{got_h}"));
                self.begin(&got_h);
                let nh = self.phi(("1723", &sc), (&h_raw, &ob));
                let h1 = self.mix_hash(&nh, "7");
                let h2 = self.mix_hash("5", &h1);
                let data = self.t();
                self.line(&format!("{data} = and i64 {h2}, 4294967295"));
                let o = self.alloc_ctor(4, 2, 8);
                self.store("i64", &o, layout::ctor_word(0), n);
                self.store("i64", &o, layout::ctor_word(1), "1");
                self.store("i64", &o, layout::ctor_scalar(2, 0), &data);
                let fast_end = self.cur();
                self.line(&format!("br label %{done}"));
                self.begin(&slow);
                let sl = self.call_slot(k, vs, false);
                let slow_end = self.cur();
                self.line(&format!("br label %{done}"));
                self.begin(&done);
                return self.phi((&o, &fast_end), (&sl, &slow_end));
            }
            Form::ExprBinding(tag) => {
                let (bn, ty, body, bi) = (&vs[0], &vs[1], &vs[2], &vs[3]);
                let tg1 = self.load("i8", ty, layout::TAG);
                let tg2 = self.load("i8", body, layout::TAG);
                let e1 = self.t();
                self.line(&format!("{e1} = icmp eq i64 {tg1}, {EXTERNAL}"));
                let e2 = self.t();
                self.line(&format!("{e2} = icmp eq i64 {tg2}, {EXTERNAL}"));
                let any_ext = self.t();
                self.line(&format!("{any_ext} = or i1 {e1}, {e2}"));
                let (fast, slow, done) = (self.l(), self.l(), self.l());
                self.line(&format!("br i1 {any_ext}, label %{slow}, label %{fast}, !prof !1"));
                self.begin(&fast);
                let td = self.expr_data(ty);
                let bd = self.expr_data(body);
                let dt_s = self.t();
                self.line(&format!("{dt_s} = lshr i64 {td}, 32"));
                let dt = self.t();
                self.line(&format!("{dt} = and i64 {dt_s}, 255"));
                let db_s = self.t();
                self.line(&format!("{db_s} = lshr i64 {bd}, 32"));
                let db = self.t();
                self.line(&format!("{db} = and i64 {db_s}, 255"));
                let dcmp = self.t();
                self.line(&format!("{dcmp} = icmp ugt i64 {dt}, {db}"));
                let dmax = self.t();
                self.line(&format!("{dmax} = select i1 {dcmp}, i64 {dt}, i64 {db}"));
                let depth = self.t();
                self.line(&format!("{depth} = add i64 {dmax}, 1"));
                let seed = if tag == 6 { "29" } else { "31" };
                let h1 = self.mix_hash32(seed, &td);
                let h = self.mix_hash32(&h1, &bd);
                let dcap = self.t();
                self.line(&format!("{dcap} = icmp ugt i64 {depth}, 255"));
                let dclamped = self.t();
                self.line(&format!("{dclamped} = select i1 {dcap}, i64 255, i64 {depth}"));
                let dsh = self.t();
                self.line(&format!("{dsh} = shl i64 {dclamped}, 32"));
                let rt_v = self.t();
                self.line(&format!("{rt_v} = lshr i64 {td}, 44"));
                let rb_v = self.t();
                self.line(&format!("{rb_v} = lshr i64 {bd}, 44"));
                let rb_nz = self.t();
                self.line(&format!("{rb_nz} = icmp ne i64 {rb_v}, 0"));
                let rb_m1 = self.t();
                self.line(&format!("{rb_m1} = sub i64 {rb_v}, 1"));
                let rb_sat = self.t();
                self.line(&format!("{rb_sat} = select i1 {rb_nz}, i64 {rb_m1}, i64 0"));
                let rcmp = self.t();
                self.line(&format!("{rcmp} = icmp ugt i64 {rt_v}, {rb_sat}"));
                let rmax = self.t();
                self.line(&format!("{rmax} = select i1 {rcmp}, i64 {rt_v}, i64 {rb_sat}"));
                let rsh = self.t();
                self.line(&format!("{rsh} = shl i64 {rmax}, 44"));
                let flags_or = self.t();
                self.line(&format!("{flags_or} = or i64 {td}, {bd}"));
                let flags = self.t();
                self.line(&format!("{flags} = and i64 {flags_or}, 16492674416640"));
                let d1 = self.t();
                self.line(&format!("{d1} = or i64 {h}, {dsh}"));
                let d2 = self.t();
                self.line(&format!("{d2} = or i64 {d1}, {flags}"));
                let data = self.t();
                self.line(&format!("{data} = or i64 {d2}, {rsh}"));
                let o = self.alloc_ctor(tag as u32, 3, 9);
                self.store("i64", &o, layout::ctor_word(0), bn);
                self.store("i64", &o, layout::ctor_word(1), ty);
                self.store("i64", &o, layout::ctor_word(2), body);
                self.store("i64", &o, layout::ctor_scalar(3, 0), &data);
                self.store("i8", &o, layout::ctor_scalar(3, 8), bi);
                let fast_end = self.cur();
                self.line(&format!("br label %{done}"));
                self.begin(&slow);
                let sl = self.call_slot(k, vs, false);
                let slow_end = self.cur();
                self.line(&format!("br label %{done}"));
                self.begin(&done);
                return self.phi((&o, &fast_end), (&sl, &slow_end));
            }
            _ => {}
        }
        let (fast, slow, done) = (self.l(), self.l(), self.l());
        // The condition of the common case, then its value there.
        let cond = match form {
            Form::OfNat(_) => self.is_scalar(&vs[0]),
            Form::GetD { .. } => {
                let s = self.is_scalar(&vs[3]);
                let ok = self.l();
                let r = self.t();
                // Evaluate the bound only for a small index.
                self.line(&format!("br i1 {s}, label %{ok}, label %{slow}"));
                self.begin(&ok);
                let i = self.unbx(&vs[3]);
                let n = self.load("i64", &vs[2], layout::ARRAY_SIZE);
                self.line(&format!("{r} = icmp ult i64 {i}, {n}"));
                r
            }
            Form::RefGet | Form::RefTake => {
                let rc = self.load_rc(&vs[2]);
                let local = self.t();
                self.line(&format!("{local} = icmp sgt i32 {rc}, 0"));
                local
            }
            Form::ArraySwap => {
                let both_sc = self.t();
                self.line(&format!("{both_sc} = and i64 {}, {}", vs[2], vs[3]));
                let sc = self.is_scalar(&both_sc);
                let ok = self.l();
                self.line(&format!("br i1 {sc}, label %{ok}, label %{slow}"));
                self.begin(&ok);
                let i = self.unbx(&vs[2]);
                let j = self.unbx(&vs[3]);
                let rc = self.load_rc(&vs[1]);
                let e = self.t();
                self.line(&format!("{e} = icmp eq i32 {rc}, 1"));
                let n = self.load("i64", &vs[1], layout::ARRAY_SIZE);
                let inbi = self.t();
                self.line(&format!("{inbi} = icmp ult i64 {i}, {n}"));
                let inbj = self.t();
                self.line(&format!("{inbj} = icmp ult i64 {j}, {n}"));
                let inb = self.t();
                self.line(&format!("{inb} = and i1 {inbi}, {inbj}"));
                let c = self.t();
                self.line(&format!("{c} = and i1 {e}, {inb}"));
                c
            }
            Form::RefPut | Form::RefSwap => {
                // A cell of this thread with a context word, then that word against the host's current context.
                let rc = self.load_rc(&vs[2]);
                let local = self.t();
                self.line(&format!("{local} = icmp sgt i32 {rc}, 0"));
                let other = self.load("i8", &vs[2], layout::OTHER);
                let tracked = self.t();
                self.line(&format!("{tracked} = icmp eq i64 {other}, {}", lean_rt::obj::CELL_CONTEXT_MARK));
                let both = self.t();
                self.line(&format!("{both} = and i1 {local}, {tracked}"));
                let ok = self.l();
                self.line(&format!("br i1 {both}, label %{ok}, label %{slow}"));
                self.begin(&ok);
                let context = self.load("i64", &vs[2], layout::CELL_CONTEXT);
                let cp = self.t();
                self.line(&format!("{cp} = getelementptr i8, ptr %ctx, i64 {CELL_CONTEXT}"));
                let cur_p = self.t();
                self.line(&format!("{cur_p} = load ptr, ptr {cp}"));
                let cur = self.t();
                self.line(&format!("{cur} = load i64, ptr {cur_p}"));
                let same = self.t();
                self.line(&format!("{same} = icmp eq i64 {context}, {cur}"));
                same
            }
            _ => unreachable!("{form:?}"),
        };
        self.line(&format!("br i1 {cond}, label %{fast}, label %{slow}"));
        self.begin(&fast);
        let v = match form {
            Form::OfNat(bits) => {
                let x = self.unbx(&vs[0]);
                if bits == 64 { x } else {
                    let m = self.t();
                    self.line(&format!("{m} = and i64 {x}, {}", (1u64 << bits) - 1));
                    m
                }
            }
            Form::GetD { owned } => {
                let i = self.unbx(&vs[3]);
                let off = self.t();
                self.line(&format!("{off} = shl i64 {i}, 3"));
                let base = self.at(&vs[2], layout::ARRAY_DATA);
                let p = self.t();
                self.line(&format!("{p} = getelementptr i8, ptr {base}, i64 {off}"));
                let x = self.t();
                self.line(&format!("{x} = load i64, ptr {p}"));
                if owned { self.inc_n(&x, 1); }
                x
            }
            Form::ArraySwap => {
                let i = self.unbx(&vs[2]);
                let j = self.unbx(&vs[3]);
                let offi = self.t();
                let offj = self.t();
                self.line(&format!("{offi} = shl i64 {i}, 3"));
                self.line(&format!("{offj} = shl i64 {j}, 3"));
                let base = self.at(&vs[1], layout::ARRAY_DATA);
                let pi = self.t();
                let pj = self.t();
                self.line(&format!("{pi} = getelementptr i8, ptr {base}, i64 {offi}"));
                self.line(&format!("{pj} = getelementptr i8, ptr {base}, i64 {offj}"));
                let vi = self.t();
                let vj = self.t();
                self.line(&format!("{vi} = load i64, ptr {pi}"));
                self.line(&format!("{vj} = load i64, ptr {pj}"));
                self.line(&format!("store i64 {vj}, ptr {pi}"));
                self.line(&format!("store i64 {vi}, ptr {pj}"));
                vs[1].clone()
            }
            Form::RefPut => {
                let p = self.at(&vs[2], layout::CELL_VALUE);
                let old = self.t();
                self.line(&format!("{old} = load i64, ptr {p}"));
                self.line(&format!("store i64 {}, ptr {p}", vs[3]));
                // An emptied cell (`ST.Ref.take`) holds null.
                let some = self.t();
                self.line(&format!("{some} = icmp ne i64 {old}, 0"));
                let (rel, after) = (self.l(), self.l());
                self.line(&format!("br i1 {some}, label %{rel}, label %{after}"));
                self.begin(&rel);
                self.dec_obj(&old);
                self.line(&format!("br label %{after}"));
                self.begin(&after);
                "1".to_string()
            }
            Form::RefSwap => {
                let p = self.at(&vs[2], layout::CELL_VALUE);
                let old = self.t();
                self.line(&format!("{old} = load i64, ptr {p}"));
                self.line(&format!("store i64 {}, ptr {p}", vs[3]));
                old
            }
            Form::RefGet | Form::RefTake => {
                let p = self.at(&vs[2], layout::CELL_VALUE);
                let v = self.t();
                self.line(&format!("{v} = load i64, ptr {p}"));
                if form == Form::RefTake {
                    self.line(&format!("store i64 0, ptr {p}"));
                } else {
                    self.inc_n(&v, 1);
                }
                v
            }
            _ => unreachable!("{form:?}"),
        };
        let fast_end = self.cur();
        self.line(&format!("br label %{done}"));
        self.begin(&slow);
        let s = self.call_slot(k, vs, false);
        let slow_end = self.cur();
        self.line(&format!("br label %{done}"));
        self.begin(&done);
        self.phi((&v, &fast_end), (&s, &slow_end))
    }

    /// `lean_uint64_mix_hash(h, k)`.
    fn mix_hash(&mut self, h: &str, k: &str) -> String {
        let m = 0xc6a4a7935bd1e995u64 as i64;
        let k1 = self.t();
        self.line(&format!("{k1} = mul i64 {k}, {m}"));
        let k2 = self.t();
        self.line(&format!("{k2} = lshr i64 {k1}, 47"));
        let k3 = self.t();
        self.line(&format!("{k3} = xor i64 {k1}, {k2}"));
        let k4 = self.t();
        self.line(&format!("{k4} = xor i64 {k3}, {m}"));
        let h1 = self.t();
        self.line(&format!("{h1} = xor i64 {h}, {k4}"));
        let h2 = self.t();
        self.line(&format!("{h2} = mul i64 {h1}, {m}"));
        h2
    }

    /// `lean_uint32_mix_hash((uint32_t)h, (uint32_t)k)`, zero-extended to `i64`.
    fn mix_hash32(&mut self, h: &str, k: &str) -> String {
        let h32 = self.t();
        self.line(&format!("{h32} = trunc i64 {h} to i32"));
        let k32 = self.t();
        self.line(&format!("{k32} = trunc i64 {k} to i32"));
        let k1 = self.t();
        self.line(&format!("{k1} = mul i32 {k32}, {}", 0xcc9e_2d51u32 as i32));
        let k2 = self.t();
        self.line(&format!("{k2} = lshr i32 {k1}, 15"));
        let k3 = self.t();
        self.line(&format!("{k3} = xor i32 {k1}, {k2}"));
        let k4 = self.t();
        self.line(&format!("{k4} = mul i32 {k3}, {}", 0x1b87_3593u32 as i32));
        let h1 = self.t();
        self.line(&format!("{h1} = xor i32 {h32}, {k4}"));
        let r1 = self.t();
        self.line(&format!("{r1} = shl i32 {h1}, 13"));
        let r2 = self.t();
        self.line(&format!("{r2} = lshr i32 {h1}, 19"));
        let h2 = self.t();
        self.line(&format!("{h2} = or i32 {r1}, {r2}"));
        let h3 = self.t();
        self.line(&format!("{h3} = mul i32 {h2}, 5"));
        let h4 = self.t();
        self.line(&format!("{h4} = add i32 {h3}, {}", 0xe654_6b64u32 as i32));
        let hz = self.t();
        self.line(&format!("{hz} = zext i32 {h4} to i64"));
        hz
    }

    /// Inline `lean_expr_mk_app_data` (`prog::expr_app_data`).
    fn expr_mk_app_data(&mut self, f: &str, a: &str) -> String {
        let h = self.mix_hash32(f, a);

        let df1 = self.t();
        self.line(&format!("{df1} = lshr i64 {f}, 32"));
        let df = self.t();
        self.line(&format!("{df} = and i64 {df1}, 255"));
        let da1 = self.t();
        self.line(&format!("{da1} = lshr i64 {a}, 32"));
        let da = self.t();
        self.line(&format!("{da} = and i64 {da1}, 255"));
        let dcmp = self.t();
        self.line(&format!("{dcmp} = icmp ugt i64 {df}, {da}"));
        let dmax = self.t();
        self.line(&format!("{dmax} = select i1 {dcmp}, i64 {df}, i64 {da}"));
        let dinc = self.t();
        self.line(&format!("{dinc} = add i64 {dmax}, 1"));
        let dcap = self.t();
        self.line(&format!("{dcap} = icmp ugt i64 {dinc}, 255"));
        let depth = self.t();
        self.line(&format!("{depth} = select i1 {dcap}, i64 255, i64 {dinc}"));
        let depth_sh = self.t();
        self.line(&format!("{depth_sh} = shl i64 {depth}, 32"));

        let rf = self.t();
        self.line(&format!("{rf} = lshr i64 {f}, 44"));
        let ra = self.t();
        self.line(&format!("{ra} = lshr i64 {a}, 44"));
        let rcmp = self.t();
        self.line(&format!("{rcmp} = icmp ugt i64 {rf}, {ra}"));
        let rmax = self.t();
        self.line(&format!("{rmax} = select i1 {rcmp}, i64 {rf}, i64 {ra}"));
        let range_sh = self.t();
        self.line(&format!("{range_sh} = shl i64 {rmax}, 44"));

        let flags_or = self.t();
        self.line(&format!("{flags_or} = or i64 {f}, {a}"));
        let flags = self.t();
        self.line(&format!("{flags} = and i64 {flags_or}, 16492674416640"));
        let o1 = self.t();
        self.line(&format!("{o1} = or i64 {flags}, {h}"));
        let o2 = self.t();
        self.line(&format!("{o2} = or i64 {o1}, {depth_sh}"));
        let res = self.t();
        self.line(&format!("{res} = or i64 {o2}, {range_sh}"));
        res
    }

    /// The data field of an expression constructor object (not external).
    fn expr_data(&mut self, o: &str) -> String {
        let n = self.load("i8", o, layout::OTHER);
        let off = self.t();
        self.line(&format!("{off} = shl i64 {n}, 3"));
        let base = self.at(o, layout::ctor_word(0));
        let p = self.t();
        self.line(&format!("{p} = getelementptr i8, ptr {base}, i64 {off}"));
        let v = self.t();
        self.line(&format!("{v} = load i64, ptr {p}"));
        v
    }

    /// `lean_name_eq`: the same object, else two names of the same cached hash compared by the runtime.
    fn name_eq(&mut self, a: &str, b: &str) -> String {
        let (objects, hashes, call, done) = (self.l(), self.l(), self.l(), self.l());
        let entry = self.cur();
        let same = self.t();
        self.line(&format!("{same} = icmp eq i64 {a}, {b}"));
        self.line(&format!("br i1 {same}, label %{done}, label %{objects}"));
        self.begin(&objects);
        let either = self.t();
        self.line(&format!("{either} = or i64 {a}, {b}"));
        let scalar = self.is_scalar(&either);
        self.line(&format!("br i1 {scalar}, label %{done}, label %{hashes}"));
        self.begin(&hashes);
        self.live(a);
        self.live(b);
        let ha = self.load("i64", a, layout::ctor_scalar(2, 0));
        let hb = self.load("i64", b, layout::ctor_scalar(2, 0));
        let equal = self.t();
        self.line(&format!("{equal} = icmp eq i64 {ha}, {hb}"));
        self.line(&format!("br i1 {equal}, label %{call}, label %{done}"));
        self.begin(&call);
        let f = self.rt_fn(NAME_EQ);
        let r = self.t();
        self.line(&format!("{r} = call i64 {f}(i64 {a}, i64 {b})"));
        let call_end = self.cur();
        self.line(&format!("br label %{done}"));
        self.begin(&done);
        let v = self.t();
        self.line(&format!("{v} = phi i64 [ 1, %{entry} ], [ 0, %{objects} ], [ 0, %{hashes} ], [ {r}, %{call_end} ]"));
        v
    }

    /// Branch to `ok` when `o` is provably a plain `Expr` untouched by `cleanupAnnotations` (`strip_mdata`)
    /// or `consumeTypeAnnotations` (`!strip_mdata`), otherwise branch to `slow`.
    fn branch_if_unannotated(&mut self, o: &str, strip_mdata: bool, ok: &str, slow: &str) {
        let h_out = lean_rt::name::mix_hash(1723, lean_rt::name::string_hash(b"outParam"));
        let h_semi = lean_rt::name::mix_hash(1723, lean_rt::name::string_hash(b"semiOutParam"));
        let h_opt = lean_rt::name::mix_hash(1723, lean_rt::name::string_hash(b"optParam"));
        let h_auto = lean_rt::name::mix_hash(1723, lean_rt::name::string_hash(b"autoParam"));
        self.live(o);
        let tg = self.load("i8", o, layout::TAG);
        let (check_app, app1_const, app1_hash, app2, app2_const, app2_hash) =
            (self.l(), self.l(), self.l(), self.l(), self.l(), self.l());
        if strip_mdata {
            self.line(&format!("switch i64 {tg}, label %{ok} [ i64 5, label %{check_app}  i64 10, label %{slow}  i64 {EXTERNAL}, label %{slow} ]"));
        } else {
            self.line(&format!("switch i64 {tg}, label %{ok} [ i64 5, label %{check_app}  i64 {EXTERNAL}, label %{slow} ]"));
        }
        self.begin(&check_app);
        let f = self.load("i64", o, layout::ctor_word(0));
        self.live(&f);
        let ftg = self.load("i8", &f, layout::TAG);
        self.line(&format!("switch i64 {ftg}, label %{ok} [ i64 4, label %{app1_const}  i64 5, label %{app2}  i64 {EXTERNAL}, label %{slow} ]"));
        self.begin(&app1_const);
        let c = self.load("i64", &f, layout::ctor_word(0));
        let sc = self.is_scalar(&c);
        self.line(&format!("br i1 {sc}, label %{ok}, label %{app1_hash}, !prof !0"));
        self.begin(&app1_hash);
        self.live(&c);
        let h = self.load("i64", &c, layout::ctor_scalar(2, 0));
        let m1 = self.t();
        let m2 = self.t();
        let m = self.t();
        self.line(&format!("{m1} = icmp eq i64 {h}, {h_out}"));
        self.line(&format!("{m2} = icmp eq i64 {h}, {h_semi}"));
        self.line(&format!("{m} = or i1 {m1}, {m2}"));
        self.line(&format!("br i1 {m}, label %{slow}, label %{ok}, !prof !0"));
        self.begin(&app2);
        let f2 = self.load("i64", &f, layout::ctor_word(0));
        self.live(&f2);
        let f2tg = self.load("i8", &f2, layout::TAG);
        self.line(&format!("switch i64 {f2tg}, label %{ok} [ i64 4, label %{app2_const}  i64 {EXTERNAL}, label %{slow} ]"));
        self.begin(&app2_const);
        let c2 = self.load("i64", &f2, layout::ctor_word(0));
        let sc2 = self.is_scalar(&c2);
        self.line(&format!("br i1 {sc2}, label %{ok}, label %{app2_hash}, !prof !0"));
        self.begin(&app2_hash);
        self.live(&c2);
        let h2 = self.load("i64", &c2, layout::ctor_scalar(2, 0));
        let m3 = self.t();
        let m4 = self.t();
        let m_2 = self.t();
        self.line(&format!("{m3} = icmp eq i64 {h2}, {h_opt}"));
        self.line(&format!("{m4} = icmp eq i64 {h2}, {h_auto}"));
        self.line(&format!("{m_2} = or i1 {m3}, {m4}"));
        self.line(&format!("br i1 {m_2}, label %{slow}, label %{ok}, !prof !0"));
    }

    /// `Name.quickCmp` of the names `a` and `b` (borrowed) as 0, 1 or 2 (`Ordering`), as `name_quick_cmp_raw` gives
    /// it: equal for the same object, else by their hashes (the anonymous name's 1723, another's after its fields), and
    /// only names of equal hashes compared by the runtime.
    fn name_cmp(&mut self, a: &str, b: &str) -> String {
        let hash = |me: &mut Self, n: &str| {
            let s = me.is_scalar(n);
            let (sc, ob, done) = (me.l(), me.l(), me.l());
            me.line(&format!("br i1 {s}, label %{sc}, label %{ob}"));
            me.begin(&sc);
            me.line(&format!("br label %{done}"));
            me.begin(&ob);
            let h = me.load("i64", n, layout::ctor_scalar(2, 0));
            me.line(&format!("br label %{done}"));
            me.begin(&done);
            me.phi(("1723", &sc), (&h, &ob))
        };
        let same = self.t();
        self.line(&format!("{same} = icmp eq i64 {a}, {b}"));
        let (by_hash, same_l, slow, done) = (self.l(), self.l(), self.l(), self.l());
        self.line(&format!("br i1 {same}, label %{same_l}, label %{by_hash}"));
        self.begin(&by_hash);
        let ha = hash(self, a);
        let hb = hash(self, b);
        let lt = self.t();
        self.line(&format!("{lt} = icmp ult i64 {ha}, {hb}"));
        let gt = self.t();
        self.line(&format!("{gt} = icmp ugt i64 {ha}, {hb}"));
        let ord = self.t();
        self.line(&format!("{ord} = select i1 {gt}, i64 2, i64 0"));
        let differ = self.t();
        self.line(&format!("{differ} = or i1 {lt}, {gt}"));
        let hashed = self.cur();
        self.line(&format!("br i1 {differ}, label %{done}, label %{slow}"));
        self.begin(&slow);
        let f = self.rt_fn(NAME_CMP);
        let r = self.t();
        self.line(&format!("{r} = call i64 {f}(i64 {a}, i64 {b})"));
        let slow_end = self.cur();
        self.line(&format!("br label %{done}"));
        self.begin(&same_l);
        self.line(&format!("br label %{done}"));
        self.begin(&done);
        let v = self.t();
        self.line(&format!("{v} = phi i64 [ 1, %{same_l} ], [ {ord}, %{hashed} ], [ {r}, %{slow_end} ]"));
        v
    }

    /// With [`CHECKED`], that the operand `a` of an inline array form is an array: never one of the host's externals
    /// of an array type (the environment's extension arrays), which only the host's functions read.
    fn checked_array(&mut self, a: &str) {
        if !CHECKED { return; }
        let tg = self.load("i8", a, layout::TAG);
        let c = self.t();
        self.line(&format!("{c} = icmp eq i64 {tg}, {}", lean_rt::obj::ARRAY));
        let (yes, no) = (self.l(), self.l());
        self.line(&format!("br i1 {c}, label %{yes}, label %{no}"));
        self.begin(&no);
        let msg = format!("an inline array form on a non-array in {}", self.name);
        self.trap(&msg);
        self.begin(&yes);
    }

    fn is_external(&mut self, o: &str) -> String {
        let tg = self.load("i8", o, layout::TAG);
        let c = self.t();
        self.line(&format!("{c} = icmp eq i64 {tg}, {EXTERNAL}"));
        c
    }

    /// A host form (`Bi::for_host`) on argument words `vs`, as the interpreter runs it; external objects go to the
    /// replacement through slot `k`.
    fn inline_host(&mut self, bi: Bi, _k: u32, vs: &[String]) -> String {
        let helper = |me: &mut Self, off: u32, args: &[&str]| {
            let f = me.rt_fn(off);
            let r = me.t();
            let a: Vec<String> = args.iter().map(|a| format!("i64 {a}")).collect();
            me.line(&format!("{r} = call i64 {f}({})", a.join(", ")));
            r
        };
        let helper_ctx = |me: &mut Self, off: u32, a: &str, b: &str| {
            let f = me.rt_fn(off);
            let r = me.t();
            me.line(&format!("{r} = call i64 {f}(ptr %ctx, i64 {a}, i64 {b})"));
            me.check();
            r
        };
        match bi {
            Bi::ExprMkAppData => return self.expr_mk_app_data(&vs[0], &vs[1]),
            Bi::NameStr => {
                self.observe_str(&vs[1]);
                return helper(self, NAME_NODE, &[&vs[0], &vs[1], "1"]);
            }
            Bi::NameNum => return helper(self, NAME_NODE, &[&vs[0], &vs[1], "2"]),
            Bi::NameCmp => return self.name_cmp(&vs[0], &vs[1]),
            Bi::NameLt => {
                let c = self.name_cmp(&vs[0], &vs[1]);
                let b = self.t();
                self.line(&format!("{b} = icmp eq i64 {c}, 0"));
                let r = self.t();
                self.line(&format!("{r} = zext i1 {b} to i64"));
                return r;
            }
            _ => {}
        }
        let (fast, slow, done) = (self.l(), self.l(), self.l());
        let ext = match bi {
            Bi::ExprData => self.is_external(&vs[0]),
            Bi::ExprApp => {
                let a = self.is_external(&vs[0]);
                let b = self.is_external(&vs[1]);
                let c = self.t();
                self.line(&format!("{c} = or i1 {a}, {b}"));
                c
            }
            _ => unreachable!("{bi:?}"),
        };
        self.line(&format!("br i1 {ext}, label %{slow}, label %{fast}, !prof !1"));
        self.begin(&fast);
        let v = if bi == Bi::ExprData {
            self.expr_data(&vs[0])
        } else {
            let df = self.expr_data(&vs[0]);
            let da = self.expr_data(&vs[1]);
            let d = self.expr_mk_app_data(&df, &da);
            let o = self.alloc_ctor(5, 2, 8);
            self.store("i64", &o, layout::ctor_word(0), &vs[0]);
            self.store("i64", &o, layout::ctor_word(1), &vs[1]);
            self.store("i64", &o, layout::ctor_scalar(2, 0), &d);
            o
        };
        let fast_end = self.cur();
        self.line(&format!("br label %{done}"));
        self.begin(&slow);
        // The host's applications of external objects, without the slot's call.
        let s = if bi == Bi::ExprApp {
            helper_ctx(self, EXPR_APP, &vs[0], &vs[1])
        } else {
            let f = self.rt_fn(EXT_SPROJ);
            let r = self.t();
            self.line(&format!("{r} = call i64 {f}(ptr %ctx, i64 {}, i64 0, i64 0)", vs[0]));
            self.check();
            r
        };
        let slow_end = self.cur();
        self.line(&format!("br label %{done}"));
        self.begin(&done);
        self.phi((&v, &fast_end), (&s, &slow_end))
    }

    fn block(&mut self, b: &Block) {
        let n = b.instrs.len();
        // A call whose result the block returns, directly or through a join point that only returns its parameter.
        let returned = match &*b.term {
            Term::Ret(Arg::Var(v)) => Some(*v),
            Term::Jmp(j, args) => {
                let jp = &self.code.jps[*j as usize];
                match (&jp.body.instrs[..], &*jp.body.term) {
                    ([], Term::Ret(Arg::Var(v))) => jp.params.iter().position(|p| p.x == *v).and_then(|i| match args[i] {
                        Arg::Var(a) => Some(a),
                        Arg::Erased => None,
                    }),
                    _ => None,
                }
            }
            _ => None,
        };
        for (i, ins) in b.instrs.iter().enumerate() {
            if let Instr::VDecl(x, _, Expr::Fap(g, ys)) = ins
                && i + 1 == n
                && returned == Some(*x)
                && !ys.is_empty()
                && (*g == self.me || inline_form(&name_string(self.slots[*g as usize].name.borrow()), ys.len()).is_none())
            {
                let vs: Vec<String> = ys.iter().map(|a| self.arg(a)).collect();
                if *g == self.me {
                    // A call of the function itself in tail position: start over.
                    for (p, v) in self.code.params.clone().iter().zip(&vs) {
                        self.wr(*p, v);
                    }
                    self.line("br label %start");
                } else {
                    let r = self.call_slot(*g, &vs, true);
                    self.line(&format!("ret i64 {r}"));
                }
                return;
            }
            self.instr(ins);
        }
        self.term(&b.term);
    }

    fn instr(&mut self, ins: &Instr) {
        match ins {
            Instr::VDecl(x, ty, e) => {
                let v = self.expr(ty, e);
                self.wr(*x, &v);
            }
            Instr::Set(x, i, y) => {
                let o = self.rd(*x);
                self.live(&o);
                self.forget_children(&o);
                let v = self.arg(y);
                self.store("i64", &o, layout::ctor_word(*i as u64), &v);
            }
            Instr::SetTag(x, c) => {
                let o = self.rd(*x);
                self.live(&o);
                self.store("i8", &o, layout::TAG, &c.to_string());
            }
            Instr::USet(x, i, y) => {
                let o = self.rd(*x);
                self.live(&o);
                let v = self.rd(*y);
                self.store("i64", &o, layout::ctor_word(*i as u64), &v);
            }
            Instr::SSet(x, n, off, y, ty) => {
                let o = self.rd(*x);
                self.live(&o);
                let v = self.rd(*y);
                self.store(scalar_ty(ty), &o, layout::ctor_scalar(*n as u64, *off as u64), &v);
            }
            // Every `inc` and `dec` tests for a scalar, as the interpreter's do: the host can pass a scalar where the IR
            // takes an object (`box(0)` for a closure that is not called).
            Instr::Inc(x, n, _) => {
                let o = self.rd(*x);
                self.inc_n(&o, *n);
            }
            Instr::Dec(x, _, _) => {
                let o = self.rd(*x);
                self.dec_obj(&o);
            }
            Instr::Del(x) => {
                let o = self.rd(*x);
                self.live(&o);
                let s = self.is_scalar(&o);
                let (del, done) = (self.l(), self.l());
                self.line(&format!("br i1 {s}, label %{done}, label %{del}"));
                self.begin(&del);
                if CHECKED || lean_rt::native::HEAP_CHECK {
                    let f = self.rt_fn(FREE_CELL);
                    self.line(&format!("call void {f}(i64 {o})"));
                } else {
                    let tg = self.load("i8", &o, layout::TAG);
                    let is_c = self.t();
                    self.line(&format!("{is_c} = icmp ule i64 {tg}, {MAX_CTOR_TAG}"));
                    let sz = self.load("i16", &o, layout::CS_SZ);
                    let sz_nz = self.t();
                    self.line(&format!("{sz_nz} = icmp ne i64 {sz}, 0"));
                    let sz_sm = self.t();
                    self.line(&format!("{sz_sm} = icmp ule i64 {sz}, {SMALL_BYTES}"));
                    let ok1 = self.t();
                    self.line(&format!("{ok1} = and i1 {is_c}, {sz_nz}"));
                    let ok = self.t();
                    self.line(&format!("{ok} = and i1 {ok1}, {sz_sm}"));
                    let (fast, slow) = (self.l(), self.l());
                    self.line(&format!("br i1 {ok}, label %{fast}, label %{slow}, !prof !2"));
                    self.begin(&fast);
                    let hp = self.t();
                    self.line(&format!("{hp} = getelementptr i8, ptr %ctx, i64 {HEADS}"));
                    let heads = self.t();
                    self.line(&format!("{heads} = load ptr, ptr {hp}, !invariant.load !3"));
                    let sz7 = self.t();
                    self.line(&format!("{sz7} = add i64 {sz}, 7"));
                    let cls = self.t();
                    self.line(&format!("{cls} = lshr i64 {sz7}, 3"));
                    let slot = self.t();
                    self.line(&format!("{slot} = getelementptr ptr, ptr {heads}, i64 {cls}"));
                    let prev = self.t();
                    self.line(&format!("{prev} = load ptr, ptr {slot}"));
                    let p = self.t();
                    self.line(&format!("{p} = inttoptr i64 {o} to ptr"));
                    self.line(&format!("store ptr {prev}, ptr {p}"));
                    self.line(&format!("store ptr {p}, ptr {slot}"));
                    self.line(&format!("br label %{done}"));
                    self.begin(&slow);
                    self.cold("free_cell", "void", &format!("i64 {o}"));
                }
                self.line(&format!("br label %{done}"));
                self.begin(&done);
            }
        }
    }

    fn ctor_fields(&mut self, o: &str, ys: &[Arg]) {
        for (i, y) in ys.iter().enumerate() {
            let v = self.arg(y);
            self.store("i64", o, layout::ctor_word(i as u64), &v);
        }
    }

    fn expr(&mut self, ty: &Ty, e: &Expr) -> String {
        match e {
            Expr::Ctor(info, ys) => {
                if info.size == 0 && info.usize == 0 && info.ssize == 0 {
                    return (bx(info.cidx as usize) as u64).to_string();
                }
                let o = self.alloc_ctor(info.cidx, info.size, 8 * info.usize + info.ssize);
                self.ctor_fields(&o, &ys[..info.size as usize]);
                o
            }
            Expr::Reset(n, y) => {
                let o = self.rd(*y);
                self.live(&o);
                let rc = self.load_rc(&o);
                let c = self.t();
                self.line(&format!("{c} = icmp eq i32 {rc}, 1"));
                let (excl, shared, done) = (self.l(), self.l(), self.l());
                self.line(&format!("br i1 {c}, label %{excl}, label %{shared}"));
                self.begin(&excl);
                for i in 0..*n {
                    let f = self.load("i64", &o, layout::ctor_word(i as u64));
                    self.dec_obj(&f);
                }
                let excl_end = self.cur();
                self.line(&format!("br label %{done}"));
                self.begin(&shared);
                self.dec_obj(&o);
                self.line(&format!("br label %{done}"));
                self.begin(&done);
                self.phi((&o, &excl_end), ("1", &shared))
            }
            Expr::Reuse(y, info, upd, ys) => {
                let o = self.rd(*y);
                let s = self.is_scalar(&o);
                let (fresh, keep, done) = (self.l(), self.l(), self.l());
                self.line(&format!("br i1 {s}, label %{fresh}, label %{keep}"));
                self.begin(&fresh);
                let n = self.alloc_ctor(info.cidx, info.size, 8 * info.usize + info.ssize);
                self.line(&format!("br label %{done}"));
                self.begin(&keep);
                self.live(&o);
                self.forget_children(&o);
                if *upd {
                    self.store("i8", &o, layout::TAG, &info.cidx.to_string());
                }
                self.line(&format!("br label %{done}"));
                self.begin(&done);
                let r = self.phi((&n, &fresh), (&o, &keep));
                self.ctor_fields(&r, &ys[..info.size as usize]);
                r
            }
            Expr::Proj(i, y) => {
                let o = self.rd(*y);
                if self.is_plain(*y) {
                    self.live(&o);
                    return self.load("i64", &o, layout::ctor_word(*i as u64));
                }
                self.proj(&o, *i)
            }
            Expr::UProj(i, y) => {
                let o = self.rd(*y);
                self.live(&o);
                self.load("i64", &o, layout::ctor_word(*i as u64))
            }
            Expr::SProj(n, off, y) => {
                let o = self.rd(*y);
                self.live(&o);
                if self.is_plain(*y) {
                    return self.load(scalar_ty(ty), &o, layout::ctor_scalar(*n as u64, *off as u64));
                }
                let tg = self.load("i8", &o, layout::TAG);
                let c = self.t();
                self.line(&format!("{c} = icmp eq i64 {tg}, {EXTERNAL}"));
                let (ext, own, done) = (self.l(), self.l(), self.l());
                self.line(&format!("br i1 {c}, label %{ext}, label %{own}, !prof !0"));
                self.begin(&ext);
                let ve = self.cold("ext_sproj", "i64", &format!("i64 {o}, i64 {n}, i64 {off}")).unwrap();
                self.check();
                let ext_end = self.cur();
                self.line(&format!("br label %{done}"));
                self.begin(&own);
                let vo = self.load(scalar_ty(ty), &o, layout::ctor_scalar(*n as u64, *off as u64));
                let own_end = self.cur();
                self.line(&format!("br label %{done}"));
                self.begin(&done);
                self.phi((&ve, &ext_end), (&vo, &own_end))
            }
            Expr::Fap(g, ys) => {
                if ys.is_empty() {
                    return self.constant(*g);
                }
                let vs: Vec<String> = ys.iter().map(|a| self.arg(a)).collect();
                let name = name_string(self.slots[*g as usize].name.borrow());
                if *g != self.me && let Some(form) = inline_form(&name, ys.len()) {
                    if let Some(rule) = form.rule() && !self.prims.iter().any(|p| p.0 == name) { self.prims.push((name, rule)); }
                    return match form {
                        Form::Bi(bi) => self.inline(bi, *g, &vs),
                        Form::Host(bi) => self.inline_host(bi, *g, &vs),
                        _ => self.inline_obj(form, *g, &vs),
                    };
                }
                self.call_slot_as(*g, &vs, false, ty.is_obj())
            }
            Expr::Pap(g, ys) => {
                let vs: Vec<String> = ys.iter().map(|a| self.arg(a)).collect();
                let n = vs.len();
                let sz = 24 + 8 * n;
                if CHECKED || lean_rt::native::HEAP_CHECK || sz > SMALL_BYTES {
                    self.fill_buf(&vs);
                    let slot = self.table(SLOT_WORDS * *g as usize);
                    let f = self.rt_fn(PAP);
                    let r = self.t();
                    self.line(&format!("{r} = call i64 {f}(ptr %ctx, ptr {slot}, ptr @slot.name.{g}, ptr %buf, i64 {n})"));
                    self.check();
                    r
                } else {
                    let slot = self.table(SLOT_WORDS * *g as usize);
                    let wp = self.table(SLOT_WORDS * *g as usize + 1);
                    let w = self.t();
                    self.line(&format!("{w} = load i64, ptr {wp}"));
                    let ar_sh = self.t();
                    self.line(&format!("{ar_sh} = lshr i64 {w}, 32"));
                    let ar = self.t();
                    self.line(&format!("{ar} = and i64 {ar_sh}, 65535"));
                    let ok_ar = self.t();
                    self.line(&format!("{ok_ar} = icmp ugt i64 {ar}, {n}"));
                    let (try_pop, alloc_fast, slow, done) = (self.l(), self.l(), self.l(), self.l());
                    self.line(&format!("br i1 {ok_ar}, label %{try_pop}, label %{slow}, !prof !2"));
                    self.begin(&try_pop);
                    let hp = self.t();
                    self.line(&format!("{hp} = getelementptr i8, ptr %ctx, i64 {HEADS}"));
                    let heads = self.t();
                    self.line(&format!("{heads} = load ptr, ptr {hp}, !invariant.load !3"));
                    let cls = sz / 8;
                    let hslot = self.t();
                    self.line(&format!("{hslot} = getelementptr ptr, ptr {heads}, i64 {cls}"));
                    let cell = self.t();
                    self.line(&format!("{cell} = load ptr, ptr {hslot}"));
                    let non_null = self.t();
                    self.line(&format!("{non_null} = icmp ne ptr {cell}, null"));
                    self.line(&format!("br i1 {non_null}, label %{alloc_fast}, label %{slow}, !prof !2"));
                    self.begin(&alloc_fast);
                    let next = self.t();
                    self.line(&format!("{next} = load ptr, ptr {cell}"));
                    self.line(&format!("store ptr {next}, ptr {hslot}"));
                    let hdr = layout::header_word(1, 0, 0, CLOSURE);
                    self.line(&format!("store i64 {hdr}, ptr {cell}"));
                    let fid_m = self.t();
                    self.line(&format!("{fid_m} = and i64 {w}, 4294967295"));
                    let fid = self.t();
                    self.line(&format!("{fid} = sub i64 {fid_m}, 1"));
                    let fun_p = self.t();
                    self.line(&format!("{fun_p} = getelementptr i8, ptr {cell}, i64 {}", layout::CLOSURE_FUN));
                    self.line(&format!("store i64 {fid}, ptr {fun_p}"));
                    let ar32 = self.t();
                    self.line(&format!("{ar32} = trunc i64 {ar} to i32"));
                    let af = self.t();
                    self.line(&format!("{af} = or i32 {ar32}, {}", (n as u32) << 16));
                    let af_p = self.t();
                    self.line(&format!("{af_p} = getelementptr i8, ptr {cell}, i64 {}", layout::CLOSURE_ARITY));
                    self.line(&format!("store i32 {af}, ptr {af_p}"));
                    for (i, v) in vs.iter().enumerate() {
                        let ap = self.t();
                        self.line(&format!("{ap} = getelementptr i8, ptr {cell}, i64 {}", layout::CLOSURE_ARGS as usize + 8 * i));
                        self.line(&format!("store i64 {v}, ptr {ap}"));
                    }
                    let rf = self.t();
                    self.line(&format!("{rf} = ptrtoint ptr {cell} to i64"));
                    let fast_end = self.cur();
                    self.line(&format!("br label %{done}"));
                    self.begin(&slow);
                    self.fill_buf(&vs);
                    let f = self.rt_fn(PAP);
                    let rs = self.t();
                    self.line(&format!("{rs} = call i64 {f}(ptr %ctx, ptr {slot}, ptr @slot.name.{g}, ptr %buf, i64 {n})"));
                    self.check();
                    let slow_end = self.cur();
                    self.line(&format!("br label %{done}"));
                    self.begin(&done);
                    self.phi((&rf, &fast_end), (&rs, &slow_end))
                }
            }
            Expr::Ap(c, ys) => {
                let cl = self.rd(*c);
                let vs: Vec<String> = ys.iter().map(|a| self.arg(a)).collect();
                self.fill_buf(&vs);
                let f = self.rt_fn(APPLY);
                let r = self.t();
                self.line(&format!("{r} = call i64 {f}(ptr %ctx, i64 {cl}, ptr %buf, i64 {})", vs.len()));
                self.check();
                r
            }
            Expr::Box(sty, y) => {
                let v = self.rd(*y);
                match sty {
                    Ty::U8 | Ty::U16 | Ty::U32 => self.bx(&v),
                    Ty::U64 | Ty::USize | Ty::Float => {
                        let o = self.alloc_ctor(0, 0, 8);
                        self.store("i64", &o, layout::ctor_scalar(0, 0), &v);
                        o
                    }
                    Ty::Float32 => {
                        let o = self.alloc_ctor(0, 0, 4);
                        self.store("i32", &o, layout::ctor_scalar(0, 0), &v);
                        o
                    }
                    _ => v,
                }
            }
            Expr::Unbox(y) => {
                let o = self.rd(*y);
                self.live(&o);
                match ty {
                    Ty::U8 | Ty::U16 | Ty::U32 => self.unbx(&o),
                    Ty::U64 | Ty::USize | Ty::Float => self.load("i64", &o, layout::ctor_scalar(0, 0)),
                    Ty::Float32 => self.load("i32", &o, layout::ctor_scalar(0, 0)),
                    _ => o,
                }
            }
            Expr::Lit(Lit::Str(s)) => {
                let j = match self.image_offset(s.addr()) {
                    Some(off) => self.lits.get(2, off.to_string()),
                    None => self.lits.get(0, s.as_str().to_string()),
                };
                self.lit(j)
            }
            Expr::Lit(Lit::Num(n)) => {
                if ty.is_obj() {
                    if n.is_scalar() {
                        (n.addr() as u64).to_string()
                    } else {
                        let j = match self.image_offset(n.addr()) {
                            Some(off) => self.lits.get(2, off.to_string()),
                            None => self.lits.get(1, n.big().to_string()),
                        };
                        self.lit(j)
                    }
                } else {
                    n.to_u64_wrapping().to_string()
                }
            }
            Expr::IsShared(y) => {
                let o = self.rd(*y);
                self.live(&o);
                let rc = self.load_rc(&o);
                let c = self.t();
                self.line(&format!("{c} = icmp ne i32 {rc}, 1"));
                let r = self.t();
                self.line(&format!("{r} = zext i1 {c} to i64"));
                r
            }
        }
    }

    /// The offset of a literal object in the module's IR image: the interpreter uses the image's object, and so does
    /// native code, so that what Lean code builds from it is the same, down to what writing it out shares.
    fn image_offset(&self, a: usize) -> Option<usize> {
        (self.image.0 <= a && a < self.image.0 + self.image.1).then(|| a - self.image.0)
    }

    fn lit(&mut self, j: u32) -> String {
        let p = self.table(SLOT_WORDS * self.nslots + j as usize);
        let v = self.t();
        self.line(&format!("{v} = load i64, ptr {p}"));
        v
    }

    fn term(&mut self, t: &Term) {
        match t {
            Term::Ret(a) => {
                let v = self.arg(a);
                self.line(&format!("ret i64 {v}"));
            }
            Term::Jmp(j, ys) => {
                let vs: Vec<String> = ys.iter().map(|a| self.arg(a)).collect();
                let ps: Vec<u32> = self.code.jps[*j as usize].params.iter().map(|p| p.x).collect();
                for (p, v) in ps.iter().zip(&vs) {
                    self.wr(*p, v);
                }
                self.line(&format!("br label %jp{j}"));
            }
            Term::Unreachable => {
                let msg = format!("unreachable code in {}", self.name);
                self.trap(&msg);
            }
            Term::Case(tid, x, ty, alts) => {
                let v = self.rd(*x);
                let plain = ty.is_obj() && (self.is_plain(*x) || !HOST_CASED.contains(&name_string(tid.borrow()).as_str()));
                let tg = if !ty.is_obj() { v.clone() } else if plain { self.plain_tag(&v) } else { self.obj_tag(&v) };
                // The first alternative in order that covers a tag, as the interpreter picks it.
                let mut assigned: Vec<(u32, usize)> = Vec::new();
                let mut default = None;
                for (i, (c, _, _)) in alts.iter().enumerate() {
                    match c {
                        Some(c) if default.is_none() && !assigned.iter().any(|(d, _)| d == c) => assigned.push((*c, i)),
                        None if default.is_none() => default = Some(i),
                        _ => {}
                    }
                }
                let labels: Vec<String> = alts.iter().map(|_| self.l()).collect();
                // Without a default, the last constructor's alternative takes the tags no other covers, as in stock's
                // code: a well-typed value has one of the constructors' tags.
                if default.is_none() {
                    default = assigned.pop().map(|(_, i)| i);
                }
                let dl = labels[default.expect("a case with an alternative")].clone();
                let cases: Vec<String> = assigned.iter().map(|(c, i)| format!("i64 {c}, label %{}", labels[*i])).collect();
                self.line(&format!("switch i64 {tg}, label %{dl} [ {} ]", cases.join(" ")));
                let used: Vec<usize> = assigned.iter().map(|(_, i)| *i).chain(default).collect();
                if plain { self.plain.push(*x); }
                for (i, (_, _, b)) in alts.iter().enumerate() {
                    if !used.contains(&i) { continue; }
                    self.begin(&labels[i]);
                    self.block(b);
                }
                if plain { self.plain.pop(); }
            }
        }
    }
}

/// The types whose values can be host objects: `Expr` and `Level` (handles), the constants map (`SMap`), the module
/// index's `HashMap` (its `DHashMap.Raw` at run time) and `AsyncConsts`; and the impure phase's `obj` and `tobj` of a
/// `case` with only a default, which stand for any type. A `case` on any other type reads its object's tag, and the
/// projections of its alternatives read their fields.
/// Types that the host may represent as external objects (whose constructors live in `lean_rt::views::LAYOUTS`).
const HOST_EXTERNAL_TYPES: &[&str] = &[
    "Lean.Expr",
    "Lean.Level",
    "Lean.ModuleData",
    "Lean.SMap",
    "Lean.ConstMap",
    "Lean.ImportedConsts",
    "Std.DHashMap.Raw",
    "Std.HashMap.Raw",
    "Lean.AsyncConsts",
    "Lean.Meta.DiscrTree.Trie",
];

const HOST_CASED: [&str; 11] = [
    "Lean.Expr", "Lean.Level", "Lean.SMap", "Lean.ConstMap", "Lean.ImportedConsts",
    "Std.DHashMap.Raw", "Std.HashMap.Raw", "Lean.AsyncConsts", "Lean.Meta.DiscrTree.Trie", "obj", "tobj",
];

/// Whether `ctor` is a constructor of `ty` (`"{ty}.{c}"` or `"{ty}.{c}._impl"`).
const fn ctor_of_type(ctor: &str, ty: &str) -> bool {
    let cb = ctor.as_bytes();
    let tb = ty.as_bytes();
    if cb.len() <= tb.len() + 1 || cb[tb.len()] != b'.' {
        return false;
    }
    let mut i = 0;
    while i < tb.len() {
        if cb[i] != tb[i] {
            return false;
        }
        i += 1;
    }
    let mut j = tb.len() + 1;
    while j < cb.len() {
        if cb[j] == b'.' {
            let suffix = b"._impl";
            if cb.len() - j != suffix.len() {
                return false;
            }
            let mut k = 0;
            while k < suffix.len() {
                if cb[j + k] != suffix[k] {
                    return false;
                }
                k += 1;
            }
            return true;
        }
        j += 1;
    }
    true
}

/// Bounds `(max_objs, max_scalar_words, max_ssize, has_usize)` over all constructors in
/// `lean_rt::views::LAYOUTS` belonging to any type in `HOST_EXTERNAL_TYPES`, derived from the active
/// Lean toolchain's own constructor layouts rather than hardcoded per Lean version.
const fn host_external_layout_bounds() -> (u32, u32, u32, bool) {
    let mut max_objs = 0u32;
    let mut max_scalar_words = 0u32;
    let mut max_ssize = 0u32;
    let mut has_usize = false;
    let mut li = 0;
    while li < lean_rt::views::LAYOUTS.len() {
        let l = &lean_rt::views::LAYOUTS[li];
        let mut ti = 0;
        let mut matched = false;
        while ti < HOST_EXTERNAL_TYPES.len() {
            if ctor_of_type(l.name, HOST_EXTERNAL_TYPES[ti]) {
                matched = true;
                break;
            }
            ti += 1;
        }
        if matched {
            if l.size > max_objs { max_objs = l.size; }
            if l.usize > 0 { has_usize = true; }
            if l.ssize > 0 {
                let words = l.size + l.usize;
                if words > max_scalar_words { max_scalar_words = words; }
                if l.ssize > max_ssize { max_ssize = l.ssize; }
            }
        }
        li += 1;
    }
    assert!(max_objs > 0 && max_ssize > 0, "HOST_EXTERNAL_TYPES missing from lean_rt::views::LAYOUTS");
    (max_objs, max_scalar_words, max_ssize, has_usize)
}

/// Derived host-external layout bounds `(max_objs, max_scalar_words, max_ssize, has_usize)`.
pub(crate) const HOST_EXTERNAL_BOUNDS: (u32, u32, u32, bool) = host_external_layout_bounds();

/// Variables in `code` that can never hold a host external object: created by constructor/closure/box expressions,
/// mutated in place as constructors, or projected beyond the toolchain's host-external constructor layouts
/// ([`HOST_EXTERNAL_BOUNDS`], derived from `lean_rt::views::LAYOUTS`).
fn collect_plain(code: &Code) -> FxHashSet<u32> {
    let (max_objs, max_scalar_words, max_ssize, has_usize) = HOST_EXTERNAL_BOUNDS;
    let mut jp_params = FxHashSet::default();
    for jp in &code.jps {
        for p in &jp.params {
            jp_params.insert(p.x);
        }
    }
    let mut plain = FxHashSet::default();
    fn visit(
        b: &Block,
        jp_params: &FxHashSet<u32>,
        plain: &mut FxHashSet<u32>,
        max_objs: u32,
        max_scalar_words: u32,
        max_ssize: u32,
        has_usize: bool,
    ) {
        for ins in &b.instrs {
            match ins {
                Instr::VDecl(x, _, e) => match e {
                    Expr::Ctor(..) | Expr::Reuse(..) | Expr::Pap(..) | Expr::Box(..) => {
                        if !jp_params.contains(x) {
                            plain.insert(*x);
                        }
                    }
                    Expr::Proj(i, y) if *i >= max_objs => {
                        plain.insert(*y);
                    }
                    Expr::UProj(_, y) if !has_usize => {
                        plain.insert(*y);
                    }
                    Expr::SProj(n, off, y) if *n > max_scalar_words || *off >= max_ssize => {
                        plain.insert(*y);
                    }
                    _ => {}
                },
                Instr::Set(x, ..) | Instr::SetTag(x, ..) | Instr::USet(x, ..) | Instr::SSet(x, ..) | Instr::Del(x) => {
                    plain.insert(*x);
                }
                _ => {}
            }
        }
        if let Term::Case(_, _, _, alts) = &*b.term {
            for (_, _, alt) in alts {
                visit(alt, jp_params, plain, max_objs, max_scalar_words, max_ssize, has_usize);
            }
        }
    }
    visit(&code.body, &jp_params, &mut plain, max_objs, max_scalar_words, max_ssize, has_usize);
    for jp in &code.jps {
        visit(&jp.body, &jp_params, &mut plain, max_objs, max_scalar_words, max_ssize, has_usize);
    }
    plain
}
thread_local! {
    /// The trap messages of the function being emitted: global name and bytes.
    static MSGS: std::cell::RefCell<Vec<(String, Vec<u8>)>> = const { std::cell::RefCell::new(Vec::new()) };
}

/// The LLVM symbol of a function's code (named by its Lean name, for profiles) or a slot's stub (`#stub`).
/// The symbol of a function called directly: of a function the library's modules share ([`Layout::exported`]), its
/// name with `%` and `@` escaped (a linker reads `@` in a global symbol's name as its version), else its own.
fn direct_symbol(name: &str, layout: &Layout) -> String {
    if layout.exported.contains_key(name) {
        symbol_of(&name.replace('%', "%25").replace('@', "%40"), "")
    } else {
        symbol_of(name, "")
    }
}

fn symbol_of(name: &str, suffix: &str) -> String {
    format!("@\"{}{suffix}\"", bytes_lit(name.as_bytes()))
}

fn scalar_ty(t: &Ty) -> &'static str {
    match t {
        Ty::U8 => "i8",
        Ty::U16 => "i16",
        Ty::U32 | Ty::Float32 => "i32",
        _ => "i64",
    }
}

/// The runtime's functions called through thunks ([`Fun::cold`]): name, offset in the context, result and parameters
/// after the context (`alloc_ctor` takes none).
const COLD: [(&str, u32, &str, &[&str]); 9] = [
    ("ext_tag", EXT_TAG, "i64", &["i64"]),
    ("ext_proj", EXT_PROJ, "i64", &["i64", "i64"]),
    ("ext_sproj", EXT_SPROJ, "i64", &["i64", "i64", "i64"]),
    ("trap", TRAP, "void", &["ptr", "i64"]),
    ("constant", CONSTANT, "i64", &["ptr", "ptr"]),
    ("alloc_ctor", ALLOC_CTOR, "i64", &["i64", "i64", "i64"]),
    ("free_cell", FREE_CELL, "void", &["i64"]),
    ("free", FREE, "void", &["i64"]),
    ("init_table", INIT_TABLE, "ptr", &["ptr"]),
];

/// Native code never unwinds: the runtime's functions it calls are `extern "C"`, which abort on a panic, so every
/// function is `nounwind` and has no unwind table.
const PRELUDE: &str = r#"target triple = "TARGET_TRIPLE"

declare { i64, i1 } @llvm.uadd.with.overflow.i64(i64, i64)
declare { i64, i1 } @llvm.umul.with.overflow.i64(i64, i64)
declare { i32, i1 } @llvm.sadd.with.overflow.i32(i32, i32)
declare { i32, i1 } @llvm.ssub.with.overflow.i32(i32, i32)
declare { i32, i1 } @llvm.smul.with.overflow.i32(i32, i32)
declare i32 @memcmp(ptr, ptr, i64)
declare void @llvm.memcpy.p0.p0.i64(ptr noalias writeonly, ptr noalias readonly, i64, i1 immarg)

!0 = !{!"branch_weights", i32 1, i32 4000}
!1 = !{!"branch_weights", i32 1, i32 4}
!2 = !{!"branch_weights", i32 4000, i32 1}
!3 = !{}

define internal void @lean_inc(i64 %o, i32 %n) alwaysinline nounwind {
  %s = and i64 %o, 1
  %c = icmp ne i64 %s, 0
  br i1 %c, label %done, label %obj
obj:
  %p = inttoptr i64 %o to ptr
  %rc = load atomic i32, ptr %p monotonic, align 4
  %live = icmp sgt i32 %rc, 0
  br i1 %live, label %bump, label %shared, !prof !2
bump:
  %rc1 = add i32 %rc, %n
  store i32 %rc1, ptr %p
  br label %done
shared:
  %mt = icmp slt i32 %rc, 0
  br i1 %mt, label %atomic, label %done, !prof !0
atomic:
  %old = atomicrmw sub ptr %p, i32 %n monotonic
  br label %done
done:
  ret void
}

define internal void @lean_dec(ptr %ctx, i64 %o) alwaysinline nounwind {
  %s = and i64 %o, 1
  %c = icmp ne i64 %s, 0
  br i1 %c, label %done, label %obj
obj:
  %p = inttoptr i64 %o to ptr
  %rc = load atomic i32, ptr %p monotonic, align 4
  %many = icmp sgt i32 %rc, 1
  br i1 %many, label %drop, label %last
drop:
  %rc1 = sub i32 %rc, 1
  store i32 %rc1, ptr %p
  br label %done
last:
  %one = icmp eq i32 %rc, 1
  br i1 %one, label %free, label %shared
shared:
  %mt = icmp slt i32 %rc, 0
  br i1 %mt, label %atomic, label %done, !prof !0
atomic:
  %old = atomicrmw add ptr %p, i32 1 acq_rel
  %dead = icmp eq i32 %old, -1
  br i1 %dead, label %free_mt, label %done, !prof !0
free_mt:
  store i32 1, ptr %p
  br label %free
free:
  FREE_CALL
  br label %done
done:
  ret void
}
FREE_SMALL_DEF
"#;

/// What a module's code is compiled from: its IR image (where it is mapped and its size), whose declarations and
/// literal objects the code refers to by offset, or the declarations of a module the host built, which the code names.
#[derive(Clone, Copy)]
pub enum Source {
    Image(usize, usize),
    Declarations,
}

/// The LLVM IR of a module, `decls` its IR declarations, `name` and `image_hash` its identity, `source` what they are
/// read from, `symbol` its descriptor's symbol.
/// Where a module's functions go in the library: whether each function keeps frame pointers and internal symbols
/// (a profiling build, for perf call graphs through native code).
pub struct Layout {
    pub profile: bool,
    /// The functions the runtime does not run from their IR (primitives, host replacements, expansions): calls of
    /// them go through the module's table even when the module declares them.
    pub indirect: rustc_hash::FxHashSet<String>,
    /// In a library of several modules: the functions its modules compile that their native code calls directly
    /// ([`exported`]), with their arities.
    pub exported: FxHashMap<String, usize>,
}

/// The functions of a library of the modules `modules` (each its IR declarations and the region of its image) that
/// calls in all of them reach directly, with their arities: those with IR in their module's image, which the runtime runs
/// from their IR (not in `indirect`), of a name declared once in the library. A function gets native code only from
/// its module's image, and the library is loaded only with all its modules' images, so a caller's code is installed
/// only with its callee's.
pub fn exported(modules: &[(Vec<Ref<'_, IrDecl>>, (usize, usize))], indirect: &FxHashSet<String>) -> FxHashMap<String, usize> {
    let mut declared: FxHashMap<String, (usize, usize)> = FxHashMap::default();
    for (decls, image) in modules {
        for &d in decls {
            if d.addr().checked_sub(image.0).is_none_or(|o| o >= image.1) { continue; }
            let head = decode_head(d);
            if head.ext.is_some() { continue; }
            declared.entry(name_string(head.name())).or_insert((0, head.params.len())).0 += 1;
        }
    }
    declared.into_iter().filter(|(n, (count, _))| *count == 1 && !indirect.contains(n)).map(|(n, (_, arity))| (n, arity)).collect()
}

/// Output of [`emit_module`]: the module's LLVM IR and the inline-primitive assumptions it relies on,
/// deduplicated at link time into the library's [`lean_rt::native::Index`].
pub struct EmittedModule {
    pub ll: String,
    pub prims: Vec<(String, String)>,
}

pub fn emit_module(name: Ref<'_, lean_rt::views::Name>, image_hash: &[u8; 32], source: Source, decls: &[Ref<'_, IrDecl>], symbol: &str, layout: &Layout) -> EmittedModule {
    // A module compiled from its declarations has no image: every declaration given is the module's, and literals are
    // made from their bytes.
    let image = match source { Source::Image(begin, size) => (begin, size), Source::Declarations => (0, 0) };
    let mut slots = Slots::default();
    let fold_result = layout.indirect.contains(FOLD_RESULT).then(|| Obj::<Name>::of_str(FOLD_RESULT));
    let mut codes = Vec::new();
    for (i, &d) in decls.iter().enumerate() {
        let head = decode_head(d);
        if head.ext.is_some() {
            continue;
        }
        let mut code = decode_code(&head, &mut slots);
        if let Some(result) = &fold_result
            && !lean_rt::name::eq(head.name(), result.borrow())
        {
            project_constant_folds(&mut code, |g| {
                is_constant_fold(slots.slots[g as usize].name.borrow()).then(|| slots.fun(result.borrow()))
            });
        }
        let me = slots.fun(head.name());
        codes.push((head, code, me, i));
    }
    // Each slot's stub arity, from its full applications.
    fn arities(b: &Block, slots: &mut [Slot]) {
        for i in &b.instrs {
            if let Instr::VDecl(_, _, Expr::Fap(g, ys)) = i
                && !ys.is_empty()
            {
                let s = &mut slots[*g as usize];
                assert!(s.arity.is_none_or(|a| a == ys.len()), "{} applied to {} and {:?} arguments", name_string(s.name.borrow()), ys.len(), s.arity);
                s.arity = Some(ys.len());
            }
        }
        if let Term::Case(_, _, _, alts) = &*b.term {
            for (_, _, b) in alts {
                arities(b, slots);
            }
        }
    }
    for (_, code, _, _) in &codes {
        arities(&code.body, &mut slots.slots);
        for j in &code.jps {
            arities(&j.body, &mut slots.slots);
        }
    }
    let nslots = slots.slots.len();
    // Calls of the module's own functions that the runtime runs from their IR are direct, so that LLVM can inline
    // them: a function gets native code only from its module's image, so a caller's code is installed only with its
    // callee's. A name the module declares twice stays a call through the table.
    let in_image = |d: Ref<'_, IrDecl>| matches!(source, Source::Declarations) || d.addr().checked_sub(image.0).is_some_and(|o| o < image.1);
    let mut declared: FxHashMap<String, usize> = FxHashMap::default();
    for (head, _, _, decl) in &codes {
        if in_image(decls[*decl]) {
            *declared.entry(name_string(head.name())).or_default() += 1;
        }
    }
    let mut direct: FxHashMap<u32, (String, usize)> = codes.iter()
        .filter(|(_, _, _, decl)| in_image(decls[*decl]))
        .filter_map(|(head, _, me, _)| {
            let n = name_string(head.name());
            (declared[&n] == 1 && !layout.indirect.contains(&n)).then(|| (*me, (direct_symbol(&n, layout), head.params.len())))
        })
        .collect();
    // Full applications of the library's other modules' functions are direct calls of their symbols too.
    let mut externs = Vec::new();
    for (k, s) in slots.slots.iter().enumerate() {
        let k = k as u32;
        if direct.contains_key(&k) { continue; }
        let n = name_string(s.name.borrow());
        if let Some(&arity) = layout.exported.get(&n) && s.arity == Some(arity) {
            let sym = direct_symbol(&n, layout);
            externs.push((sym.clone(), arity));
            direct.insert(k, (sym, arity));
        }
    }
    let mut lits = Lits { items: Vec::new(), by_text: FxHashMap::default() };
    let mut prims = Vec::new();
    let mut shims = std::collections::BTreeSet::new();
    let mut out = String::new();
    let (free_call, free_small_def) = if CHECKED || lean_rt::native::HEAP_CHECK {
        (
            format!("%fp = getelementptr i8, ptr %ctx, i64 {FREE}\n  %f = load ptr, ptr %fp\n  call void %f(i64 %o)"),
            String::new(),
        )
    } else {
        (
            "call preserve_mostcc void @lean_free_small(ptr %ctx, i64 %o)".to_string(),
            format!(r#"
define internal i1 @lean_dec_child(i64 %c) alwaysinline nounwind {{
  %s = and i64 %c, 1
  %is_sc = icmp ne i64 %s, 0
  br i1 %is_sc, label %keep, label %obj
obj:
  %p = inttoptr i64 %c to ptr
  %rc = load atomic i32, ptr %p monotonic, align 4
  %many = icmp sgt i32 %rc, 1
  br i1 %many, label %drop, label %last
drop:
  %rc1 = sub i32 %rc, 1
  store i32 %rc1, ptr %p
  ret i1 false
last:
  %one = icmp eq i32 %rc, 1
  br i1 %one, label %dead, label %shared
shared:
  %mt = icmp slt i32 %rc, 0
  br i1 %mt, label %atomic, label %keep, !prof !0
atomic:
  %old = atomicrmw add ptr %p, i32 1 acq_rel
  %d = icmp eq i32 %old, -1
  br i1 %d, label %dead_mt, label %keep, !prof !0
dead_mt:
  store i32 1, ptr %p
  ret i1 true
dead:
  ret i1 true
keep:
  ret i1 false
}}

define linkonce_odr hidden preserve_mostcc void @lean_free_small(ptr %ctx, i64 %o) cold noinline nounwind {{
entry:
  %stk = alloca [16 x i64], align 8
  %heads_p = getelementptr i8, ptr %ctx, i64 {HEADS}
  %heads = load ptr, ptr %heads_p, !invariant.load !3
  br label %loop
loop:
  %cur = phi i64 [ %o, %entry ], [ %f10, %go1 ], [ %f21, %go2 ], [ %f20, %go3 ], [ %first_dead_end, %go_many ], [ %pop_v, %pop_next ]
  %slen = phi i32 [ 0, %entry ], [ %slen, %go1 ], [ %slen_go2, %go2 ], [ %slen, %go3 ], [ %slen_many_end, %go_many ], [ %slen_dec, %pop_next ]
  %p = inttoptr i64 %cur to ptr
  %tag_p = getelementptr i8, ptr %p, i64 {TAG}
  %tag = load i8, ptr %tag_p
  %is_ctor = icmp ule i8 %tag, {MAX_CTOR_TAG}
  br i1 %is_ctor, label %ctor, label %non_ctor, !prof !2
non_ctor:
  switch i8 %tag, label %slow [ i8 {CLOSURE}, label %clos i8 {ARRAY}, label %arr i8 {STRING}, label %str i8 {EXTERNAL}, label %ext ]
ext:
  %eoth_p = getelementptr i8, ptr %p, i64 {OTHER}
  %eoth = load i8, ptr %eoth_p
  %is_ef = icmp eq i8 %eoth, {EXTERNAL_FIELDS}
  br i1 %is_ef, label %ext_sz, label %slow, !prof !2
ext_sz:
  %esz_p = getelementptr i8, ptr %p, i64 {CS_SZ}
  %esz16 = load i16, ptr %esz_p
  %esz = zext i16 %esz16 to i64
  %esz_lo = icmp ne i64 %esz, 0
  %esz_hi = icmp ule i64 %esz, {SMALL_BYTES}
  %esz_ok = and i1 %esz_lo, %esz_hi
  br i1 %esz_ok, label %ext_push, label %slow, !prof !2
ext_push:
  %esz7 = add i64 %esz, 7
  %ecls = lshr i64 %esz7, 3
  %eslot = getelementptr ptr, ptr %heads, i64 %ecls
  %eh = load ptr, ptr %eslot
  store ptr %eh, ptr %p
  store ptr %p, ptr %eslot
  br label %pop
str:
  %scap_p = getelementptr i8, ptr %p, i64 16
  %scap = load i64, ptr %scap_p
  %ssz = add i64 %scap, 32
  %sok = icmp ule i64 %ssz, {SMALL_BYTES}
  br i1 %sok, label %str_push, label %slow, !prof !2
str_push:
  %ssz7 = add i64 %ssz, 7
  %scls = lshr i64 %ssz7, 3
  %sslot = getelementptr ptr, ptr %heads, i64 %scls
  %sh = load ptr, ptr %sslot
  store ptr %sh, ptr %p
  store ptr %p, ptr %sslot
  br label %pop
clos:
  %cfix_p = getelementptr i8, ptr %p, i64 18
  %cfix16 = load i16, ptr %cfix_p
  %cfix = zext i16 %cfix16 to i64
  %cfix8 = shl i64 %cfix, 3
  %csz = add i64 %cfix8, 24
  %cok = icmp ule i64 %csz, {SMALL_BYTES}
  br i1 %cok, label %clos_ok, label %slow, !prof !2
clos_ok:
  %ccls = lshr i64 %csz, 3
  %cslot = getelementptr ptr, ptr %heads, i64 %ccls
  %c_empty = icmp eq i64 %cfix, 0
  br i1 %c_empty, label %clos_zero, label %many_enter_clos
clos_zero:
  %ch0 = load ptr, ptr %cslot
  store ptr %ch0, ptr %p
  store ptr %p, ptr %cslot
  br label %pop
many_enter_clos:
  br label %many_loop
arr:
  %acap_p = getelementptr i8, ptr %p, i64 16
  %acap = load i64, ptr %acap_p
  %aok = icmp ule i64 %acap, 61
  br i1 %aok, label %arr_ok, label %slow, !prof !2
arr_ok:
  %acap8 = shl i64 %acap, 3
  %asz = add i64 %acap8, 24
  %acls = lshr i64 %asz, 3
  %aslot = getelementptr ptr, ptr %heads, i64 %acls
  %alen_p = getelementptr i8, ptr %p, i64 8
  %alen = load i64, ptr %alen_p
  %a_empty = icmp eq i64 %alen, 0
  br i1 %a_empty, label %arr_zero, label %many_enter_arr
arr_zero:
  %ah0 = load ptr, ptr %aslot
  store ptr %ah0, ptr %p
  store ptr %p, ptr %aslot
  br label %pop
many_enter_arr:
  br label %many_loop
ctor:
  %sz_p = getelementptr i8, ptr %p, i64 {CS_SZ}
  %sz16 = load i16, ptr %sz_p
  %sz = zext i16 %sz16 to i64
  %sz_lo = icmp ne i64 %sz, 0
  %sz_hi = icmp ule i64 %sz, {SMALL_BYTES}
  %sz_ok = and i1 %sz_lo, %sz_hi
  br i1 %sz_ok, label %small, label %slow, !prof !2
small:
  %n_p = getelementptr i8, ptr %p, i64 {OTHER}
  %n8 = load i8, ptr %n_p
  %sz7 = add i64 %sz, 7
  %cls = lshr i64 %sz7, 3
  %slot = getelementptr ptr, ptr %heads, i64 %cls
  switch i8 %n8, label %many [ i8 0, label %n0 i8 1, label %n1 i8 2, label %n2 ]
n0:
  %h0 = load ptr, ptr %slot
  store ptr %h0, ptr %p
  store ptr %p, ptr %slot
  br label %pop
n1:
  %f10_p = getelementptr i8, ptr %p, i64 8
  %f10 = load i64, ptr %f10_p
  %h1 = load ptr, ptr %slot
  store ptr %h1, ptr %p
  store ptr %p, ptr %slot
  %d10 = call i1 @lean_dec_child(i64 %f10)
  br i1 %d10, label %go1, label %pop
go1:
  br label %loop
n2:
  %f20_p = getelementptr i8, ptr %p, i64 8
  %f20 = load i64, ptr %f20_p
  %f21_p = getelementptr i8, ptr %p, i64 16
  %f21 = load i64, ptr %f21_p
  %h2 = load ptr, ptr %slot
  store ptr %h2, ptr %p
  store ptr %p, ptr %slot
  %d20 = call i1 @lean_dec_child(i64 %f20)
  %d21 = call i1 @lean_dec_child(i64 %f21)
  br i1 %d20, label %d20_yes, label %d20_no
d20_no:
  br i1 %d21, label %go2, label %pop
go2:
  %slen_go2 = phi i32 [ %slen, %d20_no ], [ %slen_b, %both_push ], [ %slen, %both_slow ]
  br label %loop
d20_yes:
  br i1 %d21, label %both, label %go3
go3:
  br label %loop
both:
  %room_b = icmp ult i32 %slen, 16
  br i1 %room_b, label %both_push, label %both_slow, !prof !2
both_push:
  %bp = getelementptr [16 x i64], ptr %stk, i32 0, i32 %slen
  store i64 %f20, ptr %bp
  %slen_b = add nuw nsw i32 %slen, 1
  br label %go2
both_slow:
  call preserve_mostcc void @cold.free(ptr %ctx, i64 %f20)
  br label %go2
many:
  %n_ext = zext i8 %n8 to i64
  br label %many_loop
many_loop:
  %m_base = phi i64 [ 8, %many ], [ 24, %many_enter_clos ], [ 24, %many_enter_arr ], [ %m_base, %many_step ]
  %m_cnt = phi i64 [ %n_ext, %many ], [ %cfix, %many_enter_clos ], [ %alen, %many_enter_arr ], [ %m_cnt, %many_step ]
  %m_slot = phi ptr [ %slot, %many ], [ %cslot, %many_enter_clos ], [ %aslot, %many_enter_arr ], [ %m_slot, %many_step ]
  %idx = phi i64 [ 0, %many ], [ 0, %many_enter_clos ], [ 0, %many_enter_arr ], [ %idx_next, %many_step ]
  %first_dead = phi i64 [ 0, %many ], [ 0, %many_enter_clos ], [ 0, %many_enter_arr ], [ %first_dead_next, %many_step ]
  %m_slen = phi i32 [ %slen, %many ], [ %slen, %many_enter_clos ], [ %slen, %many_enter_arr ], [ %m_slen_next, %many_step ]
  %off = shl i64 %idx, 3
  %offb = add i64 %off, %m_base
  %fp_i = getelementptr i8, ptr %p, i64 %offb
  %fi = load i64, ptr %fp_i
  %di = call i1 @lean_dec_child(i64 %fi)
  br i1 %di, label %many_dead, label %many_step
many_dead:
  %has_first = icmp ne i64 %first_dead, 0
  br i1 %has_first, label %many_extra, label %many_step
many_extra:
  %room_m = icmp ult i32 %m_slen, 16
  br i1 %room_m, label %many_push, label %many_slow, !prof !2
many_push:
  %mp = getelementptr [16 x i64], ptr %stk, i32 0, i32 %m_slen
  store i64 %fi, ptr %mp
  %m_slen_p = add nuw nsw i32 %m_slen, 1
  br label %many_step
many_slow:
  call preserve_mostcc void @cold.free(ptr %ctx, i64 %fi)
  br label %many_step
many_step:
  %first_dead_next = phi i64 [ %first_dead, %many_loop ], [ %fi, %many_dead ], [ %first_dead, %many_push ], [ %first_dead, %many_slow ]
  %m_slen_next = phi i32 [ %m_slen, %many_loop ], [ %m_slen, %many_dead ], [ %m_slen_p, %many_push ], [ %m_slen, %many_slow ]
  %idx_next = add i64 %idx, 1
  %more = icmp ult i64 %idx_next, %m_cnt
  br i1 %more, label %many_loop, label %many_done
many_done:
  %first_dead_end = add i64 %first_dead_next, 0
  %slen_many_end = add i32 %m_slen_next, 0
  %hm = load ptr, ptr %m_slot
  store ptr %hm, ptr %p
  store ptr %p, ptr %m_slot
  %any_dead = icmp ne i64 %first_dead_end, 0
  br i1 %any_dead, label %go_many, label %pop
go_many:
  br label %loop
slow:
  call preserve_mostcc void @cold.free(ptr %ctx, i64 %cur)
  br label %pop
pop:
  %slen_cur = phi i32 [ %slen, %ext_push ], [ %slen, %str_push ], [ %slen, %clos_zero ], [ %slen, %arr_zero ], [ %slen, %n0 ], [ %slen, %n1 ], [ %slen, %d20_no ], [ %slen_many_end, %many_done ], [ %slen, %slow ]
  %has_stk = icmp ne i32 %slen_cur, 0
  br i1 %has_stk, label %pop_next, label %done, !prof !0
pop_next:
  %slen_dec = sub nuw nsw i32 %slen_cur, 1
  %pop_p = getelementptr [16 x i64], ptr %stk, i32 0, i32 %slen_dec
  %pop_v = load i64, ptr %pop_p
  br label %loop
done:
  ret void
}}
"#, TAG = layout::TAG, CS_SZ = layout::CS_SZ, OTHER = layout::OTHER)
        )
    };
    out.push_str(&PRELUDE.replace("TARGET_TRIPLE", lean_rt::TARGET_TRIPLE).replace("FREE_CALL", &free_call).replace("FREE_SMALL_DEF", &free_small_def));
    out.push_str("@modidx = internal global i64 0, align 8\n\n");
    for (sym, arity) in &externs {
        let _ = writeln!(out, "declare hidden tailcc i64 {sym}(ptr{}{})", ", i64".repeat(*arity), if tail_padded(1 + *arity) { ", i64" } else { "" });
    }
    // The module's table: allocated lazily on first use in each runtime thread (`@modidx == 0` hits null slot 0).
    // Kept out-of-line with `preserve_mostcc` so callers emit a single 5-byte call in `entry:` with no extra blocks.
    let _ = writeln!(out, "define internal preserve_mostcc ptr @lean_table(ptr %ctx) noinline nounwind {{\n  %tabs.p = getelementptr i8, ptr %ctx, i64 {TABLES}\n  %tabs = load ptr, ptr %tabs.p, !invariant.load !3\n  %mi = load atomic i64, ptr @modidx monotonic, align 8\n  %tab.p = getelementptr ptr, ptr %tabs, i64 %mi\n  %tab = load ptr, ptr %tab.p\n  %ready = icmp ne ptr %tab, null\n  br i1 %ready, label %ok, label %init, !prof !2\ninit:\n  %tab2 = call preserve_mostcc ptr @cold.init_table(ptr %ctx, ptr @{symbol})\n  ret ptr %tab2\nok:\n  ret ptr %tab\n}}\n");
    // The runtime's functions native code calls only off its fast paths, through deduplicated thunks that keep every
    // register but the result: the fast path around such a call keeps its values in registers it need not save.
    for (name, off, ret, params) in COLD {
        if name == "ext_proj" {
            let _ = write!(out, r#"define linkonce_odr hidden preserve_mostcc i64 @cold.ext_proj(ptr %ctx, i64 %p0, i64 %p1) cold noinline nounwind {{
entry:
  %ok_i = icmp ult i64 %p1, {EXTERNAL_FIELD_COUNT}
  br i1 %ok_i, label %chk_oth, label %ask, !prof !2
chk_oth:
  %p = inttoptr i64 %p0 to ptr
  %oth_p = getelementptr i8, ptr %p, i64 {OTHER}
  %oth = load i8, ptr %oth_p
  %is_ef = icmp eq i8 %oth, {EXTERNAL_FIELDS}
  br i1 %is_ef, label %chk_f, label %ask, !prof !2
chk_f:
  %off = shl i64 %p1, 3
  %off2 = add i64 %off, {EXT_FIELDS}
  %fp = getelementptr i8, ptr %p, i64 %off2
  %w = load i64, ptr %fp
  %known = icmp ne i64 %w, 0
  br i1 %known, label %got, label %ask, !prof !2
got:
  ret i64 %w
ask:
  %fnp = getelementptr i8, ptr %ctx, i64 {off}
  %f = load ptr, ptr %fnp
  %r = call i64 %f(ptr %ctx, i64 %p0, i64 %p1)
  ret i64 %r
}}

"#, OTHER = layout::OTHER, EXT_FIELDS = layout::EXTERNAL_FIELDS);
            continue;
        }
        if name == "ext_tag" {
            let _ = write!(out, r#"define linkonce_odr hidden preserve_mostcc i64 @cold.ext_tag(ptr %ctx, i64 %p0) cold noinline nounwind {{
entry:
  %p = inttoptr i64 %p0 to ptr
  %oth_p = getelementptr i8, ptr %p, i64 {OTHER}
  %oth = load i8, ptr %oth_p
  %is_ef = icmp eq i8 %oth, {EXTERNAL_FIELDS}
  br i1 %is_ef, label %chk_t, label %ask, !prof !2
chk_t:
  %tp = getelementptr i8, ptr %p, i64 {EXT_TAG}
  %w = load i64, ptr %tp
  %known = icmp ne i64 %w, 0
  br i1 %known, label %got, label %ask, !prof !2
got:
  %tc = sub i64 %w, 1
  ret i64 %tc
ask:
  %fnp = getelementptr i8, ptr %ctx, i64 {off}
  %f = load ptr, ptr %fnp
  %r = call i64 %f(ptr %ctx, i64 %p0)
  ret i64 %r
}}

"#, OTHER = layout::OTHER, EXT_TAG = layout::EXTERNAL_TAG);
            continue;
        }
        let ps: Vec<String> = params.iter().enumerate().map(|(i, t)| format!("{t} %p{i}")).collect();
        // `alloc_ctor`, `free_cell`, and `free` take no context.
        let mut args = ps.clone();
        if name != "alloc_ctor" && name != "free_cell" && name != "free" { args.insert(0, "ptr %ctx".into()); }
        let (bind, value) = if ret == "void" { ("", String::new()) } else { ("%r = ", " %r".to_string()) };
        let _ = writeln!(out, "define linkonce_odr hidden preserve_mostcc {ret} @cold.{name}(ptr %ctx{}{}) cold noinline nounwind {{\n  %fp = getelementptr i8, ptr %ctx, i64 {off}\n  %f = load ptr, ptr %fp\n  {bind}call {ret} %f({})\n  ret {ret}{value}\n}}\n",
            if ps.is_empty() { "" } else { ", " }, ps.join(", "), args.join(", "));
    }
    if matches!(source, Source::Image(..)) {
        // Keep `@funs` sorted by image offset so the runtime binary-searches declarations lazily.
        codes.sort_by_key(|(_, _, _, decl)| decls[*decl].addr().checked_sub(image.0).unwrap_or(usize::MAX));
    }
    let mut funs = Vec::new();
    let mut seen = FxHashSet::default();
    for (head, code, me, decl) in &codes {
        // Native code is installed for functions of the module's image only, or by name for a module compiled from its
        // declarations.
        let off = match source {
            Source::Image(..) => match decls[*decl].addr().checked_sub(image.0).filter(|&o| o < image.1) { Some(o) => o, None => continue },
            Source::Declarations => 0,
        };
        let fi = funs.len();
        let fname = name_string(head.name());
        let always_plain = collect_plain(code);
        let mut f = Fun { out: String::from("start:\n"), tmp: 0, label: 0, code, fi, direct: &direct, me: *me, name: fname.clone(), nparams: head.params.len(), nslots, slots: &slots.slots, lits: &mut lits, prims: &mut prims, shims: &mut shims, wide_tail: false, buf: 0, image, always_plain, plain: Vec::new(), null: false, used_table: false };
        f.block(&code.body);
        for (j, jp) in code.jps.iter().enumerate() {
            f.begin(&format!("jp{j}"));
            f.block(&jp.body);
        }
        if f.null {
            // A null object result without a trap raised is no Lean value (an emptied `ST.Ref`'s content).
            f.begin("nullres");
            let p = f.t();
            f.line(&format!("{p} = load i64, ptr %ctx"));
            let raised = f.t();
            f.line(&format!("{raised} = icmp ne i64 {p}, 0"));
            let none = f.l();
            f.line(&format!("br i1 {raised}, label %trap, label %{none}"));
            f.begin(&none);
            // One message for the library: the block runs only for a value Lean code cannot make.
            f.trap("a null object result in native code");
        }
        let body = std::mem::take(&mut f.out);
        let buf = f.buf;
        let nparams = f.nparams;
        let noinline = if f.wide_tail { "noinline " } else { "" };
        let mut params: Vec<String> = (0..nparams).map(|i| format!("i64 %a{i}")).collect();
        if tail_padded(1 + nparams) { params.push("i64 %pad".into()); }
        // A module's IR can hold two declarations of one name (the last one compiled wins in Lean's map): each gets
        // a symbol of its own, and the runtime installs the one it runs (by the declaration's address).
        let sym_name = if seen.insert(fname.clone()) { fname.clone() } else { format!("{fname}#{fi}") };
        // A function the library's other modules call directly is visible to them.
        let exported = sym_name == fname && layout.exported.contains_key(&fname);
        let sym = if exported { direct_symbol(&fname, layout) } else { symbol_of(&sym_name, "") };
        // A function only its module calls has no symbol, but in a profiling library, whose symbols name it for perf.
        let linkage = if exported { "hidden" } else if layout.profile { "internal" } else { "private" };
        let _ = writeln!(out, "define {linkage} tailcc i64 {sym}(ptr %ctx{}{}) {noinline}nounwind {{\nentry:", if params.is_empty() { "" } else { ", " }, params.join(", "));
        if layout.profile {
            let _ = writeln!(out, "  %hit = getelementptr i8, ptr @hits, i64 {fi}\n  store i8 1, ptr %hit");
        }
        for v in 0..code.nvars {
            let _ = writeln!(out, "  %v{v} = alloca i64");
        }
        if buf > 0 {
            let _ = writeln!(out, "  %buf = alloca [{buf} x i64]");
        }
        for (i, p) in code.params.iter().enumerate() {
            let _ = writeln!(out, "  store i64 %a{i}, ptr %v{p}");
        }
        if CHECKED {
            // The arguments that are objects are live, as the interpreter checks a call's.
            for (i, prm) in head.params.iter().enumerate() {
                if matches!(prm.ty, Ty::Object | Ty::TObject | Ty::Tagged) {
                    let _ = writeln!(out, "  %live.p{i} = getelementptr i8, ptr %ctx, i64 {LIVE}\n  %live.f{i} = load ptr, ptr %live.p{i}\n  call void %live.f{i}(i64 %a{i})");
                }
            }
        }
        if f.used_table {
            let _ = writeln!(out, "  %mod.tab = call preserve_mostcc ptr @lean_table(ptr %ctx)");
        }
        let _ = writeln!(out, "  br label %start");
        out.push_str(&body);
        out.push_str("trap:\n  ret i64 0\n}\n");
        for (g, bytes) in MSGS.with(|m| std::mem::take(&mut *m.borrow_mut())) {
            let _ = writeln!(out, "{g} = private unnamed_addr constant [{} x i8] c\"{}\"", bytes.len(), bytes_lit(&bytes));
        }
        funs.push((sym_name, sym, off, head.params.len(), head.name().to_owned()));
    }
    for &w in &shims {
        out.push_str(&tail_shim_def(w));
    }
    // The interpreter's entries, one for each arity: the context, the function's code and a pointer to the arguments.
    let arities: std::collections::BTreeSet<usize> = funs.iter().map(|f| f.3).collect();
    for n in arities {
        let loads: Vec<String> = (0..n).map(|i| format!("  %p{i} = getelementptr i64, ptr %args, i64 {i}\n  %a{i} = load i64, ptr %p{i}")).collect();
        let mut args: String = (0..n).map(|i| format!(", i64 %a{i}")).collect();
        if tail_padded(1 + n) { args.push_str(", i64 0"); }
        let _ = writeln!(out, "define private i64 @entry.{n}(ptr %ctx, ptr %f, ptr %args) nounwind {{\n{}\n  %r = call tailcc i64 %f(ptr %ctx{args})\n  ret i64 %r\n}}\n", loads.join("\n"));
    }
    // Stubs: a slot's callee through the runtime. Each slot's stub passes its slot and callee name to the module's
    // stub of its arity.
    let mut arities = std::collections::BTreeSet::new();
    for (k, s) in slots.slots.iter().enumerate() {
        let Some(n) = s.arity else { continue };
        arities.insert(n);
        let params: String = (0..n).map(|i| format!(", i64 %a{i}")).collect();
        let own_pad = if tail_padded(1 + n) { ", i64 %pad" } else { "" };
        let stub_pad = if tail_padded(3 + n) { ", i64 0" } else { "" };
        let _ = writeln!(out, "define private tailcc i64 {}(ptr %ctx{params}{own_pad}) nounwind {{\n  %r = tail call tailcc i64 @stub.{n}(ptr %ctx{params}, i64 {}, ptr @slot.name.{k}{stub_pad})\n  ret i64 %r\n}}\n",
            symbol_of(&name_string(s.name.borrow()), "#stub"), SLOT_WORDS * k);
    }
    for n in arities {
        let params: String = (0..n).map(|i| format!(", i64 %a{i}")).collect();
        let pad = if tail_padded(3 + n) { ", i64 %pad" } else { "" };
        let _ = writeln!(out, "define private tailcc i64 @stub.{n}(ptr %ctx{params}, i64 %k, ptr %name{pad}) nounwind {{\n  %buf = alloca [{} x i64]", n.max(1));
        for i in 0..n {
            let _ = writeln!(out, "  %p{i} = getelementptr i64, ptr %buf, i64 {i}\n  store i64 %a{i}, ptr %p{i}");
        }
        let _ = writeln!(out, "  %tab = call preserve_mostcc ptr @lean_table(ptr %ctx)\n  %slot = getelementptr i64, ptr %tab, i64 %k\n  %ran.p = getelementptr i64, ptr %slot, i64 3\n  %ran = load i64, ptr %ran.p\n  %first = icmp eq i64 %ran, 0\n  br i1 %first, label %mark, label %known\nmark:\n  store i64 1, ptr %ran.p\n  %rp = getelementptr i8, ptr %ctx, i64 {FIRST}\n  %rf = load ptr, ptr %rp\n  %fid0 = call i64 %rf(ptr %ctx, ptr %slot, ptr %name)\n  br label %call\nknown:\n  %fid.p = getelementptr i64, ptr %slot, i64 1\n  %fid.w = load i64, ptr %fid.p\n  %fid.m = and i64 %fid.w, 4294967295\n  %fid1 = sub i64 %fid.m, 1\n  br label %call\ncall:\n  %fid = phi i64 [ %fid0, %mark ], [ %fid1, %known ]\n  %fp = getelementptr i8, ptr %ctx, i64 {CALL}\n  %f = load ptr, ptr %fp\n  %r = call i64 %f(ptr %ctx, i64 %fid, ptr %buf, i64 {n})\n  ret i64 %r\n}}\n");
    }
    // The descriptor.
    // The descriptor's data is grouped by when the runtime reads it so each group fills its own pages across
    // the library's modules: module identity at load (`lean_load`), function tables on first lookup (`lean_funs`),
    // and slots/literals when a module's code first runs (`lean_lazy`). Inline-primitive rules are deduplicated
    // across the library in `emit_index` (`lean_load`). Every reference is a self-relative offset so loading
    // performs zero dynamic relocations.
    let cstr = |out: &mut String, id: &str, bytes: &[u8], section: &str| {
        let _ = writeln!(out, "@{id} = private unnamed_addr constant [{} x i8] c\"{}\", section \"{section}\", align 1", bytes.len(), bytes_lit(bytes));
    };
    cstr(&mut out, "mod.name", &encode_name(name), "lean_load");
    cstr(&mut out, "mod.hash", image_hash, "lean_load");
    for (k, s) in slots.slots.iter().enumerate() {
        // A name in the module's image is read there.
        let at = s.name.borrow().addr().wrapping_sub(image.0);
        let bytes = if at < image.1 { encode_image_slot_name(at as u64) } else { encode_slot_name_of(s.name.borrow()) };
        cstr(&mut out, &format!("slot.name.{k}"), &bytes, "lean_lazy");
    }
    for (j, (kind, s)) in lits.items.iter().enumerate() {
        if *kind != 2 { cstr(&mut out, &format!("lit.{j}"), s.as_bytes(), "lean_lazy"); }
    }
    // Arrays of self-relative offsets (`lean_rt::native::rel`): the offset of a field is its target's address minus its own.
    let rel = |target: &str, at: String| format!("i64 sub (i64 ptrtoint (ptr {target} to i64), i64 ptrtoint (ptr {at} to i64))");
    let nf = funs.len();
    if matches!(source, Source::Declarations) {
        for (i, f) in funs.iter().enumerate() {
            cstr(&mut out, &format!("fun.name.{i}"), &encode_name(f.4.borrow()), "lean_funs");
        }
    }
    let rel32 = |target: &str, at: String| format!("i32 trunc (i64 sub (i64 ptrtoint (ptr {target} to i64), i64 ptrtoint (ptr {at} to i64)) to i32)");
    let fty = "{ i32, i32, i32, i32, i32 }";
    if nf > 0 {
        let fun_entries: Vec<String> = funs.iter().enumerate().map(|(i, (_, sym, decl, nparams, _))| {
            let at = |f: u32| format!("getelementptr ([{nf} x {fty}], ptr @funs, i64 0, i64 {i}, i32 {f})");
            let fname = match source { Source::Image(..) => "i32 0".to_string(), Source::Declarations => rel32(&format!("@fun.name.{i}"), at(4)) };
            let decl = u32::try_from(*decl).expect("a declaration within 4 GiB of its image's start");
            format!("{fty} {{ i32 {decl}, i32 {nparams}, {}, {}, {fname} }}", rel32(sym, at(2)), rel32(&format!("@entry.{nparams}"), at(3)))
        }).collect();
        let _ = writeln!(out, "@funs = private constant [{nf} x {fty}] [{}], section \"lean_funs\"", fun_entries.join(", "));
    }
    if nslots > 0 {
        let stubs: Vec<String> = slots.slots.iter().enumerate().map(|(k, s)| if s.arity.is_some() {
            rel(&symbol_of(&name_string(s.name.borrow()), "#stub"), format!("getelementptr ([{nslots} x i64], ptr @slot.stubs, i64 0, i64 {k})"))
        } else { "i64 0".into() }).collect();
        let _ = writeln!(out, "@slot.stubs = private constant [{nslots} x i64] [{}], section \"lean_lazy\"", stubs.join(", "));
    }
    let nl = lits.items.len();
    let lty = "{ i64, i64, i64 }";
    if nl > 0 {
        let lit_entries: Vec<String> = lits.items.iter().enumerate().map(|(j, (kind, s))| {
            let len = if *kind == 2 { s.clone() } else { s.len().to_string() };
            let bytes = if *kind == 2 { "i64 0".to_string() } else { rel(&format!("@lit.{j}"), format!("getelementptr ([{nl} x {lty}], ptr @lits, i64 0, i64 {j}, i32 1)")) };
            format!("{lty} {{ i64 {kind}, {bytes}, i64 {len} }}")
        }).collect();
        let _ = writeln!(out, "@lits = private constant [{nl} x {lty}] [{}], section \"lean_lazy\"", lit_entries.join(", "));
    }
    if layout.profile && nf > 0 {
        let _ = writeln!(out, "@hits = internal global [{nf} x i8] zeroinitializer");
    }
    let dty = "{ i64, i64, i64, i64, i64, i64, i64, i64, i64, i64 }";
    let at_desc = |f: u32| format!("getelementptr ({dty}, ptr @{symbol}, i32 0, i32 {f})");
    let f_index = rel("@modidx", at_desc(0));
    let f_name = rel("@mod.name", at_desc(1));
    let f_hash = rel("@mod.hash", at_desc(2));
    let f_funs = if nf > 0 { rel("@funs", at_desc(4)) } else { "i64 0".into() };
    let f_stubs = if nslots > 0 { rel("@slot.stubs", at_desc(6)) } else { "i64 0".into() };
    let f_lits = if nl > 0 { rel("@lits", at_desc(8)) } else { "i64 0".into() };
    let f_hits = if layout.profile && nf > 0 { rel("@hits", at_desc(9)) } else { "i64 0".into() };
    let _ = writeln!(
        out,
        "@{symbol} = hidden constant {dty} {{ {f_index}, {f_name}, {f_hash}, i64 {nf}, {f_funs}, i64 {nslots}, {f_stubs}, i64 {nl}, {f_lits}, {f_hits} }}, section \"lean_load\""
    );
    EmittedModule { ll: out, prims }
}

/// The LLVM IR of a library's index of the module descriptors `symbols` and deduplicated inline-primitive rules `prims`.
pub fn emit_index(symbols: &[String], prims: &[(String, String)]) -> String {
    let mut out = format!("target triple = \"{}\"\n", lean_rt::TARGET_TRIPLE);
    for s in symbols {
        let _ = writeln!(out, "@{s} = external hidden constant i8");
    }
    let cstr = |out: &mut String, id: &str, bytes: &[u8]| {
        let _ = writeln!(out, "@{id} = private unnamed_addr constant [{} x i8] c\"{}\", section \"lean_load\", align 1", bytes.len(), bytes_lit(bytes));
    };
    let n = symbols.len();
    let rel = |target: &str, at: String| format!("i64 sub (i64 ptrtoint (ptr {target} to i64), i64 ptrtoint (ptr {at} to i64))");
    let ity = "{ i64, i64, i64, i64, i64 }";
    let mods_rel = if n > 0 {
        let entries: Vec<String> = symbols.iter().enumerate().map(|(i, s)| {
            rel(&format!("@{s}"), format!("getelementptr ([{n} x i64], ptr @modules, i64 0, i64 {i})"))
        }).collect();
        let _ = writeln!(out, "@modules = private constant [{n} x i64] [{}], section \"lean_load\"", entries.join(", "));
        rel("@modules", format!("getelementptr ({ity}, ptr @{}, i32 0, i32 2)", lean_rt::native::INDEX_SYMBOL))
    } else {
        "i64 0".into()
    };
    let np = prims.len();
    let pty = "{ i64, i64 }";
    let prims_rel = if np > 0 {
        for (i, (p, rule)) in prims.iter().enumerate() {
            cstr(&mut out, &format!("prim.{i}"), &encode_name(Obj::<lean_rt::views::Name>::of_str(p).borrow()));
            cstr(&mut out, &format!("prim.rule.{i}"), format!("{rule}\0").as_bytes());
        }
        let prim_entries: Vec<String> = (0..np).map(|i| {
            let at = |f: u32| format!("getelementptr ([{np} x {pty}], ptr @prims, i64 0, i64 {i}, i32 {f})");
            format!("{pty} {{ {}, {} }}", rel(&format!("@prim.{i}"), at(0)), rel(&format!("@prim.rule.{i}"), at(1)))
        }).collect();
        let _ = writeln!(out, "@prims = private constant [{np} x {pty}] [{}], section \"lean_load\"", prim_entries.join(", "));
        rel("@prims", format!("getelementptr ({ity}, ptr @{}, i32 0, i32 4)", lean_rt::native::INDEX_SYMBOL))
    } else {
        "i64 0".into()
    };
    let _ = writeln!(
        out,
        "@{} = constant {ity} {{ i64 {}, i64 {n}, {mods_rel}, i64 {np}, {prims_rel} }}, section \"lean_load\"",
        lean_rt::native::INDEX_SYMBOL,
        lean_rt::native::VERSION
    );
    out
}

/// The C definitions of `@[export]` declarations, each `(declaration, symbol)` of `exports` with its IR signature among
/// `decls`: a function of the symbol's name and the C type of each of its parameters (scalars as their fixed-width
/// integers or floating-point types, all else `lean_object *`), as stock's `EmitC` defines it, that calls the declaration
/// with them on the runtime whose call into C runs (`lean_rt::capi::leap_call_export`).
pub fn emit_exports(decls: &[Ref<'_, IrDecl>], exports: &[(Ref<'_, lean_rt::views::Name>, String)]) -> Result<String, String> {
    let heads: NameMap<DeclHead> = decls.iter().map(|&d| {
        let h = decode_head(d);
        (NameKey::of(h.name()), h)
    }).collect();
    let c_ty = |t: Ty| match t {
        Ty::U8 => Ok("i8"), Ty::U16 => Ok("i16"), Ty::U32 => Ok("i32"), Ty::Float => Ok("double"), Ty::Float32 => Ok("float"),
        Ty::U64 | Ty::USize | Ty::Erased | Ty::Object | Ty::TObject | Ty::Tagged | Ty::Void => Ok("i64"),
        Ty::Struct | Ty::Union => Err(format!("{t:?}")),
    };
    let mut out = String::from("declare i64 @leap_call_export(ptr, ptr, i32)\n");
    for (i, (decl, sym)) in exports.iter().enumerate() {
        let what = || format!("@[export {sym}] {}", lean_rt::name::to_string(*decl));
        let head = heads.get(&NameRef(*decl)).ok_or_else(|| format!("{} has no IR declaration", what()))?;
        let ret = c_ty(head.ret).map_err(|t| format!("{} returns a {t}", what()))?;
        let params = head.params.iter().map(|p| c_ty(p.ty)).collect::<Result<Vec<_>, _>>().map_err(|t| format!("{} takes a {t}", what()))?;
        let name = encode_name(*decl);
        let _ = writeln!(out, "@export.{i} = private unnamed_addr constant [{} x i8] c\"{}\"", name.len(), bytes_lit(&name));
        let ps: Vec<String> = params.iter().enumerate().map(|(j, t)| format!("{t} %a{j}")).collect();
        let _ = writeln!(out, "define {ret} @\"{}\"({}) {{", bytes_lit(sym.as_bytes()), ps.join(", "));
        let n = params.len();
        let _ = writeln!(out, "  %args = alloca [{} x i64]", n.max(1));
        for (j, t) in params.iter().enumerate() {
            let word = match *t {
                "i64" => format!("%a{j}"),
                "double" => { let _ = writeln!(out, "  %w{j} = bitcast double %a{j} to i64"); format!("%w{j}") }
                "float" => {
                    let _ = writeln!(out, "  %b{j} = bitcast float %a{j} to i32\n  %w{j} = zext i32 %b{j} to i64");
                    format!("%w{j}")
                }
                int => { let _ = writeln!(out, "  %w{j} = zext {int} %a{j} to i64"); format!("%w{j}") }
            };
            let _ = writeln!(out, "  %p{j} = getelementptr [{} x i64], ptr %args, i64 0, i64 {j}\n  store i64 {word}, ptr %p{j}", n.max(1));
        }
        let _ = writeln!(out, "  %r = call i64 @leap_call_export(ptr @export.{i}, ptr %args, i32 {n})");
        match ret {
            "i64" => { let _ = writeln!(out, "  ret i64 %r"); }
            "double" => { let _ = writeln!(out, "  %f = bitcast i64 %r to double\n  ret double %f"); }
            "float" => { let _ = writeln!(out, "  %t = trunc i64 %r to i32\n  %f = bitcast i32 %t to float\n  ret float %f"); }
            int => { let _ = writeln!(out, "  %t = trunc i64 %r to {int}\n  ret {int} %t"); }
        }
        out.push_str("}\n");
    }
    Ok(out)
}
