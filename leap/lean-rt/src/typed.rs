//! Primitives with typed signatures. A primitive declared with [`prim!`](crate::prim) takes each parameter as a
//! borrowed value ([`Ref`]), an owned one ([`Obj`]) or a scalar, and gives its result likewise; its signature is
//! derived from those types, and registration checks it against the IR declaration the primitive implements, so a
//! primitive cannot release a borrowed argument, or keep an owned one without releasing it.
use crate::interp::{Host, Prim};
use crate::ir::{DeclHead, Ty};
use crate::obj::*;

/// How a primitive takes a parameter or gives its result.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Pass {
    Borrowed,
    Owned,
    /// A value of the IR's scalar type, unboxed.
    Scalar(Ty),
}

/// `ty`, the IR's two irrelevant types (`◾`, and `void` of the world token) as one: both are passed as a boxed zero.
fn irrelevant_as_erased(ty: Ty) -> Ty {
    if ty == Ty::Void { Ty::Erased } else { ty }
}

impl Pass {
    /// How declaration parameter `p` is passed.
    pub fn of(p: &crate::ir::Param) -> Pass {
        match (p.ty.is_obj(), p.borrow) {
            (true, true) => Pass::Borrowed,
            (true, false) => Pass::Owned,
            (false, _) => Pass::Scalar(irrelevant_as_erased(p.ty)),
        }
    }
}

/// How a primitive takes each parameter and gives its result.
#[derive(PartialEq, Eq, Debug)]
pub struct Sig {
    pub params: &'static [Pass],
    pub result: Pass,
}

impl Sig {
    /// Whether declaration `d` passes its parameters and result as the primitive takes and gives them: an object
    /// parameter borrowed (`@&`) or owned, every other one a scalar of the declared type. An object result is owned,
    /// or borrowed for the runtime's `_borrowed` accessors; a scalar result has the declared type.
    pub fn check(&self, d: &DeclHead) -> Result<(), String> {
        let ir: Vec<Pass> = d.params.iter().map(Pass::of).collect();
        let result = match self.result {
            Pass::Scalar(t) => t == irrelevant_as_erased(d.ret),
            Pass::Borrowed | Pass::Owned => d.ret.is_obj(),
        };
        if ir == self.params && result {
            return Ok(());
        }
        Err(format!("the primitive takes {:?} and gives {:?}, the declaration passes {ir:?} and returns {:?}", self.params, self.result, d.ret))
    }

    /// Check `self` directly against a [`DeclHead::pack`] signature slice without unpacking `DeclHead`
    /// or validating `IrFnBody`.
    pub(crate) fn check_packed(&self, sig: &[u8]) -> Result<(), String> {
        let ret = crate::ir::ty_of_code(sig[1]);
        let n = u16::from_le_bytes([sig[2], sig[3]]) as usize;
        let result = match self.result {
            Pass::Scalar(t) => t == irrelevant_as_erased(ret),
            Pass::Borrowed | Pass::Owned => ret.is_obj(),
        };
        let params_match = n == self.params.len() && (0..n).all(|i| {
            let off = 4 + i * 6;
            let ty = crate::ir::ty_of_code(sig[off + 4]);
            let borrow = sig[off + 5] != 0;
            let pass = match (ty.is_obj(), borrow) {
                (true, true) => Pass::Borrowed,
                (true, false) => Pass::Owned,
                (false, _) => Pass::Scalar(irrelevant_as_erased(ty)),
            };
            pass == self.params[i]
        });
        if params_match && result {
            return Ok(());
        }
        let ir: Vec<Pass> = (0..n).map(|i| {
            let off = 4 + i * 6;
            let ty = crate::ir::ty_of_code(sig[off + 4]);
            let borrow = sig[off + 5] != 0;
            match (ty.is_obj(), borrow) {
                (true, true) => Pass::Borrowed,
                (true, false) => Pass::Owned,
                (false, _) => Pass::Scalar(irrelevant_as_erased(ty)),
            }
        }).collect();
        Err(format!("the primitive takes {:?} and gives {:?}, the declaration passes {ir:?} and returns {ret:?}", self.params, self.result))
    }
}

/// A primitive's raw entry and its signature.
pub struct Typed<H: Host> {
    pub imp: Prim<H>,
    pub sig: &'static Sig,
}

impl<H: Host> Clone for Typed<H> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<H: Host> Copy for Typed<H> {}

/// A primitive's parameter type.
pub trait Param: Sized {
    const PASS: Pass;
    /// The argument word `x`, as the IR passes it.
    unsafe fn take(x: u64) -> Self;
}

impl<T> Param for Ref<'_, T> {
    const PASS: Pass = Pass::Borrowed;
    #[inline(always)]
    unsafe fn take(x: u64) -> Self {
        unsafe { Ref::from_word(x).cast() }
    }
}

impl<T> Param for Obj<T> {
    const PASS: Pass = Pass::Owned;
    #[inline(always)]
    unsafe fn take(x: u64) -> Self {
        unsafe { Obj::from_word(x).cast() }
    }
}

/// A parameter type of a plain primitive (`prim!` without a signature): decoding an argument checks that it is one, so
/// that no primitive reads an argument as what it is not, whatever the argument's Lean type. An erased object, a scalar,
/// or a runtime container whose kind the decoding checks and whose contents are erased or scalars; a typed view comes
/// from a generated signature.
pub trait Plain: Param {
    /// The argument word `w`, as the IR passes it: a trap when it is not one.
    fn decode(w: u64) -> crate::interp::R<Self>;
}

/// The object word `w` a call lends, as a `T` when `is` holds of it, else a trap naming `what`.
#[inline(always)]
pub(crate) fn lent_as<'a, T>(w: u64, is: impl FnOnce(Ref<'a>) -> bool, what: &'static str) -> crate::interp::R<Ref<'a, T>> {
    // SAFETY: the word of an object the call lends for its duration, used as a `T` only once `is` checked it is one.
    let o = unsafe { <Ref<'a, T> as Param>::take(w) };
    if is(o.erase_any()) { Ok(o) } else { not_a(what) }
}

/// The trap of a plain primitive's argument that is not `what`.
#[cold]
#[inline(never)]
fn not_a<T>(what: &'static str) -> crate::interp::R<T> {
    crate::interp::trap(format!("a primitive's argument is not {what}"))
}

/// The object word `w` a call gives, as a `T` when `is` holds of it, else a trap naming `what` (releasing it).
#[inline(always)]
pub(crate) fn given_as<T>(w: u64, is: impl FnOnce(Ref<'_>) -> bool, what: &'static str) -> crate::interp::R<Obj<T>> {
    // SAFETY: the word of an object the call gives, used as a `T` only once `is` checked it is one.
    let o = unsafe { <Obj<T> as Param>::take(w) };
    if is(o.borrow().erase_any()) { Ok(o) } else { not_a(what) }
}

impl<'a> Plain for Ref<'a> {
    #[inline(always)]
    fn decode(w: u64) -> crate::interp::R<Self> { lent_as(w, |_| true, "an object") }
}

impl Plain for Obj {
    #[inline(always)]
    fn decode(w: u64) -> crate::interp::R<Self> { given_as(w, |_| true, "an object") }
}

/// A scalar (non-object) primitive parameter type, safely decoded from any raw `u64` word.
pub trait ScalarParam: Sized {
    const SCALAR_PASS: Pass;
    fn from_word(x: u64) -> Self;
}

impl<S: ScalarParam> Param for S {
    const PASS: Pass = S::SCALAR_PASS;
    #[inline(always)]
    unsafe fn take(x: u64) -> Self {
        S::from_word(x)
    }
}

impl<S: ScalarParam> Plain for S {
    #[inline(always)]
    fn decode(w: u64) -> crate::interp::R<Self> {
        Ok(S::from_word(w))
    }
}

/// An erased parameter (a type or a proof), which the IR passes as a boxed zero.
#[derive(Clone, Copy)]
pub struct Erased;

impl ScalarParam for Erased {
    const SCALAR_PASS: Pass = Pass::Scalar(Ty::Erased);
    #[inline(always)]
    fn from_word(_: u64) -> Self {
        Erased
    }
}

macro_rules! scalar {
    ($($t:ty: $ir:ident),*) => {$(
        impl ScalarParam for $t {
            const SCALAR_PASS: Pass = Pass::Scalar(Ty::$ir);
            #[inline(always)]
            fn from_word(x: u64) -> Self {
                x as $t
            }
        }
        impl Give for $t {
            const PASS: Pass = Pass::Scalar(Ty::$ir);
            #[inline(always)]
            fn give(self) -> u64 {
                self as u64
            }
        }
    )*};
}
scalar!(u8: U8, u16: U16, u32: U32, u64: U64, usize: USize);

impl ScalarParam for f64 {
    const SCALAR_PASS: Pass = Pass::Scalar(Ty::Float);
    #[inline(always)]
    fn from_word(x: u64) -> Self {
        f64::from_bits(x)
    }
}

/// A primitive's result type.
/// A primitive's result, which [`Host::est_return`] sees when it is an `IO` result (`Returned::returned`): chosen by
/// method resolution on the result's type, as `prim!` calls it on a reference to it.
pub struct Returned<T>(pub std::cell::Cell<Option<T>>);

/// [`Returned`] of an `IO` result.
pub trait ReturnedEst<H: Host> {
    type Out;
    fn returned(&self, rt: &mut crate::interp::Rt<H>) -> crate::interp::R<Self::Out>;
}

impl<H: Host, T> ReturnedEst<H> for Returned<Obj<crate::view::IoResult<T>>> {
    type Out = Obj<crate::view::IoResult<T>>;
    #[inline(always)]
    fn returned(&self, rt: &mut crate::interp::Rt<H>) -> crate::interp::R<Self::Out> {
        H::est_return(rt, self.0.take().expect("a primitive's result"))
    }
}

/// [`Returned`] of any other result.
pub trait ReturnedOther<H: Host> {
    type Out;
    fn returned(&self, rt: &mut crate::interp::Rt<H>) -> crate::interp::R<Self::Out>;
}

impl<H: Host, T> ReturnedOther<H> for &Returned<T> {
    type Out = T;
    #[inline(always)]
    fn returned(&self, _: &mut crate::interp::Rt<H>) -> crate::interp::R<T> {
        Ok(self.0.take().expect("a primitive's result"))
    }
}

pub trait Give {
    const PASS: Pass;
    /// The result word, as the IR takes it.
    fn give(self) -> u64;
}

impl<T> Give for Obj<T> {
    const PASS: Pass = Pass::Owned;
    #[inline(always)]
    fn give(self) -> u64 {
        self.into_raw_any() as u64
    }
}

/// A borrowed result (the runtime's `_borrowed` accessors): a value its caller borrows from an argument it lends.
pub struct Lent(usize);

impl Lent {
    #[inline(always)]
    pub fn of<T>(r: Ref<'_, T>) -> Lent {
        Lent(r.addr())
    }
}

impl Give for Lent {
    const PASS: Pass = Pass::Borrowed;
    #[inline(always)]
    fn give(self) -> u64 {
        self.0 as u64
    }
}

impl Give for f64 {
    const PASS: Pass = Pass::Scalar(Ty::Float);
    #[inline(always)]
    fn give(self) -> u64 {
        self.to_bits()
    }
}

/// `Float32`: its bits in the low 32 bits of the slot.
impl ScalarParam for f32 {
    const SCALAR_PASS: Pass = Pass::Scalar(Ty::Float32);
    #[inline(always)]
    fn from_word(x: u64) -> Self {
        f32::from_bits(x as u32)
    }
}

impl Give for f32 {
    const PASS: Pass = Pass::Scalar(Ty::Float32);
    #[inline(always)]
    fn give(self) -> u64 {
        self.to_bits() as u64
    }
}

/// A `Bool` result (`UInt8` in the IR).
impl Give for bool {
    const PASS: Pass = Pass::Scalar(Ty::U8);
    #[inline(always)]
    fn give(self) -> u64 {
        self as u64
    }
}

/// `Bool` (`UInt8` in the IR).
impl ScalarParam for bool {
    const SCALAR_PASS: Pass = Pass::Scalar(Ty::U8);
    #[inline(always)]
    fn from_word(x: u64) -> Self {
        x as u8 != 0
    }
}

/// A value the host passes to Lean code: lent (a [`Ref`]), given (an [`Obj`]) or a scalar.
pub trait Arg: Param {
    /// The argument word, as the IR takes it.
    fn word(self) -> u64;
}

impl<T: Erasable> Arg for Ref<'_, T> {
    #[inline(always)]
    fn word(self) -> u64 {
        self.addr() as u64
    }
}

impl<T: Erasable> Arg for Obj<T> {
    #[inline(always)]
    fn word(self) -> u64 {
        self.into_raw_any() as u64
    }
}

impl Give for Erased {
    const PASS: Pass = Pass::Scalar(Ty::Erased);
    #[inline(always)]
    fn give(self) -> u64 {
        bx(0) as u64
    }
}

impl Arg for Erased {
    #[inline(always)]
    fn word(self) -> u64 {
        bx(0) as u64
    }
}

impl Arg for bool {
    #[inline(always)]
    fn word(self) -> u64 {
        self as u64
    }
}

impl Arg for f64 {
    #[inline(always)]
    fn word(self) -> u64 {
        self.to_bits()
    }
}

impl Arg for f32 {
    #[inline(always)]
    fn word(self) -> u64 {
        self.to_bits() as u64
    }
}

macro_rules! scalar_arg {
    ($($t:ty),*) => {$(impl Arg for $t { #[inline(always)] fn word(self) -> u64 { self as u64 } })*};
}
scalar_arg!(u8, u16, u32, u64, usize);

/// The arguments of a Lean function the host calls, as a tuple.
pub trait Args {
    const PASSES: &'static [Pass];
    type Words: AsRef<[u64]>;
    fn words(self) -> Self::Words;
}

macro_rules! args {
    ($n:literal $(, $a:ident)*) => {
        impl<$($a: Arg),*> Args for ($($a,)*) {
            const PASSES: &'static [Pass] = &[$($a::PASS),*];
            type Words = [u64; $n];
            #[allow(non_snake_case)]
            #[inline(always)]
            fn words(self) -> [u64; $n] {
                let ($($a,)*) = self;
                [$($a.word()),*]
            }
        }
    };
}
args!(0);
args!(1, A0);
args!(2, A0, A1);
args!(3, A0, A1, A2);
args!(4, A0, A1, A2, A3);
args!(5, A0, A1, A2, A3, A4);
args!(6, A0, A1, A2, A3, A4, A5);
args!(7, A0, A1, A2, A3, A4, A5, A6);
args!(8, A0, A1, A2, A3, A4, A5, A6, A7);
args!(9, A0, A1, A2, A3, A4, A5, A6, A7, A8);
args!(10, A0, A1, A2, A3, A4, A5, A6, A7, A8, A9);
args!(11, A0, A1, A2, A3, A4, A5, A6, A7, A8, A9, A10);
args!(12, A0, A1, A2, A3, A4, A5, A6, A7, A8, A9, A10, A11);
args!(13, A0, A1, A2, A3, A4, A5, A6, A7, A8, A9, A10, A11, A12);
args!(14, A0, A1, A2, A3, A4, A5, A6, A7, A8, A9, A10, A11, A12, A13);
args!(15, A0, A1, A2, A3, A4, A5, A6, A7, A8, A9, A10, A11, A12, A13, A14);
args!(16, A0, A1, A2, A3, A4, A5, A6, A7, A8, A9, A10, A11, A12, A13, A14, A15);
args!(17, A0, A1, A2, A3, A4, A5, A6, A7, A8, A9, A10, A11, A12, A13, A14, A15, A16);
args!(18, A0, A1, A2, A3, A4, A5, A6, A7, A8, A9, A10, A11, A12, A13, A14, A15, A16, A17);
args!(19, A0, A1, A2, A3, A4, A5, A6, A7, A8, A9, A10, A11, A12, A13, A14, A15, A16, A17, A18);
args!(20, A0, A1, A2, A3, A4, A5, A6, A7, A8, A9, A10, A11, A12, A13, A14, A15, A16, A17, A18, A19);
args!(21, A0, A1, A2, A3, A4, A5, A6, A7, A8, A9, A10, A11, A12, A13, A14, A15, A16, A17, A18, A19, A20);
args!(22, A0, A1, A2, A3, A4, A5, A6, A7, A8, A9, A10, A11, A12, A13, A14, A15, A16, A17, A18, A19, A20, A21);
args!(23, A0, A1, A2, A3, A4, A5, A6, A7, A8, A9, A10, A11, A12, A13, A14, A15, A16, A17, A18, A19, A20, A21, A22);
args!(24, A0, A1, A2, A3, A4, A5, A6, A7, A8, A9, A10, A11, A12, A13, A14, A15, A16, A17, A18, A19, A20, A21, A22, A23);
args!(25, A0, A1, A2, A3, A4, A5, A6, A7, A8, A9, A10, A11, A12, A13, A14, A15, A16, A17, A18, A19, A20, A21, A22, A23, A24);
args!(26, A0, A1, A2, A3, A4, A5, A6, A7, A8, A9, A10, A11, A12, A13, A14, A15, A16, A17, A18, A19, A20, A21, A22, A23, A24, A25);
args!(27, A0, A1, A2, A3, A4, A5, A6, A7, A8, A9, A10, A11, A12, A13, A14, A15, A16, A17, A18, A19, A20, A21, A22, A23, A24, A25, A26);
args!(28, A0, A1, A2, A3, A4, A5, A6, A7, A8, A9, A10, A11, A12, A13, A14, A15, A16, A17, A18, A19, A20, A21, A22, A23, A24, A25, A26, A27);
args!(29, A0, A1, A2, A3, A4, A5, A6, A7, A8, A9, A10, A11, A12, A13, A14, A15, A16, A17, A18, A19, A20, A21, A22, A23, A24, A25, A26, A27, A28);
args!(30, A0, A1, A2, A3, A4, A5, A6, A7, A8, A9, A10, A11, A12, A13, A14, A15, A16, A17, A18, A19, A20, A21, A22, A23, A24, A25, A26, A27, A28, A29);
args!(31, A0, A1, A2, A3, A4, A5, A6, A7, A8, A9, A10, A11, A12, A13, A14, A15, A16, A17, A18, A19, A20, A21, A22, A23, A24, A25, A26, A27, A28, A29, A30);
args!(32, A0, A1, A2, A3, A4, A5, A6, A7, A8, A9, A10, A11, A12, A13, A14, A15, A16, A17, A18, A19, A20, A21, A22, A23, A24, A25, A26, A27, A28, A29, A30, A31);
args!(33, A0, A1, A2, A3, A4, A5, A6, A7, A8, A9, A10, A11, A12, A13, A14, A15, A16, A17, A18, A19, A20, A21, A22, A23, A24, A25, A26, A27, A28, A29, A30, A31, A32);
args!(34, A0, A1, A2, A3, A4, A5, A6, A7, A8, A9, A10, A11, A12, A13, A14, A15, A16, A17, A18, A19, A20, A21, A22, A23, A24, A25, A26, A27, A28, A29, A30, A31, A32, A33);
args!(35, A0, A1, A2, A3, A4, A5, A6, A7, A8, A9, A10, A11, A12, A13, A14, A15, A16, A17, A18, A19, A20, A21, A22, A23, A24, A25, A26, A27, A28, A29, A30, A31, A32, A33, A34);
args!(36, A0, A1, A2, A3, A4, A5, A6, A7, A8, A9, A10, A11, A12, A13, A14, A15, A16, A17, A18, A19, A20, A21, A22, A23, A24, A25, A26, A27, A28, A29, A30, A31, A32, A33, A34, A35);
args!(37, A0, A1, A2, A3, A4, A5, A6, A7, A8, A9, A10, A11, A12, A13, A14, A15, A16, A17, A18, A19, A20, A21, A22, A23, A24, A25, A26, A27, A28, A29, A30, A31, A32, A33, A34, A35, A36);
args!(38, A0, A1, A2, A3, A4, A5, A6, A7, A8, A9, A10, A11, A12, A13, A14, A15, A16, A17, A18, A19, A20, A21, A22, A23, A24, A25, A26, A27, A28, A29, A30, A31, A32, A33, A34, A35, A36, A37);
args!(39, A0, A1, A2, A3, A4, A5, A6, A7, A8, A9, A10, A11, A12, A13, A14, A15, A16, A17, A18, A19, A20, A21, A22, A23, A24, A25, A26, A27, A28, A29, A30, A31, A32, A33, A34, A35, A36, A37, A38);
args!(40, A0, A1, A2, A3, A4, A5, A6, A7, A8, A9, A10, A11, A12, A13, A14, A15, A16, A17, A18, A19, A20, A21, A22, A23, A24, A25, A26, A27, A28, A29, A30, A31, A32, A33, A34, A35, A36, A37, A38, A39);
args!(41, A0, A1, A2, A3, A4, A5, A6, A7, A8, A9, A10, A11, A12, A13, A14, A15, A16, A17, A18, A19, A20, A21, A22, A23, A24, A25, A26, A27, A28, A29, A30, A31, A32, A33, A34, A35, A36, A37, A38, A39, A40);
args!(42, A0, A1, A2, A3, A4, A5, A6, A7, A8, A9, A10, A11, A12, A13, A14, A15, A16, A17, A18, A19, A20, A21, A22, A23, A24, A25, A26, A27, A28, A29, A30, A31, A32, A33, A34, A35, A36, A37, A38, A39, A40, A41);
args!(43, A0, A1, A2, A3, A4, A5, A6, A7, A8, A9, A10, A11, A12, A13, A14, A15, A16, A17, A18, A19, A20, A21, A22, A23, A24, A25, A26, A27, A28, A29, A30, A31, A32, A33, A34, A35, A36, A37, A38, A39, A40, A41, A42);
args!(44, A0, A1, A2, A3, A4, A5, A6, A7, A8, A9, A10, A11, A12, A13, A14, A15, A16, A17, A18, A19, A20, A21, A22, A23, A24, A25, A26, A27, A28, A29, A30, A31, A32, A33, A34, A35, A36, A37, A38, A39, A40, A41, A42, A43);
args!(45, A0, A1, A2, A3, A4, A5, A6, A7, A8, A9, A10, A11, A12, A13, A14, A15, A16, A17, A18, A19, A20, A21, A22, A23, A24, A25, A26, A27, A28, A29, A30, A31, A32, A33, A34, A35, A36, A37, A38, A39, A40, A41, A42, A43, A44);
args!(46, A0, A1, A2, A3, A4, A5, A6, A7, A8, A9, A10, A11, A12, A13, A14, A15, A16, A17, A18, A19, A20, A21, A22, A23, A24, A25, A26, A27, A28, A29, A30, A31, A32, A33, A34, A35, A36, A37, A38, A39, A40, A41, A42, A43, A44, A45);
args!(47, A0, A1, A2, A3, A4, A5, A6, A7, A8, A9, A10, A11, A12, A13, A14, A15, A16, A17, A18, A19, A20, A21, A22, A23, A24, A25, A26, A27, A28, A29, A30, A31, A32, A33, A34, A35, A36, A37, A38, A39, A40, A41, A42, A43, A44, A45, A46);
args!(48, A0, A1, A2, A3, A4, A5, A6, A7, A8, A9, A10, A11, A12, A13, A14, A15, A16, A17, A18, A19, A20, A21, A22, A23, A24, A25, A26, A27, A28, A29, A30, A31, A32, A33, A34, A35, A36, A37, A38, A39, A40, A41, A42, A43, A44, A45, A46, A47);

/// The argument words of a call to a primitive of a generated signature ([`Signature`]): only the runtime makes them,
/// for a call of the signature's function, and only the signature reads them.
#[repr(transparent)]
pub struct PrimArgs<'a>(&'a [u64]);

impl<'a> PrimArgs<'a> {
    /// Argument `i`, at the type the signature gives it.
    #[inline(always)]
    pub(crate) fn get<T: Param>(&self, i: usize) -> T {
        // SAFETY: the words are a call's of the signature's function, whose declaration passes parameter `i` as `T`
        // takes it (registration checks) at the Lean type `T` views (the signature is generated from it).
        unsafe { T::take(self.0[i]) }
    }
}

/// A Lean function's parameters and result at the types its declaration gives them, generated from it
/// (`overrides.rs`): what a primitive replacing it takes and gives.
pub trait Signature {
    /// The function's name.
    const NAME: &'static str;
    /// How the declaration passes its parameters and result.
    const SIG: &'static Sig;
    type Params<'a>;
    type Result: Give;
    fn unpack(args: PrimArgs<'_>) -> Self::Params<'_>;
}

/// An argument of [`Rt::call_values`]: an object, or a scalar's word.
pub enum Value {
    Obj(Obj),
    Scalar(u64),
}

/// The IR of the function of generated signature `S`, its declaration checked against the signature ([`Rt::ir_fn`]).
pub struct IrFn<S>(u32, std::marker::PhantomData<fn() -> S>);

impl<S> Clone for IrFn<S> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<S> Copy for IrFn<S> {}

/// The Lean type `T` of a generated signature's object parameter `N`, as its declaration gives it.
pub trait ParamAt<const N: usize> {
    type T;
}

impl<S> IrFn<S> {
    /// The argument for parameter `N` that closure `c` holds, when `c` applies this function: of the type the
    /// declaration gives parameter `N`.
    pub fn fixed_arg<'a, const N: usize>(self, c: crate::view::ClosureView<'a>) -> Option<Ref<'a, <S as ParamAt<N>>::T>>
    where
        S: ParamAt<N>,
    {
        if c.fun_id() != self.0 {
            return None;
        }
        let a = c.arg(N)?;
        // SAFETY: the argument a closure of `S`'s function holds for its parameter `N`, of the type `S`'s declaration
        // gives that parameter (the signature was checked against the function's IR when `self` was made).
        Some(unsafe { a.cast() })
    }
}

/// Body of a signature primitive (`prim!`'s signature form), keeping `PrimArgs` sealed inside `typed`.
pub trait SigImpl<H: Host, S: Signature> {
    fn call(rt: &mut crate::interp::Rt<H>, params: S::Params<'_>) -> crate::interp::R<u64>;
}

/// A primitive replacing the function of signature `S` (`prim!`'s signature form), which [`Rt::over_sig`] registers
/// for that function: it reads the arguments at `S`'s parameter types.
pub struct SigFn<H: Host, S>(Prim<H>, std::marker::PhantomData<fn() -> S>);

impl<H: Host, S: Signature> SigFn<H, S> {
    /// The primitive running `F::call` on its arguments read at `S`'s parameter types.
    #[inline(always)]
    pub fn of<F: SigImpl<H, S>>() -> Self {
        fn run<H: Host, S: Signature, F: SigImpl<H, S>>(rt: &mut crate::interp::Rt<H>, args: &[u64]) -> crate::interp::R<u64> {
            F::call(rt, S::unpack(PrimArgs(args)))
        }
        SigFn(run::<H, S, F>, std::marker::PhantomData)
    }

    /// The primitive with `S`'s signature, as the interpreter calls it.
    pub fn typed(self) -> Typed<H> {
        Typed { imp: self.0, sig: S::SIG }
    }
}

/// A Lean function the host calls, taking `A` and giving `T` as its declaration does ([`Rt::typed_fn`] checks), with
/// [`Rt::call_fn`].
pub struct Fun<A, T>(u32, std::marker::PhantomData<fn() -> (A, T)>);

impl<A, T> Clone for Fun<A, T> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<A, T> Copy for Fun<A, T> {}

impl<A, T> Fun<A, T> {
    /// The function's id.
    #[inline(always)]
    pub fn id(self) -> u32 {
        self.0
    }
}

/// The result word of a call of a function whose declaration returns a `T`, as `T`.
#[inline(always)]
fn result<T: Param>(w: u64) -> T {
    // SAFETY: the callers' functions were checked to return `T` ([`Rt::typed_fn`], [`Rt::call_stub`]), or are the
    // running replacement's, or a closure applied at the type its caller gives.
    unsafe { T::take(w) }
}

/// A checked 2-object-argument function returning an object, with each parameter's borrow convention cached.
#[derive(Clone, Copy)]
pub struct Obj2Fn {
    f: u32,
    borrow0: bool,
    borrow1: bool,
}

impl<H: Host> crate::interp::Rt<H> {
    /// Function `f` if its declaration takes two object parameters and returns an object.
    pub fn obj2_fn(&self, f: u32) -> Option<Obj2Fn> {
        let idx = f as usize;
        if idx >= self.fns.len() {
            return None;
        }
        let (borrow0, borrow1) = self.fns[idx].head.as_ref()?.obj2_signature()?;
        Some(Obj2Fn { f, borrow0, borrow1 })
    }

    /// Call a validated [`Obj2Fn`] without heap allocation, respecting each parameter's borrow convention.
    #[inline(always)]
    pub fn call_obj2(&mut self, f: Obj2Fn, a0: Obj, a1: Obj) -> crate::interp::R<Obj> {
        match (f.borrow0, f.borrow1) {
            (false, false) => self.call_fn(Fun::<(Obj, Obj), Obj>(f.f, std::marker::PhantomData), (a0, a1)),
            (false, true) => self.call_fn(Fun::<(Obj, Ref<'_>), Obj>(f.f, std::marker::PhantomData), (a0, a1.borrow())),
            (true, false) => self.call_fn(Fun::<(Ref<'_>, Obj), Obj>(f.f, std::marker::PhantomData), (a0.borrow(), a1)),
            (true, true) => self.call_fn(Fun::<(Ref<'_>, Ref<'_>), Obj>(f.f, std::marker::PhantomData), (a0.borrow(), a1.borrow())),
        }
    }

    /// Call a validated [`Obj2Fn`] with a borrowed second argument, cloning it only when `f` takes it owned.
    #[inline(always)]
    pub fn call_obj2_ref(&mut self, f: Obj2Fn, a0: Obj, a1: Ref<'_>) -> crate::interp::R<Obj> {
        match (f.borrow0, f.borrow1) {
            (false, false) => self.call_fn(Fun::<(Obj, Obj), Obj>(f.f, std::marker::PhantomData), (a0, a1.to_owned())),
            (false, true) => self.call_fn(Fun::<(Obj, Ref<'_>), Obj>(f.f, std::marker::PhantomData), (a0, a1)),
            (true, false) => self.call_fn(Fun::<(Ref<'_>, Obj), Obj>(f.f, std::marker::PhantomData), (a0.borrow(), a1.to_owned())),
            (true, true) => self.call_fn(Fun::<(Ref<'_>, Ref<'_>), Obj>(f.f, std::marker::PhantomData), (a0.borrow(), a1)),
        }
    }

    /// Function `f`, which takes `A` and gives `T`: its declaration passes each parameter as `A` does (borrowed for a
    /// [`Ref`], owned for an [`Obj`], else a scalar) and returns an object exactly when `T` is one.
    pub fn typed_fn<A: Args, T: Param>(&self, f: u32) -> Fun<A, T> {
        let sig = Sig { params: A::PASSES, result: T::PASS };
        match self.fns.check_sig(f as usize, &sig) {
            Some(Ok(())) => Fun(f, std::marker::PhantomData),
            Some(Err(e)) => panic!("the host calls {}: {e}", self.name_of(f)),
            None => panic!("{} has no declaration", self.name_of(f)),
        }
    }

    /// Call function `i` of [`crate::calls::CALLS`] with `args`, which its stub types as the declaration passes them.
    #[inline(always)]
    pub(crate) fn call_stub<A: Args, T: Param>(&mut self, i: usize, args: A) -> crate::interp::R<T> {
        match self.calls.get(i) {
            Some(&f) if f != crate::interp::UNRESOLVED => self.call_fn(Fun(f, std::marker::PhantomData), args),
            _ => crate::interp::trap(format!("{} is not loaded", crate::calls::CALLS[i].0)),
        }
    }

    /// Call `f` with `args`, lending its [`Ref`]s and giving its [`Obj`]s.
    #[inline(always)]
    pub fn call_fn<A: Args, T: Param>(&mut self, f: Fun<A, T>, args: A) -> crate::interp::R<T> {
        let words = args.words();
        self.call(f.0, words.as_ref()).map(result)
    }

    /// The code the host's replacement of the running function stands in for ([`Rt::fallback`]), on `args`: the
    /// replacement's own parameters, as its signature takes them.
    #[inline(always)]
    pub fn fallback_fn<A: Args, T: Param>(&mut self, args: A) -> crate::interp::R<T> {
        let words = args.words();
        self.fallback_given(words.as_ref()).map(result)
    }

    /// [`Rt::fallback`] on `args` lent, the running function's arguments the caller keeps: a parameter its declaration
    /// takes owned gets a reference of its own.
    pub fn fallback_lent<A: Args, T: Param>(&mut self, args: A) -> crate::interp::R<T> {
        let words = args.words();
        self.fallback(words.as_ref()).map(result)
    }

    /// The closure `f` applied to `args`, all given.
    pub fn apply_obj<T: Param>(&mut self, f: Obj, args: impl IntoIterator<Item = Obj>) -> crate::interp::R<T> {
        self.apply_objs(f, args).map(|o| result(o.into_raw() as u64))
    }

    /// The IR of the function of generated signature `S`, for [`Rt::call_ir_sig`]: a trap when the runtime has no such
    /// function or its declaration passes the parameters or result otherwise.
    pub fn ir_fn<S: Signature>(&self) -> crate::interp::R<IrFn<S>> {
        let Some(f) = self.find_str(S::NAME) else { return crate::interp::trap(format!("no function {}", S::NAME)) };
        match self.fns.check_sig(f as usize, S::SIG) {
            Some(Ok(())) => Ok(IrFn(f, std::marker::PhantomData)),
            Some(Err(e)) => crate::interp::trap(format!("{}: {e}", S::NAME)),
            None => crate::interp::trap(format!("{} has no declaration", S::NAME)),
        }
    }

    /// The IR of `f` (never the host's replacement of it) on `args` as its signature takes them, lending its [`Ref`]s
    /// and giving its [`Obj`]s: what a replacement stands in for.
    pub fn call_ir_sig<'a, S: Signature>(&mut self, f: IrFn<S>, args: S::Params<'a>) -> crate::interp::R<S::Result>
    where
        S::Params<'a>: Args,
        S::Result: Param,
    {
        let words = args.words();
        self.call_ir(f.0, words.as_ref()).map(result)
    }

    /// Function `f` on `values` as its last parameters, the leading ones (erased type parameters) a boxed zero:
    /// [`Rt::call_values`] of them.
    pub fn call_objs(&mut self, f: u32, values: Vec<Obj>) -> crate::interp::R<Obj> {
        let Some(head) = self.fns[f as usize].head.as_ref() else {
            return crate::interp::trap(format!("{} has no declaration", self.name_of(f)));
        };
        let Some(pad) = head.params.len().checked_sub(values.len()) else {
            return crate::interp::trap(format!("{} takes {} parameters, not {}", self.name_of(f), head.params.len(), values.len()));
        };
        let values = std::iter::repeat_with(|| Value::Obj(Obj::scalar(0))).take(pad).chain(values.into_iter().map(Value::Obj)).collect();
        self.call_values(f, values)
    }

    /// Function `f` on `values`, one for each of its parameters: an object given to a parameter the declaration takes
    /// owned and lent to a borrowed one, a scalar as its word. A trap when a value is not of its parameter's kind (an
    /// object or a scalar) or the result is a scalar. Its result, owned (a nullary function's value, which the runtime
    /// holds, with a reference of its own).
    pub fn call_values(&mut self, f: u32, values: Vec<Value>) -> crate::interp::R<Obj> {
        self.values_call(f, values, false)
    }

    /// [`Rt::call_values`] of `f`'s IR, not the host's replacement of it.
    pub fn call_ir_values(&mut self, f: u32, values: Vec<Value>) -> crate::interp::R<Obj> {
        self.values_call_iter(f, values.into_iter(), true)
    }

    /// [`Rt::call_ir_values`] from a fixed-length iterator without a `Vec` allocation.
    #[inline]
    pub fn call_ir_values_iter(&mut self, f: u32, values: impl ExactSizeIterator<Item = Value>) -> crate::interp::R<Obj> {
        self.values_call_iter(f, values, true)
    }

    /// Function `f` returning a scalar (`bool`, `u8`, `usize`, …), called with `values`.
    pub fn call_values_scalar(&mut self, f: u32, values: Vec<Value>) -> crate::interp::R<u64> {
        self.values_call_scalar(f, values, false)
    }

    /// [`Rt::call_values_scalar`] of `f`'s IR, not the host's replacement of it.
    pub fn call_ir_values_scalar(&mut self, f: u32, values: Vec<Value>) -> crate::interp::R<u64> {
        self.values_call_scalar(f, values, true)
    }

    /// Lean's `Expr.app f a` object (never a host's handle), taking over `f` and `a`.
    #[inline(always)]
    pub fn expr_app_obj(&mut self, f: Obj, a: Obj) -> crate::interp::R<Obj> {
        self.expr_app_object(f, a)
    }

    fn value_matches(ty: crate::ir::Ty, v: &Value) -> bool {
        match ty {
            crate::ir::Ty::Erased | crate::ir::Ty::Void => {
                matches!(v, Value::Scalar(_)) || matches!(v, Value::Obj(o) if o.borrow().is_scalar())
            }
            _ => ty.is_obj() == matches!(v, Value::Obj(_)),
        }
    }

    fn values_call_scalar(&mut self, f: u32, values: Vec<Value>, ir: bool) -> crate::interp::R<u64> {
        let Some(head) = self.fns[f as usize].head.as_ref() else {
            return crate::interp::trap(format!("{} has no declaration", self.name_of(f)));
        };
        if head.params.len() != values.len() {
            return crate::interp::trap(format!("{} takes {} parameters, not {}", self.name_of(f), head.params.len(), values.len()));
        }
        let kinds_match = head.params.iter().zip(&values).all(|(p, v)| Self::value_matches(p.ty, v));
        if head.ret.is_obj() || !kinds_match {
            return crate::interp::trap(format!("{} takes or gives a value of another kind than call_values_scalar passes", self.name_of(f)));
        }
        let borrowed: smallvec::SmallVec<[bool; 8]> = head.params.iter().map(|p| p.borrow).collect();
        let mut words: smallvec::SmallVec<[u64; 8]> = smallvec::SmallVec::with_capacity(values.len());
        let mut lent: smallvec::SmallVec<[Obj; 8]> = smallvec::SmallVec::new();
        for (v, borrow) in values.into_iter().zip(borrowed) {
            match v {
                Value::Scalar(w) => words.push(w),
                Value::Obj(v) if borrow => {
                    words.push(v.borrow().word());
                    lent.push(v);
                }
                Value::Obj(v) => words.push(v.word()),
            }
        }
        let r = if ir { self.call_ir(f, &words)? } else { self.call(f, &words)? };
        drop(lent);
        Ok(r)
    }

    fn values_call(&mut self, f: u32, values: Vec<Value>, ir: bool) -> crate::interp::R<Obj> {
        self.values_call_iter(f, values.into_iter(), ir)
    }

    fn values_call_iter(&mut self, f: u32, values: impl ExactSizeIterator<Item = Value>, ir: bool) -> crate::interp::R<Obj> {
        let values: smallvec::SmallVec<[Value; 8]> = values.collect();
        let Some(head) = self.fns[f as usize].head.as_ref() else {
            return crate::interp::trap(format!("{} has no declaration", self.name_of(f)));
        };
        if head.params.len() != values.len() {
            return crate::interp::trap(format!("{} takes {} parameters, not {}", self.name_of(f), head.params.len(), values.len()));
        }
        let kinds_match = head.params.iter().zip(&values).all(|(p, v)| Self::value_matches(p.ty, v));
        if !head.ret.is_obj() || !kinds_match {
            return crate::interp::trap(format!("{} takes or gives a value of another kind than call_values passes", self.name_of(f)));
        }
        let nullary = head.params.is_empty();
        let borrowed: smallvec::SmallVec<[bool; 8]> = head.params.iter().map(|p| p.borrow).collect();
        let mut words: smallvec::SmallVec<[u64; 8]> = smallvec::SmallVec::with_capacity(values.len());
        let mut lent: smallvec::SmallVec<[Obj; 8]> = smallvec::SmallVec::new();
        for (v, borrow) in values.into_iter().zip(borrowed) {
            match v {
                Value::Scalar(w) => words.push(w),
                Value::Obj(v) if borrow => {
                    words.push(v.borrow().word());
                    lent.push(v);
                }
                Value::Obj(v) => words.push(v.word()),
            }
        }
        let r = if ir { self.call_ir(f, &words)? } else { self.call(f, &words)? };
        drop(lent);
        // SAFETY: `f`'s result, an object (its declaration says); nullary functions lend their cached constant.
        Ok(unsafe { if nullary { Ref::from_word(r).to_owned() } else { Obj::from_word(r) } })
    }

    /// [`Rt::call_fn`] of `f`'s IR, not the host's replacement of it: a replacement's path for the cases it leaves to
    /// Lean's code.
    #[inline(always)]
    pub fn call_fn_ir<A: Args, T: Param>(&mut self, f: Fun<A, T>, args: A) -> crate::interp::R<T> {
        let words = args.words();
        self.call_ir(f.0, words.as_ref()).map(result)
    }
}

/// A primitive replacing a function of a generated signature: `prim! { fn name(rt) for overrides::F => (x, y) -> Obj<T>
/// { … } }` defines `name::<H>()`, which [`Rt::over_sig`] registers for `F`'s function, its parameters `x`, `y` at the
/// signature's types and its result the signature's.
///
/// Declare a primitive with plain parameters ([`Plain`], each checked as it is decoded): `prim! { fn name(rt, x: Ref, y: Obj,
/// n: usize) -> Obj { … } }` defines
/// `name::<H>()`, the primitive's raw entry with its signature ([`Typed`]). The body runs with `rt: &mut Rt<H>`.
///
/// A primitive of one host type takes its generic parameters in brackets and names the host type:
/// `prim! { fn name[C: Core](rt: MetaHost<C>, x: Ref) -> Obj { … } }` defines `name::<C>()`, its body running with
/// `rt: &mut Rt<MetaHost<C>>`.
#[macro_export]
macro_rules! prim {
    ($(#[$m:meta])* $vis:vis fn $name:ident[$($gen:tt)*]($rt:ident: $host:ty) for $sig:path => ($($p:ident),* $(,)?) -> $ret:ty $body:block) => {
        $(#[$m])*
        $vis fn $name<$($gen)*>() -> $crate::typed::SigFn<$host, $sig> {
            let _: fn($ret) -> <$sig as $crate::typed::Signature>::Result = |r| r;
            struct __Fn;
            impl<$($gen)*> $crate::typed::SigImpl<$host, $sig> for __Fn {
                #[inline(always)]
                fn call(__rt: &mut $crate::interp::Rt<$host>, __params: <$sig as $crate::typed::Signature>::Params<'_>) -> $crate::interp::R<u64> {
                    #[allow(unused_variables, unused_mut)]
                    let ($($p,)*) = __params;
                    let __r = {
                        #[allow(unused_variables)]
                        let $rt = &mut *__rt;
                        #[allow(unused_mut)]
                        let mut typed = move || -> $crate::interp::R<$ret> { $body };
                        typed()?
                    };
                    #[allow(unused_imports)]
                    use $crate::typed::{ReturnedEst as _, ReturnedOther as _};
                    (&$crate::typed::Returned(std::cell::Cell::new(Some(__r)))).returned(__rt).map($crate::typed::Give::give)
                }
            }
            $crate::typed::SigFn::<$host, $sig>::of::<__Fn>()
        }
    };
    ($(#[$m:meta])* $vis:vis fn $name:ident($rt:ident) for $sig:path => ($($p:ident),* $(,)?) -> $ret:ty $body:block) => {
        $(#[$m])*
        $vis fn $name<H: $crate::interp::Host>() -> $crate::typed::SigFn<H, $sig> {
            let _: fn($ret) -> <$sig as $crate::typed::Signature>::Result = |r| r;
            struct __Fn;
            impl<H: $crate::interp::Host> $crate::typed::SigImpl<H, $sig> for __Fn {
                #[inline(always)]
                fn call(__rt: &mut $crate::interp::Rt<H>, __params: <$sig as $crate::typed::Signature>::Params<'_>) -> $crate::interp::R<u64> {
                    #[allow(unused_variables, unused_mut)]
                    let ($($p,)*) = __params;
                    let __r = {
                        #[allow(unused_variables)]
                        let $rt = &mut *__rt;
                        #[allow(unused_mut)]
                        let mut typed = move || -> $crate::interp::R<$ret> { $body };
                        typed()?
                    };
                    #[allow(unused_imports)]
                    use $crate::typed::{ReturnedEst as _, ReturnedOther as _};
                    (&$crate::typed::Returned(std::cell::Cell::new(Some(__r)))).returned(__rt).map($crate::typed::Give::give)
                }
            }
            $crate::typed::SigFn::<H, $sig>::of::<__Fn>()
        }
    };
    ($(#[$m:meta])* $vis:vis fn $name:ident[$($gen:tt)*]($rt:ident: $host:ty $(, $p:ident: $t:ty)* $(,)?) -> $ret:ty $body:block) => {
        $(#[$m])*
        $vis fn $name<$($gen)*>() -> $crate::typed::Typed<$host> {
            #[allow(unused_variables, unused_mut, unused_assignments)]
            // The arguments arrive as words of the types the signature gives, each checked to be one.
            let raw: $crate::interp::Prim<$host> = |__rt: &mut $crate::interp::Rt<$host>, __args: &[u64]| -> $crate::interp::R<u64> {
                let mut __i = 0usize;
                $(let $p: $t = <$t as $crate::typed::Plain>::decode(__args[{ __i += 1; __i - 1 }])?;)*
                let __r = { let $rt = &mut *__rt; let mut typed = move || -> $crate::interp::R<$ret> { $body }; typed()? };
                #[allow(unused_imports)]
                use $crate::typed::{ReturnedEst as _, ReturnedOther as _};
                (&$crate::typed::Returned(std::cell::Cell::new(Some(__r)))).returned(__rt).map($crate::typed::Give::give)
            };
            const SIG: $crate::typed::Sig = $crate::typed::Sig {
                params: &[$(<$t as $crate::typed::Param>::PASS),*],
                result: <$ret as $crate::typed::Give>::PASS,
            };
            $crate::typed::Typed { imp: raw, sig: &SIG }
        }
    };
    ($(#[$m:meta])* $vis:vis fn $name:ident($rt:ident $(, $p:ident: $t:ty)* $(,)?) -> $ret:ty $body:block) => {
        $(#[$m])*
        $vis fn $name<H: $crate::interp::Host>() -> $crate::typed::Typed<H> {
            #[allow(unused_variables)]
            #[inline(always)]
            fn typed<H: $crate::interp::Host>($rt: &mut $crate::interp::Rt<H> $(, $p: $t)*) -> $crate::interp::R<$ret> $body
            // The arguments arrive as words of the types the signature gives, each checked to be one.
            fn raw<H: $crate::interp::Host>(__rt: &mut $crate::interp::Rt<H>, __args: &[u64]) -> $crate::interp::R<u64> {
                let mut __i = 0usize;
                $(let $p: $t = <$t as $crate::typed::Plain>::decode(__args[{ __i += 1; __i - 1 }])?;)*
                let __r = typed(__rt $(, $p)*)?;
                #[allow(unused_imports)]
                use $crate::typed::{ReturnedEst as _, ReturnedOther as _};
                (&$crate::typed::Returned(std::cell::Cell::new(Some(__r)))).returned(__rt).map($crate::typed::Give::give)
            }
            const SIG: $crate::typed::Sig = $crate::typed::Sig {
                params: &[$(<$t as $crate::typed::Param>::PASS),*],
                result: <$ret as $crate::typed::Give>::PASS,
            };
            $crate::typed::Typed { imp: raw::<H>, sig: &SIG }
        }
    };
}

#[cfg(test)]
mod tests {
    use crate::interp::{Host, R, Rt};
    use crate::obj::*;
    use crate::views::EstOut;
    use std::cell::Cell;

    thread_local! {
        static SEEN: Cell<usize> = const { Cell::new(0) };
    }

    struct ReturnHost;
    impl Host for ReturnHost {
        fn can_hold_local_handles(&self) -> bool { false }
        fn ext_tag(_: &mut Rt<Self>, _: Ref<'_>) -> R<usize> { unreachable!() }
        fn ext_proj<'a>(_: &mut Rt<Self>, _: Ref<'a>, _: usize) -> R<Ref<'a>> { unreachable!() }
        fn ext_sproj(_: &mut Rt<Self>, _: Ref<'_>, _: usize, _: usize) -> R<u64> { unreachable!() }
        fn est_return<T>(_: &mut Rt<Self>, r: Obj<crate::view::IoResult<T>>) -> R<Obj<crate::view::IoResult<T>>> {
            SEEN.with(|s| s.set(s.get() + 1));
            Ok(r)
        }
    }

    crate::prim! {
        fn est_result(rt) -> Obj<EstOut<Any, Any, Any>> { Ok(Obj::<EstOut<Any, Any, Any>>::ok(Obj::scalar(1))) }
    }
    crate::prim! {
        fn plain_result(rt) -> Obj { Ok(Obj::scalar(1)) }
    }

    #[test]
    fn only_an_est_out_result_goes_through_est_return() {
        let mut rt = Rt::new(ReturnHost);
        (plain_result::<ReturnHost>().imp)(&mut rt, &[]).unwrap();
        assert_eq!(SEEN.with(Cell::get), 0);
        (est_result::<ReturnHost>().imp)(&mut rt, &[]).unwrap();
        assert_eq!(SEEN.with(Cell::get), 1);
    }

    #[test]
    fn check_packed_matches_check() {
        use super::{Pass, Sig};
        use crate::ir::{DeclHead, Param, Ty};
        let n = crate::name::cached_name_str(crate::name::anonymous(), "test");
        let heads = [
            DeclHead::new(n, vec![Param { x: 0, ty: Ty::Object, borrow: true }, Param { x: 1, ty: Ty::Object, borrow: false }, Param { x: 2, ty: Ty::Void, borrow: false }], Ty::Object, None),
            DeclHead::new(n, vec![Param { x: 0, ty: Ty::U64, borrow: false }], Ty::Void, None),
            DeclHead::new(n, vec![], Ty::U8, Some(vec!["c_sym".into()])),
        ];
        let sigs = [
            Sig { params: &[Pass::Borrowed, Pass::Owned, Pass::Scalar(Ty::Erased)], result: Pass::Owned },
            Sig { params: &[Pass::Owned, Pass::Owned, Pass::Scalar(Ty::Erased)], result: Pass::Owned },
            Sig { params: &[Pass::Scalar(Ty::U64)], result: Pass::Scalar(Ty::Erased) },
            Sig { params: &[Pass::Scalar(Ty::U32)], result: Pass::Scalar(Ty::Erased) },
            Sig { params: &[], result: Pass::Scalar(Ty::U8) },
            Sig { params: &[], result: Pass::Owned },
        ];
        for h in &heads {
            let mut packed = Vec::new();
            h.pack(&mut packed);
            for s in &sigs {
                assert_eq!(s.check_packed(&packed), s.check(h));
            }
        }
    }
}
