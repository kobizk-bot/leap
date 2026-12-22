//! Typed access to Lean values. A handle's type parameter ([`Obj<T>`], [`Ref<'a, T>`]) names the value's Lean type;
//! this module gives Lean core's built-in containers their accessors, and [`crate::views`] (generated from stock's
//! constructor layouts) every other type the host reads. Accessors read a field by its name at the offset the type's
//! layout gives it, borrowed for as long as the value, so reading takes no reference counts; under the `rc-check`
//! feature every read also checks that the value is live and built by the constructor it is read as.
//!
//! A hosted type's values may be host handles (external objects whose fields the host materializes on demand, `Host`'s
//! `ext_*` hooks): its accessors take the runtime and may fail.
use crate::interp::{Host, R, Rt};
use crate::obj::*;
use std::marker::PhantomData;

/// `Array T`.
pub struct Array<T>(PhantomData<fn() -> T>);
/// `List T`.
pub struct List<T>(PhantomData<fn() -> T>);
/// `Option T`.
pub struct Opt<T>(PhantomData<fn() -> T>);
/// `Prod A B`.
pub struct Prod<A, B>(PhantomData<fn() -> (A, B)>);
/// `Nat`: a boxed scalar when small, else a big number.
pub enum Nat {}
/// `String`.
pub enum Str {}
/// `Bool`, as an object (boxed).
pub enum Bool {}

/// `ST.Ref σ T` (`IO.Ref T`): a cell.
pub struct StRef<T>(PhantomData<fn() -> T>);
/// The result of an `IO` (`EIO`, `BaseIO`, `ST`) action of value `T`, `EST.Out`: `ok` (tag 0) or `error` (tag 1).
///
/// `IoResult` (`EstOut`) does not implement [`Erasable`], so an unwrapped IO result cannot be erased or passed as a
/// Lean call argument:
///
/// ```compile_fail
/// use lean_rt::obj::{Any, Obj};
/// use lean_rt::view::IoResult;
/// fn bad(out: Obj<IoResult<Any>>) -> Obj { out.erase() }
/// ```
///
/// ```compile_fail
/// use lean_rt::obj::{Any, Ref};
/// use lean_rt::view::IoResult;
/// fn bad(out: Ref<'_, IoResult<Any>>) -> Ref<'_> { out.erase() }
/// ```
///
/// ```compile_fail
/// use lean_rt::obj::{Any, Ref};
/// use lean_rt::view::IoResult;
/// fn bad(out: Ref<'_, IoResult<Any>>) -> Result<Ref<'_>, String> { out.check_shape::<Any>() }
/// ```
///
/// ```compile_fail
/// use lean_rt::obj::{Any, Obj};
/// use lean_rt::typed::Arg;
/// use lean_rt::view::IoResult;
/// fn need_arg<A: Arg>(_: A) {}
/// fn bad(out: Obj<IoResult<Any>>) { need_arg(out); }
/// ```
///
/// ```compile_fail
/// use lean_rt::obj::{Any, Obj};
/// use lean_rt::views::{FrameOut, StateResult};
/// fn bad_state(out: Obj<StateResult<Any, Any, Any>>) -> Obj { out.erase() }
/// fn bad_frame(out: Obj<FrameOut<Any>>) -> Obj { out.erase() }
/// ```
pub type IoResult<T> = crate::views::EstOut<Any, Any, T>;

impl<T: Erasable> Erasable for Array<T> {}
impl<T: Erasable> Erasable for List<T> {}
impl<T: Erasable> Erasable for Opt<T> {}
impl<A: Erasable, B: Erasable> Erasable for Prod<A, B> {}
impl Erasable for Nat {}
impl Erasable for Str {}
impl Erasable for Bool {}
impl<T: Erasable> Erasable for StRef<T> {}

/// A scalar field's Rust type, read from the word a host's scalar projection gives.
pub trait Scalar: Copy {
    fn from_word(w: u64) -> Self;
}

macro_rules! scalar {
    ($($t:ty),*) => {$(impl Scalar for $t { #[inline(always)] fn from_word(w: u64) -> Self { w as $t } })*};
}
scalar!(u8, u16, u32, u64, usize);

impl Scalar for bool {
    #[inline(always)]
    fn from_word(w: u64) -> Self { w as u8 != 0 }
}
impl Scalar for f64 {
    #[inline(always)]
    fn from_word(w: u64) -> Self { f64::from_bits(w) }
}
impl Scalar for f32 {
    #[inline(always)]
    fn from_word(w: u64) -> Self { f32::from_bits(w as u32) }
}

/// The checks of the `rc-check` feature on a read of a constructor with tag `cidx` and `size` object fields.
#[inline(always)]
fn checked(r: Ref<'_>, cidx: u8, size: usize) {
    #[cfg(feature = "rc-check")]
    {
        check_live(std::ptr::with_exposed_provenance_mut(r.addr()), "view");
        assert!(!r.is_scalar() && r.tag() == cidx && r.num_objs() == size,
            "a view of constructor {cidx} with {size} object fields reads {}", if r.is_scalar() { "a scalar".to_string() } else { format!("tag {}", r.tag()) });
    }
    let _ = (r, cidx, size);
}

impl<'a, T> Ref<'a, T> {
    /// Object field `i` of a value built by constructor `cidx` of `size` object fields.
    #[inline(always)]
    pub(crate) unsafe fn obj_field<F>(self, cidx: u8, size: usize, i: usize) -> Ref<'a, F> {
        checked(self.erase_any(), cidx, size);
        // SAFETY: caller guarantees `self` is a constructor of `cidx` with `i < size` object fields of type `F`.
        unsafe { self.erase_any().ctor_field_unchecked(i).cast() }
    }
    /// Word `i` (counting the object fields) of a value built by constructor `cidx`: a `USize` field.
    #[inline(always)]
    pub(crate) fn usize_field(self, cidx: u8, size: usize, i: usize) -> usize {
        checked(self.erase_any(), cidx, size);
        self.erase_any().scalar_field::<usize>(i, 0)
    }
    /// The scalar at byte `off` past the first `n` words of a value built by constructor `cidx`.
    #[inline(always)]
    pub(crate) fn scalar_at<S: Copy>(self, cidx: u8, size: usize, n: usize, off: usize) -> S {
        checked(self.erase_any(), cidx, size);
        self.erase_any().scalar_field::<S>(n, off)
    }
    /// The constructor index of a value of a hosted type (the interpreter's `case`).
    #[inline(always)]
    pub(crate) fn hosted_tag<H: Host>(self, rt: &mut Rt<H>) -> R<usize> {
        if self.is_external() { H::ext_tag(rt, self.erase_any()) } else { Ok(self.obj_tag()) }
    }
    /// [`Ref::obj_field`] of a value of a hosted type.
    #[inline(always)]
    pub(crate) unsafe fn hosted_field<F, H: Host>(self, rt: &mut Rt<H>, cidx: u8, size: usize, i: usize) -> R<Ref<'a, F>> {
        if self.is_external() {
            return H::ext_proj(rt, self.erase_any(), i).map(|f| unsafe { f.cast() });
        }
        Ok(unsafe { self.obj_field(cidx, size, i) })
    }
    /// [`Ref::scalar_at`] of a value of a hosted type.
    #[inline(always)]
    pub(crate) fn hosted_scalar<S: Scalar, H: Host>(self, rt: &mut Rt<H>, cidx: u8, size: usize, n: usize, off: usize) -> R<S> {
        if self.is_external() {
            return H::ext_sproj(rt, self.erase_any(), n, off).map(S::from_word);
        }
        Ok(self.scalar_at(cidx, size, n, off))
    }
}

impl<T> Obj<T> {
    /// The constructor itself when exclusive, else a copy sharing its fields.
    #[inline(always)]
    pub(crate) fn unshared_obj(self) -> Obj<T> {
        self.unshared()
    }
}

impl<T> Obj<Array<T>> {
    /// The empty array, the persistent literal `#[]`: a value of every array type that allocates nothing, which a
    /// field holds while its array is rebuilt.
    #[inline(always)]
    pub fn empty() -> Obj<Array<T>> {
        Obj::empty_array()
    }
    /// Replace element `i` of the array, made exclusive, by `v`, giving back the old value.
    #[inline]
    pub fn replace(&mut self, i: usize, v: Obj<T>) -> Obj<T> {
        std::mem::replace(&mut self.make_mut()[i], v)
    }
    fn take_slot(slot: &mut Obj<T>) -> Obj<T> {
        // SAFETY: scalar 0 holds the slot unread transiently; caller restores or drops the array whole.
        std::mem::replace(slot, unsafe { Obj::scalar(0).cast() })
    }
    /// Run `f` on element `i` of the array, made exclusive, and store what it gives.
    #[inline]
    pub fn update(&mut self, i: usize, f: impl FnOnce(Obj<T>) -> Obj<T>) {
        let slot = &mut self.make_mut()[i];
        let old = Self::take_slot(slot);
        let guard = crate::obj::AbortOnUnwind;
        let new = f(old);
        std::mem::forget(guard);
        drop(std::mem::replace(slot, new));
    }
    /// Element `i` of the array, made exclusive, given to `f`, which gives the new value or an error, which drops the
    /// whole array.
    #[inline]
    pub fn try_update<E>(mut self, i: usize, f: impl FnOnce(Obj<T>) -> Result<Obj<T>, E>) -> Result<Self, E> {
        let slice = self.make_mut();
        let old = Self::take_slot(&mut slice[i]);
        let new = f(old)?;
        slice[i] = new;
        Ok(self)
    }
    /// Replace element `i` of the array, made exclusive, releasing the old value.
    pub fn put(&mut self, i: usize, v: Obj<T>) {
        drop(self.replace(i, v));
    }
}

impl<'a, T: 'a> Ref<'a, Array<T>> {
    /// The elements, borrowed as long as the array is.
    #[inline(always)]
    pub fn as_slice(self) -> &'a [Ref<'a, T>] {
        self.array_slice()
    }
}

impl<'a, T> Ref<'a, Array<T>> {
    #[inline(always)]
    pub fn len(self) -> usize {
        self.erase_any().array_size()
    }
    #[inline(always)]
    pub fn is_empty(self) -> bool {
        self.len() == 0
    }
    /// Element `i`, when the array has it.
    #[inline(always)]
    pub fn get(self, i: usize) -> Option<Ref<'a, T>> {
        self.array_elem(i)
    }
    pub fn iter(self) -> impl DoubleEndedIterator<Item = Ref<'a, T>> + ExactSizeIterator {
        self.array_elems()
    }
    /// `Array.binSearchAux`: an element between `lo` and `hi` (inclusive, `hi` below the size) that `compare` finds
    /// equal, halving the range by `compare`'s order.
    pub fn bin_search(self, mut lo: usize, mut hi: usize, mut compare: impl FnMut(Ref<'a, T>) -> std::cmp::Ordering) -> Option<Ref<'a, T>> {
        assert!(lo <= hi && hi < self.len(), "a binary search within the array");
        loop {
            let mid = lo + (hi - lo) / 2;
            let entry = self.get(mid).expect("an element within the range");
            match compare(entry) {
                std::cmp::Ordering::Less => {
                    if mid == hi { return None; }
                    lo = mid + 1;
                }
                std::cmp::Ordering::Greater => {
                    if mid == lo { return None; }
                    hi = mid - 1;
                }
                std::cmp::Ordering::Equal => return Some(entry),
            }
        }
    }
}

impl<'a, T> Ref<'a, List<T>> {
    /// The head and tail of a `cons`, or `None` for `nil`.
    #[inline(always)]
    pub fn uncons(self) -> Option<(Ref<'a, T>, Ref<'a, List<T>>)> {
        if self.is_scalar() { return None; }
        unsafe { Some((self.obj_field(1, 2, 0), self.obj_field(1, 2, 1))) }
    }
    pub fn iter(self) -> impl Iterator<Item = Ref<'a, T>> {
        let mut l = self;
        std::iter::from_fn(move || {
            let (h, t) = l.uncons()?;
            l = t;
            Some(h)
        })
    }
}

/// A closure: the function it applies and the arguments it holds.
#[derive(Clone, Copy)]
pub struct ClosureView<'a>(Ref<'a>);

impl<'a> Ref<'a> {
    /// The closure this value is, when it is one.
    pub fn closure(self) -> Option<ClosureView<'a>> {
        (self.object_kind() == ObjKind::Closure).then_some(ClosureView(self))
    }
}

impl<'a> ClosureView<'a> {
    /// The function's index in the runtime's function table.
    pub fn fun_id(self) -> u32 {
        self.0.closure_info().expect("a closure").0
    }
    /// How many arguments the function takes.
    pub fn arity(self) -> usize {
        self.0.closure_info().expect("a closure").1
    }
    /// How many of them the closure holds.
    pub fn fixed(self) -> usize {
        self.0.closure_info().expect("a closure").2
    }
    /// Its `i`th held argument, borrowed with the closure.
    pub fn arg(self, i: usize) -> Option<Ref<'a>> {
        self.0.children_slice().get(i).copied()
    }
}

impl<'a, T> Ref<'a, Opt<T>> {
    #[inline(always)]
    pub fn get(self) -> Option<Ref<'a, T>> {
        if self.is_scalar() { None } else { Some(unsafe { self.obj_field(1, 1, 0) }) }
    }
}

impl<'a, A, B> Ref<'a, Prod<A, B>> {
    #[inline(always)]
    pub fn fst(self) -> Ref<'a, A> {
        unsafe { self.obj_field(0, 2, 0) }
    }
    #[inline(always)]
    pub fn snd(self) -> Ref<'a, B> {
        unsafe { self.obj_field(0, 2, 1) }
    }
}

impl<'a> Ref<'a, Nat> {
    /// The number when it is small (a boxed scalar).
    #[inline(always)]
    pub fn small(self) -> Option<usize> {
        self.is_scalar().then(|| self.erase().unbox())
    }

    /// The number modulo 2^64, as `UInt64.ofNat` and `USize.ofNat` (on 64-bit targets) take it; narrower wrapping
    /// conversions (`UInt32.ofNat`, …) truncate this.
    #[inline]
    pub fn to_u64_wrapping(self) -> u64 {
        match self.small() {
            Some(value) => value as u64,
            None => self.erase().mpz_low_u64(),
        }
    }

    /// The number as a machine integer when the entire number fits, as index and size uses take it.
    #[inline]
    pub fn to_machine<T: TryFrom<u64>>(self) -> Option<T> {
        let value = match self.small() {
            Some(value) => value as u64,
            None => self.erase().mpz_to_u64()?,
        };
        T::try_from(value).ok()
    }

    /// The number, small or big.
    pub fn big(self) -> num_bigint::BigInt {
        crate::prims::num::big(self.erase())
    }
    /// `<` on natural numbers.
    pub fn lt(self, other: Ref<'_, Nat>) -> bool {
        match (self.small(), other.small()) {
            (Some(a), Some(b)) => a < b,
            _ => self.big() < other.big(),
        }
    }
    /// `==` on natural numbers.
    pub fn eq(self, other: Ref<'_, Nat>) -> bool {
        self.same(other) || (!self.is_scalar() && !other.is_scalar() && self.big() == other.big())
    }
}

#[cfg(test)]
mod nat_tests {
    use super::*;
    use num_bigint::BigInt;

    #[test]
    fn wide_nat_conversions_check_the_entire_value() {
        let max_u32 = Obj::of_big(BigInt::from(u32::MAX));
        assert_eq!(max_u32.borrow().to_machine(), Some(u32::MAX));

        let more_than_u32 = Obj::of_big(BigInt::from(u32::MAX) + 1u32);
        assert_eq!(more_than_u32.borrow().to_machine::<u32>(), None);
        assert_eq!(more_than_u32.borrow().to_machine::<u64>(), Some(1 << 32));

        let max_word = Obj::of_big(BigInt::from(usize::MAX));
        assert_eq!(max_word.borrow().small(), None);
        assert_eq!(max_word.borrow().to_machine(), Some(usize::MAX));

        let more_than_u64 = Obj::of_big(BigInt::from(u64::MAX) + 1u32);
        assert_eq!(more_than_u64.borrow().to_machine::<u64>(), None);
        assert_eq!(more_than_u64.borrow().to_machine::<usize>(), None);
        assert_eq!(more_than_u64.borrow().to_u64_wrapping(), 0);

        let wide = Obj::of_big((BigInt::from(7u32) << 64u32) + 5u32);
        assert_eq!(wide.borrow().to_u64_wrapping(), 5);
        assert_eq!(max_word.borrow().to_u64_wrapping(), u64::MAX);
        assert_eq!(Obj::<Nat>::small(42).borrow().to_u64_wrapping(), 42);
    }
}

impl<'a> Ref<'a, Str> {
    #[inline(always)]
    pub fn as_str(self) -> &'a str {
        self.erase().str()
    }
    /// The string's bytes, without the terminator.
    #[inline(always)]
    pub fn bytes(self) -> &'a [u8] {
        self.erase().bytes()
    }
}

impl<'a, T> Ref<'a, StRef<T>> {
    /// Lend the cell's own value during `f` for a local cell, without taking a reference. A shared cell lends an
    /// owned snapshot, since another thread may replace its value while `f` runs.
    #[inline(always)]
    pub fn with_value<H: Host, U>(self, rt: &Rt<H>, f: impl for<'b> FnOnce(Ref<'b, T>) -> U) -> U {
        let cell = self.erase_any();
        if cell.is_shared_cell() {
            let value = self.get_owned();
            f(value.borrow())
        } else {
            let value = self.get(rt);
            f(value)
        }
    }

    /// Read an owned value as `ST.Ref.get` does, including for a shared cell.
    #[inline(always)]
    pub fn get_owned(self) -> Obj<T> {
        // SAFETY: a `StRef<T>` cell holds values of type `T`.
        unsafe { self.erase_any().read_ref_cell(false).cast() }
    }

    /// The value of a thread-local reference, borrowed while its runtime is.
    #[inline(always)]
    pub fn get<'r, H: Host>(self, _rt: &'r Rt<H>) -> Ref<'r, T> where 'a: 'r {
        // SAFETY: a local `StRef<T>` cell holds values of type `T`.
        unsafe { self.erase_any().local_ref_borrow().cast() }
    }

    /// The native context the cell belongs to ([`crate::interp::Host::cell_context`]).
    pub fn cell_context(self) -> usize {
        self.erase_any().cell_context()
    }

    /// Replace the cell's value, taking ownership of the reference the cell held.
    #[inline(always)]
    pub fn swap<H: Host>(self, rt: &mut Rt<H>, value: Obj<T>) -> R<Obj<T>> {
        crate::prims::sys::swap_ref(rt, self.erase_any(), value.erase_any()).map(|v| unsafe { v.cast() })
    }

    /// Move the value out of a local cell the host keeps its own state in, give it to `f`, and put back what `f` gives
    /// as it is: unlike `ST.Ref.set`, without converting it for a cell of another native context, the value being the
    /// host's (a Core state its frames thread through). The cell is empty while `f` runs, which reads no Lean state
    /// through it; an error of `f` leaves it empty.
    pub fn update_in_place<H: Host, U>(self, rt: &mut Rt<H>, f: impl FnOnce(&mut Rt<H>, Obj<T>) -> R<(Obj<T>, U)>) -> R<U> {
        let cell = self.erase_any();
        // SAFETY: a local `StRef<T>` cell's value, moved out.
        let value: Obj<T> = unsafe { cell.take_local_ref().cast() };
        let (value, result) = f(rt, value)?;
        cell.restore_local_ref(value.erase_any());
        Ok(result)
    }

    /// Move the value out of this cell, update it without running Lean code, and put it back through
    /// `ST.Ref.set`. The cell is empty while `f` runs; it can read no runtime state.
    pub fn modify<H: Host, U>(self, rt: &mut Rt<H>, f: impl FnOnce(Obj<T>) -> (Obj<T>, U)) -> R<U> {
        self.take_with(rt, |_, value| Ok(f(value)))
    }

    /// Move the value out of this cell, owned, give it to `f`, which may run Lean code that does not read this cell
    /// (it is empty meanwhile), and put back what `f` gives through `ST.Ref.set`: Lean's `ST.Ref.take` then `set`. An
    /// error of `f` leaves it empty.
    pub fn take_with<H: Host, U>(self, rt: &mut Rt<H>, f: impl FnOnce(&mut Rt<H>, Obj<T>) -> R<(Obj<T>, U)>) -> R<U> {
        let cell = self.erase_any();
        rt.check_shared_ref_write(cell)?;
        let value = cell.read_ref_cell(true);
        if cell.is_shared_cell() || cell.cell_context() == ESCAPED_CONTEXT {
            rt.taken.insert(cell.addr(), value.borrow().addr());
        }
        // SAFETY: a `StRef<T>` cell holds values of type `T`.
        let value: Obj<T> = unsafe { value.cast() };
        let (value, result) = match f(rt, value) {
            Ok(r) => r,
            Err(e) => {
                rt.taken.remove(&cell.addr());
                return Err(e);
            }
        };
        crate::prims::sys::ref_set(rt, cell, value.erase_any())?;
        Ok(result)
    }
}

impl<T> Obj<StRef<T>> {
    /// A new cell holding `v`, of no native context: the cells host code makes for Lean code's own state.
    pub fn unattached(v: Obj<T>) -> Self {
        Obj::st_ref_unattached(v)
    }
}

impl<H: Host> Rt<H> {
    /// A new cell holding `v`, in the host's current cell context (`ST.Ref.mk`).
    pub fn new_ref<T>(&mut self, v: Obj<T>) -> Obj<StRef<T>> {
        let obj = Obj::st_ref_in(v, *H::cell_context(self));
        self.note_ref_created(obj.borrow().addr());
        obj
    }
}

impl<'a, E, S, T> Ref<'a, crate::views::EstOut<E, S, T>> {
    /// The value of an `ok` result.
    #[inline(always)]
    pub fn ok(self) -> Option<Ref<'a, T>> {
        if self.tag() == 0 { Some(unsafe { self.obj_field(0, 1, 0) }) } else { None }
    }

    /// The exception of an `error` result.
    #[inline(always)]
    pub fn error(self) -> Option<Ref<'a>> {
        if self.tag() == 1 { Some(self.erase_any().field(0)) } else { None }
    }
}

impl<E, S, T> Obj<crate::views::EstOut<E, S, T>> {
    /// Move the value or error from an IO result. A shared result keeps its field; the caller gets its own reference to it.
    pub fn into_result(self) -> Result<Obj<T>, Obj> {
        let tag = self.borrow().tag();
        assert!(tag <= 1, "an IO result constructor");
        if self.is_exclusive() {
            let mut cell = self.erase_any();
            // The result is released right after, with the scalar in its place.
            let field = cell.replace(0, Obj::scalar(0));
            if tag == 0 { Ok(unsafe { field.cast() }) } else { Err(field) }
        } else {
            let result = if tag == 0 {
                Ok(self.borrow().ok().expect("ok result").to_owned())
            } else {
                Err(self.borrow().error().expect("error result").to_owned())
            };
            drop(self);
            result
        }
    }
    /// An `error` result, as a result of an action of any value.
    #[inline(always)]
    pub fn rethrow<U>(self) -> Obj<crate::views::EstOut<E, S, U>> {
        assert!(self.borrow().tag() == 1, "rethrowing an ok result");
        unsafe { self.cast() }
    }
}

impl<T> Obj<Opt<T>> {
    pub fn none() -> Self {
        Obj::opt_none()
    }
    pub fn some(v: Obj<T>) -> Self {
        Obj::opt_some(v)
    }
}

impl<A, B> Obj<Prod<A, B>> {
    pub fn pair(a: Obj<A>, b: Obj<B>) -> Self {
        Obj::pair_typed(a, b)
    }

    /// The exclusive pair cell, sharing its fields only when this pair was shared.
    pub fn into_mut(self) -> ProdMut<A, B> {
        ProdMut(self.unshared_obj())
    }
}

/// An exclusive pair whose fields are replaced, updated and set in place.
pub struct ProdMut<A, B>(Obj<Prod<A, B>>);

impl<A, B> ProdMut<A, B> {
    pub fn get(&self) -> Ref<'_, Prod<A, B>> { self.0.borrow() }
    pub fn into_obj(self) -> Obj<Prod<A, B>> { self.0 }
    #[inline(always)]
    fn replace_at<X>(&mut self, i: usize, v: Obj<X>) -> Obj<X> {
        // SAFETY: field `i` of `Prod<A, B>` holds type `X`.
        unsafe { self.0.replace_field(i, v.erase_any()).cast() }
    }
    #[inline(always)]
    fn update_at<X>(&mut self, i: usize, f: impl FnOnce(Obj<X>) -> Obj<X>) {
        // SAFETY: field `i` of `Prod<A, B>` holds type `X`.
        self.0.update_field(i, |old| f(unsafe { old.cast() }).erase_any());
    }
    #[inline(always)]
    fn try_update_at<X, E>(mut self, i: usize, f: impl FnOnce(Obj<X>) -> Result<Obj<X>, E>) -> Result<Self, E> {
        // SAFETY: field `i` of `Prod<A, B>` holds type `X`; on `Err`, `self` is dropped whole.
        self.0.try_update_field(i, |old| f(unsafe { old.cast() }).map(Obj::erase_any))?;
        Ok(self)
    }
    pub fn replace_fst(&mut self, v: Obj<A>) -> Obj<A> { self.replace_at(0, v) }
    pub fn update_fst(&mut self, f: impl FnOnce(Obj<A>) -> Obj<A>) { self.update_at(0, f) }
    pub fn set_fst(&mut self, v: Obj<A>) { self.0.set_field(0, v.erase_any()) }
    pub fn replace_snd(&mut self, v: Obj<B>) -> Obj<B> { self.replace_at(1, v) }
    pub fn update_snd(&mut self, f: impl FnOnce(Obj<B>) -> Obj<B>) { self.update_at(1, f) }
    /// The first component, given to `f`, which gives the new value or an error, which drops the whole pair.
    pub fn try_update_fst<E>(self, f: impl FnOnce(Obj<A>) -> Result<Obj<A>, E>) -> Result<Self, E> { self.try_update_at(0, f) }
    /// The second component, given to `f`, which gives the new value or an error, which drops the whole pair.
    pub fn try_update_snd<E>(self, f: impl FnOnce(Obj<B>) -> Result<Obj<B>, E>) -> Result<Self, E> { self.try_update_at(1, f) }
    pub fn set_snd(&mut self, v: Obj<B>) { self.0.set_field(1, v.erase_any()) }
}

impl<T> Obj<List<T>> {
    pub fn list_of(items: impl DoubleEndedIterator<Item = Obj<T>>) -> Self {
        Obj::list_typed(items)
    }
    /// `head :: tail`.
    pub fn cons(head: Obj<T>, tail: Self) -> Self {
        Obj::cons_typed(head, tail)
    }
}

impl Obj<Nat> {
    pub fn small(n: usize) -> Self {
        assert!(n <= usize::MAX >> 1, "a small natural number");
        Obj::scalar(n).downcast().expect("a small Nat")
    }
    /// A total `Nat` conversion; values above the scalar range use an mpz object.
    pub fn of_u64(n: u64) -> Self {
        if n <= crate::prims::num::MAX_SMALL_NAT {
            Self::small(n as usize)
        } else {
            Obj::big_int(num_bigint::BigInt::from(n)).downcast().expect("a Nat")
        }
    }
    pub fn of_big(n: num_bigint::BigInt) -> Self {
        match num_traits::ToPrimitive::to_u64(&n) {
            Some(x) if x <= crate::prims::num::MAX_SMALL_NAT => Self::small(x as usize),
            _ => Obj::big_int(n).downcast().expect("a Nat"),
        }
    }
}

impl Obj<crate::views::Name> {
    /// The name of the dotted string `s` (`String.toName`'s components, without escapes).
    pub fn of_str(s: &str) -> Self {
        let mut n = Self::anonymous_impl();
        for c in s.split('.') {
            n = crate::name::mk_str(n, c);
        }
        n
    }
    /// `Name.str p s`, with its computed hash.
    pub fn str(p: Obj<crate::views::Name>, s: Obj<Str>) -> Self {
        crate::name::str_node(p, s)
    }
    /// `Name.num p n`, with its computed hash.
    pub fn num(p: Obj<crate::views::Name>, n: Obj<Nat>) -> Self {
        crate::name::num_node(p, n)
    }
}

impl<'a> Ref<'a, crate::views::Name> {
    /// `Name.hash`.
    #[inline(always)]
    pub fn hash(self) -> u64 {
        crate::name::hash(self)
    }
    /// `Name.beq`.
    #[inline(always)]
    pub fn eq(self, other: Ref<'_, crate::views::Name>) -> bool {
        crate::name::eq(self, other)
    }
    /// `Name.quickCmp`.
    #[inline(always)]
    pub fn quick_cmp(self, other: Ref<'_, crate::views::Name>) -> std::cmp::Ordering {
        crate::name::quick_cmp(self, other)
    }
    /// `Name.appendCore self suffix`.
    pub fn append(self, suffix: Ref<'_, crate::views::Name>) -> Obj<crate::views::Name> {
        crate::name::append(self, suffix)
    }
    /// The name as Lean prints it.
    pub fn to_string(self) -> String {
        crate::name::to_string(self)
    }
}

impl Obj<Bool> {
    pub fn bool_of(b: bool) -> Self {
        Obj::scalar(b as usize).downcast().expect("a Bool")
    }
}

impl<'a> Ref<'a, Bool> {
    #[inline(always)]
    pub fn get(self) -> bool {
        self.erase().unbox() != 0
    }
}

impl Obj<Str> {
    pub fn string_of(s: &str) -> Self {
        Obj::string(s).downcast().expect("a Str")
    }
}

impl<'a> Ref<'a, crate::views::Expr> {
    /// Remove type annotations by following fields of this expression. External projections are kept alive
    /// by their parent under `Host::ext_proj`'s contract, so the result remains borrowed from this root.
    pub fn cleanup_annotations<H: Host>(self, rt: &mut Rt<H>) -> R<Ref<'a, crate::views::Expr>> {
        rt.cleanup_annotations_borrowed(self.erase()).map(|r| unsafe { r.cast() })
    }
}

impl<H: Host> Rt<H> {
    /// `Expr.app f a`: a host handle when either is one (`Host::ext_expr_app`), else Lean's object.
    pub fn mk_app(&mut self, f: Obj<crate::views::Expr>, a: Obj<crate::views::Expr>) -> R<Obj<crate::views::Expr>> {
        self.expr_app(f.erase(), a.erase()).map(|o| unsafe { o.cast() })
    }
}

/// A constructor every compiled use must build as the host reads it: its name, index, object fields, `USize` fields
/// and scalar bytes (the IR's `CtorInfo`).
pub struct Layout {
    pub name: &'static str,
    pub cidx: u32,
    pub size: u32,
    pub usize: u32,
    pub ssize: u32,
}

/// Lean core's constructors this module reads.
pub const CORE: &[Layout] = &[
    Layout { name: "List.cons", cidx: 1, size: 2, usize: 0, ssize: 0 },
    Layout { name: "Option.some", cidx: 1, size: 1, usize: 0, ssize: 0 },
    Layout { name: "Prod.mk", cidx: 0, size: 2, usize: 0, ssize: 0 },
];

/// The layouts the host reads, by the hash of the constructor's name.
fn layouts() -> &'static rustc_hash::FxHashMap<u64, &'static Layout> {
    static TABLE: std::sync::OnceLock<rustc_hash::FxHashMap<u64, &'static Layout>> = std::sync::OnceLock::new();
    TABLE.get_or_init(|| CORE.iter().chain(crate::views::LAYOUTS).map(|l| {
        let mut h = 1723u64;
        for part in l.name.split('.') {
            h = crate::name::mix_hash(h, crate::name::string_hash(part.as_bytes()));
        }
        (h, l)
    }).collect())
}

/// Refuse code that builds a constructor the host reads at a layout other than the one the host reads it at: an IR
/// image compiled from other sources than the host's views.
pub fn check_layout(name: Ref<'_, crate::views::Name>, info: &crate::ir::CtorInfo) {
    let Some(l) = layouts().get(&crate::name::hash(name)) else { return };
    let name = crate::name::to_string(name);
    if name != l.name { return; }
    assert!((info.cidx, info.size, info.usize, info.ssize) == (l.cidx, l.size, l.usize, l.ssize),
        "the IR builds {name} as constructor {} with {} object fields, {} USize fields and {} scalar bytes; the host reads it as constructor {} with {}, {} and {}",
        info.cidx, info.size, info.usize, info.ssize, l.cidx, l.size, l.usize, l.ssize);
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn io_result_moves_exclusive_fields_and_copies_shared_fields() {
        let child = Obj::ctor::<0>(0, [], 0);
        let addr = child.borrow().addr();
        let count = || child.borrow().ref_count();
        let exclusive = Obj::<IoResult<Any>>::ok(child.clone());
        assert_eq!(count(), 2);
        let value = exclusive.into_result().unwrap_or_else(|_| panic!("ok"));
        assert_eq!(value.borrow().addr(), addr);
        assert_eq!(count(), 2);
        drop(value);

        let shared = Obj::<IoResult<Any>>::ok(child.clone());
        let holder = shared.clone();
        let value = shared.into_result().unwrap_or_else(|_| panic!("ok"));
        assert_eq!(holder.borrow().ok().expect("ok").addr(), addr);
        assert_eq!(count(), 3);
        drop(value);
        drop(holder);

        let error = Obj::<IoResult<Any>>::error(child.clone().erase());
        let holder = error.clone();
        let value = match error.into_result() { Err(e) => e, Ok(_) => panic!("error") };
        assert_eq!(holder.borrow().error().expect("error").addr(), addr);
        assert_eq!(count(), 3);
        drop(value);
        drop(holder);
        assert_eq!(count(), 1);
    }

    #[test]
    fn array_extend_from_preserves_aliases_capacity_and_element_counts() {
        let child = Obj::ctor::<0>(0, [], 0);
        let item = child.borrow().addr();
        let count = || child.borrow().ref_count();

        let array = Obj::<Array<Any>>::array_of([child.clone()].into_iter());
        let source = array.clone();
        let original = source.borrow().addr();
        let appended = array.extend_from(source.borrow());
        assert_ne!(appended.borrow().addr(), original);
        assert_eq!(source.borrow().len(), 1);
        assert_eq!(appended.borrow().len(), 2);
        assert!(appended.borrow().iter().all(|value| value.addr() == item));
        assert_eq!(count(), 4);
        drop(source);
        drop(appended);
        assert_eq!(count(), 1);

        let array = Obj::<Array<Any>>::array_of([child.clone()].into_iter());
        let held = array.clone();
        let source = Obj::<Array<Any>>::array_of([child.clone()].into_iter());
        let appended = array.extend_from(source.borrow());
        assert_ne!(appended.borrow().addr(), held.borrow().addr());
        assert_eq!(held.borrow().len(), 1);
        assert_eq!(appended.borrow().len(), 2);
        assert_eq!(count(), 5);
        drop(held);
        drop(source);
        drop(appended);
        assert_eq!(count(), 1);

        let array = Obj::<Array<Any>>::array_of([child.clone()].into_iter()).push(child.clone());
        let original = array.borrow().addr();
        let source = Obj::<Array<Any>>::array_of([child.clone()].into_iter());
        let appended = array.extend_from(source.borrow());
        assert_eq!(appended.borrow().addr(), original);
        assert_eq!(appended.borrow().len(), 3);
        assert_eq!(count(), 5);
        drop(source);
        drop(appended);
        assert_eq!(count(), 1);

        let array = Obj::<Array<Any>>::array_of([child.clone()].into_iter());
        let empty = Obj::<Array<Any>>::array_of(std::iter::empty());
        let original = array.borrow().addr();
        let unchanged = array.extend_from(empty.borrow());
        assert_eq!(unchanged.borrow().addr(), original);
        drop(unchanged);
        assert_eq!(count(), 1);
    }
}
