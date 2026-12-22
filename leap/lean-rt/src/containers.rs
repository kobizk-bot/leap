//! The runtime's built-in containers behind safe typed methods: arrays grown and updated in place when unshared,
//! strings, scalar arrays (`ByteArray`, `FloatArray`), boxed floats, and the linearity marks of `markLinear`. Their
//! layouts (`obj.rs`) are written here only; the primitives (`prims/`) build and update them through these methods.
//!
//! The invariants every method keeps: an `Obj<C>` owns one reference to a value of `C`'s representation; a value is
//! written in place only when that reference is its only one ([`is_exclusive`]), else it is copied first; a string
//! holds valid UTF-8, its byte size, its character count and a terminating zero.
use crate::obj::*;
use crate::view::{Array, Str};
use std::marker::PhantomData;

pub mod transfer;

/// Under `rc-check`, that `r` is a heap object of runtime kind `kind`, which a typed handle claims.
#[inline(always)]
fn checked(r: Ref<'_>, kind: u8) {
    #[cfg(feature = "rc-check")]
    assert!(!r.is_scalar() && r.tag() == kind, "a container view of another value");
    let _ = (r, kind);
}

// Linearity marks.

/// A type the runtime represents as an array, a scalar array or a string: the values `markLinear` marks.
pub trait Container: Sized {
    /// The runtime kind (header tag) of its values.
    const KIND: u8;
    /// The value (consumed), exclusive: itself when it is, else a copy.
    fn unshared(value: Obj<Self>) -> Obj<Self>;
}

impl<'a, C: Container> Ref<'a, C> {
    /// Whether `markLinear` marked the value (or the value it was copied from).
    #[inline(always)]
    pub fn is_marked_linear(self) -> bool {
        checked(self.erase_any(), C::KIND);
        self.erase_any().linear_mark_set()
    }
}

impl<C: Container> Obj<C> {
    /// `markLinear`: the value, exclusive, marked linear.
    pub fn mark_linear(self) -> Self {
        let mut r = C::unshared(self);
        r.set_linear_mark_exclusive();
        r
    }
    /// `propagateMark`: the value, marked linear when `src` is.
    pub fn propagate_mark<D: Container>(self, src: Ref<'_, D>) -> Self {
        if src.is_marked_linear() { self.mark_linear() } else { self }
    }
}

// Arrays.

impl<T> Container for Array<T> {
    const KIND: u8 = ARRAY;
    fn unshared(a: Obj<Self>) -> Obj<Self> {
        a.reserve(0)
    }
}

impl<T> Obj<Array<T>> {
    /// The array, exclusive, with room for `extra` more elements. A shared array is copied, which `markLinear`'s
    /// check reports.
    #[inline]
    pub fn reserve(self, extra: usize) -> Self {
        checked(self.borrow().erase_any(), ARRAY);
        self.array_reserve(extra)
    }
    /// The elements of the array, made exclusive, to update in place.
    #[inline]
    pub fn make_mut(&mut self) -> &mut [Obj<T>] {
        self.array_slice_mut()
    }
    /// `Array.push`: `v` appended, in place when exclusive.
    pub fn push(self, v: Obj<T>) -> Self {
        self.array_push(v)
    }
    /// `Array.insertIdx`: `v` inserted at `i`, moving the suffix right.
    pub fn insert(self, i: usize, v: Obj<T>) -> Self {
        let n = self.borrow().len();
        assert!(i <= n, "an insertion index of the array");
        let mut a = self.push(v);
        a.make_mut()[i..=n].rotate_right(1);
        a
    }
    /// Rotate element `j` down into position `i` (`i < j < len`), in place when exclusive.
    pub fn rotate_insert(mut self, i: usize, j: usize) -> Self {
        if i < j {
            self.make_mut()[i..=j].rotate_right(1);
        }
        self
    }
    /// `Array.pop`: remove and return the last element, if any.
    pub fn pop_value(self) -> (Self, Option<Obj<T>>) {
        self.array_pop_value()
    }
    /// `Array.eraseIdx`: element `i` removed, moving the suffix left, and given back.
    pub fn remove(mut self, i: usize) -> (Self, Obj<T>) {
        let n = self.borrow().len();
        assert!(i < n, "an element of the array");
        self.make_mut()[i..n].rotate_left(1);
        let (a, v) = self.pop_value();
        (a, v.expect("non-empty array"))
    }
    /// `Array.set!` without its panic: element `i` replaced by `v` when the array has one, else the array as it is.
    pub fn set(self, i: usize, v: Obj<T>) -> Self {
        self.array_set(i, v)
    }
    /// `Array.pop`: the last element removed, or the empty array as it is.
    pub fn pop(self) -> Self {
        self.pop_value().0
    }
    /// `Array.swap`: elements `i` and `j` exchanged, or the array as it is when it lacks either.
    pub fn swap(mut self, i: usize, j: usize) -> Self {
        let n = self.borrow().len();
        if i < n && j < n {
            self.make_mut().swap(i, j);
        }
        self
    }
    /// An empty array with room for `capacity` elements.
    pub fn empty_with_capacity(capacity: usize) -> Self {
        Self::array_with_capacity(capacity)
    }
    /// `Array.replicate n v`.
    pub fn replicate(n: usize, v: Obj<T>) -> Self {
        Self::array_replicate(n, v)
    }
    /// The elements of `values` appended, reserving room for all of them first.
    pub fn extend_from(self, values: Ref<'_, Array<T>>) -> Self {
        self.array_extend_from(values)
    }
    /// An array of `items`, which it takes over.
    pub fn array_of(items: impl ExactSizeIterator<Item = Obj<T>>) -> Self {
        Obj::array_typed(items)
    }
}

// Strings.

impl Container for Str {
    const KIND: u8 = STRING;
    fn unshared(s: Obj<Self>) -> Obj<Self> {
        s.string_unshared()
    }
}

impl<'a> Ref<'a, Str> {
    /// The number of characters (`String.length`), which the string records.
    #[inline(always)]
    pub fn char_count(self) -> usize {
        checked(self.erase(), STRING);
        self.erase().str_char_count()
    }
}

impl Obj<Str> {
    /// `t` (`n` characters) appended with room for `reserve` more bytes, in place when exclusive.
    fn append(self, t: &str, n: usize, reserve: usize) -> Self {
        self.string_append(t, n, reserve)
    }
    /// `String.append`: `t` appended.
    pub fn push_str(self, t: Ref<'_, Str>) -> Self {
        if t.same(self.borrow()) {
            let copy = t.as_str().to_owned();
            return self.append(&copy, t.char_count(), copy.len());
        }
        self.append(t.as_str(), t.char_count(), t.bytes().len())
    }
    /// `String.push`: `c` appended, with room for a character more.
    pub fn push_char(self, c: char) -> Self {
        let mut buf = [0u8; 4];
        self.append(c.encode_utf8(&mut buf), 1, 5)
    }
    /// `n` copies of `c` appended.
    pub fn push_chars(self, c: char, n: usize) -> Self {
        let t: String = std::iter::repeat_n(c, n).collect();
        self.append(&t, n, t.len())
    }
    /// The string (consumed) with contents `t`: a fresh string carrying its linearity mark. A shared marked string is
    /// reported, as a copy of it is.
    pub fn rebuilt(self, t: &str) -> Self {
        let marked = self.borrow().is_marked_linear();
        if marked && !self.is_exclusive() {
            report_nonlinear("string marked by `String.markLinear`");
        }
        let r = Obj::<Str>::string_of(t);
        drop(self);
        if marked { r.mark_linear() } else { r }
    }
}

// Scalar arrays.

/// An element type of a scalar array: a plain value whose bytes are stored unboxed.
pub trait Elem: Copy + sealed::Sealed {}
impl Elem for u8 {}
impl Elem for f64 {}

mod sealed {
    pub trait Sealed {}
    impl Sealed for u8 {}
    impl Sealed for f64 {}
}

/// An array of unboxed `E`s: `ByteArray` (`u8`) and `FloatArray` (`f64`).
pub struct ScalarArray<E>(PhantomData<fn() -> E>);
pub type ByteArray = ScalarArray<u8>;
pub type FloatArray = ScalarArray<f64>;

impl<E> Erasable for ScalarArray<E> {}

impl<E: Elem> Container for ScalarArray<E> {
    const KIND: u8 = SCALAR_ARRAY;
    fn unshared(a: Obj<Self>) -> Obj<Self> {
        a.reserve(0)
    }
}

/// Under `rc-check`, that `r` is a scalar array of `E`s.
#[inline(always)]
fn checked_elems<E>(r: Ref<'_>) {
    #[cfg(feature = "rc-check")]
    assert!(r.is_scalar_array_of(size_of::<E>()), "a scalar array of another element size");
    let _ = r;
}

impl<E: Elem> crate::verified::Shape for ScalarArray<E> {
    fn shape<'a>(o: Ref<'a>, _: &mut crate::verified::Shapes<'a>) -> Result<(), String> {
        if o.is_scalar_array_of(size_of::<E>()) {
            Ok(())
        } else {
            Err(format!("a scalar array of {}-byte elements", size_of::<E>()))
        }
    }
}

impl<'a, E: Elem> Ref<'a, ScalarArray<E>> {
    /// The elements, borrowed as long as the array is.
    #[inline(always)]
    pub fn as_slice(self) -> &'a [E] {
        checked_elems::<E>(self.erase());
        self.sarray_slice()
    }
    #[inline(always)]
    pub fn len(self) -> usize {
        self.as_slice().len()
    }
    #[inline(always)]
    pub fn is_empty(self) -> bool {
        self.len() == 0
    }
}

impl<E: Elem> Obj<ScalarArray<E>> {
    /// An empty array with room for `capacity` elements.
    pub fn empty_with_capacity(capacity: usize) -> Self {
        Self::sarray_with_capacity(capacity)
    }
    /// An array of `values`.
    pub fn of_slice(values: &[E]) -> Self {
        Self::sarray_of_slice(values)
    }
    /// The array, exclusive, with room for `extra` more elements: a copy grows to at least twice the capacity.
    pub fn reserve(self, extra: usize) -> Self {
        checked_elems::<E>(self.borrow().erase());
        self.sarray_reserve(extra)
    }
    /// The elements of the array, made exclusive, to update in place.
    pub fn make_mut(&mut self) -> &mut [E] {
        self.sarray_slice_mut()
    }
    /// `push`: `v` appended, in place when exclusive.
    pub fn push(self, v: E) -> Self {
        self.sarray_push(v)
    }
    /// `set!` without its panic: element `i` replaced by `v` when the array has one, else the array as it is.
    pub fn set(mut self, i: usize, v: E) -> Self {
        if i < self.borrow().len() {
            self.make_mut()[i] = v;
        }
        self
    }
    /// `copySlice`: the array with `len` elements of `src` from `src_off` on written at `dest_off`, both clamped to
    /// the arrays, growing it as needed; `exact` asks for no spare capacity when it grows.
    pub fn copy_slice(self, src: Ref<'_, ScalarArray<E>>, src_off: usize, dest_off: usize, len: usize, exact: bool) -> Self {
        self.sarray_copy_slice(src, src_off, dest_off, len, exact)
    }
}

// Integers and boxed floats.

/// `Int`: a boxed `i32` when small, else a big number.
pub enum Int {}

impl Erasable for Int {}

impl<'a> Ref<'a, Int> {
    /// The number when it is small (a boxed scalar).
    #[inline(always)]
    pub fn small(self) -> Option<i64> {
        self.is_scalar().then(|| self.erase().unbox() as u32 as i32 as i64)
    }
    /// The number, small or big.
    pub fn big(self) -> num_bigint::BigInt {
        crate::prims::num::int_big(self.erase())
    }
}

impl Obj<Int> {
    pub fn of_i64(x: i64) -> Self {
        match i32::try_from(x) {
            Ok(x) => Obj::scalar(x as u32 as usize).downcast().expect("a small Int"),
            Err(_) => Self::of_int(num_bigint::BigInt::from(x)),
        }
    }
    pub fn of_int(v: num_bigint::BigInt) -> Self {
        use num_traits::ToPrimitive;
        match v.to_i32() {
            Some(x) => Self::of_i64(x as i64),
            None => Obj::big_int(v).downcast().expect("a big Int"),
        }
    }
}

/// A `Float` in a boxed position (an `Array Float`'s element, a pair's component): a constructor with no object
/// fields and 8 scalar bytes.
pub enum Float {}
/// A `Float32` in a boxed position: a constructor with no object fields and 4 scalar bytes.
pub enum Float32 {}

impl Erasable for Float {}
impl Erasable for Float32 {}

/// Under `rc-check`, that `o` is a boxed scalar of `n` bytes.
#[inline(always)]
fn checked_boxed(r: Ref<'_>, n: usize) {
    #[cfg(feature = "rc-check")]
    assert_eq!(r.ctor_layout(), Some((0, n)), "a boxed float view of another value");
    let _ = (r, n);
}

impl crate::verified::Shape for Int {
    fn shape<'a>(o: Ref<'a>, _: &mut crate::verified::Shapes<'a>) -> Result<(), String> {
        match crate::verified::Ctor::of(o) {
            crate::verified::Ctor::Scalar(_) | crate::verified::Ctor::Other(MPZ) => Ok(()),
            c => Err(format!("an Int: {c}")),
        }
    }
}

impl crate::verified::Shape for Float {
    fn shape<'a>(o: Ref<'a>, _: &mut crate::verified::Shapes<'a>) -> Result<(), String> {
        match crate::verified::Ctor::of(o) {
            crate::verified::Ctor::Heap { tag: 0, objs: 0, size } if size >= 16 => Ok(()),
            c => Err(format!("a boxed Float: {c}")),
        }
    }
}

impl crate::verified::Shape for Float32 {
    fn shape<'a>(o: Ref<'a>, _: &mut crate::verified::Shapes<'a>) -> Result<(), String> {
        match crate::verified::Ctor::of(o) {
            crate::verified::Ctor::Heap { tag: 0, objs: 0, size } if size >= 12 => Ok(()),
            c => Err(format!("a boxed Float32: {c}")),
        }
    }
}

impl<'a> Ref<'a, Float> {
    #[inline(always)]
    pub fn value(self) -> f64 {
        checked_boxed(self.erase(), 8);
        self.erase().scalar_field::<f64>(0, 0)
    }
}

impl Obj<Float> {
    pub fn boxed(x: f64) -> Self {
        let mut o = Obj::ctor::<0>(0, [], 8);
        o.set_scalar_field(0, 0, x);
        o.downcast().expect("a boxed Float")
    }
}

impl Obj<Float32> {
    pub fn boxed(x: f32) -> Self {
        let mut o = Obj::ctor::<0>(0, [], 4);
        o.set_scalar_field(0, 0, x);
        o.downcast().expect("a boxed Float32")
    }
}

// External objects.

/// A Rust value a Lean external object of kind `KIND` owns: each kind holds one type.
pub trait ExternalKind: Sized + 'static {
    const KIND: usize;
}

/// A Lean external object owning a `T`, which is dropped when the object is released.
pub struct External<T>(PhantomData<T>);

impl<T> Erasable for External<T> {}

impl<T: ExternalKind> Obj<External<T>> {
    /// A new object owning `value`.
    pub fn new(value: T) -> Self {
        // SAFETY: an external object of `T`'s kind owning `value`, which `Obj::external_owned` drops on finalization.
        unsafe { Obj::external_owned(T::KIND, value).cast() }
    }
}

impl<'a, T: ExternalKind> Ref<'a, External<T>> {
    /// The value the object owns.
    #[inline(always)]
    pub fn get(self) -> &'a T {
        let (kind, data) = self.erase().external_word().expect("an external object");
        assert_eq!(kind, T::KIND, "an external object of another kind");
        // SAFETY: an external object whose kind says it owns a `T`, alive while the object is.
        unsafe { &*(data as *const T) }
    }
}

impl<T> Obj<T> {
    /// The object made persistent, with everything it reaches: never freed, so borrowed for as long as anything.
    pub fn persist(self) -> Ref<'static, T> {
        let r = self.borrow().lasting();
        // Its reference stays with it.
        std::mem::forget(self);
        r
    }
}

impl<'a, T> Ref<'a, T> {
    /// The object made persistent, with everything it reaches (a multi-threaded one keeps a reference for good): never
    /// freed, so borrowed for as long as anything.
    #[inline(always)]
    pub fn lasting(self) -> Ref<'static, T> {
        if !self.is_persistent() {
            self.mark_persistent();
        }
        // SAFETY: a persistent object is never freed.
        unsafe { std::mem::transmute::<Ref<'a, T>, Ref<'static, T>>(self) }
    }
}

impl<T: ExternalKind> Obj<External<T>> {
    /// A new object owning `value`, persistent: never freed, so `value` is never dropped.
    pub fn new_persistent(value: T) -> Ref<'static, External<T>> {
        Obj::<External<T>>::new(value).persist()
    }
}

impl<T: ExternalKind + Send + Sync> Obj<External<T>> {
    /// A new persistent object owning a `Send + Sync` `value`, marked safe to share across threads.
    pub fn new_persistent_sync(value: T) -> Ref<'static, External<T>> {
        // SAFETY: an external object of `T`'s kind owning `value`, marked `EXTERNAL_SYNC`.
        unsafe { Obj::external_owned_sync(T::KIND, value).cast::<External<T>>() }.persist()
    }
}

impl<'a, U> Ref<'a, U> {
    /// The value as an external object of `T`'s kind, if it is one.
    #[inline(always)]
    pub fn external<T: ExternalKind>(self) -> Option<Ref<'a, External<T>>> {
        let (kind, _) = self.erase_any().external_word()?;
        // SAFETY: an external object whose kind word matches `T::KIND`.
        (kind == T::KIND).then(|| unsafe { self.cast() })
    }
}

/// The runtime containers a plain primitive takes ([`crate::typed::Plain`]): decoding one checks the object's kind, and
/// what it holds is erased or scalars, read through accessors of that kind.
macro_rules! plain_container {
    ($([$($g:tt)*] $t:ty, $what:literal, |$o:ident| $is:expr;)*) => {$(
        impl<'a, $($g)*> crate::typed::Plain for Ref<'a, $t> {
            #[inline(always)]
            fn decode(w: u64) -> crate::interp::R<Self> { crate::typed::lent_as(w, |$o| $is, $what) }
        }
        impl<$($g)*> crate::typed::Plain for Obj<$t> {
            #[inline(always)]
            fn decode(w: u64) -> crate::interp::R<Self> { crate::typed::given_as(w, |$o| $is, $what) }
        }
    )*};
}
plain_container! {
    [] Str, "a string", |o| !o.is_scalar() && o.tag() == STRING;
    [] crate::view::Nat, "a natural number", |o| o.is_scalar() || o.tag() == MPZ;
    [] Int, "an integer", |o| o.is_scalar() || o.tag() == MPZ;
    [] Array<Any>, "an array", |o| !o.is_scalar() && o.tag() == ARRAY;
    [E: Elem] ScalarArray<E>, "a scalar array of its element size", |o| o.is_scalar_array_of(size_of::<E>());
    [T: ExternalKind] External<T>, "an external object of its kind", |o| o.external::<T>().is_some();
    [] crate::view::Opt<Any>, "an option", |o| if o.is_scalar() { o.unbox() == 0 } else { o.tag() == 1 && o.num_objs() == 1 };
}

mod hosted_sealed {
    pub trait Sealed {}
    impl Sealed for crate::views::Level {}
    impl Sealed for crate::views::Expr {}
    impl<T> Sealed for crate::views::DiscrTrie<T> {}
}

/// A generated view type whose accessors check [`Ref::is_external`] and dispatch through `Host::ext_*` (and whose
/// mutators check `is_ctor`), so a persistent external object may safely stand in for it.
pub trait Hosted: hosted_sealed::Sealed {}
impl Hosted for crate::views::Level {}
impl Hosted for crate::views::Expr {}
impl<T> Hosted for crate::views::DiscrTrie<T> {}

/// An external object that Lean code sees as a value of `For`: it reads its constructor and fields through the host's
/// projection protocol (`Host::ext_tag`, `Host::ext_proj`).
pub trait StandIn: ExternalKind {
    type For: Hosted;
}

impl<T: StandIn> Ref<'static, External<T>> {
    /// The object as the hosted `T::For` it stands in for.
    pub fn stand_in(self) -> Ref<'static, T::For> {
        // SAFETY: `T::For: Hosted` guarantees every view accessor checks `is_external()` and dispatches through
        // `Host::ext_tag`/`ext_proj`/`ext_sproj`, and `into_mut` checks `is_ctor()`.
        unsafe { self.cast() }
    }
}

impl<'a, T> Ref<'a, crate::views::DiscrTrie<T>> {
    /// The trie with its values seen as any values: a polymorphic trie holds them boxed whatever their type.
    pub fn erase_values(self) -> Ref<'a, crate::views::DiscrTrie<Any>> {
        // SAFETY: `DiscrTrie`'s values are boxed objects for every value type, so reading them as `Any` reads what
        // they are.
        unsafe { self.cast() }
    }

    /// The concrete constructor and fields of a non-external `DiscrTrie`, or `None` if `self` is an unresolved
    /// stand-in external object.
    #[inline(always)]
    pub fn try_concrete(self) -> Option<ConcreteDiscrTrie<'a, T>> {
        if self.is_external() {
            return None;
        }
        // SAFETY: `self` is a non-external `DiscrTrie` (`chain` = tag 0 with 2 objs, `node` = tag 1 with 2 objs,
        // `lazy` = tag 2 with 1 obj, `suffix` = tag 3 with 3 objs).
        unsafe {
            match self.obj_tag() {
                0 => Some(ConcreteDiscrTrie::Chain {
                    key: self.obj_field(0, 2, 0),
                    child: self.obj_field(0, 2, 1),
                }),
                1 => Some(ConcreteDiscrTrie::Node {
                    vs: self.obj_field(1, 2, 0),
                    children: self.obj_field(1, 2, 1),
                }),
                2 => Some(ConcreteDiscrTrie::Lazy {
                    t: self.obj_field(2, 1, 0),
                }),
                3 => Some(ConcreteDiscrTrie::Suffix {
                    keys: self.obj_field(3, 3, 0),
                    i: self.obj_field(3, 3, 1),
                    v: self.obj_field(3, 3, 2),
                }),
                t => unreachable!("a Lean.Meta.DiscrTree.Trie of constructor index {t}"),
            }
        }
    }
}

/// A concrete (non-external) `Lean.Meta.DiscrTree.Trie` node, inspected without a runtime.
pub enum ConcreteDiscrTrie<'a, T> {
    Chain {
        key: Ref<'a, crate::views::DiscrKey>,
        child: Ref<'a, crate::views::DiscrTrie<T>>,
    },
    Node {
        vs: Ref<'a, Array<T>>,
        children: Ref<'a, Array<crate::view::Prod<crate::views::DiscrKey, crate::views::DiscrTrie<T>>>>,
    },
    Lazy {
        t: Ref<'a, Any>,
    },
    Suffix {
        keys: Ref<'a, Array<crate::views::DiscrKey>>,
        i: Ref<'a, crate::view::Nat>,
        v: Ref<'a, T>,
    },
}

/// Owned Lean object roots verified free of mutable cells, tasks, and non-`Send` externals, with atomic refcounts.
pub struct SendObjs(Vec<Obj>);

// SAFETY: `SendObjs::try_new` and `transfer::Heap::publish` verify that every reachable object
// outside immutable mapped images is either a scalar,
// an immutable value (`Ctor`/`Array`/`Closure`/`String`/`ScalarArray`/`StructArray`/`BigNum`), or a sendable external
// (`Ref::is_sendable_external`). They exclude `Ref`/`Thunk`/`Task`/`Promise` and non-sync externals
// and mark the shared graph multi-threaded so shared reference counts are atomic.
// `Heap` describes paths to reader-owned objects separately, with scalar data
// and slot indices. It retains no pointer to an unverified child.
unsafe impl Send for SendObjs {}

impl SendObjs {
    /// Verify `roots` are safe to move to another thread, mark every reachable object multi-threaded, and wrap them.
    pub fn try_new(roots: Vec<Obj>) -> Result<Self, &'static str> {
        // The same mapped regions that mark_mt treats as immutable. The
        // directory is process-wide and a worker can map new regions.
        let mut regions = crate::obj::SpanLookup::new();
        let mut seen = rustc_hash::FxHashSet::default();
        let mut pending: Vec<Ref<'_>> = roots.iter().map(Obj::borrow).collect();
        while let Some(o) = pending.pop() {
            if o.is_scalar() {
                continue;
            }
            let addr = o.addr();
            if regions.is_immutable(addr) {
                continue;
            }
            if !seen.insert(addr) {
                continue;
            }
            match o.object_kind() {
                ObjKind::Ctor(_) | ObjKind::Array | ObjKind::Closure => {
                    pending.extend(o.children());
                }
                ObjKind::External => {
                    if !o.is_sendable_external() {
                        return Err("non-Send external object");
                    }
                }
                ObjKind::Ref | ObjKind::Thunk | ObjKind::Task | ObjKind::Promise => {
                    return Err("mutable cell or task");
                }
                _ => {}
            }
        }
        drop(regions);
        for root in &roots {
            root.mark_mt();
        }
        Ok(Self(roots))
    }

    pub fn as_slice(&self) -> &[Obj] {
        &self.0
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::view::Array;

    #[test]
    fn insert_remove_moves_shared_elements_once() {
        let first = Obj::ctor(0, [Obj::scalar(1)], 0);
        let last = Obj::ctor(0, [Obj::scalar(2)], 0);
        let array = Obj::<Array<Any>>::array_of([first.clone(), last.clone()].into_iter());
        let shared = array.clone();
        let array = array.insert(1, first.clone());
        assert_eq!(array.borrow().len(), 3);
        assert!(array.borrow().get(1).unwrap().same(first.borrow()));
        assert!(array.borrow().get(2).unwrap().same(last.borrow()));
        assert_eq!(first.borrow().ref_count(), 4);
        let (array, removed) = array.remove(1);
        assert!(removed.borrow().same(first.borrow()));
        assert_eq!(array.borrow().len(), 2);
        assert!(array.borrow().get(1).unwrap().same(last.borrow()));
        drop((array, removed, shared));
        assert_eq!(first.borrow().ref_count(), 1);
        assert_eq!(last.borrow().ref_count(), 1);
    }

    #[test]
    fn insert_respects_linear_mark() {
        if std::env::var_os("LEAP_ARRAY_LINEAR_CHILD").is_some() {
            let array = Obj::<Array<Any>>::array_of([Obj::scalar(1)].into_iter());
            let marked = array.mark_linear();
            let shared = marked.clone();
            let _ = marked.insert(0, Obj::scalar(2));
            std::hint::black_box(shared);
            panic!("shared linear array was inserted into");
        }
        let output = std::process::Command::new(std::env::current_exe().unwrap())
            .arg("insert_respects_linear_mark")
            .env("LEAP_ARRAY_LINEAR_CHILD", "1")
            .env("LEAN_ABORT_ON_NONLINEAR", "1")
            .output()
            .unwrap();
        assert_eq!(output.status.code(), Some(1));
        assert!(String::from_utf8_lossy(&output.stderr).contains("array marked by `Array.markLinear` was used non-linearly"));
    }

    #[test]
    fn array_set_handles_exclusive_shared_oob_and_linear_mark() {
        let a = Obj::ctor(0, [Obj::scalar(1)], 0);
        let b = Obj::ctor(0, [Obj::scalar(2)], 0);
        let c = Obj::ctor(0, [Obj::scalar(3)], 0);
        let rep = Obj::ctor(0, [Obj::scalar(4)], 0);

        // Shared set copies other elements, skips touching overwritten element `b`, and preserves `shared`.
        let arr = Obj::<Array<Any>>::array_of([a.clone(), b.clone(), c.clone()].into_iter());
        let shared = arr.clone();
        assert_eq!(a.borrow().ref_count(), 2);
        assert_eq!(b.borrow().ref_count(), 2);
        let updated = arr.set(1, rep.clone());
        assert_ne!(updated.borrow().addr(), shared.borrow().addr());
        assert!(updated.borrow().get(0).unwrap().same(a.borrow()));
        assert!(updated.borrow().get(1).unwrap().same(rep.borrow()));
        assert!(updated.borrow().get(2).unwrap().same(c.borrow()));
        assert!(shared.borrow().get(1).unwrap().same(b.borrow()));
        assert_eq!(a.borrow().ref_count(), 3);
        assert_eq!(b.borrow().ref_count(), 2);
        assert_eq!(c.borrow().ref_count(), 3);
        assert_eq!(rep.borrow().ref_count(), 2);

        // Exclusive set updates in place without copying and drops the replaced element.
        let addr_before = updated.borrow().addr();
        let updated = updated.set(1, Obj::scalar(9));
        assert_eq!(updated.borrow().addr(), addr_before);
        assert_eq!(rep.borrow().ref_count(), 1);
        assert_eq!(updated.borrow().get(1).unwrap().unbox(), 9);

        // Out-of-bounds set on a shared array is a no-op and does not copy.
        let shared2 = updated.clone();
        let oob = updated.set(99, rep.clone());
        assert_eq!(oob.borrow().addr(), shared2.borrow().addr());
        assert_eq!(rep.borrow().ref_count(), 1);

        // Small and large arrays/strings destroy cleanly and release all elements.
        let big = Obj::<Array<Any>>::array_of((0..80).map(|_| a.clone()));
        assert_eq!(a.borrow().ref_count(), 83);
        drop(big);
        assert_eq!(a.borrow().ref_count(), 3);
        let s_small = Obj::<Str>::string_of("short");
        let s_big = Obj::<Str>::string_of(&"x".repeat(1000));
        drop((s_small, s_big, oob, shared2, shared));
        assert_eq!(a.borrow().ref_count(), 1);
        assert_eq!(b.borrow().ref_count(), 1);
        assert_eq!(c.borrow().ref_count(), 1);
    }

    struct Pending(std::cell::RefCell<Vec<u32>>);
    impl ExternalKind for Pending {
        const KIND: usize = 250;
    }
    impl StandIn for Pending {
        type For = crate::views::DiscrTrie<Any>;
    }

    #[test]
    fn persistent_externals_stand_in_and_downcast_by_kind() {
        let r = Obj::<External<Pending>>::new_persistent(Pending(std::cell::RefCell::new(vec![1])));
        assert!(r.is_persistent());
        r.get().0.borrow_mut().push(2);
        let seen = r.stand_in();
        assert!(seen.try_concrete().is_none());
        let leaf = Obj::<crate::views::DiscrTrie<Any>>::node(Obj::empty(), Obj::empty());
        assert!(matches!(leaf.borrow().try_concrete(), Some(ConcreteDiscrTrie::Node { .. })));
        let chain = Obj::<crate::views::DiscrTrie<Any>>::chain(Obj::<crate::views::DiscrKey>::star(), leaf);
        assert!(matches!(chain.borrow().try_concrete(), Some(ConcreteDiscrTrie::Chain { .. })));
        let back = seen.external::<Pending>().expect("an external of the kind");
        assert_eq!(*back.get().0.borrow(), vec![1, 2]);
        assert!(back.same(r));
        assert!(Obj::string("x").borrow().external::<Pending>().is_none());
        let s = Obj::string("kept").persist();
        assert!(s.is_persistent());
        assert_eq!(s.str(), "kept");
    }
}
