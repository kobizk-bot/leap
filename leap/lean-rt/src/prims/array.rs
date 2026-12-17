//! `Array`: `lean.h`'s array functions, over the typed array container (`containers.rs`). Updates are in place when
//! the array is unshared.
#![forbid(unsafe_code)]
use crate::interp::{Host, R, Rt};
use crate::obj::*;
use crate::typed::{Erased, Lent};
use crate::view::{Array, List};

crate::prim! {
    /// `Array.mkEmpty`/`Array.emptyWithCapacity {α} (c : @& Nat)`.
    pub(crate) fn a_empty(rt, _t: Erased, c: Ref) -> Obj<Array<Any>> {
        Ok(Obj::<Array<Any>>::empty_with_capacity(c.index().min(1 << 24)))
    }
}
crate::prim! {
    pub(crate) fn a_size(rt, _t: Erased, a: Ref<Array<Any>>) -> Obj {
        Ok(Obj::scalar(a.len()))
    }
}
crate::prim! {
    pub(crate) fn a_usize(rt, _t: Erased, a: Ref<Array<Any>>) -> usize {
        Ok(a.len())
    }
}
crate::prim! {
    /// `Array.getInternal (a : @& Array α) (i : @& Nat) (h)`: the element, owned.
    pub(crate) fn a_fget(rt, _t: Erased, a: Ref<Array<Any>>, i: Ref, _h: Erased) -> Obj {
        Ok(a.get(i.index()).expect("an index its proof bounds").to_owned())
    }
}
crate::prim! {
    pub(crate) fn a_fget_borrowed(rt, _t: Erased, a: Ref<Array<Any>>, i: Ref, _h: Erased) -> Lent {
        Ok(Lent::of(a.get(i.index()).expect("an index its proof bounds")))
    }
}
crate::prim! {
    pub(crate) fn a_uget(rt, _t: Erased, a: Ref<Array<Any>>, i: usize, _h: Erased) -> Obj {
        Ok(a.get(i).expect("an index its proof bounds").to_owned())
    }
}
crate::prim! {
    pub(crate) fn a_uget_borrowed(rt, _t: Erased, a: Ref<Array<Any>>, i: usize, _h: Erased) -> Lent {
        Ok(Lent::of(a.get(i).expect("an index its proof bounds")))
    }
}
/// Stock's message of an `Array.get!`/`Array.set!` out of bounds (`lean_array_get_panic`, `lean_array_set_panic`).
const OUT_OF_BOUNDS: &str = "Error: index out of bounds";
/// `Array.get!Internal`'s element `i` of `arr`, or `default` out of bounds.
fn get_or<'a, H: Host>(rt: &mut Rt<H>, default: Ref<'a>, arr: Ref<'a, Array<Any>>, i: Ref<'_>) -> R<Ref<'a>> {
    if let Some(v) = arr.get(i.index()) {
        Ok(v)
    } else {
        super::io::eprintln(rt, OUT_OF_BOUNDS)?;
        Ok(default)
    }
}
crate::prim! {
    /// `Array.get!Internal {α} [@& Inhabited α] (a : @& Array α) (i : @& Nat)`.
    pub(crate) fn a_get(rt, _t: Erased, default: Ref, arr: Ref<Array<Any>>, i: Ref) -> Obj {
        Ok(get_or(rt, default, arr, i)?.to_owned())
    }
}
crate::prim! {
    pub(crate) fn a_get_borrowed(rt, _t: Erased, default: Ref, arr: Ref<Array<Any>>, i: Ref) -> Lent {
        Ok(Lent::of(get_or(rt, default, arr, i)?))
    }
}
crate::prim! {
    pub(crate) fn a_push(rt, _t: Erased, a: Obj<Array<Any>>, v: Obj) -> Obj<Array<Any>> {
        Ok(a.push(v))
    }
}
crate::prim! {
    /// `Array.set (xs) (i : @& Nat) (v) (h)`.
    pub(crate) fn a_fset(rt, _t: Erased, arr: Obj<Array<Any>>, i: Ref, v: Obj, _h: Erased) -> Obj<Array<Any>> {
        Ok(arr.set(i.index(), v))
    }
}
crate::prim! {
    /// `Array.set! (xs) (i : @& Nat) (v)`.
    pub(crate) fn a_set(rt, _t: Erased, arr: Obj<Array<Any>>, i: Ref, v: Obj) -> Obj<Array<Any>> {
        if i.index() >= arr.borrow().len() {
            super::io::eprintln(rt, OUT_OF_BOUNDS)?;
        }
        Ok(arr.set(i.index(), v))
    }
}
crate::prim! {
    pub(crate) fn a_uset(rt, _t: Erased, arr: Obj<Array<Any>>, i: usize, v: Obj, _h: Erased) -> Obj<Array<Any>> {
        Ok(arr.set(i, v))
    }
}
crate::prim! {
    pub(crate) fn a_pop(rt, _t: Erased, x: Obj<Array<Any>>) -> Obj<Array<Any>> {
        Ok(x.pop())
    }
}
crate::prim! {
    /// `Array.swap (xs) (i j : @& Nat) (hi) (hj)`.
    pub(crate) fn a_fswap(rt, _t: Erased, arr: Obj<Array<Any>>, i: Ref, j: Ref, _hi: Erased, _hj: Erased) -> Obj<Array<Any>> {
        Ok(arr.swap(i.index(), j.index()))
    }
}
crate::prim! {
    /// `Array.swapIfInBounds (xs) (i j : @& Nat)`.
    pub(crate) fn a_swap(rt, _t: Erased, arr: Obj<Array<Any>>, i: Ref, j: Ref) -> Obj<Array<Any>> {
        Ok(arr.swap(i.index(), j.index()))
    }
}
crate::prim! {
    /// `Array.toList` consumes the array.
    pub(crate) fn a_to_list(rt, _t: Erased, x: Obj<Array<Any>>) -> Obj<List<Any>> {
        Ok(Obj::list_of(x.borrow().iter().map(Ref::to_owned)))
    }
}
crate::prim! {
    /// `Array.mk` consumes the list.
    pub(crate) fn a_mk(rt) for crate::overrides::ArrayMk => (_t, l) -> Obj<Array<Any>> {
        struct ExactListIter<'a> {
            rem: usize,
            cur: Ref<'a, List<Any>>,
        }
        impl Iterator for ExactListIter<'_> {
            type Item = Obj;
            #[inline(always)]
            fn next(&mut self) -> Option<Obj> {
                if self.rem == 0 { return None; }
                self.rem -= 1;
                let (h, t) = self.cur.uncons().expect("list length");
                self.cur = t;
                Some(h.to_owned())
            }
            #[inline(always)]
            fn size_hint(&self) -> (usize, Option<usize>) { (self.rem, Some(self.rem)) }
        }
        impl ExactSizeIterator for ExactListIter<'_> {
            #[inline(always)]
            fn len(&self) -> usize { self.rem }
        }
        let mut len = 0usize;
        let mut c = l.borrow();
        while let Some((_, t)) = c.uncons() {
            len += 1;
            c = t;
        }
        Ok(Obj::array_of(ExactListIter { rem: len, cur: l.borrow() }))
    }
}
crate::prim! {
    /// `Array.replicate n v` consumes both.
    pub(crate) fn a_replicate(rt, _t: Erased, n: Obj, v: Obj) -> Obj<Array<Any>> {
        Ok(Obj::replicate(n.borrow().index(), v))
    }
}
crate::prim! {
    /// `Array.propagateMark (xs : @& Array α) (ys : Array β)`: `ys`, marked linear when `xs` is.
    pub(crate) fn a_propagate_mark(rt, _a: Erased, _b: Erased, xs: Ref<Array<Any>>, ys: Obj<Array<Any>>) -> Obj<Array<Any>> {
        Ok(ys.propagate_mark(xs))
    }
}
crate::prim! {
    /// `Array.markLinear (xs : Array α)`.
    pub(crate) fn a_mark_linear(rt, _a: Erased, xs: Obj<Array<Any>>) -> Obj<Array<Any>> {
        Ok(xs.mark_linear())
    }
}
