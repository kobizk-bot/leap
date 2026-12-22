//! Lean `Name`s as objects: `anonymous` is the scalar 0, `str p s` and `num p n` are constructors 1 and 2
//! with the fields `p` and `s`/`n` and the cached hash (a computed field) as an 8-byte scalar.
#![forbid(unsafe_code)]
use crate::obj::*;
use std::hash::{Hash, Hasher};

use crate::view::{Nat, Str};
use crate::views::{Name, NameView};

/// The hash a numeric component adds to a name: its value when it fits 64 bits, else 17.
fn nat_hash(i: Ref<'_, Nat>) -> u64 {
    match i.small() {
        Some(k) => k as u64,
        None => {
            let n = i.big();
            if n.bits() <= 64 { n.iter_u64_digits().next().unwrap_or(0) } else { 17 }
        }
    }
}

/// `Name.str p s`, with Lean's computed hash.
pub fn str_node(p: Obj<Name>, s: Obj<Str>) -> Obj<Name> {
    let h = mix_hash(hash(p.borrow()), string_hash(s.borrow().bytes()));
    Obj::<Name>::str_impl(h, p, s)
}

/// `Name.num p i`, with Lean's computed hash.
pub fn num_node(p: Obj<Name>, i: Obj<Nat>) -> Obj<Name> {
    let h = mix_hash(hash(p.borrow()), nat_hash(i.borrow()));
    Obj::<Name>::num_impl(h, p, i)
}

/// `Name.appendCore`.
pub fn append(prefix: Ref<'_, Name>, suffix: Ref<'_, Name>) -> Obj<Name> {
    if suffix.is_scalar() {
        return prefix.to_owned();
    }
    if prefix.is_scalar() {
        return suffix.to_owned();
    }
    match suffix.view() {
        NameView::Str(x) if x.pre().is_scalar() => return str_node(prefix.to_owned(), x.str().to_owned()),
        NameView::Num(x) if x.pre().is_scalar() => return num_node(prefix.to_owned(), x.i().to_owned()),
        _ => {}
    }
    let mut components = smallvec::SmallVec::<[NameView<'_>; 8]>::new();
    let mut n = suffix;
    loop {
        match n.view() {
            NameView::Anonymous => break,
            v @ NameView::Str(x) => {
                components.push(v);
                n = x.pre();
            }
            v @ NameView::Num(x) => {
                components.push(v);
                n = x.pre();
            }
        }
    }
    let mut result = prefix.to_owned();
    for c in components.into_iter().rev() {
        result = match c {
            NameView::Str(x) => str_node(result, x.str().to_owned()),
            NameView::Num(x) => num_node(result, x.i().to_owned()),
            NameView::Anonymous => unreachable!(),
        };
    }
    result
}

/// Lean's `Name.hash` of `n` (both `Name.str` and `Name.num` store their cached 64-bit hash after 2 object fields).
#[inline(always)]
pub fn hash(n: Ref<'_, Name>) -> u64 {
    if n.is_scalar() { 1723 } else { n.erase().scalar_field::<u64>(2, 0) }
}

/// Lean's `Name.hash` on an erased `Name` reference without shape validation.
#[inline(always)]
pub fn hash_any(n: Ref<'_>) -> u64 {
    if n.is_scalar() { 1723 } else { n.scalar_field::<u64>(2, 0) }
}

/// Lean's `Name.beq` on erased `Name` references without shape validation.
#[inline(always)]
pub fn eq_any(a: Ref<'_>, b: Ref<'_>) -> bool {
    if a.same(b) { return true; }
    if a.is_scalar() || b.is_scalar() { return false; }
    if a.scalar_field::<u64>(2, 0) != b.scalar_field::<u64>(2, 0) { return false; }
    eq_any_same_hash(a, b)
}

#[inline(never)]
fn eq_any_same_hash(mut a: Ref<'_>, mut b: Ref<'_>) -> bool {
    loop {
        let ta = a.obj_tag();
        if ta != b.obj_tag() { return false; }
        match ta {
            1 => {
                let (sa, sb) = (a.field(1), b.field(1));
                if !sa.same(sb) && sa.str().as_bytes() != sb.str().as_bytes() { return false; }
            }
            2 => {
                let (na, nb) = (a.field(1), b.field(1));
                if !na.same(nb) {
                    if na.is_scalar() && nb.is_scalar() {
                        if na.unbox() != nb.unbox() { return false; }
                    } else if !na.downcast::<Nat>().expect("a Nat").eq(nb.downcast::<Nat>().expect("a Nat")) {
                        return false;
                    }
                }
            }
            _ => return false,
        }
        (a, b) = (a.field(0), b.field(0));
        if a.same(b) { return true; }
        if a.is_scalar() || b.is_scalar() || a.scalar_field::<u64>(2, 0) != b.scalar_field::<u64>(2, 0) {
            return false;
        }
    }
}

#[cold]
#[inline(never)]
fn quick_cmp_any_same_hash(mut a: Ref<'_>, mut b: Ref<'_>) -> std::cmp::Ordering {
    use std::cmp::Ordering::*;
    loop {
        if a.same(b) { return Equal; }
        if a.is_scalar() { return Less; }
        if b.is_scalar() { return Greater; }
        let (ta, tb) = (a.obj_tag(), b.obj_tag());
        let cmp = match (ta, tb) {
            (2, 1) => return Less,
            (1, 2) => return Greater,
            (1, 1) => {
                let (sa, sb) = (a.field(1), b.field(1));
                if sa.same(sb) { Equal } else { sa.str().as_bytes().cmp(sb.str().as_bytes()) }
            }
            (2, 2) => {
                let (na, nb) = (a.field(1), b.field(1));
                if na.same(nb) {
                    Equal
                } else if na.is_scalar() && nb.is_scalar() {
                    na.unbox().cmp(&nb.unbox())
                } else {
                    nat_cmp(na.downcast::<Nat>().expect("a Nat"), nb.downcast::<Nat>().expect("a Nat"))
                }
            }
            _ => unreachable!("a Lean.Name"),
        };
        if cmp != Equal { return cmp; }
        (a, b) = (a.field(0), b.field(0));
    }
}

/// Lean's `Name.quickCmp`: hash first, then components from the last component to the prefix.
#[inline(always)]
pub fn name_quick_cmp(a: Ref<'_>, b: Ref<'_>) -> std::cmp::Ordering {
    use std::cmp::Ordering::*;
    if a.same(b) { return Equal; }
    let cmp = hash_any(a).cmp(&hash_any(b));
    if cmp != Equal { return cmp; }
    quick_cmp_any_same_hash(a, b)
}

/// Lean's `Name.beq`.
#[inline(always)]
pub fn eq(a: Ref<'_, Name>, b: Ref<'_, Name>) -> bool {
    if a.same(b) { return true; }
    if a.is_scalar() || b.is_scalar() { return false; }
    if hash(a) != hash(b) { return false; }
    eq_same_hash(a, b)
}

#[inline(never)]
fn eq_same_hash(mut a: Ref<'_, Name>, mut b: Ref<'_, Name>) -> bool {
    loop {
        let (pa, pb) = match (a.view(), b.view()) {
            (NameView::Str(x), NameView::Str(y)) => {
                if !x.str().same(y.str()) && x.str().bytes() != y.str().bytes() { return false; }
                (x.pre(), y.pre())
            }
            (NameView::Num(x), NameView::Num(y)) => {
                if !x.i().eq(y.i()) { return false; }
                (x.pre(), y.pre())
            }
            _ => return false,
        };
        (a, b) = (pa, pb);
        if a.same(b) { return true; }
        if a.is_scalar() || b.is_scalar() || hash(a) != hash(b) { return false; }
    }
}

/// The order of two numeric components.
fn nat_cmp(x: Ref<'_, Nat>, y: Ref<'_, Nat>) -> std::cmp::Ordering {
    match (x.small(), y.small()) {
        (Some(a), Some(b)) => a.cmp(&b),
        _ => x.big().cmp(&y.big()),
    }
}

/// Structural suffix-to-prefix tie-breaker for `Name.quickCmp` when `hash(a) == hash(b)`.
#[cold]
#[inline(never)]
pub fn quick_cmp_same_hash(mut a: Ref<'_, Name>, mut b: Ref<'_, Name>) -> std::cmp::Ordering {
    use std::cmp::Ordering::*;
    loop {
        if a.same(b) { return Equal; }
        let (cmp, pa, pb) = match (a.view(), b.view()) {
            (NameView::Anonymous, _) => return Less,
            (_, NameView::Anonymous) => return Greater,
            (NameView::Num(x), NameView::Num(y)) => (nat_cmp(x.i(), y.i()), x.pre(), y.pre()),
            (NameView::Num(_), NameView::Str(_)) => return Less,
            (NameView::Str(_), NameView::Num(_)) => return Greater,
            (NameView::Str(x), NameView::Str(y)) => (if x.str().same(y.str()) { Equal } else { x.str().bytes().cmp(y.str().bytes()) }, x.pre(), y.pre()),
        };
        if cmp != Equal { return cmp; }
        (a, b) = (pa, pb);
    }
}

/// Lean's `Name.quickCmp`: hash first, then components from the last component to the prefix.
#[inline(always)]
pub fn quick_cmp(a: Ref<'_, Name>, b: Ref<'_, Name>) -> std::cmp::Ordering {
    use std::cmp::Ordering::*;
    if a.same(b) { return Equal; }
    let cmp = hash(a).cmp(&hash(b));
    if cmp != Equal { return cmp; }
    quick_cmp_same_hash(a, b)
}

/// Lean's `Name.cmp`: equal constructor kinds compare their prefixes before their components.
/// A deeper unequal prefix replaces the component's ordering, so no traversal stack is needed.
pub fn cmp(mut a: Ref<'_, Name>, mut b: Ref<'_, Name>) -> std::cmp::Ordering {
    use std::cmp::Ordering::*;
    let mut order = Equal;
    loop {
        if a.same(b) { return order; }
        let (next, pa, pb) = match (a.view(), b.view()) {
            (NameView::Anonymous, _) => return Less,
            (_, NameView::Anonymous) => return Greater,
            (NameView::Str(x), NameView::Str(y)) => (if x.str().same(y.str()) { Equal } else { x.str().bytes().cmp(y.str().bytes()) }, x.pre(), y.pre()),
            (NameView::Num(x), NameView::Num(y)) => (nat_cmp(x.i(), y.i()), x.pre(), y.pre()),
            (NameView::Num(_), NameView::Str(_)) => return Less,
            (NameView::Str(_), NameView::Num(_)) => return Greater,
        };
        if next != Equal { order = next; }
        (a, b) = (pa, pb);
    }
}

/// The components of a name, outermost last.
#[derive(Debug, PartialEq, Eq)]
pub enum Comp<'a> {
    Str(&'a str),
    Num(u64),
}

/// A numeric component as `name_components` and `to_string` give it: its value, or `u64::MAX` when it is big.
fn num_component(i: Ref<'_, Nat>) -> u64 {
    i.small().map_or(u64::MAX, |k| k as u64)
}

/// The components of a name, outermost last.
pub fn name_components<'a>(mut n: Ref<'a, Name>) -> Vec<Comp<'a>> {
    let mut v = Vec::new();
    loop {
        match n.view() {
            NameView::Anonymous => break,
            NameView::Str(x) => { v.push(Comp::Str(x.str().as_str())); n = x.pre(); }
            NameView::Num(x) => { v.push(Comp::Num(num_component(x.i()))); n = x.pre(); }
        }
    }
    v.reverse();
    v
}

/// Write the unescaped dot-joined UTF-8 bytes of `n` (identical to [`to_string`]) into `buf`, clearing it first.
pub fn write_to_buf(n: Ref<'_, Name>, buf: &mut Vec<u8>) {
    buf.clear();
    let mut size = 0;
    let mut node = n;
    loop {
        match node.view() {
            NameView::Anonymous => break,
            NameView::Str(x) => { size += 1 + x.str().bytes().len(); node = x.pre(); }
            NameView::Num(x) => { size += 1 + num_component(x.i()).max(1).ilog10() as usize + 1; node = x.pre(); }
        }
    }
    if size <= 1 {
        buf.extend_from_slice(b"[anonymous]");
        return;
    }
    // Names link from the last component to the first. Fill one allocation in that order.
    buf.resize(size - 1, 0);
    let mut end = buf.len();
    node = n;
    loop {
        node = match node.view() {
            NameView::Anonymous => break,
            NameView::Str(x) => {
                let part = x.str().bytes();
                end -= part.len();
                buf[end..end + part.len()].copy_from_slice(part);
                x.pre()
            }
            NameView::Num(x) => {
                let mut k = num_component(x.i());
                loop {
                    end -= 1;
                    buf[end] = b'0' + (k % 10) as u8;
                    k /= 10;
                    if k == 0 { break; }
                }
                x.pre()
            }
        };
        if !node.is_scalar() { end -= 1; buf[end] = b'.'; }
    }
}

/// Write the unescaped dot-joined string of `n` (identical to [`to_string`]) into `out`, clearing it first.
pub fn write_to_str(n: Ref<'_, Name>, out: &mut String) {
    out.clear();
    if let NameView::Str(x) = n.view() && x.pre().is_scalar() {
        let s = x.str().as_str();
        out.push_str(if s.is_empty() { "[anonymous]" } else { s });
        return;
    }
    let mut parts: smallvec::SmallVec<[Comp<'_>; 8]> = smallvec::SmallVec::new();
    let mut size = 0usize;
    let mut node = n;
    loop {
        match node.view() {
            NameView::Anonymous => break,
            NameView::Str(x) => {
                let s = x.str().as_str();
                size += 1 + s.len();
                parts.push(Comp::Str(s));
                node = x.pre();
            }
            NameView::Num(x) => {
                let k = num_component(x.i());
                size += 1 + k.max(1).ilog10() as usize + 1;
                parts.push(Comp::Num(k));
                node = x.pre();
            }
        }
    }
    if size <= 1 {
        out.push_str("[anonymous]");
        return;
    }
    out.reserve(size - 1);
    for (i, part) in parts.into_iter().rev().enumerate() {
        if i != 0 {
            out.push('.');
        }
        match part {
            Comp::Str(s) => out.push_str(s),
            Comp::Num(mut k) => {
                let mut digits = [0u8; 20];
                let mut pos = digits.len();
                loop {
                    pos -= 1;
                    digits[pos] = b'0' + (k % 10) as u8;
                    k /= 10;
                    if k == 0 { break; }
                }
                for &d in &digits[pos..] {
                    out.push(d as char);
                }
            }
        }
    }
}

/// The name as Lean prints it without escaping: components joined by dots.
pub fn to_string(n: Ref<'_, Name>) -> String {
    let mut out = String::new();
    write_to_str(n, &mut out);
    out
}

/// A name as an owned hash-map key, compared structurally.
///
/// Holds an owned `Obj<Name>` so stored keys never dangle; persistent/image/cached names have
/// reference count 0 so cloning and dropping is a single non-atomic branch. For zero-RC lookups
/// in [`NameMap`] / [`NameSet`], pass `&NameRef(r)`.
#[derive(Clone)]
pub struct NameKey(Obj<Name>);
impl Hash for NameKey {
    #[inline(always)]
    fn hash<H: Hasher>(&self, h: &mut H) {
        h.write_u64(hash(self.0.borrow()))
    }
}
impl PartialEq for NameKey {
    #[inline(always)]
    fn eq(&self, o: &Self) -> bool {
        eq(self.0.borrow(), o.0.borrow())
    }
}
impl Eq for NameKey {}
impl NameKey {
    /// An owned key for the borrowed name `n`.
    #[inline(always)]
    pub fn of(n: Ref<'_, Name>) -> NameKey {
        NameKey(n.to_owned())
    }
    /// An owned key from an erased object reference, checking that it is a `Lean.Name`.
    #[inline(always)]
    pub fn from_any(n: Ref<'_>) -> NameKey {
        NameKey(n.downcast::<Name>().expect("a Lean.Name").to_owned())
    }
    /// Wrap an already-owned `Obj<Name>` without changing its reference count.
    #[inline(always)]
    pub fn from_owned(n: Obj<Name>) -> NameKey {
        NameKey(n)
    }
    /// The name, borrowed as long as the key.
    #[inline(always)]
    pub fn name(&self) -> Ref<'_, Name> {
        self.0.borrow()
    }
    /// Consume the key and return its owned `Name`.
    #[inline(always)]
    pub fn into_inner(self) -> Obj<Name> {
        self.0
    }
}

/// Borrowed lookup key for [`NameMap`] and [`NameSet`] with zero reference-count traffic.
#[derive(Clone, Copy)]
pub struct NameRef<'a>(pub Ref<'a, Name>);
impl<'a> NameRef<'a> {
    /// Wrap an erased object reference, checking that it is a `Lean.Name`.
    #[inline(always)]
    pub fn from_any(n: Ref<'a>) -> Self {
        NameRef(n.downcast::<Name>().expect("a Lean.Name"))
    }
}
impl Hash for NameRef<'_> {
    #[inline(always)]
    fn hash<H: Hasher>(&self, h: &mut H) {
        h.write_u64(hash(self.0))
    }
}
impl PartialEq for NameRef<'_> {
    #[inline(always)]
    fn eq(&self, o: &Self) -> bool {
        eq(self.0, o.0)
    }
}
impl Eq for NameRef<'_> {}
impl hashbrown::Equivalent<NameKey> for NameRef<'_> {
    #[inline(always)]
    fn equivalent(&self, key: &NameKey) -> bool {
        eq(self.0, key.0.borrow())
    }
}
impl From<&NameRef<'_>> for NameKey {
    #[inline(always)]
    fn from(r: &NameRef<'_>) -> Self {
        NameKey::of(r.0)
    }
}

/// Borrowed erased lookup key for [`NameMap`] and [`NameSet`] with zero RC traffic and no shape walk.
#[derive(Clone, Copy)]
pub struct AnyNameRef<'a>(pub Ref<'a>);
impl Hash for AnyNameRef<'_> {
    #[inline(always)]
    fn hash<H: Hasher>(&self, h: &mut H) {
        h.write_u64(hash_any(self.0))
    }
}
impl PartialEq for AnyNameRef<'_> {
    #[inline(always)]
    fn eq(&self, o: &Self) -> bool {
        eq_any(self.0, o.0)
    }
}
impl Eq for AnyNameRef<'_> {}
impl hashbrown::Equivalent<NameKey> for AnyNameRef<'_> {
    #[inline(always)]
    fn equivalent(&self, key: &NameKey) -> bool {
        eq_any(self.0, key.0.borrow().erase())
    }
}

/// Hash map keyed by [`NameKey`] with zero-RC borrowed lookups via [`NameRef`].
pub type NameMap<V> = hashbrown::HashMap<NameKey, V, rustc_hash::FxBuildHasher>;
/// Hash set of [`NameKey`] with zero-RC borrowed lookups via [`NameRef`].
pub type NameSet = hashbrown::HashSet<NameKey, rustc_hash::FxBuildHasher>;


/// Lean's `String.hash` (`lean_string_hash`, MurmurHash64A with seed 11).
pub fn string_hash(s: &[u8]) -> u64 {
    murmur_hash_64a(s, 11)
}

pub fn murmur_hash_64a(key: &[u8], seed: u64) -> u64 {
    let m: u64 = 0xc6a4a7935bd1e995;
    let r = 47;
    let len = key.len();
    let mut h: u64 = seed ^ (len as u64).wrapping_mul(m);
    let nblocks = len / 8;
    for i in 0..nblocks {
        let mut k = u64::from_le_bytes(key[i * 8..i * 8 + 8].try_into().unwrap());
        k = k.wrapping_mul(m);
        k ^= k >> r;
        k = k.wrapping_mul(m);
        h ^= k;
        h = h.wrapping_mul(m);
    }
    let tail = &key[nblocks * 8..];
    let rem = len & 7;
    if rem >= 7 { h ^= (tail[6] as u64) << 48; }
    if rem >= 6 { h ^= (tail[5] as u64) << 40; }
    if rem >= 5 { h ^= (tail[4] as u64) << 32; }
    if rem >= 4 { h ^= (tail[3] as u64) << 24; }
    if rem >= 3 { h ^= (tail[2] as u64) << 16; }
    if rem >= 2 { h ^= (tail[1] as u64) << 8; }
    if rem >= 1 {
        h ^= tail[0] as u64;
        h = h.wrapping_mul(m);
    }
    h ^= h >> r;
    h = h.wrapping_mul(m);
    h ^= h >> r;
    h
}

/// Lean's `mixHash` (`lean_uint64_mix_hash`, `hash(u64, u64)` of `runtime/hash.h`).
pub fn mix_hash(mut h: u64, mut k: u64) -> u64 {
    let m: u64 = 0xc6a4a7935bd1e995;
    let r = 47;
    k = k.wrapping_mul(m);
    k ^= k >> r;
    k ^= m;
    h ^= k;
    h = h.wrapping_mul(m);
    h
}

/// Lean's `mixHash32` (`lean_uint32_mix_hash` of `lean.h`).
#[inline]
pub const fn mix_hash32(mut h: u32, mut k: u32) -> u32 {
    k = k.wrapping_mul(0xcc9e_2d51);
    k ^= k >> 15;
    k = k.wrapping_mul(0x1b87_3593);
    h ^= k;
    h = h.rotate_left(13);
    h.wrapping_mul(5).wrapping_add(0xe654_6b64)
}

/// `Name.str p s`, with Lean's hash: `mixHash p.hash s.hash`.
pub fn mk_str(p: Obj<Name>, s: &str) -> Obj<Name> {
    Obj::<Name>::str_impl(mix_hash(hash(p.borrow()), string_hash(s.as_bytes())), p, Obj::<Str>::string_of(s))
}

/// `Name.num p k`, with Lean's hash.
pub fn mk_num(p: Obj<Name>, k: u64) -> Obj<Name> {
    Obj::<Name>::num_impl(mix_hash(hash(p.borrow()), k), p, Obj::<Nat>::of_u64(k))
}

/// The anonymous name.
pub fn anonymous() -> Ref<'static, Name> {
    Ref::scalar(0).downcast().expect("the anonymous name")
}

/// `Name.str p s` in immutable-cache storage.
pub fn cached_name_str(p: Ref<'static, Name>, s: &str) -> Ref<'static, Name> {
    let h = mix_hash(hash(p), string_hash(s.as_bytes()));
    cached_ctor_u64(1, p.erase(), cached_string(s), h).downcast().expect("a cached Name.str")
}

/// `Name.str p s` in immutable-cache storage as a [`Persistent`] handle.
pub fn cached_name_str_persistent(p: Persistent, s: &str) -> Persistent {
    let h = mix_hash(hash_any(p.get()), string_hash(s.as_bytes()));
    Persistent::ctor_with_scalars(1, [p, Persistent::string(s)], &h.to_ne_bytes())
}

/// `Name.num p k` in immutable-cache storage.
pub fn cached_name_num(p: Ref<'static, Name>, k: usize) -> Ref<'static, Name> {
    let h = mix_hash(hash(p), k as u64);
    let num = if k <= usize::MAX >> 1 { Ref::scalar(k) } else { Obj::<Nat>::of_u64(k as u64).persist().erase() };
    cached_ctor_u64(2, p.erase(), num, h).downcast().expect("a cached Name.num")
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn prefix_comparison_matches_recursive_lean_order() {
        fn reference(a: Ref<'_, Name>, b: Ref<'_, Name>) -> std::cmp::Ordering {
            use std::cmp::Ordering::*;
            match (a.view(), b.view()) {
                (NameView::Anonymous, NameView::Anonymous) => Equal,
                (NameView::Anonymous, _) => Less,
                (_, NameView::Anonymous) => Greater,
                (NameView::Str(_), NameView::Num(_)) => Greater,
                (NameView::Num(_), NameView::Str(_)) => Less,
                (NameView::Str(x), NameView::Str(y)) => reference(x.pre(), y.pre()).then_with(|| x.str().as_str().as_bytes().cmp(y.str().as_str().as_bytes())),
                (NameView::Num(x), NameView::Num(y)) => reference(x.pre(), y.pre()).then_with(|| x.i().big().cmp(&y.i().big())),
            }
        }
        let mut names = vec![Obj::<Name>::anonymous_impl()];
        for i in 0..128 {
            let parent = names[i / 4].clone();
            names.push(match i % 4 {
                0 => mk_str(parent, "α"),
                1 => mk_str(parent, "a"),
                2 => mk_num(parent, i as u64),
                _ => num_node(parent, Obj::<Nat>::of_big(num_bigint::BigInt::from(i) << 96)),
            });
        }
        for a in &names {
            for b in &names { assert_eq!(cmp(a.borrow(), b.borrow()), reference(a.borrow(), b.borrow())); }
        }
    }

    #[test]
    fn name_text_matches_component_formatting() {
        fn reference(n: Ref<'_, Name>) -> String {
            let parts: Vec<String> = name_components(n).iter().map(|part| match part {
                Comp::Str(s) => (*s).into(), Comp::Num(n) => n.to_string(),
            }).collect();
            let text = parts.join(".");
            if text.is_empty() { "[anonymous]".into() } else { text }
        }
        let mut n = Obj::<Name>::anonymous_impl();
        assert_eq!(to_string(n.borrow()), reference(n.borrow()));
        for k in 0..256 {
            n = match k % 5 {
                0 => mk_str(n, ""),
                1 => mk_str(n, "α.日本語"),
                2 => mk_num(n, 0),
                3 => mk_num(n, (usize::MAX >> 1) as u64),
                _ => mk_str(n, "component"),
            };
            assert_eq!(to_string(n.borrow()), reference(n.borrow()));
        }
        n = num_node(n, Obj::<Nat>::of_big(num_bigint::BigInt::from(1u64) << 96));
        assert_eq!(to_string(n.borrow()), reference(n.borrow()));
    }

    #[test]
    fn equality_checks_components_after_hash_collisions() {
        let a = mk_str(mk_num(Obj::<Name>::anonymous_impl(), 17), "a");
        let h = hash(a.borrow());
        let same = mk_str(mk_num(Obj::<Name>::anonymous_impl(), 17), "a");
        let different_parent = Obj::<Name>::str_impl(h, mk_num(Obj::<Name>::anonymous_impl(), 18), Obj::<Str>::string_of("a"));
        let different_component = Obj::<Name>::str_impl(h, mk_num(Obj::<Name>::anonymous_impl(), 17), Obj::<Str>::string_of("b"));
        let different_tag = Obj::<Name>::num_impl(h, mk_num(Obj::<Name>::anonymous_impl(), 17), Obj::<Nat>::of_u64(1));
        let names = [Obj::<Name>::anonymous_impl(), a, same, different_parent, different_component, different_tag];
        for (i, left) in names.iter().enumerate() {
            for (j, right) in names.iter().enumerate() {
                let expected = i == j || (i == 1 && j == 2) || (i == 2 && j == 1);
                assert_eq!(eq(left.borrow(), right.borrow()), expected, "{i}, {j}");
            }
        }
    }

    #[test]
    fn quick_cmp_and_hash_match_reference_on_hash_collisions() {
        use std::cmp::Ordering;
        fn ref_cmp_aux(a: Ref<'_, Name>, b: Ref<'_, Name>) -> Ordering {
            match (a.view(), b.view()) {
                (NameView::Anonymous, NameView::Anonymous) => Ordering::Equal,
                (NameView::Anonymous, _) => Ordering::Less,
                (_, NameView::Anonymous) => Ordering::Greater,
                (NameView::Num(x), NameView::Num(y)) => nat_cmp(x.i(), y.i()).then_with(|| ref_cmp_aux(x.pre(), y.pre())),
                (NameView::Num(_), NameView::Str(_)) => Ordering::Less,
                (NameView::Str(_), NameView::Num(_)) => Ordering::Greater,
                (NameView::Str(x), NameView::Str(y)) => x.str().bytes().cmp(y.str().bytes()).then_with(|| ref_cmp_aux(x.pre(), y.pre())),
            }
        }
        fn ref_hash(n: Ref<'_, Name>) -> u64 {
            match n.view() {
                NameView::Anonymous => 1723,
                NameView::Str(x) => x.hash(),
                NameView::Num(x) => x.hash(),
            }
        }
        let anon = Obj::<Name>::anonymous_impl();
        let big = num_node(anon.clone(), Obj::<Nat>::of_big(num_bigint::BigInt::from(1u64) << 96));
        let h_anon = 1723u64;
        let collide_anon_str = Obj::<Name>::str_impl(h_anon, anon.clone(), Obj::<Str>::string_of("α"));
        let collide_anon_num = Obj::<Name>::num_impl(h_anon, anon.clone(), Obj::<Nat>::of_u64(0));
        let base = mk_str(mk_num(anon.clone(), 17), "a");
        let h = hash(base.borrow());
        let same_copy = mk_str(mk_num(anon.clone(), 17), "a");
        let diff_pre = Obj::<Name>::str_impl(h, mk_num(anon.clone(), 18), Obj::<Str>::string_of("a"));
        let diff_str = Obj::<Name>::str_impl(h, mk_num(anon.clone(), 17), Obj::<Str>::string_of("b"));
        let diff_utf8 = Obj::<Name>::str_impl(h, mk_num(anon.clone(), 17), Obj::<Str>::string_of("β"));
        let diff_tag = Obj::<Name>::num_impl(h, mk_num(anon.clone(), 17), Obj::<Nat>::of_u64(1));
        let diff_big = Obj::<Name>::num_impl(h, mk_num(anon.clone(), 17), Obj::<Nat>::of_big(num_bigint::BigInt::from(1u64) << 80));
        let names = [anon, big, collide_anon_str, collide_anon_num, base, same_copy, diff_pre, diff_str, diff_utf8, diff_tag, diff_big];
        for n in &names {
            assert_eq!(hash(n.borrow()), ref_hash(n.borrow()));
        }
        for (i, a) in names.iter().enumerate() {
            for (j, b) in names.iter().enumerate() {
                let expected = ref_hash(a.borrow()).cmp(&ref_hash(b.borrow())).then_with(|| ref_cmp_aux(a.borrow(), b.borrow()));
                assert_eq!(quick_cmp(a.borrow(), b.borrow()), expected, "quick_cmp ({i}, {j})");
                if hash(a.borrow()) == hash(b.borrow()) {
                    assert_eq!(quick_cmp_same_hash(a.borrow(), b.borrow()), ref_cmp_aux(a.borrow(), b.borrow()), "same_hash ({i}, {j})");
                }
            }
        }
    }

    #[test]
    fn write_to_str_matches_write_to_buf() {
        let anon = Obj::<Name>::anonymous_impl();
        let big = num_node(anon.clone(), Obj::<Nat>::of_big(num_bigint::BigInt::from(1u64) << 96));
        let deep = mk_str(mk_str(mk_str(mk_str(mk_str(mk_str(mk_str(mk_str(mk_str(anon.clone(), "a"), "b"), "c"), "d"), "e"), "f"), "g"), "h"), "i");
        let names = [
            anon.clone(),
            mk_str(anon.clone(), ""),
            mk_str(anon.clone(), "Lean"),
            mk_num(anon.clone(), 0),
            mk_num(anon.clone(), 42),
            mk_num(anon.clone(), u64::MAX),
            big,
            mk_str(mk_num(mk_str(mk_str(anon.clone(), "_private"), "Lean"), 0), "namespacesExt"),
            mk_str(mk_str(anon, ""), "x"),
            deep,
        ];
        let mut buf = Vec::new();
        for n in &names {
            write_to_buf(n.borrow(), &mut buf);
            let expected = std::str::from_utf8(&buf).unwrap();
            assert_eq!(to_string(n.borrow()), expected);
        }
    }
}
