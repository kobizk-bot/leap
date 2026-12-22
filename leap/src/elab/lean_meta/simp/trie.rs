//! Lean's discrimination-trie insertion on runtime objects. Child keys retain Lean's order and each
//! value replaces the first equal value, as `DiscrTree.insertVal` does.
use super::H;
use crate::core::Core;
use lean_rt::interp::{R, Rt};
use lean_rt::obj::{Any, Identity, Obj, Ref};
use lean_rt::name::quick_cmp as name_quick_cmp;
use lean_rt::view::{Array, Nat, Opt, Prod};
use lean_rt::views::{self as lean, DiscrKey, DiscrTrie};

pub(in crate::elab::lean_meta) mod lazy;
pub(in crate::elab::lean_meta) mod map;
pub(in crate::elab::lean_meta) mod summary;

pub(super) trait Value: 'static {
    type Lean: lean_rt::verified::Shape + lean_rt::obj::Erasable + 'static;
    /// Whether an import fold defers this trie's root subtrees ([`lazy`]).
    const LAZY: bool = false;
    /// Whether inserting a value under a root value defers ([`lazy::defers`]).
    fn defers<C: Core>(_: &mut Rt<H<C>>, _: Option<Ref<DiscrTrie<Self::Lean>>>) -> bool { false }
    /// A deferred insertion's subtree under a value's first key, `child` the one there before: a lazy subtree with the
    /// value appended.
    fn defer<C: Core>(_: &mut Rt<H<C>>, _: Option<Obj<DiscrTrie<Self::Lean>>>, _: Ref<Array<DiscrKey>>, _: Ref<Self::Lean>) -> R<Obj<DiscrTrie<Self::Lean>>> {
        unreachable!("a trie without lazy subtrees")
    }
    /// A root value as insertion takes it: a lazy subtree built.
    fn resolve<C: Core>(_: &mut Rt<H<C>>, node: Obj<DiscrTrie<Self::Lean>>) -> R<Obj<DiscrTrie<Self::Lean>>> { Ok(node) }
    fn eq<C: Core>(rt: &mut Rt<H<C>>, a: Ref<Self::Lean>, b: Ref<Self::Lean>) -> R<bool>;
}

pub(super) struct SimpTheorem;
struct Simproc;
pub(super) struct InstanceEntry;

impl Value for SimpTheorem {
    type Lean = lean::MetaSimpTheorem;
    const LAZY: bool = true;
    fn defers<C: Core>(rt: &mut Rt<H<C>>, child: Option<Ref<DiscrTrie<Self::Lean>>>) -> bool { lazy::defers::<Self>(&rt.host.exts.lazy_tries, child) }
    fn defer<C: Core>(rt: &mut Rt<H<C>>, child: Option<Obj<DiscrTrie<Self::Lean>>>, keys: Ref<Array<DiscrKey>>, value: Ref<Self::Lean>) -> R<Obj<DiscrTrie<Self::Lean>>> {
        lazy::defer::<C, Self>(rt, child, keys, value)
    }
    fn resolve<C: Core>(rt: &mut Rt<H<C>>, node: Obj<DiscrTrie<Self::Lean>>) -> R<Obj<DiscrTrie<Self::Lean>>> { lazy::resolved_owned::<C, Self>(rt, node) }
    fn eq<C: Core>(rt: &mut Rt<H<C>>, a: Ref<Self::Lean>, b: Ref<Self::Lean>) -> R<bool> { super::super::terms::eq(rt, a.proof(), b.proof(), false) }
}

impl Value for Simproc {
    type Lean = lean::MetaSimpSimprocEntry;
    fn eq<C: Core>(_: &mut Rt<H<C>>, a: Ref<Self::Lean>, b: Ref<Self::Lean>) -> R<bool> {
        Ok(a.to_simproc_o_lean_entry().decl_name().eq(b.to_simproc_o_lean_entry().decl_name()))
    }
}

impl Value for InstanceEntry {
    type Lean = lean::MetaInstanceEntry;
    const LAZY: bool = true;
    fn defers<C: Core>(rt: &mut Rt<H<C>>, child: Option<Ref<DiscrTrie<Self::Lean>>>) -> bool { lazy::defers::<Self>(&rt.host.exts.lazy_tries, child) }
    fn defer<C: Core>(rt: &mut Rt<H<C>>, child: Option<Obj<DiscrTrie<Self::Lean>>>, keys: Ref<Array<DiscrKey>>, value: Ref<Self::Lean>) -> R<Obj<DiscrTrie<Self::Lean>>> {
        lazy::defer::<C, Self>(rt, child, keys, value)
    }
    fn resolve<C: Core>(rt: &mut Rt<H<C>>, node: Obj<DiscrTrie<Self::Lean>>) -> R<Obj<DiscrTrie<Self::Lean>>> { lazy::resolved_owned::<C, Self>(rt, node) }
    fn eq<C: Core>(rt: &mut Rt<H<C>>, a: Ref<Self::Lean>, b: Ref<Self::Lean>) -> R<bool> { super::super::terms::eq(rt, a.val(), b.val(), false) }
}

/// Lean's `DiscrTree.Key.lt`, including the name hash order and literal/arity tie breakers.
#[inline]
fn nat_cmp_ref(x: Ref<lean_rt::view::Nat>, y: Ref<lean_rt::view::Nat>) -> std::cmp::Ordering {
    match (x.small(), y.small()) {
        (Some(x), Some(y)) => x.cmp(&y),
        _ => x.big().cmp(&y.big()),
    }
}

#[inline]
fn nat_eq_ref(x: Ref<lean_rt::view::Nat>, y: Ref<lean_rt::view::Nat>) -> bool {
    match (x.small(), y.small()) {
        (Some(x), Some(y)) => x == y,
        (None, None) => x.big() == y.big(),
        _ => false,
    }
}

pub(in crate::elab::lean_meta) fn key_cmp_typed(a: Ref<lean_rt::views::DiscrKey>, b: Ref<lean_rt::views::DiscrKey>) -> std::cmp::Ordering {
    use lean_rt::views::{DiscrKeyView, LiteralView};
    if a.same(b) { return std::cmp::Ordering::Equal; }
    let (ta, tb) = (a.obj_tag(), b.obj_tag());
    if ta != tb { return ta.cmp(&tb); }
    match (a.view(), b.view()) {
        (DiscrKeyView::Lit(a), DiscrKeyView::Lit(b)) => match (a.field0().view(), b.field0().view()) {
            (LiteralView::NatVal(a), LiteralView::NatVal(b)) => nat_cmp_ref(a.val(), b.val()),
            (LiteralView::StrVal(a), LiteralView::StrVal(b)) => a.val().bytes().cmp(b.val().bytes()),
            (LiteralView::NatVal(_), LiteralView::StrVal(_)) => std::cmp::Ordering::Less,
            (LiteralView::StrVal(_), LiteralView::NatVal(_)) => std::cmp::Ordering::Greater,
        },
        (DiscrKeyView::Fvar(a), DiscrKeyView::Fvar(b)) => {
            name_quick_cmp(a.field0(), b.field0()).then_with(|| nat_cmp_ref(a.field1(), b.field1()))
        }
        (DiscrKeyView::Const(a), DiscrKeyView::Const(b)) => {
            name_quick_cmp(a.field0(), b.field0()).then_with(|| nat_cmp_ref(a.field1(), b.field1()))
        }
        (DiscrKeyView::Proj(a), DiscrKeyView::Proj(b)) => {
            name_quick_cmp(a.field0(), b.field0())
                .then_with(|| nat_cmp_ref(a.field1(), b.field1()))
                .then_with(|| nat_cmp_ref(a.field2(), b.field2()))
        }
        _ => std::cmp::Ordering::Equal,
    }
}

#[inline]
pub(in crate::elab::lean_meta) fn key_eq_typed(a: Ref<lean_rt::views::DiscrKey>, b: Ref<lean_rt::views::DiscrKey>) -> bool {
    use lean_rt::views::{DiscrKeyView, LiteralView};
    if a.same(b) { return true; }
    if a.obj_tag() != b.obj_tag() { return false; }
    match (a.view(), b.view()) {
        (DiscrKeyView::Const(a), DiscrKeyView::Const(b)) => nat_eq_ref(a.field1(), b.field1()) && a.field0().eq(b.field0()),
        (DiscrKeyView::Fvar(a), DiscrKeyView::Fvar(b)) => nat_eq_ref(a.field1(), b.field1()) && a.field0().eq(b.field0()),
        (DiscrKeyView::Proj(a), DiscrKeyView::Proj(b)) => {
            nat_eq_ref(a.field2(), b.field2()) && nat_eq_ref(a.field1(), b.field1()) && a.field0().eq(b.field0())
        }
        (DiscrKeyView::Lit(a), DiscrKeyView::Lit(b)) => match (a.field0().view(), b.field0().view()) {
            (LiteralView::NatVal(a), LiteralView::NatVal(b)) => nat_eq_ref(a.val(), b.val()),
            (LiteralView::StrVal(a), LiteralView::StrVal(b)) => a.val().bytes() == b.val().bytes(),
            _ => false,
        },
        _ => true,
    }
}

pub(in crate::elab::lean_meta) fn key_lt_typed(a: Ref<lean_rt::views::DiscrKey>, b: Ref<lean_rt::views::DiscrKey>) -> bool {
    key_cmp_typed(a, b).is_lt()
}

lean_rt::prim! {
    /// `Array.binSearchAux` over a trie node's children `(as) (k) (lo) (hi)`.
    fn find_key[C: Core](rt: H<C>) for lean_rt::overrides::ArrayBinSearchAuxAtredArg2 => (children, k, lo, hi) -> Obj<Opt<Prod<DiscrKey, DiscrTrie<Any>>>> {
        let (Some(lo_index), Some(hi_index)) = (lo.borrow().small(), hi.borrow().small()) else {
            return rt.fallback_fn((children, k, lo, hi));
        };
        let key = k.fst();
        let found = children.bin_search(lo_index, hi_index, |entry| {
            key_cmp_typed(entry.fst(), key)
        });
        Ok(match found { Some(entry) => Obj::some(entry.to_owned()), None => Obj::none() })
    }
}

#[derive(Default)]
pub(in crate::elab::lean_meta) struct ImportedPaths;

impl ImportedPaths {
    pub(in crate::elab::lean_meta) fn release_unused(&mut self) {}
}

fn leaf<T>(value: Ref<T>) -> Obj<DiscrTrie<T>> {
    Obj::<DiscrTrie<T>>::node(Obj::array_of([value.to_owned()].into_iter()), Obj::array_of(std::iter::empty()))
}

fn create<C: Core, V: Value>(_rt: &mut Rt<H<C>>, keys: Ref<Array<DiscrKey>>, value: Ref<V::Lean>, start: usize) -> Obj<DiscrTrie<V::Lean>> {
    Obj::<DiscrTrie<V::Lean>>::suffix(keys.to_owned(), Obj::<Nat>::of_u64(start as u64), value.to_owned())
}

/// Force a `DiscrTrie` to a `chain` or `node`, matching Lean 4.37's `Trie.force`.
fn force_trie<C: Core, V: Value>(rt: &mut Rt<H<C>>, node: Obj<DiscrTrie<V::Lean>>) -> R<Obj<DiscrTrie<V::Lean>>> {
    let mut node = V::resolve(rt, node)?;
    loop {
        match node.borrow().try_concrete().expect("a concrete trie node") {
            lean_rt::containers::ConcreteDiscrTrie::Chain { .. }
            | lean_rt::containers::ConcreteDiscrTrie::Node { .. } => return Ok(node),
            lean_rt::containers::ConcreteDiscrTrie::Lazy { t } => {
                let forced = lean_rt::prims::sys::thunk_force(rt, t)?
                    .downcast::<DiscrTrie<V::Lean>>()
                    .map_err(lean_rt::interp::Trap)?;
                node = V::resolve(rt, forced)?;
            }
            lean_rt::containers::ConcreteDiscrTrie::Suffix { keys, i, v } => {
                let idx = i.to_machine::<usize>().unwrap_or(usize::MAX);
                return Ok(if idx < keys.len() {
                    let k = keys.get(idx).expect("a suffix key").to_owned();
                    let rest = Obj::<DiscrTrie<V::Lean>>::suffix(
                        keys.to_owned(),
                        Obj::<Nat>::of_u64((idx + 1) as u64),
                        v.to_owned(),
                    );
                    Obj::<DiscrTrie<V::Lean>>::chain(k, rest)
                } else {
                    leaf(v)
                });
            }
        }
    }
}

fn insert<C: Core, V: Value>(rt: &mut Rt<H<C>>, keys: Ref<Array<DiscrKey>>, value: Ref<V::Lean>, i: usize, node: Obj<DiscrTrie<V::Lean>>) -> R<Obj<DiscrTrie<V::Lean>>> {
    let node = force_trie::<C, V>(rt, node)?;
    match node.into_mut() {
        lean::DiscrTrieMut::Chain(c) => {
            if i < keys.len() {
                let key = keys.get(i).expect("a key");
                let same = match c.get().try_concrete().expect("a concrete chain") {
                    lean_rt::containers::ConcreteDiscrTrie::Chain { key: ck, .. } => {
                        !key_lt_typed(ck, key) && !key_lt_typed(key, ck)
                    }
                    _ => unreachable!(),
                };
                if same {
                    let c = c.try_update_child(|child| insert::<C, V>(rt, keys, value, i + 1, child))?;
                    return Ok(c.into_obj());
                }
                let (ck, cchild) = match c.get().try_concrete().expect("a concrete chain") {
                    lean_rt::containers::ConcreteDiscrTrie::Chain { key, child } => (key.to_owned(), child.to_owned()),
                    _ => unreachable!(),
                };
                drop(c);
                let before = key_lt_typed(key, ck.borrow());
                let existing = Obj::<Prod<DiscrKey, DiscrTrie<V::Lean>>>::pair(ck, cchild);
                let added = Obj::<Prod<DiscrKey, DiscrTrie<V::Lean>>>::pair(key.to_owned(), create::<C, V>(rt, keys, value, i + 1));
                let pair = if before { [added, existing] } else { [existing, added] };
                Ok(Obj::<DiscrTrie<V::Lean>>::node(Obj::empty(), Obj::array_of(pair.into_iter())))
            } else {
                let (ck, cchild) = match c.get().try_concrete().expect("a concrete chain") {
                    lean_rt::containers::ConcreteDiscrTrie::Chain { key, child } => (key.to_owned(), child.to_owned()),
                    _ => unreachable!(),
                };
                drop(c);
                let existing = Obj::<Prod<DiscrKey, DiscrTrie<V::Lean>>>::pair(ck, cchild);
                Ok(Obj::<DiscrTrie<V::Lean>>::node(Obj::array_of([value.to_owned()].into_iter()), Obj::array_of([existing].into_iter())))
            }
        }
        lean::DiscrTrieMut::Node(mut node) => {
            if i >= keys.len() {
                let mut values = node.replace_vs(Obj::empty());
                let mut found = None;
                for (j, old) in values.borrow().iter().enumerate() {
                    if V::eq(rt, value, old)? { found = Some(j); break; }
                }
                values = if let Some(j) = found { values.set(j, value.to_owned()) } else { values.push(value.to_owned()) };
                node.set_vs(values);
            } else {
                let key = keys.get(i).expect("a key");
                let mut children = node.replace_children(Obj::empty());
                let (mut lo, mut hi) = (0, children.borrow().len());
                let mut found = None;
                while lo < hi {
                    let mid = lo + (hi - lo) / 2;
                    let other = children.borrow().get(mid).expect("a child").fst();
                    if key_lt_typed(other, key) { lo = mid + 1; }
                    else if key_lt_typed(key, other) { hi = mid; }
                    else { found = Some(mid); break; }
                }
                if let Some(j) = found {
                    children = children.try_update(j, |pair| {
                        let mut pair = pair.into_mut().try_update_snd(|child| insert::<C, V>(rt, keys, value, i + 1, child))?;
                        pair.set_fst(key.to_owned());
                        Ok(pair.into_obj())
                    })?;
                } else {
                    let pair = Obj::<Prod<DiscrKey, DiscrTrie<V::Lean>>>::pair(key.to_owned(), create::<C, V>(rt, keys, value, i + 1));
                    children = children.insert(lo, pair);
                }
                node.set_children(children);
            }
            Ok(node.into_obj())
        }
        lean::DiscrTrieMut::Lazy(_) | lean::DiscrTrieMut::Suffix(_) => unreachable!("force_trie yields chain or node"),
    }
}

macro_rules! insert_prim {
    ($name:ident, $value:ty, $marker:ty, $sig:ident) => {
        lean_rt::prim! {
            /// `insertAux (keys) (v) (i) (node)`, specialized to one value type.
            fn $name[C: Core](rt: H<C>) for lean_rt::overrides::$sig => (keys, value, i, node) -> Obj<DiscrTrie<$value>> {
                insert::<C, $marker>(rt, keys.borrow(), value.borrow(), i.to_machine::<usize>().unwrap_or(usize::MAX), node)
            }
        }
    };
}
insert_prim!(insert_theorem, lean::MetaSimpTheorem, SimpTheorem, DiscrTreeInsertAuxSimpTheorem);
insert_prim!(insert_simproc, lean::MetaSimpSimprocEntry, Simproc, DiscrTreeInsertAuxSimproc);
insert_prim!(insert_instance, lean::MetaInstanceEntry, InstanceEntry, DiscrTreeInsertAuxInstance);

lean_rt::prim! {
    fn key_lt_prim[C: Core](rt: H<C>) for lean_rt::overrides::DiscrTreeKeyLt => (a, b) -> bool {
        Ok(key_lt_typed(a, b))
    }
}

pub(super) fn register<C: Core>(rt: &mut Rt<H<C>>) {
    rt.over_sig(insert_instance::<C>());
    rt.over_sig(insert_theorem::<C>());
    rt.over_sig(insert_simproc::<C>());
    rt.over_sig(find_key::<C>());
    rt.over_sig(key_lt_prim::<C>());
    map::register(rt);
    lazy::register(rt);
    summary::register(rt);
}

#[cfg(test)]
mod tests;
