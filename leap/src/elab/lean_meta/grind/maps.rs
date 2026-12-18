//! Grind's persistent origin maps. Origin equality and hashing use its name, across all four constructors.
#![forbid(unsafe_code)]
use super::*;
use super::super::phm::{self, Keys};
use lean_rt::view::{Array, Bool, List, Opt, Prod};
use lean_rt::views::{GrindEMatchTheorem, GrindOrigin, GrindOriginView, GrindTheorems, HeadIndexView, Name, PhmEntry, PhmEntryMut, PhmEntryView, PhmNode, PhmNodeMut, PhmNodeView};
use std::convert::Infallible;

type Theorem = GrindEMatchTheorem;
type State = GrindTheorems<Theorem>;
type TheoremList = List<Theorem>;

struct Origins;
impl Origins {
    fn name(key: Ref<GrindOrigin>) -> Ref<Name> {
        match key.view() {
            GrindOriginView::Decl(v) => v.decl_name(),
            GrindOriginView::Fvar(v) => v.fvar_id(),
            GrindOriginView::Stx(v) => v.id_(),
            GrindOriginView::Local(v) => v.id_(),
        }
    }
}
impl Keys<GrindOrigin> for Origins {
    type Error = Infallible;
    fn hash(&mut self, key: Ref<GrindOrigin>) -> Result<u64, Self::Error> { Ok(Self::name(key).hash()) }
    fn equal(&mut self, key: Ref<GrindOrigin>, other: Ref<GrindOrigin>) -> Result<bool, Self::Error> {
        Ok(Self::name(key).eq(Self::name(other)))
    }
}

macro_rules! insert_prim {
    ($name:ident, $sig:ident) => {
        lean_rt::prim! {
            /// `PersistentHashMap.insertAux` of a theorem set's origin map.
            fn $name[C: Core](rt: H<C>) for lean_rt::overrides::$sig => (node, hash, depth, key, value) -> Obj<PhmNode<GrindOrigin, Any>> {
                Ok(phm::phm_insert(&mut Origins, node, hash as u64, depth as u64, key, value).unwrap())
            }
        }
    };
}
insert_prim!(insert_add_entry, GrindOriginInsertAddEntry);
insert_prim!(insert_activate, GrindOriginInsertActivate);

struct Names;
impl Keys<Name> for Names {
    type Error = Infallible;
    fn hash(&mut self, key: Ref<Name>) -> Result<u64, Self::Error> { Ok(key.hash()) }
    fn equal(&mut self, key: Ref<Name>, other: Ref<Name>) -> Result<bool, Self::Error> { Ok(key.eq(other)) }
}

macro_rules! theorem_insert_prim {
    ($name:ident, $sig:ident) => {
        lean_rt::prim! {
            /// `Theorems.insert` for Lean's E-matching theorem instance: consume its first symbol, restore its
            /// origin, and prepend it to both indexes. Map shapes and list order follow the persistent-map API.
            fn $name[C: Core](rt: H<C>) for lean_rt::overrides::$sig => (state, theorem) -> Obj<State> {
                theorem_insert_in(rt, state, theorem)
            }
        }
    };
}
theorem_insert_prim!(theorem_insert_add_entry, GrindTheoremsInsertAddEntry);
theorem_insert_prim!(theorem_insert_activate, GrindTheoremsInsertActivate);

/// Prepend `elem` onto the `TheoremList` bound to `key` in a `PersistentHashMap` in a single traversal,
/// producing the exact same node layout as `find?` + `insert`.
fn phm_prepend_theorem<K, S: Keys<K, Error = Infallible>>(
    keys: &mut S,
    node: Obj<PhmNode<K, TheoremList>>,
    hash: u64,
    depth: u64,
    key: Obj<K>,
    elem: Obj<Theorem>,
) -> Obj<PhmNode<K, TheoremList>> {
    match node.into_mut() {
        PhmNodeMut::Collision(mut c) => {
            let (mut ks, mut vs) = (c.replace_ks(Obj::empty()), c.replace_vs(Obj::empty()));
            let n = ks.borrow().len();
            let mut i = 0;
            while i < n && !keys.equal(key.borrow(), ks.borrow().get(i).expect("a key")).unwrap() {
                i += 1;
            }
            if i < n {
                ks.put(i, key);
                vs.update(i, |old| Obj::<TheoremList>::cons(elem, old));
            } else {
                ks = ks.push(key);
                vs = vs.push(Obj::<TheoremList>::cons(elem, Obj::list_of(std::iter::empty())));
            }
            let size = ks.borrow().len();
            if depth >= 7 || size < 4 {
                c.set_ks(ks);
                c.set_vs(vs);
                return c.into_obj();
            }
            drop(c);
            let mut root = Obj::<PhmNode<K, TheoremList>>::entries(Obj::array_of(
                (0..32).map(|_| Obj::<PhmEntry<K, TheoremList, PhmNode<K, TheoremList>>>::null()),
            ));
            for (k, v) in ks.borrow().iter().zip(vs.borrow().iter()) {
                let h = keys.hash(k).unwrap() >> (5 * (depth - 1));
                root = phm::phm_insert(keys, root, h, depth, k.to_owned(), v.to_owned()).unwrap();
            }
            root
        }
        PhmNodeMut::Entries(mut e) => {
            let i = (hash & 31) as usize;
            e.update_es(|mut entries| {
                entries.update(i, |entry| {
                    let is_collision = match entry.borrow().view() {
                        PhmEntryView::Entry(old) => !keys.equal(key.borrow(), old.key()).unwrap(),
                        _ => false,
                    };
                    if is_collision {
                        let PhmEntryView::Entry(old) = entry.borrow().view() else { unreachable!("an entry") };
                        let (old_key, old_val) = (old.key().to_owned(), old.val().to_owned());
                        drop(entry);
                        let new_val = Obj::<TheoremList>::cons(elem, Obj::list_of(std::iter::empty()));
                        let collision = Obj::<PhmNode<K, TheoremList>>::collision(
                            Obj::array_of([old_key, key].into_iter()),
                            Obj::array_of([old_val, new_val].into_iter()),
                        );
                        return Obj::<PhmEntry<K, TheoremList, PhmNode<K, TheoremList>>>::ref_(collision);
                    }
                    match entry.into_mut() {
                        PhmEntryMut::Null => {
                            let new_val = Obj::<TheoremList>::cons(elem, Obj::list_of(std::iter::empty()));
                            Obj::<PhmEntry<K, TheoremList, PhmNode<K, TheoremList>>>::entry(key, new_val)
                        }
                        PhmEntryMut::Ref(mut r) => {
                            r.update_node(|n| phm_prepend_theorem(keys, n, hash >> 5, depth + 1, key, elem));
                            r.into_obj()
                        }
                        PhmEntryMut::Entry(mut x) => {
                            x.set_key(key);
                            x.update_val(|old| Obj::<TheoremList>::cons(elem, old));
                            x.into_obj()
                        }
                    }
                });
                entries
            });
            e.into_obj()
        }
    }
}

#[inline]
fn erased_slot_empty(erased: Ref<'_, PhmNode<GrindOrigin, Any>>, hash: u64) -> bool {
    match erased.view() {
        PhmNodeView::Entries(n) => matches!(
            n.es().get((hash & 31) as usize).expect("32 entries").view(),
            PhmEntryView::Null
        ),
        PhmNodeView::Collision(_) => false,
    }
}

fn theorem_insert_in<C: Core>(rt: &mut Rt<H<C>>, state: Obj<State>, theorem: Obj<Theorem>) -> R<Obj<State>> {
    let Some((symbol, tail)) = theorem.borrow().symbols().uncons() else { return rt.fallback_fn((state, theorem)); };
    let HeadIndexView::Const(v) = symbol.view() else { return rt.fallback_fn((state, theorem)); };
    let name = v.const_name().to_owned();
    let tail = tail.to_owned();
    let full_theorem = theorem.clone();
    let mut theorem = theorem.into_mut();
    theorem.set_symbols(tail);
    let theorem = theorem.into_obj();
    let origin = theorem.borrow().origin().to_owned();
    let hash = name.borrow().hash();
    let origin_hash = Origins.hash(origin.borrow()).unwrap();
    let skip_erase = erased_slot_empty(state.borrow().erased(), origin_hash);
    let mut state = state.into_mut();
    state.update_origins(|origins| phm::phm_insert(&mut Origins, origins, origin_hash, 1, origin.clone(), Obj::scalar(0)).unwrap());
    if !skip_erase {
        state.update_erased(|erased| phm::phm_erase(&mut Origins, erased, origin_hash, origin.borrow()).unwrap());
    }
    state.update_omap(|omap| phm_prepend_theorem(&mut Origins, omap, origin_hash, 1, origin, full_theorem));
    state.update_smap(|smap| phm_prepend_theorem(&mut Names, smap, hash, 1, name, theorem));
    Ok(state.into_obj())
}

/// Imported theorem arrays are scanned in import order, including later entries shadowed by a
/// partially activated theorem reinserted into the first element.
fn retrieve_in<T>(states: Ref<Array<GrindTheorems<T>>>, name: Ref<Name>) -> Obj<Opt<Prod<List<T>, Array<GrindTheorems<T>>>>> {
    let hash = name.hash();
    let mut result = Vec::new();
    let mut updated = states.to_owned();
    for (i, state) in states.iter().enumerate() {
        let smap = state.smap();
        if let Some((_, list)) = phm::phm_find(smap, hash, |key| Names.equal(name, key)).unwrap() {
            result.extend(list.iter().map(Ref::to_owned));
            let smap = phm::phm_erase(&mut Names, smap.to_owned(), hash, name).unwrap();
            let mut state = state.to_owned().into_mut();
            state.set_smap(smap);
            updated.put(i, state.into_obj());
        }
    }
    if result.is_empty() { return Obj::none(); }
    Obj::some(Obj::pair(Obj::list_of(result.into_iter()), updated))
}

fn is_erased_in<T>(states: Ref<Array<GrindTheorems<T>>>, origin: Ref<GrindOrigin>) -> bool {
    let hash = Origins.hash(origin).unwrap();
    states.iter().any(|state| phm::phm_find(state.erased(), hash, |key| Origins.equal(origin, key)).unwrap().is_some())
}

lean_rt::prim! {
    fn retrieve[C: Core](rt: H<C>) for lean_rt::overrides::GrindTheoremsArrayRetrieve => (_ty, states, name) -> Obj<Opt<Prod<List<Any>, Array<GrindTheorems<Any>>>>> {
        Ok(retrieve_in(states.borrow(), name.borrow()))
    }
}

lean_rt::prim! {
    fn retrieve_reduced[C: Core](rt: H<C>) for lean_rt::overrides::GrindTheoremsArrayRetrieveredArg => (states, name) -> Obj<Opt<Prod<List<Any>, Array<GrindTheorems<Any>>>>> {
        Ok(retrieve_in(states.borrow(), name.borrow()))
    }
}

lean_rt::prim! {
    fn is_erased[C: Core](rt: H<C>) for lean_rt::overrides::GrindTheoremsArrayIsErased => (_ty, states, origin) -> bool {
        Ok(is_erased_in(states, origin))
    }
}

lean_rt::prim! {
    fn is_erased_reduced[C: Core](rt: H<C>) for lean_rt::overrides::GrindTheoremsArrayIsErasedredArg => (states, origin) -> bool {
        Ok(is_erased_in(states, origin))
    }
}

lean_rt::prim! {
    fn is_erased_boxed[C: Core](rt: H<C>) for lean_rt::overrides::GrindTheoremsArrayIsErasedboxed => (_ty, states, origin) -> Obj {
        Ok(Obj::<Bool>::bool_of(is_erased_in(states.borrow(), origin.borrow())).erase())
    }
}

lean_rt::prim! {
    fn is_erased_boxed_reduced[C: Core](rt: H<C>) for lean_rt::overrides::GrindTheoremsArrayIsErasedredArgboxed => (states, origin) -> Obj {
        Ok(Obj::<Bool>::bool_of(is_erased_in(states.borrow(), origin.borrow())).erase())
    }
}

pub(super) fn register<C: Core>(rt: &mut Rt<H<C>>) {
    rt.over_sig(insert_add_entry::<C>());
    rt.over_sig(insert_activate::<C>());
    rt.over_sig(theorem_insert_add_entry::<C>());
    rt.over_sig(theorem_insert_activate::<C>());
    rt.over_sig(retrieve::<C>());
    rt.over_sig(retrieve_reduced::<C>());
    rt.over_sig(is_erased::<C>());
    rt.over_sig(is_erased_reduced::<C>());
    rt.over_sig(is_erased_boxed::<C>());
    rt.over_sig(is_erased_boxed_reduced::<C>());
}

#[cfg(test)]
mod tests;
