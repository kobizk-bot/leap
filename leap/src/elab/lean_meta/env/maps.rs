//! Name-keyed staged maps: imported hash buckets and a persistent map of local entries.
#![forbid(unsafe_code)]
use super::*;
use lean_rt::name::{eq as name_eq, eq_any as name_eq_any, hash as name_hash, hash_any as name_hash_any};
use lean_rt::view::Array;
use lean_rt::views::{AssocList, AssocListMut, AssocListView, HashMapRaw, SMap};

const CONTAINS: &str = "Lean.SMap.contains._at_.Lean.isClass.spec_0";
const FIND: [&str; 2] = [
    "Lean.SMap.find?._at_.Lean.ScopedEnvExtension.ScopedEntries.insert.spec_0",
    "Lean.SMap.find?._at_.Lean.Compiler.LCNF.Simp.ConstantFold.applyFolders.spec_0",
];

#[inline]
fn imported<'a>(map: Ref<'a, lean::HashMapRaw<lean::Name, Any>>, key: Ref<'_>, hash: u64) -> Option<Ref<'a>> {
    let buckets = map.buckets();
    let fold = hash ^ (hash >> 32);
    let index = ((fold ^ (fold >> 16)) as usize) & (buckets.len() - 1);
    let Some(mut list) = buckets.get(index) else { return None };
    while let lean::AssocListView::Cons(c) = list.view() {
        if name_eq_any(c.key().erase(), key) { return Some(c.value()); }
        list = c.tail();
    }
    None
}

#[inline]
fn local<'a>(map: Ref<'a, lean::PersistentHashMap<lean::Name, Any>>, key: Ref<'_>, hash: u64) -> Option<Ref<'a>> {
    super::super::phm::phm_find(map, hash, |other| Ok::<_, std::convert::Infallible>(name_eq_any(key, other.erase())))
        .unwrap().map(|(_, value)| value)
}

#[inline]
fn lookup<'a>(map: Ref<'a, lean::SMap<lean::Name, Any>>, key: Ref<'_>) -> Option<Ref<'a>> {
    let hash = name_hash_any(key);
    if map.field0() {
        imported(map.field1(), key, hash)
    } else {
        local(map.field2(), key, hash).or_else(|| imported(map.field1(), key, hash))
    }
}

/// Lean's class queries read the state of this environment, including local extension versions: `f` of the entry for
/// `name` in map `map` (0: classes, 1: out-level parameters) of the class extension's state in `env` (both borrowed).
fn class_entry<C: Core, T>(
    rt: &mut Rt<H<C>>,
    env: Ref<'_>,
    name: Ref<'_>,
    map: usize,
    f: impl FnOnce(Option<Ref<'_>>) -> T,
) -> R<Option<T>> {
    let checked = super::Env::resolve(rt, env)?;
    if !checked.engine() {
        return Ok(None);
    }
    let p = match rt.host.exts.class_extension {
        Some(p) => p,
        None => {
            let f = rt.find_str("Lean.classExtension").expect("class extension");
            let p = rt.call_values(f, Vec::new())?.persist();
            rt.host.exts.class_extension = Some(p);
            p
        }
    };
    let mode = p.field(0).field(2);
    super::with_simple_state(rt, p, checked, mode, |s| {
        let smap = s.field(map).downcast::<lean::SMap<lean::Name, Any>>().map_err(Trap)?;
        Ok(Some(f(lookup(smap, name))))
    })
}

/// An entry's positions, an `Option`.
fn positions(value: Option<Ref<'_>>) -> Obj {
    value.map_or_else(|| Obj::scalar(0), |value| some_obj(value.to_owned()))
}

/// Whether an entry has out-parameters.
fn has_out(value: Option<Ref<'_>>) -> bool {
    value.is_some_and(|value| value.array_size() != 0)
}


/// Whether `name` is a registered type class in `env` (`None` when `env` is not an engine environment).
pub(in crate::elab::lean_meta) fn is_class_in_env<C: Core>(
    rt: &mut Rt<H<C>>,
    env: Ref<'_>,
    name: Ref<'_, lean::Name>,
) -> R<Option<bool>> {
    class_entry(rt, env, name.erase(), 0, |v| v.is_some())
}

lean_rt::prim! {
    /// `isClass (env) (n : @&)`.
    fn is_class[C: Core](rt: H<C>, env: Obj, name: Ref) -> bool {
        match class_entry(rt, env.borrow(), name, 0, |v| v.is_some())? {
            Some(v) => Ok(v),
            None => rt.fallback_fn((env, name)),
        }
    }
}
lean_rt::prim! {
    fn is_class_boxed[C: Core](rt: H<C>, env: Obj, name: Obj) -> Obj {
        match class_entry(rt, env.borrow(), name.borrow(), 0, |v| Obj::scalar(v.is_some() as usize))? {
            Some(v) => Ok(v),
            None => rt.fallback_fn((env, name)),
        }
    }
}
lean_rt::prim! {
    /// `getOutParamPositions? (env) (n : @&)`.
    fn out_params[C: Core](rt: H<C>, env: Obj, name: Ref) -> Obj {
        match class_entry(rt, env.borrow(), name, 0, positions)? {
            Some(v) => Ok(v),
            None => rt.fallback_fn((env, name)),
        }
    }
}
lean_rt::prim! {
    /// `getOutLevelParamPositions? (env) (n : @&)`.
    fn out_level_params[C: Core](rt: H<C>, env: Obj, name: Ref) -> Obj {
        match class_entry(rt, env.borrow(), name, 1, positions)? {
            Some(v) => Ok(v),
            None => rt.fallback_fn((env, name)),
        }
    }
}
lean_rt::prim! {
    /// `hasOutParams (env) (n : @&)`.
    fn has_out_params[C: Core](rt: H<C>, env: Obj, name: Ref) -> bool {
        match class_entry(rt, env.borrow(), name, 0, has_out)? {
            Some(v) => Ok(v),
            None => rt.fallback_fn((env, name)),
        }
    }
}
lean_rt::prim! {
    fn has_out_params_boxed[C: Core](rt: H<C>, env: Obj, name: Obj) -> Obj {
        match class_entry(rt, env.borrow(), name.borrow(), 0, |v| Obj::scalar(has_out(v) as usize))? {
            Some(v) => Ok(v),
            None => rt.fallback_fn((env, name)),
        }
    }
}

// Lean shares a specialization among all `Name`-keyed maps: `find` and `contains` also get the engine's constant map
// (`Kernel.Environment.constants`), which the constant map's own lookups serve.
fn find<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    if constants_arg_index(rt, a).is_some() {
        return smap_find(rt, a);
    }
    let n = a.len();
    let Some([map, key]) = rt.object_args(a, [n - 2, n - 1]) else {
        return rt.fallback(a);
    };
    let map = map.downcast::<lean::SMap<lean::Name, Any>>().map_err(Trap)?;
    Ok(positions(lookup(map, key)).into_raw() as u64)
}

fn contains<C: Core, const BOXED: bool>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    if constants_arg_index(rt, a).is_some() {
        return smap_contains(rt, a);
    }
    let n = a.len();
    let Some([map, key]) = rt.object_args(a, [n - 2, n - 1]) else {
        return rt.fallback(a);
    };
    let map = map.downcast::<lean::SMap<lean::Name, Any>>().map_err(Trap)?;
    let hash = name_hash_any(key);
    let found = imported(map.field1(), key, hash).is_some()
        || (!map.field0() && local(map.field2(), key, hash).is_some());
    Ok(if BOXED { Obj::scalar(found as usize).into_raw() as u64 } else { found as u64 })
}

lean_rt::prim! {
    /// `getAliases (env) (a : @&) (skipProtected)`.
    fn get_aliases[C: Core](rt: H<C>, _env: Obj, name: Ref, skip_protected: u8) -> Obj {
        Ok(aliases(rt, name, skip_protected & 1 != 0))
    }
}
lean_rt::prim! {
    fn get_aliases_boxed[C: Core](rt: H<C>, _env: Obj, name: Obj, skip_protected: Obj) -> Obj {
        Ok(aliases(rt, name.borrow(), skip_protected.borrow().unbox() != 0))
    }
}

/// The aliases of `name` (borrowed), a `List Name`.
fn aliases<C: Core>(rt: &mut Rt<H<C>>, name: Ref<'_>, skip_protected: bool) -> Obj {
    let key = super::super::syntax::native_name_ref(&mut rt.host, name);
    let targets: Vec<crate::name::Name> = {
        let info = rt.elab().m.info();
        info.alias_targets(key).into_iter().filter(|t| !skip_protected || !info.protected.contains(t)).collect()
    };
    let mut list = Obj::scalar(0);
    for t in targets.into_iter().rev() {
        let head = super::super::syntax::lean_name_owned(&mut rt.host, t).erase();
        list = Obj::ctor(1, [head, list], 0);
    }
    list
}


#[inline(always)]
fn bucket_index(hash: u64, len: usize) -> usize {
    let fold = hash ^ (hash >> 32);
    ((fold ^ (fold >> 16)) as usize) & (len - 1)
}

fn assoc_contains(mut list: Ref<'_, AssocList<lean::Name, Any>>, key: Ref<'_, lean::Name>) -> bool {
    while let AssocListView::Cons(c) = list.view() {
        if name_eq(c.key(), key) { return true; }
        list = c.tail();
    }
    false
}

fn assoc_replace(
    list: Obj<AssocList<lean::Name, Any>>,
    key: Obj<lean::Name>,
    value: Obj<Any>,
) -> Obj<AssocList<lean::Name, Any>> {
    match list.into_mut() {
        AssocListMut::Nil => Obj::<AssocList<lean::Name, Any>>::nil(),
        AssocListMut::Cons(mut c) => {
            let matched = match c.get().view() {
                AssocListView::Cons(v) => name_eq(v.key(), key.borrow()),
                AssocListView::Nil => unreachable!("AssocListMut::Cons"),
            };
            if matched {
                c.set_key(key);
                c.set_value(value);
            } else {
                c.update_tail(|tail| assoc_replace(tail, key, value));
            }
            c.into_obj()
        }
    }
}

/// `Std.DHashMap.Internal.Raw₀.expand` for `Name` keys, reusing exclusive `AssocList.cons` cells in place.
fn hashmap_expand_name(mut source: Obj<Array<AssocList<lean::Name, Any>>>) -> Obj<Array<AssocList<lean::Name, Any>>> {
    let old_len = source.borrow().len();
    let new_len = old_len * 2;
    let mut target = Obj::array_of((0..new_len).map(|_| Obj::<AssocList<lean::Name, Any>>::nil()));
    for i in 0..old_len {
        let mut es = source.replace(i, Obj::<AssocList<lean::Name, Any>>::nil());
        while let AssocListMut::Cons(mut c) = es.into_mut() {
            let tail = c.replace_tail(Obj::<AssocList<lean::Name, Any>>::nil());
            let hash = match c.get().view() {
                AssocListView::Cons(v) => name_hash(v.key()),
                AssocListView::Nil => unreachable!("AssocListMut::Cons"),
            };
            let idx = bucket_index(hash, new_len);
            target.update(idx, |bkt| {
                c.set_tail(bkt);
                c.into_obj()
            });
            es = tail;
        }
    }
    target
}

/// `Std.DHashMap.Internal.Raw₀.insert` for `Name` keys, mutating in place when exclusive.
fn hashmap_raw_insert_name(
    map: Obj<HashMapRaw<lean::Name, Any>>,
    key: Obj<lean::Name>,
    value: Obj<Any>,
) -> Obj<HashMapRaw<lean::Name, Any>> {
    let old_size = map.borrow().size().to_machine::<usize>().expect("HashMapRaw size");
    let len = map.borrow().buckets().len();
    let idx = bucket_index(name_hash(key.borrow()), len);
    let exists = assoc_contains(map.borrow().buckets().get(idx).expect("a bucket"), key.borrow());
    let mut map = map.into_mut();
    if exists {
        map.update_buckets(|mut buckets| {
            buckets.update(idx, |bkt| assoc_replace(bkt, key, value));
            buckets
        });
        return map.into_obj();
    }
    let new_size = old_size + 1;
    map.set_size(Obj::small(new_size));
    map.update_buckets(|mut buckets| {
        buckets.update(idx, |bkt| Obj::<AssocList<lean::Name, Any>>::cons(key, value, bkt));
        if (new_size * 4) / 3 > len {
            hashmap_expand_name(buckets)
        } else {
            buckets
        }
    });
    map.into_obj()
}

struct NameKeys;
impl super::super::phm::Keys<lean::Name> for NameKeys {
    type Error = std::convert::Infallible;
    fn hash(&mut self, key: Ref<'_, lean::Name>) -> Result<u64, Self::Error> { Ok(name_hash(key)) }
    fn equal(&mut self, a: Ref<'_, lean::Name>, b: Ref<'_, lean::Name>) -> Result<bool, Self::Error> { Ok(name_eq(a, b)) }
}

/// `Lean.SMap.insert` for `Name`-keyed staged maps (`stage₁` HashMap or `stage₂` PersistentHashMap).
fn smap_insert_name(
    map: Obj<SMap<lean::Name, Any>>,
    key: Obj<lean::Name>,
    value: Obj<Any>,
) -> Obj<SMap<lean::Name, Any>> {
    let stage1 = map.borrow().field0();
    let mut map = map.into_mut();
    if stage1 {
        map.update_field1(|m1| hashmap_raw_insert_name(m1, key, value));
    } else {
        let hash = name_hash(key.borrow());
        map.update_field2(|m2| {
            let Ok(m2) = super::super::phm::phm_insert(&mut NameKeys, m2, hash, 1, key, value);
            m2
        });
    }
    map.into_obj()
}

const PA_INIT_SHIFT: usize = 5;
const PA_BRANCHING: usize = 1 << PA_INIT_SHIFT;
const PA_TOO_BIG: usize = 1usize << 61;

fn parray_mk_new_path(shift: usize, a: Obj<Array<Any>>) -> Obj<lean::PersistentArrayNode<Any>> {
    if shift == 0 {
        Obj::<lean::PersistentArrayNode<Any>>::leaf(a)
    } else {
        let child = parray_mk_new_path(shift - PA_INIT_SHIFT, a);
        Obj::<lean::PersistentArrayNode<Any>>::node(Obj::array_of([child].into_iter()))
    }
}

fn parray_insert_new_leaf(
    node: Obj<lean::PersistentArrayNode<Any>>,
    i: usize,
    shift: usize,
    a: Obj<Array<Any>>,
) -> Obj<lean::PersistentArrayNode<Any>> {
    match node.into_mut() {
        lean::PersistentArrayNodeMut::Node(mut n) => {
            if i < PA_BRANCHING {
                n.update_cs(|cs| cs.push(Obj::<lean::PersistentArrayNode<Any>>::leaf(a)));
                n.into_obj()
            } else {
                let j = i >> shift;
                let rem = i & ((1usize << shift) - 1);
                let next_shift = shift - PA_INIT_SHIFT;
                let len = match n.get().view() {
                    lean::PersistentArrayNodeView::Node(v) => v.cs().len(),
                    lean::PersistentArrayNodeView::Leaf(_) => unreachable!("PersistentArrayNodeMut::Node"),
                };
                if j < len {
                    n.update_cs(|mut cs| {
                        cs.update(j, |c| parray_insert_new_leaf(c, rem, next_shift, a));
                        cs
                    });
                } else {
                    n.update_cs(|cs| cs.push(parray_mk_new_path(next_shift, a)));
                }
                n.into_obj()
            }
        }
        lean::PersistentArrayNodeMut::Leaf(l) => l.into_obj(),
    }
}

#[inline]
fn parray_singleton(elem: Obj<Any>) -> Obj<lean::PersistentArray<Any>> {
    Obj::<lean::PersistentArray<Any>>::new(
        Obj::<lean::PersistentArrayNode<Any>>::node(Obj::empty()),
        Obj::array_of([elem].into_iter()),
        Obj::small(1),
        PA_INIT_SHIFT,
        Obj::small(0),
    )
}

#[inline]
fn parray_push_ready(v: Ref<'_>) -> bool {
    v.downcast::<lean::PersistentArray<Any>>().ok()
        .and_then(|pa| pa.size().to_machine::<usize>())
        .and_then(|sz| sz.checked_add(1))
        .is_some()
}

/// `Lean.PersistentArray.push`, mutating exclusive arrays and nodes in place.
/// Caller must verify `parray_push_ready(pa.borrow().erase())`.
fn parray_push(pa: Obj<lean::PersistentArray<Any>>, elem: Obj<Any>) -> Obj<lean::PersistentArray<Any>> {
    let old_size = pa.borrow().size().to_machine::<usize>().expect("verified PersistentArray size");
    let new_size = old_size + 1;
    let mut pa = pa.into_mut();
    pa.update_tail(|tail| tail.push(elem));
    pa.set_size(Obj::small(new_size));
    if pa.get().tail().len() < PA_BRANCHING || old_size >= PA_TOO_BIG {
        return pa.into_obj();
    }
    let shift = pa.get().shift();
    let next_shift = shift + PA_INIT_SHIFT;
    let max_in_root = if next_shift < usize::BITS as usize { 1usize << next_shift } else { usize::MAX };
    let full_tail = pa.replace_tail(Obj::empty());
    if new_size <= max_in_root {
        pa.update_root(|root| parray_insert_new_leaf(root, new_size - 1, shift, full_tail));
    } else {
        let old_root = pa.replace_root(Obj::<lean::PersistentArrayNode<Any>>::node(Obj::empty()));
        let new_branch = parray_mk_new_path(shift, full_tail);
        let new_root = Obj::<lean::PersistentArrayNode<Any>>::node(Obj::array_of([old_root, new_branch].into_iter()));
        pa.set_root(new_root);
        pa.set_shift(next_shift);
    }
    pa.set_tail_off(Obj::small(new_size));
    pa.into_obj()
}

fn assoc_push_parray(
    list: Obj<AssocList<lean::Name, Any>>,
    key: Obj<lean::Name>,
    elem: Obj<Any>,
) -> Obj<AssocList<lean::Name, Any>> {
    match list.into_mut() {
        AssocListMut::Nil => Obj::<AssocList<lean::Name, Any>>::nil(),
        AssocListMut::Cons(mut c) => {
            let matched = match c.get().view() {
                AssocListView::Cons(v) => name_eq(v.key(), key.borrow()),
                AssocListView::Nil => unreachable!("AssocListMut::Cons"),
            };
            if matched {
                c.set_key(key);
                c.update_value(|old| {
                    let pa = old.downcast::<lean::PersistentArray<Any>>().expect("verified PersistentArray");
                    parray_push(pa, elem).erase()
                });
            } else {
                c.update_tail(|tail| assoc_push_parray(tail, key, elem));
            }
            c.into_obj()
        }
    }
}

/// Single-pass FBIP `Lean.ScopedEnvExtension.ScopedEntries.insert`: looks up `ns` in the
/// `SMap Name (PArray β)` and pushes `elem` onto its `PArray` in place when exclusive (creating a
/// singleton `PArray` when absent). Returns `Err((scoped, ns, elem))` if any shape assumption fails
/// so the caller can fall back to Lean IR.
pub(super) fn scoped_entries_insert(
    scoped: Obj,
    ns: Obj,
    elem: Obj,
) -> Result<Obj, (Obj, Obj, Obj)> {
    let Ok(ns_typed) = ns.borrow().downcast::<lean::Name>() else {
        return Err((scoped, ns, elem));
    };
    let Ok(map_ref) = scoped.borrow().downcast::<SMap<lean::Name, Any>>() else {
        return Err((scoped, ns, elem));
    };
    let hash = name_hash(ns_typed);
    if map_ref.field0() {
        let m1 = map_ref.field1();
        let Some(old_size) = m1.size().to_machine::<usize>() else {
            return Err((scoped, ns, elem));
        };
        let len = m1.buckets().len();
        if len == 0 || !len.is_power_of_two() {
            return Err((scoped, ns, elem));
        }
        let idx = bucket_index(hash, len);
        let mut cur = m1.buckets().get(idx).expect("a bucket");
        let mut found = false;
        while let AssocListView::Cons(c) = cur.view() {
            if name_eq(c.key(), ns_typed) {
                if !parray_push_ready(c.value()) {
                    return Err((scoped, ns, elem));
                }
                found = true;
                break;
            }
            cur = c.tail();
        }
        let key = ns.downcast::<lean::Name>().expect("verified Name");
        let mut map = scoped.downcast::<SMap<lean::Name, Any>>().expect("verified SMap").into_mut();
        map.update_field1(|m1| {
            let mut m1 = m1.into_mut();
            if found {
                m1.update_buckets(|mut buckets| {
                    buckets.update(idx, |bkt| assoc_push_parray(bkt, key, elem));
                    buckets
                });
            } else {
                let new_size = old_size + 1;
                m1.set_size(Obj::small(new_size));
                let pa = parray_singleton(elem).erase();
                m1.update_buckets(|mut buckets| {
                    buckets.update(idx, |bkt| Obj::<AssocList<lean::Name, Any>>::cons(key, pa, bkt));
                    if (new_size * 4) / 3 > len {
                        hashmap_expand_name(buckets)
                    } else {
                        buckets
                    }
                });
            }
            m1.into_obj()
        });
        Ok(map.into_obj().erase())
    } else {
        let existing = local(map_ref.field2(), ns.borrow(), hash)
            .or_else(|| {
                let m1 = map_ref.field1();
                if m1.buckets().len() == 0 { None } else { imported(m1, ns.borrow(), hash) }
            });
        let next_pa = match existing {
            Some(v) => {
                if !parray_push_ready(v) {
                    return Err((scoped, ns, elem));
                }
                let pa = v.to_owned().downcast::<lean::PersistentArray<Any>>().expect("verified PersistentArray");
                parray_push(pa, elem).erase()
            }
            None => parray_singleton(elem).erase(),
        };
        let key = ns.downcast::<lean::Name>().expect("verified Name");
        let mut map = scoped.downcast::<SMap<lean::Name, Any>>().expect("verified SMap").into_mut();
        map.update_field2(|m2| {
            let Ok(m2) = super::super::phm::phm_insert(&mut NameKeys, m2, hash, 1, key, next_pa);
            m2
        });
        Ok(map.into_obj().erase())
    }
}

/// A typed `SMap.insert` specialization for `Name`-keyed maps.
trait NameInsert<C: Core>: lean_rt::typed::Signature {
    fn typed() -> lean_rt::typed::Typed<H<C>>;
}

/// The specialization `S`: Lean shares it among `Name`-keyed maps, so it also gets the engine's constant map, which
/// [`smap_insert`] serves.
fn name_insert<C: Core, S: NameInsert<C>>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    if constants_arg_index(rt, a).is_some() {
        return smap_insert(rt, a);
    }
    (S::typed().imp)(rt, a)
}

fn over_name_insert<C: Core, S: NameInsert<C>>(rt: &mut Rt<H<C>>) {
    rt.over_typed(S::NAME, lean_rt::typed::Typed { imp: name_insert::<C, S>, sig: S::SIG });
}

macro_rules! smap_insert_prims {
    ($($fn_name:ident => $sig:ident;)*) => {$(
        lean_rt::prim! {
            fn $fn_name[C: Core](_rt: H<C>) for lean_rt::overrides::$sig => (map, key, val) -> Obj<SMap<lean::Name, Any>> {
                Ok(smap_insert_name(map, key, val))
            }
        }
        impl<C: Core> NameInsert<C> for lean_rt::overrides::$sig {
            fn typed() -> lean_rt::typed::Typed<H<C>> { $fn_name::<C>().typed() }
        }
    )*};
}

smap_insert_prims! {
    smap_insert_class_state => SMapInsertClassStateRedArg;
    smap_insert_match_state => SMapInsertMatchStateRedArg;
    smap_insert_scoped_entries => SMapInsertScopedEntriesRedArg;
    smap_insert_keyed_decls => SMapInsertKeyedDeclsRedArg;
    smap_insert_simp_congr => SMapInsertSimpCongrRedArg;
    smap_insert_alias => SMapInsertAliasRedArg;
    smap_insert_constant_fold => SMapInsertConstantFoldRedArg;
}

pub(super) fn register<C: Core>(rt: &mut Rt<H<C>>) {
    rt.over_typed("Lean.isClass", is_class::<C>());
    rt.over_typed("Lean.isClass._boxed", is_class_boxed::<C>());
    rt.over_typed("Lean.getOutParamPositions?", out_params::<C>());
    rt.over_typed("Lean.getOutLevelParamPositions?", out_level_params::<C>());
    rt.over_typed("Lean.hasOutParams", has_out_params::<C>());
    rt.over_typed("Lean.hasOutParams._boxed", has_out_params_boxed::<C>());
    rt.over_typed("Lean.getAliases", get_aliases::<C>());
    rt.over_typed("Lean.getAliases._boxed", get_aliases_boxed::<C>());
    // `find` and `contains` serve each variant's arity.
    for suffix in ["", "._redArg"] {
        for name in FIND { rt.over(&format!("{name}{suffix}"), find, Own::Borrow); }
        rt.over(&format!("{CONTAINS}{suffix}"), contains::<C, false>, Own::Borrow);
        for name in FIND { rt.over(&format!("{name}{suffix}._boxed"), find, Own::Borrow); }
        rt.over(&format!("{CONTAINS}{suffix}._boxed"), contains::<C, true>, Own::Borrow);
    }
    over_name_insert::<C, lean_rt::overrides::SMapInsertClassStateRedArg>(rt);
    over_name_insert::<C, lean_rt::overrides::SMapInsertMatchStateRedArg>(rt);
    over_name_insert::<C, lean_rt::overrides::SMapInsertScopedEntriesRedArg>(rt);
    over_name_insert::<C, lean_rt::overrides::SMapInsertKeyedDeclsRedArg>(rt);
    over_name_insert::<C, lean_rt::overrides::SMapInsertSimpCongrRedArg>(rt);
    over_name_insert::<C, lean_rt::overrides::SMapInsertAliasRedArg>(rt);
    over_name_insert::<C, lean_rt::overrides::SMapInsertConstantFoldRedArg>(rt);
}

#[cfg(test)]
mod tests {
    use crate::elab::lean_meta::lend::Lend as _;
    use super::*;
    use super::super::super::phm::{Keys, phm_insert};
    use lean_rt::typed::Value;

    struct Names;
    impl Keys<lean::Name> for Names {
        type Error = std::convert::Infallible;
        fn hash(&mut self, key: Ref<'_, lean::Name>) -> Result<u64, Self::Error> { Ok(name_hash(key)) }
        fn equal(&mut self, a: Ref<'_, lean::Name>, b: Ref<'_, lean::Name>) -> Result<bool, Self::Error> { Ok(name_eq(a, b)) }
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn class_queries_follow_saved_extension_versions() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            super::super::super::set_imports(&["Lean".into()]);
            let mut layer = super::super::super::Meta::<Native>::load().expect("meta image");
            let mut elab = crate::elab::Elab::new(Native::new(crate::env::Store::empty(), crate::env::Env::new(Vec::new()), crate::info::Info::default()));
            // The projected field has type ClassTest.C in all three environments.
            let field = elab.m.st.names.of("ClassTest.C");
            let field_ctor = elab.m.st.names.of("ClassTest.C.mk");
            let owner = elab.m.st.names.of("ClassTest.Box");
            let owner_ctor = elab.m.st.names.of("ClassTest.Box.mk");
            let field_ty = elab.m.st.cnst(field, &[]);
            let owner_ty = elab.m.st.cnst(owner, &[]);
            let one = elab.m.st.lv.mk(crate::level::LNode::Succ(crate::level::LevelStore::ZERO));
            let type_ = elab.m.st.sort(one);
            let owner_ctor_ty = elab.m.st.pi(Name::ANON, crate::expr::BI::Default, field_ty, owner_ty);
            for (induct, ctor, ctor_ty, nfields) in [
                (field, field_ctor, field_ty, 0), (owner, owner_ctor, owner_ctor_ty, 1),
            ] {
                let kind = Kind::Induct { nparams: 0, nindices: 0, all: vec![induct], ctors: vec![ctor],
                    is_rec: false, reflexive: false, nnested: 0 };
                elab.m.add_const(crate::env::Const { name: induct, ty: type_, lparams: vec![], unsafe_: false, kind }, crate::modules::Exported::AsIs);
                let kind = Kind::Ctor { induct, cidx: 0, nparams: 0, nfields };
                elab.m.add_const(crate::env::Const { name: ctor, ty: ctor_ty, lparams: vec![], unsafe_: false, kind }, crate::modules::Exported::AsIs);
            }
            layer.rt.with_test_elab(&mut elab, |rt| {
                let initial = super::super::environment(rt, Name::ANON).unwrap().into_obj();
                let extension = rt.find_str("Lean.classExtension").unwrap();
                let p = rt.call_values(extension, Vec::new()).unwrap();
                let ext = p.borrow().field(0);
                let base = super::super::state(rt, ext, 0).unwrap();
                let payload = base.ref_handle().field(1);
                let add = super::super::super::fun(rt, "Lean.ClassState.addEntry");
                let name = Obj::<lean::Name>::of_str("ClassTest.C").erase();
                let mut branches = Vec::new();
                for out_params in [vec![], vec![0usize, 2]] {
                    let entry = Obj::ctor(0, [
                        name.clone(),
                        Obj::array(out_params.into_iter().map(Obj::scalar)),
                        Obj::array([Obj::scalar(1)].into_iter()),
                    ], 0);
                    let value = rt.call_values(add, vec![Value::Obj(payload.field(1).to_owned()), Value::Obj(entry)]).unwrap();
                    let updated = State::from(Obj::ctor(0, [
                        base.ref_handle().field(0).to_owned(),
                        Obj::ctor(0, [payload.field(0).to_owned(), value], 0),
                    ], 0));
                    let mut states = ExtensionStates::default();
                    states.insert(super::super::ext_idx(ext), updated);
                    let version = rt.host.exts.push_version(states, 0);
                    let mut kernel = initial.borrow().field(0).field(0).copy_ctor();
                    kernel.set(3, version);
                    let checked = Obj::completed_task(kernel.clone(), rt.tasks.owner_id());
                    let mut env = initial.borrow().copy_ctor();
                    env.set(0, Obj::ctor(0, [kernel.clone(), kernel], 0));
                    env.set(2, checked);
                    branches.push(env);
                }
                let owner_ty = crate::elab::lean_meta::boundary::lean_expr(&mut rt.host, owner_ty);
                use crate::elab::lean_meta::metam::{CoreArgs, testing::{core_context, core_state}};
                crate::elab::lean_meta::state::record_base(rt).unwrap();
                let cctx = core_context(rt, 1000);
                for (source, expected) in [(&initial, false), (&branches[0], true), (&initial, false)] {
                    let checked = Env::resolve(rt, source.borrow()).unwrap();
                    let state = core_state(rt, source.clone());
                    let core = CoreArgs { ctx: cctx.borrow(), state: state.borrow() };
                    let actual = crate::elab::lean_meta::lcnf_types::proj_field_is_class(
                        rt, checked, core, owner_ty.borrow(), 0, false,
                    ).unwrap();
                    assert_eq!(actual, Some(expected), "projection after changing the class extension");
                }
                let names = [name, Obj::<lean::Name>::of_str("Inhabited").erase(), Obj::<lean::Name>::of_str("ClassTest.absent").erase()];
                for (query, returns_obj) in [
                    ("Lean.isClass", false),
                    ("Lean.isClass._boxed", true),
                    ("Lean.getOutParamPositions?", true),
                    ("Lean.getOutLevelParamPositions?", true),
                    ("Lean.hasOutParams", false),
                    ("Lean.hasOutParams._boxed", true),
                ] {
                    let f = super::super::super::fun(rt, query);
                    for source in [&initial, &branches[0], &branches[1], &branches[0], &initial] {
                        for n in &names {
                            let args = || vec![Value::Obj(source.clone()), Value::Obj(n.clone())];
                            if returns_obj {
                                let expected = rt.call_ir_values(f, args()).unwrap();
                                let actual = rt.call_values(f, args()).unwrap();
                                if query.ends_with('?') {
                                    assert_eq!(actual.borrow().is_scalar(), expected.borrow().is_scalar(), "{query}");
                                    if expected.borrow().is_scalar() {
                                        assert!(actual.borrow().same(expected.borrow()));
                                    } else {
                                        let (a, e) = (actual.borrow().field(0), expected.borrow().field(0));
                                        assert_eq!(a.array_size(), e.array_size());
                                        for i in 0..a.array_size() { assert!(a.array_get(i).same(e.array_get(i))); }
                                    }
                                } else {
                                    assert!(actual.borrow().same(expected.borrow()), "{query}");
                                }
                            } else {
                                let expected = rt.call_ir_values_scalar(f, args()).unwrap();
                                let actual = rt.call_values_scalar(f, args()).unwrap();
                                assert_eq!(actual, expected, "{query}");
                            }
                        }
                    }
                }
            });
        }).unwrap().join().unwrap();
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn staged_name_maps_match_lean_with_shadowing_collisions_and_both_stages() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            super::super::super::set_imports(&["Lean".into()]);
            let mut layer = super::super::super::Meta::<Native>::load().expect("meta image");
            let rt = &mut layer.rt;
            let names: Vec<Obj<lean::Name>> = (0..128).map(|i| Obj::<lean::Name>::of_str(&format!("keys.κ{i}"))).collect();
            let mut buckets: Vec<Obj<lean::AssocList<lean::Name, Any>>> = (0..16).map(|_| Obj::<lean::AssocList<_, _>>::nil()).collect();
            for (i, key) in names.iter().enumerate().take(96) {
                let hash = name_hash(key.borrow());
                let fold = hash ^ (hash >> 32);
                let index = ((fold ^ (fold >> 16)) as usize) & 15;
                let tail = std::mem::replace(&mut buckets[index], Obj::<lean::AssocList<_, _>>::nil());
                buckets[index] = Obj::<lean::AssocList<_, _>>::cons(key.clone(), Obj::scalar(i), tail);
            }
            let imported = Obj::<lean::HashMapRaw<lean::Name, Any>>::new(
                Obj::small(96),
                Obj::<lean_rt::view::Array<_>>::array_of(buckets.into_iter()),
            );
            let mut local = Obj::ctor(0, [Obj::array((0..32).map(|_| Obj::scalar(2)))], 0)
                .downcast::<lean::PersistentHashMap<lean::Name, Any>>().unwrap();
            for (i, key) in names.iter().enumerate().take(112).skip(64) {
                local = phm_insert(&mut Names, local, name_hash(key.borrow()), 1, key.clone(), Obj::scalar(i + 200)).unwrap();
            }
            for stage in [false, true] {
                let map = Obj::<lean::SMap<lean::Name, Any>>::new(stage, imported.clone(), local.clone()).erase();
                for suffix in ["", "._redArg", "._boxed", "._redArg._boxed"] {
                    for (name, contains_) in FIND.into_iter().map(|n| (n, false)).chain([(CONTAINS, true)]) {
                        let f = super::super::super::fun(rt, &format!("{name}{suffix}"));
                        let returns_obj = !contains_ || suffix.ends_with("._boxed");
                        for key in &names {
                            let args = || {
                                let mut a = vec![Value::Obj(map.clone()), Value::Obj(key.clone().erase())];
                                if !suffix.starts_with("._redArg") { a.insert(0, Value::Obj(Obj::scalar(0))); }
                                a
                            };
                            if returns_obj {
                                let expected = rt.call_ir_values(f, args()).unwrap();
                                let actual = rt.call_values(f, args()).unwrap();
                                if contains_ || expected.borrow().is_scalar() {
                                    assert!(actual.borrow().same(expected.borrow()));
                                } else {
                                    assert!(!actual.borrow().is_scalar());
                                    assert!(actual.borrow().field(0).same(expected.borrow().field(0)));
                                }
                            } else {
                                let expected = rt.call_ir_values_scalar(f, args()).unwrap();
                                let actual = rt.call_values_scalar(f, args()).unwrap();
                                assert_eq!(actual, expected);
                            }
                        }
                    }
                }
            }
        }).unwrap().join().unwrap();
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn smap_insert_name_matches_lean_ir_in_stage1_expand_and_stage2() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            super::super::super::set_imports(&["Lean".into()]);
            let mut layer = super::super::super::Meta::<Native>::load().expect("meta image");
            let rt = &mut layer.rt;
            let f = super::super::super::fun(rt, "Lean.SMap.insert._at_.Lean.ClassState.addEntry.spec_0._redArg");
            let empty_smap = || -> Obj {
                let buckets = Obj::array_of((0..8).map(|_| Obj::<AssocList<lean::Name, Any>>::nil()));
                let m1 = Obj::<HashMapRaw<lean::Name, Any>>::new(Obj::small(0), buckets);
                let entries = Obj::array_of((0..32).map(|_| Obj::<lean::PhmEntry<lean::Name, Any, lean::PhmNode<lean::Name, Any>>>::null()));
                let m2 = Obj::<lean::PhmNode<lean::Name, Any>>::entries(entries);
                Obj::<SMap<lean::Name, Any>>::new(true, m1, m2).erase()
            };
            let keys: Vec<Obj<lean::Name>> = (0..40).map(|i| Obj::<lean::Name>::of_str(&format!("SMapTest.k{i}"))).collect();
            let mut ir_map = empty_smap();
            let mut rust_map = empty_smap();
            // Stage 1: inserts triggering multiple expansions (8 -> 16 -> 32 -> 64) + replacements + shared copies
            for (i, k) in keys.iter().enumerate() {
                let v = Obj::scalar(i + 1);
                let keep_ir = (i % 7 == 0).then(|| ir_map.clone());
                let keep_rust = (i % 7 == 0).then(|| rust_map.clone());
                ir_map = rt.call_ir_values(f, vec![Value::Obj(ir_map), Value::Obj(k.clone().erase()), Value::Obj(v.clone())]).unwrap();
                rust_map = rt.call_values(f, vec![Value::Obj(rust_map), Value::Obj(k.clone().erase()), Value::Obj(v)]).unwrap();
                drop((keep_ir, keep_rust));
            }
            for (i, k) in keys.iter().enumerate().step_by(3) {
                let v = Obj::scalar(1000 + i);
                ir_map = rt.call_ir_values(f, vec![Value::Obj(ir_map), Value::Obj(k.clone().erase()), Value::Obj(v.clone())]).unwrap();
                rust_map = rt.call_values(f, vec![Value::Obj(rust_map), Value::Obj(k.clone().erase()), Value::Obj(v)]).unwrap();
            }
            // Check stage-1 structural equality of size, bucket count, and every lookup
            let ir_s = ir_map.borrow().downcast::<SMap<lean::Name, Any>>().unwrap();
            let ru_s = rust_map.borrow().downcast::<SMap<lean::Name, Any>>().unwrap();
            assert_eq!(ir_s.field1().size().small(), ru_s.field1().size().small());
            assert_eq!(ir_s.field1().buckets().len(), ru_s.field1().buckets().len());
            for k in &keys {
                let a = lookup(ir_s, k.borrow().erase()).map(Ref::unbox);
                let b = lookup(ru_s, k.borrow().erase()).map(Ref::unbox);
                assert_eq!(a, b);
            }
            // Switch both to stage 2 and insert/replace more keys
            let switch = |m: Obj| {
                let mut sm = m.downcast::<SMap<lean::Name, Any>>().unwrap().into_mut();
                sm.set_field0(false);
                sm.into_obj().erase()
            };
            let mut ir_map = switch(ir_map);
            let mut rust_map = switch(rust_map);
            for i in 30..55 {
                let k = Obj::<lean::Name>::of_str(&format!("SMapTest.k{i}"));
                let v = Obj::scalar(2000 + i);
                ir_map = rt.call_ir_values(f, vec![Value::Obj(ir_map), Value::Obj(k.clone().erase()), Value::Obj(v.clone())]).unwrap();
                rust_map = rt.call_values(f, vec![Value::Obj(rust_map), Value::Obj(k.clone().erase()), Value::Obj(v)]).unwrap();
            }
            let ir_s = ir_map.borrow().downcast::<SMap<lean::Name, Any>>().unwrap();
            let ru_s = rust_map.borrow().downcast::<SMap<lean::Name, Any>>().unwrap();
            for i in 0..55 {
                let k = Obj::<lean::Name>::of_str(&format!("SMapTest.k{i}"));
                let a = lookup(ir_s, k.borrow().erase()).map(Ref::unbox);
                let b = lookup(ru_s, k.borrow().erase()).map(Ref::unbox);
                assert_eq!(a, b);
            }
        }).unwrap().join().unwrap();
    }

    fn parray_to_vec(pa: Ref<'_, lean::PersistentArray<Any>>) -> Vec<usize> {
        fn collect_node(n: Ref<'_, lean::PersistentArrayNode<Any>>, out: &mut Vec<usize>) {
            match n.view() {
                lean::PersistentArrayNodeView::Node(inner) => {
                    for c in inner.cs().iter() {
                        collect_node(c, out);
                    }
                }
                lean::PersistentArrayNodeView::Leaf(leaf) => {
                    for v in leaf.vs().iter() {
                        out.push(v.unbox());
                    }
                }
            }
        }
        let mut out = Vec::new();
        collect_node(pa.root(), &mut out);
        for v in pa.tail().iter() {
            out.push(v.unbox());
        }
        assert_eq!(out.len(), pa.size().to_machine::<usize>().unwrap());
        out
    }

    #[test]
    fn scoped_entries_insert_handles_parray_growth_and_rehash() {
        let buckets = Obj::array_of((0..8).map(|_| Obj::<AssocList<lean::Name, Any>>::nil()));
        let m1 = Obj::<HashMapRaw<lean::Name, Any>>::new(Obj::small(0), buckets);
        let entries = Obj::array_of((0..32).map(|_| Obj::<lean::PhmEntry<lean::Name, Any, lean::PhmNode<lean::Name, Any>>>::null()));
        let m2 = Obj::<lean::PhmNode<lean::Name, Any>>::entries(entries);
        let mut map = Obj::<SMap<lean::Name, Any>>::new(true, m1, m2).erase();

        // Push 1100 elements into one key (crosses branching=32 and shift 5 -> 10 at 1024 -> 1056),
        // plus 20 distinct keys to trigger stage-1 bucket expansions (8 -> 16 -> 32).
        let big = Obj::<lean::Name>::of_str("BigScope");
        let mut snapshots: Vec<(usize, Obj)> = Vec::new();
        for i in 0..1100usize {
            if i == 31 || i == 32 || i == 1023 || i == 1055 {
                snapshots.push((i, map.clone()));
            }
            map = scoped_entries_insert(map, big.clone().erase(), Obj::scalar(i)).ok().unwrap();
        }
        for k in 0..20usize {
            let name = Obj::<lean::Name>::of_str(&format!("Scope.{k}"));
            for j in 0..3usize {
                map = scoped_entries_insert(map, name.clone().erase(), Obj::scalar(k * 10 + j)).ok().unwrap();
            }
        }
        let s = map.borrow().downcast::<SMap<lean::Name, Any>>().unwrap();
        let big_pa = lookup(s, big.borrow().erase()).unwrap().downcast::<lean::PersistentArray<Any>>().unwrap();
        assert_eq!(big_pa.shift(), 10);
        assert_eq!(big_pa.tail_off().to_machine::<usize>(), Some(1088));
        assert_eq!(parray_to_vec(big_pa), (0..1100).collect::<Vec<_>>());
        for k in 0..20usize {
            let name = Obj::<lean::Name>::of_str(&format!("Scope.{k}"));
            let pa = lookup(s, name.borrow().erase()).unwrap().downcast::<lean::PersistentArray<Any>>().unwrap();
            assert_eq!(parray_to_vec(pa), vec![k * 10, k * 10 + 1, k * 10 + 2]);
        }
        // Switch to stage 2 and append both to an existing stage-1 key and a fresh key.
        let mut sm = map.downcast::<SMap<lean::Name, Any>>().unwrap().into_mut();
        sm.set_field0(false);
        let mut map = sm.into_obj().erase();
        snapshots.push((1100, map.clone()));
        map = scoped_entries_insert(map, big.clone().erase(), Obj::scalar(1100)).ok().unwrap();
        let fresh = Obj::<lean::Name>::of_str("Stage2Only");
        map = scoped_entries_insert(map, fresh.clone().erase(), Obj::scalar(42)).ok().unwrap();
        map = scoped_entries_insert(map, fresh.clone().erase(), Obj::scalar(43)).ok().unwrap();
        let s = map.borrow().downcast::<SMap<lean::Name, Any>>().unwrap();
        let big_pa = lookup(s, big.borrow().erase()).unwrap().downcast::<lean::PersistentArray<Any>>().unwrap();
        assert_eq!(parray_to_vec(big_pa), (0..1101).collect::<Vec<_>>());
        let fresh_pa = lookup(s, fresh.borrow().erase()).unwrap().downcast::<lean::PersistentArray<Any>>().unwrap();
        assert_eq!(parray_to_vec(fresh_pa), vec![42, 43]);
        // Verify none of the retained snapshots were mutated through shared nodes.
        for (expected_len, snap) in &snapshots {
            let snap_s = snap.borrow().downcast::<SMap<lean::Name, Any>>().unwrap();
            let snap_pa = lookup(snap_s, big.borrow().erase()).unwrap().downcast::<lean::PersistentArray<Any>>().unwrap();
            assert_eq!(parray_to_vec(snap_pa), (0..*expected_len).collect::<Vec<_>>());
            assert!(lookup(snap_s, fresh.borrow().erase()).is_none());
        }
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn scoped_entries_insert_matches_lean_ir() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            super::super::super::set_imports(&["Lean".into()]);
            let mut layer = super::super::super::Meta::<Native>::load().expect("meta image");
            let rt = &mut layer.rt;
            let insert = rt.find_str("Lean.ScopedEnvExtension.ScopedEntries.insert").unwrap();
            let empty_smap = || -> Obj {
                let buckets = Obj::array_of((0..8).map(|_| Obj::<AssocList<lean::Name, Any>>::nil()));
                let m1 = Obj::<HashMapRaw<lean::Name, Any>>::new(Obj::small(0), buckets);
                let entries = Obj::array_of((0..32).map(|_| Obj::<lean::PhmEntry<lean::Name, Any, lean::PhmNode<lean::Name, Any>>>::null()));
                let m2 = Obj::<lean::PhmNode<lean::Name, Any>>::entries(entries);
                Obj::<SMap<lean::Name, Any>>::new(true, m1, m2).erase()
            };
            fn same_pa_node(a: Ref<'_, lean::PersistentArrayNode<Any>>, b: Ref<'_, lean::PersistentArrayNode<Any>>) -> bool {
                match (a.view(), b.view()) {
                    (lean::PersistentArrayNodeView::Node(x), lean::PersistentArrayNodeView::Node(y)) => {
                        x.cs().len() == y.cs().len() && x.cs().iter().zip(y.cs().iter()).all(|(u, v)| same_pa_node(u, v))
                    }
                    (lean::PersistentArrayNodeView::Leaf(x), lean::PersistentArrayNodeView::Leaf(y)) => {
                        x.vs().len() == y.vs().len() && x.vs().iter().zip(y.vs().iter()).all(|(u, v)| u.same(v))
                    }
                    _ => false,
                }
            }
            fn same_pa(a: Ref<'_, lean::PersistentArray<Any>>, b: Ref<'_, lean::PersistentArray<Any>>) -> bool {
                a.size().to_machine::<usize>() == b.size().to_machine::<usize>()
                    && a.shift() == b.shift()
                    && a.tail_off().to_machine::<usize>() == b.tail_off().to_machine::<usize>()
                    && a.tail().len() == b.tail().len()
                    && a.tail().iter().zip(b.tail().iter()).all(|(u, v)| u.same(v))
                    && same_pa_node(a.root(), b.root())
            }
            let mut ir_map = empty_smap();
            let mut rust_map = empty_smap();
            let keys: Vec<Obj<lean::Name>> = (0..18).map(|i| Obj::<lean::Name>::of_str(&format!("Scoped.ns{i}"))).collect();
            let stage2_key = Obj::<lean::Name>::of_str("Scoped.stage2_only");
            // Exercise branching=32, shift 5->10 (>1056), multiple keys/expansions, and shared snapshots.
            let mut snapshots: Vec<(usize, Obj, Obj)> = Vec::new();
            for i in 0..1090usize {
                let k = &keys[0];
                let v = Obj::scalar(i);
                if i == 31 || i == 32 || i == 1023 || i == 1055 {
                    snapshots.push((i, ir_map.clone(), rust_map.clone()));
                }
                ir_map = super::helper_obj(rt, insert, [ir_map, k.clone().erase(), v.clone()]).unwrap();
                rust_map = scoped_entries_insert(rust_map, k.clone().erase(), v).ok().unwrap();
            }
            for (idx, k) in keys.iter().enumerate().skip(1) {
                for j in 0..35usize {
                    let v = Obj::scalar(idx * 100 + j);
                    ir_map = super::helper_obj(rt, insert, [ir_map, k.clone().erase(), v.clone()]).unwrap();
                    rust_map = scoped_entries_insert(rust_map, k.clone().erase(), v).ok().unwrap();
                }
            }
            let check_equal = |ir_m: &Obj, ru_m: &Obj, extra_keys: &[&Obj<lean::Name>]| {
                let ir_s = ir_m.borrow().downcast::<SMap<lean::Name, Any>>().unwrap();
                let ru_s = ru_m.borrow().downcast::<SMap<lean::Name, Any>>().unwrap();
                assert_eq!(ir_s.field1().size().small(), ru_s.field1().size().small());
                assert_eq!(ir_s.field1().buckets().len(), ru_s.field1().buckets().len());
                for k in keys.iter().chain(extra_keys.iter().copied()) {
                    let a = lookup(ir_s, k.borrow().erase()).unwrap().downcast::<lean::PersistentArray<Any>>().unwrap();
                    let b = lookup(ru_s, k.borrow().erase()).unwrap().downcast::<lean::PersistentArray<Any>>().unwrap();
                    assert!(same_pa(a, b), "PArray structural mismatch");
                }
            };
            check_equal(&ir_map, &rust_map, &[]);
            // Switch to stage 2 and insert into existing stage-1 namespaces, an absent namespace,
            // and a namespace already present in stage 2 (map₂).
            let switch = |m: Obj| {
                let mut sm = m.downcast::<SMap<lean::Name, Any>>().unwrap().into_mut();
                sm.set_field0(false);
                sm.into_obj().erase()
            };
            ir_map = switch(ir_map);
            rust_map = switch(rust_map);
            snapshots.push((1090, ir_map.clone(), rust_map.clone()));
            for (k, v) in [
                (&keys[0], Obj::scalar(9999)),
                (&keys[5], Obj::scalar(8888)),
                (&stage2_key, Obj::scalar(7777)),
                (&stage2_key, Obj::scalar(7778)),
            ] {
                ir_map = super::helper_obj(rt, insert, [ir_map, k.clone().erase(), v.clone()]).unwrap();
                rust_map = scoped_entries_insert(rust_map, k.clone().erase(), v).ok().unwrap();
            }
            check_equal(&ir_map, &rust_map, &[&stage2_key]);
            // Verify none of the retained snapshots were mutated through shared nodes.
            for (expected_len, snap_ir, snap_ru) in &snapshots {
                let ir_s = snap_ir.borrow().downcast::<SMap<lean::Name, Any>>().unwrap();
                let ru_s = snap_ru.borrow().downcast::<SMap<lean::Name, Any>>().unwrap();
                let a = lookup(ir_s, keys[0].borrow().erase()).unwrap().downcast::<lean::PersistentArray<Any>>().unwrap();
                let b = lookup(ru_s, keys[0].borrow().erase()).unwrap().downcast::<lean::PersistentArray<Any>>().unwrap();
                assert!(same_pa(a, b), "snapshot PArray structural mismatch at len={expected_len}");
                assert_eq!(parray_to_vec(b), (0..*expected_len).collect::<Vec<_>>());
                assert!(lookup(ru_s, stage2_key.borrow().erase()).is_none());
            }
        }).unwrap().join().unwrap();
    }
}
