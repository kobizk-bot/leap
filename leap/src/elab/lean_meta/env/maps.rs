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

/// The `source_map` persistent extensions whose imported state is a `SimplePersistentEnvExtensionState`
/// (`(entries : List α, state : σ)`) built from `Name`-keyed `SMap`s.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum SourceMapKind {
    /// `Lean.classExtension`: `ClassEntry (name, outParams, outLevelParams)` -> `ClassState (outParamMap, outLevelParamMap)`.
    Class,
    /// `Lean.Meta.Match.Extension.extension`: `Entry (name, info)` -> unboxed `State (map : SMap Name MatcherInfo)`.
    Match,
}

#[inline]
pub(super) fn source_map_kind(name: &str) -> Option<SourceMapKind> {
    match name {
        "Lean.classExtension" => Some(SourceMapKind::Class),
        "Lean.Meta.Match.Extension.extension" => Some(SourceMapKind::Match),
        _ => None,
    }
}

/// `Std.DHashMap.emptyWithCapacity 8`: `(8 * 4 / 3).nextPowerOfTwo = 16` empty buckets.
#[inline]
fn empty_hashmap_raw() -> Obj<HashMapRaw<lean::Name, Any>> {
    let buckets = Obj::array_of((0..16).map(|_| Obj::<AssocList<lean::Name, Any>>::nil()));
    Obj::<HashMapRaw<lean::Name, Any>>::new(Obj::small(0), buckets)
}

#[inline]
fn empty_phm() -> Obj<lean::PhmNode<lean::Name, Any>> {
    let entries = Obj::array_of((0..32).map(|_| {
        Obj::<lean::PhmEntry<lean::Name, Any, lean::PhmNode<lean::Name, Any>>>::null()
    }));
    Obj::<lean::PhmNode<lean::Name, Any>>::entries(entries)
}

#[inline]
fn valid_source_map_entry(kind: SourceMapKind, entry: Ref<'_>) -> bool {
    let Some(fields) = entry.ctor_fields() else { return false };
    let expected = match kind {
        SourceMapKind::Class => 3,
        SourceMapKind::Match => 2,
    };
    entry.tag() == 0
        && entry.scalars().is_empty()
        && fields.len() == expected
        && fields[0].downcast::<lean::Name>().is_ok()
}

#[inline]
fn smap_ready(r: Ref<'_>, extra: usize) -> bool {
    let Ok(sm) = r.downcast::<SMap<lean::Name, Any>>() else { return false };
    if sm.field0() {
        let Ok(m1) = sm.field1().erase().downcast::<HashMapRaw<lean::Name, Any>>() else { return false };
        let Some(sz) = m1.size().to_machine::<usize>() else { return false };
        let Ok(buckets) = m1.buckets().erase().downcast::<Array<AssocList<lean::Name, Any>>>() else { return false };
        let len = buckets.len();
        len > 0 && len.is_power_of_two() && sz.checked_add(extra).is_some_and(|max| max < usize::MAX / 4)
    } else {
        sm.field2().erase().downcast::<lean::PhmNode<lean::Name, Any>>().is_ok()
    }
}

/// Pure-Rust `addImportedFn` for `Lean.classExtension` and `Lean.Meta.Match.Extension.extension`:
/// folds imported module entry arrays into stage-1 `HashMapRaw`(s), switches to stage 2 (`stage₁ = false`),
/// and wraps the result in `SimplePersistentEnvExtensionState` `(List.nil, state)`.
/// Returns `None` if any input array or entry does not match the expected pinned-toolchain shape so the caller traps.
pub(super) fn build_source_map_imported(kind: SourceMapKind, arrays: &[Ref<'_>]) -> Option<Obj> {
    let mut total = 0usize;
    for &arr in arrays {
        let arr = arr.downcast::<Array<Any>>().ok()?;
        total = total.checked_add(arr.len())?;
        if total >= usize::MAX / 4 {
            return None;
        }
        for entry in arr.iter() {
            if !valid_source_map_entry(kind, entry) {
                return None;
            }
        }
    }
    let m2 = empty_phm();
    let inner = match kind {
        SourceMapKind::Class => {
            let mut out_params = empty_hashmap_raw();
            let mut out_level_params = empty_hashmap_raw();
            for &arr in arrays {
                let arr = arr.downcast::<Array<Any>>().expect("verified Array");
                for entry in arr.iter() {
                    let fields = entry.ctor_fields().expect("verified ClassEntry");
                    let name = fields[0].to_owned().downcast::<lean::Name>().expect("verified Name");
                    out_params = hashmap_raw_insert_name(out_params, name.clone(), fields[1].to_owned());
                    out_level_params = hashmap_raw_insert_name(out_level_params, name, fields[2].to_owned());
                }
            }
            let out_param_map = Obj::<SMap<lean::Name, Any>>::new(false, out_params, m2.clone()).erase();
            let out_level_param_map = Obj::<SMap<lean::Name, Any>>::new(false, out_level_params, m2).erase();
            Obj::ctor(0, [out_param_map, out_level_param_map], 0)
        }
        SourceMapKind::Match => {
            let mut map = empty_hashmap_raw();
            for &arr in arrays {
                let arr = arr.downcast::<Array<Any>>().expect("verified Array");
                for entry in arr.iter() {
                    let fields = entry.ctor_fields().expect("verified Match Entry");
                    let name = fields[0].to_owned().downcast::<lean::Name>().expect("verified Name");
                    map = hashmap_raw_insert_name(map, name, fields[1].to_owned());
                }
            }
            Obj::<SMap<lean::Name, Any>>::new(false, map, m2).erase()
        }
    };
    Some(Obj::ctor(0, [Obj::scalar(0), inner], 0))
}

/// Pure-Rust incremental fold of `entries : Array α` into a `SimplePersistentEnvExtensionState`
/// (`(entries : List α, state : σ)`) for `Lean.classExtension` or `Lean.Meta.Match.Extension.extension`.
/// Preserves `st.field(0)` (`List.nil` for imported states) rather than prepending imported entries,
/// matching Lean's `SimplePersistentEnvExtension` `addImportedFn`.
/// Validates `st` and every entry before mutating `st`; returns `Err(st)` untouched on any shape mismatch.
pub(super) fn fold_source_map_entries(
    kind: SourceMapKind,
    st: Obj,
    entries: Ref<'_>,
) -> Result<Obj, Obj> {
    let Ok(arr) = entries.downcast::<Array<Any>>() else {
        return Err(st);
    };
    let Some(st_fields) = st.borrow().ctor_fields() else {
        return Err(st);
    };
    if st.borrow().tag() != 0 || !st.borrow().scalars().is_empty() || st_fields.len() != 2 {
        return Err(st);
    }
    match kind {
        SourceMapKind::Class => {
            let Some(cs_fields) = st_fields[1].ctor_fields() else {
                return Err(st);
            };
            if st_fields[1].tag() != 0
                || !st_fields[1].scalars().is_empty()
                || cs_fields.len() != 2
                || !smap_ready(cs_fields[0], arr.len())
                || !smap_ready(cs_fields[1], arr.len())
            {
                return Err(st);
            }
        }
        SourceMapKind::Match => {
            if !smap_ready(st_fields[1], arr.len()) {
                return Err(st);
            }
        }
    }
    for entry in arr.iter() {
        if !valid_source_map_entry(kind, entry) {
            return Err(st);
        }
    }
    if arr.len() == 0 {
        return Ok(st);
    }
    let list = st.borrow().field(0).to_owned();
    let inner = st.borrow().field(1).to_owned();
    drop(st);
    let inner = match kind {
        SourceMapKind::Class => {
            let mut out_params = inner
                .borrow()
                .field(0)
                .to_owned()
                .downcast::<SMap<lean::Name, Any>>()
                .expect("verified outParamMap");
            let mut out_level_params = inner
                .borrow()
                .field(1)
                .to_owned()
                .downcast::<SMap<lean::Name, Any>>()
                .expect("verified outLevelParamMap");
            drop(inner);
            for entry in arr.iter() {
                let fields = entry.ctor_fields().expect("verified ClassEntry");
                let name = fields[0].to_owned().downcast::<lean::Name>().expect("verified Name");
                out_params = smap_insert_name(out_params, name.clone(), fields[1].to_owned());
                out_level_params = smap_insert_name(out_level_params, name, fields[2].to_owned());
            }
            Obj::ctor(0, [out_params.erase(), out_level_params.erase()], 0)
        }
        SourceMapKind::Match => {
            let mut map = inner
                .downcast::<SMap<lean::Name, Any>>()
                .expect("verified Match.Extension.State");
            for entry in arr.iter() {
                let fields = entry.ctor_fields().expect("verified Match Entry");
                let name = fields[0].to_owned().downcast::<lean::Name>().expect("verified Name");
                map = smap_insert_name(map, name, fields[1].to_owned());
            }
            map.erase()
        }
    };
    Ok(Obj::ctor(0, [list, inner], 0))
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

    #[test]
    fn source_map_build_and_fold_preserve_snapshots_and_reject_malformed() {
        let class_entry = |name: &str, out_p: usize, out_lp: usize| {
            Obj::ctor(0, [
                Obj::<lean::Name>::of_str(name).erase(),
                Obj::array([Obj::scalar(out_p)].into_iter()),
                Obj::array([Obj::scalar(out_lp)].into_iter()),
            ], 0)
        };
        let match_entry = |name: &str, tag_val: usize| {
            Obj::ctor(0, [
                Obj::<lean::Name>::of_str(name).erase(),
                Obj::scalar(tag_val),
            ], 0)
        };

        // Class: build across two arrays (triggering stage-1 expansion 8 -> 16 -> 32 + overwrite),
        // then incrementally fold into stage 2 while retaining a snapshot.
        let arr1 = Obj::array((0..18).map(|i| class_entry(&format!("Cls.C{i}"), i, i + 100)));
        let arr2 = Obj::array((14..24).map(|i| class_entry(&format!("Cls.C{i}"), i + 1000, i + 2000)));
        let built = build_source_map_imported(SourceMapKind::Class, &[arr1.borrow(), arr2.borrow()]).unwrap();
        assert!(built.borrow().field(0).is_scalar() && built.borrow().field(0).unbox() == 0);
        let snap = built.clone();

        let arr3 = Obj::array([
            class_entry("Cls.C2", 9002, 9102),
            class_entry("Cls.Extra", 77, 88),
        ].into_iter());
        let folded = fold_source_map_entries(SourceMapKind::Class, built, arr3.borrow()).ok().unwrap();
        assert!(folded.borrow().field(0).is_scalar() && folded.borrow().field(0).unbox() == 0);

        let check_class = |st: &Obj, name: &str| -> Option<(usize, usize)> {
            let k = Obj::<lean::Name>::of_str(name);
            let cs = st.borrow().field(1);
            let m0 = cs.field(0).downcast::<SMap<lean::Name, Any>>().unwrap();
            let m1 = cs.field(1).downcast::<SMap<lean::Name, Any>>().unwrap();
            assert!(!m0.field0() && !m1.field0());
            match (lookup(m0, k.borrow().erase()), lookup(m1, k.borrow().erase())) {
                (Some(a), Some(b)) => Some((a.array_get(0).unbox(), b.array_get(0).unbox())),
                (None, None) => None,
                _ => panic!("inconsistent class maps for {name}"),
            }
        };
        // Snapshot must remain untouched by the stage-2 fold.
        assert_eq!(check_class(&snap, "Cls.C2"), Some((2, 102)));
        assert_eq!(check_class(&snap, "Cls.C15"), Some((1015, 2015)));
        assert_eq!(check_class(&snap, "Cls.Extra"), None);
        // Folded state sees both stage-1 imported entries and stage-2 overrides/additions.
        assert_eq!(check_class(&folded, "Cls.C2"), Some((9002, 9102)));
        assert_eq!(check_class(&folded, "Cls.C15"), Some((1015, 2015)));
        assert_eq!(check_class(&folded, "Cls.Extra"), Some((77, 88)));

        // Match: build + fold + retained snapshot check.
        let marr1 = Obj::array((0..16).map(|i| match_entry(&format!("M.match_{i}"), i + 1)));
        let mbuilt = build_source_map_imported(SourceMapKind::Match, &[marr1.borrow()]).unwrap();
        let msnap = mbuilt.clone();
        let marr2 = Obj::array([
            match_entry("M.match_3", 333),
            match_entry("M.match_extra", 999),
        ].into_iter());
        let mfolded = fold_source_map_entries(SourceMapKind::Match, mbuilt, marr2.borrow()).ok().unwrap();
        let check_match = |st: &Obj, name: &str| -> Option<usize> {
            let k = Obj::<lean::Name>::of_str(name);
            let m = st.borrow().field(1).downcast::<SMap<lean::Name, Any>>().unwrap();
            assert!(!m.field0());
            lookup(m, k.borrow().erase()).map(Ref::unbox)
        };
        assert_eq!(check_match(&msnap, "M.match_3"), Some(4));
        assert_eq!(check_match(&msnap, "M.match_extra"), None);
        assert_eq!(check_match(&mfolded, "M.match_3"), Some(333));
        assert_eq!(check_match(&mfolded, "M.match_extra"), Some(999));

        // Empty arrays produce valid empty stage-2 states and leave existing states unchanged.
        let empty_arr = Obj::array(std::iter::empty());
        let empty_cls = build_source_map_imported(SourceMapKind::Class, &[]).unwrap();
        assert_eq!(check_class(&empty_cls, "Cls.C0"), None);
        let same_cls = fold_source_map_entries(SourceMapKind::Class, empty_cls, empty_arr.borrow()).ok().unwrap();
        assert_eq!(check_class(&same_cls, "Cls.C0"), None);

        // Malformed inputs fail cleanly without mutating `st` (returning `Err(st)` with same addr).
        let bad_entries = Obj::array([
            class_entry("Cls.Good", 1, 2),
            Obj::ctor(0, [Obj::<lean::Name>::of_str("Cls.Short").erase(), Obj::scalar(0)], 0),
        ].into_iter());
        assert!(build_source_map_imported(SourceMapKind::Class, &[bad_entries.borrow()]).is_none());
        let snap_addr = snap.borrow().addr();
        let err_st = fold_source_map_entries(SourceMapKind::Class, snap.clone(), bad_entries.borrow()).err().unwrap();
        assert_eq!(err_st.borrow().addr(), snap_addr);
        assert_eq!(check_class(&err_st, "Cls.Good"), None);

        let bad_name_entry = Obj::array([
            Obj::ctor(0, [Obj::scalar(7), Obj::scalar(1)], 0),
        ].into_iter());
        assert!(build_source_map_imported(SourceMapKind::Match, &[bad_name_entry.borrow()]).is_none());
        let err_m = fold_source_map_entries(SourceMapKind::Match, msnap.clone(), bad_name_entry.borrow()).err().unwrap();
        assert_eq!(err_m.borrow().addr(), msnap.borrow().addr());
        // Malformed state object returns `Err(st)` untouched.
        let bad_st = Obj::scalar(42);
        let err_bad = fold_source_map_entries(SourceMapKind::Match, bad_st, marr2.borrow()).err().unwrap();
        assert_eq!(err_bad.borrow().unbox(), 42);
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn source_map_build_and_fold_match_lean_ir() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            super::super::super::set_imports(&["Lean".into()]);
            let mut layer = super::super::super::Meta::<Native>::load().expect("meta image");
            let mut elab = crate::elab::Elab::new(Native::new(
                crate::env::Store::empty(),
                crate::env::Env::new(Vec::new()),
                crate::info::Info::default(),
            ));
            layer.rt.with_test_elab(&mut elab, |rt| {
                let env = super::super::environment(rt, Name::ANON).unwrap().into_obj();
                let ctx = Obj::ctor(0, [env, Obj::scalar(0)], 0);

                fn same_assoc_list(
                    a: Ref<'_, AssocList<lean::Name, Any>>,
                    b: Ref<'_, AssocList<lean::Name, Any>>,
                    same_val: impl Fn(Ref<'_>, Ref<'_>) -> bool + Copy,
                ) -> bool {
                    match (a.view(), b.view()) {
                        (AssocListView::Nil, AssocListView::Nil) => true,
                        (AssocListView::Cons(x), AssocListView::Cons(y)) => {
                            name_eq(x.key(), y.key())
                                && same_val(x.value(), y.value())
                                && same_assoc_list(x.tail(), y.tail(), same_val)
                        }
                        _ => false,
                    }
                }
                fn same_stage1_smap(
                    a: Ref<'_, SMap<lean::Name, Any>>,
                    b: Ref<'_, SMap<lean::Name, Any>>,
                    same_val: impl Fn(Ref<'_>, Ref<'_>) -> bool + Copy,
                ) -> bool {
                    if a.field0() != b.field0() { return false; }
                    let (am, bm) = (a.field1(), b.field1());
                    if am.size().to_machine::<usize>() != bm.size().to_machine::<usize>() { return false; }
                    let (ab, bb) = (am.buckets(), bm.buckets());
                    if ab.len() != bb.len() { return false; }
                    ab.iter().zip(bb.iter()).all(|(al, bl)| same_assoc_list(al, bl, same_val))
                }
                let same_nat_array = |a: Ref<'_>, b: Ref<'_>| -> bool {
                    a.array_size() == b.array_size()
                        && (0..a.array_size()).all(|i| a.array_get(i).same(b.array_get(i)))
                };

                // 1. Lean.classExtension: compare build_source_map_imported against real addImportedFn
                //    (empty and multi-array with expansion + duplicate key), then fold_source_map_entries
                //    against real addEntryFn.
                let cls_ext_fn = rt.find_str("Lean.classExtension").unwrap();
                let cls_p = rt.call_values(cls_ext_fn, Vec::new()).unwrap();
                let cls_add_imp = cls_p.borrow().field(2).to_owned();
                let cls_add_entry = cls_p.borrow().field(3).to_owned();
                let mk_cls = |name: &str, op: &[usize], olp: &[usize]| {
                    Obj::ctor(0, [
                        Obj::<lean::Name>::of_str(name).erase(),
                        Obj::array(op.iter().copied().map(Obj::scalar)),
                        Obj::array(olp.iter().copied().map(Obj::scalar)),
                    ], 0)
                };
                let c_arr1 = Obj::array((0..20).map(|i| mk_cls(&format!("IRCls.C{i}"), &[i], &[i + 10])));
                let c_arr2 = Obj::array((15..26).map(|i| mk_cls(&format!("IRCls.C{i}"), &[i, i + 1], &[])));
                for arrays in [vec![], vec![c_arr1.clone(), c_arr2.clone()]] {
                    let lean_in = Obj::array(arrays.iter().cloned());
                    let ir_out = rt.apply_obj(cls_add_imp.clone(), [lean_in, ctx.clone(), Obj::scalar(0)]).unwrap();
                    let ir_st = super::super::est_value_obj(rt, ir_out, "classExtension addImportedFn").unwrap();
                    let refs: Vec<Ref<'_>> = arrays.iter().map(|a| a.borrow()).collect();
                    let ru_st = build_source_map_imported(SourceMapKind::Class, &refs).unwrap();
                    assert!(ir_st.borrow().field(0).is_scalar() && ir_st.borrow().field(0).unbox() == 0);
                    assert!(ru_st.borrow().field(0).is_scalar() && ru_st.borrow().field(0).unbox() == 0);
                    for map_idx in 0..2 {
                        let a = ir_st.borrow().field(1).field(map_idx).downcast::<SMap<lean::Name, Any>>().unwrap();
                        let b = ru_st.borrow().field(1).field(map_idx).downcast::<SMap<lean::Name, Any>>().unwrap();
                        assert!(same_stage1_smap(a, b, same_nat_array), "classExtension map {map_idx} mismatch");
                    }
                    // Verify certify_pure_root accepts the built state (checked under LEAP_VERIFY_PURE_PUBLISH=1).
                    super::super::realize::certify_pure_root(rt, ru_st.borrow());
                    if !arrays.is_empty() {
                        let extra = Obj::array([
                            mk_cls("IRCls.C3", &[99], &[88]),
                            mk_cls("IRCls.Added", &[1, 2], &[3]),
                        ].into_iter());
                        let mut ir_cur = ir_st;
                        for k in 0..extra.borrow().array_size() {
                            ir_cur = rt.apply_obj(cls_add_entry.clone(), [ir_cur, extra.borrow().array_get(k).to_owned()]).unwrap();
                        }
                        let ru_cur = fold_source_map_entries(SourceMapKind::Class, ru_st, extra.borrow()).ok().unwrap();
                        super::super::realize::certify_pure_root(rt, ru_cur.borrow());
                        for name in ["IRCls.C0", "IRCls.C3", "IRCls.C16", "IRCls.C25", "IRCls.Added", "IRCls.Absent"] {
                            let k = Obj::<lean::Name>::of_str(name);
                            for map_idx in 0..2 {
                                let a = lookup(ir_cur.borrow().field(1).field(map_idx).downcast::<SMap<lean::Name, Any>>().unwrap(), k.borrow().erase());
                                let b = lookup(ru_cur.borrow().field(1).field(map_idx).downcast::<SMap<lean::Name, Any>>().unwrap(), k.borrow().erase());
                                match (a, b) {
                                    (Some(x), Some(y)) => assert!(same_nat_array(x, y)),
                                    (None, None) => {}
                                    _ => panic!("classExtension lookup mismatch for {name}"),
                                }
                            }
                        }
                    }
                }

                // 2. Lean.Meta.Match.Extension.extension: compare build_source_map_imported against real
                //    addImportedFn (confirms unboxed State = SMap) and fold_source_map_entries against addEntryFn.
                let m_ext_fn = rt.find_str("Lean.Meta.Match.Extension.extension").unwrap();
                let m_p = rt.call_values(m_ext_fn, Vec::new()).unwrap();
                let m_add_imp = m_p.borrow().field(2).to_owned();
                let m_add_entry = m_p.borrow().field(3).to_owned();
                let mk_match = |name: &str, v: usize| {
                    Obj::ctor(0, [Obj::<lean::Name>::of_str(name).erase(), Obj::scalar(v)], 0)
                };
                let m_arr1 = Obj::array((0..20).map(|i| mk_match(&format!("IRMatch.match_{i}"), i + 1)));
                let m_arr2 = Obj::array((16..24).map(|i| mk_match(&format!("IRMatch.match_{i}"), i + 100)));
                for arrays in [vec![], vec![m_arr1.clone(), m_arr2.clone()]] {
                    let lean_in = Obj::array(arrays.iter().cloned());
                    let ir_out = rt.apply_obj(m_add_imp.clone(), [lean_in, ctx.clone(), Obj::scalar(0)]).unwrap();
                    let ir_st = super::super::est_value_obj(rt, ir_out, "Match.Extension addImportedFn").unwrap();
                    let refs: Vec<Ref<'_>> = arrays.iter().map(|a| a.borrow()).collect();
                    let ru_st = build_source_map_imported(SourceMapKind::Match, &refs).unwrap();
                    assert!(ir_st.borrow().field(0).is_scalar() && ir_st.borrow().field(0).unbox() == 0);
                    assert!(ru_st.borrow().field(0).is_scalar() && ru_st.borrow().field(0).unbox() == 0);
                    let a = ir_st.borrow().field(1).downcast::<SMap<lean::Name, Any>>().unwrap();
                    let b = ru_st.borrow().field(1).downcast::<SMap<lean::Name, Any>>().unwrap();
                    assert!(same_stage1_smap(a, b, |x, y| x.same(y)), "Match.Extension map mismatch");
                    super::super::realize::certify_pure_root(rt, ru_st.borrow());
                    if !arrays.is_empty() {
                        let extra = Obj::array([
                            mk_match("IRMatch.match_2", 777),
                            mk_match("IRMatch.match_added", 888),
                        ].into_iter());
                        let mut ir_cur = ir_st;
                        for k in 0..extra.borrow().array_size() {
                            ir_cur = rt.apply_obj(m_add_entry.clone(), [ir_cur, extra.borrow().array_get(k).to_owned()]).unwrap();
                        }
                        let ru_cur = fold_source_map_entries(SourceMapKind::Match, ru_st, extra.borrow()).ok().unwrap();
                        super::super::realize::certify_pure_root(rt, ru_cur.borrow());
                        for name in ["IRMatch.match_0", "IRMatch.match_2", "IRMatch.match_17", "IRMatch.match_23", "IRMatch.match_added", "IRMatch.absent"] {
                            let k = Obj::<lean::Name>::of_str(name);
                            let a = lookup(ir_cur.borrow().field(1).downcast::<SMap<lean::Name, Any>>().unwrap(), k.borrow().erase()).map(Ref::unbox);
                            let b = lookup(ru_cur.borrow().field(1).downcast::<SMap<lean::Name, Any>>().unwrap(), k.borrow().erase()).map(Ref::unbox);
                            assert_eq!(a, b, "Match.Extension lookup mismatch for {name}");
                        }
                    }
                }
            });
        }).unwrap().join().unwrap();
    }

    #[test]
    fn build_namespaces_state_tracks_visibility_buckets_and_order() {
        let mk_mod = |name: &str, exported: bool| {
            let imp = Obj::<lean::Import>::new(Obj::<lean::Name>::of_str(name), false, exported, false);
            Obj::<lean::EffectiveImport>::new(imp, 2, true)
        };
        // Empty input: 1 bucket, size 0, stage1 = false.
        let empty_mods = Obj::<Array<lean::EffectiveImport>>::array_of(std::iter::empty());
        let empty_entries = Obj::array(std::iter::empty());
        let st_empty = build_namespaces_state(empty_mods.borrow(), empty_entries.borrow());
        let s_empty = st_empty.borrow().downcast::<SMap<lean::Name, Any>>().unwrap();
        assert!(!s_empty.field0());
        assert_eq!(s_empty.field1().size().small(), Some(0));
        assert_eq!(s_empty.field1().buckets().len(), 1);

        // Private -> private, private -> public upgrade, public -> private preservation, duplicates.
        let mods = Obj::<Array<lean::EffectiveImport>>::array_of([
            mk_mod("M0", false),
            mk_mod("M1", true),
            mk_mod("M2", false),
        ].into_iter());
        let n_priv = Obj::<lean::Name>::of_str("Ns.PrivOnly");
        let n_up = Obj::<lean::Name>::of_str("Ns.Upgrade");
        let n_pub = Obj::<lean::Name>::of_str("Ns.PubFirst");
        let n_dup = Obj::<lean::Name>::of_str("Ns.Dup");
        let entries = Obj::array([
            Obj::array([n_priv.clone().erase(), n_up.clone().erase(), n_dup.clone().erase()].into_iter()),
            Obj::array([n_up.clone().erase(), n_pub.clone().erase()].into_iter()),
            Obj::array([n_pub.clone().erase(), n_dup.clone().erase()].into_iter()),
        ].into_iter());
        let st = build_namespaces_state(mods.borrow(), entries.borrow());
        let s = st.borrow().downcast::<SMap<lean::Name, Any>>().unwrap();
        assert!(!s.field0());
        assert_eq!(s.field1().size().small(), Some(4));
        // capacity = 3 + 2 + 2 = 7, (7 * 4 / 3) = 9, nextPowerOfTwo = 16.
        assert_eq!(s.field1().buckets().len(), 16);
        assert_eq!(lookup(s, n_priv.borrow().erase()).map(Ref::unbox), Some(0));
        assert_eq!(lookup(s, n_up.borrow().erase()).map(Ref::unbox), Some(1));
        assert_eq!(lookup(s, n_pub.borrow().erase()).map(Ref::unbox), Some(1));
        assert_eq!(lookup(s, n_dup.borrow().erase()).map(Ref::unbox), Some(0));
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn build_namespaces_state_matches_lean_add_imported() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            super::super::super::set_imports(&["Lean".into()]);
            let mut layer = super::super::super::Meta::<Native>::load().expect("meta image");
            let mut elab = crate::elab::Elab::new(Native::new(
                crate::env::Store::empty(),
                crate::env::Env::new(Vec::new()),
                crate::info::Info::default(),
            ));
            layer.rt.with_test_elab(&mut elab, |rt| {
                let env_obj = super::super::environment(rt, Name::ANON).unwrap().into_obj();
                let opts = super::super::super::options::header(rt).unwrap().erase();
                let ctx = Obj::ctor(0, [env_obj.clone(), opts], 0);
                let hdr = super::super::header(rt, Name::ANON).unwrap();
                let modules = hdr.ref_handle().downcast::<lean::EnvironmentHeader>().unwrap().modules();
                let f = rt.find_str("_private.Lean.Namespace.0.Lean.namespacesExt").unwrap();
                let ext = rt.call_values(f, Vec::new()).unwrap();
                let add_imported = ext.borrow().field(2).to_owned();
                let n = modules.len();
                let mut per_mod = Vec::with_capacity(n);
                for i in 0..n {
                    let mut v = Vec::new();
                    if i % 3 == 0 {
                        v.push(Obj::<lean::Name>::of_str(&format!("Ns.Unique{i}")).erase());
                    }
                    if i % 2 == 0 {
                        v.push(Obj::<lean::Name>::of_str(&format!("Ns.Shared{}", i % 11)).erase());
                    }
                    per_mod.push(Obj::array(v.into_iter()));
                }
                let ordered = Obj::array(per_mod.into_iter());
                let out = rt.apply_obj(add_imported, [ordered.clone(), ctx, Obj::scalar(0)]).unwrap();
                let lean_st = super::super::est_value_obj(rt, out, "namespacesExt").unwrap();
                let rust_st = build_namespaces_state(modules, ordered.borrow());
                let ls = lean_st.borrow().downcast::<SMap<lean::Name, Any>>().unwrap();
                let rs = rust_st.borrow().downcast::<SMap<lean::Name, Any>>().unwrap();
                assert_eq!(ls.field0(), rs.field0());
                assert_eq!(ls.field1().size().small(), rs.field1().size().small());
                assert_eq!(ls.field1().buckets().len(), rs.field1().buckets().len());
                for b in 0..ls.field1().buckets().len() {
                    let mut lb = ls.field1().buckets().get(b).unwrap();
                    let mut rb = rs.field1().buckets().get(b).unwrap();
                    loop {
                        match (lb.view(), rb.view()) {
                            (AssocListView::Nil, AssocListView::Nil) => break,
                            (AssocListView::Cons(lc), AssocListView::Cons(rc)) => {
                                assert!(name_eq(lc.key(), rc.key()), "bucket {b} key mismatch");
                                assert_eq!(lc.value().unbox(), rc.value().unbox(), "bucket {b} visibility mismatch");
                                lb = lc.tail();
                                rb = rc.tail();
                            }
                            _ => panic!("bucket {b} length mismatch"),
                        }
                    }
                }
            });
        }).unwrap().join().unwrap();
    }
}
