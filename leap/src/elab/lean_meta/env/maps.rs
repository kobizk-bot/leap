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

fn assoc_erase(
    list: Obj<AssocList<lean::Name, Any>>,
    key: Ref<'_, lean::Name>,
) -> Obj<AssocList<lean::Name, Any>> {
    match list.into_mut() {
        AssocListMut::Nil => Obj::<AssocList<lean::Name, Any>>::nil(),
        AssocListMut::Cons(mut c) => {
            let matched = match c.get().view() {
                AssocListView::Cons(v) => name_eq(v.key(), key),
                AssocListView::Nil => unreachable!("AssocListMut::Cons"),
            };
            if matched {
                c.replace_tail(Obj::<AssocList<lean::Name, Any>>::nil())
            } else {
                c.update_tail(|tail| assoc_erase(tail, key));
                c.into_obj()
            }
        }
    }
}

/// `Std.DHashMap.Internal.Raw₀.erase` for `Name` keys, copying only the affected bucket when shared.
pub(super) fn hashmap_raw_erase_name(
    map: Obj<HashMapRaw<lean::Name, Any>>,
    key: Ref<'_, lean::Name>,
) -> Obj<HashMapRaw<lean::Name, Any>> {
    let len = map.borrow().buckets().len();
    if len == 0 {
        return map;
    }
    let idx = bucket_index(name_hash(key), len);
    if !assoc_contains(map.borrow().buckets().get(idx).expect("a bucket"), key) {
        return map;
    }
    let old_size = map.borrow().size().to_machine::<usize>().expect("HashMapRaw size");
    let mut map = map.into_mut();
    map.set_size(Obj::small(old_size.saturating_sub(1)));
    map.update_buckets(|mut buckets| {
        buckets.update(idx, |bkt| assoc_erase(bkt, key));
        buckets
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

/// Build `Lean.namespacesExt`'s imported state (`SMap Name Environment.Visibility` in stage 2) directly
/// from `env.header.modules` and `importedEntries`, matching `Lean/Namespace.lean`'s `addImportedFn`:
/// `Environment.Visibility.private = 0`, `.public = 1`, bucket count `(capacity * 4 / 3).nextPowerOfTwo`,
/// prepending new keys and updating duplicates in place (`public` dominates `private`).
pub(super) fn build_namespaces_state(
    modules: Ref<'_, Array<lean::EffectiveImport>>,
    entries: Ref<'_>,
) -> Obj {
    let n = modules.len().min(entries.array_size());
    let mut capacity = 0usize;
    for m in 0..entries.array_size() {
        capacity += entries.array_get(m).array_size();
    }
    let nbuckets = ((capacity * 4) / 3).max(1).next_power_of_two();
    let mut heads = vec![u32::MAX; nbuckets];
    let mut nodes: Vec<(Ref<'_>, u8, u32)> = Vec::with_capacity(capacity.min(65536));
    for m in 0..n {
        let mod_entries = entries.array_get(m);
        let len = mod_entries.array_size();
        if len == 0 {
            continue;
        }
        let vis: u8 = if modules.get(m).expect("effective import").to_import().is_exported() { 1 } else { 0 };
        for k in 0..len {
            let e = mod_entries.array_get(k);
            let idx = bucket_index(name_hash_any(e), nbuckets);
            let mut cur = heads[idx];
            let mut found = false;
            while cur != u32::MAX {
                let node = &mut nodes[cur as usize];
                if name_eq_any(node.0, e) {
                    // Match `AssocList.Const.alter`: replace key with `e`, keep `.public` (1) if already public.
                    node.0 = e;
                    if node.1 == 0 && vis == 1 {
                        node.1 = 1;
                    }
                    found = true;
                    break;
                }
                cur = node.2;
            }
            if !found {
                let id = nodes.len() as u32;
                nodes.push((e, vis, heads[idx]));
                heads[idx] = id;
            }
        }
    }
    let mut chain = Vec::new();
    let buckets = Obj::<Array<AssocList<Any, Any>>>::array_of(heads.into_iter().map(|head| {
        if head == u32::MAX {
            return Obj::<AssocList<Any, Any>>::nil();
        }
        chain.clear();
        let mut cur = head;
        while cur != u32::MAX {
            chain.push(cur);
            cur = nodes[cur as usize].2;
        }
        let mut list = Obj::<AssocList<Any, Any>>::nil();
        for &id in chain.iter().rev() {
            let (key, vis, _) = nodes[id as usize];
            list = Obj::<AssocList<Any, Any>>::cons(key.to_owned(), Obj::scalar(vis as usize), list);
        }
        list
    }));
    let m1 = Obj::<HashMapRaw<Any, Any>>::new(Obj::small(nodes.len()), buckets);
    let empty_entries = Obj::array_of((0..32).map(|_| Obj::<lean::PhmEntry<Any, Any, lean::PhmNode<Any, Any>>>::null()));
    let m2 = Obj::<lean::PhmNode<Any, Any>>::entries(empty_entries);
    Obj::<SMap<Any, Any>>::new(false, m1, m2).erase()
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
