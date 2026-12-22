//! Fast Rust implementation of `Lean.KeyedDeclsAttribute.ExtensionState.insert`, matching Lean 4.35
//! bit-for-bit with single-pass FBIP `SMap` / `Std.DHashMap` and `PHashSet` updates when exclusive.
#![forbid(unsafe_code)]
use super::MetaHost;
use super::phm::{self, Keys};
use crate::core::Core;
use lean_rt::interp::{R, Rt};
use lean_rt::obj::{Any, Obj, Ref};
use lean_rt::views::{
    AssocList, AssocListMut, AssocListView, HashMapRaw, Name, PhmEntryView, PhmNode, PhmNodeView,
};
use std::convert::Infallible;

type H<C> = MetaHost<C>;
type Bucket = AssocList<Name, Any>;
type NameHashMap = HashMapRaw<Name, Any>;

struct NamePhmKeys;

impl Keys<Name> for NamePhmKeys {
    type Error = Infallible;
    #[inline(always)]
    fn hash(&mut self, key: Ref<Name>) -> Result<u64, Infallible> {
        Ok(lean_rt::name::hash(key))
    }
    #[inline(always)]
    fn equal(&mut self, key: Ref<Name>, other: Ref<Name>) -> Result<bool, Infallible> {
        Ok(lean_rt::name::eq(key, other))
    }
}

#[inline(always)]
fn scramble_idx(hash: u64, len: usize) -> usize {
    let fold = hash ^ (hash >> 32);
    ((fold ^ (fold >> 16)) as usize) & (len - 1)
}

#[inline]
fn dhashmap_find<'a>(map: Ref<'a, NameHashMap>, hash: u64, key: Ref<'_, Name>) -> Option<Ref<'a, Any>> {
    let buckets = map.buckets();
    let len = buckets.len();
    if len == 0 {
        return None;
    }
    let mut bucket = buckets.get(scramble_idx(hash, len))?;
    while let AssocListView::Cons(entry) = bucket.view() {
        if lean_rt::name::eq(key, entry.key()) {
            return Some(entry.value());
        }
        bucket = entry.tail();
    }
    None
}

/// Single-pass `Std.DHashMap.Internal.Raw₀.insert` prepending `elem` onto the `List` at `key`,
/// preserving exact Lean 4.35 bucket layout, collision order, and resize threshold (`size * 4 / 3 > n`).
fn dhashmap_prepend_name(
    map: Obj<NameHashMap>,
    hash: u64,
    key: Obj<Name>,
    elem: Obj,
) -> Option<Obj<NameHashMap>> {
    let size = map.borrow().size().to_machine::<usize>()?;
    let n = map.borrow().buckets().len();
    if n == 0 || !n.is_power_of_two() {
        return None;
    }
    let idx = scramble_idx(hash, n);
    let found = {
        let mut bucket = map.borrow().buckets().get(idx)?;
        let mut hit = false;
        while let AssocListView::Cons(entry) = bucket.view() {
            if lean_rt::name::eq(key.borrow(), entry.key()) {
                hit = true;
                break;
            }
            bucket = entry.tail();
        }
        hit
    };
    let mut map = map.into_mut();
    let mut buckets = map.replace_buckets(Obj::empty());
    let bucket = buckets.replace(idx, Obj::<Bucket>::nil());
    if found {
        let mut prefix = Vec::new();
        let mut rest = bucket;
        loop {
            let AssocListView::Cons(entry) = rest.borrow().view() else {
                unreachable!("verified key missing in DHashMap bucket");
            };
            let matching = lean_rt::name::eq(key.borrow(), entry.key());
            let AssocListMut::Cons(mut entry) = rest.into_mut() else {
                unreachable!("a bucket entry");
            };
            if matching {
                entry.set_key(key);
                entry.update_value(|old| Obj::ctor(1, [elem, old], 0));
                rest = entry.into_obj();
                break;
            }
            rest = entry.replace_tail(Obj::<Bucket>::nil());
            prefix.push(entry);
        }
        for mut entry in prefix.into_iter().rev() {
            entry.set_tail(rest);
            rest = entry.into_obj();
        }
        buckets.put(idx, rest);
    } else {
        let list = Obj::ctor(1, [elem, Obj::scalar(0)], 0);
        buckets.put(idx, Obj::<Bucket>::cons(key, list, bucket));
        let next_size = size + 1;
        map.set_size(Obj::small(next_size));
        if next_size * 4 / 3 > n {
            let new_n = n * 2;
            let mut expanded = Obj::array_of((0..new_n).map(|_| Obj::<Bucket>::nil()));
            for j in 0..n {
                let mut b = buckets.replace(j, Obj::<Bucket>::nil());
                while let AssocListView::Cons(entry) = b.borrow().view() {
                    let k = scramble_idx(lean_rt::name::hash(entry.key()), new_n);
                    let AssocListMut::Cons(mut entry) = b.into_mut() else {
                        unreachable!("a bucket entry");
                    };
                    b = entry.replace_tail(expanded.replace(k, Obj::<Bucket>::nil()));
                    expanded.put(k, entry.into_obj());
                }
            }
            buckets = expanded;
        }
    }
    map.set_buckets(buckets);
    Some(map.into_obj())
}

#[inline]
fn phm_slot_empty(root: Ref<'_, PhmNode<Name, Any>>, hash: u64) -> bool {
    match root.view() {
        PhmNodeView::Entries(n) => matches!(
            n.es().get((hash & 31) as usize).expect("32 entries").view(),
            PhmEntryView::Null
        ),
        PhmNodeView::Collision(_) => false,
    }
}

/// Core `Lean.KeyedDeclsAttribute.ExtensionState.insert` on owned `state` and owned `entry`.
/// Returns `Ok(next_state)` on normal paths, or `Err((state, entry))` if any runtime layout is unexpected.
pub(super) fn add_entry_core(state: Obj, entry: Obj) -> Result<Obj, (Obj, Obj)> {
    let valid_shapes = {
        let s = state.borrow();
        let e = entry.borrow();
        !s.is_scalar()
            && s.obj_tag() == 0
            && s.num_objs() == 4
            && !e.is_scalar()
            && e.obj_tag() == 0
            && e.num_objs() == 2
            && !e.field(0).is_scalar()
            && e.field(0).obj_tag() == 0
            && e.field(0).num_objs() == 2
            && !s.field(1).is_scalar()
            && s.field(1).obj_tag() == 0
            && s.field(1).num_objs() == 2
    };
    if !valid_shapes {
        return Err((state, entry));
    }
    let (olean, key_obj, decl_obj, key_hash, decl_hash) = {
        let olean = entry.borrow().field(0);
        let Ok(key) = olean.field(0).downcast::<Name>() else { return Err((state, entry)); };
        let Ok(decl) = olean.field(1).downcast::<Name>() else { return Err((state, entry)); };
        (
            olean.to_owned(),
            key.to_owned(),
            decl.to_owned(),
            lean_rt::name::hash(key),
            lean_rt::name::hash(decl),
        )
    };
    let stage1 = state.borrow().field(1).scalar_field::<u8>(2, 0) != 0;
    let skip_erase = match state.borrow().field(3).downcast::<PhmNode<Name, Any>>() {
        Ok(erased) => phm_slot_empty(erased, decl_hash),
        Err(_) => return Err((state, entry)),
    };
    if state.borrow().field(2).downcast::<PhmNode<Name, Any>>().is_err() {
        return Err((state, entry));
    }
    if stage1 {
        if state.borrow().field(1).field(0).downcast::<NameHashMap>().is_err() {
            return Err((state, entry));
        }
    } else if state.borrow().field(1).field(0).downcast::<NameHashMap>().is_err()
        || state.borrow().field(1).field(1).downcast::<PhmNode<Name, Any>>().is_err()
    {
        return Err((state, entry));
    }

    let mut state = if state.is_exclusive() { state } else { state.borrow().copy_ctor() };
    // 1. newEntries := entry.toOLeanEntry :: state.newEntries
    let old_new = state.replace(0, Obj::scalar(0));
    state.set(0, Obj::ctor(1, [olean, old_new], 0));

    // 2. table := state.table.insert entry
    let old_table = state.replace(1, Obj::scalar(0));
    let mut table = if old_table.is_exclusive() { old_table } else { old_table.borrow().copy_ctor() };
    if stage1 {
        let map1 = table.replace(0, Obj::scalar(0)).downcast::<NameHashMap>().expect("verified HashMapRaw");
        let Some(new_map1) = dhashmap_prepend_name(map1, key_hash, key_obj, entry) else {
            unreachable!("malformed HashMapRaw in KeyedDeclsAttribute.table");
        };
        table.set(0, new_map1.erase());
    } else {
        let existing = {
            let map2 = table.borrow().field(1).downcast::<PhmNode<Name, Any>>().expect("verified PHashMap");
            match phm::phm_find(map2, key_hash, |k| NamePhmKeys.equal(key_obj.borrow(), k)).unwrap() {
                Some((_, vs)) => Some(vs.to_owned()),
                None => {
                    let map1 = table.borrow().field(0).downcast::<NameHashMap>().expect("verified HashMapRaw");
                    dhashmap_find(map1, key_hash, key_obj.borrow()).map(Ref::to_owned)
                }
            }
        };
        let new_list = Obj::ctor(1, [entry, existing.unwrap_or_else(|| Obj::scalar(0))], 0);
        let map2 = table.replace(1, Obj::scalar(0)).downcast::<PhmNode<Name, Any>>().expect("verified PHashMap");
        let new_map2 = phm::phm_insert(&mut NamePhmKeys, map2, key_hash, 1, key_obj, new_list).unwrap();
        table.set(1, new_map2.erase());
    }
    state.set(1, table);

    // 3. declNames := state.declNames.insert entry.declName
    let decl_names = state.replace(2, Obj::scalar(0)).downcast::<PhmNode<Name, Any>>().expect("verified PHashSet");
    let new_decl_names = phm::phm_insert(&mut NamePhmKeys, decl_names, decl_hash, 1, decl_obj.clone(), Obj::scalar(0)).unwrap();
    state.set(2, new_decl_names.erase());

    // 4. erased := state.erased.erase entry.declName
    if !skip_erase {
        let erased = state.replace(3, Obj::scalar(0)).downcast::<PhmNode<Name, Any>>().expect("verified PHashSet");
        let new_erased = phm::phm_erase(&mut NamePhmKeys, erased, decl_hash, decl_obj.borrow()).unwrap();
        state.set(3, new_erased.erase());
    }
    Ok(state)
}

/// Fast path for `scoped_state` when `add` is `KeyedDeclsAttribute.ExtensionState.insert`.
pub(super) fn add_entry_direct<C: Core>(
    rt: &mut Rt<H<C>>,
    add: &Obj,
    state: Obj,
    entry: Obj,
) -> R<Obj> {
    match add_entry_core(state, entry) {
        Ok(next) => Ok(next),
        Err((state, entry)) => rt.apply_obj(add.clone(), [state, entry]),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use lean_rt::typed::Erased;

    fn structural_eq(a: Ref<'_>, b: Ref<'_>) -> bool {
        if a.same(b) {
            return true;
        }
        if a.is_scalar() || b.is_scalar() {
            return a.is_scalar() && b.is_scalar() && a.unbox() == b.unbox();
        }
        if a.obj_tag() != b.obj_tag() {
            return false;
        }
        match a.object_kind() {
            lean_rt::obj::ObjKind::String => a.str() == b.str(),
            lean_rt::obj::ObjKind::Array => {
                let n = a.array_size();
                if n != b.array_size() { return false; }
                (0..n).all(|i| structural_eq(a.array_get(i), b.array_get(i)))
            }
            lean_rt::obj::ObjKind::Ctor(_) => {
                let n = a.num_objs();
                if n != b.num_objs() || a.scalars() != b.scalars() {
                    return false;
                }
                for i in 0..n {
                    if !structural_eq(a.field(i), b.field(i)) {
                        return false;
                    }
                }
                true
            }
            _ => a.same(b),
        }
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn keyed_decls_insert_matches_lean() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            super::super::set_imports(&["Lean".into()]);
            let mut layer = super::super::Meta::<Native>::load().expect("meta image");
            let rt = &mut layer.rt;
            let r = lean_rt::calls::scoped_exts_ref(rt).unwrap();
            let registered = r.borrow().get_owned().erase();
            let mut descr = None;
            for k in 0..registered.borrow().array_size() {
                let scoped = registered.borrow().array_get(k);
                let ext = scoped.field(1);
                if let Ok(n) = ext.field(1).downcast::<Name>()
                    && lean_rt::name::to_string(n) == "Lean.Elab.macroAttribute"
                {
                    descr = Some(scoped.field(0).to_owned());
                    break;
                }
            }
            let descr = descr.expect("macroAttribute descr");
            let add = descr.borrow().field(4).to_owned();
            let out = lean_rt::calls::scoped_env_extension_mk_initial(rt, Erased, Erased, Erased, descr.clone(), Erased).unwrap();
            let template = out.into_result().unwrap_or_else(|_| panic!("mkInitial")).erase();
            let init_state = template.borrow().field(0).field(0).field(0).to_owned();

            // Stage 1: test 40 inserts across unique keys, repeated keys, and DHashMap expansions.
            let mut lean_s = init_state.clone();
            let mut rust_s = init_state.clone();
            for i in 0..40usize {
                let key = Obj::<Name>::of_str(&format!("Test.Key.k{}", i % 19)).erase();
                let decl = Obj::<Name>::of_str(&format!("Test.Decl.d{i}")).erase();
                let olean = Obj::ctor(0, [key, decl], 0);
                let mut attr_entry = Obj::ctor(0, [olean, Obj::scalar(i + 1)], 1);
                attr_entry.set_scalar_field::<u8>(2, 0, 0);
                lean_s = rt.apply_obj(add.clone(), [lean_s, attr_entry.clone()]).unwrap();
                rust_s = add_entry_core(rust_s, attr_entry).ok().expect("rust insert stage1");
                assert!(structural_eq(lean_s.borrow(), rust_s.borrow()), "stage1 mismatch at i={i}");
            }

            // Stage 2 (`stage1 = false`): switch table and test PHashMap inserts (hitting map1 and map2).
            let mut t = lean_s.borrow().field(1).copy_ctor();
            t.set_scalar_field::<u8>(2, 0, 0);
            let mut lean_s2 = lean_s.borrow().copy_ctor();
            lean_s2.set(1, t);
            let mut rust_s2 = lean_s2.clone();
            for i in 0..10usize {
                let key = Obj::<Name>::of_str(&format!("Test.Key.k{}", if i < 5 { i } else { 100 + i })).erase();
                let decl = Obj::<Name>::of_str(&format!("Test.Decl.s2_{i}")).erase();
                let olean = Obj::ctor(0, [key, decl], 0);
                let mut attr_entry = Obj::ctor(0, [olean, Obj::scalar(100 + i)], 1);
                attr_entry.set_scalar_field::<u8>(2, 0, 0);
                lean_s2 = rt.apply_obj(add.clone(), [lean_s2, attr_entry.clone()]).unwrap();
                rust_s2 = add_entry_core(rust_s2, attr_entry).ok().expect("rust insert stage2");
                assert!(structural_eq(lean_s2.borrow(), rust_s2.borrow()), "stage2 mismatch at i={i}");
            }
        }).unwrap().join().unwrap();
    }
}
