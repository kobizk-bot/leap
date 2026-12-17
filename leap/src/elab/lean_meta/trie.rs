//! Lean.Data.Trie's UTF-8 byte traversal and path copying, in Lean's child order.
#![forbid(unsafe_code)]
use super::MetaHost;
use crate::core::Core;
use lean_rt::containers::ByteArray;
use lean_rt::interp::{R, Rt};
use lean_rt::obj::{Any, Obj, Ref};
use lean_rt::typed::Erased;
use lean_rt::view::{Opt, Str};
use lean_rt::views::{DataTrie, DataTrieMut, DataTrieView as V};

type H<C> = MetaHost<C>;

type Trie = DataTrie<Any>;

/// The value at node `t`.
fn value(t: Ref<'_, Trie>) -> Ref<'_, Opt<Any>> {
    match t.view() {
        V::Leaf(l) => l.field0(),
        V::Node1(n) => n.field0(),
        V::Node(n) => n.field0(),
    }
}

/// `find?` of `key` in `t`; `None` where a node has fewer children than bytes, which `get!` reports from Lean's code.
fn find_in(t: Ref<'_, Trie>, key: &[u8]) -> Option<Obj<Opt<Any>>> {
    let mut t = t;
    for &byte in key {
        t = match t.view() {
            V::Leaf(_) => return Some(Obj::none()),
            V::Node1(n) if n.field1() == byte => n.field2(),
            V::Node1(_) => return Some(Obj::none()),
            V::Node(n) => {
                let Some(i) = n.field1().as_slice().iter().position(|&b| b == byte) else { return Some(Obj::none()) };
                n.field2().get(i)?
            }
        };
    }
    Some(value(t).to_owned())
}

/// A missing key's suffix. The callback is called exactly once, on none, as insertEmpty does.
fn suffix<C: Core>(rt: &mut Rt<H<C>>, key: &[u8], f: Ref<'_>) -> R<Obj<Trie>> {
    let value: Obj = rt.apply_obj(f.to_owned(), [Obj::<Opt<Any>>::none().erase()])?;
    let mut tree = Obj::<Trie>::leaf(Obj::some(value));
    for &byte in key.iter().rev() {
        tree = Obj::<Trie>::node1(Obj::none(), byte, tree);
    }
    Ok(tree)
}

/// `upsert` of `key` in owned `t` with `f`, updating exclusive nodes and child arrays in place.
fn upsert_in<C: Core>(rt: &mut Rt<H<C>>, t: Obj<Trie>, key: &[u8], f: Ref<'_>) -> R<Obj<Trie>> {
    if key.is_empty() {
        return match t.into_mut() {
            DataTrieMut::Leaf(l) => l.try_update_field0(|old| Ok(Obj::some(rt.apply_obj(f.to_owned(), [old.erase()])?))).map(lean_rt::views::DataTrieLeafMut::into_obj),
            DataTrieMut::Node1(n) => n.try_update_field0(|old| Ok(Obj::some(rt.apply_obj(f.to_owned(), [old.erase()])?))).map(lean_rt::views::DataTrieNode1Mut::into_obj),
            DataTrieMut::Node(n) => n.try_update_field0(|old| Ok(Obj::some(rt.apply_obj(f.to_owned(), [old.erase()])?))).map(lean_rt::views::DataTrieNodeMut::into_obj),
        };
    }
    let byte = key[0];
    let rest = &key[1..];
    match t.borrow().view() {
        V::Leaf(l) => {
            let val = l.field0().to_owned();
            drop(t);
            let tail = suffix(rt, rest, f)?;
            Ok(Obj::<Trie>::node1(val, byte, tail))
        }
        V::Node1(n) => {
            let old = n.field1();
            if byte == old {
                let DataTrieMut::Node1(n) = t.into_mut() else { unreachable!("a node1") };
                n.try_update_field2(|child| upsert_in(rt, child, rest, f)).map(lean_rt::views::DataTrieNode1Mut::into_obj)
            } else {
                let (val, child) = (n.field0().to_owned(), n.field2().to_owned());
                drop(t);
                let tail = suffix(rt, rest, f)?;
                let bytes = Obj::<ByteArray>::of_slice(&[byte, old]);
                let children = Obj::array_of([tail, child].into_iter());
                Ok(Obj::<Trie>::node(val, bytes, children))
            }
        }
        V::Node(n) => {
            let found = n.field1().as_slice().iter().position(|&b| b == byte);
            let clen = n.field2().len();
            match found {
                Some(index) if index >= clen => Ok(t),
                Some(index) => {
                    let DataTrieMut::Node(n) = t.into_mut() else { unreachable!("a node") };
                    n.try_update_field2(|children| children.try_update(index, |child| upsert_in(rt, child, rest, f)))
                        .map(lean_rt::views::DataTrieNodeMut::into_obj)
                }
                None => {
                    let tail = suffix(rt, rest, f)?;
                    let DataTrieMut::Node(mut n) = t.into_mut() else { unreachable!("a node") };
                    n.update_field1(|bytes| bytes.push(byte));
                    n.update_field2(|children| children.push(tail));
                    Ok(n.into_obj())
                }
            }
        }
    }
}

/// A key's bytes.
fn bytes(k: Ref<'_, Str>) -> &[u8] {
    k.bytes()
}

lean_rt::prim! {
    fn find[C: Core](rt: H<C>) for lean_rt::overrides::TrieFind => (_a, t, k) -> Obj<Opt<Any>> {
        match find_in(t, bytes(k)) {
            Some(v) => Ok(v),
            None => rt.fallback_fn((Erased, t, k)),
        }
    }
}

lean_rt::prim! {
    fn find_red_arg[C: Core](rt: H<C>) for lean_rt::overrides::TrieFindRedArg => (t, k) -> Obj<Opt<Any>> {
        match find_in(t, bytes(k)) {
            Some(v) => Ok(v),
            None => rt.fallback_fn((t, k)),
        }
    }
}

lean_rt::prim! {
    fn upsert[C: Core](rt: H<C>) for lean_rt::overrides::TrieUpsert => (_a, t, k, f) -> Obj<Trie> {
        upsert_in(rt, t, bytes(k), f.borrow())
    }
}

lean_rt::prim! {
    fn upsert_red_arg[C: Core](rt: H<C>) for lean_rt::overrides::TrieUpsertRedArg => (t, k, f) -> Obj<Trie> {
        upsert_in(rt, t, bytes(k), f.borrow())
    }
}

pub fn register<C: Core>(rt: &mut Rt<H<C>>) {
    rt.over_sig(find::<C>());
    rt.over_sig(find_red_arg::<C>());
    rt.over_sig(upsert::<C>());
    rt.over_sig(upsert_red_arg::<C>());
}

#[cfg(test)]
mod tests {
    use super::*;
    use lean_rt::{interp::{Kind, Own}, ir::{DeclHead, Param, Ty}};

    /// Whether the tries `a` and `b` have the same shape and the same values.
    fn same(a: Ref<'_, Trie>, b: Ref<'_, Trie>) -> bool {
        let values = match (value(a).get(), value(b).get()) {
            (None, None) => true,
            (Some(x), Some(y)) => x.same(y),
            _ => false,
        };
        values && match (a.view(), b.view()) {
            (V::Leaf(_), V::Leaf(_)) => true,
            (V::Node1(x), V::Node1(y)) => x.field1() == y.field1() && same(x.field2(), y.field2()),
            (V::Node(x), V::Node(y)) => x.field1().as_slice() == y.field1().as_slice()
                && x.field2().len() == y.field2().len()
                && x.field2().iter().zip(y.field2().iter()).all(|(p, q)| same(p, q)),
            _ => false,
        }
    }

    lean_rt::prim! {
        /// The callback: one more than the value it is given (an `Option Nat`), starting from one.
        fn update[C: Core](rt: H<C>, value: Ref) -> Obj {
            Ok(Obj::scalar(if value.is_scalar() { 1 } else { value.field(0).unbox() + 1 }))
        }
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn native_string_tries_match_lean_for_utf8_branches_prefixes_and_shared_updates() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            super::super::set_imports(&["Lean".into()]);
            let mut layer = super::super::Meta::<Native>::load().expect("meta image");
            let rt = &mut layer.rt;
            let upsert_ir = rt.ir_fn::<lean_rt::overrides::TrieUpsertRedArg>().unwrap();
            let find_ir = rt.ir_fn::<lean_rt::overrides::TrieFindRedArg>().unwrap();
            let callback = rt.fun_id_of(Obj::<lean_rt::views::Name>::of_str("trieTestUpdate").borrow());
            rt.fns[callback as usize].head = Some(DeclHead::new(rt.fns[callback as usize].name(),
                vec![Param { x: 0, borrow: true, ty: Ty::Object }], Ty::Object, None).into());
            rt.fns[callback as usize].kind = Kind::prim(update::<Native>().imp, Own::Borrow);
            let callback = lean_rt::obj::Obj::closure_of(callback, 1, Vec::new());
            let mut actual = Obj::<Trie>::leaf(Obj::none());
            let mut expected = actual.clone();
            let mut keys = vec!["".to_owned(), "a".into(), "ab".into(), "abc".into(), "αβ".into(), "\0".into()];
            keys.extend((0..100).map(|i| format!("{}{}{}", char::from(b'a' + (i % 25) as u8), i % 11, ["", "β", "α.x"][i % 3])));
            for pass in 0..3 {
                for key in keys.iter().rev() {
                    let key = Obj::<Str>::string_of(key);
                    expected = rt.call_ir_sig(upsert_ir, (expected, key.borrow(), callback.clone())).unwrap();
                    actual = upsert_in(rt, actual, key.borrow().bytes(), callback.borrow()).unwrap();
                    assert!(same(expected.borrow(), actual.borrow()), "pass {pass}");
                    for query in [key.borrow().as_str(), "missing", "α", "", "ab"] {
                        let query = Obj::<Str>::string_of(query);
                        let want = rt.call_ir_sig(find_ir, (expected.borrow(), query.borrow())).unwrap();
                        let got = find_in(actual.borrow(), query.borrow().bytes()).unwrap();
                        match (want.borrow().get(), got.borrow().get()) {
                            (None, None) => {}
                            (Some(x), Some(y)) => assert!(x.same(y)),
                            _ => panic!("find? differs for {}", query.borrow().as_str()),
                        }
                    }
                }
            }
        }).unwrap().join().unwrap();
    }
}
