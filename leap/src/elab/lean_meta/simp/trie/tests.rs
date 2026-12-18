#![forbid(unsafe_code)]
use crate::elab::lean_meta::lend::Lend as _;
use super::*;
use super::super::super::test_util::{call_prim_obj, force_ir, named_with_hash};
use lean_rt::obj::*;
use lean_rt::typed::Value;

fn key_lt(a: Ref<'_>, b: Ref<'_>) -> bool {
    key_lt_typed(a.downcast().unwrap(), b.downcast().unwrap())
}

pub(super) fn test_key(j: usize) -> Obj {
    let t = j % 7;
    if matches!(t, 0 | 1 | 5) {
        return Obj::scalar(t);
    }
    if t == 2 {
        let literal = Obj::ctor(
            (j % 2) as u8,
            [if j % 2 == 0 { Obj::scalar(j) } else { Obj::string(&format!("lit{j}")) }],
            0,
        );
        return Obj::ctor(2, [literal], 0);
    }
    let name = Obj::<lean::Name>::of_str(&format!("TrieTest.k{}", j % 5)).erase();
    if t == 6 {
        Obj::ctor(6, [name, Obj::scalar(j % 3), Obj::scalar(j % 4)], 0)
    } else {
        Obj::ctor(t as u8, [name, Obj::scalar(j % 3)], 0)
    }
}

pub(super) fn same(a: Ref<'_>, b: Ref<'_>) {
    assert_eq!(a.tag(), b.tag());
    if a.tag() == 0 {
        assert!(a.field(0).same(b.field(0)));
        same(a.field(1), b.field(1));
        return;
    }
    if a.tag() == 3 {
        assert!(a.field(0).same(b.field(0)));
        assert!(a.field(1).same(b.field(1)));
        assert!(a.field(2).same(b.field(2)));
        return;
    }
    let (av, bv, ac, bc) = (a.field(0), b.field(0), a.field(1), b.field(1));
    assert_eq!(av.array_size(), bv.array_size());
    for j in 0..av.array_size() {
        assert!(av.array_get(j).same(bv.array_get(j)));
    }
    assert_eq!(ac.array_size(), bc.array_size());
    for j in 0..ac.array_size() {
        let (a, b) = (ac.array_get(j), bc.array_get(j));
        assert!(a.field(0).same(b.field(0)));
        same(a.field(1), b.field(1));
    }
}

#[test]
#[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
fn simp_trie_insertion_equals_lean_including_replacement_and_shared_versions() {
    std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
        type Native = crate::meta::Meta;
        super::super::super::set_imports(&["Lean".into()]);
        let mut layer = super::super::super::Meta::<Native>::load().expect("meta image");
        let mut e = crate::elab::Elab::new(Native::new(crate::env::Store::empty(), crate::env::Env::new(Vec::new()), crate::info::Info::default()));
        layer.rt.with_test_elab(&mut e, |rt| {
            let f = rt.fns.iter().position(|f| f.name().to_string() == <lean_rt::overrides::DiscrTreeInsertAuxSimpTheorem as lean_rt::typed::Signature>::NAME).expect("simp trie insertion") as u32;
            force_ir(rt, f);
            let mut versions = Vec::new();
            let cmp = rt.find_str("Lean.Meta.DiscrTree.Key.lt").unwrap();
            force_ir(rt, cmp);
            let name_lt = rt.find_str("Lean.Name.quickLt").unwrap();
            force_ir(rt, name_lt);

            let mut cases: Vec<Obj> = (0..35).map(test_key).collect();
            let big = Obj::ctor(
                2,
                [Obj::ctor(0, [Obj::<Nat>::of_big(num_bigint::BigInt::from(1u64) << 100).erase()], 0)],
                0,
            );
            cases.push(big);
            for name in ["Order.a", "Order.b", "Order.a.x", "Order.b.x"] {
                // Exercise the structural tie breaker without relying on a natural hash collision.
                cases.push(Obj::ctor(4, [named_with_hash(name, Some(42)), Obj::scalar(0)], 0));
            }
            for a in &cases {
                for b in &cases {
                    let expected = rt.call_values_scalar(cmp, vec![Value::Obj(a.clone()), Value::Obj(b.clone())]).unwrap() != 0;
                    assert_eq!(key_lt(a.borrow(), b.borrow()), expected);
                }
            }
            let search = rt.fns.iter().position(|f| f.name().to_string() == "Array.binSearchAux._at_._private.Lean.Meta.DiscrTree.Main.0.Lean.Meta.DiscrTree.getMatchLoop.spec_0._redArg").unwrap() as u32;
            force_ir(rt, search);
            cases.sort_by(|a, b| {
                if key_lt(a.borrow(), b.borrow()) {
                    std::cmp::Ordering::Less
                } else if key_lt(b.borrow(), a.borrow()) {
                    std::cmp::Ordering::Greater
                } else {
                    std::cmp::Ordering::Equal
                }
            });
            let mut entries = Vec::new();
            for (i, key) in cases.iter().enumerate() {
                for j in 0..2 {
                    entries.push(Obj::ctor(0, [key.clone(), Obj::scalar(i * 2 + j)], 0));
                }
            }
            let array = Obj::array(entries.iter().cloned());
            for lo in [0, entries.len() / 3, entries.len() - 1] {
                for hi in [lo, (lo + entries.len() - 1) / 2, entries.len() - 1] {
                    for key in &entries {
                        let mk_args = || vec![
                            Value::Obj(array.clone()),
                            Value::Obj(key.clone()),
                            Value::Obj(Obj::scalar(lo)),
                            Value::Obj(Obj::scalar(hi)),
                        ];
                        let expected = rt.call_values(search, mk_args()).unwrap();
                        let actual = call_prim_obj(rt, search, find_key::<Native>().typed(), mk_args());
                        assert_eq!(actual.borrow().is_scalar(), expected.borrow().is_scalar());
                        if !actual.borrow().is_scalar() {
                            assert!(actual.borrow().field(0).same(expected.borrow().field(0)));
                        }
                    }
                }
            }
            drop((array, entries, cases));

            let mut expected = Obj::ctor(1, [Obj::array(std::iter::empty()), Obj::array(std::iter::empty())], 0);
            let mut actual = Obj::ctor(1, [Obj::array(std::iter::empty()), Obj::array(std::iter::empty())], 0);
            let mut keys = Vec::new();
            let mut values = Vec::new();
            for j in 0..35 {
                let k = test_key(j);
                keys.push(Obj::array([k, Obj::scalar(if j % 2 == 0 { 0 } else { 5 })].into_iter()));
                let proof = Obj::ctor(4, [Obj::<lean::Name>::of_str(&format!("TrieTest.p{}", j % 7)).erase(), Obj::scalar(0)], 8);
                let v = Obj::ctor(0, [Obj::scalar(0), Obj::scalar(0), proof, Obj::scalar(j), Obj::scalar(0)], 6);
                values.push(v);
            }
            for j in 0..120 {
                // Revisit keys with equal proofs and fresh theorem records: insertion must replace in place.
                let key = &keys[j % keys.len()];
                let mut value = values[j % values.len()].borrow().copy_ctor();
                value.set(3, Obj::scalar(j));
                expected = rt.call_objs(f, vec![key.clone(), value.clone(), Obj::scalar(0), expected]).unwrap();
                actual = call_prim_obj(
                    rt,
                    f,
                    insert_theorem::<Native>().typed(),
                    vec![Value::Obj(key.clone()), Value::Obj(value), Value::Obj(Obj::scalar(0)), Value::Obj(actual)],
                );
                same(actual.borrow(), expected.borrow());
                if j % 7 == 0 {
                    versions.push((actual.clone(), expected.clone()));
                }
            }
            // `BEq SimpTheorem` uses alpha equivalence of proofs, ignoring binder names and annotations.
            for (name, bi) in [("x", 0u8), ("y", 1u8)] {
                let body = values[0].borrow().field(2).to_owned();
                let mut proof = Obj::ctor(6, [Obj::<lean::Name>::of_str(name).erase(), body.clone(), body], 9);
                proof.set_scalar_field::<u8>(3, 8, bi);
                let mut value = values[0].borrow().copy_ctor();
                value.set(2, proof);
                expected = rt.call_objs(f, vec![keys[0].clone(), value.clone(), Obj::scalar(0), expected]).unwrap();
                actual = call_prim_obj(
                    rt,
                    f,
                    insert_theorem::<Native>().typed(),
                    vec![Value::Obj(keys[0].clone()), Value::Obj(value), Value::Obj(Obj::scalar(0)), Value::Obj(actual)],
                );
                same(actual.borrow(), expected.borrow());
            }
            for (a, b) in &versions {
                same(a.borrow(), b.borrow());
            }
            drop((versions, keys, values, actual, expected));
        });
    }).unwrap().join().unwrap();
}
