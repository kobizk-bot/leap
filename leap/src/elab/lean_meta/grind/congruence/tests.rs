#![forbid(unsafe_code)]
use super::*;
use super::super::super as boundary;
use super::super::super::handles::tags::{APP, CONST, FORALL};
use super::super::super::test_util::{empty_phm, force_ir};
use lean_rt::typed::Value;

type Native = crate::meta::Meta;

fn apply(rt: &mut Rt<H<Native>>, mut head: Obj, args: &[Obj], terms: &mut Vec<Obj>) -> Obj {
    for arg in args {
        head = rt.call_values(rt.host.hs.expr_ctor[APP], vec![Value::Obj(head), Value::Obj(arg.clone())]).unwrap();
        terms.push(head.clone());
    }
    head
}

#[test]
#[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
fn congruence_keys_match_ir_on_annotated_and_heterogeneous_classes() {
    std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
        boundary::set_imports(&["Lean".into()]);
        let mut layer = boundary::Meta::<Native>::load().expect("meta image");
        let mut elab = crate::elab::Elab::new(Native::new(crate::env::Store::empty(), crate::env::Env::new(Vec::new()), crate::info::Info::default()));
        let name = elab.m.st().names.of("outer");
        let atom = elab.m.st().cnst(name, &[]);
        let outer = elab.m.st().app(atom, atom);
        use crate::elab::lean_meta::lend::Lend as _;
        layer.rt.with_test_elab(&mut elab, |rt| {
            let [hash, equal] = ["congrHash", "isCongruent"].map(|name| {
                let id = boundary::fun(rt, &format!("_private.Lean.Meta.Tactic.Grind.Types.0.Lean.Meta.Grind.{name}"));
                force_ir(rt, id);
                id
            });
            let mut expressions: Vec<Obj> = Vec::new();
            let [eq, proof, decidable, fun, a, b, c, out_param, auto_param] =
                ["Eq", "Lean.Grind.nestedProof", "Lean.Grind.nestedDecidable", "f", "a", "b", "c", "outParam", "autoParam"].map(|name| {
                    let name = Obj::<lean::Name>::of_str(name).erase();
                    let term = rt.call_values(rt.host.hs.expr_ctor[CONST], vec![Value::Obj(name), Value::Obj(Obj::scalar(0))]).unwrap();
                    expressions.push(term.clone());
                    term
                });
            let outer = boundary::handles::expr(&mut rt.host, outer);
            expressions.push(outer.clone());
            for head in [&eq, &proof, &decidable, &fun, &outer] {
                for args in [[a.clone(), b.clone(), c.clone()], [a.clone(), c.clone(), b.clone()], [b.clone(), b.clone(), a.clone()]] {
                    let term = apply(rt, head.clone(), &args, &mut expressions);
                    apply(rt, term.clone(), std::slice::from_ref(&b), &mut expressions);
                    let meta = rt.call_values(rt.host.hs.expr_ctor[10], vec![Value::Obj(Obj::scalar(0)), Value::Obj(term.clone())]).unwrap();
                    expressions.push(meta);
                    apply(rt, out_param.clone(), std::slice::from_ref(&term), &mut expressions);
                    apply(rt, auto_param.clone(), &[term, c.clone()], &mut expressions);
                }
            }
            let meta_eq = rt.call_values(rt.host.hs.expr_ctor[10], vec![Value::Obj(Obj::scalar(0)), Value::Obj(eq.clone())]).unwrap();
            expressions.push(meta_eq.clone());
            apply(rt, meta_eq, &[a.clone(), b.clone(), c.clone()], &mut expressions);
            let binder = rt.call_values(rt.host.hs.expr_ctor[FORALL], vec![
                Value::Obj(Obj::scalar(0)), Value::Obj(a.clone()), Value::Obj(b.clone()), Value::Scalar(0),
            ]).unwrap();
            expressions.push(binder);
            let init = boundary::fun(rt, "Lean.Meta.Grind.instInhabitedENode");
            let prototype = rt.call_objs(init, Vec::new()).unwrap();
            let mut map: Obj<lean::PhmNode<lean::Expr, lean::GrindENode>> = empty_phm().downcast().unwrap();
            for (i, e) in expressions.iter().enumerate() {
                if i % 4 == 0 { continue; }
                let mut n = prototype.borrow().copy_ctor();
                let root = if i % 3 == 0 { a.clone() } else { e.clone() };
                n.set(2, root);
                n.set_scalar_field::<u8>(12, 5, (i % 5 == 0) as u8);
                let e_typed: Obj<lean::Expr> = e.clone().downcast().unwrap();
                let n_typed: Obj<lean::GrindENode> = n.downcast().unwrap();
                map = nodes::insert_entry(map, e_typed, n_typed);
            }
            for (i, lhs) in expressions.iter().enumerate() {
                let lhs_typed: Ref<'_, lean::Expr> = lhs.borrow().downcast().unwrap();
                let expected_hash = rt.call_values_scalar(hash, vec![Value::Obj(map.clone().erase()), Value::Obj(lhs.clone())]).unwrap();
                assert_eq!(congr_hash_of(rt, map.borrow(), lhs_typed).unwrap(), expected_hash, "hash {i}");
                for (j, rhs) in expressions.iter().enumerate() {
                    let rhs_typed: Ref<'_, lean::Expr> = rhs.borrow().downcast().unwrap();
                    let expected_eq = rt.call_values_scalar(equal, vec![
                        Value::Obj(map.clone().erase()), Value::Obj(lhs.clone()), Value::Obj(rhs.clone()),
                    ]).unwrap();
                    assert_eq!(congr_eq_of(rt, map.borrow(), lhs_typed, rhs_typed).unwrap() as u64, expected_eq, "congruence {i} {j}");
                }
            }
        });
    }).unwrap().join().unwrap();
}
