//! Application-spine array construction through Lean's expression views.
#![forbid(unsafe_code)]
use super::*;
use lean_rt::view::Array;
use num_traits::{ToPrimitive, Zero};

/// `getAppArgsAux` (`bounded` false) and `getBoundedAppArgsAux`: the arguments of `e`'s spine written into `array`
/// from `index` down, those beyond its size dropped.
fn arguments<C: Core>(rt: &mut Rt<H<C>>, mut e: Obj<lean::Expr>, mut array: Obj<Array<lean::Expr>>, index: Ref<Nat>, bounded: bool) -> R<Obj<Array<lean::Expr>>> {
    let mut small = index.small();
    let mut big = if small.is_none() { index.big() } else { Default::default() };
    loop {
        if bounded && small.map_or_else(|| big.is_zero(), |n| n == 0) { break; }
        let ExprView::App(app) = e.borrow().view(rt)? else { break };
        let (f, value) = (app.fn_(rt)?.to_owned(), app.arg(rt)?.to_owned());
        e = f;
        if bounded {
            if let Some(n) = &mut small { *n -= 1; } else { big -= 1; }
        }
        if let Some(i) = small.or_else(|| big.to_usize()) && i < array.borrow().len() {
            array = array.set(i, value);
        }
        if !bounded {
            if let Some(n) = &mut small { *n = n.saturating_sub(1); }
            else if !big.is_zero() { big -= 1; }
        }
    }
    Ok(array)
}

lean_rt::prim! {
    fn app_args[C: Core](rt: H<C>) for lean_rt::overrides::ExprGetAppArgsAux => (e, array, index) -> Obj<Array<lean::Expr>> {
        arguments(rt, e, array, index.borrow(), false)
    }
}
lean_rt::prim! {
    fn bounded_app_args[C: Core](rt: H<C>) for lean_rt::overrides::ExprGetBoundedAppArgsAux => (e, array, index) -> Obj<Array<lean::Expr>> {
        arguments(rt, e, array, index.borrow(), true)
    }
}
lean_rt::prim! {
    /// `getAppRevArgsAux`: the arguments of `e`'s spine pushed onto `array`, last first.
    fn app_rev_args[C: Core](rt: H<C>) for lean_rt::overrides::ExprGetAppRevArgsAux => (e, array) -> Obj<Array<lean::Expr>> {
        let (mut e, mut array) = (e, array);
        while let ExprView::App(app) = e.borrow().view(rt)? {
            let (f, value) = (app.fn_(rt)?.to_owned(), app.arg(rt)?.to_owned());
            e = f;
            array = array.push(value);
        }
        Ok(array)
    }
}

pub(super) fn register<C: Core>(rt: &mut Rt<H<C>>) {
    rt.over_sig(app_args::<C>());
    rt.over_sig(bounded_app_args::<C>());
    rt.over_sig(app_rev_args::<C>());
}

#[cfg(test)]
mod tests {
    use crate::elab::lean_meta::lend::Lend as _;
    use super::*;
    use super::super::testing::lean;
    use lean_rt::typed::Fun;

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn application_arrays_match_lean_for_partial_spines_and_shared_arrays() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            crate::elab::lean_meta::set_imports(&["Lean".into()]);
            let mut layer = crate::elab::lean_meta::Meta::<Native>::load().expect("meta image");
            let mut elab = crate::elab::Elab::new(Native::new(crate::env::Store::empty(), crate::env::Env::new(Vec::new()), crate::info::Info::default()));
            layer.rt.with_test_elab(&mut elab, |rt| {
                let [args, bounded] = ["getAppArgsAux", "getBoundedAppArgsAux"].map(|name| {
                    let f = crate::elab::lean_meta::fun(rt, &format!("_private.Lean.Expr.0.Lean.Expr.{name}"));
                    rt.typed_fn::<(Obj<lean::Expr>, Obj<Array<lean::Expr>>, Obj<Nat>), Obj<Array<lean::Expr>>>(f)
                });
                let rev: Fun<(Obj<lean::Expr>, Obj<Array<lean::Expr>>), Obj<Array<lean::Expr>>> = {
                    let f = crate::elab::lean_meta::fun(rt, "_private.Lean.Expr.0.Lean.Expr.getAppRevArgsAux");
                    rt.typed_fn(f)
                };
                let mut nodes = vec![mk_bvar(rt, 0).unwrap()];
                for n in 0..8 {
                    let f = nodes.last().unwrap().clone();
                    let arg = mk_bvar(rt, n + 1).unwrap();
                    nodes.push(mk_app(rt, f, arg).unwrap());
                    if n == 3 {
                        let e = nodes.last().unwrap().clone();
                        nodes.push(mk_mdata(rt, Obj::<lean::KVMap>::list_of(std::iter::empty()), e).unwrap());
                    }
                }
                let mut native = rt.elab().m.st.bvar(0);
                nodes.push(crate::elab::lean_meta::handles::term(&mut rt.host, native));
                for n in 0..8 {
                    let argument = rt.elab().m.st.bvar(n + 1);
                    native = rt.elab().m.st.app(native, argument);
                    nodes.push(crate::elab::lean_meta::handles::term(&mut rt.host, native));
                }
                let huge = Obj::<Nat>::of_big(num_bigint::BigInt::from(1u8) << 100);
                let indices: Vec<Obj<Nat>> = (0..12).map(Obj::small).chain([huge]).collect();
                for e in &nodes {
                    for len in [0, 1, 4, 12] {
                        let values: Vec<Obj<lean::Expr>> = (0..len).map(|i| nodes[i % nodes.len()].clone()).collect();
                        let original = Obj::<Array<lean::Expr>>::array_of(values.iter().cloned());
                        for i in &indices {
                            for shared in [false, true] {
                                // A shared array is copied, an exclusive one updated in place: either way the same elements.
                                let input = || if shared { original.clone() } else { Obj::<Array<lean::Expr>>::array_of(values.iter().cloned()) };
                                let cases = [
                                    (lean(rt, args, &[], (e.clone(), input(), i.clone())).unwrap(), rt.call_fn(args, (e.clone(), input(), i.clone())).unwrap()),
                                    (lean(rt, bounded, &[], (e.clone(), input(), i.clone())).unwrap(), rt.call_fn(bounded, (e.clone(), input(), i.clone())).unwrap()),
                                    (lean(rt, rev, &[], (e.clone(), input())).unwrap(), rt.call_fn(rev, (e.clone(), input())).unwrap()),
                                ];
                                for (k, (expected, actual)) in cases.iter().enumerate() {
                                    let (x, y) = (expected.borrow(), actual.borrow());
                                    assert_eq!(x.len(), y.len(), "helper {k}, len {len}");
                                    assert!(x.iter().zip(y.iter()).all(|(a, b)| a.same(b)), "helper {k}, len {len}");
                                }
                                assert!(original.borrow().iter().zip(&values).all(|(a, b)| a.same(b.borrow())));
                            }
                        }
                    }
                }
            });
        }).unwrap().join().unwrap();
    }
}
