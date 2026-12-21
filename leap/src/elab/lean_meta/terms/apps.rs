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

/// A constant without universe arguments has no declaration-local handles.
fn simple_constant<C: Core>(rt: &mut Rt<H<C>>, e: Ref<'_, lean::Expr>) -> R<bool> {
    if e.is_external() { return Ok(false); }
    Ok(matches!(e.view(rt)?, ExprView::Const(c) if c.us(rt)?.is_scalar()))
}

lean_rt::prim! {
    /// `Lean.mkAppB` builds the common prefix of consecutive applications. The two
    /// ordinary application nodes keep the three inputs alive for identity checks.
    fn app_pair[C: Core](rt: H<C>) for lean_rt::overrides::MkAppB => (f, a, b) -> Obj<lean::Expr> {
        let key = [f.borrow().addr(), a.borrow().addr(), b.borrow().addr()];
        if let Some((ids, value)) = &rt.host.sync.application && *ids == key {
            return Ok(value.clone());
        }
        let keep = simple_constant(rt, f.borrow())? && simple_constant(rt, a.borrow())? && simple_constant(rt, b.borrow())?;
        let fa = rt.mk_app(f, a)?;
        let fab = rt.mk_app(fa, b)?;
        if keep {
            rt.host.sync.application = Some((key, fab.clone()));
        }
        Ok(fab)
    }
}

pub(super) fn register<C: Core>(rt: &mut Rt<H<C>>) {
    rt.over_sig(app_pair::<C>());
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
    fn application_pairs_preserve_lean_fields_and_keep_only_closed_constants() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            type Term = Obj<lean::Expr>;
            crate::elab::lean_meta::set_imports(&["Lean".into()]);
            let mut layer = crate::elab::lean_meta::Meta::<Native>::load().expect("meta image");
            let mut elab = crate::elab::Elab::new(Native::new(crate::env::Store::empty(), crate::env::Env::new(Vec::new()), Default::default()));
            layer.rt.with_test_elab(&mut elab, |rt| {
                let id = rt.find_str("Lean.mkAppB").unwrap();
                let pair = rt.typed_fn::<(Term, Term, Term), Term>(id);
                let ir = rt.ir_fn::<lean_rt::overrides::MkAppB>().unwrap();
                let [f, a, b] = ["f", "a", "b"].map(|n| mk_const(rt, Obj::<lean::Name>::of_str(n), Obj::list_of(std::iter::empty())).unwrap());
                let universe = constructors::mk_level_param(Obj::<lean::Name>::of_str("u"));
                let poly = mk_const(rt, Obj::<lean::Name>::of_str("a"), Obj::list_of([universe].into_iter())).unwrap();
                let open = mk_bvar(rt, 0).unwrap();
                let local = rt.elab().m.st.bvar(1);
                let handle = crate::elab::lean_meta::handles::term(&mut rt.host, local);
                for (x, y, z, keep) in [
                    (&f, &a, &b, true), (&f, &b, &a, true), (&f, &poly, &a, false),
                    (&handle, &a, &b, false), (&f, &b, &open, false), (&a, &a, &a, true),
                ] {
                    let args = || (x.clone(), y.clone(), z.clone());
                    let reference = rt.call_ir_sig(ir, args()).unwrap();
                    let prior = rt.host.sync.application.as_ref().map(|(ids, _)| *ids);
                    let first = rt.call_fn(pair, args()).unwrap();
                    let second = rt.call_fn(pair, args()).unwrap();
                    assert!(eq(rt, reference.borrow(), second.borrow(), true).unwrap());
                    assert_eq!(expr_data(rt, reference.borrow()).unwrap(), expr_data(rt, second.borrow()).unwrap());
                    if keep {
                        assert!(first.borrow().same(second.borrow()));
                        assert!(rt.host.sync.application.as_ref().unwrap().1.borrow().same(second.borrow()));
                    } else {
                        assert_eq!(rt.host.sync.application.as_ref().map(|(ids, _)| *ids), prior);
                    }
                }
                let saved = rt.host.sync.suspend();
                assert!(rt.host.sync.application.is_none());
                crate::elab::lean_meta::state::resume(rt, saved);
            });
        }).unwrap().join().unwrap();
    }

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
