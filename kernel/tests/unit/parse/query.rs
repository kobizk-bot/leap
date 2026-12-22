mod tests {
    use super::*;
    use crate::declaration::{Declaration, Safety, Signature};
    use crate::env::Hints;
    use crate::expr_ast::Node;
    use std::num::NonZeroUsize;

    #[test]
    fn whnf_and_def_eq_in_a_local_context() {
        let mut input = Input::new(NonZeroUsize::MIN);
        let name = input.env.str_name(0, "PropAlias");
        let one = input.t.succ(0);
        let type0 = input.t.node(Node::Sort(one));
        let prop = input.t.node(Node::Sort(0));
        input
            .declare(Declaration::Definition {
                signature: Signature { name, params: vec![], ty: type0 },
                value: prop,
                hints: Hints::Abbrev,
                safety: Safety::Safe,
            })
            .unwrap();
        let alias = input.t.constant(name, &[]);
        assert_eq!(input.whnf_under(vec![], alias, 0).unwrap(), prop);
        // `let x : Type := PropAlias; x` reduces to `Prop` under the let, closed over it as a λ.
        let x = input.t.node(Node::Bound(0));
        let under_let = input.t.node(Node::Let(type0, alias, x));
        let expected = input.t.node(Node::Lam(type0, prop));
        assert_eq!(input.whnf_under(vec![], under_let, 1).unwrap(), expected);
        // In `fun (y : Type) => _`, `y` converts with itself and not with `Prop`.
        let y = input.t.node(Node::Lam(type0, x));
        let p = input.t.node(Node::Lam(type0, prop));
        assert!(input.is_def_eq_under(vec![], y, y, 1).unwrap());
        assert!(!input.is_def_eq_under(vec![], y, p, 1).unwrap());
        assert!(input.whnf_under(vec![], alias, 1).is_err());
    }

    #[test]
    fn inference_in_a_local_context_returns_structured_exceptions() {
        let mut input = Input::new(NonZeroUsize::MIN);
        let one = input.t.succ(0);
        let type0 = input.t.node(Node::Sort(one));
        let two = input.t.succ(one);
        let type1 = input.t.node(Node::Sort(two));
        // In `fun (y : Type) => y`, `y : Type`, closed over the local as `(y : Type) → Type`.
        let y = input.t.node(Node::Bound(0));
        let under = input.t.node(Node::Lam(type0, y));
        let expected = input.t.node(Node::Pi(type0, type0));
        assert_eq!(input.infer_under(vec![], under, 1).unwrap(), expected);
        assert_eq!(input.infer_under(vec![], type0, 0).unwrap(), type1);
        // With `axiom N : Type`, `fun (y : Type) => N.1 y` projects out of `Type`, which is not an application
        // of `N`: Lean's `invalidProj`.
        let name = input.env.str_name(0, "N");
        input
            .declare(Declaration::Axiom { signature: Signature { name, params: vec![], ty: type0 }, unsafe_: false })
            .unwrap();
        let proj = input.t.node(Node::Proj(name, 0, y));
        let bad = input.t.node(Node::Lam(type0, proj));
        let error = input.infer_under(vec![], bad, 1).unwrap_err();
        assert!(matches!(error.exception(), crate::error::KernelException::InvalidProj { .. }), "{error:?}");
    }

    #[test]
    fn whnf_and_infer_under_reject_out_of_scope_universe_params() {
        let mut input = Input::new(NonZeroUsize::MIN);
        let u = input.env.str_name(0, "u");
        let lu = input.t.level(crate::level_ast::Univ::Param(u));
        let sort_u = input.t.node(Node::Sort(lu));
        let one = input.t.succ(0);
        let type0 = input.t.node(Node::Sort(one));
        // `Sort u` is rejected when `u` is not in `params`, accepted when `u` is in `params`.
        assert!(input.whnf_under(vec![], sort_u, 0).is_err());
        assert!(input.infer_under(vec![], sort_u, 0).is_err());
        assert_eq!(input.whnf_under(vec![u], sort_u, 0).unwrap(), sort_u);
        assert!(input.infer_under(vec![u], sort_u, 0).is_ok());
        // Under a binder (`n = 1`), `fun (_ : Type) => Sort u` is also rejected when `u` is out of scope.
        let under = input.t.node(Node::Lam(type0, sort_u));
        assert!(input.whnf_under(vec![], under, 1).is_err());
        assert!(input.infer_under(vec![], under, 1).is_err());
        assert!(input.whnf_under(vec![u], under, 1).is_ok());
        assert!(input.infer_under(vec![u], under, 1).is_ok());
    }

    #[test]
    fn queries_reject_free_locals_and_duplicate_universe_params() {
        let mut input = Input::new(NonZeroUsize::MIN);
        let one = input.t.succ(0);
        let type0 = input.t.node(Node::Sort(one));
        let free0 = input.t.node(Node::Free(0));
        let under_free = input.t.node(Node::Lam(type0, free0));
        // A caller-supplied `Node::Free(0)` must not alias the opened local under `n = 1`.
        assert!(input.infer_under(vec![], under_free, 1).is_err());
        assert!(input.whnf_under(vec![], under_free, 1).is_err());
        assert!(input.is_def_eq_under(vec![], under_free, under_free, 1).is_err());
        let bound0 = input.t.node(Node::Bound(0));
        let valid_under = input.t.node(Node::Lam(type0, bound0));
        assert!(input.is_def_eq_under(vec![], valid_under, under_free, 1).is_err());
        assert!(input.infer_under(vec![], free0, 0).is_err());
        // Duplicate universe parameters are refused on all query entry points.
        let u = input.env.str_name(0, "u");
        assert!(input.infer_under(vec![u, u], type0, 0).is_err());
        assert!(input.whnf_under(vec![u, u], type0, 0).is_err());
        assert!(input.is_def_eq_under(vec![u, u], type0, type0, 0).is_err());
    }

    #[test]
    fn whnf_and_def_eq_match_stock_on_nat_succ_stuck_apps_projs_and_unbound() {
        use crate::declaration::{Constructor, Inductive, InductiveBlock};
        use crate::error::KernelException;
        use crate::term::universe_args;

        let mut k = Input::new(NonZeroUsize::MIN);
        let z = k.level(crate::level_ast::Univ::Zero);
        let u = k.level(crate::level_ast::Univ::Succ(z));
        let tp = k.node(Node::Sort(u));
        let prop = k.node(Node::Sort(z));
        let nm = k.str_name(0, "Nat");
        let zero_nm = k.str_name(nm, "zero");
        let succ_nm = k.str_name(nm, "succ");
        let box_nm = k.str_name(0, "Box");
        let box_mk_nm = k.str_name(box_nm, "mk");
        let def_nm = k.str_name(0, "sampleBound");
        let p_nm = k.str_name(0, "P");
        let p1_nm = k.str_name(0, "p1");
        let p2_nm = k.str_name(0, "p2");
        let f_nm = k.str_name(0, "opaqueF");
        let pair_nm = k.str_name(0, "Pair");
        let pair_mk_nm = k.str_name(pair_nm, "mk");
        let missing_nm = k.str_name(0, "unbound");
        let sig = |name, ty| Signature { name, params: vec![], ty };
        let c = |name| Node::Const(name, universe_args(&[]));
        let nat = k.node(c(nm));
        let nat_to_nat = k.node(Node::Pi(nat, nat));
        let ct = |name, ty, fields| Constructor { signature: sig(name, ty), fields, unsafe_: false };
        k.declare(Declaration::Inductive(InductiveBlock {
            params: 0,
            types: vec![Inductive {
                signature: sig(nm, tp),
                indices: 0,
                constructors: vec![ct(zero_nm, nat, 0), ct(succ_nm, nat_to_nat, 1)],
                unsafe_: false,
            }],
        }))
        .unwrap();
        let box_ty = k.node(c(box_nm));
        let box_mk_ty = k.node(Node::Pi(nat, box_ty));
        k.declare(Declaration::Inductive(InductiveBlock {
            params: 0,
            types: vec![Inductive {
                signature: sig(box_nm, tp),
                indices: 0,
                constructors: vec![ct(box_mk_nm, box_mk_ty, 1)],
                unsafe_: false,
            }],
        }))
        .unwrap();
        let lit0 = k.node(Node::Nat(std::sync::Arc::new(0u32.into())));
        let lit1 = k.node(Node::Nat(std::sync::Arc::new(1u32.into())));
        let lit3 = k.node(Node::Nat(std::sync::Arc::new(3u32.into())));
        let lit4 = k.node(Node::Nat(std::sync::Arc::new(4u32.into())));
        k.declare(Declaration::Definition {
            signature: sig(def_nm, nat),
            value: lit3,
            hints: Hints::Regular(1),
            safety: Safety::Safe,
        })
        .unwrap();
        k.declare(Declaration::Axiom { signature: sig(p_nm, prop), unsafe_: false }).unwrap();
        let p_ty = k.node(c(p_nm));
        k.declare(Declaration::Axiom { signature: sig(p1_nm, p_ty), unsafe_: false }).unwrap();
        k.declare(Declaration::Axiom { signature: sig(p2_nm, p_ty), unsafe_: false }).unwrap();
        k.declare(Declaration::Axiom { signature: sig(f_nm, nat_to_nat), unsafe_: false }).unwrap();
        let pair_ty = k.node(c(pair_nm));
        let pair_mk_inner = k.node(Node::Pi(nat, pair_ty));
        let pair_mk_ty = k.node(Node::Pi(nat, pair_mk_inner));
        k.declare(Declaration::Inductive(InductiveBlock {
            params: 0,
            types: vec![Inductive {
                signature: sig(pair_nm, tp),
                indices: 0,
                constructors: vec![ct(pair_mk_nm, pair_mk_ty, 2)],
                unsafe_: false,
            }],
        }))
        .unwrap();

        let def_e = k.node(c(def_nm));
        let unb = k.node(c(missing_nm));
        let zero = k.node(c(zero_nm));
        let succ = k.node(c(succ_nm));
        let box_mk = k.node(c(box_mk_nm));
        let pair_mk = k.node(c(pair_mk_nm));
        let opaque_f = k.node(c(f_nm));
        let p1 = k.node(c(p1_nm));
        let p2 = k.node(c(p2_nm));
        let b0 = k.node(Node::Bound(0));

        // 1. Nat.succ reduction in whnf_under (def, Nat.zero, literal, let local, non-let local, multi-arg)
        let succ_def = k.node(Node::App(succ, def_e));
        assert_eq!(k.whnf_under(vec![], succ_def, 0).unwrap(), lit4);
        let succ_zero = k.node(Node::App(succ, zero));
        assert_eq!(k.whnf_under(vec![], succ_zero, 0).unwrap(), lit1);
        let succ_lit3 = k.node(Node::App(succ, lit3));
        assert_eq!(k.whnf_under(vec![], succ_lit3, 0).unwrap(), lit4);
        let succ_b0 = k.node(Node::App(succ, b0));
        let succ_let = k.node(Node::Let(nat, lit3, succ_b0));
        let lam_lit4 = k.node(Node::Lam(nat, lit4));
        assert_eq!(k.whnf_under(vec![], succ_let, 1).unwrap(), lam_lit4);
        let succ_param = k.node(Node::Lam(nat, succ_b0));
        assert_eq!(k.whnf_under(vec![], succ_param, 1).unwrap(), succ_param);
        let lam_const3 = k.node(Node::Lam(nat, lit3));
        let beta_const3 = k.node(Node::App(lam_const3, b0));
        let succ_beta_const3 = k.node(Node::App(succ, beta_const3));
        let succ_beta_param = k.node(Node::Lam(nat, succ_beta_const3));
        assert_eq!(k.whnf_under(vec![], succ_beta_param, 1).unwrap(), lam_lit4);
        // Multi-arg `Nat.succ 3 Nat.zero` behind an outer `let` (bypasses `is_whnf`),
        // beta-applied `Nat.succ 3`, and well-typed `(fun x => f x) (Nat.succ 3)` / `let x := Nat.succ 3; f x`
        // all preserve `Nat.succ 3` until demanded by `whnf`, matching stock Lean.
        let succ3_0 = k.node(Node::App(succ_lit3, zero));
        let let_succ3_0 = k.node(Node::Let(nat, succ3_0, b0));
        assert_eq!(k.whnf_under(vec![], let_succ3_0, 0).unwrap(), succ3_0);
        let b0_zero = k.node(Node::App(b0, zero));
        let lam_b0_zero = k.node(Node::Lam(nat, b0_zero));
        let beta_succ3_0 = k.node(Node::App(lam_b0_zero, succ_lit3));
        assert_eq!(k.whnf_under(vec![], beta_succ3_0, 0).unwrap(), succ3_0);
        let f_succ3 = k.node(Node::App(opaque_f, succ_lit3));
        let f_b0 = k.node(Node::App(opaque_f, b0));
        let lam_f_b0 = k.node(Node::Lam(nat, f_b0));
        let beta_f_succ3 = k.node(Node::App(lam_f_b0, succ_lit3));
        assert_eq!(k.whnf_under(vec![], beta_f_succ3, 0).unwrap(), f_succ3);
        let let_f_succ3 = k.node(Node::Let(nat, succ_lit3, f_b0));
        assert_eq!(k.whnf_under(vec![], let_f_succ3, 0).unwrap(), f_succ3);
        assert_eq!(k.whnf_under(vec![], f_succ3, 0).unwrap(), f_succ3);

        // 2. Stuck non-function applications and lazy/demanded projections in whnf_under
        let def_0 = k.node(Node::App(def_e, zero));
        let lit3_0 = k.node(Node::App(lit3, zero));
        assert_eq!(k.whnf_under(vec![], def_0, 0).unwrap(), lit3_0);
        let prop_0 = k.node(Node::App(prop, zero));
        assert_eq!(k.whnf_under(vec![], prop_0, 0).unwrap(), prop_0);

        let proj_unb = k.node(Node::Proj(box_nm, 0, unb));
        let proj_def = k.node(Node::Proj(box_nm, 0, def_e));
        let proj_lit3 = k.node(Node::Proj(box_nm, 0, lit3));
        let box_mk_def = k.node(Node::App(box_mk, def_e));
        let proj_box_def = k.node(Node::Proj(box_nm, 0, box_mk_def));
        let let_unused_proj = k.node(Node::Let(nat, proj_unb, lit3));
        assert_eq!(k.whnf_under(vec![], let_unused_proj, 0).unwrap(), lit3);
        let beta_unused_proj = k.node(Node::App(lam_const3, proj_unb));
        assert_eq!(k.whnf_under(vec![], beta_unused_proj, 0).unwrap(), lit3);
        let err = k.whnf_under(vec![], proj_unb, 0).unwrap_err();
        assert!(matches!(err.exception(), KernelException::UnknownConstant { name } if *name == missing_nm), "{err:?}");
        // No field selected -> retains original receiver (`sampleBound`, not `3`; also well-typed `idBox x`, not `x`).
        assert_eq!(k.whnf_under(vec![], proj_def, 0).unwrap(), proj_def);
        assert_eq!(k.whnf_under(vec![], proj_lit3, 0).unwrap(), proj_lit3);
        assert_eq!(k.whnf_under(vec![], proj_box_def, 0).unwrap(), lit3);
        let id_box_nm = k.str_name(0, "idBox");
        let box_to_box = k.node(Node::Pi(box_ty, box_ty));
        let id_box_val = k.node(Node::Lam(box_ty, b0));
        k.declare(Declaration::Definition {
            signature: sig(id_box_nm, box_to_box),
            value: id_box_val,
            hints: Hints::Regular(1),
            safety: Safety::Safe,
        })
        .unwrap();
        let id_box_c = k.node(c(id_box_nm));
        let id_box_b0 = k.node(Node::App(id_box_c, b0));
        let proj_id_box_b0 = k.node(Node::Proj(box_nm, 0, id_box_b0));
        let lam_proj_id_box = k.node(Node::Lam(box_ty, proj_id_box_b0));
        assert_eq!(k.whnf_under(vec![], lam_proj_id_box, 1).unwrap(), lam_proj_id_box);
        let proj_b0 = k.node(Node::Proj(box_nm, 0, b0));
        let lam_proj_b0 = k.node(Node::Lam(box_ty, proj_b0));
        assert!(k.is_def_eq_under(vec![], lam_proj_id_box, lam_proj_b0, 1).unwrap());

        // 3. is_def_eq_under with undeclared constant
        for t in [zero, lit3, def_e, prop] {
            let e1 = k.is_def_eq_under(vec![], t, unb, 0).unwrap_err();
            assert!(matches!(e1.exception(), KernelException::UnknownConstant { name } if *name == missing_nm), "{e1:?}");
            let e2 = k.is_def_eq_under(vec![], unb, t, 0).unwrap_err();
            assert!(matches!(e2.exception(), KernelException::UnknownConstant { name } if *name == missing_nm), "{e2:?}");
        }
        assert!(k.is_def_eq_under(vec![], unb, unb, 0).unwrap());
        let unb_0 = k.node(Node::App(unb, zero));
        assert!(matches!(
            k.is_def_eq_under(vec![], zero, unb_0, 0).unwrap_err().exception(),
            KernelException::UnknownConstant { name } if *name == missing_nm
        ));
        let succ_unb = k.node(Node::App(succ, unb));
        assert!(!k.is_def_eq_under(vec![], zero, succ_unb, 0).unwrap());
        assert!(!k.is_def_eq_under(vec![], succ_unb, zero, 0).unwrap());
        assert!(k.is_def_eq_under(vec![], proj_unb, proj_unb, 0).unwrap());
        for (a, b) in [(proj_unb, proj_lit3), (proj_lit3, proj_unb), (proj_unb, prop), (prop, proj_unb)] {
            let e = k.is_def_eq_under(vec![], a, b, 0).unwrap_err();
            assert!(matches!(e.exception(), KernelException::UnknownConstant { name } if *name == missing_nm), "{e:?}");
        }

        // 4. is_def_eq_under left-inference order & asymmetry on malformed apps and projections
        assert!(k.is_def_eq_under(vec![], lit3_0, lit3_0, 0).unwrap());
        assert!(k.is_def_eq_under(vec![], def_0, def_0, 0).unwrap());
        assert!(k.is_def_eq_under(vec![], proj_def, proj_def, 0).unwrap());
        let let_lit3_0 = k.node(Node::Let(nat, lit3, b0_zero));
        let lit3_0_under = k.node(Node::Let(nat, lit3, lit3_0));
        assert!(k.is_def_eq_under(vec![], let_lit3_0, lit3_0_under, 1).unwrap());
        assert!(k.is_def_eq_under(vec![], lit3_0_under, let_lit3_0, 1).unwrap());

        let lit3_def = k.node(Node::App(lit3, def_e));
        let lit3_lit3 = k.node(Node::App(lit3, lit3));
        let def_lit0 = k.node(Node::App(def_e, lit0));
        let lit4_0 = k.node(Node::App(lit4, zero));
        for (a, b, expected_expr) in [
            (def_0, lit3_0, def_0),
            (lit3_0, def_0, lit3_0),
            (def_0, prop, def_0),
            (lit3_0, prop, lit3_0),
            (lit3_def, lit3_lit3, lit3_def),
            (lit3_lit3, lit3_def, lit3_lit3),
            (def_0, def_lit0, def_0),
            (def_lit0, def_0, def_lit0),
            (succ3_0, lit4_0, succ3_0),
            (lit4_0, succ3_0, lit4_0),
        ] {
            let e = k.is_def_eq_under(vec![], a, b, 0).unwrap_err();
            assert!(
                matches!(e.exception(), KernelException::FunExpected { expr, .. } if *expr == expected_expr),
                "expected FunExpected({expected_expr}), got {e:?}"
            );
        }
        assert!(!k.is_def_eq_under(vec![], prop, def_0, 0).unwrap());
        assert!(!k.is_def_eq_under(vec![], prop, lit3_0, 0).unwrap());
        assert!(!k.is_def_eq_under(vec![], zero, def_0, 0).unwrap());

        let proj_zero = k.node(Node::Proj(box_nm, 0, zero));
        let proj_lit0 = k.node(Node::Proj(box_nm, 0, lit0));
        let proj_zero_app0 = k.node(Node::App(proj_zero, zero));
        let proj_zero_applit0 = k.node(Node::App(proj_zero, lit0));
        for (a, b, expected_proj) in [
            (proj_def, proj_lit3, proj_def),
            (proj_lit3, proj_def, proj_lit3),
            (proj_def, prop, proj_def),
            (proj_lit3, prop, proj_lit3),
            (proj_zero, proj_lit0, proj_zero),
            (proj_lit0, proj_zero, proj_lit0),
            (proj_zero_app0, proj_zero_applit0, proj_zero),
        ] {
            let e = k.is_def_eq_under(vec![], a, b, 0).unwrap_err();
            assert!(
                matches!(e.exception(), KernelException::InvalidProj { proj, .. } if *proj == expected_proj),
                "expected InvalidProj({expected_proj}), got {e:?}"
            );
        }
        assert!(!k.is_def_eq_under(vec![], prop, proj_def, 0).unwrap());
        assert!(!k.is_def_eq_under(vec![], prop, proj_lit3, 0).unwrap());

        // 5. Actual proof on the left still works cleanly under reordered proof_irrelevant
        assert!(k.is_def_eq_under(vec![], p1, p2, 0).unwrap());
        assert!(!k.is_def_eq_under(vec![], p1, prop, 0).unwrap());
        assert!(!k.is_def_eq_under(vec![], p1, zero, 0).unwrap());

        // 5b. Unfolded stuck applications (`convStuck`) and congruent stuck applications (`congBodyStuck`)
        let ap_nm = k.str_name(0, "ap");
        let ap2_nm = k.str_name(0, "ap2");
        let id_nat_nm = k.str_name(0, "idNat");
        let ap_ty = k.node(Node::Pi(nat_to_nat, nat));
        let b0_lit0 = k.node(Node::App(b0, lit0));
        let ap_val = k.node(Node::Lam(nat_to_nat, b0_zero));
        let ap2_val = k.node(Node::Lam(nat_to_nat, b0_lit0));
        let id_nat_val = k.node(Node::Lam(nat, b0));
        k.declare(Declaration::Definition {
            signature: sig(ap_nm, ap_ty),
            value: ap_val,
            hints: Hints::Regular(1),
            safety: Safety::Safe,
        })
        .unwrap();
        k.declare(Declaration::Definition {
            signature: sig(ap2_nm, ap_ty),
            value: ap2_val,
            hints: Hints::Regular(1),
            safety: Safety::Safe,
        })
        .unwrap();
        k.declare(Declaration::Definition {
            signature: sig(id_nat_nm, nat_to_nat),
            value: id_nat_val,
            hints: Hints::Regular(1),
            safety: Safety::Safe,
        })
        .unwrap();
        let ap_c = k.node(c(ap_nm));
        let ap2_c = k.node(c(ap2_nm));
        let id_nat_c = k.node(c(id_nat_nm));
        let ap_3 = k.node(Node::App(ap_c, lit3));
        let ap2_3 = k.node(Node::App(ap2_c, lit3));
        let lit3_lit0 = k.node(Node::App(lit3, lit0));
        assert_eq!(k.whnf_under(vec![], ap_3, 0).unwrap(), lit3_0);
        assert_eq!(k.whnf_under(vec![], ap2_3, 0).unwrap(), lit3_lit0);
        assert!(k.is_def_eq_under(vec![], ap_3, ap2_3, 0).unwrap());
        assert!(k.is_def_eq_under(vec![], ap2_3, ap_3, 0).unwrap());
        // Distinct non-identical stuck heads (`Sort (max u 0)` vs `Sort u`) unfolded via `ap`/`ap2`.
        let u_nm = k.str_name(0, "u");
        let u_lvl = k.level(crate::level_ast::Univ::Param(u_nm));
        let max_u_0 = k.level(crate::level_ast::Univ::Max(u_lvl, z));
        let sort_u = k.node(Node::Sort(u_lvl));
        let sort_max_u_0 = k.node(Node::Sort(max_u_0));
        let ap_sort_max = k.node(Node::App(ap_c, sort_max_u_0));
        let ap2_sort_u = k.node(Node::App(ap2_c, sort_u));
        assert!(k.is_def_eq_under(vec![u_nm], ap_sort_max, ap2_sort_u, 0).unwrap());
        // `idNat (3 Nat.zero)` vs `idNat (3 0)`: structural congruence fails, full probe infers `3 Nat.zero` -> FunExpected.
        let id_lit3_0 = k.node(Node::App(id_nat_c, lit3_0));
        let id_lit3_lit0 = k.node(Node::App(id_nat_c, lit3_lit0));
        let e_id = k.is_def_eq_under(vec![], id_lit3_0, id_lit3_lit0, 0).unwrap_err();
        assert!(
            matches!(e_id.exception(), KernelException::FunExpected { expr, .. } if *expr == lit3_0),
            "expected FunExpected({lit3_0}), got {e_id:?}"
        );
        // `Nat.succ (3 Nat.zero)` vs `Nat.succ (3 0)`: predecessor peeling keeps `unfolded = false` -> FunExpected.
        let succ_lit3_0 = k.node(Node::App(succ, lit3_0));
        let succ_lit3_lit0 = k.node(Node::App(succ, lit3_lit0));
        let e_succ_stuck = k.is_def_eq_under(vec![], succ_lit3_0, succ_lit3_lit0, 0).unwrap_err();
        assert!(
            matches!(e_succ_stuck.exception(), KernelException::FunExpected { expr, .. } if *expr == lit3_0),
            "expected FunExpected({lit3_0}), got {e_succ_stuck:?}"
        );
        // `idNat ((Sort (max u 0)) Nat.zero)` vs `idNat ((Sort u) Nat.zero)`: non-identical stuck heads
        // fail structural congruence (`same_head` is false) and infer -> FunExpected, matching stock.
        let sort_max_0 = k.node(Node::App(sort_max_u_0, zero));
        let sort_u_0 = k.node(Node::App(sort_u, zero));
        let id_sort_max_0 = k.node(Node::App(id_nat_c, sort_max_0));
        let id_sort_u_0 = k.node(Node::App(id_nat_c, sort_u_0));
        let e_id_sort = k.is_def_eq_under(vec![u_nm], id_sort_max_0, id_sort_u_0, 0).unwrap_err();
        assert!(
            matches!(e_id_sort.exception(), KernelException::FunExpected { expr, .. } if *expr == sort_max_0),
            "expected FunExpected({sort_max_0}), got {e_id_sort:?}"
        );
        // `((fun a => idNat (3 (fun x => f a))) Nat.zero)` vs `idNat (3 (fun x => f Nat.zero))`:
        // identical stuck head `3` (`same_head` is true) with distinct congruent closure values in spine -> `true`.
        let lam_id = k.node(Node::Lam(nat, b0));
        let b1 = k.node(Node::Bound(1));
        let f_b1 = k.node(Node::App(opaque_f, b1));
        let lam_x_f_a = k.node(Node::Lam(nat, f_b1));
        let lit3_lam_a = k.node(Node::App(lit3, lam_x_f_a));
        let id_lit3_lam_a = k.node(Node::App(id_nat_c, lit3_lam_a));
        let lam_a_id_lit3_lam_a = k.node(Node::Lam(nat, id_lit3_lam_a));
        let beta_id_lit3_lam_a = k.node(Node::App(lam_a_id_lit3_lam_a, zero));
        let f_zero = k.node(Node::App(opaque_f, zero));
        let lam_x_f_zero = k.node(Node::Lam(nat, f_zero));
        let lit3_lam_zero = k.node(Node::App(lit3, lam_x_f_zero));
        let id_lit3_lam_zero = k.node(Node::App(id_nat_c, lit3_lam_zero));
        assert!(k.is_def_eq_under(vec![], beta_id_lit3_lam_a, id_lit3_lam_zero, 0).unwrap());
        assert!(k.is_def_eq_under(vec![], id_lit3_lam_zero, beta_id_lit3_lam_a, 0).unwrap());

        // 6. Documented ill-typed query deviations (pinned to Leap's current behavior):
        // (a) under-applied / over-applied constructor projections remain stuck instead of projecting out-of-arity spines;
        // (b) eager beta evaluation equates `3 ((fun x => x) Nat.zero)` with `3 Nat.zero` before left inference.
        let beta_zero = k.node(Node::App(lam_id, zero));
        let lit3_beta_zero = k.node(Node::App(lit3, beta_zero));
        assert!(k.is_def_eq_under(vec![], lit3_beta_zero, lit3_0, 0).unwrap());
        assert!(k.is_def_eq_under(vec![], lit3_0, lit3_beta_zero, 0).unwrap());
        let under_pair = k.node(Node::App(pair_mk, lit3));
        let proj_under_pair = k.node(Node::Proj(pair_nm, 0, under_pair));
        assert_eq!(k.whnf_under(vec![], proj_under_pair, 0).unwrap(), proj_under_pair);
        assert!(!k.is_def_eq_under(vec![], lit3, proj_under_pair, 0).unwrap());
        let e_under = k.is_def_eq_under(vec![], proj_under_pair, lit3, 0).unwrap_err();
        assert!(
            matches!(e_under.exception(), KernelException::InvalidProj { proj, .. } if *proj == proj_under_pair),
            "expected InvalidProj({proj_under_pair}), got {e_under:?}"
        );
        let box_mk_lit3 = k.node(Node::App(box_mk, lit3));
        let over_box = k.node(Node::App(box_mk_lit3, zero));
        let proj_over_box_0 = k.node(Node::Proj(box_nm, 0, over_box));
        let proj_over_box_1 = k.node(Node::Proj(box_nm, 1, over_box));
        assert_eq!(k.whnf_under(vec![], proj_over_box_0, 0).unwrap(), proj_over_box_0);
        assert_eq!(k.whnf_under(vec![], proj_over_box_1, 0).unwrap(), proj_over_box_1);
    }

    #[test]
    fn lambda_conversion_query_parity_and_declaration_rejection() {
        // Companion to `tests/stock-defeq-lambdas.lean` on stock Lean 4.36:
        // - `is_def_eq_under` matches stock (true in both orders) on both untyped-beta lambda
        //   pairs;
        // - declaring the ill-typed lambdas (including `eta_ill`) as definitions at their intended
        //   function types fails while the well-typed controls succeed;
        // - on `conv_eta` (`eta_ill` vs axiom `BoundaryFamily`, domain mismatch, two-level lambda
        //   against neutral, and neutral whose type unfolds via `whnf` to a `Π`), Leap matches
        //   stock 4.36 (`tests/stock-defeq-lambdas.lean`) in both orders.
        let mut input = Input::new(NonZeroUsize::MIN);
        let one = input.t.succ(0);
        let type0 = input.t.node(Node::Sort(one));
        let prop = input.t.node(Node::Sort(0));
        let n_a = input.env.str_name(0, "BoundaryA");
        let n_az = input.env.str_name(0, "BoundaryZero");
        let n_ao = input.env.str_name(0, "BoundaryOne");
        let n_f = input.env.str_name(0, "BoundaryFamily");
        input.declare(Declaration::Axiom {
            signature: Signature { name: n_a, params: vec![], ty: type0 },
            unsafe_: false,
        }).unwrap();
        let a = input.t.constant(n_a, &[]);
        input.declare(Declaration::Axiom {
            signature: Signature { name: n_az, params: vec![], ty: a },
            unsafe_: false,
        }).unwrap();
        input.declare(Declaration::Axiom {
            signature: Signature { name: n_ao, params: vec![], ty: a },
            unsafe_: false,
        }).unwrap();
        let f_ty = input.t.node(Node::Pi(a, type0));
        input.declare(Declaration::Axiom {
            signature: Signature { name: n_f, params: vec![], ty: f_ty },
            unsafe_: false,
        }).unwrap();
        let az = input.t.constant(n_az, &[]);
        let ao = input.t.constant(n_ao, &[]);
        let f = input.t.constant(n_f, &[]);
        let b0 = input.t.node(Node::Bound(0));
        let b1 = input.t.node(Node::Bound(1));

        let fibre = input.t.app(f, b0);
        let inner = input.t.node(Node::Lam(fibre, ao));
        let inner_az = input.t.app(inner, az);
        let left = input.t.node(Node::Lam(a, inner_az));
        let right = input.t.node(Node::Lam(a, ao));
        let nested_left = input.t.node(Node::Lam(a, left));
        let nested_right = input.t.node(Node::Lam(a, right));

        // Direct query parity on both pairs in both orders while full inference rejects `left`/`nested_left`.
        assert!(input.infer_under(vec![], right, 0).is_ok());
        assert!(input.infer_under(vec![], left, 0).is_err());
        assert!(input.infer_under(vec![], nested_right, 0).is_ok());
        assert!(input.infer_under(vec![], nested_left, 0).is_err());
        assert!(input.is_def_eq_under(vec![], left, right, 0).unwrap());
        assert!(input.is_def_eq_under(vec![], right, left, 0).unwrap());
        assert!(input.is_def_eq_under(vec![], nested_left, nested_right, 0).unwrap());
        assert!(input.is_def_eq_under(vec![], nested_right, nested_left, 0).unwrap());

        // `conv_eta` matches stock 4.36 on `eta_ill` vs axiom `F` in both orders while full
        // inference still rejects `eta_ill`.
        let f_b1 = input.t.app(f, b1);
        let eta_inner = input.t.node(Node::Lam(fibre, f_b1));
        let eta_inner_az = input.t.app(eta_inner, az);
        let eta_ill = input.t.node(Node::Lam(a, eta_inner_az));
        let eta_ctrl = input.t.node(Node::Lam(a, fibre));
        assert!(input.infer_under(vec![], eta_ctrl, 0).is_ok());
        assert!(input.infer_under(vec![], eta_ill, 0).is_err());
        assert!(input.is_def_eq_under(vec![], eta_ctrl, f, 0).unwrap());
        assert!(input.is_def_eq_under(vec![], f, eta_ctrl, 0).unwrap());
        assert!(input.is_def_eq_under(vec![], eta_ill, f, 0).unwrap());
        assert!(input.is_def_eq_under(vec![], f, eta_ill, 0).unwrap());

        // Additional `conv_eta` parity cases: domain mismatch (false), two-level lambda against
        // neutral (true), and neutral whose type needs `whnf` to become a `Π` (true).
        let n_b = input.env.str_name(0, "BoundaryB");
        let n_g = input.env.str_name(0, "BoundaryG");
        let n_h2 = input.env.str_name(0, "BoundaryH2");
        let n_alias = input.env.str_name(0, "BoundaryAlias");
        let n_f_alias = input.env.str_name(0, "BoundaryFAlias");
        let two = input.t.succ(one);
        let type1 = input.t.node(Node::Sort(two));
        let a_to_a_eta = input.t.node(Node::Pi(a, a));
        let a_to_a_to_a_eta = input.t.node(Node::Pi(a, a_to_a_eta));
        input.declare(Declaration::Axiom {
            signature: Signature { name: n_b, params: vec![], ty: type0 },
            unsafe_: false,
        }).unwrap();
        input.declare(Declaration::Axiom {
            signature: Signature { name: n_g, params: vec![], ty: a_to_a_eta },
            unsafe_: false,
        }).unwrap();
        input.declare(Declaration::Axiom {
            signature: Signature { name: n_h2, params: vec![], ty: a_to_a_to_a_eta },
            unsafe_: false,
        }).unwrap();
        input.declare(Declaration::Definition {
            signature: Signature { name: n_alias, params: vec![], ty: type1 },
            value: f_ty,
            hints: Hints::Regular(1),
            safety: Safety::Safe,
        }).unwrap();
        let alias_c = input.t.constant(n_alias, &[]);
        input.declare(Declaration::Axiom {
            signature: Signature { name: n_f_alias, params: vec![], ty: alias_c },
            unsafe_: false,
        }).unwrap();
        input.flush().unwrap();
        let b_ty = input.t.constant(n_b, &[]);
        let g_ax = input.t.constant(n_g, &[]);
        let h2_ax = input.t.constant(n_h2, &[]);
        let f_alias = input.t.constant(n_f_alias, &[]);
        let eta_dom_mismatch = input.t.node(Node::Lam(b_ty, az));
        let h2_b1 = input.t.app(h2_ax, b1);
        let h2_b1_b0 = input.t.app(h2_b1, b0);
        let eta_two_inner = input.t.node(Node::Lam(a, h2_b1_b0));
        let eta_two_level = input.t.node(Node::Lam(a, eta_two_inner));
        let f_alias_b0 = input.t.app(f_alias, b0);
        let eta_whnf_pi = input.t.node(Node::Lam(a, f_alias_b0));
        assert!(!input.is_def_eq_under(vec![], eta_dom_mismatch, g_ax, 0).unwrap());
        assert!(!input.is_def_eq_under(vec![], g_ax, eta_dom_mismatch, 0).unwrap());
        assert!(input.is_def_eq_under(vec![], eta_two_level, h2_ax, 0).unwrap());
        assert!(input.is_def_eq_under(vec![], h2_ax, eta_two_level, 0).unwrap());
        assert!(input.is_def_eq_under(vec![], eta_whnf_pi, f_alias, 0).unwrap());
        assert!(input.is_def_eq_under(vec![], f_alias, eta_whnf_pi, 0).unwrap());

        // Declaration acceptance for `eta_ctrl` and rejection for `eta_ill` even after the
        // positive `is_def_eq_under` query above.
        let n_eta_ok = input.env.str_name(0, "EtaCtrlOk");
        input.declare(Declaration::Definition {
            signature: Signature { name: n_eta_ok, params: vec![], ty: f_ty },
            value: eta_ctrl,
            hints: Hints::Regular(0),
            safety: Safety::Safe,
        }).unwrap();
        input.flush().unwrap();
        let cp_eta_bad = input.checkpoint().unwrap();
        let n_eta_bad = input.env.str_name(0, "EtaIllBad");
        let eta_bad_res = input.declare(Declaration::Definition {
            signature: Signature { name: n_eta_bad, params: vec![], ty: f_ty },
            value: eta_ill,
            hints: Hints::Regular(0),
            safety: Safety::Safe,
        }).and_then(|()| input.flush());
        assert!(eta_bad_res.is_err(), "EtaIllBad declaration must be rejected");
        input.rollback(cp_eta_bad).unwrap();

        // Well-typed dependent lambdas, empty domains, and proof irrelevance under lambdas.
        let n_dep_g = input.env.str_name(0, "DepG");
        let dep_g_ty = input.t.node(Node::Pi(a, fibre));
        input.declare(Declaration::Axiom {
            signature: Signature { name: n_dep_g, params: vec![], ty: dep_g_ty },
            unsafe_: false,
        }).unwrap();
        let dep_g = input.t.constant(n_dep_g, &[]);
        let dep_g_b0 = input.t.app(dep_g, b0);
        let dep_lam1 = input.t.node(Node::Lam(a, dep_g_b0));
        let dep_id = input.t.node(Node::Lam(fibre, b0));
        let dep_id_g_b0 = input.t.app(dep_id, dep_g_b0);
        let dep_lam2 = input.t.node(Node::Lam(a, dep_id_g_b0));
        let dep_lam3 = input.t.node(Node::Lam(a, ao));
        assert!(input.is_def_eq_under(vec![], dep_lam1, dep_lam2, 0).unwrap());
        assert!(!input.is_def_eq_under(vec![], dep_lam1, dep_lam3, 0).unwrap());

        // Empty domain + proof irrelevance under lambdas: same Prop equal, distinct Props unequal.
        let n_empty = input.env.str_name(0, "EmptyDom");
        let n_p = input.env.str_name(0, "PropP");
        let n_q = input.env.str_name(0, "PropQ");
        let n_hp1 = input.env.str_name(0, "hp1");
        let n_hp2 = input.env.str_name(0, "hp2");
        let n_hq = input.env.str_name(0, "hq");
        for (n, ty) in [(n_empty, type0), (n_p, prop), (n_q, prop)] {
            input.declare(Declaration::Axiom {
                signature: Signature { name: n, params: vec![], ty },
                unsafe_: false,
            }).unwrap();
        }
        let empty = input.t.constant(n_empty, &[]);
        let p = input.t.constant(n_p, &[]);
        let q = input.t.constant(n_q, &[]);
        for (n, ty) in [(n_hp1, p), (n_hp2, p), (n_hq, q)] {
            input.declare(Declaration::Axiom {
                signature: Signature { name: n, params: vec![], ty },
                unsafe_: false,
            }).unwrap();
        }
        let hp1 = input.t.constant(n_hp1, &[]);
        let hp2 = input.t.constant(n_hp2, &[]);
        let hq = input.t.constant(n_hq, &[]);
        let lam_hp1 = input.t.node(Node::Lam(empty, hp1));
        let lam_hp2 = input.t.node(Node::Lam(empty, hp2));
        let lam_hq = input.t.node(Node::Lam(empty, hq));
        let lam_az = input.t.node(Node::Lam(empty, az));
        let lam_ao = input.t.node(Node::Lam(empty, ao));
        assert!(input.is_def_eq_under(vec![], lam_hp1, lam_hp2, 0).unwrap());
        assert!(!input.is_def_eq_under(vec![], lam_hp1, lam_hq, 0).unwrap());
        assert!(input.is_def_eq_under(vec![], lam_az, lam_az, 0).unwrap());
        assert!(!input.is_def_eq_under(vec![], lam_az, lam_ao, 0).unwrap());

        // End-to-end declaration acceptance for valid `right` and `nested_right` controls.
        let a_to_a = input.t.node(Node::Pi(a, a));
        let a_to_a_to_a = input.t.node(Node::Pi(a, a_to_a));
        let n_ok = input.env.str_name(0, "RightOk");
        let n_ok_nested = input.env.str_name(0, "NestedRightOk");
        input.declare(Declaration::Definition {
            signature: Signature { name: n_ok, params: vec![], ty: a_to_a },
            value: right,
            hints: Hints::Regular(0),
            safety: Safety::Safe,
        }).unwrap();
        input.declare(Declaration::Definition {
            signature: Signature { name: n_ok_nested, params: vec![], ty: a_to_a_to_a },
            value: nested_right,
            hints: Hints::Regular(0),
            safety: Safety::Safe,
        }).unwrap();
        input.flush().unwrap();

        // End-to-end declaration rejection for ill-typed `left` and `nested_left`.
        for (label, ty_is_nested) in [("LeftBad", false), ("NestedLeftBad", true)] {
            let mut bad_input = Input::new(NonZeroUsize::MIN);
            let one = bad_input.t.succ(0);
            let type0 = bad_input.t.node(Node::Sort(one));
            let n_a = bad_input.env.str_name(0, "BoundaryA");
            let n_az = bad_input.env.str_name(0, "BoundaryZero");
            let n_ao = bad_input.env.str_name(0, "BoundaryOne");
            let n_f = bad_input.env.str_name(0, "BoundaryFamily");
            bad_input.declare(Declaration::Axiom {
                signature: Signature { name: n_a, params: vec![], ty: type0 },
                unsafe_: false,
            }).unwrap();
            let a = bad_input.t.constant(n_a, &[]);
            bad_input.declare(Declaration::Axiom {
                signature: Signature { name: n_az, params: vec![], ty: a },
                unsafe_: false,
            }).unwrap();
            bad_input.declare(Declaration::Axiom {
                signature: Signature { name: n_ao, params: vec![], ty: a },
                unsafe_: false,
            }).unwrap();
            let f_ty = bad_input.t.node(Node::Pi(a, type0));
            bad_input.declare(Declaration::Axiom {
                signature: Signature { name: n_f, params: vec![], ty: f_ty },
                unsafe_: false,
            }).unwrap();
            let az = bad_input.t.constant(n_az, &[]);
            let ao = bad_input.t.constant(n_ao, &[]);
            let f = bad_input.t.constant(n_f, &[]);
            let b0 = bad_input.t.node(Node::Bound(0));
            let fibre = bad_input.t.app(f, b0);
            let inner = bad_input.t.node(Node::Lam(fibre, ao));
            let inner_az = bad_input.t.app(inner, az);
            let left = bad_input.t.node(Node::Lam(a, inner_az));
            let a_to_a = bad_input.t.node(Node::Pi(a, a));
            let (ty, value) = if ty_is_nested {
                (bad_input.t.node(Node::Pi(a, a_to_a)), bad_input.t.node(Node::Lam(a, left)))
            } else {
                (a_to_a, left)
            };
            let n_bad = bad_input.env.str_name(0, label);
            let res = bad_input.declare(Declaration::Definition {
                signature: Signature { name: n_bad, params: vec![], ty },
                value,
                hints: Hints::Regular(0),
                safety: Safety::Safe,
            }).and_then(|()| bad_input.flush());
            assert!(res.is_err(), "{label} declaration must be rejected");
        }
    }
}
