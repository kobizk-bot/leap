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
