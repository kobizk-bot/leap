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
}
