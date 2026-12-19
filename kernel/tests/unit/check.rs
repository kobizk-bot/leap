#[derive(Default)]
pub(crate) struct Probes {
    pub(crate) reductions: usize,
    pub(crate) certifications: usize,
}

impl Probes {
    fn reduce(&mut self) {
        self.reductions += 1;
    }

    fn certify(&mut self) {
        self.certifications += 1;
    }
}

impl<'a> Checker<'a> {
    pub(crate) fn show(&self, e: Expr, depth: usize) -> String {
        if depth == 0 {
            return format!("#{e}");
        }
        let sub = |e| self.show(e, depth - 1);
        match self.en.t.unpack(e) {
            Node::Bound(i) => format!("b{i}"),
            Node::Free(i) => format!("x{i}"),
            Node::Sort(l) => format!("Sort({:?})", self.en.t.u.levels[l as usize]),
            Node::Const(n, us) => format!("{}.{us:?}", self.en.env.names()[n as usize]),
            Node::App(f, a) => format!("({} {})", sub(f), sub(a)),
            Node::Pi(a, b) => format!("(Pi {} {})", sub(a), sub(b)),
            Node::Lam(a, b) => format!("(fun {} {})", sub(a), sub(b)),
            Node::Let(a, v, b) => format!("(let {} := {}; {})", sub(a), sub(v), sub(b)),
            Node::Proj(n, i, a) => format!("{}.{}({})", self.en.env.names()[n as usize], i, sub(a)),
            Node::Nat(n) => n.to_string(),
            Node::Str(s) => format!("{s:?}"),
        }
    }

    pub(crate) fn check_type(&mut self, e: Expr, expected: Expr) -> Result<bool> {
        let en = &mut self.en;
        let actual = en.infer_term(true, e)?;
        let expected = en.eval_term(expected)?;
        en.types_agree(actual, expected)
    }
}

mod tests {
    use super::*;
    use num_bigint::BigUint;
    use num_traits::Zero;

    fn axiom(env: &mut Environment, name: &str, ty: Expr) -> Name {
        let name = env.name(name);
        env.insert(Decl {
            name,
            params: vec![],
            ty,
            kind: Kind::Axiom,
            unsafe_: false,
            partial: false,
            identity: None,
        })
        .unwrap();
        name
    }

    #[test]
    fn proposition_families_require_their_full_arity_and_universe() {
        let mut t = Terms::new();
        let mut env = Environment::new();
        let one = t.succ(0);
        let sort_one = t.node(Node::Sort(one));
        let nat_name = env.name("Nat");
        env.insert(Decl {
            name: nat_name,
            params: vec![],
            ty: sort_one,
            kind: Kind::Axiom,
            unsafe_: false,
            partial: false,
            identity: None,
        })
        .unwrap();
        let nat = t.constant(nat_name, &[]);
        let z_name = env.name("z");
        env.insert(Decl {
            name: z_name,
            params: vec![],
            ty: nat,
            kind: Kind::Axiom,
            unsafe_: false,
            partial: false,
            identity: None,
        })
        .unwrap();
        let z = t.constant(z_name, &[]);
        let u_name = env.name("u");
        let u = t.level(Univ::Param(u_name));
        let sort_u = t.node(Node::Sort(u));
        let family_type = t.node(Node::Pi(nat, sort_u));
        let family_name = env.name("P");
        env.insert(Decl {
            name: family_name,
            params: vec![u_name],
            ty: family_type,
            kind: Kind::Axiom,
            unsafe_: false,
            partial: false,
            identity: None,
        })
        .unwrap();
        let prop_family = t.constant(family_name, &[0]);
        let data_family = t.constant(family_name, &[one]);
        let proposition = t.app(prop_family, z);
        let data_type = t.app(data_family, z);
        let overapplied = t.app(proposition, z);
        let mut checker = Checker::new(crate::limits::Config::DEFAULT, t, &env, &crate::synthetic::Context::LIVE, crate::nbe::Store::default(), vec![]);
        assert!(!checker.is_prop(prop_family).unwrap());
        assert!(checker.is_prop(proposition).unwrap());
        assert!(!checker.is_prop(data_type).unwrap());
        assert!(checker.is_prop(overapplied).is_err());
    }
    #[test]
    fn and_recursor_can_discard_its_proof_fields() {
        let mut t = Terms::new();
        let mut env = Environment::new();
        let prop = t.node(Node::Sort(0));
        let one = t.succ(0);
        let type_ = t.node(Node::Sort(one));
        let nat = axiom(&mut env, "Nat", type_);
        let nat = t.constant(nat, &[]);
        let p = axiom(&mut env, "P", prop);
        let p = t.constant(p, &[]);
        let q = axiom(&mut env, "Q", prop);
        let q = t.constant(q, &[]);
        let both = env.name("And");
        let ctor = env.name("And.intro");
        let rec = env.name("And.rec");
        let both_expr = t.constant(both, &[]);
        env.insert(Decl {
            name: both,
            params: vec![],
            ty: prop,
            kind: Kind::Inductive {
                params: 0,
                indices: 0,
                ctors: vec![ctor],
                recursive: false,
                reflexive: false,
                nested: 0,
                all: vec![both],
                result: 0,
                index: 0,
            },
            unsafe_: false,
            partial: false,
            identity: None,
        })
        .unwrap();
        let tail = t.node(Node::Pi(q, both_expr));
        let ctor_type = t.node(Node::Pi(p, tail));
        env.insert(Decl {
            name: ctor,
            params: vec![],
            ty: ctor_type,
            kind: Kind::Constructor {
                induct: both,
                params: 0,
                fields: 2,
            },
            unsafe_: false,
            partial: false,
            identity: None,
        })
        .unwrap();
        let h = axiom(&mut env, "h", both_expr);
        let h = t.constant(h, &[]);
        let mut ck = Checker::new(crate::limits::Config::DEFAULT, t, &env, &crate::synthetic::Context::LIVE, crate::nbe::Store::default(), vec![]);
        let motive_type = ck.en.t.node(Node::Pi(both_expr, type_));
        let motive = ck.local(motive_type, None, None);
        let x = ck.local(p, None, None);
        let y = ck.local(q, None, None);
        let cf = ck.en.t.constant(ctor, &[]);
        let constructed = ck.en.t.apps(cf, &[x, y]);
        let result = ck.en.t.app(motive, constructed);
        let minor_type = ck.bind(&[x, y], result, false);
        let minor = ck.local(minor_type, None, None);
        let major = ck.local(both_expr, None, None);
        let result = ck.en.t.app(motive, major);
        let rec_type = ck.bind(&[motive, minor, major], result, false);
        let rhs = ck.en.t.apps(minor, &[x, y]);
        let rhs = ck.bind(&[motive, minor, x, y], rhs, true);
        let (mut t, _) = ck.into_parts();
        env.insert(Decl {
            name: rec,
            params: vec![],
            ty: rec_type,
            kind: Kind::Recursor {
                params: 0,
                indices: 0,
                motives: 1,
                minors: 1,
                rules: vec![Rule {
                    ctor,
                    nfields: 2,
                    rhs,
                }],
                k: false,
                induct: both,
            },
            unsafe_: false,
            partial: false,
            identity: None,
        })
        .unwrap();
        let motive = t.node(Node::Lam(both_expr, nat));
        let zero = t.node(Node::Nat(BigUint::zero().into()));
        let tail = t.node(Node::Lam(q, zero));
        let minor = t.node(Node::Lam(p, tail));
        let rf = t.constant(rec, &[]);
        let call = t.apps(rf, &[motive, minor, h]);
        let mut ck = Checker::new(crate::limits::Config::DEFAULT, t, &env, &crate::synthetic::Context::LIVE, crate::nbe::Store::default(), vec![]);
        let ty = ck.infer(call, true).unwrap();
        assert!(ck.defeq(ty, nat).unwrap());
        assert!(ck.defeq(call, zero).unwrap());
    }

    #[test]
    fn function_eta_checks_the_domain_even_when_results_are_proofs() {
        let mut terms = Terms::new();
        let mut env = Environment::new();
        let prop = terms.node(Node::Sort(0));
        let p = axiom(&mut env, "p", prop);
        let q = axiom(&mut env, "q", prop);
        let p = terms.constant(p, &[]);
        let q = terms.constant(q, &[]);
        let h = axiom(&mut env, "h", p);
        let h = terms.constant(h, &[]);
        let function_type = terms.node(Node::Pi(q, p));
        let g = axiom(&mut env, "g", function_type);
        let g = terms.constant(g, &[]);
        let lambda = terms.node(Node::Lam(p, h));
        let mut checker = Checker::new(crate::limits::Config::DEFAULT, terms, &env, &crate::synthetic::Context::LIVE, crate::nbe::Store::default(), vec![]);
        checker.infer(lambda, true).unwrap();
        assert!(!checker.defeq(lambda, g).unwrap());
    }

    #[test]
    fn checker_context_distinguishes_source_openings_from_internal_locals() {
        use crate::{env::Environment, nbe::Store, term::Terms};
        let environment = Environment::new();
        let mut ck = Checker::new(crate::limits::Config::DEFAULT, Terms::new(), &environment, &crate::synthetic::Context::LIVE, Store::default(), vec![]);
        let prop = ck.en.t.node(Node::Sort(0));
        let one = ck.en.t.succ(0);
        let ty = ck.en.t.node(Node::Sort(one));
        ck.local(ty, None, None);
        let binder = ck.en.t.node(Node::Pi(ty, ty));
        let (locals, _) = ck.telescope(binder, |ck, _, domain, source| {
            Ok(Some(ck.local(domain, None, Some(source))))
        }).unwrap();
        let bad = ck.en.t.app(prop, locals[0]);
        let error = ck.infer(bad, true).unwrap_err();
        let KernelException::FunExpected { lctx, .. } = error.exception() else {
            panic!("{error:?}")
        };
        assert_eq!(lctx.locals.len(), 2);
        assert_eq!(lctx.locals[0].binder, None);
        assert_eq!(lctx.locals[1].binder, Some(binder));
    }

    #[test]
    fn check_typed_rejects_diagnostic_failure_without_fallback_accept() {
        let mut t = Terms::new();
        let mut env = Environment::new();
        let prop = t.node(Node::Sort(0));
        let one = t.succ(0);
        let type0 = t.node(Node::Sort(one));
        let name = env.str_name(0, "BadDef");
        // Value `Prop Prop` fails with FunExpected during check_decl_value;
        // check_typed must return Err with the structured diagnostic.
        let bad_val = t.app(prop, prop);
        let d = Decl {
            name,
            params: vec![],
            ty: type0,
            kind: Kind::Definition { value: bad_val, hints: Hints::Abbrev },
            unsafe_: false,
            partial: false,
            identity: None,
        };
        let mut ck = Checker::new(crate::limits::Config::DEFAULT, t, &env, &crate::synthetic::Context::LIVE, Store::default(), vec![]);
        let err = check_typed(&mut ck.en, &d, Some(bad_val), false).unwrap_err();
        assert!(matches!(err.exception(), KernelException::FunExpected { .. }), "{err:?}");
    }

}
