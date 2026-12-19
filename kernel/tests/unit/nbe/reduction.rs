mod tests {
    use super::*;

    #[test]
    fn only_an_old_whnf_result_reclaims_the_region() {
        for old_result in [false, true] {
            let mut environment = Environment::new();
            let mut terms = Terms::new();
            let prop = terms.node(Node::Sort(0));
            let bound = terms.node(Node::Bound(1));
            let inner = terms.node(Node::Let(prop, prop, bound));
            let rhs = terms.node(Node::Let(prop, prop, inner));
            let name = environment.name("testReduction");
            environment
                .insert(Decl {
                    name,
                    params: vec![],
                    ty: prop,
                    kind: Kind::Definition {
                        value: rhs,
                        hints: Hints::Abbrev,
                    },
                    unsafe_: false,
                    partial: false,
                    identity: None,
                })
                .unwrap();
            let mut en = Engine::new(
                crate::limits::Config::DEFAULT,
                terms,
                None,
                &environment,
                &crate::synthetic::Context::LIVE,
                Store::default(),
                vec![],
                false,
                false,
            );
            let input = en.constant(name, List(0));
            if old_result {
                en.sort(0);
            }
            let values = en.s.vals.len();
            let envs = en.s.envs.len();
            en.admission.head = Some(name);
            en.in_whnf = true;
            let output = en.scoped_whnf(input).ok().unwrap();
            en.in_whnf = false;
            assert!(matches!(en.view().val(output), Val::Sort(0)));
            assert_eq!(en.whnf(input).ok(), Some(output));
            assert!(en.trial_evals.is_empty());
            assert_eq!(en.admission.head, None);
            if old_result {
                assert_eq!(en.s.vals.len(), values);
                assert_eq!(en.s.envs.len(), envs);
                assert!(!en.s.unfolded.contains_key(&(name, List(0))));
                assert_eq!(en.s.vals[input.0 as usize].red, NONE);
            } else {
                assert!(output.0 as usize >= values);
                assert_eq!(en.s.unfolded.get(&(name, List(0))), Some(&output));
                assert_eq!(en.s.envs.len(), envs + 1);
                assert_eq!(en.extend(ROOT, output).0 as usize, envs);
                assert_eq!(en.s.envs.len(), envs + 1);
            }
        }
    }
    #[test]
    fn rollback_preserves_every_old_nat_payload_across_slot_reuse() {
        let environment = Environment::new();
        let mut t = Terms::new();
        let prop = t.node(Node::Sort(0));
        let temporary = t.node(Node::Nat(Arc::new(123_u32.into())));
        let seven = t.node(Node::Nat(Arc::new(7_u32.into())));
        let body = t.node(Node::Let(prop, temporary, seven));
        let mut en = Engine::new(
            crate::limits::Config::DEFAULT,
            t,
            None,
            &environment,
            &crate::synthetic::Context::LIVE,
            Store::default(),
            vec![],
            false,
            false,
        );
        let answer = en.nat(7_u32.into());
        let unrelated = en.nat(99_u32.into());
        // An old slot can denote a payload independently of the interning hint
        // that points at the first slot for that number.
        let alias = en.push(en.view().val(unrelated));
        let local = en.push_local(prop, Some(body));
        let v = en.local(local).ok().unwrap();
        let payloads = en.s.nats.clone();
        let suffix = en.s.vals.len();
        en.in_whnf = true;
        assert_eq!(en.scoped_whnf(v).ok(), Some(answer));
        en.in_whnf = false;
        assert_eq!(en.s.nats.len(), payloads.len());
        assert!(
            payloads
                .iter()
                .zip(&en.s.nats)
                .all(|(old, kept)| Arc::ptr_eq(old, kept))
        );
        assert!(!en.s.nat_ids.contains_key(&BigUint::from(123_u32)));
        let replacement = en.nat(456_u32.into());
        assert_eq!(replacement.0 as usize, suffix);
        assert!(matches!(en.view().val(replacement), Val::Nat(i) if i as usize == payloads.len()));
        for v in [unrelated, alias] {
            assert_eq!(en.view().nat_value(v), Some(&99_u32.into()));
        }
        assert_eq!(en.view().nat_value(answer), Some(&7_u32.into()));
    }

    #[test]
    fn retained_universe_lists_and_term_roots_survive_reuse_of_suffix_ids() {
        let mut environment = Environment::new();
        let mut t = Terms::new();
        let prop = t.node(Node::Sort(0));
        let one = t.succ(0);
        let param = environment.name("u");
        let u = t.level(Univ::Param(param));
        let sort_u = t.node(Node::Sort(u));
        let function_ty = t.node(Node::Pi(sort_u, sort_u));
        let f = environment.name("f");
        environment
            .insert(Decl {
                name: f,
                params: vec![param],
                ty: function_ty,
                kind: Kind::Axiom,
                unsafe_: false,
                partial: false,
                identity: None,
            })
            .unwrap();
        let head = t.constant(f, &[one]);
        let application = t.app(head, prop);
        let body = t.node(Node::Let(sort_u, application, prop));
        t.freeze();
        let mut en = Engine::new(
            crate::limits::Config::DEFAULT,
            t,
            None,
            &environment,
            &crate::synthetic::Context::LIVE,
            Store::default(),
            vec![],
            false,
            false,
        );
        let local = en.push_local(prop, Some(body));
        let input = en.local(local).ok().unwrap();
        let output = en.sort(0);
        let syntax = en.t.checkpoint();
        let suffix = en.s.vals.len();
        let initial_neus = en.s.neus.len();
        assert!(en.s.const_lists.get(u64::from(head)).is_none());
        en.in_whnf = true;
        assert_eq!(en.scoped_whnf(input).ok(), Some(output));
        en.in_whnf = false;
        assert_eq!(en.t.checkpoint(), syntax);
        assert_eq!(en.locals[local as usize].1, Some(body));
        assert_eq!(en.s.neus.len(), initial_neus);
        let list = en.s.const_lists.get(u64::from(head)).unwrap();
        let level = en.s.imported.get(u64::from(one)).unwrap();
        assert_eq!(en.view().levels(list), &[level]);
        assert!(en.s.heads.get(pack(f, list.0)).is_none());
        assert!(en.s.eval.get(pack(ROOT.0, application)).is_none());
        let replacement = en.nat(11_u32.into());
        assert_eq!(replacement.0 as usize, suffix);
        let rebuilt = en.eval(ROOT, application).ok().unwrap();
        assert!(matches!(en.view().val(rebuilt),
            Val::Neutral(Head::Const(n,l,_), sp) if n==f && l==list && en.view().args(sp)==[output]));
        assert_eq!(en.whnf(input).ok(), Some(output));
        en.assert_reduction_roots(syntax);
    }

    #[test]
    fn old_whnf_result_commits_a_local_materialized_in_an_ignored_let_rhs() {
        let mut environment = Environment::new();
        let mut t = Terms::new();
        let one = t.succ(0);
        let ty = t.node(Node::Sort(one));
        let prop = t.node(Node::Sort(0));
        let unary = t.node(Node::Pi(ty, ty));
        let arg = t.node(Node::Bound(0));

        // f := fun g => let _ := g Prop; Prop
        let ignored = t.app(arg, prop);
        let body = t.node(Node::Let(ty, ignored, prop));
        let f_value = t.node(Node::Lam(unary, body));
        let f = environment.name("f");
        environment
            .insert(Decl {
                name: f,
                params: vec![],
                ty: t.node(Node::Pi(unary, ty)),
                kind: Kind::Definition {
                    value: f_value,
                    hints: Hints::Abbrev,
                },
                unsafe_: false,
                partial: false,
                identity: None,
            })
            .unwrap();

        // g applies the frame local x repeatedly. Evaluating the closure leaves
        // x unmaterialized until f forces g Prop inside its reduction.
        let x = t.node(Node::Free(0));
        let step = t.app(x, arg);
        let mut body = arg;
        const APPLICATIONS: usize = 16 * 1024;
        for _ in 0..APPLICATIONS {
            body = t.node(Node::Let(ty, step, body));
        }
        let g = t.node(Node::Lam(ty, body));
        let f = t.constant(f, &[]);
        let application = t.app(f, g);
        t.freeze();
        let mut en = Engine::new(
            crate::limits::Config::DEFAULT,
            t,
            None,
            &environment,
            &crate::synthetic::Context::LIVE,
            Store::default(),
            vec![],
            false,
            false,
        );
        let index = en.push_local(unary, None);
        assert_eq!(index, 0);
        let key = (en.s.context, index, unary, None);
        let local_ty = en.eval(ROOT, unary).ok().unwrap();
        let expected = en.sort(0);
        let input = en.eval(ROOT, application).ok().unwrap();
        let prefix = en.s.vals.len();
        assert!(en.s.locals.is_empty() && !en.s.local_ids.contains_key(&key));

        en.in_whnf = true;
        assert_eq!(en.scoped_whnf(input).ok(), Some(expected));
        en.in_whnf = false;

        assert_eq!(en.s.locals.len(), 1);
        let row = &en.s.locals[0];
        assert_eq!((row.index, row.ty, row.value), (index, local_ty, None));
        assert_eq!(en.s.local_ids.get(&key), Some(&row.head));
        assert!(matches!(
            en.view().val(row.head),
            Val::Neutral(Head::Local(0), 0)
        ));
        assert!(row.head.0 as usize >= prefix);
        assert!(en.s.vals.len() - prefix >= APPLICATIONS);
    }
}
