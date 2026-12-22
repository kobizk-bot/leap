impl Store {
    /// The operations it holds a native authorisation decision for.
    pub(crate) fn authorizations(&self) -> usize {
        self.native.len()
    }

    pub(crate) fn generation(&self) -> Option<u64> {
        self.generation
    }
}

impl<'v, 'a> View<'v, 'a> {
    #[inline(always)]
    fn meta(self, e: Expr) -> Meta {
        self.t.meta_from_packed(e, self.packed(e))
    }

    #[inline(always)]
    fn has_free(self, e: Expr) -> bool {
        self.packed(e).has_free()
    }
}

impl<'a> Engine<'a> {
    /// An evaluation environment canonicalized by the variables `e` mentions,
    /// with the same universe substitution and values at those indices.
    #[inline]
    fn key_env(&mut self, env: EnvId, e: Expr) -> Result<EnvId> {
        use crate::scope_backend::KeySupport;
        let (support, mask) = self.view().meta(e).key_support();
        match support {
            KeySupport::Closed => Ok(self.view().root_of(env)),
            KeySupport::Masked => self.masked_key(env, mask),
            KeySupport::Sparse => self.sparse_key(env, e),
        }
    }

    /// Fast key environment for `eval_memo` / `infer`: preserves sparse pruning
    /// for closures (`Lam`/`Pi`) at moderate depths so unmentioned rigid captures
    /// are discarded, and for any non-complete (already pruned) environment so
    /// absent-variable checks remain exact; bypasses quadratic sparse-frame
    /// construction on complete deep `App`/`Let`/`Proj` ladders once loose-variable
    /// bounds are verified.
    #[inline]
    fn fast_key_env(&mut self, env: EnvId, e: Expr) -> Result<EnvId> {
        let meta = self.view().packed(e).meta();
        self.fast_key_env_inline(env, e, meta)
    }
}

mod tests {
    use super::*;

    /// An engine over an empty environment.
    fn engine(environment: &Environment) -> Engine<'_> {
        Engine::new(
            crate::limits::Config::DEFAULT,
            Terms::new(),
            None,
            environment,
            &crate::synthetic::Context::LIVE,
            Store::default(),
            vec![],
            false,
            false,
        )
    }

    /// A binder variable's level stays below `u32::MAX`.
    #[test]
    #[should_panic(expected = "binder depth overflow")]
    fn a_binder_variable_past_the_last_level_is_refused() {
        let environment = Environment::new();
        let mut en = engine(&environment);
        let ty = en.sort(0);
        en.fresh(u32::MAX, ty);
    }

    #[test]
    #[should_panic(expected = "declaration arity overflow")]
    fn arities_do_not_wrap() {
        add_arity(usize::MAX, 1);
    }

    /// The level pair packing to the universe table's empty marker interns like any other list.
    #[test]
    fn the_maximal_level_pair_interns_once() {
        let environment = Environment::new();
        let mut en = engine(&environment);
        let levels = [u32::MAX, u32::MAX];
        let list = en.list(&levels);
        assert_eq!(en.list(&levels), list);
        assert_eq!(en.view().levels(list), levels);
        assert_eq!(en.s.list2.len(), 0);
    }

    /// Local context identities never wrap onto a context whose locals the store still holds.
    #[test]
    #[should_panic(expected = "local context overflow")]
    fn local_contexts_do_not_wrap() {
        let mut store = Store::default();
        store.context = u32::MAX;
        store.new_local_context();
    }

    /// A spent heartbeat budget fails conversion at its first unfolding
    /// (`charge_probe`), and rejects the check even when the check goes on
    /// as if the comparison had not failed.
    #[test]
    fn a_limit_reached_in_conversion_rejects_the_check() {
        use crate::declaration::{Constructor, Declaration, Inductive, InductiveBlock, Safety, Signature};
        let mut input = crate::parse::Input::new(std::num::NonZeroUsize::MIN);
        let one = input.t.succ(0);
        let ty = input.t.node(Node::Sort(one));
        let [nat, zero, succ, two] = ["Nat", "Nat.zero", "Nat.succ", "two"].map(|n| input.env.name(n));
        let nt = input.t.constant(nat, &[]);
        let st = input.t.node(Node::Pi(nt, nt));
        let signature = |name, ty| Signature { name, params: vec![], ty };
        input.declare(Declaration::Inductive(InductiveBlock { params: 0, types: vec![Inductive {
            signature: signature(nat, ty), indices: 0, unsafe_: false,
            constructors: vec![Constructor { signature: signature(zero, nt), fields: 0, unsafe_: false },
                Constructor { signature: signature(succ, st), fields: 1, unsafe_: false }],
        }] })).unwrap();
        let (z, s) = (input.t.constant(zero, &[]), input.t.constant(succ, &[]));
        let literal = input.t.app(s, z);
        let literal = input.t.app(s, literal);
        input.declare(Declaration::Definition { signature: signature(two, nt), value: literal, hints: crate::env::Hints::Regular(1), safety: Safety::Safe }).unwrap();
        input.flush().unwrap();
        let mut en = Engine::new(crate::limits::Config::DEFAULT, std::mem::take(&mut input.t), None, &input.env, &crate::synthetic::Context::LIVE, Store::default(), vec![], false, false);
        let unfolded = en.named(two, &[]);
        let value = en.eval(ROOT, literal).ok().unwrap();
        en.budget = crate::limits::Budget::from(crate::limits::Limits::spent());
        assert!(en.conv(unfolded, value).is_err());
        let caught = en.budget.finish(Ok(()));
        assert!(matches!(caught.unwrap_err().exception(), KernelException::DeterministicTimeout));
        en.budget = crate::limits::Budget::unlimited();
        assert!(en.conv(unfolded, value).ok().unwrap());
    }

    #[test]
    fn successor_scan_is_iterative_and_only_marks_complete_walks() {
        let mut input = crate::parse::Input::new(std::num::NonZeroUsize::MIN);
        input.read(crate::fixtures::text!("tests/nat-init").as_bytes(), None).unwrap();
        let wrapper = input.env.name("wrappedSucc");
        let opaque = input.env.name("opaqueNat");
        let mut en = Engine::new(
            crate::limits::Config::DEFAULT,
            std::mem::take(&mut input.t), None, &input.env, &crate::synthetic::Context::LIVE, Store::default(), vec![], false, false,
        );
        let succ = en.named(input.env.name_map()["Nat.succ"], &[]);
        let zero = en.named(input.env.name_map()["Nat.zero"], &[]);
        let stuck = en.push(Val::Neutral(Head::Const(opaque, List(0), Class::Opaque), 0));
        let wrapped = en.push(Val::Neutral(Head::Const(wrapper, List(0), Class::Definition), 0));
        en.s.unfolded.insert((wrapper, List(0)), succ);
        en.limit_recursion(4);
        let mut chain = zero;
        for _ in 0..1200 {
            chain = en.neutral_apply(succ, chain);
        }
        en.probe = Some(10);
        assert!(en.as_nat(chain).is_err());
        assert!(en.aborted);
        en.aborted = false;
        en.failure = None;
        let mut cursor = chain;
        for _ in 0..1200 {
            let slot = &en.s.vals[cursor.0 as usize];
            assert_eq!((slot.red, slot.whnf_or_domain), (NONE, NONE));
            cursor = en.nat_predecessor(cursor);
        }
        for cold in [true, false] {
            en.probe = Some(2048);
            assert_eq!(en.as_nat(chain).ok().flatten(), Some(BigUint::from(1200u32)));
            if !cold {
                assert_eq!(en.probe, Some(2048));
            }
        }
        en.probe = None;
        let mut root_zero = zero;
        for _ in 0..20_000 {
            root_zero = en.neutral_apply(wrapped, root_zero);
        }
        let folded = en.weak_head(root_zero).unwrap();
        assert_eq!(en.view().nat_value(folded), Some(&BigUint::from(20_000u32)));
        // Warm `whnf` and `as_nat` on the folded root both return 20_000 without re-walking.
        en.probe = Some(0);
        assert_eq!(en.weak_head(root_zero).unwrap(), folded);
        assert_eq!(en.as_nat(root_zero).unwrap(), Some(BigUint::from(20_000u32)));
        en.probe = None;

        let mut root_stuck = stuck;
        for _ in 0..20_000 {
            root_stuck = en.neutral_apply(wrapped, root_stuck);
        }
        let mut cursor = en.weak_head(root_stuck).unwrap();
        // Peeling a validated stuck chain needs no more head reduction steps.
        en.probe = Some(0);
        for _ in 0..20_000 {
            assert_eq!(en.s.vals[cursor.0 as usize].red, STUCK);
            let pred = en.nat_predecessor(cursor);
            cursor = en.weak_head(pred).unwrap();
        }
        assert_eq!(cursor, stuck);
        en.probe = None;
    }

    #[test]
    fn numeral_size_charges_whole_limbs_even_for_scalars() {
        for (n, bytes) in [(0, 8), (1, 8), (u64::MAX, 8)] {
            assert_eq!(numeral_bytes(&BigUint::from(n)), bytes);
        }
        for (bit, bytes) in [(64usize, 16), (127, 16), (128, 24)] {
            assert_eq!(numeral_bytes(&(BigUint::one() << bit)), bytes);
        }
    }

    #[test]
    fn native_size_estimates_and_count_precedence() {
        let mut input = crate::parse::Input::new(std::num::NonZeroUsize::MIN);
        input.read(crate::fixtures::text!("tests/nat-init").as_bytes(), None).unwrap();
        let huge = 1u64 << 32;
        for (op, base, count, reason) in [
            ("Nat.pow", 2u64, crate::limits::DEFAULT_NAT_MAX_SIZE / 8 + 1, "maximum numeral size; increase the LEAN_NAT_MAX_SIZE environment variable to allow it"),
            ("Nat.pow", 2, huge, "32-bit unsigned integer"),
            ("Nat.pow", 1, huge, "32-bit unsigned integer"),
            ("Nat.pow", 0, huge, "32-bit unsigned integer"),
            ("Nat.shiftLeft", 1, (crate::limits::DEFAULT_NAT_MAX_SIZE - 8) * 8, "size exceeds the maximum; increase the LEAN_NAT_MAX_SIZE environment variable to allow it"),
            ("Nat.shiftLeft", 1, huge, "32-bit unsigned integer"),
        ] {
            let f = input.t.constant(input.env.name_map()[op], &[]);
            let a = input.t.node(Node::Nat(BigUint::from(base).into()));
            let b = input.t.node(Node::Nat(BigUint::from(count).into()));
            let partial = input.t.app(f, a);
            let e = input.t.app(partial, b);
            for _ in 0..2 {
                let err = input.whnf_under(vec![], e, 0).unwrap_err();
                assert!(matches!(err, crate::error::Error::Unsupported(_)) && err.to_string().contains(reason), "{err}");
            }
        }
        let shift = input.t.constant(input.env.name_map()["Nat.shiftLeft"], &[]);
        let zero = input.t.node(Node::Nat(BigUint::zero().into()));
        let count = input.t.node(Node::Nat(BigUint::from(huge).into()));
        let partial = input.t.app(shift, zero);
        let expr = input.t.app(partial, count);
        let result = input.whnf_under(vec![], expr, 0).unwrap();
        assert_eq!(input.t.unpack(result), Node::Nat(BigUint::zero().into()));
    }

    #[test]
    fn native_gcd_and_pow_on_two_zeros() {
        let mut input = crate::parse::Input::new(std::num::NonZeroUsize::MIN);
        input.read(crate::fixtures::text!("tests/nat-init").as_bytes(), None).unwrap();
        let mut engine = Engine::new(
            crate::limits::Config::DEFAULT,
            std::mem::take(&mut input.t), None, &input.env, &crate::synthetic::Context::LIVE, Store::default(), vec![], false, false,
        );
        let zero = engine.nat(BigUint::zero());
        for (name, expected) in [("Nat.gcd", 0u32), ("Nat.pow", 1u32)] {
            let name = input.env.name_map()[name];
            assert!(crate::native::authorized(&mut engine.t, &input.env, &crate::synthetic::Context::LIVE, &mut engine.s.native, name));
            let function = engine.named(name, &[]);
            let left = engine.neutral_apply(function, zero);
            let application = engine.neutral_apply(left, zero);
            let Val::Neutral(_, spine) = engine.view().val(application) else { unreachable!() };
            let Ok(Some(result)) = engine.native_arithmetic(name, spine, true) else {
                panic!("expected a native arithmetic result");
            };
            let Val::Nat(index) = engine.view().val(result) else { unreachable!() };
            assert_eq!(engine.s.nats[index as usize].as_ref(), &BigUint::from(expected));
        }
    }

    /// `(x + (2^64 - 1)) % 2^64` with `x` a variable is no numeral: native arithmetic declines it at once, without
    /// reducing `x + (2^64 - 1)` one successor at a time.
    #[test]
    fn an_open_sum_with_a_large_numeral_is_no_numeral() {
        let mut input = crate::parse::Input::new(std::num::NonZeroUsize::MIN);
        input.read(crate::fixtures::text!("tests/nat-init").as_bytes(), None).unwrap();
        let mut engine = Engine::new(
            crate::limits::Config::DEFAULT,
            std::mem::take(&mut input.t), None, &input.env, &crate::synthetic::Context::LIVE, Store::default(), vec![], false, false,
        );
        let (add, modulo) = (input.env.name_map()["Nat.add"], input.env.name_map()["Nat.mod"]);
        for name in [add, modulo] {
            assert!(crate::native::authorized(&mut engine.t, &input.env, &crate::synthetic::Context::LIVE, &mut engine.s.native, name));
        }
        let nat = engine.named(input.env.name_map()["Nat"], &[]);
        let x = engine.fresh(0, nat);
        let large = engine.nat(BigUint::from(u64::MAX));
        let add = engine.named(add, &[]);
        let add = engine.neutral_apply(add, x);
        let sum = engine.neutral_apply(add, large);
        let modulus = engine.nat(BigUint::from(u64::MAX) + 1u32);
        let modulo_f = engine.named(modulo, &[]);
        let left = engine.neutral_apply(modulo_f, sum);
        let application = engine.neutral_apply(left, modulus);
        let Val::Neutral(_, spine) = engine.view().val(application) else { unreachable!() };
        static NEVER: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);
        let result = crate::limits::with_limits(1_000_000, 0, &NEVER, || {
            engine.budget = crate::limits::Budget::from(crate::limits::Limits::declaring());
            engine.native_arithmetic(modulo, spine, true)
        });
        assert!(matches!(result, Ok(None)));
    }

    fn string_iota_is_stuck(ctor_params: usize, positive: bool, k: bool, supported: bool) -> bool {
        use crate::parse::Input;
        use std::num::NonZeroUsize;
        let mut input = Input::new(NonZeroUsize::new(1).unwrap());
        input.read(crate::fixtures::text!("verification/counterexamples/string-ordinary").as_bytes(), None).unwrap();
        let mut t = std::mem::take(&mut input.t);
        let env = &mut input.env;
        let one = t.succ(0);
        let sort = t.node(Node::Sort(if positive { one } else { 0 }));
        let type_ = t.node(Node::Sort(one));
        let carrier = env.name("Carrier");
        let ctor = env.name("Carrier.mk");
        let rec = env.name("Carrier.rec");
        let char_ = t.constant(env.name("Char"), &[]);
        let mut family = t.constant(carrier, &[]);
        let family_ty = if ctor_params == 0 { sort } else {
            family = t.app(family, char_);
            t.node(Node::Pi(type_, sort))
        };
        let ctor_ty = if ctor_params == 0 { family } else {
            let former = t.constant(carrier, &[]);
            let bound = t.node(Node::Bound(0));
            let result = t.app(former, bound);
            t.node(Node::Pi(type_, result))
        };
        let nat = t.constant(env.name("Nat"), &[]);
        let rec_ty = t.node(Node::Pi(family, nat));
        let rhs = t.node(Node::Nat(BigUint::from(37u32).into()));
        for (name, ty, kind) in [
            (carrier, family_ty, Kind::Inductive { params: ctor_params, indices: 0,
                ctors: vec![ctor], recursive: false, reflexive: false, nested: 0,
                all: vec![carrier], result: if positive { one } else { 0 }, index: 0 }),
            (ctor, ctor_ty, Kind::Constructor { induct: carrier, params: ctor_params, fields: 0 }),
            (rec, rec_ty, Kind::Recursor { params: 0, indices: 0, motives: 0, minors: 0,
                rules: vec![crate::env::Rule { ctor, nfields: 0, rhs }], k, induct: carrier }),
        ] {
            env.insert(Decl { name, params: vec![], ty, kind, unsafe_: false, partial: false, identity: None }).unwrap();
        }
        let string = env.name("String");
        let mut d = env.get(string).unwrap().clone();
        d.kind = Kind::Definition { value: family, hints: Hints::Abbrev };
        env.decls_mut().insert(string, Arc::new(d));
        let of_list = env.name("String.ofList");
        let mut d = env.get(of_list).unwrap().clone();
        let NodeView::Pi(list, _) = t.view_node(d.ty) else { unreachable!() };
        let mut body = t.constant(ctor, &[]);
        if ctor_params != 0 { body = t.app(body, char_); }
        let value = t.node(Node::Lam(list, body));
        d.kind = Kind::Definition { value, hints: Hints::Abbrev };
        env.decls_mut().insert(of_list, Arc::new(d));
        if !supported {
            let of_nat = env.name("Char.ofNat");
            let mut d = env.get(of_nat).unwrap().clone();
            d.params.push(env.name("extra"));
            env.decls_mut().insert(of_nat, Arc::new(d));
        }
        let literal = t.node(Node::Str(Arc::new(String::new())));
        let rec_expr = t.constant(rec, &[]);
        let call = t.app(rec_expr, literal);
        let mut en = Engine::new(crate::limits::Config::DEFAULT, t, None, env, &crate::synthetic::Context::LIVE, Store::default(), vec![], false, false);
        let call = en.eval_term(call).unwrap();
        let Val::Neutral(Head::Const(_, ls, _), sp) = en.view().val(call) else { unreachable!() };
        en.iota(rec, ls, sp).ok().expect("iota verdict").is_none()
    }

    #[test]
    fn string_iota_requires_a_parameterless_constructor() {
        assert!(string_iota_is_stuck(1, true, false, true));
    }

    #[test]
    fn string_iota_requires_a_positive_major_level() {
        assert!(string_iota_is_stuck(0, false, false, true));
    }

    #[test]
    fn string_iota_does_not_use_k_reduction() {
        assert!(string_iota_is_stuck(0, false, true, true));
    }

    #[test]
    fn string_iota_fires_at_a_positive_parameterless_constructor() {
        assert!(!string_iota_is_stuck(0, true, false, true));
    }

    #[test]
    fn string_iota_declines_an_unsupported_expansion() {
        assert!(string_iota_is_stuck(0, true, false, false));
    }

    #[test]
    fn pending_additions_force_the_shared_operand_after_the_left() {
        let mut environment = Environment::new();
        let add = environment.name("Nat.add");
        let rec = environment.name("rec");
        let mut en = engine(&environment);
        en.limit_recursion(4);
        en.in_whnf = true;
        let plus = en.push(Val::Neutral(Head::Const(add, List(0), Class::Definition), 0));
        let recursor = Val::Neutral(Head::Const(rec, List(0), Class::Recursor), 0);
        let one = en.nat(BigUint::one());
        for by in [1u32, 0, 2] {
            let rhs = en.push(recursor);
            let value = en.nat(BigUint::from(by));
            en.s.vals[rhs.0 as usize].red = value.0;
            let mut root = en.push(recursor);
            en.s.vals[root.0 as usize].red = one.0;
            for _ in 0..20_000 {
                let f = en.neutral_apply(plus, root);
                let application = en.neutral_apply(f, rhs);
                root = en.push(recursor);
                en.s.vals[root.0 as usize].red = application.0;
            }
            for _ in 0..2 {
                let operands = en.native_operands(Op::Add, add, root, rhs, true).ok().flatten();
                assert_eq!(operands, Some((BigUint::from(1 + 20_000 * by), BigUint::from(by))));
            }
        }
        // An unknown recursor fails if forced. A stuck left must skip it.
        let rhs = en.push(recursor);
        let left = en.push(recursor);
        en.s.vals[left.0 as usize].red = STUCK;
        assert!(matches!(en.native_operands(Op::Add, add, left, rhs, true), Ok(None)));
        let child = en.push(recursor);
        en.s.vals[child.0 as usize].red = one.0;
        let f = en.neutral_apply(plus, child);
        let application = en.neutral_apply(f, rhs);
        let root = en.push(recursor);
        en.s.vals[root.0 as usize].red = application.0;
        assert!(en.native_operands(Op::Add, add, root, rhs, true).is_err());
        assert_eq!(en.s.vals[child.0 as usize].whnf_or_domain, NONE);
        assert_eq!(en.s.vals[application.0 as usize].red, NONE);
        assert_eq!(en.s.vals[root.0 as usize].whnf_or_domain, NONE);
    }

    #[test]
    fn small_limit_successor_scan_and_pending_addition_peak_checks() {
        let mut input = crate::parse::Input::new(std::num::NonZeroUsize::MIN);
        input.read(crate::fixtures::text!("tests/nat-init").as_bytes(), None).unwrap();
        let wrapper = input.env.name("wrappedSucc");
        let rec = input.env.name("rec");
        let add = input.env.name_map()["Nat.add"];
        let succ_name = input.env.name_map()["Nat.succ"];
        let zero_name = input.env.name_map()["Nat.zero"];

        let mut terms = std::mem::take(&mut input.t);

        // Limits below 8 bytes reject any computed scalar numeral, including Nat.succ Nat.zero,
        // without stamping visited nodes so repeated attempts still fail.
        for limit in [0u64, 7] {
            let mut en = Engine::new(
                crate::limits::Config { nat_max_size: limit, ..crate::limits::Config::DEFAULT }, terms, None, &input.env, &crate::synthetic::Context::LIVE, Store::default(), vec![], false, false,
            );
            let succ = en.named(succ_name, &[]);
            let zero = en.named(zero_name, &[]);
            let lit_zero = en.nat(BigUint::zero());
            let one_ctor = en.neutral_apply(succ, zero);
            let two_ctor = en.neutral_apply(succ, one_ctor);
            let succ_lit = en.apply(succ, lit_zero).unwrap();
            assert!(matches!(en.view().val(succ_lit), Val::Neutral(..)), "limit {limit}: eager succ must not fold above limit");
            for term in [one_ctor, two_ctor, succ_lit] {
                for _ in 0..2 {
                    let err = en.weak_head(term).unwrap_err();
                    assert!(
                        matches!(err, crate::error::Error::Unsupported(_))
                            && err.to_string().contains("LEAN_NAT_MAX_SIZE"),
                        "limit {limit}: {err}"
                    );
                    let slot = &en.s.vals[term.0 as usize];
                    assert_eq!((slot.red, slot.whnf_or_domain), (NONE, NONE));
                }
            }
            // Pending shared-RHS addition checks its peak before stamping even for 0 + 0.
            let plus = en.push(Val::Neutral(Head::Const(add, List(0), Class::Definition), 0));
            let recursor = Val::Neutral(Head::Const(rec, List(0), Class::Recursor), 0);
            let child = en.push(recursor);
            en.s.vals[child.0 as usize].red = lit_zero.0;
            let f = en.neutral_apply(plus, child);
            let application = en.neutral_apply(f, lit_zero);
            let root = en.push(recursor);
            en.s.vals[root.0 as usize].red = application.0;
            en.in_whnf = true;
            for _ in 0..2 {
                assert!(en.increment_operand(root, add, lit_zero).is_err());
                en.failure = None;
                assert_eq!(en.s.vals[child.0 as usize].whnf_or_domain, NONE);
                assert_eq!(en.s.vals[application.0 as usize].red, NONE);
                assert_eq!(en.s.vals[root.0 as usize].whnf_or_domain, NONE);
            }
            terms = en.into_parts().0;
        }

        // At limit 8, u64::MAX fits (8 bytes) while 2^64 (16 bytes) overflows in eager succ,
        // wrapped successor scans, and multi-step pending additions.
        {
            let mut en = Engine::new(
                crate::limits::Config { nat_max_size: 8, ..crate::limits::Config::DEFAULT }, terms, None, &input.env, &crate::synthetic::Context::LIVE, Store::default(), vec![], false, false,
            );
            let succ = en.named(succ_name, &[]);
            let wrapped = en.push(Val::Neutral(Head::Const(wrapper, List(0), Class::Definition), 0));
            en.s.unfolded.insert((wrapper, List(0)), succ);
            let max_minus_1 = en.nat(BigUint::from(u64::MAX - 1));
            let succ_max = en.apply(succ, max_minus_1).unwrap();
            let folded_max = en.weak_head(succ_max).unwrap();
            assert_eq!(en.view().nat_value(folded_max), Some(&BigUint::from(u64::MAX)));
            let over = en.apply(succ, folded_max).unwrap();
            assert!(matches!(en.view().val(over), Val::Neutral(..)));
            for _ in 0..2 {
                assert!(en.weak_head(over).is_err());
                let slot = &en.s.vals[over.0 as usize];
                assert_eq!((slot.red, slot.whnf_or_domain), (NONE, NONE));
            }
            let base = en.nat(BigUint::from(u64::MAX - 2));
            let s1 = en.neutral_apply(wrapped, base);
            let s2 = en.neutral_apply(wrapped, s1);
            let s3 = en.neutral_apply(wrapped, s2);
            for _ in 0..2 {
                assert!(en.weak_head(s3).is_err());
                for node in [s1, s2, s3] {
                    let slot = &en.s.vals[node.0 as usize];
                    assert_eq!(slot.whnf_or_domain, NONE);
                }
            }
            // Pending addition: first partial sum fits (u64::MAX - 1), second overflows (2^64 + 1).
            let plus = en.push(Val::Neutral(Head::Const(add, List(0), Class::Definition), 0));
            let recursor = Val::Neutral(Head::Const(rec, List(0), Class::Recursor), 0);
            let two = en.nat(BigUint::from(2u32));
            let child = en.push(recursor);
            let start = en.nat(BigUint::from(u64::MAX - 3));
            en.s.vals[child.0 as usize].red = start.0;
            let f1 = en.neutral_apply(plus, child);
            let app1 = en.neutral_apply(f1, two);
            let mid = en.push(recursor);
            en.s.vals[mid.0 as usize].red = app1.0;
            let f2 = en.neutral_apply(plus, mid);
            let app2 = en.neutral_apply(f2, two);
            let root = en.push(recursor);
            en.s.vals[root.0 as usize].red = app2.0;
            en.in_whnf = true;
            for _ in 0..2 {
                assert!(en.increment_operand(root, add, two).is_err());
                en.failure = None;
                for node in [child, mid, root] {
                    assert_eq!(en.s.vals[node.0 as usize].whnf_or_domain, NONE);
                }
                for app in [app1, app2] {
                    assert_eq!(en.s.vals[app.0 as usize].red, NONE);
                }
            }
            // Fitting two-step pending addition reaches u64::MAX exactly.
            let child_ok = en.push(recursor);
            let start_ok = en.nat(BigUint::from(u64::MAX - 4));
            en.s.vals[child_ok.0 as usize].red = start_ok.0;
            let g1 = en.neutral_apply(plus, child_ok);
            let a1 = en.neutral_apply(g1, two);
            let mid_ok = en.push(recursor);
            en.s.vals[mid_ok.0 as usize].red = a1.0;
            let g2 = en.neutral_apply(plus, mid_ok);
            let a2 = en.neutral_apply(g2, two);
            let root_ok = en.push(recursor);
            en.s.vals[root_ok.0 as usize].red = a2.0;
            assert_eq!(en.increment_operand(root_ok, add, two).ok().flatten(), Some(BigUint::from(u64::MAX)));
            terms = en.into_parts().0;
        }

        // At limit 16, check pow/shiftLeft estimate boundaries and unchecked ops at limit 0.
        {
            let mut en = Engine::new(
                crate::limits::Config { nat_max_size: 16, ..crate::limits::Config::DEFAULT }, terms, None, &input.env, &crate::synthetic::Context::LIVE, Store::default(), vec![], false, false,
            );
            for op_name in ["Nat.pow", "Nat.shiftLeft", "Nat.add", "Nat.mul"] {
                let op = input.env.name_map()[op_name];
                assert!(crate::native::authorized(&mut en.t, &input.env, &crate::synthetic::Context::LIVE, &mut en.s.native, op));
            }
            let call = |en: &mut Engine<'_>, op: &str, a: BigUint, b: BigUint| {
                let f = en.named(input.env.name_map()[op], &[]);
                let av = en.nat(a);
                let bv = en.nat(b);
                let p = en.neutral_apply(f, av);
                let e = en.neutral_apply(p, bv);
                let Val::Neutral(_, sp) = en.view().val(e) else { unreachable!() };
                en.native_arithmetic(input.env.name_map()[op], sp, true)
            };
            assert!(call(&mut en, "Nat.pow", BigUint::from(2u32), BigUint::from(2u32)).is_ok());
            assert!(call(&mut en, "Nat.pow", BigUint::from(2u32), BigUint::from(3u32)).is_err());
            let Failure::Error(err) = en.take_failure() else { panic!("expected Error failure") };
            assert!(err.to_string().contains("Nat.pow") && err.to_string().contains("LEAN_NAT_MAX_SIZE"), "{err}");
            assert!(call(&mut en, "Nat.shiftLeft", BigUint::one(), BigUint::from(56u32)).is_ok());
            assert!(call(&mut en, "Nat.shiftLeft", BigUint::one(), BigUint::from(64u32)).is_err());
            en.failure = None;
            let max_16 = (BigUint::one() << 128usize) - BigUint::one();
            assert!(call(&mut en, "Nat.add", max_16.clone(), BigUint::zero()).is_ok());
            assert!(call(&mut en, "Nat.add", max_16, BigUint::one()).is_err());
            en.failure = None;
            terms = en.into_parts().0;
        }
        {
            let mut en = Engine::new(
                crate::limits::Config { nat_max_size: 0, ..crate::limits::Config::DEFAULT }, terms, None, &input.env, &crate::synthetic::Context::LIVE, Store::default(), vec![], false, false,
            );
            for op_name in ["Nat.pow", "Nat.shiftLeft", "Nat.div", "Nat.mod", "Nat.sub"] {
                let op = input.env.name_map()[op_name];
                assert!(crate::native::authorized(&mut en.t, &input.env, &crate::synthetic::Context::LIVE, &mut en.s.native, op));
            }
            let call = |en: &mut Engine<'_>, op: &str, a: u32, b: u32| {
                let f = en.named(input.env.name_map()[op], &[]);
                let av = en.nat(BigUint::from(a));
                let bv = en.nat(BigUint::from(b));
                let p = en.neutral_apply(f, av);
                let e = en.neutral_apply(p, bv);
                let Val::Neutral(_, sp) = en.view().val(e) else { unreachable!() };
                en.native_arithmetic(input.env.name_map()[op], sp, true)
            };
            // Stock does not check Nat.pow when base <= 1 or exp == 0, Nat.shiftLeft when a == 0, or div/mod.
            assert!(call(&mut en, "Nat.pow", 0, 5).is_ok());
            assert!(call(&mut en, "Nat.pow", 1, 5).is_ok());
            assert!(call(&mut en, "Nat.pow", 2, 0).is_ok());
            assert!(call(&mut en, "Nat.pow", 2, 1).is_err());
            en.failure = None;
            assert!(call(&mut en, "Nat.shiftLeft", 0, 100).is_ok());
            assert!(call(&mut en, "Nat.shiftLeft", 1, 0).is_err());
            en.failure = None;
            assert!(call(&mut en, "Nat.div", 10, 3).is_ok());
            assert!(call(&mut en, "Nat.mod", 10, 3).is_ok());
            assert!(call(&mut en, "Nat.sub", 1, 1).is_err());
            en.failure = None;
        }
    }

    #[test]
    fn pending_increment_stamps_and_fallback_follow_the_operand_result() {
        let mut environment = Environment::new();
        let add = environment.name("add");
        let rec = environment.name("rec");
        let mut terms = Terms::new();
        let ty = terms.node(Node::Sort(0));
        let seven = terms.node(Node::Nat(BigUint::from(7u32).into()));
        let body = terms.node(Node::Lam(ty, seven));
        let function = terms.node(Node::Lam(ty, body));
        let mut en = Engine::new(crate::limits::Config::DEFAULT, terms, None, &environment, &crate::synthetic::Context::LIVE, Store::default(), vec![], false, false);
        let fallback = en.eval(ROOT, function).ok().unwrap();
        en.s.unfolded.insert((add, List(0)), fallback);
        let plus = en.push(Val::Neutral(Head::Const(add, List(0), Class::Definition), 0));
        let one = en.nat(BigUint::one());
        let nonnumber = en.sort(0);
        let recursor = Val::Neutral(Head::Const(rec, List(0), Class::Recursor), 0);
        en.in_whnf = true;
        for (reduct, rhs, expected) in [(Some(one), one, Some(2u32)), (Some(one), nonnumber, Some(7)), (Some(nonnumber), one, Some(7)), (None, one, None)] {
            let child = en.push(recursor);
            if let Some(v) = reduct {
                en.s.vals[child.0 as usize].red = v.0;
            }
            let f = en.neutral_apply(plus, child);
            let application = en.neutral_apply(f, rhs);
            let root = en.push(recursor);
            en.s.vals[root.0 as usize].red = application.0;
            let result = en.increment_operand(root, add, rhs);
            if let Some(n) = expected {
                let result_id = en.nat(BigUint::from(n));
                assert_eq!(result.ok().flatten(), Some(BigUint::from(n)));
                assert_eq!(en.s.vals[child.0 as usize].whnf_or_domain, reduct.unwrap().0);
                assert_eq!(en.s.vals[application.0 as usize].red, result_id.0);
                assert_eq!(en.s.vals[root.0 as usize].whnf_or_domain, result_id.0);
            } else {
                assert!(result.is_err());
                assert_eq!(en.s.vals[child.0 as usize].whnf_or_domain, NONE);
                assert_eq!(en.s.vals[application.0 as usize].red, NONE);
                assert_eq!(en.s.vals[root.0 as usize].whnf_or_domain, NONE);
            }
            assert_eq!(en.s.vals[application.0 as usize].whnf_or_domain, NONE);
        }
    }

    #[test]
    fn nested_type_comparison_aborts_an_exhausted_argument_probe() {
        let env = Environment::new();
        let mut en = Engine::new(crate::limits::Config::DEFAULT, Terms::new(), None, &env, &crate::synthetic::Context::LIVE, Store::default(), vec![], false, false);
        let prop = en.sort(0);
        let one = en.s.u.succ(0);
        let type_ = en.sort(one);
        let key = pack(prop.0.min(type_.0), prop.0.max(type_.0));

        en.probe = Some(0);
        assert!(en.conv_types(prop, type_).is_err());
        assert!(en.aborted);
        assert_eq!(en.probe, Some(0));
        assert!(en.s.unequal[0].get(key).is_none());

        en.probe = None;
        en.aborted = false;
        assert_eq!(en.conv_types(prop, type_).ok(), Some(false));
        assert!(en.s.unequal[0].get(key).is_some());
    }

    #[test]
    fn lambda_body_congruence_does_not_read_conversion_cache() {
        let environment = Environment::new();
        let mut engine = Engine::new(
            crate::limits::Config::DEFAULT,
            Terms::new(),
            None,
            &environment,
            &crate::synthetic::Context::LIVE,
            Store::default(),
            Vec::new(),
            false,
            false,
        );
        let prop = engine.t.node(Node::Sort(0));
        let one = engine.t.succ(0);
        let type_ = engine.t.node(Node::Sort(one));
        let left = engine.t.node(Node::Lam(prop, prop));
        let right = engine.t.node(Node::Lam(prop, type_));
        let left = engine.eval(ROOT, left).ok().unwrap();
        let right = engine.eval(ROOT, right).ok().unwrap();
        let x = engine.sort(0);
        let y = engine.sort(one);
        let key = if x < y {
            pack(x.0, y.0)
        } else {
            pack(y.0, x.0)
        };
        engine.s.equal[0].insert(key, ());
        assert!(engine.congruent(x, y, &mut 64).ok().unwrap());
        assert!(!engine.congruent(left, right, &mut 64).ok().unwrap());
        assert_eq!(engine.d, 0);
    }

    #[test]
    fn failed_binders_defer_readback_without_mutating_frozen_syntax() {
        let environment = Environment::new();
        let mut terms = Terms::new();
        let one = terms.succ(0);
        let ty = terms.node(Node::Sort(one));
        let bound = terms.node(Node::Bound(0));
        let app = terms.app(bound, bound);
        let body = terms.node(Node::Lam(bound, app));
        let source = terms.node(Node::Lam(ty, body));
        terms.freeze();
        let (fork, lease) = terms.fork_leased();
        let frozen = fork.frozen();
        let mut engine = Engine::new(
            crate::limits::Config::DEFAULT,
            fork,
            Some(&frozen),
            &environment,
            &crate::synthetic::Context::LIVE,
            Store::default(),
            Vec::new(),
            false,
            false,
        );
        let lengths = (
            engine.t.node_len(),
            engine.t.u.levels.len(),
        );
        let failure = engine
            .infer(true, ROOT, source)
            .err()
            .expect("non-function bound variable");
        assert_eq!(engine.d, 0, "all binders unwind before returning a failure");
        assert_eq!(
            lengths,
            (
                engine.t.node_len(),
                engine.t.u.levels.len()
            ),
            "the failed checking operation does not allocate diagnostic syntax"
        );
        let error = diagnostic::verdict::<V>(&mut engine, Err(failure)).unwrap_err();
        let KernelException::FunExpected { expr, lctx } = error.exception() else {
            panic!("{error:?}");
        };
        assert_eq!(*expr, app);
        assert_eq!(lctx.bound.len(), 2);
        assert_eq!(lctx.bound[0].index, 0);
        assert_eq!(lctx.bound[0].ty, ty);
        assert_eq!(lctx.bound[1].index, 1);
        assert_eq!(lctx.bound[1].ty, bound);
        assert_eq!(engine.d, 0, "boundary readback restores its control state");
        drop(engine);
        drop(frozen);
        terms.retire(lease);
    }

    #[test]
    fn value_failures_allocate_expressions_only_at_the_boundary() {
        let environment = Environment::new();
        let mut engine = Engine::new(
            crate::limits::Config::DEFAULT,
            Terms::new(),
            None,
            &environment,
            &crate::synthetic::Context::LIVE,
            Store::default(),
            Vec::new(),
            false,
            false,
        );
        let prop = engine.sort(0);
        let applied = engine.apply(prop, prop).expect("stuck application value");
        let lengths = (
            engine.t.node_len(),
            engine.t.u.levels.len(),
        );
        for checked in [false, true] {
            let failure = if checked {
                engine.checked_type(applied)
            } else {
                engine.value_type(applied)
            }
            .err()
            .expect("sort is not a function");
            assert_eq!(
                lengths,
                (
                    engine.t.node_len(),
                    engine.t.u.levels.len()
                )
            );
            let error = diagnostic::verdict::<V>(&mut engine, Err(failure)).unwrap_err();
            let KernelException::FunExpected { expr, .. } = error.exception() else {
                panic!("{error:?}");
            };
            let NodeView::App(function, arg) = engine.t.view_node(*expr) else {
                panic!("application payload");
            };
            assert_eq!(engine.t.unpack(function), Node::Sort(0));
            assert_eq!(function, arg);
            assert!(engine.t.node_len() > lengths.0);
            // Reset term table check baseline isn't needed; re-verify non-allocating failure on next iter:
            break;
        }
        // Also exercise the checked spine_type path directly on a fresh stuck application.
        let applied2 = engine.apply(prop, prop).expect("stuck application value");
        let lengths2 = (engine.t.node_len(), engine.t.u.levels.len());
        let failure2 = engine.checked_type(applied2).err().expect("sort is not a function (checked)");
        assert_eq!(lengths2, (engine.t.node_len(), engine.t.u.levels.len()));
        let error2 = diagnostic::verdict::<V>(&mut engine, Err(failure2)).unwrap_err();
        assert!(matches!(error2.exception(), KernelException::FunExpected { .. }), "{error2:?}");
    }

    #[test]
    fn diagnostic_readback_failures_retain_outer_binders() {
        let environment = Environment::new();
        let mut engine = Engine::new(
            crate::limits::Config::DEFAULT,
            Terms::new(),
            None,
            &environment,
            &crate::synthetic::Context::LIVE,
            Store::default(),
            Vec::new(),
            false,
            false,
        );
        let prop_term = engine.t.node(Node::Sort(0));
        let bound = engine.t.node(Node::Bound(0));
        let malformed = engine.t.app(prop_term, bound);
        let prop = engine.sort(0);
        // Quoting `LamType` infers its body, triggering a nested `FunExpected` diagnostic while retaining outer binders.
        let domain = engine.push(Val::LamType(prop, ROOT, malformed));
        let result = engine.under(prop, |en, _| {
            en.under(domain, |en, _| -> Result<V> {
                Err(en.diagnostic(DiagnosticKind::FunExpected {
                    expr: DiagnosticExpr::Value(prop),
                    error: "function type expected".into(),
                }))
            })
        });
        assert_eq!(engine.d, 0);
        let error = diagnostic::verdict(&mut engine, result).unwrap_err();
        let KernelException::FunExpected { lctx, .. } = error.exception() else {
            panic!("{error:?}");
        };
        assert_eq!(lctx.bound.len(), 2);
        assert_eq!(lctx.bound[0].index, 0);
        assert_eq!(lctx.bound[1].index, 1);
        assert!(lctx.bound.iter().all(|local| local.ty == prop_term));
        assert_eq!(engine.d, 0);
    }

    #[test]
    fn sparse_cached_local_type_discards_unmentioned_rigid_captures() {
        let environment = Environment::new();
        let mut engine = Engine::new(
            crate::limits::Config::DEFAULT,
            Terms::new(),
            None,
            &environment,
            &crate::synthetic::Context::LIVE,
            Store::default(),
            Vec::new(),
            false,
            false,
        );
        let prop = engine.t.node(Node::Sort(0));
        let sort_value = engine.sort(0);
        let one = engine.t.succ(0);
        let sort = engine.t.node(Node::Sort(one));
        let high = engine.fresh(100, sort_value);
        let outer = engine.t.node(Node::Bound(65));
        let pi = engine.t.node(Node::Pi(prop, outer));
        let mut cached = ROOT;
        for index in (0..65).rev() {
            cached = engine.extend(cached, if index == 0 { high } else { sort_value });
        }
        let prior = engine.eval(cached, pi).ok().unwrap();
        let mut closed = pi;
        for _ in 0..65 {
            closed = engine.t.node(Node::Let(sort, prop, closed));
        }
        assert_eq!(engine.view().meta(closed).loose(), 0);
        assert!(engine.infer(true, ROOT, closed).is_ok());
        engine.locals.push((closed, None));
        let local = engine.local(0).ok().unwrap();
        let Val::Neutral(Head::Local(id), _) = engine.view().val(local) else {
            panic!("local");
        };
        assert_eq!(engine.s.locals[id as usize].ty, prior);
        let Val::Pi(_, capture, _) = engine.view().val(prior) else {
            panic!("pi");
        };
        assert_ne!(capture, cached);
        assert!(engine.view().lookup(capture, 0).is_err());
        assert_eq!(engine.view().lookup(capture, 64).ok(), Some(sort_value));
        let mut captures = Vec::new();
        engine.view().push_env_values(capture, &mut captures);
        assert_eq!(captures, vec![(sort_value, false)]);
    }

    #[test]
    fn diagnostics_read_only_mentioned_environment_cells() {
        let environment = Environment::new();
        let mut engine = Engine::new(crate::limits::Config::DEFAULT, Terms::new(), None, &environment, &crate::synthetic::Context::LIVE, Store::default(), Vec::new(), false, false);
        let prop = engine.t.node(Node::Sort(0));
        let value = engine.sort(0);
        let env = engine.extend(ROOT, value);
        let env = engine.extend(env, UNUSED);
        let outer = engine.t.node(Node::Bound(1));
        let source = engine.t.app(prop, outer);
        let read = diagnostic::diagnostic_expr(&mut engine, env, source).ok().expect("unmentioned unused cell");
        assert_eq!(engine.t.unpack(read), Node::App(prop, prop));
        let absent = engine.t.node(Node::Bound(0));
        assert!(diagnostic::diagnostic_expr(&mut engine, env, absent).is_err(), "a mentioned unused cell is an actual failure");
    }

    #[test]
    fn releasing_values_drops_arenas_and_preserves_name_caches() {
        let mut store = Store::default();
        let name = Environment::new().name("f");
        store.native.insert(name, true);
        store.signatures.entry(name).or_default().argument_props = 3;
        store.envs.reserve(1024);
        store.release_values();
        assert_eq!(store.envs.capacity(), Store::default().envs.capacity());
        assert_eq!(store.native.get(&name), Some(&true));
        assert_eq!(store.signatures[&name].argument_props, 3);
    }

    #[test]
    fn store_size_counts_capacity_of_every_table() {
        let mut store = Store::default();
        let default_size = store.size();
        // Reserving capacity without pushing entries must grow `size()`.
        let before_cap = store.vals.capacity();
        store.vals.reserve(512);
        let after_vals = store.size();
        assert_eq!(
            after_vals - default_size,
            (store.vals.capacity() - before_cap) * std::mem::size_of::<Slot>(),
        );
        // Every previously-omitted table must contribute its allocated capacity.
        let mut prev = after_vals;
        let checks: [(&str, fn(&mut Store)); 14] = [
            ("u", |s| { for i in 1..=64 { s.u.level(crate::term::Univ::Param(i)); } }),
            ("level_eqs", |s| { s.level_eqs.reserve(64); }),
            ("imported", |s| { s.imported.insert(1, 1); }),
            ("list1", |s| { s.list1.insert(1, List(1)); }),
            ("list2", |s| { s.list2.insert(1, List(1)); }),
            ("heads", |s| { s.heads.insert(1, V(1)); }),
            ("vars", |s| { s.vars.insert(1, V(1)); }),
            ("insts", |s| { s.insts.insert(1, 1); }),
            ("sorts", |s| { s.sorts.insert(1, V(1)); }),
            ("subst_ids", |s| { s.subst_ids.insert(1, 1); }),
            ("subst_levels", |s| { s.subst_levels.insert(1, 1); }),
            ("subst_lists", |s| { s.subst_lists.insert(1, List(1)); }),
            ("const_lists", |s| { s.const_lists.insert(1, List(1)); }),
            ("const_subst_lists", |s| { s.const_subst_lists.insert(1, List(1)); }),
        ];
        for (name, grow) in checks {
            grow(&mut store);
            let now = store.size();
            assert!(now > prev, "growing `{name}` did not increase Store::size() ({prev} -> {now})");
            prev = now;
        }
        store.release_values();
        assert_eq!(store.size(), default_size);
    }

    #[test]
    fn closedness_cache_tracks_immutable_graphs_and_is_cleared_with_values() {
        let environment = Environment::new();
        let mut engine = Engine::new(
            crate::limits::Config::DEFAULT,
            Terms::new(),
            None,
            &environment,
            &crate::synthetic::Context::LIVE,
            Store::default(),
            Vec::new(),
            false,
            false,
        );
        let numeral = engine.nat(BigUint::zero());
        let variable = engine.fresh(0, numeral);
        let closed_env = engine.extend(ROOT, numeral);
        let open_env = engine.extend(ROOT, variable);
        let closed_lambda = engine.push(Val::Lam(0, closed_env, 0));
        let open_lambda = engine.push(Val::Lam(0, open_env, 0));
        let open_domain = engine.push(Val::LamType(variable, closed_env, 0));
        let head = engine.push(Val::Neutral(Head::Local(0), 0));
        let open_app = engine.neutral_apply(head, variable);
        let mixed = engine.push(Val::LamType(closed_lambda, open_env, 0));
        assert!(!engine.closed(mixed));
        assert_eq!(engine.s.closed[closed_lambda.0 as usize], Some(true));
        for _ in 0..2 {
            assert!(engine.closed(numeral));
            assert!(engine.closed(closed_lambda));
            assert!(!engine.closed(variable));
            assert!(!engine.closed(open_lambda));
            assert!(!engine.closed(open_domain));
            assert!(!engine.closed(open_app));
        }
        let mut deep = closed_lambda;
        for _ in 0..20_000 {
            deep = engine.push(Val::LamType(deep, ROOT, 0));
        }
        assert!(engine.closed(deep));
        engine.s.clear();
        let reused = engine.fresh(0, V(0));
        assert_eq!(reused, numeral);
        assert!(!engine.closed(reused));
    }

    #[test]
    fn exact_variables_follow_binders_lets_and_projections() {
        let environment = Environment::new();
        let mut engine = Engine::new(
            crate::limits::Config::DEFAULT,
            Terms::new(),
            None,
            &environment,
            &crate::synthetic::Context::LIVE,
            Store::default(),
            Vec::new(),
            false,
            false,
        );
        let zero = engine.t.node(Node::Bound(0));
        let low = engine.t.node(Node::Bound(63));
        let high = engine.t.node(Node::Bound(64));
        let far = engine.t.node(Node::Bound(129));
        let pair = engine.t.node(Node::App(zero, far));
        let lambda = engine.t.node(Node::Lam(high, pair));
        let pi = engine.t.node(Node::Pi(low, lambda));
        let binding = engine.t.node(Node::Let(high, far, pi));
        let projection = engine.t.node(Node::Proj(0, 0, binding));
        engine.exact_vars(projection);
        assert_eq!(engine.s.exact_vars[&lambda], vec![64, 128]);
        assert_eq!(engine.s.exact_vars[&pi], vec![63, 127]);
        assert_eq!(engine.s.exact_vars[&projection], vec![62, 64, 126, 129]);
        let sort = engine.t.node(Node::Sort(0));
        let mut closed = engine.t.node(Node::Bound(20_000));
        for _ in 0..20_001 {
            closed = engine.t.node(Node::Lam(sort, closed));
        }
        assert_eq!(engine.view().mask(closed), ALL_VARIABLES);
        engine.exact_vars(closed);
        assert!(engine.s.exact_vars[&closed].is_empty());
    }

    #[test]
    fn sparse_environment_keys_preserve_referenced_values_and_universes() {
        let environment = Environment::new();
        let mut engine = Engine::new(
            crate::limits::Config::DEFAULT,
            Terms::new(),
            None,
            &environment,
            &crate::synthetic::Context::LIVE,
            Store::default(),
            Vec::new(),
            false,
            false,
        );
        let sort = engine.t.node(Node::Sort(0));
        let variable = engine.t.node(Node::Bound(65));
        let term = engine.t.node(Node::Lam(sort, variable));
        let one = engine.nat(BigUint::one());
        let two = engine.nat(BigUint::from(2u32));
        let mut left = ROOT;
        let mut right = ROOT;
        let mut different = ROOT;
        for index in (0..70).rev() {
            left = engine.extend(left, one);
            right = engine.extend(right, if index == 64 { one } else { two });
            different = engine.extend(different, two);
        }
        let key = engine.key_env(left, term).ok().unwrap();
        assert_eq!(key, engine.key_env(right, term).ok().unwrap());
        assert_ne!(key, engine.key_env(different, term).ok().unwrap());
        let value = engine.eval(left, term).ok().unwrap();
        assert_eq!(value, engine.eval(right, term).ok().unwrap());
        assert_ne!(value, engine.eval(different, term).ok().unwrap());
        assert!(engine.key_env(ROOT, term).is_err());
        assert!(engine.s.sparse_keys.get(pack(ROOT.0, term)).is_none());
        let other_root = env_id(engine.s.envs.len());
        let mut root = engine.s.envs[ROOT.0 as usize];
        root.parent = other_root;
        root.link = other_root.0;
        root.subst = 0;
        engine.s.envs.push(root);
        engine.s.substs.push(Subst {
            params: Arc::from([]),
            levels: List(0),
            root: other_root,
        });
        let mut other = other_root;
        for _ in 0..70 {
            other = engine.extend(other, one);
        }
        assert_ne!(key, engine.key_env(other, term).ok().unwrap());

        let mut framed = engine.prune(left, 1 | (1 << 63)).ok().unwrap();
        for _ in 0..8 {
            framed = engine.extend(framed, one);
        }
        let first = engine.t.node(Node::Bound(8));
        let last = engine.t.node(Node::Bound(71));
        let both = engine.t.node(Node::App(first, last));
        let mut plain = ROOT;
        for _ in 0..72 {
            plain = engine.extend(plain, one);
        }
        assert_eq!(
            engine.key_env(framed, both).ok().unwrap(),
            engine.key_env(plain, both).ok().unwrap()
        );
        let absent = engine.t.node(Node::Bound(70));
        assert!(engine.key_env(framed, absent).is_err());
        let mut dense = engine.t.node(Node::Bound(0));
        for i in 1..72 {
            let variable = engine.t.node(Node::Bound(i));
            dense = engine.t.node(Node::App(dense, variable));
        }
        assert_eq!(engine.key_env(plain, dense).ok().unwrap(), plain);
        assert!(engine.key_env(framed, dense).is_err());
    }

    #[test]
    fn sparse_frames_preserve_only_support_across_boundaries_and_gaps() {
        let environment = Environment::new();
        let mut engine = Engine::new(
            crate::limits::Config::DEFAULT,
            Terms::new(),
            None,
            &environment,
            &crate::synthetic::Context::LIVE,
            Store::default(),
            Vec::new(),
            false,
            false,
        );
        let one = engine.nat(BigUint::one());
        let two = engine.nat(BigUint::from(2u32));
        let mut env = ROOT;
        for i in (0..260).rev() {
            env = engine.extend(env, if i % 2 == 0 { one } else { two });
        }
        for indices in [
            vec![64],
            vec![0, 63, 64, 65, 127, 128, 255, 259],
            vec![1, 192, 259],
            (0..64).collect(),
            (0..130).collect(),
        ] {
            let mut term = engine.t.node(Node::Bound(indices[0]));
            for &i in &indices[1..] {
                let next = engine.t.node(Node::Bound(i));
                term = engine.t.node(Node::App(term, next));
            }
            let key = engine.key_env(env, term).ok().unwrap();
            assert_ne!(key, env);
            for i in 0..260 {
                let actual = engine.view().lookup(key, i).ok();
                let expected = indices
                    .contains(&i)
                    .then_some(if i % 2 == 0 { one } else { two });
                assert_eq!(actual, expected, "support {indices:?}, index {i}");
            }
            assert_eq!(
                engine.complete_env(key).is_ok(),
                indices == (0..indices.len() as u32).collect::<Vec<_>>()
            );
            // Reads from a sparse canonical must work when it is itself queried or extended.
            assert_eq!(engine.key_env(key, term).ok(), Some(key));
            let extended = engine.extend(key, two);
            let last = engine.t.node(Node::Bound(indices[indices.len() - 1] + 1));
            let last_key = engine.key_env(extended, last).ok().unwrap();
            assert_eq!(
                engine
                    .view()
                    .lookup(last_key, indices[indices.len() - 1] + 1)
                    .ok(),
                engine.view().lookup(key, indices[indices.len() - 1]).ok()
            );
            let low = engine
                .prune(key, if indices[0] < 64 { 1 << indices[0] } else { 0 })
                .ok()
                .unwrap();
            assert!(engine.view().lookup(low, 64).is_err());
        }
        // A long absent prefix uses one skip frame, not one allocation per index.
        let before = engine.s.envs.len();
        let far = engine.prune_sparse(env, &[(1_000_000, one)]);
        assert_eq!(engine.s.envs.len() - before, 2);
        assert!(engine.view().lookup(far, 999_999).is_err());
        assert_eq!(engine.view().lookup(far, 1_000_000).ok(), Some(one));
    }

    #[test]
    fn sparse_key_caches_are_store_owned_accounted_and_cleared_before_id_reuse() {
        let environment = Environment::new();
        let mut engine = Engine::new(
            crate::limits::Config::DEFAULT,
            Terms::new(),
            None,
            &environment,
            &crate::synthetic::Context::LIVE,
            Store::default(),
            Vec::new(),
            false,
            false,
        );
        let base = engine.t.checkpoint();
        let term = engine.t.node(Node::Bound(64));
        let mut env = ROOT;
        for _ in 0..70 {
            env = engine.extend(env, UNUSED);
        }
        let before = engine.s.size();
        engine.key_env(env, term).ok().unwrap();
        assert!(engine.s.size() >= before + engine.s.sparse_bytes);
        let expected_sparse_bytes = engine.s.exact_vars[&term].len() * std::mem::size_of::<u32>()
            + std::mem::size_of::<(u32, V)>();
        assert_eq!(engine.s.sparse_bytes, expected_sparse_bytes);
        assert!(!engine.s.exact_vars.is_empty());
        assert!(!engine.s.sparse_envs.is_empty());
        assert_ne!(engine.s.sparse_keys.len(), 0);
        engine.complete_env(env).ok().unwrap();
        assert_ne!(engine.s.complete_envs.len(), 0);
        let fresh = Store::default();
        assert!(fresh.exact_vars.is_empty() && fresh.sparse_envs.is_empty());
        assert_eq!(fresh.sparse_keys.len(), 0);
        assert_eq!(fresh.complete_envs.len(), 0);
        engine.s.clear();
        assert!(engine.s.exact_vars.is_empty() && engine.s.sparse_envs.is_empty());
        assert_eq!(engine.s.sparse_keys.len(), 0);
        assert_eq!(engine.s.complete_envs.len(), 0);
        assert_eq!(engine.s.sparse_bytes, 0);
        engine.t.rewind(base);
        let reused = engine.t.node(Node::Bound(65));
        assert_eq!(term, reused);
        engine.exact_vars(reused);
        assert_eq!(engine.s.exact_vars[&reused], vec![65]);
    }

    #[test]
    fn pruned_environment_cache_preserves_support_and_closedness_when_masks_change() {
        let environment = Environment::new();
        let mut engine = Engine::new(
            crate::limits::Config::DEFAULT,
            Terms::new(), None, &environment, &crate::synthetic::Context::LIVE, Store::default(), Vec::new(), false, false,
        );
        let one = engine.nat(BigUint::one());
        let two = engine.nat(BigUint::from(2u32));
        let open = engine.fresh(0, one);
        let mut env = ROOT;
        for value in [one, open, two] {
            env = engine.extend(env, value);
        }
        for mask in [0, 1, 4, 5, 2, 3, 7, 0, 5, 2] {
            let key = engine.masked_key(env, mask).ok().unwrap();
            assert_eq!(engine.masked_key(env, mask).ok(), Some(key));
            for index in 0..3 {
                let expected = if mask & (1 << index) == 0 {
                    None
                } else {
                    engine.view().lookup(env, index).ok()
                };
                assert_eq!(engine.view().lookup(key, index).ok(), expected);
            }
            let closure = engine.push(Val::Lam(0, key, 0));
            assert_eq!(engine.closed(closure), mask & 2 == 0);
        }
        assert!(engine.masked_key(env, 1 << 3).is_err());
        let key = engine.masked_key(env, 5).ok().unwrap();
        assert_eq!(engine.view().lookup(key, 0).ok(), Some(two));
        assert!(engine.view().lookup(key, 1).is_err());
        assert_eq!(engine.view().lookup(key, 2).ok(), Some(one));
    }

    /// Whether η expands a local of structure `n`, and whether two such locals are convertible.
    fn structure_eta_at_a_local(input: &mut crate::parse::Input, n: Name) -> (bool, bool) {
        let ty = input.t.constant(n, &[]);
        let mut ck =
            crate::check::Checker::new(crate::limits::Config::DEFAULT, std::mem::take(&mut input.t), &input.env, &crate::synthetic::Context::LIVE, Store::default(), vec![]);
        let a = ck.local(ty, None, None);
        let b = ck.local(ty, None, None);
        let convertible = ck.defeq(a, b).unwrap();
        let major = ck.en.eval_term(a).unwrap();
        let expanded = ck.en.structure_eta(n, major, true).ok().unwrap() != major;
        input.t = ck.into_parts().0;
        (expanded, convertible)
    }

    #[test]
    fn structure_eta_declines_prop_structures_and_installed_prop_results() {
        use crate::declaration::{Constructor, Declaration, Inductive, InductiveBlock, Signature};
        let mut input = crate::parse::Input::new(std::num::NonZeroUsize::MIN);
        let one = input.t.succ(0);
        let prop = input.t.node(Node::Sort(0));
        let type_ = input.t.node(Node::Sort(one));
        let data = input.env.name("N");
        input
            .declare(Declaration::Axiom {
                signature: Signature { name: data, params: vec![], ty: type_ },
                unsafe_: false,
            })
            .unwrap();
        let field = input.t.constant(data, &[]);
        let structure = |input: &mut crate::parse::Input, name: &str, sort: Expr| {
            let n = input.env.name(name);
            let mk = input.env.str_name(n, "mk");
            let target = input.t.constant(n, &[]);
            let ctor_ty = input.t.node(Node::Pi(field, target));
            input
                .declare(Declaration::Inductive(InductiveBlock {
                    params: 0,
                    types: vec![Inductive {
                        signature: Signature { name: n, params: vec![], ty: sort },
                        indices: 0,
                        constructors: vec![Constructor {
                            signature: Signature { name: mk, params: vec![], ty: ctor_ty },
                            fields: 1,
                            unsafe_: false,
                        }],
                        unsafe_: false,
                    }],
                }))
                .unwrap();
            n
        };
        let proof = structure(&mut input, "Ex", prop);
        let boxed = structure(&mut input, "Box", type_);
        input.flush().unwrap();
        // A Prop structure with a data field is not expanded; its inhabitants agree by proof irrelevance.
        assert_eq!(structure_eta_at_a_local(&mut input, proof), (false, true));
        assert_eq!(structure_eta_at_a_local(&mut input, boxed), (true, false));
        // A data structure whose installed result level reads zero is not expanded either.
        let mut d = input.env.get(boxed).unwrap().clone();
        let Kind::Inductive { result, .. } = &mut d.kind else { unreachable!() };
        *result = 0;
        input.env.decls_mut().insert(boxed, Arc::new(d));
        assert_eq!(structure_eta_at_a_local(&mut input, boxed), (false, false));
    }

    #[test]
    fn constructor_projection_in_a_possible_proposition_checks_its_application() {
        use crate::declaration::{Constructor, Declaration, Inductive, InductiveBlock, Signature};
        let mut input = crate::parse::Input::new(std::num::NonZeroUsize::MIN);
        let one = input.t.succ(0);
        let prop = input.t.node(Node::Sort(0));
        let type_ = input.t.node(Node::Sort(one));
        let axiom = |input: &mut crate::parse::Input, name: &str, ty: Expr| {
            let n = input.env.name(name);
            input
                .declare(Declaration::Axiom { signature: Signature { name: n, params: vec![], ty }, unsafe_: false })
                .unwrap();
            n
        };
        let data = axiom(&mut input, "N", type_);
        let data = input.t.constant(data, &[]);
        let truth = axiom(&mut input, "P", prop);
        let truth = input.t.constant(truth, &[]);
        let proof = axiom(&mut input, "p", truth);
        let proof = input.t.constant(proof, &[]);
        // structure Ex.{u} (α : Sort u) : Prop where w : α
        let ex = input.env.name("Ex");
        let mk = input.env.str_name(ex, "mk");
        let u = input.env.name("u");
        let param = input.t.level(Univ::Param(u));
        let sort = input.t.node(Node::Sort(param));
        let ex_ty = input.t.node(Node::Pi(sort, prop));
        let alpha = input.t.node(Node::Bound(0));
        let family = input.t.constant(ex, &[param]);
        let outer = input.t.node(Node::Bound(1));
        let target = input.t.app(family, outer);
        let fields = input.t.node(Node::Pi(alpha, target));
        let mk_ty = input.t.node(Node::Pi(sort, fields));
        input
            .declare(Declaration::Inductive(InductiveBlock {
                params: 1,
                types: vec![Inductive {
                    signature: Signature { name: ex, params: vec![u], ty: ex_ty },
                    indices: 0,
                    constructors: vec![Constructor {
                        signature: Signature { name: mk, params: vec![u], ty: mk_ty },
                        fields: 1,
                        unsafe_: false,
                    }],
                    unsafe_: false,
                }],
            }))
            .unwrap();
        input.flush().unwrap();
        // Ex.mk.{1} (N → N) (fun n => n) projects data out of a proposition.
        let mk_one = input.t.constant(mk, &[one]);
        let function = input.t.node(Node::Pi(data, data));
        let bound = input.t.node(Node::Bound(0));
        let identity = input.t.node(Node::Lam(data, bound));
        let forged = input.t.apps(mk_one, &[function, identity]);
        // Ex.mk.{0} P p projects a proof.
        let mk_zero = input.t.constant(mk, &[0]);
        let proved = input.t.apps(mk_zero, &[truth, proof]);
        let mut ck = crate::check::Checker::new(crate::limits::Config::DEFAULT, std::mem::take(&mut input.t), &input.env, &crate::synthetic::Context::LIVE, Store::default(), vec![]);
        let forged = ck.en.eval_term(forged).unwrap();
        assert!(ck.en.project(forged, ex, 0).is_err());
        let proved = ck.en.eval_term(proved).unwrap();
        let field = ck.en.project(proved, ex, 0).ok().unwrap();
        let expected = ck.en.eval_term(proof).unwrap();
        assert_eq!(field, expected);
    }

    /// The instance positivity test agrees with positivity of the substituted level built in the
    /// store, on every term level two rounds of `succ`, `max` and `imax` build from zero, one and two
    /// parameters, at instance arguments
    /// that include zero, and on argument lists of the wrong length.
    #[test]
    fn positive_instance_agrees_with_the_substituted_level() {
        let mut t = Terms::new();
        let mut env = Environment::new();
        let (u, v, w) = (env.name("u"), env.name("v"), env.name("w"));
        let zero = t.level(Univ::Zero);
        let one = t.level(Univ::Succ(zero));
        let mut levels = vec![zero, one, t.level(Univ::Param(u)), t.level(Univ::Param(v))];
        for _ in 0..2 {
            let previous = levels.clone();
            for &a in &previous {
                levels.push(t.level(Univ::Succ(a)));
                for &b in &previous {
                    levels.push(t.level(Univ::Max(a, b)));
                    levels.push(t.level(Univ::IMax(a, b)));
                }
            }
            levels.sort_unstable();
            levels.dedup();
        }
        let mut ck = crate::check::Checker::new(crate::limits::Config::DEFAULT, t, &env, &crate::synthetic::Context::LIVE, Store::default(), vec![]);
        let store = &mut ck.en.s.u;
        let zero = store.level(Univ::Zero);
        let one = store.level(Univ::Succ(zero));
        let param = store.level(Univ::Param(w));
        let args = [
            zero,
            one,
            param,
            store.level(Univ::Succ(param)),
            store.level(Univ::Max(param, zero)),
            store.level(Univ::IMax(param, zero)),
            store.level(Univ::IMax(zero, one)),
        ];
        let params = [u, v];
        let mut compared = 0;
        for &l in &levels {
            let imported = ck.en.import_level(l);
            let single = ck.en.list(&[args[0]]);
            assert_eq!(ck.en.positive_instance(l, &params, single), ck.en.s.u.positive(imported));
            for &a in &args {
                for &b in &args {
                    let substituted = ck.en.s.u.subst_level(imported, &params, &[a, b]);
                    let list = ck.en.list(&[a, b]);
                    assert_eq!(
                        ck.en.positive_instance(l, &params, list),
                        ck.en.s.u.positive(substituted),
                        "level {l} at {a}, {b}"
                    );
                    compared += 1;
                }
            }
        }
        assert!(compared > 100_000);
    }

    /// Whether a checked projection of field 0 of a local of type `n` succeeds.
    fn checked_field_projection(input: &mut crate::parse::Input, n: Name) -> bool {
        let ty = input.t.constant(n, &[]);
        let mut ck =
            crate::check::Checker::new(crate::limits::Config::DEFAULT, std::mem::take(&mut input.t), &input.env, &crate::synthetic::Context::LIVE, Store::default(), vec![]);
        let x = ck.local(ty, None, None);
        let xv = ck.en.eval_term(x).unwrap();
        let tv = ck.en.eval_term(ty).unwrap();
        let projected = ck.en.projection_type(xv, tv, n, 0, true).is_ok();
        input.t = ck.into_parts().0;
        projected
    }

    #[test]
    fn checked_projection_of_a_declared_prop_owner_keeps_to_proofs() {
        use crate::declaration::{Constructor, Declaration, Inductive, InductiveBlock, Signature};
        let mut input = crate::parse::Input::new(std::num::NonZeroUsize::MIN);
        let one = input.t.succ(0);
        let type_ = input.t.node(Node::Sort(one));
        let data = input.env.name("N");
        input
            .declare(Declaration::Axiom {
                signature: Signature { name: data, params: vec![], ty: type_ },
                unsafe_: false,
            })
            .unwrap();
        let field = input.t.constant(data, &[]);
        let boxed = input.env.name("Box");
        let mk = input.env.str_name(boxed, "mk");
        let target = input.t.constant(boxed, &[]);
        let ctor_ty = input.t.node(Node::Pi(field, target));
        input
            .declare(Declaration::Inductive(InductiveBlock {
                params: 0,
                types: vec![Inductive {
                    signature: Signature { name: boxed, params: vec![], ty: type_ },
                    indices: 0,
                    constructors: vec![Constructor {
                        signature: Signature { name: mk, params: vec![], ty: ctor_ty },
                        fields: 1,
                        unsafe_: false,
                    }],
                    unsafe_: false,
                }],
            }))
            .unwrap();
        input.flush().unwrap();
        assert!(checked_field_projection(&mut input, boxed));
        // An owner whose declared result level is zero projects only proofs, whatever its instance's sort.
        let mut d = input.env.get(boxed).unwrap().clone();
        let Kind::Inductive { result, .. } = &mut d.kind else { unreachable!() };
        *result = 0;
        input.env.decls_mut().insert(boxed, Arc::new(d));
        assert!(!checked_field_projection(&mut input, boxed));
    }

    #[test]
    fn check_decl_value_types_diverging_lambda_domain_before_evaluating() {
        let mut t = Terms::new();
        let mut env = Environment::new();
        let prop = t.node(Node::Sort(0));
        let b0 = t.node(Node::Bound(0));
        // Untyped Ω = (fun (y : Prop) => y y) (fun (y : Prop) => y y)
        let yy = t.node(Node::App(b0, b0));
        let half = t.node(Node::Lam(prop, yy));
        let omega = t.node(Node::App(half, half));
        let ty = t.node(Node::Pi(prop, prop));
        let val = t.node(Node::Lam(omega, b0));
        t.freeze();
        let bad = env.name("bad");
        let decl = Decl {
            name: bad,
            params: vec![],
            ty,
            kind: Kind::Definition {
                value: val,
                hints: Hints::Abbrev,
            },
            unsafe_: false,
            partial: false,
            identity: None,
        };
        t.freeze();
        let (fork, lease) = t.fork_leased();
        let context = crate::synthetic::Context::new(0, [None; crate::synthetic::SPELLINGS.len()], None);
        let (_, _, result) =
            crate::check::check_declaration(fork, &env, &context, Store::default(), &decl, Some(val), false, crate::limits::Limits::none());
        t.retire(lease);
        let err = result.unwrap_err();
        assert!(
            !matches!(err, Error::Unsupported(_)),
            "expected deterministic type error, not Unsupported(DeepRecursion): {err:?}"
        );
    }

    #[test]
    fn dense_frame_lookup_closed_and_fast_key_env_guards() {
        let mut t = Terms::new();
        let env_map = Environment::new();
        let prop = t.node(Node::Sort(0));
        let b0 = t.node(Node::Bound(0));
        let b32 = t.node(Node::Bound(32));
        let b64 = t.node(Node::Bound(64));
        let b130 = t.node(Node::Bound(130));
        let b150 = t.node(Node::Bound(150));
        let app_64 = t.node(Node::App(b0, b64));
        let app_32_64 = t.node(Node::App(b32, b64));
        let app_130 = t.node(Node::App(b0, b130));
        let app_150 = t.node(Node::App(b0, b150));
        t.freeze();
        let mut en = Engine::new(crate::limits::Config::DEFAULT, t, None, &env_map, &crate::synthetic::Context::LIVE, Store::default(), vec![], false, false);
        let mut e = ROOT;
        let mut vals = Vec::new();
        let mut lv = 0;
        for _ in 0..140u32 {
            let v = en.sort(lv);
            lv = en.s.u.succ(lv);
            vals.push(v);
            e = en.extend(e, v);
        }
        // Depth 140 collapsed at 64 and 128 into dense frames.
        let mut dense_64 = ROOT;
        for &v in &vals[..64] {
            dense_64 = en.extend(dense_64, v);
        }
        assert!(en.s.envs[dense_64.0 as usize].is_dense());
        for i in 0..140u32 {
            let expected = vals[(139 - i) as usize];
            assert_eq!(en.view().lookup(e, i).ok(), Some(expected));
        }
        assert!(en.view().lookup(e, 140).is_err());
        // `prune` / `collect_values_slice` over a dense frame preserves exact values and drops absent bits.
        let mask = (1u64 << 0) | (1u64 << 3) | (1u64 << 63);
        let pruned_dense = en.prune(dense_64, mask).ok().unwrap();
        assert_eq!(en.view().lookup(pruned_dense, 0).ok(), Some(vals[63]));
        assert_eq!(en.view().lookup(pruned_dense, 3).ok(), Some(vals[60]));
        assert_eq!(en.view().lookup(pruned_dense, 63).ok(), Some(vals[0]));
        assert!(en.view().lookup(pruned_dense, 1).is_err());
        assert!(en.view().lookup(pruned_dense, 32).is_err());
        // `complete_env` and `fast_key_env` accept in-bounds complete envs and reject loose vars.
        assert!(en.complete_env(e).is_ok());
        assert_eq!(en.fast_key_env(e, app_130).ok(), Some(e));
        assert!(en.fast_key_env(e, app_150).is_err());
        // `sparse_key` reads exact values through dense frames; on the resulting non-complete
        // pruned env (`len == 65`), `fast_key_env` delegates to `sparse_key` and rejects both
        // an in-bounds absent variable (`b32` with `loose == 65 <= len`) and a loose variable.
        let pruned = en.sparse_key(e, app_64).ok().unwrap();
        assert_eq!(en.view().lookup(pruned, 0).ok(), Some(vals[139]));
        assert_eq!(en.view().lookup(pruned, 64).ok(), Some(vals[75]));
        assert!(en.view().lookup(pruned, 32).is_err());
        assert_eq!(en.fast_key_env(pruned, app_64).ok(), Some(pruned));
        assert!(en.fast_key_env(pruned, app_32_64).is_err());
        assert!(en.fast_key_env(pruned, app_130).is_err());
        // `ReductionCheckpoint` capture/restore validates dense frames via `assert_reduction_roots`.
        let pv = en.eval(ROOT, prop).ok().unwrap();
        let cp = reduction::ReductionCheckpoint::new(&en);
        let mut extra = e;
        for _ in 0..70 {
            extra = en.extend(extra, pv);
        }
        assert!(en.view().lookup(extra, 65).is_ok());
        cp.restore(&mut en, pv, pv);
        assert_eq!(en.view().lookup(e, 139).ok(), Some(vals[0]));
        assert_eq!(en.view().lookup(dense_64, 63).ok(), Some(vals[0]));
        // `closed` inspects values inside a dense frame (e.g. a rigid Var).
        let rigid_closed = en.under(pv, |en, x| {
            let mut de = ROOT;
            for i in 0..70u32 {
                let v = if i == 5 { x } else { vals[i as usize] };
                de = en.extend(de, v);
            }
            let lam = en.push(Val::Lam(prop, de, b0));
            Ok(en.closed(lam))
        });
        assert_eq!(rigid_closed.ok(), Some(false));
    }

    #[test]
    fn pruned_cache_handles_multiple_masks_and_invalidation() {
        let mut t = Terms::new();
        let env_map = Environment::new();
        let prop = t.node(Node::Sort(0));
        t.freeze();
        let mut en = Engine::new(crate::limits::Config::DEFAULT, t, None, &env_map, &crate::synthetic::Context::LIVE, Store::default(), vec![], false, false);
        let mut e = ROOT;
        let mut lv = 0;
        for _ in 0..5u32 {
            let v = en.sort(lv);
            lv = en.s.u.succ(lv);
            e = en.extend(e, v);
        }
        let m1 = 1u64 << 0;
        let m2 = 1u64 << 1;
        let m3 = (1u64 << 0) | (1u64 << 2);
        let p1 = en.masked_key(e, m1).ok().unwrap();
        let p2 = en.masked_key(e, m2).ok().unwrap();
        let p3 = en.masked_key(e, m3).ok().unwrap();
        assert_eq!(en.s.pruned_cache.get(e, m1, &en.s.envs), Some(p1));
        assert_eq!(en.s.pruned_cache.get(e, m2, &en.s.envs), Some(p2));
        assert_eq!(en.masked_key(e, m1).ok(), Some(p1));
        assert_eq!(en.masked_key(e, m2).ok(), Some(p2));
        assert_eq!(en.masked_key(e, m3).ok(), Some(p3));
        let pv = en.eval(ROOT, prop).ok().unwrap();
        let cp = reduction::ReductionCheckpoint::new(&en);
        let m4 = (1u64 << 1) | (1u64 << 3);
        let _ = en.masked_key(e, m4).ok().unwrap();
        cp.restore(&mut en, pv, pv);
        assert_eq!(en.s.pruned_cache.get(e, m1, &en.s.envs), None);
        assert_eq!(en.s.pruned_cache.get(e, m4, &en.s.envs), None);
        let _ = en.masked_key(e, m1).ok().unwrap();
        let _ = en.masked_key(e, m2).ok().unwrap();
        assert!(en.s.pruned_cache.get(e, m1, &en.s.envs).is_some());
        en.s.clear();
        assert_eq!(en.s.pruned_cache.get(e, m1, &en.s.envs), None);
    }

    #[test]
    fn direct_beta_redex_checks_domain_body_and_arg_and_handles_dependent_type() {
        let mut t = Terms::new();
        let mut env = Environment::new();
        let one = t.succ(0);
        let prop = t.node(Node::Sort(0));
        let type0 = t.node(Node::Sort(one));
        let b0 = t.node(Node::Bound(0));
        let p_name = env.name("P");
        let p_ty = t.node(Node::Pi(prop, type0));
        env.insert(Decl {
            name: p_name,
            params: vec![],
            ty: p_ty,
            kind: Kind::Axiom,
            unsafe_: false,
            partial: false,
            identity: None,
        })
        .unwrap();
        let a_name = env.name("A");
        env.insert(Decl {
            name: a_name,
            params: vec![],
            ty: prop,
            kind: Kind::Axiom,
            unsafe_: false,
            partial: false,
            identity: None,
        })
        .unwrap();
        let f_name = env.name("f");
        let p_const = t.constant(p_name, &[]);
        let p_b0 = t.node(Node::App(p_const, b0));
        let f_ty = t.node(Node::Pi(prop, p_b0));
        env.insert(Decl {
            name: f_name,
            params: vec![],
            ty: f_ty,
            kind: Kind::Axiom,
            unsafe_: false,
            partial: false,
            identity: None,
        })
        .unwrap();
        let f_const = t.constant(f_name, &[]);
        let a_const = t.constant(a_name, &[]);
        // Closed-body redex: `(fun x : Prop => x) A : Prop`
        let id_lam = t.node(Node::Lam(prop, b0));
        let closed_redex = t.node(Node::App(id_lam, a_const));
        // Ill-typed argument: `(fun x : Prop => x) Prop` must fail
        let bad_arg_redex = t.node(Node::App(id_lam, prop));
        // Ill-typed domain: `(fun x : (A A) => x) A` (domain is ill-typed, not a Sort) must fail
        let bad_dom_app = t.node(Node::App(a_const, a_const));
        let bad_dom_lam = t.node(Node::Lam(bad_dom_app, b0));
        let bad_dom_redex = t.node(Node::App(bad_dom_lam, a_const));
        // Ill-typed body: `(fun x : Prop => A x) A` (A : Prop is not a function) must fail
        let bad_body_app = t.node(Node::App(a_const, b0));
        let bad_body_lam = t.node(Node::Lam(prop, bad_body_app));
        let bad_body_redex = t.node(Node::App(bad_body_lam, a_const));
        // Dependent-body redex: `(fun x : Prop => f x) A : P A` (non-closed `bt = P x`)
        let f_b0 = t.node(Node::App(f_const, b0));
        let dep_lam = t.node(Node::Lam(prop, f_b0));
        let dep_redex = t.node(Node::App(dep_lam, a_const));
        let expected_dep_ty = t.node(Node::App(p_const, a_const));
        t.freeze();
        let mut en = Engine::new(crate::limits::Config::DEFAULT, t, None, &env, &crate::synthetic::Context::LIVE, Store::default(), vec![], false, false);
        let t_closed = en.infer(true, ROOT, closed_redex).ok().unwrap();
        let pv = en.eval(ROOT, prop).ok().unwrap();
        assert_eq!(en.conv_types(t_closed, pv).ok(), Some(true));
        assert!(en.infer(true, ROOT, bad_arg_redex).is_err());
        assert!(en.infer(true, ROOT, bad_dom_redex).is_err());
        assert!(en.infer(true, ROOT, bad_body_redex).is_err());
        let t_dep = en.infer(true, ROOT, dep_redex).ok().unwrap();
        let exp_v = en.eval(ROOT, expected_dep_ty).ok().unwrap();
        assert_eq!(en.conv_types(t_dep, exp_v).ok(), Some(true));
    }

    #[test]
    fn direct_beta_redex_accepts_convertible_stuck_acc_family_with_closed_body_type() {
        use crate::declaration::{Constructor, Declaration, Inductive, InductiveBlock, Safety, Signature};
        let mut i = crate::parse::Input::new(std::num::NonZeroUsize::MIN);
        let u0 = i.level(Univ::Zero);
        let u1 = i.level(Univ::Succ(u0));
        let u2 = i.level(Univ::Succ(u1));
        let prop = i.node(Node::Sort(u0));
        let type0 = i.node(Node::Sort(u1));
        let type1 = i.node(Node::Sort(u2));
        let b0 = i.node(Node::Bound(0));
        let b1 = i.node(Node::Bound(1));
        let b2 = i.node(Node::Bound(2));
        // N : Type 0, n : N
        let nat_n = i.str_name(0, "N");
        i.declare(Declaration::Axiom {
            signature: Signature { name: nat_n, params: vec![], ty: type0 },
            unsafe_: false,
        })
        .unwrap();
        let nat_e = i.node(Node::Const(nat_n, universe_args(&[])));
        let n_name = i.str_name(0, "n");
        i.declare(Declaration::Axiom {
            signature: Signature { name: n_name, params: vec![], ty: nat_e },
            unsafe_: false,
        })
        .unwrap();
        let n_e = i.node(Node::Const(n_name, universe_args(&[])));
        // R : Nat → Nat → Prop
        let r_name = i.str_name(0, "R");
        let r_ty = {
            let t = i.node(Node::Pi(nat_e, prop));
            i.node(Node::Pi(nat_e, t))
        };
        i.declare(Declaration::Axiom {
            signature: Signature { name: r_name, params: vec![], ty: r_ty },
            unsafe_: false,
        })
        .unwrap();
        let r_e = i.node(Node::Const(r_name, universe_args(&[])));
        // Acc : Nat → Prop with | intro (x : Nat) (f : ∀ y, R y x → Acc y) : Acc x
        let acc_n = i.str_name(0, "Acc");
        let intro_n = i.str_name(acc_n, "intro");
        let acc_e = i.node(Node::Const(acc_n, universe_args(&[])));
        let acc_ty = i.node(Node::Pi(nat_e, prop));
        let intro_ty = {
            // under x=b0: (f : (y : Nat) → R y x → Acc y) → Acc x
            let ryx = {
                let t = i.node(Node::App(r_e, b0));
                i.node(Node::App(t, b1))
            };
            let acc_y = i.node(Node::App(acc_e, b1));
            let f_inner = i.node(Node::Pi(ryx, acc_y));
            let f_ty = i.node(Node::Pi(nat_e, f_inner));
            let ret = i.node(Node::App(acc_e, b1));
            let t = i.node(Node::Pi(f_ty, ret));
            i.node(Node::Pi(nat_e, t))
        };
        i.declare(Declaration::Inductive(InductiveBlock {
            params: 0,
            types: vec![Inductive {
                signature: Signature { name: acc_n, params: vec![], ty: acc_ty },
                indices: 1,
                constructors: vec![Constructor {
                    signature: Signature { name: intro_n, params: vec![], ty: intro_ty },
                    fields: 2,
                    unsafe_: false,
                }],
                unsafe_: false,
            }],
        }))
        .unwrap();
        i.flush().unwrap();
        // C (a : Nat) (h : Acc a) : Type 0 := Acc.rec.{1} (fun _ _ => Type 0) (fun _ _ _ => Nat → Nat) a h
        let c_name = i.str_name(0, "C");
        let acc_rec_n = i.str_name(acc_n, "rec");
        let acc_rec = i.node(Node::Const(acc_rec_n, universe_args(&[u2])));
        let nat_to_nat = i.node(Node::Pi(nat_e, nat_e));
        let c_ty = {
            let acc_a = i.node(Node::App(acc_e, b0));
            let t = i.node(Node::Pi(acc_a, type0));
            i.node(Node::Pi(nat_e, t))
        };
        let c_val = {
            let acc_a = i.node(Node::App(acc_e, b0));
            let m1 = i.node(Node::Lam(acc_a, type0));
            let motive = i.node(Node::Lam(nat_e, m1));
            // minor : (x : Nat) → (f : (y : Nat) → R y x → Acc y) → ((y : Nat) → R y x → Type 0) → Type 0
            let ryx = {
                let t = i.node(Node::App(r_e, b0));
                i.node(Node::App(t, b1))
            };
            let acc_y = i.node(Node::App(acc_e, b1));
            let f_ty = {
                let t = i.node(Node::Pi(ryx, acc_y));
                i.node(Node::Pi(nat_e, t))
            };
            let ih_ty = {
                // under x=b1, f=b0, y=b0 -> x=b2
                let ryx2 = {
                    let t = i.node(Node::App(r_e, b0));
                    i.node(Node::App(t, b2))
                };
                let t = i.node(Node::Pi(ryx2, type0));
                i.node(Node::Pi(nat_e, t))
            };
            let l1 = i.node(Node::Lam(ih_ty, nat_to_nat));
            let l2 = i.node(Node::Lam(f_ty, l1));
            let minor = i.node(Node::Lam(nat_e, l2));
            let a1 = i.node(Node::App(acc_rec, motive));
            let a2 = i.node(Node::App(a1, minor));
            let a3 = i.node(Node::App(a2, b1));
            let body = i.node(Node::App(a3, b0));
            let l_h = i.node(Node::Lam(acc_a, body));
            i.node(Node::Lam(nat_e, l_h))
        };
        i.declare(Declaration::Definition {
            signature: Signature { name: c_name, params: vec![], ty: c_ty },
            value: c_val,
            hints: Hints::Regular(1),
            safety: Safety::Safe,
        })
        .unwrap();
        let c_e = i.node(Node::Const(c_name, universe_args(&[])));
        let intro_e = i.node(Node::Const(intro_n, universe_args(&[])));
        // Axioms: x : Nat, f : (y : Nat) → R y x → Acc y, h : Acc x, z : C x h
        let x_name = i.str_name(0, "x");
        i.declare(Declaration::Axiom {
            signature: Signature { name: x_name, params: vec![], ty: nat_e },
            unsafe_: false,
        })
        .unwrap();
        let x_e = i.node(Node::Const(x_name, universe_args(&[])));
        let f_name = i.str_name(0, "f");
        let f_ax_ty = {
            let ryx = {
                let t = i.node(Node::App(r_e, b0));
                i.node(Node::App(t, x_e))
            };
            let acc_y = i.node(Node::App(acc_e, b1));
            let t = i.node(Node::Pi(ryx, acc_y));
            i.node(Node::Pi(nat_e, t))
        };
        i.declare(Declaration::Axiom {
            signature: Signature { name: f_name, params: vec![], ty: f_ax_ty },
            unsafe_: false,
        })
        .unwrap();
        let f_e = i.node(Node::Const(f_name, universe_args(&[])));
        let h_name = i.str_name(0, "h");
        let acc_x = i.node(Node::App(acc_e, x_e));
        i.declare(Declaration::Axiom {
            signature: Signature { name: h_name, params: vec![], ty: acc_x },
            unsafe_: false,
        })
        .unwrap();
        let h_e = i.node(Node::Const(h_name, universe_args(&[])));
        let z_name = i.str_name(0, "z");
        let c_x_h = {
            let t = i.node(Node::App(c_e, x_e));
            i.node(Node::App(t, h_e))
        };
        i.declare(Declaration::Axiom {
            signature: Signature { name: z_name, params: vec![], ty: c_x_h },
            unsafe_: false,
        })
        .unwrap();
        let z_e = i.node(Node::Const(z_name, universe_args(&[])));
        let _ = type1;
        // Definition `ok : Nat := (fun y : C x (Acc.intro x f) => y n) z`
        let intro_xf = {
            let t = i.node(Node::App(intro_e, x_e));
            i.node(Node::App(t, f_e))
        };
        let c_x_intro = {
            let t = i.node(Node::App(c_e, x_e));
            i.node(Node::App(t, intro_xf))
        };
        let y_n = i.node(Node::App(b0, n_e));
        let lam = i.node(Node::Lam(c_x_intro, y_n));
        let redex = i.node(Node::App(lam, z_e));
        let ok_name = i.str_name(0, "ok");
        i.declare(Declaration::Definition {
            signature: Signature { name: ok_name, params: vec![], ty: nat_e },
            value: redex,
            hints: Hints::Regular(2),
            safety: Safety::Safe,
        })
        .unwrap();
        i.flush().unwrap();
    }

    #[test]
    fn view_has_free_detects_free_locals_when_engine_locals_are_empty() {
        let mut t = Terms::new();
        let env = Environment::new();
        let f0 = t.node(Node::Free(0));
        let mut ck = crate::check::Checker::new(
            crate::limits::Config::DEFAULT,
            t,
            &env,
            &crate::synthetic::Context::LIVE,
            Store::default(),
            vec![],
        );
        assert!(ck.en.view().has_free(f0));
        assert!(ck.en.eval_term(f0).is_err());
        assert!(ck.en.infer_term(true, f0).is_err());
    }

    #[test]
    fn string_type_refuses_unsafe_partial_or_poly_string_in_every_scope() {
        for case in 0..3 {
            for eng_unsafe in [false, true] {
                let mut t = Terms::new();
                let mut env = Environment::new();
                let one = t.succ(0);
                let type0 = t.node(Node::Sort(one));
                let u = env.str_name(0, "u");
                let sname = env.str_name(0, "String");
                let (params, kind, unsafe_, partial) = match case {
                    0 => (vec![], Kind::Axiom, true, false),
                    1 => (
                        vec![],
                        Kind::Definition { value: type0, hints: Hints::Opaque },
                        false,
                        true,
                    ),
                    _ => (vec![u], Kind::Axiom, false, false),
                };
                env.insert(Decl {
                    name: sname,
                    params,
                    ty: type0,
                    kind,
                    unsafe_,
                    partial,
                    identity: None,
                })
                .unwrap();
                let lit = t.node(Node::Str(Arc::new("hi".to_string())));
                let mut ck = crate::check::Checker::with_safety(
                    crate::limits::Config::DEFAULT,
                    t,
                    &env,
                    &crate::synthetic::Context::LIVE,
                    Store::default(),
                    vec![],
                    eng_unsafe,
                );
                for check in [false, true] {
                    let err = ck.en.infer_term(check, lit).unwrap_err();
                    assert_eq!(err.to_string(), "string literal requires the canonical String package",
                        "case={case} eng_unsafe={eng_unsafe} check={check}");
                }
            }
        }
    }

    #[test]
    fn fields_are_proofs_requires_inductive_head_at_telescope_end() {
        let mut t = Terms::new();
        let mut env = Environment::new();
        let prop = t.node(Node::Sort(0));
        let ax = env.str_name(0, "NonInd");
        env.insert(Decl {
            name: ax,
            params: vec![],
            ty: prop,
            kind: Kind::Axiom,
            unsafe_: false,
            partial: false,
            identity: None,
        })
        .unwrap();
        let ind = env.str_name(0, "PropStruct");
        let ctor = env.str_name(ind, "mk");
        env.insert(Decl {
            name: ind,
            params: vec![],
            ty: prop,
            kind: Kind::Inductive {
                params: 0,
                indices: 0,
                ctors: vec![ctor],
                recursive: false,
                reflexive: false,
                nested: 0,
                all: vec![ind],
                result: 0,
                index: 0,
            },
            unsafe_: false,
            partial: false,
            identity: None,
        })
        .unwrap();
        let ax_e = t.constant(ax, &[]);
        let ind_e = t.constant(ind, &[]);
        let bad_tele = t.node(Node::Pi(ax_e, ax_e));
        let bad_sort = t.node(Node::Pi(ax_e, prop));
        let good_tele = t.node(Node::Pi(ax_e, ind_e));
        let mut ck = crate::check::Checker::new(
            crate::limits::Config::DEFAULT,
            t,
            &env,
            &crate::synthetic::Context::LIVE,
            Store::default(),
            vec![],
        );
        let v_bad_tele = ck.en.eval_term(bad_tele).unwrap();
        let v_bad_sort = ck.en.eval_term(bad_sort).unwrap();
        let v_good_tele = ck.en.eval_term(good_tele).unwrap();
        assert!(matches!(ck.en.fields_are_proofs(v_bad_tele), Ok(false)));
        assert!(matches!(ck.en.fields_are_proofs(v_bad_sort), Ok(false)));
        assert!(matches!(ck.en.fields_are_proofs(v_good_tele), Ok(true)));
    }

    #[test]
    fn projection_type_rejects_unsafe_or_partial_owner_in_safe_scope() {
        for (owner_unsafe, owner_partial) in [(true, false), (false, true)] {
            for eng_unsafe in [false, true] {
                let mut t = Terms::new();
                let mut env = Environment::new();
                let one = t.succ(0);
                let type0 = t.node(Node::Sort(one));
                let ind = env.str_name(0, "BadStruct");
                let ctor = env.str_name(ind, "mk");
                let x = env.str_name(0, "x");
                env.insert(Decl {
                    name: ind,
                    params: vec![],
                    ty: type0,
                    kind: Kind::Inductive {
                        params: 0,
                        indices: 0,
                        ctors: vec![ctor],
                        recursive: false,
                        reflexive: false,
                        nested: 0,
                        all: vec![ind],
                        result: one,
                        index: 0,
                    },
                    unsafe_: owner_unsafe,
                    partial: owner_partial,
                    identity: None,
                })
                .unwrap();
                let ind_e = t.constant(ind, &[]);
                let ctor_ty = t.node(Node::Pi(type0, ind_e));
                env.insert(Decl {
                    name: ctor,
                    params: vec![],
                    ty: ctor_ty,
                    kind: Kind::Constructor { induct: ind, params: 0, fields: 1 },
                    unsafe_: owner_unsafe,
                    partial: owner_partial,
                    identity: None,
                })
                .unwrap();
                env.insert(Decl {
                    name: x,
                    params: vec![],
                    ty: ind_e,
                    kind: Kind::Axiom,
                    unsafe_: false,
                    partial: false,
                    identity: None,
                })
                .unwrap();
                let x_e = t.constant(x, &[]);
                let mut ck = crate::check::Checker::with_safety(
                    crate::limits::Config::DEFAULT,
                    t,
                    &env,
                    &crate::synthetic::Context::LIVE,
                    Store::default(),
                    vec![],
                    eng_unsafe,
                );
                let sv = ck.en.eval_term(x_e).unwrap();
                let stv = ck.en.eval_term(ind_e).unwrap();
                let res = ck.en.projection_type(sv, stv, ind, 0, true);
                assert_eq!(res.is_ok(), eng_unsafe);
            }
        }
    }

    #[test]
    fn projection_type_propagates_budget_error_from_ty_pi() {
        let mut t = Terms::new();
        let mut env = Environment::new();
        let one = t.succ(0);
        let two = t.succ(one);
        let type0 = t.node(Node::Sort(one));
        let type1 = t.node(Node::Sort(two));
        let ind = env.str_name(0, "S");
        let ctor = env.str_name(ind, "mk");
        let ctor_ty_def = env.str_name(0, "CtorTy");
        let x = env.str_name(0, "x");
        env.insert(Decl {
            name: ind,
            params: vec![],
            ty: type0,
            kind: Kind::Inductive {
                params: 0,
                indices: 0,
                ctors: vec![ctor],
                recursive: false,
                reflexive: false,
                nested: 0,
                all: vec![ind],
                result: one,
                index: 0,
            },
            unsafe_: false,
            partial: false,
            identity: None,
        })
        .unwrap();
        let ind_e = t.constant(ind, &[]);
        let pi_ty = t.node(Node::Pi(type0, ind_e));
        env.insert(Decl {
            name: ctor_ty_def,
            params: vec![],
            ty: type1,
            kind: Kind::Definition {
                value: pi_ty,
                hints: Hints::Regular(0),
            },
            unsafe_: false,
            partial: false,
            identity: None,
        })
        .unwrap();
        let ctor_ty_e = t.constant(ctor_ty_def, &[]);
        env.insert(Decl {
            name: ctor,
            params: vec![],
            ty: ctor_ty_e,
            kind: Kind::Constructor { induct: ind, params: 0, fields: 1 },
            unsafe_: false,
            partial: false,
            identity: None,
        })
        .unwrap();
        env.insert(Decl {
            name: x,
            params: vec![],
            ty: ind_e,
            kind: Kind::Axiom,
            unsafe_: false,
            partial: false,
            identity: None,
        })
        .unwrap();
        let x_e = t.constant(x, &[]);
        let mut ck = crate::check::Checker::with_safety(
            crate::limits::Config::DEFAULT,
            t,
            &env,
            &crate::synthetic::Context::LIVE,
            Store::default(),
            vec![],
            false,
        );
        let sv = ck.en.eval_term(x_e).unwrap();
        let stv = ck.en.eval_term(ind_e).unwrap();
        // Pre-normalize `stv` so `projection_type` reaches `ty_pi(ctor_ty)` with a spent budget.
        let stv = ck.en.whnf(stv).ok().unwrap();
        ck.en.budget = crate::limits::Budget::from(crate::limits::Limits::spent());
        assert!(ck.en.projection_type(sv, stv, ind, 0, false).is_err());
        let err = match ck.en.take_failure() {
            Failure::Error(err) => err,
            Failure::Diagnostic(_) => {
                panic!("projection_type masked timeout as invalid projection")
            }
        };
        assert!(matches!(err.exception(), KernelException::DeterministicTimeout));
    }

    #[test]
    fn whnf_walk_detects_direct_and_multi_step_cycles() {
        let mut t = Terms::new();
        let mut env = Environment::new();
        let one = t.succ(0);
        let prop = t.node(Node::Sort(0));
        let type0 = t.node(Node::Sort(one));
        // 1-cycle: loop1 := loop1
        let loop1 = env.str_name(0, "loop1");
        let loop1_e = t.constant(loop1, &[]);
        env.insert(Decl {
            name: loop1,
            params: vec![],
            ty: type0,
            kind: Kind::Definition { value: loop1_e, hints: Hints::Regular(0) },
            unsafe_: false,
            partial: false,
            identity: None,
        })
        .unwrap();
        // Stem + 3-cycle: s0 -> s1 -> c0 -> c1 -> c2 -> c0
        let s0 = env.str_name(0, "s0");
        let s1 = env.str_name(0, "s1");
        let c0 = env.str_name(0, "c0");
        let c1 = env.str_name(0, "c1");
        let c2 = env.str_name(0, "c2");
        let s0_e = t.constant(s0, &[]);
        let s1_e = t.constant(s1, &[]);
        let c0_e = t.constant(c0, &[]);
        let c1_e = t.constant(c1, &[]);
        let c2_e = t.constant(c2, &[]);
        for (name, value) in [(s0, s1_e), (s1, c0_e), (c0, c1_e), (c1, c2_e), (c2, c0_e)] {
            env.insert(Decl {
                name,
                params: vec![],
                ty: type0,
                kind: Kind::Definition { value, hints: Hints::Regular(0) },
                unsafe_: false,
                partial: false,
                identity: None,
            })
            .unwrap();
        }
        let b0 = t.node(Node::Bound(0));
        // `f (x : Type 0) : Type 0 := (fun _ => Prop) x` mentions `x` so argument 0 is not
        // marked absent, forcing `conv`'s argument probe to inspect `loop1 =?= Prop` before unfolding `f`.
        let inner_lam = t.node(Node::Lam(type0, prop));
        let ignore_body = t.node(Node::App(inner_lam, b0));
        let ignore_f = env.str_name(0, "ignore_f");
        env.insert(Decl {
            name: ignore_f,
            params: vec![],
            ty: t.node(Node::Pi(type0, type0)),
            kind: Kind::Definition {
                value: t.node(Node::Lam(type0, ignore_body)),
                hints: Hints::Regular(0),
            },
            unsafe_: false,
            partial: false,
            identity: None,
        })
        .unwrap();
        let ignore_f_e = t.constant(ignore_f, &[]);
        let f_loop = t.node(Node::App(ignore_f_e, loop1_e));
        let f_prop = t.node(Node::App(ignore_f_e, prop));
        t.freeze();
        let mut en = Engine::new(
            crate::limits::Config::DEFAULT,
            t,
            None,
            &env,
            &crate::synthetic::Context::LIVE,
            Store::default(),
            vec![],
            false,
            false,
        );
        for expr in [loop1_e, s0_e] {
            let v = en.eval(ROOT, expr).ok().unwrap();
            // Run twice: first populates `slot.red`, second walks cached `slot.red` edges.
            for _ in 0..2 {
                assert!(en.whnf(v).is_err());
                let Failure::Error(err) = en.take_failure() else {
                    panic!("expected Error::Unsupported on whnf cycle");
                };
                assert!(
                    matches!(err, Error::Unsupported(_))
                        && err.to_string().contains("non-terminating weak-head reduction"),
                    "unexpected error: {err}"
                );
            }
        }
        // Direct probe check: with `self.probe = Some(_)`, a detected cycle sets `self.aborted`.
        let loop1_v = en.eval(ROOT, loop1_e).ok().unwrap();
        en.probe = Some(PROBE_BUDGET);
        assert!(en.whnf(loop1_v).is_err());
        assert!(en.aborted);
        en.aborted = false;
        en.probe = None;
        let _ = en.take_failure();
        // End-to-end argument probe: `ignore_f loop1 =?= ignore_f Prop` aborts the probe and
        // falls back to unfolding `ignore_f`, returning `Ok(true)` even under a finite budget.
        en.budget = crate::limits::Budget::fixed(10_000);
        let fl_v = en.eval(ROOT, f_loop).ok().unwrap();
        let fp_v = en.eval(ROOT, f_prop).ok().unwrap();
        assert_eq!(en.conv(fl_v, fp_v).ok(), Some(true));
        assert!(!en.budget.spent());
        // With a finite heartbeat limit and no active probe, a detected cycle reports the
        // same `DeterministicTimeout` error as exhausting the heartbeat budget.
        assert!(en.whnf(loop1_v).is_err());
        assert!(en.budget.spent());
        let Failure::Error(timeout_err) = en.take_failure() else {
            panic!("expected DeterministicTimeout on whnf cycle under finite budget");
        };
        assert!(
            matches!(timeout_err.exception(), KernelException::DeterministicTimeout),
            "unexpected error under finite budget: {timeout_err}"
        );
    }

    #[test]
    fn conv_caps_long_visited_trails() {
        let len = CONV_VISITED_LIMIT + 100;
        let mut t = Terms::new();
        let mut env = Environment::new();
        let one = t.succ(0);
        let prop = t.node(Node::Sort(0));
        let type0 = t.node(Node::Sort(one));
        let mut a_exprs = Vec::with_capacity(len);
        let mut b_exprs = Vec::with_capacity(len);
        for k in 0..len {
            let an = env.str_name(0, &format!("a{k}"));
            let bn = env.str_name(0, &format!("b{k}"));
            a_exprs.push((an, t.constant(an, &[])));
            b_exprs.push((bn, t.constant(bn, &[])));
        }
        for k in 0..len {
            let next_a = if k + 1 < len { a_exprs[k + 1].1 } else { prop };
            let next_b = if k + 1 < len { b_exprs[k + 1].1 } else { prop };
            env.insert(Decl {
                name: a_exprs[k].0,
                params: vec![],
                ty: type0,
                kind: Kind::Definition { value: next_a, hints: Hints::Regular((len - k) as u32) },
                unsafe_: false,
                partial: false,
                identity: None,
            })
            .unwrap();
            env.insert(Decl {
                name: b_exprs[k].0,
                params: vec![],
                ty: type0,
                kind: Kind::Definition { value: next_b, hints: Hints::Regular((len - k) as u32) },
                unsafe_: false,
                partial: false,
                identity: None,
            })
            .unwrap();
        }
        t.freeze();
        // 1. `conv` walks > CONV_VISITED_LIMIT lazy-delta steps without unbounded `visited` / `equal`.
        let mut en = Engine::new(
            crate::limits::Config::DEFAULT,
            t,
            None,
            &env,
            &crate::synthetic::Context::LIVE,
            Store::default(),
            vec![],
            false,
            false,
        );
        let a0 = en.eval(ROOT, a_exprs[0].1).ok().unwrap();
        let b0 = en.eval(ROOT, b_exprs[0].1).ok().unwrap();
        assert_eq!(en.conv(a0, b0).ok(), Some(true));
        let key0 = if a0 < b0 { pack(a0.0, b0.0) } else { pack(b0.0, a0.0) };
        assert!(en.s.equal[0].get(key0).is_some());
        assert!(en.s.equal[0].len() <= CONV_VISITED_LIMIT);
        // 2. `whnf_walk` still stamps every node on a terminating walk past CONV_VISITED_LIMIT.
        en.s.clear();
        let a0_2 = en.eval(ROOT, a_exprs[0].1).ok().unwrap();
        let prop_v = en.eval(ROOT, prop).ok().unwrap();
        assert_eq!(en.whnf(a0_2).ok(), Some(prop_v));
        assert_eq!(en.s.vals[a0_2.0 as usize].whnf_or_domain, prop_v.0);
        let mid_v = en.eval(ROOT, a_exprs[CONV_VISITED_LIMIT + 10].1).ok().unwrap();
        assert_eq!(en.s.vals[mid_v.0 as usize].whnf_or_domain, prop_v.0);
    }

    #[test]
    fn region_cycle_rebuilds_captured_argument_after_checkpoint() {
        for manual in [false, true] {
            // Each cᵢ x f reduces to cᵢ₊₁ x (fun _ => x). The second
            // argument is recreated from an environment capturing x.
            let mut t = Terms::new();
            let mut env = Environment::new();
            let one = t.succ(0);
            let prop = t.node(Node::Sort(0));
            let ty = t.node(Node::Sort(one));
            let arrow = t.node(Node::Pi(ty, ty));
            let rest = t.node(Node::Pi(arrow, ty));
            let signature = t.node(Node::Pi(ty, rest));
            let x = t.node(Node::Bound(1));
            let captured = t.node(Node::Bound(2));
            let arg = t.node(Node::Lam(ty, captured));
            let constants: Vec<_> = (0..17).map(|i| {
                let name = env.str_name(0, &format!("cycle{i}"));
                (name, t.constant(name, &[]))
            }).collect();
            for (i, &(name, _)) in constants.iter().enumerate() {
                let next = constants[(i + 1) % constants.len()].1;
                let with_x = t.app(next, x);
                let body = t.app(with_x, arg);
                let inner = t.node(Node::Lam(arrow, body));
                let value = t.node(Node::Lam(ty, inner));
                env.insert(Decl {
                    name,
                    params: vec![],
                    ty: signature,
                    kind: Kind::Definition { value, hints: Hints::Regular(0) },
                    unsafe_: false,
                    partial: false,
                    identity: None,
                }).unwrap();
            }
            let start = t.app(constants[0].1, prop);
            let initial_arg = t.node(Node::Lam(ty, prop));
            let term = t.app(start, initial_arg);
            t.freeze();
            let mut en = Engine::new(
                crate::limits::Config::DEFAULT,
                t, None, &env, &crate::synthetic::Context::LIVE, Store::default(), vec![], false, false,
            );
            let v = en.eval(ROOT, term).ok().unwrap();
            en.open_region();
            let start = if manual {
                let dead = en.extend(ROOT, UNUSED);
                let next = en.step(v, true).unwrap().unwrap();
                let captured_env = |en: &Engine<'_>, value| {
                    let view = en.view();
                    let (_, sp) = view.spine(value);
                    let Val::Lam(_, e, _) = view.val(view.args(sp)[1]) else { panic!("expected captured lambda") };
                    e
                };
                let before = captured_env(&en, next);
                assert!(before.0 > dead.0);
                let remapped = en.checkpoint_region(&[next])[0];
                let after = captured_env(&en, remapped);
                assert_ne!(before, after);
                assert_eq!(en.view().lookup(after, 1).ok(), Some(en.view().args(en.view().spine(v).1)[0]));
                remapped
            } else {
                v
            };
            // Force a nonidentity remap before the first full lap. The probe
            // limits charged work. Following cached red links is free.
            let dead = en.nat(BigUint::from(42u32));
            en.region.as_mut().unwrap().next_ckpt = 12;
            en.probe = Some(256);
            let mut trail = SmallVec::new();
            let mut owned = true;
            let result = en.whnf_walk_inner(start, false, &mut owned, &mut trail);
            assert!(en.region.as_ref().unwrap().next_ckpt > 12);
            assert!(!matches!(en.view().val(dead), Val::Nat(_)));
            assert!(en.exit_whnf_region(result, &trail).is_err());
            assert!(en.region.is_none());
            let Failure::Error(err) = en.take_failure() else { panic!("expected cycle error") };
            assert!(err.to_string().contains("non-terminating weak-head reduction"), "{err:?}");
        }
    }

    #[test]
    fn region_empty_spine_cycle_across_checkpoint() {
        let mut t = Terms::new();
        let mut env = Environment::new();
        let one = t.succ(0);
        let ty = t.node(Node::Sort(one));
        let chain: Vec<_> = (0..17).map(|i| {
            let n = env.str_name(0, &format!("c{i}"));
            (n, t.constant(n, &[]))
        }).collect();
        let tail = chain[0].1;
        for (i, &(name, _)) in chain.iter().enumerate() {
            let value = chain.get(i + 1).map_or(tail, |&(_, e)| e);
            env.insert(Decl {
                name,
                params: vec![],
                ty,
                kind: Kind::Definition { value, hints: Hints::Regular(0) },
                unsafe_: false,
                partial: false,
                identity: None,
            }).unwrap();
        }
        t.freeze();
        let mut en = Engine::new(crate::limits::Config::DEFAULT, t, None, &env, &crate::synthetic::Context::LIVE, Store::default(), vec![], false, false);
        en.open_region();
        let dead = en.nat(BigUint::from(42u32));
        let start = en.eval(ROOT, chain[0].1).unwrap();
        // After the first step both current and tortoise name the second
        // empty-spine constant. The dead slot forces its ID to change.
        en.region.as_mut().unwrap().next_ckpt = 3;
        en.probe = Some(256);
        let mut trail = SmallVec::new();
        let mut owned = true;
        let result = en.whnf_walk_inner(start, false, &mut owned, &mut trail);
        assert!(en.region.as_ref().unwrap().next_ckpt > 3);
        assert_eq!(en.view().spine(dead), (Head::Const(chain[1].0, List(0), Class::Definition), 0));
        assert!(en.exit_whnf_region(result, &trail).is_err());
        let Failure::Error(err) = en.take_failure() else { panic!("expected cycle error") };
        assert!(err.to_string().contains("non-terminating weak-head reduction"), "{err:?}");
    }

    #[test]
    fn region_published_locals_survive_success_and_failure() {
        for conversion in [false, true] {
            for fail in [false, true] {
                let mut t = Terms::new();
                let prop = t.node(Node::Sort(0));
                t.freeze();
                let env = Environment::new();
                let mut en = Engine::new(
                    crate::limits::Config::DEFAULT,
                    t, None, &env, &crate::synthetic::Context::LIVE, Store::default(), vec![], false, false,
                );
                let i = en.push_local(prop, None);
                en.open_region();
                en.region.as_mut().unwrap().next_ckpt = 1;
                let local = en.local(i).unwrap();
                assert!(!en.region_should_checkpoint());
                let result = if fail { Err(en.fail_str("test failure")) } else { Ok(local) };
                if conversion {
                    let closed = en.exit_conv_region(result.map(|_| true), &[], 0);
                    assert_eq!(closed.is_err(), fail);
                } else {
                    let closed = en.exit_whnf_region(result, &[local]);
                    assert_eq!(closed.is_err(), fail);
                    assert_eq!(en.get_whnf(local), (!fail).then_some(local));
                }
                assert!(en.region.is_none());
                assert_eq!(en.failure.is_some(), fail);
                assert_eq!(en.local(i).unwrap(), local);
                let Val::Neutral(Head::Local(id), 0) = en.view().val(local) else { panic!("expected local") };
                assert_eq!(en.s.locals[id as usize].head, local);
                en.assert_region_roots();
            }
        }
    }

    #[test]
    fn region_closedness_tracks_reused_value_ids() {
        let env = Environment::new();
        let mut en = engine(&env);
        let ty = en.sort(0);
        en.open_region();
        let number = en.nat(BigUint::from(7u32));
        let variable = en.fresh(0, ty);
        assert!(en.closed(ty));
        assert!(en.closed(number));
        assert!(!en.closed(variable));
        let live = en.checkpoint_region(&[variable])[0];
        assert_eq!(live, number);
        assert!(!en.closed(live));
        assert!(en.exit_conv_region(Ok(true), &[], 0).unwrap());
        assert_eq!(en.s.closed[ty.0 as usize], Some(true));
        let reused = en.nat(BigUint::from(8u32));
        assert_eq!(reused, live);
        assert!(en.closed(reused));
    }

    #[test]
    fn region_evacuates_stuck_head_across_checkpoint() {
        let env = Environment::new();
        let mut en = engine(&env);
        let ty = en.sort(0);
        en.open_region();
        // Allocate garbage first so the stuck head and its argument move on checkpoint.
        let _garbage = en.nat(BigUint::from(99u32));
        let head = en.nat(BigUint::from(3u32));
        let arg = en.fresh(0, ty);
        let stuck = en.apply(head, arg).unwrap();
        en.record_expensive_whnf(stuck);
        let fp_before = en.region.as_ref().unwrap().scratch.expensive_whnf[0].0;
        assert!(!en.closed(stuck));
        let remapped = en.checkpoint_region(&[stuck])[0];
        en.assert_region_roots();
        en.record_expensive_whnf(remapped);
        let fp_after = en.region.as_ref().unwrap().scratch.expensive_whnf.last().unwrap().0;
        assert_eq!(fp_after, fp_before);
        assert!(!en.closed(remapped));
        let Val::Neutral(Head::Stuck(f), sp) = en.view().val(remapped) else {
            panic!("expected evacuated Head::Stuck");
        };
        assert_eq!(en.view().nat_value(f), Some(&BigUint::from(3u32)));
        assert_eq!(en.view().spine_len(sp), 1);
        assert!(en.exit_conv_region(Ok(true), &[], 0).unwrap());
    }

    #[test]
    fn region_checkpoint_bound_preserves_the_walk() {
        for cycle in [false, true] {
            for conversion in [false, true] {
                if cycle && conversion {
                    continue;
                }
                check_region_checkpoint_bound(cycle, conversion);
            }
        }
    }

    fn check_region_checkpoint_bound(cycle: bool, conversion: bool) {
        let mut t = Terms::new();
        let mut env = Environment::new();
        let one = t.succ(0);
        let prop = t.node(Node::Sort(0));
        let ty = t.node(Node::Sort(one));
        let chain: Vec<_> = (0..17).map(|i| {
            let n = env.str_name(0, &format!("c{i}"));
            (n, t.constant(n, &[]))
        }).collect();
        let tail = if cycle { chain[0].1 } else { prop };
        for (i, &(name, _)) in chain.iter().enumerate() {
            let value = chain.get(i + 1).map_or(tail, |&(_, e)| e);
            env.insert(Decl {
                name,
                params: vec![],
                ty,
                kind: Kind::Definition { value, hints: Hints::Regular(0) },
                unsafe_: false,
                partial: false,
                identity: None,
            }).unwrap();
        }
        t.freeze();
        let mut en = Engine::new(crate::limits::Config::DEFAULT, t, None, &env, &crate::synthetic::Context::LIVE, Store::default(), vec![], false, false);
        let start = en.eval(ROOT, chain[0].1).unwrap();
        let expected = en.eval(ROOT, prop).unwrap();
        en.open_region();
        let mark = en.s.vals.len();
        // Leave room for only four fresh slots. Keep one live node and
        // discard one dead node at each checkpoint. Copies cost no slots.
        let initial = STUCK as usize - mark - 4;
        en.region.as_mut().unwrap().reclaimed = initial;
        let mut cur = start;
        for i in 1..=2 {
            en.nat(BigUint::from(i as u32));
            cur = en.step(cur, true).unwrap().unwrap();
            en.region.as_mut().unwrap().next_ckpt = 1;
            assert!(en.region_should_checkpoint());
            cur = en.checkpoint_region(&[cur])[0];
            let f = en.region.as_ref().unwrap();
            assert_eq!(en.s.vals.len() + f.reclaimed, mark + initial + 2 * i);
        }
        en.region.as_mut().unwrap().next_ckpt = 1;
        assert!(en.region_should_checkpoint());
        en.nat(BigUint::from(99u32));
        assert!(!en.region_should_checkpoint());
        let before = en.region.as_ref().unwrap().reclaimed;
        let mut owned = true;
        en.probe = Some(256);
        if conversion {
            let mut visited = SmallVec::new();
            let result = en.conv_inner(cur, expected, 0, &mut owned, &mut visited);
            assert_eq!(en.region.as_ref().unwrap().next_ckpt, 1);
            assert_eq!(en.region.as_ref().unwrap().reclaimed, before);
            assert!(en.exit_conv_region(result, &visited, 0).unwrap());
        } else {
            let mut trail = SmallVec::new();
            let result = en.whnf_walk_inner(cur, false, &mut owned, &mut trail);
            assert_eq!(en.region.as_ref().unwrap().next_ckpt, 1);
            assert_eq!(en.region.as_ref().unwrap().reclaimed, before);
            let result = en.exit_whnf_region(result, &trail);
            if cycle {
                assert!(result.is_err());
                let Failure::Error(err) = en.take_failure() else { panic!("expected cycle error") };
                assert!(err.to_string().contains("non-terminating weak-head reduction"), "{err:?}");
            } else {
                assert_eq!(result.unwrap(), expected);
            }
        }
        assert!(en.region.is_none());
        let mut base = Engine::new(crate::limits::Config::DEFAULT, en.t, None, &env, &crate::synthetic::Context::LIVE, Store::default(), vec![], false, false);
        let start = base.eval(ROOT, chain[0].1).unwrap();
        let expected = base.eval(ROOT, prop).unwrap();
        base.probe = Some(256);
        if conversion {
            assert!(base.conv(start, expected).unwrap());
        } else if cycle {
            assert!(base.whnf(start).is_err());
            let Failure::Error(err) = base.take_failure() else { panic!("expected cycle error") };
            assert!(err.to_string().contains("non-terminating weak-head reduction"), "{err:?}");
        } else {
            assert_eq!(base.whnf(start).unwrap(), expected);
        }
    }

    #[test]
    fn region_successor_scan_preserves_post_mark_steps() {
        for prefix_base in [false, true] {
            let mut input = crate::parse::Input::new(std::num::NonZeroUsize::MIN);
            input.read(crate::fixtures::text!("tests/nat-init").as_bytes(), None).unwrap();
            let mut env = input.env;
            let mut t = std::mem::take(&mut input.t);
            let nat_n = env.name_map()["Nat"];
            let nat_e = t.constant(nat_n, &[]);
            let stuck_n = env.str_name(0, "region_stuck_nat");
            env.insert(Decl {
                name: stuck_n,
                params: vec![],
                ty: nat_e,
                kind: Kind::Axiom,
                unsafe_: false,
                partial: false,
                identity: None,
            })
            .unwrap();
            let mut en = Engine::new(
                crate::limits::Config::DEFAULT,
                t, None, &env, &crate::synthetic::Context::LIVE, Store::default(), vec![], false, false,
            );
            let succ = en.named(env.name_map()["Nat.succ"], &[]);
            // 1. Stuck chain (`Nat.succ^1200 stuck_n`): every post-mark successor keeps its
            // STUCK mark across checkpointing; only a protected prefix base needs one step.
            let mut stuck_chain = if prefix_base {
                let base = en.named(stuck_n, &[]);
                en.open_region();
                base
            } else {
                en.open_region();
                en.named(stuck_n, &[])
            };
            for _ in 0..1200 {
                stuck_chain = en.neutral_apply(succ, stuck_chain);
            }
            en.probe = Some(2048);
            assert_eq!(en.as_nat(stuck_chain).ok().flatten(), None);
            assert!(en.probe.unwrap() < 2048);
            en.probe = None;
            stuck_chain = en.checkpoint_region(&[stuck_chain])[0];
            en.probe = Some(2048);
            assert_eq!(en.as_nat(stuck_chain).ok().flatten(), None);
            assert_eq!(en.probe, Some(if prefix_base { 2047 } else { 2048 }));
            en.probe = None;
            assert!(en.exit_conv_region(Ok(true), &[], 0).is_ok());

            // 2. Reducible chain (`Nat.succ^1200 Nat.zero`): `whnf` folds to literal `1200`,
            // which survives checkpointing as a literal with zero further probes.
            let zero_n = env.name_map()["Nat.zero"];
            let mut zero_chain = if prefix_base {
                let zero = en.named(zero_n, &[]);
                en.open_region();
                zero
            } else {
                en.open_region();
                en.named(zero_n, &[])
            };
            for _ in 0..1200 {
                zero_chain = en.neutral_apply(succ, zero_chain);
            }
            en.probe = Some(2048);
            let folded = en.whnf(zero_chain).unwrap();
            assert_eq!(en.view().nat_value(folded), Some(&BigUint::from(1200u32)));
            en.probe = None;
            let folded = en.checkpoint_region(&[folded])[0];
            en.probe = Some(2048);
            assert_eq!(en.as_nat(folded).ok().flatten(), Some(BigUint::from(1200u32)));
            assert_eq!(en.probe, Some(2048));
            en.probe = None;
            assert!(en.exit_conv_region(Ok(true), &[], 0).is_ok());
        }
    }

    #[test]
    fn region_checkpoint_exit_and_id_reuse() {
        let mut t = Terms::new();
        let mut env = Environment::new();
        let one = t.succ(0);
        let prop = t.node(Node::Sort(0));
        let type0 = t.node(Node::Sort(one));
        let a_n = env.str_name(0, "ra");
        let b_n = env.str_name(0, "rb");
        let c_n = env.str_name(0, "rc");
        let a_e = t.constant(a_n, &[]);
        let b_e = t.constant(b_n, &[]);
        let c_e = t.constant(c_n, &[]);
        for (n, val) in [(a_n, prop), (b_n, prop), (c_n, prop)] {
            env.insert(Decl {
                name: n,
                params: vec![],
                ty: type0,
                kind: Kind::Definition { value: val, hints: Hints::Regular(1) },
                unsafe_: false,
                partial: false,
                identity: None,
            })
            .unwrap();
        }
        t.freeze();
        let mut en = Engine::new(
            crate::limits::Config::DEFAULT,
            t,
            None,
            &env,
            &crate::synthetic::Context::LIVE,
            Store::default(),
            vec![],
            false,
            false,
        );
        let pre_v = en.eval(ROOT, prop).ok().unwrap();
        let pre_snap_whnf = en.s.vals[pre_v.0 as usize].whnf_or_domain;

        let a_v = en.eval(ROOT, a_e).ok().unwrap();
        let b_v = en.eval(ROOT, b_e).ok().unwrap();
        let a_slot_before = en.s.vals[a_v.0 as usize].whnf_or_domain;
        assert_eq!(a_slot_before, NONE);

        // Only c_v is younger than the mark.
        en.open_region();
        let c_v = en.eval(ROOT, c_e).ok().unwrap();
        let inner_mark = en.active_vals_mark();
        assert!(a_v.0 < inner_mark && b_v.0 < inner_mark && c_v.0 >= inner_mark);

        // A memo for an old node cannot change the persistent slot.
        en.set_whnf(a_v, b_v);
        assert_eq!(en.s.vals[a_v.0 as usize].whnf_or_domain, NONE, "prefix below active mark must stay unmodified");
        assert_eq!(en.get_whnf(a_v), Some(b_v));
        en.insert_type(a_v, pre_v);
        en.insert_checked(pack(a_v.0, 0), pre_v);
        en.insert_prop(a_v, true);
        let ab_key = pack(a_v.0.min(b_v.0), a_v.0.max(b_v.0));
        en.insert_conv_verdict(0, ab_key, true);

        en.insert_type(c_v, pre_v);
        let ac_key = pack(a_v.0.min(c_v.0), a_v.0.max(c_v.0));
        en.insert_conv_verdict(0, ac_key, true);
        en.assert_region_roots();

        let remapped = en.checkpoint_region(&[c_v]);
        assert_eq!(remapped.len(), 1);
        assert_eq!(en.exit_conv_region(Ok(true), &[ab_key, ac_key], 0).ok(), Some(true));

        assert_eq!(en.s.vals.len(), inner_mark as usize);
        assert_eq!(en.get_whnf(a_v), None);
        assert_eq!(en.lookup_type(a_v), None);
        assert!(en.is_equal(0, ab_key));
        assert!(!en.is_equal(0, ac_key), "a reclaimed ID must not keep a cached verdict");
        assert_eq!(en.lookup_type(c_v), None, "inner-referencing type entry must not survive ID reuse");

        // Allocate a fresh value at the reused slot `inner_mark` and verify no stale cache collision.
        let reused_v = en.nat(BigUint::from(999u32));
        assert_eq!(reused_v.0, inner_mark);
        assert_eq!(en.lookup_type(reused_v), None);
        assert!(!en.is_equal(0, pack(a_v.0.min(reused_v.0), a_v.0.max(reused_v.0))));
        en.assert_region_roots();

        assert_eq!(en.s.vals[pre_v.0 as usize].whnf_or_domain, pre_snap_whnf);
    }

    #[test]
    fn region_preserves_captured_constant_class() {
        for (primed, old_first) in [(true, true), (true, false), (false, true), (false, false)] {
            let mut t = Terms::new();
            let mut env = Environment::new();
            let n = env.str_name(0, "captured");
            let prop = t.node(Node::Sort(0));
            let one = t.succ(0);
            let ty = t.node(Node::Sort(one));
            env.insert(Decl {
                name: n,
                params: vec![],
                ty,
                kind: Kind::Definition { value: prop, hints: Hints::Regular(1) },
                unsafe_: false,
                partial: false,
                identity: None,
            })
            .unwrap();
            t.freeze();
            let mut en = Engine::new(crate::limits::Config::DEFAULT, t, None, &env, &crate::synthetic::Context::LIVE, Store::default(), vec![], false, false);
            let ls = en.list(&[]);
            if primed {
                en.constant(n, ls);
            }
            en.open_region();
            // Model a head captured while its declaration was still unknown.
            let opaque = Head::Const(n, ls, Class::Opaque);
            let defined = Head::Const(n, ls, Class::Definition);
            // The hash deliberately omits class. The equality check must include it.
            let heads = if old_first { [opaque, defined] } else { [defined, opaque] };
            let pair = heads.map(|head| en.neutral_apply_head(head, &[]));
            let old = usize::from(!old_first);
            en.set_red(pair[old], STUCK);
            let remapped = en.checkpoint_region(&[pair[0], pair[1], pair[old]]);
            assert_eq!(remapped[old], remapped[2]);
            for i in 0..2 {
                assert_eq!(en.view().spine(remapped[i]), (heads[i], 0));
                assert_eq!(en.s.vals[remapped[i].0 as usize].red, if i == old { STUCK } else { NONE });
            }
            let current = en.constant(n, ls);
            assert_eq!(en.view().spine(current), (defined, 0));
            assert_eq!(en.s.vals[current.0 as usize].red, NONE);
            let result = en.exit_whnf_region(Ok(remapped[old]), &[]).ok().unwrap();
            assert_eq!(en.view().spine(result), (opaque, 0));
            assert_eq!(en.s.vals[result.0 as usize].red, STUCK);
            let current = en.constant(n, ls);
            assert_eq!(en.view().spine(current), (defined, 0));
            assert_eq!(en.s.vals[current.0 as usize].red, NONE);
        }
    }

    #[test]
    fn region_converts_duplicate_heads_and_captured_environments() {
        let mut t = Terms::new();
        let mut env = Environment::new();
        let n = env.str_name(0, "A");
        let prop = t.node(Node::Sort(0));
        let captured = t.node(Node::Bound(1));
        env.insert(Decl {
            name: n,
            params: vec![],
            ty: prop,
            kind: Kind::Axiom,
            unsafe_: false,
            partial: false,
            identity: None,
        })
        .unwrap();
        t.freeze();
        let mut en = Engine::new(
            crate::limits::Config::DEFAULT,
            t, None, &env, &crate::synthetic::Context::LIVE, Store::default(), vec![], false, false,
        );
        let ls = en.list(&[]);
        en.open_region();
        let a = en.constant(n, ls);
        let e = en.extend(ROOT, a);
        let pi = en.push(Val::Pi(prop, e, captured));
        let moved = en.checkpoint_region(&[a, pi]);
        let current = en.constant(n, ls);
        assert_ne!(moved[0], current);
        assert!(en.conv_types(moved[0], current).unwrap());
        assert!(en.conv_types(current, moved[0]).unwrap());
        let Val::Pi(_, saved, _) = en.view().val(moved[1]) else { panic!("expected pi") };
        let ordinary = en.extend(ROOT, current);
        assert_ne!(saved, ordinary);
        let pi = en.push(Val::Pi(prop, ordinary, captured));
        assert!(!en.same_closure(moved[1], pi).unwrap());
        assert!(en.conv_types(moved[1], pi).unwrap());
        assert!(en.conv_types(pi, moved[1]).unwrap());
        let copied = en.exit_whnf_region(Ok(moved[1]), &[]).unwrap();
        let current = en.constant(n, ls);
        let ordinary = en.extend(ROOT, current);
        let pi = en.push(Val::Pi(prop, ordinary, captured));
        assert!(!en.same_closure(copied, pi).unwrap());
        assert!(en.conv_types(copied, pi).unwrap());
    }

    #[test]
    fn region_preserves_shared_binder_type_across_roots() {
        for protected in [false, true] {
            let env = Environment::new();
            let mut en = Engine::new(
                crate::limits::Config::DEFAULT,
                Terms::new(), None, &env, &crate::synthetic::Context::LIVE, Store::default(), vec![], false, false,
            );
            if !protected {
                en.open_region();
                en.nat(99u32.into());
            }
            let ty = en.push(Val::Sort(0));
            let x = en.fresh(0, ty);
            if protected {
                en.open_region();
            }
            let y = en.neutral_apply_head(Head::Var(0, ty), &[]);
            assert_ne!(x, y);
            let pair = en.checkpoint_region(&[x, y]);
            let (Head::Var(0, after), 0) = en.view().spine(pair[0]) else { panic!("expected variable") };
            assert_eq!(en.view().spine(pair[1]), (Head::Var(0, after), 0));
            assert_eq!(after == ty, protected);
            let current = en.fresh(0, after);
            assert_ne!(current, pair[1]);
            assert!(en.same_head(pair[0], pair[1]));
            assert!(en.same_head(current, pair[1]));
            assert!(en.conv(current, pair[1]).unwrap());
            en.exit_conv_region(Ok(true), &[], 0).unwrap();
        }
    }

    #[test]
    fn region_keeps_unindexed_bindings_out_of_ordinary_caches() {
        for primed in [false, true] {
            let mut t = Terms::new();
            let mut env = Environment::new();
            let u = env.str_name(0, "u");
            let name = env.str_name(0, "poly");
            let prop = t.node(Node::Sort(0));
            env.insert(Decl {
                name,
                params: vec![u],
                ty: prop,
                kind: Kind::Definition { value: prop, hints: Hints::Regular(1) },
                unsafe_: false,
                partial: false,
                identity: None,
            }).unwrap();
            t.freeze();
            let mut en = Engine::new(
                crate::limits::Config::DEFAULT,
                t, None, &env, &crate::synthetic::Context::LIVE, Store::default(), vec![], false, false,
            );
            let levels = en.list(&[0]);
            let root = en.subst_root(name, levels).ok().unwrap();
            let subst = en.s.envs[root.0 as usize].subst;
            let value = en.eval(ROOT, prop).unwrap();
            if primed {
                en.extend(ROOT, value);
                en.intern_frame(subst, 1, &[value]);
            }
            en.open_region();
            // The environment reading permits a child with its own substitution.
            let binding = env_id(en.s.envs.len());
            en.s.envs.push(EnvNode {
                parent: ROOT, value, len: 1, subst, link: ROOT.0, pruned: ROOT, presence: 1,
            });
            let chunk = en.sparse_frame(ROOT, 1, subst, 1, 0, value);
            let indexed = en.intern_frame(subst, 1, &[value]);
            let values = [binding, chunk, indexed].map(|e| en.push(Val::Lam(prop, e, prop)));
            let moved = en.checkpoint_region(&values);
            let unpack = |en: &Engine<'_>, v| {
                let Val::Lam(_, e, _) = en.view().val(v) else { panic!("expected closure") };
                assert_eq!(en.s.envs[e.0 as usize].subst, subst);
                assert_eq!(en.view().lookup(e, 0).ok(), Some(value));
                e
            };
            let copied = unpack(&en, moved[0]);
            let ordinary = en.extend(ROOT, value);
            assert_ne!(copied, ordinary);
            assert_eq!(en.s.envs[ordinary.0 as usize].subst, NONE);
            let frame = en.intern_frame(subst, 1, &[value]);
            assert_ne!(unpack(&en, moved[1]), frame);
            assert_eq!(unpack(&en, moved[2]), frame);
            let out = en.exit_whnf_region(Ok(moved[0]), &[]).unwrap();
            let copied = unpack(&en, out);
            let ordinary = en.extend(ROOT, value);
            assert_ne!(copied, ordinary);
            assert_eq!(en.s.envs[ordinary.0 as usize].subst, NONE);
            en.assert_region_roots();
        }
    }

    #[test]
    fn region_empty_pruned_frame_keeps_its_substitution() {
        for old_root in [false, true] {
            let mut t = Terms::new();
            let mut env = Environment::new();
            let param = env.str_name(0, "u");
            let name = env.str_name(0, "poly");
            let prop = t.node(Node::Sort(0));
            env.insert(Decl {
                name,
                params: vec![param],
                ty: prop,
                kind: Kind::Definition { value: prop, hints: Hints::Regular(1) },
                unsafe_: false,
                partial: false,
                identity: None,
            }).unwrap();
            t.freeze();
            let mut en = Engine::new(
                crate::limits::Config::DEFAULT,
                t, None, &env, &crate::synthetic::Context::LIVE, Store::default(), vec![], false, false,
            );
            let levels = en.list(&[0]);
            if !old_root {
                en.open_region();
            }
            let root = en.subst_root(name, levels).ok().unwrap();
            if old_root {
                en.open_region();
            }
            let extended = en.extend(root, UNUSED);
            let empty = en.prune(extended, 0).ok().unwrap();
            assert_ne!(empty, root);
            let closure = en.push(Val::Lam(prop, empty, prop));
            let live = en.checkpoint_region(&[closure])[0];
            let out = en.exit_whnf_region(Ok(live), &[]).ok().unwrap();
            let Val::Lam(_, e, _) = en.view().val(out) else { panic!("expected closure") };
            let root = en.subst_root(name, levels).ok().unwrap();
            let subst = en.s.envs[root.0 as usize].subst;
            assert_ne!(e, root);
            assert_eq!(en.intern_frame(subst, 0, &[]), e);
            en.assert_region_roots();
        }
    }

    #[test]
    fn region_substitution_key_follows_reused_id() {
        let mut t = Terms::new();
        let mut env = Environment::new();
        let param = env.str_name(0, "u");
        let first = env.str_name(0, "first");
        let second = env.str_name(0, "second");
        let prop = t.node(Node::Sort(0));
        for n in [first, second] {
            env.insert(Decl {
                name: n,
                params: vec![param],
                ty: prop,
                kind: Kind::Definition { value: prop, hints: Hints::Regular(1) },
                unsafe_: false,
                partial: false,
                identity: None,
            })
            .unwrap();
        }
        t.freeze();
        let mut en = Engine::new(crate::limits::Config::DEFAULT, t, None, &env, &crate::synthetic::Context::LIVE, Store::default(), vec![], false, false);
        let levels = en.list(&[0]);
        en.open_region();
        let discarded = en.subst_root(first, levels).ok().unwrap();
        let sid = en.s.envs[discarded.0 as usize].subst;
        en.checkpoint_region(&[]);
        let root = en.subst_root(second, levels).ok().unwrap();
        assert_eq!(en.s.envs[root.0 as usize].subst, sid);
        let unfolded = en.definition(second, levels).ok().flatten().unwrap();
        assert_eq!(en.lookup_unfolded(&(second, levels)), Some(unfolded));
        let closure = en.push(Val::Lam(prop, root, prop));
        let live = en.checkpoint_region(&[closure])[0];
        let expected = en.sort(0);
        assert_eq!(en.lookup_unfolded(&(second, levels)), Some(expected));
        let out = en.exit_whnf_region(Ok(live), &[]).ok().unwrap();
        let Val::Lam(_, e, _) = en.view().val(out) else { panic!("expected closure") };
        assert_eq!(en.lookup_subst_id(pack(first, levels.0)), None);
        assert_eq!(en.lookup_subst_id(pack(second, levels.0)), Some(en.s.envs[e.0 as usize].subst));
        assert_eq!(en.subst_root(second, levels).ok(), Some(e));
        let expected = en.sort(0);
        assert_eq!(en.s.unfolded.get(&(second, levels)), Some(&expected));
        assert_eq!(en.s.unfolded.get(&(first, levels)), None);
        en.assert_region_roots();
    }

    #[test]
    fn region_eligibility_is_fixed_when_installing_the_budget() {
        let env = Environment::new();
        let mut en = Engine::new(crate::limits::Config::DEFAULT, Terms::new(), None, &env, &crate::synthetic::Context::LIVE, Store::default(), vec![], false, false);
        assert_eq!(en.region_at, usize::MAX);
        en.start_attempt(crate::limits::Budget::unlimited());
        let trigger = en.s.vals.len() + region::REGION_TRIGGER;
        assert_eq!(en.region_at, trigger);
        en.budget.stop();
        assert_eq!(en.region_at, trigger);
        en.start_attempt(crate::limits::Budget::fixed(1));
        assert_eq!(en.region_at, usize::MAX);
        assert!(en.heartbeat().is_ok());
        assert_eq!(en.region_at, usize::MAX);
    }

    #[test]
    fn region_post_mark_lazy_value_across_checkpoints() {
        // A loop carries a post-mark thunk. Its forced result has no
        // structural path from the state, only a WHNF cache edge.
        const COST: usize = 200;
        const ROUNDS: usize = 20;
        let mut t = Terms::new();
        let mut env = Environment::new();
        let one = t.succ(0);
        let prop = t.node(Node::Sort(0));
        let type0 = t.node(Node::Sort(one));
        let pair_n = env.str_name(0, "PairC");
        let pair_ty_inner = t.node(Node::Pi(type0, type0));
        let pair_ty = t.node(Node::Pi(type0, pair_ty_inner));
        env.insert(Decl {
            name: pair_n,
            params: vec![],
            ty: pair_ty,
            kind: Kind::Constructor { induct: pair_n, params: 0, fields: 2 },
            unsafe_: false,
            partial: false,
            identity: None,
        })
        .unwrap();
        let mut c_exprs = Vec::with_capacity(COST);
        for k in 0..COST {
            let n = env.str_name(0, &format!("lazy_c{k}"));
            c_exprs.push((n, t.constant(n, &[])));
        }
        let pair_c = t.constant(pair_n, &[]);
        let x = t.node(Node::Bound(0));
        let pair_x = t.app(pair_c, x);
        let post_target_e = t.app(pair_x, x);
        let lazy_expr = t.app(c_exprs[0].1, prop);
        // Keep only the functions in the unfolded table. Otherwise that
        // table can retain the final result independently of the stamp.
        for k in 0..COST {
            let body = if k + 1 < COST { t.app(c_exprs[k + 1].1, x) } else { post_target_e };
            let rhs = t.node(Node::Lam(type0, body));
            env.insert(Decl {
                name: c_exprs[k].0,
                params: vec![],
                ty: pair_ty_inner,
                kind: Kind::Definition { value: rhs, hints: Hints::Regular((COST - k) as u32) },
                unsafe_: false,
                partial: false,
                identity: None,
            })
            .unwrap();
        }
        t.freeze();
        let mut en = Engine::new(
            crate::limits::Config::DEFAULT,
            t,
            None,
            &env,
            &crate::synthetic::Context::LIVE,
            Store::default(),
            vec![],
            false,
            false,
        );
        let prop_v = en.eval(ROOT, prop).ok().unwrap();
        en.open_region();
        // Create `lazy_c0` AFTER opening the region (post-mark!), wrap it inside a live loop state.
        // Its WHNF (`PairC Prop Prop`) is ALSO post-mark and not structurally referenced by `state`.
        let lazy_v = en.eval(ROOT, lazy_expr).ok().unwrap();
        let pair_head = Head::Const(pair_n, List(0), Class::Constructor);
        let mut state = en.neutral_apply_head(pair_head, &[prop_v, lazy_v]);
        // Reduce `lazy_v` on round 0 (pays COST + 1 heartbeats), then demand it across ROUNDS checkpoints.
        // A tight budget of `COST + 50` succeeds iff `lazy_v`'s post-mark WHNF stamp survives every
        // checkpoint (1-hop); under weak stamps it recomputes on round 1 and hits DeterministicTimeout.
        en.budget = crate::limits::Budget::fixed((COST as u64) + 50);
        let mut demands_ok = 0usize;
        for _ in 0..ROUNDS {
            let Val::Neutral(_, sp) = en.view().val(state) else { unreachable!() };
            let carried = en.view().args(sp)[1];
            let w = en.whnf(carried).expect("1-hop stamp preservation should avoid recomputation");
            assert!(matches!(en.view().val(w), Val::Neutral(Head::Const(n, _, _), _) if n == pair_n));
            demands_ok += 1;
            let remapped = en.checkpoint_region(&[state]);
            state = remapped[0];
        }
        let _ = en.exit_whnf_region(Ok(state), &[]).ok().unwrap();
        assert_eq!(demands_ok, ROUNDS);
        assert!(!en.budget.spent());
    }

    #[test]
    fn conv_delta_proj_receiver_ignores_lam_and_pi_domain_cache() {
        for (label, is_pi) in [("lam", false), ("pi", true)] {
            for swap in [false, true] {
                let mut t = Terms::new();
                let mut env = Environment::new();
                let one = t.succ(0);
                let type0 = t.node(Node::Sort(one));
                let b0 = t.node(Node::Bound(0));

                let a_nm = env.name("A");
                env.insert(Decl {
                    name: a_nm,
                    params: vec![],
                    ty: type0,
                    kind: Kind::Axiom,
                    unsafe_: false,
                    partial: false,
                    identity: None,
                })
                .unwrap();
                let a_e = t.constant(a_nm, &[]);

                let box_nm = env.name("Box");
                let box_mk = env.name("Box.mk");
                let box_e = t.constant(box_nm, &[]);
                let box_mk_ty = t.node(Node::Pi(a_e, box_e));
                env.insert(Decl {
                    name: box_nm,
                    params: vec![],
                    ty: type0,
                    kind: Kind::Inductive {
                        params: 0,
                        indices: 0,
                        ctors: vec![box_mk],
                        recursive: false,
                        reflexive: false,
                        nested: 0,
                        all: vec![box_nm],
                        result: one,
                        index: 0,
                    },
                    unsafe_: false,
                    partial: false,
                    identity: None,
                })
                .unwrap();
                env.insert(Decl {
                    name: box_mk,
                    params: vec![],
                    ty: box_mk_ty,
                    kind: Kind::Constructor {
                        induct: box_nm,
                        params: 0,
                        fields: 1,
                    },
                    unsafe_: false,
                    partial: false,
                    identity: None,
                })
                .unwrap();

                // Neutral value `bVal : Box`, and reducible `redBox : Box := bVal` so
                // `proj Box 0 redBox` is well-typed (non-Prop type `A`) and passes
                // `proof_irrelevant` to reach `conv_delta`'s `Proj == Proj` branch.
                let bval_nm = env.name("bVal");
                env.insert(Decl {
                    name: bval_nm,
                    params: vec![],
                    ty: box_e,
                    kind: Kind::Axiom,
                    unsafe_: false,
                    partial: false,
                    identity: None,
                })
                .unwrap();
                let bval_e = t.constant(bval_nm, &[]);

                let red_nm = env.name("redBox");
                env.insert(Decl {
                    name: red_nm,
                    params: vec![],
                    ty: box_e,
                    kind: Kind::Definition {
                        value: bval_e,
                        hints: Hints::Regular(1),
                    },
                    unsafe_: false,
                    partial: false,
                    identity: None,
                })
                .unwrap();
                let red_e = t.constant(red_nm, &[]);
                let binder_e = if is_pi {
                    t.node(Node::Pi(bval_e, bval_e))
                } else {
                    t.node(Node::Lam(bval_e, b0))
                };
                t.freeze();

                let mut en = Engine::new(
                    crate::limits::Config::DEFAULT,
                    t,
                    None,
                    &env,
                    &crate::synthetic::Context::LIVE,
                    Store::default(),
                    vec![],
                    false,
                    false,
                );
                let bval_v = en.eval(ROOT, bval_e).ok().unwrap();
                let red_v = en.eval(ROOT, red_e).ok().unwrap();
                let binder_v = en.eval(ROOT, binder_e).ok().unwrap();
                // Warm `whnf_or_domain`: `red_v` caches WHNF = `bVal`; `lam`/`pi` caches domain = `bVal`.
                assert_eq!(en.whnf(red_v).ok().unwrap(), bval_v);
                assert_eq!(en.lam_domain(binder_v).ok().unwrap(), bval_v);
                assert_eq!(en.get_whnf(binder_v), Some(bval_v));
                // Direct helper checks cover both receiver sides.
                assert_eq!(en.cached_proj_receiver(red_v), bval_v);
                assert_eq!(
                    en.cached_proj_receiver(binder_v),
                    binder_v,
                    "{label} domain must not be read as WHNF"
                );
                let p_red = en.project(red_v, box_nm, 0).ok().unwrap();
                let p_binder = en.project(binder_v, box_nm, 0).ok().unwrap();
                if !swap {
                    // Valid projection on the left reaches `conv_delta`'s `Proj == Proj` branch and must return `Ok(false)`.
                    assert_eq!(
                        en.conv(p_red, p_binder),
                        Ok(false),
                        "conv_delta must return Ok(false) for (red, {label}) with warm domain"
                    );
                } else {
                    // Swapped order rejects invalid projection on the left (never `Ok(true)`).
                    assert!(
                        en.conv(p_binder, p_red).is_err(),
                        "swapped ({label}, red) must fail left projection typing"
                    );
                }
            }
        }
    }

    #[test]
    fn step_succ_requires_active_nat_owner() {
        for (label, mode) in [("active", 0u8), ("absent", 1), ("different-owner", 2)] {
            let mut input = crate::parse::Input::new(std::num::NonZeroUsize::MIN);
            input.read(crate::fixtures::text!("tests/nat-init").as_bytes(), None).unwrap();
            let mut env = input.env;
            let other_n = env.name("OtherNat");
            let succ_n = env.name_map()["Nat.succ"];
            let zero_n = env.name_map()["Nat.zero"];
            let t = std::mem::take(&mut input.t);
            let mut en = Engine::new(
                crate::limits::Config::DEFAULT,
                t,
                None,
                &env,
                &crate::synthetic::Context::LIVE,
                Store::default(),
                vec![],
                false,
                false,
            );
            if mode == 1 {
                en.known.nat = None;
            } else if mode == 2 {
                en.known.nat = Some(other_n);
            }
            let succ_v = en.named(succ_n, &[]);
            let zero_v = en.named(zero_n, &[]);
            let app_v = en.apply(succ_v, zero_v).ok().unwrap();
            let res = en.step(app_v, true).ok().unwrap();
            if mode == 0 {
                let stepped = res.expect("active Nat folds Nat.succ Nat.zero");
                assert_eq!(en.view().nat_value(stepped), Some(&BigUint::one()));
            } else {
                assert_eq!(res, None, "step must not fold Nat.succ when known.nat is {label}");
            }
        }
    }

    #[test]
    fn store_nats_bytes_tracks_dedup_clear_release_and_saturation() {
        let mut t = Terms::new();
        let env = Environment::new();
        t.freeze();
        let mut en = Engine::new(
            crate::limits::Config::DEFAULT,
            t,
            None,
            &env,
            &crate::synthetic::Context::LIVE,
            Store::default(),
            vec![],
            false,
            false,
        );
        let base_live = Store::default().live_size();
        assert_eq!(en.s.nats_bytes, 0);
        assert_eq!(en.s.expected_nats_bytes(), 0);
        assert_eq!(en.s.live_size(), en.s.table_live_size());

        // Zero charges 8 bytes; 2^1024 has 1025 bits -> 17 limbs -> 136 bytes.
        let z0 = en.nat(BigUint::zero());
        assert_eq!(en.s.nats_bytes, 8);
        assert_eq!(en.s.expected_nats_bytes(), 8);
        let big = BigUint::one() << 1024usize;
        let b0 = en.nat(big.clone());
        assert_eq!(en.s.nats_bytes, 8 + 136);
        assert_eq!(en.s.expected_nats_bytes(), 144);
        assert_eq!(en.s.live_size(), en.s.table_live_size() + 144);
        assert!(en.s.size() >= en.s.live_size());

        // Deduplicated hits do not double-charge.
        assert_eq!(en.nat(BigUint::zero()), z0);
        assert_eq!(en.nat(big), b0);
        assert_eq!(en.s.nats_bytes, 144);
        assert_eq!(en.s.expected_nats_bytes(), 144);

        // Saturation cannot wrap `nats_bytes`, `size()`, or `live_size()`.
        en.s.nats_bytes = usize::MAX - 4;
        let _ = en.nat(BigUint::from(7u32));
        assert_eq!(en.s.nats_bytes, usize::MAX);
        assert_eq!(en.s.live_size(), usize::MAX);
        assert_eq!(en.s.size(), usize::MAX);

        // `clear()` resets `nats_bytes` and `live_size()` to baseline.
        en.s.clear();
        assert_eq!(en.s.nats_bytes, 0);
        assert_eq!(en.s.expected_nats_bytes(), 0);
        assert_eq!(en.s.live_size(), base_live);

        // `release_values()` and `for_context()` (new generation) also reset `nats_bytes`.
        let _ = en.nat(BigUint::one() << 2048usize);
        assert_eq!(en.s.nats_bytes, 264);
        en.s.release_values();
        assert_eq!(en.s.nats_bytes, 0);
        assert_eq!(en.s.expected_nats_bytes(), 0);
        assert_eq!(en.s.live_size(), base_live);

        let _ = en.nat(BigUint::one() << 2048usize);
        assert_eq!(en.s.nats_bytes, 264);
        let ctx1 =
            crate::synthetic::Context::new(1, [None; crate::synthetic::SPELLINGS.len()], None);
        let ctx2 =
            crate::synthetic::Context::new(2, [None; crate::synthetic::SPELLINGS.len()], None);
        let kept = std::mem::take(&mut en.s).for_context(&ctx1);
        assert_eq!(kept.nats_bytes, 264);
        let fresh = kept.for_context(&ctx2);
        assert_eq!(fresh.nats_bytes, 0);
        assert_eq!(fresh.expected_nats_bytes(), 0);
        assert_eq!(fresh.live_size(), base_live);
    }

    #[test]
    fn store_nats_bytes_restores_across_checkpoint_and_regions() {
        let mut t = Terms::new();
        let env = Environment::new();
        t.freeze();
        let mut en = Engine::new(
            crate::limits::Config::DEFAULT,
            t,
            None,
            &env,
            &crate::synthetic::Context::LIVE,
            Store::default(),
            vec![],
            false,
            false,
        );
        let pre_val = BigUint::one() << 512usize; // 9 limbs -> 72 B
        let pre = en.nat(pre_val.clone());
        assert_eq!(en.s.nats_bytes, 72);

        // ReductionCheckpoint rollback restores exact `nats_bytes`.
        let cp = reduction::ReductionCheckpoint::new(&en);
        let _ = en.nat(BigUint::one() << 4096usize); // 65 limbs -> 520 B
        let _ = en.nat(BigUint::one() << 8192usize); // 129 limbs -> 1032 B
        assert_eq!(en.s.nats_bytes, 72 + 520 + 1032);
        cp.restore(&mut en, pre, pre);
        assert_eq!(en.s.nats_bytes, 72);
        assert_eq!(en.s.expected_nats_bytes(), 72);

        // Region checkpoint drops dead scratch numerals, deduplicates survivors across repeated
        // checkpoints, and leaves exact `nats_bytes` on exit.
        en.open_region();
        let surv_big = BigUint::one() << 2048usize; // 33 limbs -> 264 B
        let dead_big = BigUint::one() << 4096usize; // 65 limbs -> 520 B
        let pre_hit = en.nat(pre_val.clone());
        assert_eq!(pre_hit, pre);
        assert_eq!(en.s.nats_bytes, 72);
        let surv = en.nat(surv_big.clone());
        let surv_dup = en.nat(surv_big.clone());
        assert_eq!(surv, surv_dup);
        let _dead = en.nat(dead_big.clone());
        assert_eq!(en.s.nats_bytes, 72 + 264 + 520);
        en.assert_region_roots();

        // First checkpoint: dead scratch numeral is dropped; survivor counted once.
        let roots = en.checkpoint_region(&[surv, surv_dup, pre]);
        assert_eq!(en.s.nats_bytes, 72 + 264);
        assert_eq!(en.s.expected_nats_bytes(), 72 + 264);
        en.assert_region_roots();

        // Second checkpoint with another dead scratch numeral + survivor dedup.
        let _dead2 = en.nat(BigUint::one() << 8192usize);
        let surv_again = en.nat(surv_big);
        assert_eq!(surv_again, roots[0]);
        assert_eq!(en.s.nats_bytes, 72 + 264 + 1032);
        let roots = en.checkpoint_region(&roots);
        assert_eq!(en.s.nats_bytes, 72 + 264);
        assert_eq!(en.s.expected_nats_bytes(), 72 + 264);
        en.assert_region_roots();

        // Region exit reinstalls surviving root and drops any scratch tail.
        let _dead3 = en.nat(dead_big);
        assert_eq!(en.s.nats_bytes, 72 + 264 + 520);
        let out = en.exit_whnf_region(Ok(roots[0]), &[]).unwrap();
        assert_eq!(en.view().nat_value(out), Some(&(BigUint::one() << 2048usize)));
        assert_eq!(en.s.nats_bytes, 72 + 264);
        assert_eq!(en.s.expected_nats_bytes(), 72 + 264);
        en.assert_region_roots();
    }

    #[test]
    fn observe_whnf_100mb_guard_uses_table_live_size_on_finite_path() {
        let mut t = Terms::new();
        let mut env = Environment::new();
        let prop = t.node(Node::Sort(0));
        let l1 = t.succ(0);
        let type0 = t.node(Node::Sort(l1));
        let head = env.str_name(0, "c");
        env.insert(Decl {
            name: head,
            params: vec![],
            ty: type0,
            kind: Kind::Definition { value: prop, hints: Hints::Regular(1) },
            unsafe_: false,
            partial: false,
            identity: None,
        })
        .unwrap();
        t.freeze();
        let mut en = Engine::new(
            crate::limits::Config::DEFAULT,
            t,
            None,
            &env,
            &crate::synthetic::Context::LIVE,
            Store::default(),
            vec![],
            false,
            false,
        );
        // Finite heartbeat attempt: push `nats_bytes` past 100 MiB using 800 distinct ~128 KiB numerals.
        en.start_attempt(crate::limits::Budget::fixed(1_000_000));
        let seed = BigUint::one() << (128 * 1024 * 8); // 128 KiB + 8 B per numeral
        for k in 0u32..800 {
            let _ = en.nat(&seed + k);
        }
        assert!(en.s.nats_bytes > 100 * 1024 * 1024);
        assert!(en.s.live_size() > 100 * 1024 * 1024);
        // Table-only live size stays far below 100 MiB, so `observe_whnf` keeps its exact
        // pre-change admission decision on finite checks and still enters `scoped_whnf`.
        assert!(en.s.table_live_size() < 100 * 1024 * 1024);
        let target = en.named(head, &[]);
        en.admission.head = Some(head);
        en.admission.observe_at = 0;
        en.in_whnf = true;
        let out = en.observe_whnf(target, head, 128 * 1024).unwrap();
        en.in_whnf = false;
        assert!(matches!(en.s.vals[out.0 as usize].val, Val::Sort(0)));
        // Entering `scoped_whnf` saw `can_reclaim == false` (0 new values) and cleared `admission.head`.
        assert_eq!(en.admission.head, None);
        assert_eq!(en.s.nats_bytes, en.s.expected_nats_bytes());
    }

    #[test]
    fn deep_spines_use_only_visible_absent_slots() {
        std::thread::Builder::new().stack_size(64 << 20).spawn(check_deep_spines).unwrap().join().unwrap();
    }

    fn check_deep_spines() {
        use crate::synthetic::{Context, OpaqueMask, SPELLINGS};
        let mut input = crate::parse::Input::new(std::num::NonZeroUsize::MIN);
        input.read(crate::fixtures::text!("tests/nat-init").as_bytes(), None).unwrap();
        let one = input.t.succ(0);
        let nat = input.t.constant(input.env.name_map()["Nat"], &[]);
        let zero = input.t.constant(input.env.name_map()["Nat.zero"], &[]);
        let add = input.env.name_map()["Nat.add"];
        let c = input.env.name("discard");
        let ty = input.t.node(Node::Pi(nat, nat));
        let value = input.t.node(Node::Lam(nat, zero));
        input.declare(crate::declaration::Declaration::Definition {
            signature: crate::declaration::Signature { name: c, params: vec![], ty },
            value,
            hints: Hints::Regular(1),
            safety: crate::declaration::Safety::Safe,
        }).unwrap();
        input.flush().unwrap();
        input.t.freeze();
        let mut owners = vec![0; c as usize + 1];
        owners[c as usize] = 1;
        let mask = OpaqueMask {
            unexposed_owner: owners.into(), unexposed_native: vec![], current: 1, private_visible: vec![],
        };
        let names = SPELLINGS.map(|n| input.env.name_map().get(n).copied());
        let hidden = Context::new(1, names, Some(mask.into()));
        for (context, visible) in [(&Context::LIVE, true), (&hidden, false)] {
            let (terms, lease) = input.t.fork_leased();
            let mut en = Engine::new(
                crate::limits::Config::DEFAULT, terms, None, &input.env,
                context, Store::default(), vec![], false, false,
            );
            let plus = en.named(add, &[]);
            let discard = en.named(c, &[]);
            let a = en.nat(BigUint::zero());
            let b = en.nat(BigUint::one());
            let ca = en.neutral_apply(discard, a);
            let cb = en.neutral_apply(discard, b);
            assert_eq!(en.absent_pair(ca, cb), visible);
            // Synthetic heads exercise the comparison independently of typing.
            let low = en.named(c, &[0]);
            let high = en.named(c, &[one]);
            assert!(!en.absent_pair(low, high));
            assert!(!en.congruent_chain(low, high));
            let pa = en.push(Val::Neutral(Head::Proj(c, 0, a), 0));
            let pb = en.push(Val::Neutral(Head::Proj(c, 0, b), 0));
            assert!(!en.congruent_chain(pa, pb));
            // The only difference is in the first, absent slot. The side
            // comparison declines applications wider than the mask.
            let (mut wide_a, mut wide_b) = (ca, cb);
            for _ in 1..64 {
                wide_a = en.neutral_apply(wide_a, a);
                wide_b = en.neutral_apply(wide_b, a);
            }
            assert_eq!(en.absent_pair(wide_a, wide_b), visible);
            let over_a = en.neutral_apply(wide_a, a);
            let over_b = en.neutral_apply(wide_b, a);
            assert!(!en.absent_pair(over_a, over_b));
            let extend = |en: &mut Engine<'_>, left, right| {
                let partial = en.neutral_apply(plus, left);
                en.neutral_apply(partial, right)
            };
            let (mut x, mut y, mut z) = (a, a, b);
            for _ in 0..20_000 {
                x = extend(&mut en, x, ca);
                y = extend(&mut en, y, cb);
                z = extend(&mut en, z, cb);
            }
            // One real difference at the bottom, or two at the top, cannot
            // establish conversion. A miss records no negative verdict.
            assert!(!en.congruent_chain(x, z));
            for (l1, l2, r1, r2) in [(a, x, b, y), (x, a, y, b)] {
                let left = extend(&mut en, l1, l2);
                let right = extend(&mut en, r1, r2);
                assert!(!en.congruent_chain(left, right));
            }
            assert!(!en.is_unequal(0, pack(x.0, z.0)));
            assert_eq!(en.congruent_chain(x, y), visible);
            if visible {
                // Directly enter the same stage under an exhausted probe. The
                // regular spine comparison must respect its existing limit.
                en.budget = crate::limits::Budget::fixed(100);
                en.probe = Some(0);
                assert!(en.conv_delta(x, y, false).is_err());
                assert!(en.aborted);
                en.probe = None;
                en.aborted = false;
                en.failure = None;
                // After unfolding, a second scan is unavailable.
                en.budget = crate::limits::Budget::fixed(1);
                assert!(en.conv_delta(x, y, true).is_err());
                en.failure = None;
                en.budget = crate::limits::Budget::fixed(1);
                assert_eq!(en.conv(x, y).ok(), Some(true));
                assert_eq!(en.s.vals[x.0 as usize].red, NONE);
                assert_eq!(en.s.vals[y.0 as usize].red, NONE);
            }
            drop(en);
            input.t.retire(lease);
        }
    }

    #[test]
    fn nbe_result_stays_compact() {
        assert_eq!(std::mem::size_of::<Fail>(), 0);
        assert_eq!(std::mem::size_of::<Result<V>>(), 8);
        assert_eq!(std::mem::size_of::<Result<EnvId>>(), 8);
        assert_eq!(std::mem::size_of::<Result<bool>>(), 1);
        assert_eq!(std::mem::size_of::<Result<()>>(), 1);
        assert_eq!(std::mem::size_of::<Head>(), 16);
    }

    #[test]
    fn head_let_rigid_only_in_declared_type_and_leave_binder() {
        let mut t = Terms::new();
        let mut env = Environment::new();
        let one = t.succ(0);
        let type0 = t.node(Node::Sort(one));
        let b0 = t.node(Node::Bound(0));

        let a_ty_nm = env.name("A");
        env.insert(Decl {
            name: a_ty_nm,
            params: vec![],
            ty: type0,
            kind: Kind::Axiom,
            unsafe_: false,
            partial: false,
            identity: None,
        })
        .unwrap();
        let a_ty = t.constant(a_ty_nm, &[]);

        let a0_nm = env.name("a0");
        env.insert(Decl {
            name: a0_nm,
            params: vec![],
            ty: a_ty,
            kind: Kind::Axiom,
            unsafe_: false,
            partial: false,
            identity: None,
        })
        .unwrap();
        let a0 = t.constant(a0_nm, &[]);

        let id_ty_nm = env.name("idTy");
        let id_ty_ty = t.node(Node::Pi(a_ty, type0));
        let id_ty_val = t.node(Node::Lam(a_ty, a_ty));
        env.insert(Decl {
            name: id_ty_nm,
            params: vec![],
            ty: id_ty_ty,
            kind: Kind::Definition {
                value: id_ty_val,
                hints: Hints::Regular(1),
            },
            unsafe_: false,
            partial: false,
            identity: None,
        })
        .unwrap();
        let id_ty = t.constant(id_ty_nm, &[]);

        // `fun (x : A) => let h : idTy x := a0 in h`
        let id_ty_x = t.app(id_ty, b0);
        let let_e = t.node(Node::Let(id_ty_x, a0, b0));
        let lam_e = t.node(Node::Lam(a_ty, let_e));
        t.freeze();

        let mut en = Engine::new(
            crate::limits::Config::DEFAULT,
            t,
            None,
            &env,
            &crate::synthetic::Context::LIVE,
            Store::default(),
            vec![],
            false,
            false,
        );
        // Check under binder: `h`'s declared type mentions rigid `x`, while `a0` is closed.
        let a_ty_v = en.eval(ROOT, a_ty).ok().unwrap();
        let a0_v = en.eval(ROOT, a0).ok().unwrap();
        let x_v = en.fresh(0, a_ty_v);
        let id_ty_v = en.eval(ROOT, id_ty).ok().unwrap();
        let id_ty_x_v = en.apply(id_ty_v, x_v).ok().unwrap();
        let wrapped = en.neutral_apply_head(Head::Let(a0_v, id_ty_x_v), &[]);
        assert!(en.closed(a0_v));
        assert!(!en.closed(id_ty_x_v));
        assert!(!en.closed(wrapped));

        // Full check of `lam_e`, then leave the binder and check both `infer` and
        // `checked_type` on the raw evaluated `a0_v` handle at ROOT (so any stray
        // `s.checked` entry pointing at `id_ty_x_v` would be caught directly).
        let lam_ty = en.infer(true, ROOT, lam_e).ok().unwrap();
        let a0_ty_after = en.infer(true, ROOT, a0).ok().unwrap();
        assert_eq!(a0_ty_after, a_ty_v);
        assert!(en.closed(a0_ty_after));
        let a0_checked_after = en.checked_type(a0_v).ok().unwrap();
        assert_eq!(a0_checked_after, a_ty_v);
        assert!(en.closed(a0_checked_after));
        // Instantiating `lam_ty` at `a0` yields a well-typed result equal to `A`.
        let inst = en.instantiate(lam_ty, a0_v).ok().unwrap();
        assert_eq!(en.conv_types(inst, a_ty_v), Ok(true));
    }

    #[test]
    fn head_let_local_only_in_declared_type() {
        let mut t = Terms::new();
        let mut env = Environment::new();
        let one = t.succ(0);
        let type0 = t.node(Node::Sort(one));
        let b0 = t.node(Node::Bound(0));

        let a_ty_nm = env.name("A");
        env.insert(Decl {
            name: a_ty_nm,
            params: vec![],
            ty: type0,
            kind: Kind::Axiom,
            unsafe_: false,
            partial: false,
            identity: None,
        })
        .unwrap();
        let a_ty = t.constant(a_ty_nm, &[]);

        let a0_nm = env.name("a0");
        env.insert(Decl {
            name: a0_nm,
            params: vec![],
            ty: a_ty,
            kind: Kind::Axiom,
            unsafe_: false,
            partial: false,
            identity: None,
        })
        .unwrap();
        let a0 = t.constant(a0_nm, &[]);

        let id_ty_nm = env.name("idTy");
        let id_ty_ty = t.node(Node::Pi(a_ty, type0));
        let id_ty_val = t.node(Node::Lam(a_ty, a_ty));
        env.insert(Decl {
            name: id_ty_nm,
            params: vec![],
            ty: id_ty_ty,
            kind: Kind::Definition {
                value: id_ty_val,
                hints: Hints::Regular(1),
            },
            unsafe_: false,
            partial: false,
            identity: None,
        })
        .unwrap();
        let id_ty = t.constant(id_ty_nm, &[]);

        let loc0 = t.node(Node::Free(0));
        let id_ty_loc0 = t.app(id_ty, loc0);
        let let_e = t.node(Node::Let(id_ty_loc0, a0, b0));
        t.freeze();

        let mut store = Store::default();
        store.new_local_context();
        let (t, mut store) = {
            let mut en = Engine::new(
                crate::limits::Config::DEFAULT,
                t,
                None,
                &env,
                &crate::synthetic::Context::LIVE,
                store,
                vec![],
                false,
                false,
            );
            en.push_local(a_ty, None);
            let res_ty = en.infer(true, ROOT, let_e).ok().unwrap();
            let id_ty_loc0_v = en.eval(ROOT, id_ty_loc0).ok().unwrap();
            assert_eq!(res_ty, id_ty_loc0_v);
            en.into_parts()
        };
        // In a fresh local context without `loc0`, `a0` still infers `A` with no stale local.
        store.new_local_context();
        let mut en2 = Engine::new(
            crate::limits::Config::DEFAULT,
            t,
            None,
            &env,
            &crate::synthetic::Context::LIVE,
            store,
            vec![],
            false,
            false,
        );
        let a_ty_v = en2.eval(ROOT, a_ty).ok().unwrap();
        let a0_v = en2.eval(ROOT, a0).ok().unwrap();
        let a0_ty = en2.infer(true, ROOT, a0).ok().unwrap();
        assert_eq!(a0_ty, a_ty_v);
        let a0_checked = en2.checked_type(a0_v).ok().unwrap();
        assert_eq!(a0_checked, a_ty_v);
    }

    #[test]
    fn head_let_same_value_distinct_annotations() {
        let mut t = Terms::new();
        let mut env = Environment::new();
        let one = t.succ(0);
        let type0 = t.node(Node::Sort(one));
        let b0 = t.node(Node::Bound(0));
        let b1 = t.node(Node::Bound(1));

        let a_ty_nm = env.name("A");
        env.insert(Decl {
            name: a_ty_nm,
            params: vec![],
            ty: type0,
            kind: Kind::Axiom,
            unsafe_: false,
            partial: false,
            identity: None,
        })
        .unwrap();
        let a_ty = t.constant(a_ty_nm, &[]);

        let a0_nm = env.name("a0");
        env.insert(Decl {
            name: a0_nm,
            params: vec![],
            ty: a_ty,
            kind: Kind::Axiom,
            unsafe_: false,
            partial: false,
            identity: None,
        })
        .unwrap();
        let a0 = t.constant(a0_nm, &[]);

        let t1_nm = env.name("T1");
        let t2_nm = env.name("T2");
        for nm in [t1_nm, t2_nm] {
            env.insert(Decl {
                name: nm,
                params: vec![],
                ty: type0,
                kind: Kind::Definition {
                    value: a_ty,
                    hints: Hints::Regular(1),
                },
                unsafe_: false,
                partial: false,
                identity: None,
            })
            .unwrap();
        }
        let t1 = t.constant(t1_nm, &[]);
        let t2 = t.constant(t2_nm, &[]);

        // `let h1 : T1 := a0 in let h2 : T2 := a0 in h1` vs `... in h2`
        let inner_h1 = t.node(Node::Let(t2, a0, b1));
        let inner_h2 = t.node(Node::Let(t2, a0, b0));
        let ret_h1 = t.node(Node::Let(t1, a0, inner_h1));
        let ret_h2 = t.node(Node::Let(t1, a0, inner_h2));
        t.freeze();

        let mut en = Engine::new(
            crate::limits::Config::DEFAULT,
            t,
            None,
            &env,
            &crate::synthetic::Context::LIVE,
            Store::default(),
            vec![],
            false,
            false,
        );
        let t1_v = en.eval(ROOT, t1).ok().unwrap();
        let t2_v = en.eval(ROOT, t2).ok().unwrap();
        let a0_v = en.eval(ROOT, a0).ok().unwrap();
        assert_eq!(en.infer(true, ROOT, ret_h1).ok().unwrap(), t1_v);
        assert_eq!(en.infer(true, ROOT, ret_h2).ok().unwrap(), t2_v);
        let w1 = en.neutral_apply_head(Head::Let(a0_v, t1_v), &[]);
        let w2 = en.neutral_apply_head(Head::Let(a0_v, t2_v), &[]);
        assert_ne!(w1, w2);
        assert_eq!(en.conv(w1, w2), Ok(true));
    }

    #[test]
    fn head_let_region_evacuation_and_restore() {
        let mut t = Terms::new();
        let mut env = Environment::new();
        let one = t.succ(0);
        let type0 = t.node(Node::Sort(one));
        let b0 = t.node(Node::Bound(0));

        let a_ty_nm = env.name("A");
        env.insert(Decl {
            name: a_ty_nm,
            params: vec![],
            ty: type0,
            kind: Kind::Axiom,
            unsafe_: false,
            partial: false,
            identity: None,
        })
        .unwrap();
        let a_ty = t.constant(a_ty_nm, &[]);

        let a0_nm = env.name("a0");
        env.insert(Decl {
            name: a0_nm,
            params: vec![],
            ty: a_ty,
            kind: Kind::Axiom,
            unsafe_: false,
            partial: false,
            identity: None,
        })
        .unwrap();
        let a0 = t.constant(a0_nm, &[]);

        let fn_ty = t.node(Node::Pi(a_ty, a_ty));
        let id_lam = t.node(Node::Lam(a_ty, b0));
        t.freeze();

        let mut en = Engine::new(
            crate::limits::Config::DEFAULT,
            t,
            None,
            &env,
            &crate::synthetic::Context::LIVE,
            Store::default(),
            vec![],
            false,
            false,
        );
        en.open_region();
        let v_lam = en.eval(ROOT, id_lam).ok().unwrap();
        let v_ty = en.eval(ROOT, fn_ty).ok().unwrap();
        let v_a0 = en.eval(ROOT, a0).ok().unwrap();
        let bare = en.neutral_apply_head(Head::Let(v_lam, v_ty), &[]);
        let app = en.neutral_apply_head(Head::Let(v_lam, v_ty), &[v_a0]);
        let remapped = en.checkpoint_region(&[bare, app]);
        let bare2 = remapped[0];
        let app2 = remapped[1];
        // Exercise the evacuated non-empty-spine `Head::Let` handle while still live in the region.
        assert_eq!(en.quote(app2).ok().unwrap(), a0);
        let a0_live = en.eval(ROOT, a0).ok().unwrap();
        assert_eq!(en.conv_types(app2, a0_live), Ok(true));
        let bare_out = en.exit_whnf_region(Ok(bare2), &[]).ok().unwrap();
        en.assert_region_roots();
        assert_eq!(en.checked_type(bare_out).ok().unwrap(), en.eval(ROOT, fn_ty).ok().unwrap());
        let a0_eval = en.eval(ROOT, a0).ok().unwrap();
        let app_v = en.apply(bare_out, a0_eval).ok().unwrap();
        let a0_eval2 = en.eval(ROOT, a0).ok().unwrap();
        assert_eq!(en.whnf(app_v).ok().unwrap(), a0_eval2);
        let quoted = en.read_back(app_v).unwrap();
        assert_eq!(quoted, a0);
    }

    #[test]
    fn head_let_nonempty_spine_dependent_codomain_and_read_back() {
        let mut t = Terms::new();
        let mut env = Environment::new();
        let one = t.succ(0);
        let type0 = t.node(Node::Sort(one));
        let b0 = t.node(Node::Bound(0));

        let a_nm = env.name("A");
        let b_nm = env.name("B");
        for nm in [a_nm, b_nm] {
            env.insert(Decl {
                name: nm,
                params: vec![],
                ty: type0,
                kind: Kind::Axiom,
                unsafe_: false,
                partial: false,
                identity: None,
            })
            .unwrap();
        }
        let a_ty = t.constant(a_nm, &[]);
        let b_ty = t.constant(b_nm, &[]);

        let a0_nm = env.name("a0");
        let b0_nm = env.name("b0");
        env.insert(Decl {
            name: a0_nm,
            params: vec![],
            ty: a_ty,
            kind: Kind::Axiom,
            unsafe_: false,
            partial: false,
            identity: None,
        })
        .unwrap();
        env.insert(Decl {
            name: b0_nm,
            params: vec![],
            ty: b_ty,
            kind: Kind::Axiom,
            unsafe_: false,
            partial: false,
            identity: None,
        })
        .unwrap();
        let a0 = t.constant(a0_nm, &[]);
        let b0_c = t.constant(b0_nm, &[]);

        let fam_nm = env.name("Fam");
        env.insert(Decl {
            name: fam_nm,
            params: vec![],
            ty: t.node(Node::Pi(a_ty, type0)),
            kind: Kind::Axiom,
            unsafe_: false,
            partial: false,
            identity: None,
        })
        .unwrap();
        let fam = t.constant(fam_nm, &[]);

        let mk_nm = env.name("mkFam");
        let fam_b0 = t.app(fam, b0);
        let dep_pi = t.node(Node::Pi(a_ty, fam_b0));
        env.insert(Decl {
            name: mk_nm,
            params: vec![],
            ty: dep_pi,
            kind: Kind::Axiom,
            unsafe_: false,
            partial: false,
            identity: None,
        })
        .unwrap();
        let mk_fam = t.constant(mk_nm, &[]);

        // `let f : ∀ (x : A), Fam x := fun x => mkFam x in f a0`
        let mk_fam_b0 = t.app(mk_fam, b0);
        let f_val = t.node(Node::Lam(a_ty, mk_fam_b0));
        let b0_a0 = t.app(b0, a0);
        let b0_b0c = t.app(b0, b0_c);
        let good = t.node(Node::Let(dep_pi, f_val, b0_a0));
        let bad_arg = t.node(Node::Let(dep_pi, f_val, b0_b0c));
        let expected_fam_a0 = t.app(fam, a0);
        t.freeze();

        let mut en = Engine::new(
            crate::limits::Config::DEFAULT,
            t,
            None,
            &env,
            &crate::synthetic::Context::LIVE,
            Store::default(),
            vec![],
            false,
            false,
        );
        let ty = en.infer(true, ROOT, good).ok().unwrap();
        let exp = en.eval(ROOT, expected_fam_a0).ok().unwrap();
        assert_eq!(ty, exp);
        assert!(en.infer(true, ROOT, bad_arg).is_err());

        // Direct nonempty-spine `checked_type` check on `Head::Let(f_val, dep_pi)` with good & wrong args.
        let fv = en.eval(ROOT, f_val).ok().unwrap();
        let dv = en.eval(ROOT, dep_pi).ok().unwrap();
        let a0v = en.eval(ROOT, a0).ok().unwrap();
        let b0v = en.eval(ROOT, b0_c).ok().unwrap();
        let good_sp = en.neutral_apply_head(Head::Let(fv, dv), &[a0v]);
        let bad_sp = en.neutral_apply_head(Head::Let(fv, dv), &[b0v]);
        assert_eq!(en.checked_type(good_sp).ok().unwrap(), exp);
        assert!(en.checked_type(bad_sp).is_err());
        // Read-back reduces the applied let-bound lambda rather than printing `(fun x => mkFam x) a0`.
        let quoted = en.read_back(good_sp).unwrap();
        assert_eq!(quoted, en.t.app(mk_fam, a0));
    }

    #[test]
    fn head_let_long_alias_chain_and_invalid_annotation() {
        let mut t = Terms::new();
        let mut env = Environment::new();
        let one = t.succ(0);
        let type0 = t.node(Node::Sort(one));
        let b0 = t.node(Node::Bound(0));

        let a_nm = env.name("A");
        let b_nm = env.name("B");
        for nm in [a_nm, b_nm] {
            env.insert(Decl {
                name: nm,
                params: vec![],
                ty: type0,
                kind: Kind::Axiom,
                unsafe_: false,
                partial: false,
                identity: None,
            })
            .unwrap();
        }
        let a_ty = t.constant(a_nm, &[]);
        let b_ty = t.constant(b_nm, &[]);

        let a0_nm = env.name("a0");
        env.insert(Decl {
            name: a0_nm,
            params: vec![],
            ty: a_ty,
            kind: Kind::Axiom,
            unsafe_: false,
            partial: false,
            identity: None,
        })
        .unwrap();
        let a0 = t.constant(a0_nm, &[]);

        let mut prev = a_ty;
        for depth in 1u32..=20 {
            let nm = env.name(&format!("Alias{depth}"));
            env.insert(Decl {
                name: nm,
                params: vec![],
                ty: type0,
                kind: Kind::Definition {
                    value: prev,
                    hints: Hints::Regular(depth),
                },
                unsafe_: false,
                partial: false,
                identity: None,
            })
            .unwrap();
            prev = t.constant(nm, &[]);
        }
        let good = t.node(Node::Let(prev, a0, b0));
        let bad = t.node(Node::Let(b_ty, a0, b0));
        t.freeze();

        let mut en = Engine::new(
            crate::limits::Config::DEFAULT,
            t,
            None,
            &env,
            &crate::synthetic::Context::LIVE,
            Store::default(),
            vec![],
            false,
            false,
        );
        let prev_v = en.eval(ROOT, prev).ok().unwrap();
        assert_eq!(en.infer(true, ROOT, good).ok().unwrap(), prev_v);
        assert!(en.infer(true, ROOT, bad).is_err());
    }

    #[test]
    fn head_let_declared_type_avoids_rechecking_body_at_concrete_arg() {
        let mut input = crate::parse::Input::new(std::num::NonZeroUsize::MIN);
        input.read(crate::fixtures::text!("tests/nat-init").as_bytes(), None).unwrap();
        let mut env = input.env;
        let mut t = std::mem::take(&mut input.t);

        let prop = t.node(Node::Sort(0));
        let b0 = t.node(Node::Bound(0));
        let b1 = t.node(Node::Bound(1));
        let nat_ty = t.constant(env.name_map()["Nat"], &[]);
        let nat_zero = t.constant(env.name_map()["Nat.zero"], &[]);
        let nat_rec = t.constant(env.name_map()["Nat.rec"], &[0]);

        // `heavy : Nat := Nat.zero` must never be unfolded when `cont` keeps its declared type.
        let heavy_nm = env.name("heavy");
        env.insert(Decl {
            name: heavy_nm,
            params: vec![],
            ty: nat_ty,
            kind: Kind::Definition {
                value: nat_zero,
                hints: Hints::Regular(10),
            },
            unsafe_: false,
            partial: false,
            identity: None,
        })
        .unwrap();
        let heavy = t.constant(heavy_nm, &[]);

        let base_nm = env.name("baseProp");
        env.insert(Decl {
            name: base_nm,
            params: vec![],
            ty: prop,
            kind: Kind::Axiom,
            unsafe_: false,
            partial: false,
            identity: None,
        })
        .unwrap();
        let base_prop = t.constant(base_nm, &[]);

        // `cleanPred n := Nat.rec (fun _ => Prop) baseProp (fun _ _ => baseProp) n` (height 2);
        // `messyPred n := cleanPred n` (height 1). Unfolding `cleanPred` before `messyPred`
        // at concrete `heavy` forces `Nat.rec` to reduce `heavy`.
        let motive = t.node(Node::Lam(nat_ty, prop));
        let succ_inner = t.node(Node::Lam(prop, base_prop));
        let succ_case = t.node(Node::Lam(nat_ty, succ_inner));
        let r1 = t.app(nat_rec, motive);
        let r2 = t.app(r1, base_prop);
        let r3 = t.app(r2, succ_case);
        let rec_body = t.app(r3, b0);

        let clean_nm = env.name("cleanPred");
        let clean_ty = t.node(Node::Pi(nat_ty, prop));
        let clean_val = t.node(Node::Lam(nat_ty, rec_body));
        env.insert(Decl {
            name: clean_nm,
            params: vec![],
            ty: clean_ty,
            kind: Kind::Definition {
                value: clean_val,
                hints: Hints::Regular(2),
            },
            unsafe_: false,
            partial: false,
            identity: None,
        })
        .unwrap();
        let clean_pred = t.constant(clean_nm, &[]);

        let messy_nm = env.name("messyPred");
        let messy_ty = t.node(Node::Pi(nat_ty, prop));
        let clean_b0 = t.app(clean_pred, b0);
        let messy_val = t.node(Node::Lam(nat_ty, clean_b0));
        env.insert(Decl {
            name: messy_nm,
            params: vec![],
            ty: messy_ty,
            kind: Kind::Definition {
                value: messy_val,
                hints: Hints::Regular(1),
            },
            unsafe_: false,
            partial: false,
            identity: None,
        })
        .unwrap();
        let messy_pred = t.constant(messy_nm, &[]);

        let mk_messy_nm = env.name("mkMessy");
        let messy_b0 = t.app(messy_pred, b0);
        let mk_messy_ty = t.node(Node::Pi(nat_ty, messy_b0));
        env.insert(Decl {
            name: mk_messy_nm,
            params: vec![],
            ty: mk_messy_ty,
            kind: Kind::Axiom,
            unsafe_: false,
            partial: false,
            identity: None,
        })
        .unwrap();
        let mk_messy = t.constant(mk_messy_nm, &[]);

        // `useClean : ∀ (p : Nat), cleanPred p → Nat`
        let use_clean_nm = env.name("useClean");
        let use_clean_inner = t.node(Node::Pi(clean_b0, nat_ty));
        let use_clean_ty = t.node(Node::Pi(nat_ty, use_clean_inner));
        env.insert(Decl {
            name: use_clean_nm,
            params: vec![],
            ty: use_clean_ty,
            kind: Kind::Axiom,
            unsafe_: false,
            partial: false,
            identity: None,
        })
        .unwrap();
        let use_clean = t.constant(use_clean_nm, &[]);

        // `let P : Nat := heavy in let cont : ∀ p, cleanPred p := fun p => mkMessy p in useClean P (cont P)`
        let cont_ty = t.node(Node::Pi(nat_ty, clean_b0));
        let mk_messy_b0 = t.app(mk_messy, b0);
        let cont_val = t.node(Node::Lam(nat_ty, mk_messy_b0));
        let use_p = t.app(use_clean, b1);
        let cont_p = t.app(b0, b1);
        let call = t.app(use_p, cont_p);
        let inner_let = t.node(Node::Let(cont_ty, cont_val, call));
        let expr = t.node(Node::Let(nat_ty, heavy, inner_let));
        t.freeze();

        let mut en = Engine::new(
            crate::limits::Config::DEFAULT,
            t,
            None,
            &env,
            &crate::synthetic::Context::LIVE,
            Store::default(),
            vec![],
            false,
            false,
        );
        let nat_ty_v = en.eval(ROOT, nat_ty).ok().unwrap();
        assert_eq!(en.infer(true, ROOT, expr).ok().unwrap(), nat_ty_v);
        assert!(
            !en.s.unfolded.contains_key(&(heavy_nm, List(0))),
            "heavy must not be unfolded when cont retains its declared type"
        );
    }
}
