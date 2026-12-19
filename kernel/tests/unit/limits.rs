impl Limits {
    /// None left, for tests of a check that reaches its limit.
    pub(crate) const fn spent() -> Self {
        Limits { heartbeats: 0, ..Limits::none() }
    }
}

mod tests {
    use super::*;
    use crate::declaration::{Constructor, Declaration, Inductive, InductiveBlock, Safety, Signature};
    use crate::env::Hints;
    use crate::term::Node;

    /// A cancellation flag no test sets.
    static UNSET: AtomicBool = AtomicBool::new(false);

    /// `q : P (Nat.succ (Nat.succ Nat.zero)) := p` for `p : P two`, `two := Nat.succ (Nat.succ Nat.zero)`: a check that
    /// unfolds `two`, within `heartbeats`, cancelled with `cancel` set.
    fn declare_unfolding(heartbeats: u64, cancel: &'static AtomicBool) -> Result<(), crate::error::Error> {
        let mut input = crate::parse::Input::new(std::num::NonZeroUsize::MIN);
        let one = input.t.succ(0);
        let ty = input.t.node(Node::Sort(one));
        let [nat, zero, succ, two, pn, p, q] = ["Nat", "Nat.zero", "Nat.succ", "two", "P", "p", "q"].map(|n| input.env.name(n));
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
        input.declare(Declaration::Definition { signature: signature(two, nt), value: literal, hints: Hints::Regular(1), safety: Safety::Safe }).unwrap();
        let family = input.t.node(Node::Pi(nt, ty));
        input.declare(Declaration::Axiom { signature: signature(pn, family), unsafe_: false }).unwrap();
        let (pf, tf) = (input.t.constant(pn, &[]), input.t.constant(two, &[]));
        let pt = input.t.app(pf, tf);
        input.declare(Declaration::Axiom { signature: signature(p, pt), unsafe_: false }).unwrap();
        let qt = input.t.app(pf, literal);
        let value = input.t.constant(p, &[]);
        input.flush().unwrap();
        with_limits(heartbeats, 0, cancel, || input.declare(Declaration::Definition {
            signature: signature(q, qt), value, hints: Hints::Abbrev, safety: Safety::Safe,
        }))?;
        input.flush()
    }

    /// The limit decides a check's verdict even when the check continues past the failed heartbeat.
    #[test]
    fn a_reached_limit_overrides_the_verdict() {
        let mut budget = Budget::from(Limits::spent());
        assert!(budget.beat().is_err());
        let ignored = budget.finish(Ok(()));
        assert!(matches!(ignored.unwrap_err().exception(), KernelException::DeterministicTimeout));
        let mut budget = Budget::from(Limits::none());
        let r = budget.beat();
        assert!(budget.finish(r).is_ok());
    }

    #[test]
    fn a_check_stops_at_its_limits() {
        static CANCELLED: AtomicBool = AtomicBool::new(true);
        assert!(declare_unfolding(0, &UNSET).is_ok());
        assert!(declare_unfolding(1000, &UNSET).is_ok());
        let timeout = declare_unfolding(1, &UNSET).unwrap_err();
        assert!(matches!(timeout.exception(), KernelException::DeterministicTimeout), "{timeout:?}");
        let interrupted = declare_unfolding(0, &CANCELLED).unwrap_err();
        assert!(matches!(interrupted.exception(), KernelException::Interrupted), "{interrupted:?}");
    }

    /// A declaration check uses the recursion limit captured when it was submitted, including
    /// when the check runs on a different thread from the declaration call.
    fn declare_deep_value(max_rec_depth: u32, wide_spine: bool) -> Result<(), crate::error::Error> {
        let mut input = crate::parse::Input::new(std::num::NonZeroUsize::MIN);
        let one = input.t.succ(0);
        let ty = input.t.node(Node::Sort(one));
        let [nat, zero, succ, f, result] = ["Nat", "Nat.zero", "Nat.succ", "f", "result"].map(|n| input.env.name(n));
        let nt = input.t.constant(nat, &[]);
        let st = input.t.node(Node::Pi(nt, nt));
        let signature = |name, ty| Signature { name, params: vec![], ty };
        input.declare(Declaration::Inductive(InductiveBlock { params: 0, types: vec![Inductive {
            signature: signature(nat, ty), indices: 0, unsafe_: false,
            constructors: vec![Constructor { signature: signature(zero, nt), fields: 0, unsafe_: false },
                Constructor { signature: signature(succ, st), fields: 1, unsafe_: false }],
        }] }))?;
        let z = input.t.constant(zero, &[]);
        let value = if wide_spine {
            let mut ft = nt;
            for _ in 0..32 { ft = input.t.node(Node::Pi(nt, ft)); }
            input.declare(Declaration::Axiom { signature: signature(f, ft), unsafe_: false })?;
            let mut value = input.t.constant(f, &[]);
            for _ in 0..32 { value = input.t.app(value, z); }
            value
        } else {
            let s = input.t.constant(succ, &[]);
            let mut value = z;
            for _ in 0..32 { value = input.t.app(s, value); }
            value
        };
        input.flush()?;
        with_limits(0, max_rec_depth, &UNSET, || input.declare(Declaration::Definition {
            signature: signature(result, nt), value, hints: Hints::Opaque, safety: Safety::Safe,
        }))?;
        input.flush()
    }

    #[test]
    fn recursion_limit_bounds_nested_arguments_and_application_spines() {
        for wide_spine in [false, true] {
            assert!(declare_deep_value(0, wide_spine).is_ok());
            let error = declare_deep_value(1, wide_spine).unwrap_err();
            assert!(matches!(error.exception(), KernelException::DeepRecursion), "{error:?}");
        }
    }
}

#[test]
fn configure_is_idempotent_and_preserved_across_threads_and_with_limits() {
    static FLAG: AtomicBool = AtomicBool::new(false);
    configure(Rules {}).unwrap();
    configure(Rules {}).unwrap();
    let main_cfg = Limits::declaring().config;
    std::thread::spawn(move || {
        let thread_cfg = Limits::declaring().config;
        assert_eq!(thread_cfg.nat_max_size, main_cfg.nat_max_size);
        assert!(thread_cfg.rules == main_cfg.rules);
        with_limits(10, 5, &FLAG, || {
            let scoped = Limits::declaring().config;
            assert_eq!(scoped.nat_max_size, main_cfg.nat_max_size);
            assert!(scoped.rules == main_cfg.rules);
        });
    }).join().unwrap();
}

#[test]
fn nat_size_matches_strtoull_with_end_check() {
    for text in [b"".as_slice(), b" ", b"+", b"-", b"16 ", b"0x10", b"16\xff", b"18446744073709551616x"] {
        assert_eq!(parse_nat_max_size(text), DEFAULT_NAT_MAX_SIZE, "{text:?}");
    }
    for (text, expected) in [
        ("0", 0), ("-0", 0), (" \t\n\x0b\x0c\r+016", 16), ("-1", u64::MAX),
        ("-18446744073709551615", 1), ("18446744073709551615", u64::MAX),
        ("18446744073709551616", u64::MAX), ("-18446744073709551616", u64::MAX),
    ] {
        assert_eq!(parse_nat_max_size(text.as_bytes()), expected, "{text}");
    }
}
