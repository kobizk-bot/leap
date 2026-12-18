mod tests {
    use crate::{
        declaration::{
            Constructor, Declaration, Inductive, InductiveBlock, MutualDefinition, QuotientKind,
            Safety, Signature,
        },
        env::Hints,
        parse::Input,
        term::{Expr, Node},
    };
    use std::{num::NonZeroUsize, sync::Arc};

    fn prelude() -> &'static str { crate::fixtures::text!("tests/reserved/prelude") }
    fn nat_axiom() -> &'static str { crate::fixtures::text!("tests/reserved/nat-axiom") }
    fn unsafe_nat() -> &'static str { crate::fixtures::text!("tests/reserved/unsafe-nat") }
    fn partial_trust_compiler() -> &'static str { crate::fixtures::text!("tests/reserved/partial-trust-compiler") }
    const RESERVED: [&str; 23] = [
        "False", "True", "True.intro", "Eq", "Eq.refl", "Nat", "Nat.zero", "Nat.succ", "Bool",
        "Bool.false", "Bool.true", "Nonempty", "Nonempty.intro", "Iff", "Iff.intro", "propext",
        "Classical.choice", "Quot", "Quot.mk", "Quot.lift", "Quot.ind", "Quot.sound",
        "Lean.trustCompiler",
    ];

    fn input(threads: usize) -> Input {
        Input::new(NonZeroUsize::new(threads).unwrap())
    }

    /// Assert that the checking reader rejects `source` with `message`.
    fn rejected_by_both_readers(source: &str, message: &str) {
        for threads in [1, 2] {
            let error = input(threads).read(source.as_bytes(), None).unwrap_err();
            assert!(error.to_string().contains(message), "{error}");
        }
    }

    fn type_zero(input: &mut Input) -> Expr {
        let one = input.t.succ(0);
        input.t.node(Node::Sort(one))
    }

    /// `Nat` with its canonical constructors, as a typed block.
    fn nat_block(input: &mut Input, unsafe_: bool) -> InductiveBlock {
        let nat = input.env.str_name(0, "Nat");
        let zero = input.env.str_name(nat, "zero");
        let succ = input.env.str_name(nat, "succ");
        let ty = type_zero(input);
        let nat_type = input.t.constant(nat, &[]);
        let succ_type = input.t.node(Node::Pi(nat_type, nat_type));
        let constructor = |name, ty, fields| Constructor {
            signature: Signature { name, params: vec![], ty },
            fields,
            unsafe_,
        };
        InductiveBlock {
            params: 0,
            types: vec![Inductive {
                signature: Signature { name: nat, params: vec![], ty },
                indices: 0,
                constructors: vec![constructor(zero, nat_type, 0), constructor(succ, succ_type, 1)],
                unsafe_,
            }],
        }
    }

    #[test]
    fn canonical_prelude_declarations_are_accepted_by_every_reader() {
        for threads in [1, 2] {
            let mut checked = input(threads);
            checked.read(prelude().as_bytes(), None).unwrap();
            for name in RESERVED {
                checked.env.get(checked.env.name_map()[name]).unwrap();
            }
        }
    }

    #[test]
    fn canonical_typed_nat_is_accepted_and_supports_numerals() {
        let mut input = input(1);
        let block = nat_block(&mut input, false);
        input.declare(Declaration::Inductive(block)).unwrap();
        let nat = input.env.name_map()["Nat"];
        let five = input.env.str_name(0, "five");
        let ty = input.t.constant(nat, &[]);
        let value = input.t.node(Node::Nat(Arc::new(5u32.into())));
        input
            .declare(Declaration::Definition {
                signature: Signature { name: five, params: vec![], ty },
                value,
                hints: Hints::Regular(1),
                safety: Safety::Safe,
            })
            .unwrap();
        input.flush().unwrap();
    }

    #[test]
    fn reserved_axioms_of_the_wrong_kind_are_rejected_on_every_path() {
        rejected_by_both_readers(nat_axiom(), "reserved declaration kind mismatch: Nat");
        rejected_by_both_readers(
            crate::fixtures::text!("verification/counterexamples/axiom-false"),
            "reserved declaration kind mismatch: False",
        );
        let mut typed = input(1);
        let nat = typed.env.str_name(0, "Nat");
        let ty = type_zero(&mut typed);
        let error = typed
            .declare(Declaration::Axiom {
                signature: Signature { name: nat, params: vec![], ty },
                unsafe_: false,
            })
            .unwrap_err();
        assert!(error.to_string().contains("reserved declaration kind mismatch: Nat"), "{error}");
    }

    #[test]
    fn unsafe_reserved_declarations_are_rejected_on_every_path() {
        let unsafe_axiom = nat_axiom().replace(r#""isUnsafe":false"#, r#""isUnsafe":true"#);
        rejected_by_both_readers(&unsafe_axiom, "reserved declaration is not safe: Nat");
        rejected_by_both_readers(unsafe_nat(), "reserved declaration is not safe: Nat");
        rejected_by_both_readers(
            partial_trust_compiler(),
            "reserved declaration is not safe: Lean.trustCompiler",
        );

        let mut typed = input(1);
        let block = nat_block(&mut typed, true);
        let error = typed.declare(Declaration::Inductive(block)).unwrap_err();
        assert!(error.to_string().contains("reserved declaration is not safe: Nat"), "{error}");

        let declarations = |input: &mut Input| {
            let nat = input.env.str_name(0, "Nat");
            let ty = type_zero(input);
            let value = input.t.node(Node::Sort(0));
            let signature = Signature { name: nat, params: vec![], ty };
            vec![
                Declaration::Axiom { signature: signature.clone(), unsafe_: true },
                Declaration::Opaque { signature: signature.clone(), value, unsafe_: true },
                Declaration::Definition {
                    signature: signature.clone(),
                    value,
                    hints: Hints::Opaque,
                    safety: Safety::Partial,
                },
                Declaration::MutualDefinitions {
                    defs: vec![MutualDefinition { signature, value, hints: Hints::Opaque }],
                    safety: Safety::Unsafe,
                },
            ]
        };
        for i in 0..4 {
            let mut typed = input(1);
            let declaration = declarations(&mut typed).swap_remove(i);
            let error = typed.declare(declaration).unwrap_err();
            assert!(error.to_string().contains("reserved declaration is not safe: Nat"), "{error}");
        }
    }

    #[test]
    fn typed_nonblock_paths_reject_reserved_block_names() {
        #[derive(Clone, Copy, Debug)]
        enum NonBlock {
            Axiom(bool),
            Definition(Safety),
            Opaque(bool),
            Theorem,
            Mutual(Safety),
            Quotient(QuotientKind),
        }
        let cases = [
            NonBlock::Axiom(false),
            NonBlock::Axiom(true),
            NonBlock::Definition(Safety::Safe),
            NonBlock::Definition(Safety::Unsafe),
            NonBlock::Definition(Safety::Partial),
            NonBlock::Opaque(false),
            NonBlock::Opaque(true),
            NonBlock::Theorem,
            NonBlock::Mutual(Safety::Unsafe),
            NonBlock::Mutual(Safety::Partial),
            NonBlock::Quotient(QuotientKind::Type),
            NonBlock::Quotient(QuotientKind::Constructor),
            NonBlock::Quotient(QuotientKind::Lift),
            NonBlock::Quotient(QuotientKind::Induction),
        ];
        for spelling in [
            "False", "Eq", "Nat", "Nat.zero", "Nat.succ", "Bool", "Bool.false", "Bool.true",
        ] {
            for case in cases {
                let mut typed = input(1);
                let name = typed.env.name(spelling);
                let params = if spelling == "Eq" { vec![typed.env.name("u")] } else { vec![] };
                let ty = type_zero(&mut typed);
                let value = typed.t.node(Node::Sort(0));
                let signature = Signature { name, params, ty };
                let declaration = match case {
                    NonBlock::Axiom(unsafe_) => Declaration::Axiom { signature, unsafe_ },
                    NonBlock::Definition(safety) => Declaration::Definition {
                        signature, value, hints: Hints::Opaque, safety,
                    },
                    NonBlock::Opaque(unsafe_) => Declaration::Opaque { signature, value, unsafe_ },
                    NonBlock::Theorem => {
                        let claim = typed.env.name("claim");
                        typed.declare(Declaration::Axiom {
                            signature: Signature { name: claim, params: vec![], ty: value },
                            unsafe_: false,
                        }).unwrap();
                        let ty = typed.t.constant(claim, &[]);
                        let evidence = typed.env.name("evidence");
                        typed.declare(Declaration::Axiom {
                            signature: Signature { name: evidence, params: vec![], ty },
                            unsafe_: false,
                        }).unwrap();
                        typed.flush().unwrap();
                        let value = typed.t.constant(evidence, &[]);
                        Declaration::Theorem { signature: Signature { ty, ..signature }, value }
                    }
                    NonBlock::Mutual(safety) => {
                        let sibling = Signature { name: typed.env.name("sibling"), params: vec![], ty };
                        Declaration::MutualDefinitions {
                            defs: vec![
                                MutualDefinition { signature: sibling, value, hints: Hints::Opaque },
                                MutualDefinition { signature, value, hints: Hints::Opaque },
                            ],
                            safety,
                        }
                    }
                    NonBlock::Quotient(kind) => Declaration::Quotient { signature, kind },
                };
                let expected = match case {
                    NonBlock::Axiom(true) | NonBlock::Opaque(true)
                    | NonBlock::Definition(Safety::Unsafe | Safety::Partial) | NonBlock::Mutual(_) => {
                        format!("reserved declaration is not safe: {spelling}")
                    }
                    NonBlock::Quotient(_) => "invalid quotient name".to_owned(),
                    _ => format!("reserved declaration kind mismatch: {spelling}"),
                };
                let error = typed.declare(declaration).and_then(|()| typed.flush()).unwrap_err();
                assert!(error.to_string().contains(&expected), "{spelling} {case:?}: {error}");
            }
        }
    }
}
