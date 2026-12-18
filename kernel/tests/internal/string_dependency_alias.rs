//! String literals require the canonical String package, whatever the order of its declarations.
use crate::{
    declaration::{Constructor, Declaration, Inductive, InductiveBlock, Safety, Signature},
    env::Hints,
    parse::Input,
    term::{Node, Univ},
};
use std::{num::NonZeroUsize, sync::Arc};

fn define(input: &mut Input, name: u32, params: Vec<u32>, ty: u32, value: u32) {
    input.declare(Declaration::Definition {
        signature: Signature { name, params, ty },
        value,
        hints: Hints::Abbrev,
        safety: Safety::Safe,
    }).unwrap();
}

struct StringAliasPrefix {
    input: Input,
    unit: u32,
    string: u32,
    type_: u32,
}

fn string_alias_prefix(extra_constructor_universe: bool) -> StringAliasPrefix {
    let mut input = Input::new(NonZeroUsize::MIN);
    let one = input.t.succ(0);
    let type_ = input.t.node(Node::Sort(one));
    let unit = input.env.str_name(0, "U");
    let star = input.env.str_name(unit, "star");
    let unit_type = input.t.constant(unit, &[]);
    input.declare(Declaration::Inductive(InductiveBlock {
        params: 0,
        types: vec![Inductive {
            signature: Signature { name: unit, params: vec![], ty: type_ },
            indices: 0,
            constructors: vec![Constructor {
                signature: Signature { name: star, params: vec![], ty: unit_type },
                fields: 0,
                unsafe_: false,
            }],
            unsafe_: false,
        }],
    })).unwrap();
    let star_value = input.t.constant(star, &[]);
    let char_ = input.env.str_name(0, "Char");
    let string = input.env.str_name(0, "String");
    define(&mut input, char_, vec![], type_, unit_type);
    let of_nat = input.env.str_name(char_, "ofNat");
    define(&mut input, of_nat, vec![], unit_type, star_value);
    let u = input.env.str_name(0, "u");
    let level = input.t.level(Univ::Param(u));
    let successor = input.t.succ(level);
    let universe = input.t.node(Node::Sort(successor));
    let list = input.env.str_name(0, "List");
    let list_type = input.t.node(Node::Pi(universe, type_));
    let list_value = input.t.node(Node::Lam(universe, unit_type));
    define(&mut input, list, vec![u], list_type, list_value);
    let nil = input.env.str_name(list, "nil");
    let nil_type = input.t.node(Node::Pi(universe, unit_type));
    let nil_value = input.t.node(Node::Lam(universe, star_value));
    define(&mut input, nil, vec![u], nil_type, nil_value);
    let cons = input.env.str_name(list, "cons");
    let unary_type = input.t.node(Node::Pi(unit_type, unit_type));
    let binary_type = input.t.node(Node::Pi(unit_type, unary_type));
    let cons_type = input.t.node(Node::Pi(universe, binary_type));
    let unary_value = input.t.node(Node::Lam(unit_type, star_value));
    let binary_value = input.t.node(Node::Lam(unit_type, unary_value));
    let cons_value = input.t.node(Node::Lam(universe, binary_value));
    define(&mut input, cons, vec![u], cons_type, cons_value);
    let of_list = input.env.str_name(string, "ofList");
    let of_list_params = if extra_constructor_universe { vec![u] } else { vec![] };
    define(&mut input, of_list, of_list_params, unary_type, unary_value);
    let nat = input.env.str_name(0, "Nat");
    let zero = input.env.str_name(nat, "zero");
    let succ = input.env.str_name(nat, "succ");
    let nat_type = input.t.constant(nat, &[]);
    let succ_type = input.t.node(Node::Pi(nat_type, nat_type));
    input.declare(Declaration::Inductive(InductiveBlock {
        params: 0,
        types: vec![Inductive {
            signature: Signature { name: nat, params: vec![], ty: type_ },
            indices: 0,
            constructors: vec![
                Constructor {
                    signature: Signature { name: zero, params: vec![], ty: nat_type },
                    fields: 0,
                    unsafe_: false,
                },
                Constructor {
                    signature: Signature { name: succ, params: vec![], ty: succ_type },
                    fields: 1,
                    unsafe_: false,
                },
            ],
            unsafe_: false,
        }],
    })).unwrap();
    input.flush().unwrap();
    StringAliasPrefix {
        input,
        unit: unit_type,
        string,
        type_,
    }
}

const CANONICAL: &str = "string literal requires the canonical String package";
fn noncanonical_fixture() -> &'static str { crate::fixtures::text!("tests/malformed-input/string-literal-noncanonical-package") }
fn canonical_fixture() -> &'static str { crate::fixtures::text!("verification/counterexamples/string-ordinary") }

/// The regression's prefix: `String.ofList : U → U` installed and flushed
/// before `String := U`, whose signature may hide an excluded axiom.
fn string_alias_input(erased_axiom: bool, extra_constructor_universe: bool) -> Input {
    let StringAliasPrefix { mut input, unit: unit_type, string, type_, .. } =
        string_alias_prefix(extra_constructor_universe);
    let string_signature = if erased_axiom {
        let bad = input.env.str_name(0, "bad");
        let prop = input.t.node(Node::Sort(0));
        input.declare(Declaration::Axiom {
            signature: Signature { name: bad, params: vec![], ty: prop },
            unsafe_: false,
        }).unwrap();
        let bad_value = input.t.constant(bad, &[]);
        input.t.node(Node::Let(prop, bad_value, type_))
    } else {
        type_
    };
    define(&mut input, string, vec![], string_signature, unit_type);
    input
}

#[test]
fn typed_literal_over_the_regression_prefix_is_rejected() {
    for (erased_axiom, extra_constructor_universe) in [(false, false), (true, false), (false, true)] {
        let mut input = string_alias_input(erased_axiom, extra_constructor_universe);
        let unit_type = input.t.constant(input.env.name("U"), &[]);
        let literal = input.env.str_name(0, "literalValue");
        let text = input.t.node(Node::Str(Arc::new(String::new())));
        let error = input.declare(Declaration::Definition {
            signature: Signature { name: literal, params: vec![], ty: unit_type },
            value: text,
            hints: Hints::Abbrev,
            safety: Safety::Safe,
        }).expect_err("literal over a noncanonical String package");
        assert!(error.to_string().contains(CANONICAL), "{error}");
        assert!(input.env.get(literal).is_err());
    }
}

#[test]
fn literal_in_an_inductive_field_over_the_regression_prefix_is_rejected() {
    let mut input = string_alias_input(false, false);
    let one = input.t.succ(0);
    let type_ = input.t.node(Node::Sort(one));
    let string = input.env.str_name(0, "String");
    let string_type = input.t.constant(string, &[]);
    let p = input.env.str_name(0, "P");
    let p_type = input.t.node(Node::Pi(string_type, type_));
    input.declare(Declaration::Axiom {
        signature: Signature { name: p, params: vec![], ty: p_type },
        unsafe_: false,
    }).unwrap();
    let text = input.t.node(Node::Str(Arc::new(String::new())));
    let predicate = input.t.constant(p, &[]);
    let field_type = input.t.node(Node::App(predicate, text));
    let t = input.env.str_name(0, "T");
    let mk = input.env.str_name(t, "mk");
    let t_type = input.t.constant(t, &[]);
    let constructor_type = input.t.node(Node::Pi(field_type, t_type));
    let error = input.declare(Declaration::Inductive(InductiveBlock {
        params: 0,
        types: vec![Inductive {
            signature: Signature { name: t, params: vec![], ty: type_ },
            indices: 0,
            constructors: vec![Constructor {
                signature: Signature { name: mk, params: vec![], ty: constructor_type },
                fields: 1,
                unsafe_: false,
            }],
            unsafe_: false,
        }],
    })).expect_err("inductive literal over a noncanonical String package");
    assert!(error.to_string().contains(CANONICAL), "{error}");
}

/// The fixture without its last line, the literal declaration.
fn fixture_prefix(source: &str) -> &str {
    let body = source.trim_end_matches('\n');
    &body[..body.rfind('\n').unwrap() + 1]
}

#[test]
fn ndjson_literal_over_a_noncanonical_package_is_rejected() {
    for threads in [1, 2, 4] {
        let error = Input::new(NonZeroUsize::new(threads).unwrap())
            .read(noncanonical_fixture().as_bytes(), None)
            .expect_err("literal over a noncanonical String package");
        assert!(error.to_string().contains(CANONICAL), "{error}");
        Input::new(NonZeroUsize::new(threads).unwrap())
            .read(fixture_prefix(noncanonical_fixture()).as_bytes(), None)
            .unwrap();
    }
}

/// `literalValue : String := text`, declared on the typed path after reading `package`.
fn typed_literal(package: &str, text: &str) -> crate::check::Result<()> {
    let mut input = Input::new(NonZeroUsize::new(2).unwrap());
    input.read(package.as_bytes(), None)?;
    let ty = input.t.constant(input.env.name("String"), &[]);
    let name = input.env.str_name(0, "literalValue");
    let value = input.t.node(Node::Str(Arc::new(text.into())));
    input.declare(Declaration::Definition {
        signature: Signature { name, params: vec![], ty },
        value,
        hints: Hints::Abbrev,
        safety: Safety::Safe,
    })?;
    input.flush()
}

#[test]
fn typed_literal_over_the_noncanonical_fixture_is_rejected() {
    let error = typed_literal(fixture_prefix(noncanonical_fixture()), "").expect_err("noncanonical package");
    assert!(error.to_string().contains(CANONICAL), "{error}");
}

#[test]
fn canonical_package_accepts_string_literals_on_both_paths() {
    for threads in [1, 2, 4] {
        Input::new(NonZeroUsize::new(threads).unwrap()).read(canonical_fixture().as_bytes(), None).unwrap();
    }
    for text in ["", "abc", "\u{3bb}\u{1f980}"] {
        typed_literal(canonical_fixture(), text).unwrap();
    }
}

/// The canonical fixture through its first literal, with `Char.ofNat`
/// declared unsafe at its canonical signature.
fn unsafe_char_of_nat_fixture() -> String {
    let source = &canonical_fixture()[..canonical_fixture().find("{\"ie\":1000000000020,").unwrap()];
    let line = source.lines().find(|l| l.starts_with("{\"def\":{\"name\":1000000000011,")).unwrap();
    let unsafe_line = line.replace("\"safety\":\"safe\"", "\"safety\":\"unsafe\"");
    assert_ne!(line, unsafe_line);
    source.replace(line, &unsafe_line)
}

#[test]
fn literal_over_an_unsafe_char_of_nat_is_rejected_on_both_paths() {
    let fixture = unsafe_char_of_nat_fixture();
    for threads in [1, 2, 4] {
        let error = Input::new(NonZeroUsize::new(threads).unwrap())
            .read(fixture.as_bytes(), None)
            .expect_err("literal over an unsafe Char.ofNat");
        assert!(error.to_string().contains(CANONICAL), "{error}");
    }
    let mut input = Input::new(NonZeroUsize::MIN);
    input.read(fixture_prefix(&fixture).as_bytes(), None).unwrap();
    let of_nat = input.env.name("Char.ofNat");
    assert!(input.env.get(of_nat).unwrap().unsafe_);
    let error = typed_literal(fixture_prefix(&fixture), "").expect_err("literal over an unsafe Char.ofNat");
    assert!(error.to_string().contains(CANONICAL), "{error}");
}

#[test]
fn rollback_restores_the_package_verdict() {
    let mut input = Input::new(NonZeroUsize::MIN);
    let checkpoint = input.checkpoint().unwrap();
    input.read(canonical_fixture().as_bytes(), None).unwrap();
    input.rollback(checkpoint).unwrap();
    let error = input.read(noncanonical_fixture().as_bytes(), None).expect_err("verdict of a rolled-back package");
    assert!(error.to_string().contains(CANONICAL), "{error}");
}
