//! A literal whose expansion would mention the block being declared, or that
//! rests on a noncanonical String package, is rejected at declaration entry.
use crate::{
    declaration::{Constructor, Declaration, Inductive, InductiveBlock, Signature},
    parse::Input,
    term::Node,
};
use std::{num::NonZeroUsize, sync::Arc};

fn definition(input: &mut Input, name: u32, params: Vec<u32>, ty: u32, value: u32) {
    input
        .declare(Declaration::Definition {
            signature: Signature { name, params, ty },
            value,
            hints: crate::env::Hints::Abbrev,
            safety: crate::declaration::Safety::Safe,
        })
        .unwrap();
}

fn literal_block(recursive: bool) -> Result<(), crate::error::Error> {
    let mut input = Input::new(NonZeroUsize::MIN);
    let one = input.t.succ(0);
    let two = input.t.succ(one);
    let type0 = input.t.node(Node::Sort(one));
    let type1 = input.t.node(Node::Sort(two));
    let prop = input.t.node(Node::Sort(0));
    let bound = input.t.node(Node::Bound(0));
    let string = input.env.str_name(0, "String");
    definition(&mut input, string, vec![], type1, type0);
    let of_list = input.env.str_name(string, "ofList");
    let identity_type = input.t.node(Node::Pi(type0, type0));
    let identity_value = input.t.node(Node::Lam(type0, bound));
    definition(&mut input, of_list, vec![], identity_type, identity_value);
    let list = input.env.str_name(0, "List");
    let nil = input.env.str_name(list, "nil");
    let cons = input.env.str_name(list, "cons");
    let u = input.env.str_name(0, "u");
    let level = input.t.level(crate::term::Univ::Param(u));
    let successor = input.t.succ(level);
    let universe = input.t.node(Node::Sort(successor));
    let nil_type = input.t.node(Node::Pi(universe, universe));
    let nil_value = input.t.node(Node::Lam(universe, bound));
    definition(&mut input, nil, vec![u], nil_type, nil_value);
    definition(&mut input, cons, vec![u], type1, type0);
    let char_ = input.env.str_name(0, "Char");
    let of_nat = input.env.str_name(char_, "ofNat");
    definition(&mut input, of_nat, vec![], type1, type0);
    let nat = input.env.str_name(0, "Nat");
    let zero = input.env.str_name(nat, "zero");
    let succ = input.env.str_name(nat, "succ");
    let nat_type = input.t.constant(nat, &[]);
    let successor_type = input.t.node(Node::Pi(nat_type, nat_type));
    input
        .declare(Declaration::Inductive(InductiveBlock {
            params: 0,
            types: vec![Inductive {
                signature: Signature {
                    name: nat,
                    params: vec![],
                    ty: type0,
                },
                indices: 0,
                constructors: vec![
                    Constructor {
                        signature: Signature {
                            name: zero,
                            params: vec![],
                            ty: nat_type,
                        },
                        fields: 0,
                        unsafe_: false,
                    },
                    Constructor {
                        signature: Signature {
                            name: succ,
                            params: vec![],
                            ty: successor_type,
                        },
                        fields: 1,
                        unsafe_: false,
                    },
                ],
                unsafe_: false,
            }],
        }))
        .unwrap();
    let empty = input.env.str_name(0, "Empty");
    input
        .declare(Declaration::Inductive(InductiveBlock {
            params: 0,
            types: vec![Inductive {
                signature: Signature {
                    name: empty,
                    params: vec![],
                    ty: prop,
                },
                indices: 0,
                constructors: vec![],
                unsafe_: false,
            }],
        }))
        .unwrap();
    input.flush().unwrap();
    let literal = input.t.node(Node::Str(Arc::new(String::new())));
    let empty_type = input.t.constant(empty, &[]);
    let negative = input.t.node(Node::Pi(literal, empty_type));
    let family_name = if recursive {
        char_
    } else {
        definition(&mut input, char_, vec![], type0, nat_type);
        input.env.str_name(0, "Safe")
    };
    let family = input.t.constant(family_name, &[]);
    let mk = input.env.str_name(family_name, "mk");
    let constructor_type = input.t.node(Node::Pi(negative, family));
    input.declare(Declaration::Inductive(InductiveBlock {
        params: 0,
        types: vec![Inductive {
            signature: Signature {
                name: family_name,
                params: vec![],
                ty: type0,
            },
            indices: 0,
            constructors: vec![Constructor {
                signature: Signature {
                    name: mk,
                    params: vec![],
                    ty: constructor_type,
                },
                fields: 1,
                unsafe_: false,
            }],
            unsafe_: false,
        }],
    }))
}

#[test]
fn empty_string_expansion_cannot_hide_negative_recursion() {
    // Expands to Char. With a negative Char constructor, diagonalization
    // through Char.rec would produce a closed inhabitant of Empty. The block
    // declares Char, so the literal's support is not yet declared.
    let error = literal_block(true).unwrap_err();
    assert!(error.to_string().contains("unknown constant Char"), "{error}");
}

#[test]
fn unrelated_string_alias_rejects_a_constructor_field_literal() {
    // The literal's support names include `List`, which this prefix lacks.
    let error = literal_block(false).unwrap_err();
    assert!(error.to_string().contains("unknown constant List"), "{error}");
}

#[test]
fn ndjson_rejects_the_same_hidden_negative_block() {
    let mut input = Input::new(NonZeroUsize::MIN);
    let error = input
        .read(
            crate::fixtures::text!("tests/inductive-literal-negative").as_bytes(),
            None,
        )
        .unwrap_err();
    assert!(error.to_string().contains("unknown constant Char"), "{error}");
}
