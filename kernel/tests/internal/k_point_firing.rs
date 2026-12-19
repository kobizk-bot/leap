use crate::{
    check::Checker,
    declaration::{Constructor, Declaration, Inductive, InductiveBlock, Safety, Signature},
    env::{Hints, Kind},
    nbe::Store,
    parse::Input,
    term::{Expr, Name, Node, universe_args},
};
use std::num::NonZeroUsize;

fn signature(name: Name, ty: Expr) -> Signature {
    Signature {
        name,
        params: vec![],
        ty,
    }
}

fn constant(input: &mut Input, name: Name, levels: &[u32]) -> Expr {
    input.t.node(Node::Const(name, universe_args(levels)))
}

fn proposition(input: &mut Input, family: Name, constructors: &[Name]) -> Expr {
    let prop = input.t.node(Node::Sort(0));
    let ty = constant(input, family, &[]);
    input
        .declare(Declaration::Inductive(InductiveBlock {
            params: 0,
            types: vec![Inductive {
                signature: signature(family, prop),
                indices: 0,
                constructors: constructors
                    .iter()
                    .map(|&name| Constructor {
                        signature: signature(name, ty),
                        fields: 0,
                        unsafe_: false,
                    })
                    .collect(),
                unsafe_: false,
            }],
        }))
        .unwrap();
    ty
}

fn apps(input: &mut Input, head: Expr, args: &[Expr]) -> Expr {
    args.iter()
        .fold(head, |f, &a| input.t.node(Node::App(f, a)))
}

#[test]
fn point_k_firing_as_the_major_of_a_non_k_recursor() {
    let mut input = Input::new(NonZeroUsize::MIN);
    let one = input.env.str_name(0, "KPointOne");
    let one_mk = input.env.str_name(one, "mk");
    let one_ty = proposition(&mut input, one, &[one_mk]);
    let proof_name = input.env.str_name(one, "proof");
    let one_value = constant(&mut input, one_mk, &[]);
    input
        .declare(Declaration::Theorem {
            signature: signature(proof_name, one_ty),
            value: one_value,
        })
        .unwrap();
    let proof = constant(&mut input, proof_name, &[]);

    let two = input.env.str_name(0, "KPointTwo");
    let left = input.env.str_name(two, "left");
    let right = input.env.str_name(two, "right");
    let two_ty = proposition(&mut input, two, &[left, right]);
    input.flush().unwrap();

    let k_rec = input.env.str_name(one, "rec");
    let k_decl = input.env.get(k_rec).unwrap();
    assert!(matches!(k_decl.kind, Kind::Recursor { k: true, .. }));
    let k_levels = vec![0; k_decl.params.len()];
    let k_head = constant(&mut input, k_rec, &k_levels);
    let k_motive = input.t.node(Node::Lam(one_ty, two_ty));
    let left_value = constant(&mut input, left, &[]);
    let partial = apps(&mut input, k_head, &[k_motive, left_value]);
    let inner = input.t.node(Node::App(partial, proof));
    let partial_type = input.t.node(Node::Pi(one_ty, two_ty));
    let bound = input.t.node(Node::Bound(0));
    let captured_call = input.t.node(Node::App(bound, proof));
    let through_let = input
        .t
        .node(Node::Let(partial_type, partial, captured_call));

    let function_motive = input.t.node(Node::Lam(one_ty, partial_type));
    let function_minor = input.t.node(Node::Lam(one_ty, left_value));
    let oversaturated = apps(
        &mut input,
        k_head,
        &[function_motive, function_minor, proof, proof],
    );

    let rec = input.env.str_name(two, "rec");
    let rec_decl = input.env.get(rec).unwrap();
    assert!(matches!(rec_decl.kind, Kind::Recursor { k: false, .. }));
    let rec_levels = vec![0; rec_decl.params.len()];
    let head = constant(&mut input, rec, &rec_levels);
    let motive = input.t.node(Node::Lam(two_ty, one_ty));
    let outer = apps(&mut input, head, &[motive, one_value, proof, inner]);

    let checked = input.env.str_name(0, "kPointChecked");
    input
        .declare(Declaration::Definition {
            signature: signature(checked, one_ty),
            value: outer,
            hints: Hints::Abbrev,
            safety: Safety::Safe,
        })
        .unwrap();
    let let_outer = apps(&mut input, head, &[motive, one_value, proof, through_let]);
    let checked_let = input.env.str_name(0, "kPointCheckedLet");
    input
        .declare(Declaration::Definition {
            signature: signature(checked_let, one_ty),
            value: let_outer,
            hints: Hints::Abbrev,
            safety: Safety::Safe,
        })
        .unwrap();
    let oversaturated_outer = apps(&mut input, head, &[motive, one_value, proof, oversaturated]);
    let checked_oversaturated = input.env.str_name(0, "kPointCheckedOversaturated");
    input
        .declare(Declaration::Definition {
            signature: signature(checked_oversaturated, one_ty),
            value: oversaturated_outer,
            hints: Hints::Abbrev,
            safety: Safety::Safe,
        })
        .unwrap();
    input.flush().unwrap();

    let mut checker = Checker::new(
        crate::limits::Config::DEFAULT,
        std::mem::take(&mut input.t),
        &input.env,
        &crate::synthetic::Context::LIVE,
        Store::default(),
        vec![],
    );
    assert_eq!(checker.reduce(proof).unwrap(), proof);
    assert_eq!(checker.reduce(inner).unwrap(), left_value);
    assert_eq!(checker.reduce(outer).unwrap(), one_value);
    assert_eq!(checker.reduce(through_let).unwrap(), left_value);
    assert_eq!(checker.reduce(let_outer).unwrap(), one_value);
    assert_eq!(checker.reduce(oversaturated).unwrap(), left_value);
    assert_eq!(checker.reduce(oversaturated_outer).unwrap(), one_value);
}
