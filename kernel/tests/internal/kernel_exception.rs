use crate::{
    declaration::{Constructor, Declaration, Inductive, InductiveBlock, Safety, Signature},
    env::Hints,
    error::{Error, KernelException},
    parse::Input,
    term::{Expr, Name, Node},
};
use std::num::NonZeroUsize;

fn signature(name: Name, ty: Expr) -> Signature {
    Signature {
        name,
        params: vec![],
        ty,
    }
}
fn axiom(input: &mut Input, name: Name, ty: Expr) {
    input
        .declare(Declaration::Axiom {
            signature: signature(name, ty),
            unsafe_: false,
        })
        .unwrap();
}
fn constructor(name: Name, ty: Expr, fields: u32) -> Constructor {
    Constructor {
        signature: signature(name, ty),
        fields,
        unsafe_: false,
    }
}
fn inductive(
    input: &mut Input,
    name: Name,
    ty: Expr,
    params: u32,
    indices: u32,
    constructors: Vec<Constructor>,
) -> Result<(), Error> {
    input.declare(Declaration::Inductive(InductiveBlock {
        params,
        types: vec![Inductive {
            signature: signature(name, ty),
            indices,
            constructors,
            unsafe_: false,
        }],
    }))
}
fn definition(input: &mut Input, name: Name, ty: Expr, value: Expr) {
    input
        .declare(Declaration::Definition {
            signature: signature(name, ty),
            value,
            hints: Hints::Abbrev,
            safety: Safety::Safe,
        })
        .unwrap();
}
fn type0(input: &mut Input) -> Expr {
    let one = input.t.succ(0);
    input.t.node(Node::Sort(one))
}

/// ListN.mk : (l : List (ListN 0)) -> ListN (List.length (ListN 0) l).
/// Nested replacement changes the field to an auxiliary List, while length
/// still expects List (ListN 0), exactly the ListN diagnostic from Lean.
#[test]
fn listn_nested_application_exports_full_function_type_and_local_context() {
    listn_nested_error(false, false);
}

#[test]
fn listn_parameterized_nested_error_retains_original_field_binder() {
    listn_nested_error(true, false);
}

#[test]
fn listn_nested_error_retains_existing_constructor_field_origin() {
    listn_nested_error(true, true);
    listn_nested_error(false, true);
}

fn listn_nested_error(parameterized: bool, existing_constructor: bool) {
    let mut input = Input::new(NonZeroUsize::MIN);
    let ty = type0(&mut input);
    let nat = input.env.name("Nat");
    let zero = input.env.name("Nat.zero");
    let succ = input.env.name("Nat.succ");
    let nt = input.t.constant(nat, &[]);
    let st = input.t.node(Node::Pi(nt, nt));
    inductive(
        &mut input,
        nat,
        ty,
        0,
        0,
        vec![constructor(zero, nt, 0), constructor(succ, st, 1)],
    )
    .unwrap();
    let list = input.env.name("List");
    let nil = input.env.name("List.nil");
    let cons = input.env.name("List.cons");
    let lt = input.t.node(Node::Pi(ty, ty));
    let lf = input.t.constant(list, &[]);
    let b0 = input.t.node(Node::Bound(0));
    let b1 = input.t.node(Node::Bound(1));
    let b2 = input.t.node(Node::Bound(2));
    let l0 = input.t.app(lf, b0);
    let l1 = input.t.app(lf, b1);
    let l2 = input.t.app(lf, b2);
    let nilt = input.t.node(Node::Pi(ty, l0));
    let ct = input.t.node(Node::Pi(l1, l2));
    let ct = input.t.node(Node::Pi(b0, ct));
    let ct = input.t.node(Node::Pi(ty, ct));
    inductive(
        &mut input,
        list,
        lt,
        1,
        0,
        vec![constructor(nil, nilt, 0), constructor(cons, ct, 2)],
    )
    .unwrap();
    let length = input.env.name("List.length");
    let lengtht = input.t.node(Node::Pi(l0, nt));
    let lengtht = input.t.node(Node::Pi(ty, lengtht));
    axiom(&mut input, length, lengtht);
    let bad_slice = input.env.name("BadSlice");
    let bad_slice_mk = input.env.name("BadSlice.mk");
    let bad_slice_type = input.t.constant(bad_slice, &[]);
    if existing_constructor {
        let predicate = input.env.name("P");
        let predicate_type = input.t.node(Node::Pi(nt, ty));
        axiom(&mut input, predicate, predicate_type);
        let predicate = input.t.constant(predicate, &[]);
        let lengthf = input.t.constant(length, &[]);
        let lengthf = input.t.app(lengthf, b1);
        let lengthapp = input.t.app(lengthf, b0);
        let evidence = input.t.app(predicate, lengthapp);
        let result = input.t.app(bad_slice_type, b2);
        let ctor_type = input.t.node(Node::Pi(evidence, result));
        let ctor_type = input.t.node(Node::Pi(l0, ctor_type));
        let ctor_type = input.t.node(Node::Pi(ty, ctor_type));
        inductive(&mut input, bad_slice, lt, 1, 0,
            vec![constructor(bad_slice_mk, ctor_type, 2)]).unwrap();
    }
    input.flush().unwrap();
    let listn = input.env.name("ListN");
    let mk = input.env.name("ListN.mk");
    let familyt = input.t.node(Node::Pi(nt, ty));
    let familyt = if parameterized { input.t.node(Node::Pi(ty, familyt)) } else { familyt };
    let universe_params = if parameterized { vec![input.env.name("u")] } else { vec![] };
    let universe_levels = input.t.param_levels(&universe_params);
    let family = input.t.constant(listn, &universe_levels);
    let z = input.t.constant(zero, &[]);
    let family_outer = if parameterized { input.t.app(family, b0) } else { family };
    let family_inner = if parameterized { input.t.app(family, b1) } else { family };
    let element = input.t.app(family_outer, z);
    let inner_element = input.t.app(family_inner, z);
    let field = input.t.app(if existing_constructor { bad_slice_type } else { lf }, element);
    let lengthf = input.t.constant(length, &[]);
    let lengthf = input.t.app(lengthf, inner_element);
    let lengthapp = input.t.app(lengthf, b0);
    let result = input.t.app(family_inner, if existing_constructor { z } else { lengthapp });
    let field_binder = input.t.node(Node::Pi(field, result));
    let cty = if parameterized { input.t.node(Node::Pi(ty, field_binder)) } else { field_binder };
    let error = input.declare(Declaration::Inductive(InductiveBlock {
        params: u32::from(parameterized),
        types: vec![Inductive {
            signature: Signature { name: listn, params: universe_params.clone(), ty: familyt },
            indices: 1,
            constructors: vec![Constructor {
                signature: Signature { name: mk, params: universe_params.clone(), ty: cty },
                fields: 1,
                unsafe_: false,
            }],
            unsafe_: false,
        }],
    })).unwrap_err();
    let KernelException::AppTypeMismatch {
        app,
        fn_type,
        arg_type,
        lctx,
    } = error.exception()
    else {
        panic!("{error:?}: {error}")
    };
    let Node::App(f, arg) = input.t.unpack(*app) else {
        panic!("application payload")
    };
    let Node::App(head, _) = input.t.unpack(f) else {
        panic!("applied length")
    };
    assert!(matches!(input.t.unpack(head), Node::Const(n, _) if n == length));
    let Node::Pi(domain, codomain) = input.t.unpack(*fn_type) else {
        panic!("whole function type")
    };
    assert!(matches!(input.t.unpack(domain), Node::App(f, _) if f == lf));
    assert_eq!(codomain, nt);
    let (arg_head, _) = input.t.spine(*arg_type);
    let Node::Const(aux, _) = input.t.unpack(arg_head) else {
        panic!("auxiliary type")
    };
    // An earlier nested block's auxiliary took the first suffix.
    let expected = if existing_constructor { "_nested.List_2" } else { "_nested.List_1" };
    assert_eq!(&*input.env.names()[aux as usize], expected);
    // Checker locals retain their actual free-variable identities.
    match input.t.unpack(arg) {
        Node::Free(index) => {
            let local = lctx.locals.iter().find(|local| local.index == index).unwrap();
            assert_eq!(local.ty, if parameterized { input.t.app(arg_head, b0) } else { *arg_type });
            assert_eq!(local.binder, if existing_constructor { None } else { Some(field_binder) });
            assert_eq!(local.binder_origin, Some(if existing_constructor {
                (bad_slice_mk, 1)
            } else { (mk, u32::from(parameterized)) }));
        }
        Node::Bound(index) => {
            let local = &lctx.bound[lctx.bound.len() - 1 - index as usize];
            assert_eq!(local.ty, if parameterized { input.t.app(arg_head, b0) } else { *arg_type });
            assert_eq!(local.binder, if existing_constructor { None } else { Some(field_binder) });
            assert_eq!(local.binder_origin, Some(if existing_constructor {
                (bad_slice_mk, 1)
            } else { (mk, u32::from(parameterized)) }));
        }
        ref other => panic!("field local: {other:?}"),
    }
    let provisional = error.provisional_constants();
    let expected_names = if existing_constructor {
        let bad_aux = input.env.name("_nested.BadSlice_1");
        vec![listn, bad_aux, aux]
    } else { vec![listn, aux] };
    assert_eq!(provisional.iter().map(|d| d.name).collect::<Vec<_>>(), expected_names);
    assert_eq!(provisional[0].ty, familyt);
    assert!(provisional.iter().all(|d| d.params == universe_params));
    assert_eq!(provisional.last().unwrap().ty, input.env.decls().get(&aux).unwrap().ty);
    // This signature lets Lean print `List E2 → Nat` using its exception environment.
    let Node::App(_, element) = input.t.unpack(domain) else { unreachable!() };
    let (element_head, _) = input.t.spine(element);
    assert!(matches!(input.t.unpack(element_head), Node::Const(n, _) if n == listn));
    assert_eq!(error.exit_code(), 1);
    assert!(error.to_string().contains("application type mismatch"));
}

#[test]
fn worker_readback_handles_survive_parser_suffix_collisions_and_rollback() {
    let mut input = Input::new(NonZeroUsize::new(2).unwrap());
    let ty = type0(&mut input);
    let a = input.env.name("A");
    axiom(&mut input, a, ty);
    let at = input.t.constant(a, &[]);
    let b = input.env.name("B");
    axiom(&mut input, b, ty);
    let bt = input.t.constant(b, &[]);
    let x = input.env.name("x");
    axiom(&mut input, x, bt);
    let xt = input.t.constant(x, &[]);
    let f = input.env.name("f");
    let ft = input.t.node(Node::Pi(at, at));
    axiom(&mut input, f, ft);
    input.flush().unwrap();
    let checkpoint = input.checkpoint().unwrap();
    let fun = input.t.constant(f, &[]);
    let app = input.t.app(fun, xt);
    // A let forces the worker to read back syntax beyond the frozen prefix.
    let local = input.t.node(Node::Bound(0));
    let under_let = input.t.app(fun, local);
    let value = input.t.node(Node::Let(bt, xt, under_let));
    let bad = input.env.name("bad");
    definition(&mut input, bad, at, value);
    // Freeze starts checking asynchronously when the batch is large; in either
    // schedule parser-only syntax must not be mistaken for worker read-back.
    for _ in 0..20 {
        let old = input.t.node_len() as u32;
        input.t.node(Node::Bound(old + 100));
    }
    let error = input.flush().unwrap_err();
    let KernelException::AppTypeMismatch {
        app: actual,
        fn_type,
        arg_type,
        ..
    } = error.exception()
    else {
        panic!("{error:?}")
    };
    assert_eq!(*actual, app);
    assert_eq!(*fn_type, ft);
    assert_eq!(*arg_type, bt);
    let displayed = error.to_string();
    input.rollback(checkpoint).unwrap();
    assert_eq!(
        error.to_string(),
        displayed,
        "deferred CLI display owns its original syntax"
    );
}

#[test]
fn bound_context_and_whole_function_type_are_exported_without_rendering() {
    let mut input = Input::new(NonZeroUsize::MIN);
    let ty = type0(&mut input);
    let a = input.env.name("A");
    axiom(&mut input, a, ty);
    let at = input.t.constant(a, &[]);
    let f = input.env.name("f");
    let ft = input.t.node(Node::Pi(at, at));
    axiom(&mut input, f, ft);
    input.flush().unwrap();
    let fterm = input.t.constant(f, &[]);
    let b0 = input.t.node(Node::Bound(0));
    let bad_app = input.t.app(fterm, b0);
    let value = input.t.node(Node::Lam(ty, bad_app));
    let expected = input.t.node(Node::Pi(ty, at));
    let bad = input.env.name("bad");
    definition(&mut input, bad, expected, value);
    let error = input.flush().unwrap_err();
    let KernelException::AppTypeMismatch {
        lctx,
        app,
        fn_type,
        arg_type,
    } = error.exception()
    else {
        panic!("{error:?}")
    };
    assert_eq!(*app, bad_app);
    assert_eq!(*fn_type, ft);
    assert_eq!(*arg_type, ty);
    assert_eq!(lctx.bound.len(), 1);
    assert_eq!(lctx.bound[0].ty, ty);
    assert_eq!(lctx.bound[0].binder, Some(value));
    assert_eq!(
        error.to_string(),
        "bad: application type mismatch at (f b0): argument b0 expected Ok(\"A\") got Ok(\"Sort(1)\") (depth 1)"
    );
}

#[test]
fn declaration_and_expression_failures_keep_their_lean_payloads() {
    for case in 0..7 {
        let mut input = Input::new(NonZeroUsize::MIN);
        let ty = type0(&mut input);
        let prop = input.t.node(Node::Sort(0));
        let a = input.env.name("A");
        axiom(&mut input, a, ty);
        let at = input.t.constant(a, &[]);
        let x = input.env.name("x");
        axiom(&mut input, x, at);
        let xt = input.t.constant(x, &[]);
        input.flush().unwrap();
        let name = input.env.name("bad");
        let error = match case {
            0 => {
                axiom(&mut input, name, xt);
                input.flush().unwrap_err()
            }
            1 => {
                definition(&mut input, name, at, prop);
                input.flush().unwrap_err()
            }
            2 => {
                input
                    .declare(Declaration::Theorem {
                        signature: signature(name, ty),
                        value: prop,
                    })
                    .unwrap();
                input.flush().unwrap_err()
            }
            3 => {
                let bad = input.t.app(xt, xt);
                definition(&mut input, name, at, bad);
                input.flush().unwrap_err()
            }
            4 => {
                let body = input.t.node(Node::Bound(0));
                let bad = input.t.node(Node::Let(at, prop, body));
                definition(&mut input, name, at, bad);
                input.flush().unwrap_err()
            }
            5 => {
                let bad = input.t.node(Node::Proj(a, 0, xt));
                definition(&mut input, name, at, bad);
                input.flush().unwrap_err()
            }
            _ => {
                let bad = input.t.node(Node::Free(3));
                input
                    .declare(Declaration::Axiom {
                        signature: signature(name, bad),
                        unsafe_: false,
                    })
                    .unwrap_err()
            }
        };
        match (case, error.exception()) {
            (0, KernelException::TypeExpected { expr, .. }) => assert_eq!(*expr, xt),
            (
                1,
                KernelException::DeclTypeMismatch {
                    declaration:
                        Declaration::Definition {
                            signature, value, ..
                        },
                    given_type,
                },
            ) => {
                assert_eq!(signature.name, name);
                assert_eq!(*value, prop);
                assert_eq!(*given_type, ty);
            }
            (2, KernelException::ThmTypeIsNotProp { name: n, ty: t }) => {
                assert_eq!(*n, name);
                assert_eq!(*t, ty);
            }
            (3, KernelException::FunExpected { expr, .. }) => {
                assert_eq!(input.t.unpack(*expr), Node::App(xt, xt))
            }
            (
                4,
                KernelException::LetTypeMismatch {
                    binder,
                    given_type,
                    expected_type,
                    ..
                },
            ) => {
                assert!(matches!(input.t.unpack(*binder), Node::Let(t, v, _) if t == at && v == prop));
                assert_eq!(*given_type, ty);
                assert_eq!(*expected_type, at);
            }
            (5, KernelException::InvalidProj { proj, .. }) => assert!(
                matches!(input.t.unpack(*proj), Node::Proj(n,0,t) if n == a && t == xt)
            ),
            (6, KernelException::DeclHasFVars { name: n, expr }) => {
                assert_eq!(*n, name);
                assert!(matches!(input.t.unpack(*expr), Node::Free(3)));
            }
            _ => panic!("case {case}: {error:?}"),
        }
        assert_eq!(error.exit_code(), 1);
    }
}

#[test]
fn names_and_exit_classes_are_structured_without_changing_cli_text() {
    let mut input = Input::new(NonZeroUsize::MIN);
    let missing = input.env.name("missing");
    let error = input.env.get(missing).unwrap_err();
    assert!(
        matches!(error.exception(), KernelException::UnknownConstant { name } if *name == missing)
    );
    assert_eq!(error.to_string(), "unknown constant missing");
    let ty = type0(&mut input);
    axiom(&mut input, missing, ty);
    input.flush().unwrap();
    let prop = input.t.node(Node::Sort(0));
    let error = input
        .declare(Declaration::Axiom {
            signature: signature(missing, prop),
            unsafe_: false,
        })
        .unwrap_err();
    assert!(
        matches!(error.exception(), KernelException::AlreadyDeclared { name } if *name == missing)
    );
    assert_eq!(error.to_string(), "conflicting duplicate declaration");
    let unsupported = Error::Unsupported("unsupported feature".into());
    assert_eq!(unsupported.exit_code(), 2);
    assert!(
        matches!(unsupported.exception(), KernelException::Other(message) if message == "unsupported feature")
    );
    let internal = Error::Internal("cannot create checker thread: resource unavailable".into());
    assert_eq!(internal.exit_code(), 3);
    assert!(
        matches!(internal.exception(), KernelException::Other(message) if message == "cannot create checker thread: resource unavailable")
    );
}

#[test]
fn ndjson_exports_the_same_structured_expression_failures() {
    let source = br#"{"meta":{"format":{"version":"3.1.0"}}}
{"in":1,"str":{"pre":0,"str":"Bad"}}
{"ie":0,"sort":0}
{"ie":1,"app":{"fn":0,"arg":0}}
{"axiom":{"name":1,"levelParams":[],"type":1,"isUnsafe":false}}
"#;
    let mut input = Input::new(NonZeroUsize::MIN);
    let error = input.read(&source[..], None).unwrap_err();
    let KernelException::FunExpected { expr, .. } = error.exception() else {
        panic!("{error:?}")
    };
    let Node::App(f, arg) = input.t.unpack(*expr) else {
        panic!("attempted application")
    };
    assert_eq!(input.t.unpack(f), Node::Sort(0));
    assert_eq!(arg, f);
    assert_eq!(error.to_string(), "Bad: function type expected");
}

#[test]
fn mismatch_identifies_the_failing_application_prefix() {
    let mut input = Input::new(NonZeroUsize::MIN);
    let ty = type0(&mut input);
    let a = input.env.name("A");
    axiom(&mut input, a, ty);
    let at = input.t.constant(a, &[]);
    let x = input.env.name("x");
    axiom(&mut input, x, at);
    let xt = input.t.constant(x, &[]);
    let f = input.env.name("f");
    let tail = input.t.node(Node::Pi(at, at));
    let ft = input.t.node(Node::Pi(at, tail));
    axiom(&mut input, f, ft);
    input.flush().unwrap();
    let fun = input.t.constant(f, &[]);
    let prop = input.t.node(Node::Sort(0));
    let prefix = input.t.app(fun, prop);
    let app = input.t.app(prefix, xt);
    let name = input.env.name("bad");
    definition(&mut input, name, at, app);
    let error = input.flush().unwrap_err();
    let KernelException::AppTypeMismatch {
        app,
        fn_type,
        arg_type,
        ..
    } = error.exception()
    else {
        panic!("{error:?}")
    };
    assert_eq!(*app, prefix);
    assert_eq!(*fn_type, ft);
    assert_eq!(*arg_type, ty);
}

#[test]
fn pi_body_failure_retains_its_source_binder() {
    let mut input = Input::new(NonZeroUsize::MIN);
    let ty = type0(&mut input);
    let a = input.env.name("A");
    axiom(&mut input, a, ty);
    let at = input.t.constant(a, &[]);
    let f = input.env.name("f");
    let ft = input.t.node(Node::Pi(at, at));
    axiom(&mut input, f, ft);
    input.flush().unwrap();
    let function = input.t.constant(f, &[]);
    let argument = input.t.node(Node::Bound(0));
    let app = input.t.app(function, argument);
    let binder = input.t.node(Node::Pi(ty, app));
    let bad = input.env.name("bad");
    axiom(&mut input, bad, binder);
    let error = input.flush().unwrap_err();
    let KernelException::AppTypeMismatch { lctx, .. } = error.exception() else {
        panic!("{error:?}")
    };
    assert_eq!(lctx.bound.len(), 1);
    assert_eq!(lctx.bound[0].binder, Some(binder));
}

fn assert_other(error: Error, expected: &str) {
    assert!(matches!(error.exception(), KernelException::Other(message) if message == expected), "{error:?}");
    assert!(error.to_string().ends_with(expected), "{error}");
}

#[test]
fn listn_invalid_occurrence_has_leans_constructor_and_argument_text_on_both_paths() {
    let expected = "arg #1 of 'Aeneas.Data.ListN.Test.E3.V' contains a non valid occurrence of the datatypes being declared";
    let mut input = Input::new(NonZeroUsize::MIN);
    let ty = type0(&mut input);
    let former = input.t.node(Node::Pi(ty, ty));
    let name = input.env.name("Aeneas.Data.ListN.Test.E3");
    let ctor = input.env.str_name(name, "V");
    let family = input.t.constant(name, &[]);
    let prop = input.t.node(Node::Sort(0));
    let result = input.t.app(family, prop);
    let field = input.t.app(family, result);
    let ctor_type = input.t.node(Node::Pi(field, result));
    assert_other(inductive(&mut input, name, former, 0, 1,
        vec![constructor(ctor, ctor_type, 1)]).unwrap_err(), expected);

    let source = r#"{"meta":{"format":{"version":"3.1.0"}}}
{"in":3,"str":{"pre":0,"str":"Aeneas"}}
{"in":4,"str":{"pre":3,"str":"Data"}}
{"in":5,"str":{"pre":4,"str":"ListN"}}
{"in":6,"str":{"pre":5,"str":"Test"}}
{"in":1,"str":{"pre":6,"str":"E3"}}
{"in":2,"str":{"pre":1,"str":"V"}}
{"il":1,"succ":0}
{"ie":0,"sort":1}
{"ie":1,"forallE":{"name":0,"type":0,"body":0,"binderInfo":"default"}}
{"ie":2,"const":{"name":1,"us":[]}}
{"ie":3,"sort":0}
{"ie":4,"app":{"fn":2,"arg":3}}
{"ie":5,"app":{"fn":2,"arg":4}}
{"ie":6,"forallE":{"name":0,"type":5,"body":4,"binderInfo":"default"}}
{"inductive":{"types":[{"name":1,"levelParams":[],"type":1,"numParams":0,"numIndices":1,"all":[1],"ctors":[2],"numNested":0,"isRec":true,"isUnsafe":false,"isReflexive":false}],"ctors":[{"name":2,"levelParams":[],"type":6,"induct":1,"cidx":0,"numParams":0,"numFields":1,"isUnsafe":false}],"recs":[]}}
"#;
    let mut input = Input::new(NonZeroUsize::MIN);
    assert_other(input.read(source.as_bytes(), None).unwrap_err(), expected);
}

#[test]
fn negative_occurrence_numbers_parameters_in_the_constructor_telescope() {
    let mut input = Input::new(NonZeroUsize::MIN);
    let ty = type0(&mut input);
    let former = input.t.node(Node::Pi(ty, ty));
    let name = input.env.name("Negative");
    let ctor = input.env.str_name(name, "mk");
    let family = input.t.constant(name, &[]);
    let b0 = input.t.node(Node::Bound(0));
    let b1 = input.t.node(Node::Bound(1));
    let instance = input.t.app(family, b0);
    let negative = input.t.node(Node::Pi(instance, b1));
    let result = input.t.app(family, b1);
    let fields = input.t.node(Node::Pi(negative, result));
    let ctor_type = input.t.node(Node::Pi(ty, fields));
    assert_other(inductive(&mut input, name, former, 1, 0,
        vec![constructor(ctor, ctor_type, 1)]).unwrap_err(),
        "arg #2 of 'Negative.mk' has a non positive occurrence of the datatypes being declared");
}

#[test]
fn constructor_universe_and_return_type_errors_use_leans_names() {
    let mut input = Input::new(NonZeroUsize::MIN);
    let ty = type0(&mut input);
    let name = input.env.name("TooLarge");
    let ctor = input.env.str_name(name, "mk");
    let family = input.t.constant(name, &[]);
    let ctor_type = input.t.node(Node::Pi(ty, family));
    assert_other(inductive(&mut input, name, ty, 0, 0,
        vec![constructor(ctor, ctor_type, 1)]).unwrap_err(),
        "universe level of type_of(arg #1) of 'TooLarge.mk' is too big for the corresponding inductive datatype");

    let mut input = Input::new(NonZeroUsize::MIN);
    let ty = type0(&mut input);
    let prop = input.t.node(Node::Sort(0));
    let name = input.env.name("BadReturn");
    let ctor = input.env.str_name(name, "mk");
    assert_other(inductive(&mut input, name, ty, 0, 0,
        vec![constructor(ctor, prop, 0)]).unwrap_err(),
        "invalid return type for 'BadReturn.mk'");
}

#[test]
fn declaration_validation_other_payloads_have_leans_exact_text() {
    let mut input = Input::new(NonZeroUsize::MIN);
    let u = input.env.name("u");
    let level = input.t.level(crate::term::Univ::Param(u));
    let sort = input.t.node(Node::Sort(level));
    let name = input.env.name("Undefined");
    let checkpoint = input.checkpoint().unwrap();
    assert_other(input.declare(Declaration::Axiom {
        signature: signature(name, sort), unsafe_: true,
    }).unwrap_err(), "invalid reference to undefined universe level parameter 'u'");
    input.rollback(checkpoint).unwrap();
    let name = input.env.name("Duplicate");
    let checkpoint = input.checkpoint().unwrap();
    assert_other(input.declare(Declaration::Axiom {
        signature: Signature { name, params: vec![u, u], ty: sort }, unsafe_: true,
    }).unwrap_err(), "failed to add declaration to environment, duplicate universe level parameter: 'u'");
    input.rollback(checkpoint).unwrap();
    let poly = input.env.name("Poly");
    input.declare(Declaration::Axiom {
        signature: Signature { name: poly, params: vec![u], ty: sort }, unsafe_: true,
    }).unwrap();
    let usage = input.t.constant(poly, &[]);
    let name = input.env.name("Arity");
    assert_other(input.declare(Declaration::Axiom {
        signature: signature(name, usage), unsafe_: true,
    }).unwrap_err(), "incorrect number of universe levels parameters for 'Poly', #1 expected, #0 provided");

    for partial in [false, true] {
        let mut input = Input::new(NonZeroUsize::MIN);
        let ty = type0(&mut input);
        let flag = input.env.name("Flagged");
        if partial {
            let prop = input.t.node(Node::Sort(0));
            input.declare(Declaration::Definition {
                signature: signature(flag, ty), value: prop, hints: Hints::Abbrev, safety: Safety::Partial,
            }).unwrap();
        } else {
            input.declare(Declaration::Axiom { signature: signature(flag, ty), unsafe_: true }).unwrap();
        }
        let name = input.env.name("Safe");
        let value = input.t.constant(flag, &[]);
        definition(&mut input, name, ty, value);
        let expected = if partial {
            "invalid declaration, safe declaration must not contain partial declaration 'Flagged'"
        } else {
            "invalid declaration, it uses unsafe declaration 'Flagged'"
        };
        assert_other(input.flush().unwrap_err(), expected);
    }
}

/// A partial definition must not use an unsafe declaration, also as the structure a projection is of.
#[test]
fn partial_definitions_reject_projections_of_unsafe_structures() {
    let mut input = Input::new(NonZeroUsize::MIN);
    let ty = type0(&mut input);
    let prop = input.t.node(Node::Sort(0));
    let [owner, mk, field] = ["U", "U.mk", "field"].map(|n| input.env.name(n));
    let former = input.t.constant(owner, &[]);
    let ctor_ty = input.t.node(Node::Pi(prop, former));
    input.declare(Declaration::Inductive(InductiveBlock { params: 0, types: vec![Inductive {
        signature: signature(owner, ty), indices: 0, unsafe_: true,
        constructors: vec![Constructor { unsafe_: true, ..constructor(mk, ctor_ty, 1) }],
    }] })).unwrap();
    input.flush().unwrap();
    let value = input.t.node(Node::Proj(owner, 0, prop));
    let error = input.declare(Declaration::Definition {
        signature: signature(field, ty), value, hints: Hints::Abbrev, safety: Safety::Partial,
    }).unwrap_err();
    assert_other(error, "invalid declaration, it uses unsafe declaration 'U'");
}

#[test]
fn safe_declarations_reject_undefined_universes_at_declare() {
    let mut input = Input::new(NonZeroUsize::MIN);
    let u = input.env.name("u");
    let level = input.t.level(crate::term::Univ::Param(u));
    let sort = input.t.node(Node::Sort(level));
    let name = input.env.name("Bad");
    let checkpoint = input.checkpoint().unwrap();
    assert_other(input.declare(Declaration::Axiom {
        signature: signature(name, sort), unsafe_: false,
    }).unwrap_err(), "invalid reference to undefined universe level parameter 'u'");
    input.rollback(checkpoint).unwrap();
    let ty = type0(&mut input);
    let name = input.env.name("BadBody");
    let checkpoint = input.checkpoint().unwrap();
    assert_other(input.declare(Declaration::Definition {
        signature: signature(name, ty), value: sort, hints: Hints::Abbrev, safety: Safety::Safe,
    }).unwrap_err(), "invalid reference to undefined universe level parameter 'u'");
    input.rollback(checkpoint).unwrap();
    let prop = input.t.node(Node::Sort(0));
    let name = input.env.name("Good");
    definition(&mut input, name, ty, prop);
    input.flush().unwrap();
}
