use super::*;
use crate::{check::Checker, env::Kind, ingest::Record, json::Document, nbe::Store, term::*};
use std::num::NonZeroUsize;

const PREFIX: &str = r#"{"meta":{"format":{"version":"3.1.0"}}}
{"in":1,"str":{"pre":0,"str":"D"}}
{"in":2,"str":{"pre":0,"str":"u"}}
{"il":1,"succ":0}
{"il":2,"param":2}
{"ie":0,"sort":0}
{"ie":1,"sort":1}
{"ie":2,"bvar":0}
{"ie":3,"bvar":1}
{"ie":4,"forallE":{"name":0,"type":2,"body":3,"binderInfo":"default"}}
{"ie":5,"forallE":{"name":0,"type":0,"body":4,"binderInfo":"default"}}
{"ie":6,"lam":{"name":0,"type":2,"body":2,"binderInfo":"default"}}
{"ie":7,"lam":{"name":0,"type":0,"body":6,"binderInfo":"default"}}
{"ie":8,"const":{"name":1,"us":[]}}
{"ie":9,"sort":2}
"#;

fn input() -> Input {
    Input::new(NonZeroUsize::MIN)
}
fn expr(input: &Input, index: u32) -> Expr {
    let mut doc = Document::default();
    let text = index.to_string();
    input.expr(doc.parse(&text).unwrap()).unwrap()
}
fn signature(input: &Input, ty: u32) -> Signature {
    Signature {
        name: input.env.name_map()["D"],
        params: vec![],
        ty: expr(input, ty),
    }
}
fn verdict(input: &mut Input, result: Result<()>) -> (i32, String) {
    match result.and_then(|()| input.flush()) {
        Ok(()) => (0, String::new()),
        Err(e) => (e.exit_code(), e.to_string()),
    }
}
fn differential(json: &str, declaration: impl FnOnce(&Input) -> Declaration) {
    let (mut ndjson, mut typed) = (input(), input());
    ndjson.read(PREFIX.as_bytes(), None).unwrap();
    typed.read(PREFIX.as_bytes(), None).unwrap();
    let declaration = declaration(&typed);
    let mut doc = Document::default();
    let a = ndjson.record(doc.parse(json).unwrap());
    let b = typed.declare(declaration);
    assert_eq!(verdict(&mut ndjson, a), verdict(&mut typed, b), "{json}");
    assert_eq!(ndjson.count, typed.count);
}

#[test]
fn plain_declarations_match_ndjson_verdicts_and_errors() {
    for unsafe_ in [false, true] {
        for ty in [0, 2, 9] {
            let json = format!(
                r#"{{"axiom":{{"name":1,"levelParams":[],"type":{ty},"isUnsafe":{unsafe_}}}}}"#
            );
            differential(&json, |i| Declaration::Axiom {
                signature: signature(i, ty),
                unsafe_,
            });
        }
        for (ty, value) in [(1, 0), (0, 1), (1, 2), (1, 8)] {
            let json = format!(
                r#"{{"opaque":{{"name":1,"levelParams":[],"type":{ty},"value":{value},"isUnsafe":{unsafe_},"all":[1]}}}}"#
            );
            differential(&json, |i| Declaration::Opaque {
                signature: signature(i, ty),
                value: expr(i, value),
                unsafe_,
            });
        }
    }
    for (hints, text) in [
        (Hints::Abbrev, "\"abbrev\""),
        (Hints::Opaque, "\"opaque\""),
        (Hints::Regular(u32::MAX), "{\"regular\":4294967295}"),
    ] {
        for (safety, name) in [
            (Safety::Safe, "safe"),
            (Safety::Unsafe, "unsafe"),
            (Safety::Partial, "partial"),
        ] {
            for (ty, value) in [(1, 0), (0, 1), (1, 2), (1, 8)] {
                let json = format!(
                    r#"{{"def":{{"name":1,"levelParams":[],"type":{ty},"value":{value},"hints":{text},"safety":"{name}","all":[1]}}}}"#
                );
                differential(&json, |i| Declaration::Definition {
                    signature: signature(i, ty),
                    value: expr(i, value),
                    hints,
                    safety,
                });
            }
        }
    }
    for (ty, value) in [(5, 7), (0, 0), (5, 2), (5, 8)] {
        let json = format!(
            r#"{{"thm":{{"name":1,"levelParams":[],"type":{ty},"value":{value},"all":[1]}}}}"#
        );
        differential(&json, |i| Declaration::Theorem {
            signature: signature(i, ty),
            value: expr(i, value),
        });
    }
    differential(
        r#"{"axiom":{"name":1,"levelParams":[2,2],"type":0,"isUnsafe":false}}"#,
        |i| {
            let mut signature = signature(i, 0);
            let u = i.env.name_map()["u"];
            signature.params = vec![u, u];
            Declaration::Axiom {
                signature,
                unsafe_: false,
            }
        },
    );
}

fn uninterpreted(input: &Input, variant: usize, ty: u32, value: u32) -> (Declaration, String) {
    let signature = signature(input, ty);
    match variant {
        0 => (
            Declaration::Axiom {
                signature,
                unsafe_: true,
            },
            format!(r#"{{"axiom":{{"name":1,"levelParams":[],"type":{ty},"isUnsafe":true}}}}"#),
        ),
        1 => (
            Declaration::Opaque {
                signature,
                value: expr(input, value),
                unsafe_: true,
            },
            format!(
                r#"{{"opaque":{{"name":1,"levelParams":[],"type":{ty},"value":{value},"isUnsafe":true,"all":[1]}}}}"#
            ),
        ),
        _ => {
            let (safety, label) = if variant == 2 {
                (Safety::Unsafe, "unsafe")
            } else {
                (Safety::Partial, "partial")
            };
            (
                Declaration::Definition {
                    signature,
                    value: expr(input, value),
                    hints: Hints::Abbrev,
                    safety,
                },
                format!(
                    r#"{{"def":{{"name":1,"levelParams":[],"type":{ty},"value":{value},"hints":"abbrev","safety":"{label}","all":[1]}}}}"#
                ),
            )
        }
    }
}

#[test]
fn unsafe_and_partial_plain_entries_skip_typing_but_reject_safe_uses() {
    for variant in 0..4 {
        for ndjson in [false, true] {
            let mut i = input();
            i.read(PREFIX.as_bytes(), None).unwrap();
            // Type is Prop, but value is Type: accepting this body requires
            // skipping typing rather than merely relaxing the use guard.
            let (declaration, record) = uninterpreted(&i, variant, 0, 1);
            if ndjson {
                i.read(
                    format!("{{\"meta\":{{\"format\":{{\"version\":\"3.1.0\"}}}}}}\n{record}\n")
                        .as_bytes(),
                    None,
                )
                .unwrap();
            } else {
                i.declare(declaration.clone()).unwrap();
            }
            i.flush().unwrap();
            assert_eq!(i.count, 1);
            let d = i.env.get(i.env.name_map()["D"]).unwrap();
            assert_eq!((d.unsafe_, d.partial), (variant != 3, variant == 3));
            i.declare(declaration).unwrap();
            assert_eq!(i.count, 1, "identical uninterpreted entries are no-ops");
            let constant = expr(&i, 8);
            let mut ck = Checker::new(crate::limits::Config::DEFAULT, std::mem::take(&mut i.t), &i.env, &crate::synthetic::Context::LIVE, Store::default(), vec![]);
            assert_eq!(
                ck.whnf(constant).unwrap(),
                constant,
                "flagged bodies are inert"
            );
            assert!(
                ck.infer(constant, true)
                    .unwrap_err()
                    .to_string()
                    .contains(if variant == 3 { "partial declaration" } else { "unsafe declaration" })
            );
            let (terms, _) = ck.en.into_parts();
            i.t = terms;
            let safe_name = i.env.str_name(0, "SafeUse");
            if ndjson {
                let text = format!(
                    r#"{{"meta":{{"format":{{"version":"3.1.0"}}}}}}
{{"in":3,"str":{{"pre":0,"str":"SafeUse"}}}}
{{"def":{{"name":3,"levelParams":[],"type":0,"value":8,"hints":"abbrev","safety":"safe","all":[3]}}}}
"#
                );
                assert!(
                    i.read(text.as_bytes(), None)
                        .unwrap_err()
                        .to_string()
                        .contains(if variant == 3 { "partial declaration" } else { "unsafe declaration" })
                );
            } else {
                i.declare(Declaration::Definition {
                    signature: sig(safe_name, &[], expr(&i, 0)),
                    value: constant,
                    hints: Hints::Abbrev,
                    safety: Safety::Safe,
                })
                .unwrap();
                assert!(
                    i.flush()
                        .unwrap_err()
                        .to_string()
                        .contains(if variant == 3 { "partial declaration" } else { "unsafe declaration" })
                );
            }
        }
    }
}

#[test]
fn uninterpreted_entries_validate_syntax_universes_and_dependency_scope_on_both_paths() {
    for variant in 0..4 {
        for (ty, value, error) in [
            (2, 0, "loose bound variables"),
            (9, 0, "undefined universe level parameter"),
            (8, 0, "unknown constant"),
            (0, 2, "loose bound variables"),
            (0, 9, "undefined universe level parameter"),
        ] {
            if variant == 0 && ty == 0 {
                continue;
            }
            for ndjson in [false, true] {
                let mut i = input();
                i.read(PREFIX.as_bytes(), None).unwrap();
                let (declaration, record) = uninterpreted(&i, variant, ty, value);
                let result = if ndjson {
                    i.read(
                        format!(
                            "{{\"meta\":{{\"format\":{{\"version\":\"3.1.0\"}}}}}}\n{record}\n"
                        )
                        .as_bytes(),
                        None,
                    )
                } else {
                    i.declare(declaration)
                };
                assert!(result.unwrap_err().to_string().contains(error));
                assert_eq!(i.count, 0);
                assert_eq!(i.env.decls().len(), 0);
            }
        }
    }
    let mut i = input();
    i.read(PREFIX.as_bytes(), None).unwrap();
    let free = i.t.node(Node::Free(0));
    let d = Declaration::Axiom {
        signature: sig(i.env.name_map()["D"], &[], free),
        unsafe_: true,
    };
    assert!(
        i.declare(d)
            .unwrap_err()
            .to_string()
            .contains("declaration has free variables 'D'")
    );
}

#[test]
fn recursive_unsafe_and_partial_bodies_are_installed_without_unfolding() {
    for variant in [2, 3] {
        let mut i = input();
        i.read(PREFIX.as_bytes(), None).unwrap();
        let (declaration, record) = uninterpreted(&i, variant, 0, 8);
        differential(&record, |i| uninterpreted(i, variant, 0, 8).0);
        i.declare(declaration).unwrap();
        i.flush().unwrap();
        let recursive = expr(&i, 8);
        let mut ck = Checker::new(crate::limits::Config::DEFAULT, std::mem::take(&mut i.t), &i.env, &crate::synthetic::Context::LIVE, Store::default(), vec![]);
        assert_eq!(ck.whnf(recursive).unwrap(), recursive);
        assert!(ck.infer(recursive, true).is_err());
    }
}

#[test]
fn uninterpreted_signatures_require_scoped_universe_arguments_and_unique_parameters() {
    for variant in 0..4 {
        for (levels, duplicate, error) in [
            ("[]", false, "incorrect number of universe levels parameters"),
            ("[2]", false, "undefined universe level parameter"),
            ("[2]", true, "duplicate universe level parameter"),
        ] {
            for ndjson in [false, true] {
                let mut i = input();
                i.read(
                    format!(
                        r#"{PREFIX}{{"in":3,"str":{{"pre":0,"str":"P"}}}}
{{"axiom":{{"name":3,"levelParams":[2],"type":9,"isUnsafe":false}}}}
{{"ie":10,"const":{{"name":3,"us":{levels}}}}}
"#
                    )
                    .as_bytes(),
                    None,
                )
                .unwrap();
                let (mut declaration, mut record) = uninterpreted(&i, variant, 10, 1);
                if duplicate {
                    let signature = match &mut declaration {
                        Declaration::Axiom { signature, .. }
                        | Declaration::Opaque { signature, .. }
                        | Declaration::Definition { signature, .. } => signature,
                        _ => unreachable!(),
                    };
                    signature.params = vec![i.env.name_map()["u"]; 2];
                    record = record.replace("\"levelParams\":[]", "\"levelParams\":[2,2]");
                }
                let result = if ndjson {
                    i.read(
                        format!(
                            "{{\"meta\":{{\"format\":{{\"version\":\"3.1.0\"}}}}}}\n{record}\n"
                        )
                        .as_bytes(),
                        None,
                    )
                } else {
                    i.declare(declaration)
                };
                assert!(result.unwrap_err().to_string().contains(error));
                assert_eq!(i.count, 1);
                assert_eq!(i.env.decls().len(), 1);
            }
        }
    }
}

#[test]
fn closed_untyped_unsafe_axioms_are_accepted_but_safe_uses_in_erased_terms_are_rejected() {
    for variant in 0..4 {
        for erased in [false, true] {
            let mut i = input();
            i.read(PREFIX.as_bytes(), None).unwrap();
            let declaration = uninterpreted(&i, variant, 0, 1).0;
            i.declare(declaration).unwrap();
            let prop = expr(&i, 0);
            let flagged = expr(&i, 8);
            let name = i.env.str_name(0, "SafeUse");
            let ty = if erased { expr(&i, 1) } else { flagged };
            let value = if erased {
                let f = i.t.node(Node::Lam(prop, prop));
                i.t.app(f, flagged)
            } else {
                prop
            };
            i.declare(Declaration::Definition {
                signature: sig(name, &[], ty),
                value,
                hints: Hints::Abbrev,
                safety: Safety::Safe,
            })
            .unwrap();
            assert!(
                i.flush()
                    .unwrap_err()
                    .to_string()
                    .contains(if variant == 3 { "partial declaration" } else { "unsafe declaration" })
            );
        }
    }
    for ndjson in [false, true] {
        let mut i = input();
        i.read(
            format!(
                r#"{PREFIX}{{"ie":10,"app":{{"fn":0,"arg":0}}}}
"#
            )
            .as_bytes(),
            None,
        )
        .unwrap();
        let (declaration, record) = uninterpreted(&i, 0, 10, 0);
        if ndjson {
            i.read(
                format!("{{\"meta\":{{\"format\":{{\"version\":\"3.1.0\"}}}}}}\n{record}\n")
                    .as_bytes(),
                None,
            )
            .unwrap();
        } else {
            i.declare(declaration).unwrap();
        }
        i.flush().unwrap();
    }
}

fn raw_signature(input: &Input, v: crate::json::Value<'_>) -> Signature {
    let d = input.base_decl(v, Kind::Axiom).unwrap();
    Signature {
        name: d.name,
        params: d.params,
        ty: d.ty,
    }
}
/// Convert declaration records only; term records exercise the public mixed
/// ingress, whose export indices are independent of the typed handles.
fn typed_record(input: &mut Input, v: crate::json::Value<'_>) -> Result<()> {
    if let Some(v) = v.get("inductive") {
        let mut types = Vec::new();
        for i in v.field("types")?.elements()? {
            let mut constructors = Vec::new();
            for name in input.names(i.field("ctors")?)? {
                let c = v
                    .field("ctors")?
                    .elements()?
                    .find(|c| input.name(c.field("name").unwrap()).unwrap() == name)
                    .unwrap();
                constructors.push(Constructor {
                    signature: raw_signature(input, c),
                    fields: crate::parse::uint(c, "numFields")? as u32,
                    unsafe_: crate::parse::flag(c, "isUnsafe")?,
                });
            }
            types.push(Inductive {
                signature: raw_signature(input, i),
                indices: crate::parse::uint(i, "numIndices")? as u32,
                constructors,
                unsafe_: crate::parse::flag(i, "isUnsafe")?,
            });
        }
        let first = v.field("types")?.elements()?.next().unwrap();
        input.declare(Declaration::Inductive(InductiveBlock {
            params: crate::parse::uint(first, "numParams")? as u32,
            types,
        }))
    } else if let Some(v) = v.get("quot") {
        let kind = match &*v.field("kind")?.as_str()? {
            "type" => QuotientKind::Type,
            "ctor" => QuotientKind::Constructor,
            "lift" => QuotientKind::Lift,
            "ind" => QuotientKind::Induction,
            _ => unreachable!(),
        };
        input.declare(Declaration::Quotient {
            signature: raw_signature(input, v),
            kind,
        })
    } else {
        // This stock fixture ends in a definition with opaque hints.
        let v = v.field("def")?;
        input.declare(Declaration::Definition {
            signature: raw_signature(input, v),
            value: input.expr(v.field("value")?)?,
            hints: Hints::Opaque,
            safety: Safety::Safe,
        })
    }
}
#[test]
fn stock_eq_and_all_quotient_primitives_check_through_typed_ingress() {
    let source = crate::fixtures::text!("tests/api/quotient");
    let mut reference = input();
    reference.read(source.as_bytes(), None).unwrap();
    let mut typed = input();
    let mut doc = Document::default();
    for line in source.lines().skip(1) {
        match crate::ingest::decode(&mut doc, line).unwrap() {
            Record::Other(v) => {
                typed_record(&mut typed, v).unwrap();
            }
            term => typed.commit(term).unwrap(),
        }
    }
    typed.flush().unwrap();
    assert_eq!(reference.count, typed.count);
    for name in [
        "Eq",
        "Eq.refl",
        "Eq.rec",
        "Quot",
        "Quot.mk",
        "Quot.lift",
        "Quot.ind",
        "quotMkType",
    ] {
        assert!(typed.env.get(typed.env.name_map()[name]).is_ok(), "{name}");
    }
    let quot = typed.env.name_map()["Quot"];
    let bad = Declaration::Quotient {
        signature: Signature {
            name: quot,
            params: vec![],
            ty: typed.t.node(Node::Sort(0)),
        },
        kind: QuotientKind::Type,
    };
    assert!(typed.declare(bad).is_err());
}

fn quotient_type_fixture() -> (Input, Signature) {
    let mut input = input();
    let mut doc = Document::default();
    let source = crate::fixtures::text!("tests/api/quotient");
    for line in source.lines().skip(1) {
        match crate::ingest::decode(&mut doc, line).unwrap() {
            Record::Other(v) => {
                if let Some(quot) = v.get("quot") {
                    assert_eq!(&*quot.field("kind").unwrap().as_str().unwrap(), "type");
                    let signature = raw_signature(&input, quot);
                    return (input, signature);
                }
                typed_record(&mut input, v).unwrap();
            }
            term => input.commit(term).unwrap(),
        }
    }
    panic!("missing Quot type fixture")
}

fn reject_quotient_type(input: &mut Input, signature: Signature, message: &str) {
    let name = signature.name;
    let error = input
        .declare(Declaration::Quotient {
            signature,
            kind: QuotientKind::Type,
        })
        .unwrap_err();
    assert_eq!(error.to_string(), message);
    assert!(input.env.get(name).is_err());
}

#[test]
fn quotient_type_rejects_an_unused_numeral_without_nat_constructors() {
    let (mut input, mut signature) = quotient_type_fixture();
    let nat = input.env.name("Nat");
    let zero = input.env.str_name(nat, "zero");
    assert!(input.env.get(nat).is_err());
    assert!(input.env.get(zero).is_err());

    let nat_type = input.t.constant(nat, &[]);
    let numeral = input.t.node(Node::Nat(std::sync::Arc::new(0u32.into())));
    signature.ty = input.t.node(Node::Let(nat_type, numeral, signature.ty));
    reject_quotient_type(&mut input, signature, "quotient declaration type mismatch");
}

#[test]
fn quotient_type_rejects_an_unused_free_local() {
    let (mut input, mut signature) = quotient_type_fixture();
    let universe = input.t.level(Univ::Param(signature.params[0]));
    let sort = input.t.node(Node::Sort(universe));
    let local = input.t.node(Node::Free(0));
    signature.ty = input.t.node(Node::Let(sort, local, signature.ty));
    // The closedness check at declaration entry rejects it before the quotient check.
    let message = format!("declaration has free variables '{}'", input.env.names()[signature.name as usize]);
    reject_quotient_type(&mut input, signature, &message);
}

fn sig(name: Name, params: &[Name], ty: Expr) -> Signature {
    Signature {
        name,
        params: params.to_vec(),
        ty,
    }
}
fn ctor(name: Name, params: &[Name], ty: Expr, fields: u32) -> Constructor {
    Constructor {
        signature: sig(name, params, ty),
        fields,
        unsafe_: false,
    }
}
fn ind(signature: Signature, constructors: Vec<Constructor>) -> Inductive {
    Inductive {
        signature,
        indices: 0,
        constructors,
        unsafe_: false,
    }
}
fn nat_block(input: &mut Input) -> (InductiveBlock, Name, Name, Name, Expr) {
    let n = input.env.name("N");
    let z = input.env.str_name(n, "z");
    let s = input.env.str_name(n, "s");
    let one = input.t.succ(0);
    let ty = input.t.node(Node::Sort(one));
    let nt = input.t.constant(n, &[]);
    let st = input.t.node(Node::Pi(nt, nt));
    (
        InductiveBlock {
            params: 0,
            types: vec![ind(
                sig(n, &[], ty),
                vec![ctor(z, &[], nt, 0), ctor(s, &[], st, 1)],
            )],
        },
        n,
        z,
        s,
        nt,
    )
}
#[test]
fn generated_recursors_and_their_terms_survive_and_reduce() {
    let mut input = input();
    let (block, n, z, s, nt) = nat_block(&mut input);
    input.declare(Declaration::Inductive(block)).unwrap();
    input.flush().unwrap();
    assert!(matches!(input.env.get(n).unwrap().kind,
        Kind::Inductive { recursive: true, reflexive: false, nested: 0, .. }));
    let rec = input.env.str_name(n, "rec");
    assert!(matches!(
        input.env.get(rec).unwrap().kind,
        Kind::Recursor { .. }
    ));
    let one = input.t.succ(0);
    let rec = input.t.constant(rec, &[one]);
    let motive = input.t.node(Node::Lam(nt, nt));
    let z = input.t.constant(z, &[]);
    let s = input.t.constant(s, &[]);
    let b = input.t.node(Node::Bound(0));
    let step = input.t.app(s, b);
    let step = input.t.node(Node::Lam(nt, step));
    let step = input.t.node(Node::Lam(nt, step));
    let major = input.t.app(s, z);
    let rec = input.t.apps(rec, &[motive, z, step, major]);
    let mut ck = Checker::new(
        crate::limits::Config::DEFAULT,
        std::mem::take(&mut input.t),
        &input.env,
        &crate::synthetic::Context::LIVE,
        Store::default(),
        vec![],
    );
    let inferred = ck.infer(rec, true).unwrap();
    assert!(ck.defeq(inferred, nt).unwrap());
    assert!(ck.defeq(rec, major).unwrap());
}

/// A block whose parameter is annotated `outParam Type`, where
/// `outParam.{u} : Sort u → Sort u` is `fun α => α` when `canonical`, and
/// otherwise `fun α => (fun β => β) α`. Returns whether the generated
/// recursor's parameter is `Type` and whether it is the annotated type.
fn annotated_parameter_recursor_binder(canonical: bool) -> (bool, bool) {
    let mut input = input();
    let out = input.env.name("outParam");
    let u = input.env.name("u");
    let lu = input.t.level(Univ::Param(u));
    let su = input.t.node(Node::Sort(lu));
    let gadget_ty = input.t.node(Node::Pi(su, su));
    let bound0 = input.t.node(Node::Bound(0));
    let identity = input.t.node(Node::Lam(su, bound0));
    let value = if canonical {
        identity
    } else {
        let applied = input.t.app(identity, bound0);
        input.t.node(Node::Lam(su, applied))
    };
    input.declare(Declaration::Definition {
        signature: sig(out, &[u], gadget_ty), value,
        hints: Hints::Abbrev, safety: Safety::Safe,
    }).unwrap();
    let b = input.env.name("Box");
    let mk = input.env.str_name(b, "mk");
    let one = input.t.succ(0);
    let two = input.t.succ(one);
    let ty = input.t.node(Node::Sort(one));
    let gadget = input.t.constant(out, &[two]);
    let annotated = input.t.app(gadget, ty);
    let box_ty = input.t.node(Node::Pi(annotated, ty));
    let bound1 = input.t.node(Node::Bound(1));
    let box_const = input.t.constant(b, &[]);
    let boxed = input.t.app(box_const, bound1);
    let field = input.t.node(Node::Pi(bound0, boxed));
    let mk_ty = input.t.node(Node::Pi(annotated, field));
    let r = input.declare(Declaration::Inductive(InductiveBlock {
        params: 1,
        types: vec![ind(sig(b, &[], box_ty), vec![ctor(mk, &[], mk_ty, 1)])],
    })).and_then(|()| input.flush());
    if let Err(e) = r {
        panic!("{e}");
    }
    let rec = input.env.str_name(b, "rec");
    let crate::term::NodeView::Pi(first, _) = input.t.view_node(input.env.get(rec).unwrap().ty) else {
        panic!("recursor type is not a Π");
    };
    (first == ty, first == annotated)
}

#[test]
fn generated_recursors_drop_canonical_type_annotations_as_lean_does() {
    assert_eq!(annotated_parameter_recursor_binder(true), (true, false));
    assert_eq!(annotated_parameter_recursor_binder(false), (false, true));
}

#[test]
fn mutual_inductives_generate_each_recursor() {
    let mut input = input();
    let a = input.env.name("Even");
    let b = input.env.name("Odd");
    let z = input.env.str_name(a, "zero");
    let s = input.env.str_name(a, "succ");
    let t = input.env.str_name(b, "succ");
    let one = input.t.succ(0);
    let ty = input.t.node(Node::Sort(one));
    let at = input.t.constant(a, &[]);
    let bt = input.t.constant(b, &[]);
    let st = input.t.node(Node::Pi(bt, at));
    let tt = input.t.node(Node::Pi(at, bt));
    input
        .declare(Declaration::Inductive(InductiveBlock {
            params: 0,
            types: vec![
                ind(
                    sig(a, &[], ty),
                    vec![ctor(z, &[], at, 0), ctor(s, &[], st, 1)],
                ),
                ind(sig(b, &[], ty), vec![ctor(t, &[], tt, 1)]),
            ],
        }))
        .unwrap();
    input.flush().unwrap();
    for name in [a, b] {
        let rec = input.env.str_name(name, "rec");
        assert!(
            matches!(input.env.get(rec).unwrap().kind, Kind::Recursor { induct, .. } if induct == name)
        );
    }
}

#[test]
fn typed_inductives_reject_negative_occurrences_and_bad_metadata() {
    for case in 0..3 {
        let mut input = input();
        let (mut block, _, _, _, nt) = nat_block(&mut input);
        match case {
            0 => {
                block.types[0].unsafe_ = true;
            }
            1 => {
                block.types[0].constructors[1].fields = 2;
            }
            _ => {
                let negative = input.t.node(Node::Pi(nt, nt));
                block.types[0].constructors[1].signature.ty = input.t.node(Node::Pi(negative, nt));
            }
        }
        assert!(
            input.declare(Declaration::Inductive(block)).is_err(),
            "{case}"
        );
    }
}

#[test]
fn invalid_top_level_handles_are_errors() {
    let mut input = input();
    let ty = input.t.node(Node::Sort(0));
    let bad = Declaration::Axiom {
        signature: sig(u32::MAX, &[], ty),
        unsafe_: false,
    };
    assert!(input.declare(bad).is_err());
    let n = input.env.name("Bad");
    let bad = Declaration::Axiom {
        signature: sig(n, &[], u32::MAX),
        unsafe_: false,
    };
    assert!(input.declare(bad).is_err());
}

#[test]
fn nested_inductives_retain_auxiliary_recursors() {
    let mut input = input();
    let list = input.env.name("Seq");
    let nil = input.env.str_name(list, "nil");
    let cons = input.env.str_name(list, "cons");
    let u = input.env.name("u");
    let ul = input.t.level(Univ::Param(u));
    let ul1 = input.t.succ(ul);
    let sort = input.t.node(Node::Sort(ul1));
    let list_ty = input.t.node(Node::Pi(sort, sort));
    let lf = input.t.constant(list, &[ul]);
    let b0 = input.t.node(Node::Bound(0));
    let b1 = input.t.node(Node::Bound(1));
    let b2 = input.t.node(Node::Bound(2));
    let l0 = input.t.app(lf, b0);
    let l1 = input.t.app(lf, b1);
    let l2 = input.t.app(lf, b2);
    let nil_ty = input.t.node(Node::Pi(sort, l0));
    let cons_ty = input.t.node(Node::Pi(l1, l2));
    let cons_ty = input.t.node(Node::Pi(b0, cons_ty));
    let cons_ty = input.t.node(Node::Pi(sort, cons_ty));
    input
        .declare(Declaration::Inductive(InductiveBlock {
            params: 1,
            types: vec![ind(
                sig(list, &[u], list_ty),
                vec![ctor(nil, &[u], nil_ty, 0), ctor(cons, &[u], cons_ty, 2)],
            )],
        }))
        .unwrap();

    let tree = input.env.name("Tree");
    let node = input.env.str_name(tree, "node");
    let one = input.t.succ(0);
    let sort = input.t.node(Node::Sort(one));
    let tree_term = input.t.constant(tree, &[]);
    let lf = input.t.constant(list, &[0]);
    let children = input.t.app(lf, tree_term);
    let node_ty = input.t.node(Node::Pi(children, tree_term));
    let tree_info = ind(
        sig(tree, &[], sort),
        vec![ctor(node, &[], node_ty, 1)],
    );
    input
        .declare(Declaration::Inductive(InductiveBlock {
            params: 0,
            types: vec![tree_info],
        }))
        .unwrap();
    input.flush().unwrap();
    assert!(matches!(input.env.get(tree).unwrap().kind,
        Kind::Inductive { recursive: true, reflexive: false, nested: 1, .. }));
    for suffix in ["rec", "rec_1"] {
        let rec = input.env.str_name(tree, suffix);
        assert!(matches!(
            input.env.get(rec).unwrap().kind,
            Kind::Recursor { k: false, .. }
        ));
    }
}

fn unchanged(input: &Input) -> (usize, usize, usize, usize) {
    (
        input.count,
        input.env.decls().len(),
        input.t.node_len(),
        input.t.u.levels.len(),
    )
}

#[test]
fn identical_plain_declarations_are_noops_and_conflicts_fail() {
    for kind in 0..4 {
        let mut i = input();
        i.read(PREFIX.as_bytes(), None).unwrap();
        let declaration = match kind {
            0 => Declaration::Axiom {
                signature: signature(&i, 1),
                unsafe_: false,
            },
            1 => Declaration::Definition {
                signature: signature(&i, 1),
                value: expr(&i, 0),
                hints: Hints::Regular(4),
                safety: Safety::Safe,
            },
            2 => Declaration::Opaque {
                signature: signature(&i, 1),
                value: expr(&i, 0),
                unsafe_: false,
            },
            _ => Declaration::Theorem {
                signature: signature(&i, 5),
                value: expr(&i, 7),
            },
        };
        i.declare(declaration.clone()).unwrap();
        // Both queued candidates and accepted entries have the same identity.
        let state = unchanged(&i);
        i.declare(declaration.clone()).unwrap();
        assert_eq!(unchanged(&i), state);
        i.flush().unwrap();
        let state = unchanged(&i);
        i.declare(declaration.clone()).unwrap();
        assert_eq!(unchanged(&i), state);
        let mut bad = declaration;
        match &mut bad {
            Declaration::Axiom { signature, .. } => signature.ty = expr(&i, 0),
            Declaration::Definition { value, .. }
            | Declaration::Opaque { value, .. }
            | Declaration::Theorem { value, .. } => *value = expr(&i, 1),
            _ => unreachable!(),
        }
        assert!(i.declare(bad).is_err());
        assert_eq!(unchanged(&i), state);
    }
}

#[test]
fn identical_block_is_noop_and_every_source_field_is_compared() {
    for change in 0..10 {
        let mut i = input();
        let (block, _, _, _, _) = nat_block(&mut i);
        i.declare(Declaration::Inductive(block.clone())).unwrap();
        i.flush().unwrap();
        let state = unchanged(&i);
        i.declare(Declaration::Inductive(block.clone())).unwrap();
        assert_eq!(unchanged(&i), state);
        let mut bad = block;
        match change {
            0 => bad.params += 1,
            1 => bad.types[0].indices += 1,
            2 => bad.types[0].constructors.reverse(),
            3 => bad.types[0].constructors[0].signature.ty = bad.types[0].signature.ty,
            4 => bad.types[0].constructors[0].fields += 1,
            5 => bad.types[0].constructors[0].unsafe_ = true,
            6 => bad.types[0].unsafe_ = true,
            7 => bad.types[0].constructors.pop().map(|_| ()).unwrap(),
            8 => {
                let name = bad.types[0].signature.name;
                bad.types[0].signature.params.push(name);
            }
            _ => {
                let mut extra = bad.types[0].clone();
                extra.signature.name = i.env.name("Other");
                bad.types.push(extra);
            }
        }
        let before = unchanged(&i);
        assert!(
            i.declare(Declaration::Inductive(bad)).is_err(),
            "case {change}"
        );
        assert_eq!(unchanged(&i), before);
    }
}

#[test]
fn partially_present_block_is_rejected_without_installing_the_rest() {
    let mut i = input();
    let (block, n, z, _, _) = nat_block(&mut i);
    i.declare(Declaration::Axiom {
        signature: block.types[0].signature.clone(),
        unsafe_: false,
    })
    .unwrap();
    i.flush().unwrap();
    let state = unchanged(&i);
    assert!(
        i.declare(Declaration::Inductive(block))
            .unwrap_err()
            .to_string()
            .contains("partially present")
    );
    assert_eq!(unchanged(&i), state);
    assert!(i.env.get(n).is_ok() && i.env.get(z).is_err());
}

#[test]
fn ndjson_still_rejects_identical_duplicates() {
    let mut i = input();
    i.read(PREFIX.as_bytes(), None).unwrap();
    let declaration = r#"{"axiom":{"name":1,"levelParams":[],"type":1,"isUnsafe":false}}"#;
    let mut doc = Document::default();
    i.record(doc.parse(declaration).unwrap()).unwrap();
    i.flush().unwrap();
    assert!(
        i.record(doc.parse(declaration).unwrap())
            .unwrap_err()
            .to_string()
            .contains("duplicate declaration")
    );
}

#[test]
fn snapshot_duplicate_comparison_walks_unshared_terms_and_retains_erased_source() {
    use crate::parse::artifact::{Module, Provenance};
    use std::{
        fs,
        sync::atomic::{AtomicUsize, Ordering},
    };
    const TOOLCHAIN: crate::parse::artifact::Digest = [23; 32];
    static NEXT: AtomicUsize = AtomicUsize::new(0);
    let dir = std::env::temp_dir().join(format!(
        "typed-identity-{}-{}",
        std::process::id(),
        NEXT.fetch_add(1, Ordering::Relaxed)
    ));
    fs::create_dir(&dir).unwrap();
    let path = dir.join("bootstrap.kernelbase");
    let mut i = input();
    i.read(PREFIX.as_bytes(), None).unwrap();
    let module = Module { index: 1, name: "M", imports: &[], toolchain: TOOLCHAIN, partial_axioms: &[], expose_all: true, expose_private_of: &[] };
    i.name_native_module(1, "M").unwrap();
    let cp = i.begin_module_artifact(&module).unwrap();
    let d_name = i.env.name("D");
    i.declare(Declaration::Theorem {
        signature: sig(d_name, &[], expr(&i, 5)),
        value: expr(&i, 7),
    })
    .unwrap();
    let f = i.env.name("F");
    let a = i.env.name("A");
    let o = i.env.name("O");
    i.declare(Declaration::Definition {
        signature: sig(f, &[], expr(&i, 5)),
        value: expr(&i, 7),
        hints: Hints::Abbrev,
        safety: Safety::Safe,
    })
    .unwrap();
    i.declare(Declaration::Axiom {
        signature: sig(a, &[], expr(&i, 1)),
        unsafe_: false,
    })
    .unwrap();
    i.declare(Declaration::Opaque {
        signature: sig(o, &[], expr(&i, 1)),
        value: expr(&i, 0),
        unsafe_: false,
    })
    .unwrap();
    let (block, _, _, _, _) = nat_block(&mut i);
    i.declare(Declaration::Inductive(block.clone())).unwrap();
    i.flush().unwrap();
    let section = i.commit_module_artifact(cp, &module, Provenance::Source).unwrap();
    let sections = [(1, section.hash)];
    crate::snapshot::write_bootstrap(&i, &path, &sections, TOOLCHAIN).unwrap();
    struct Aligned(Vec<u64>, usize, usize);
    impl AsRef<[u8]> for Aligned {
        fn as_ref(&self) -> &[u8] {
            &bytemuck::cast_slice(self.0.as_slice())[self.2..self.2 + self.1]
        }
    }
    let file = std::fs::read(&path).unwrap();
    let backing = |shift: usize| {
        let mut words = vec![0u64; (file.len() + shift).div_ceil(8)];
        bytemuck::cast_slice_mut::<u64, u8>(&mut words)[shift..shift + file.len()].copy_from_slice(&file);
        std::sync::Arc::new(Aligned(words, file.len(), shift)) as crate::snapshot::Backing
    };
    let mut loaded = crate::snapshot::load_bootstrap_mapped(backing(0), &sections, TOOLCHAIN, NonZeroUsize::MIN).unwrap();
    assert_eq!(loaded.env.name("D"), i.env.name("D"));
    assert_eq!(loaded.env.decls().len(), i.env.decls().len());
    assert_eq!(loaded.t.node_len(), i.t.node_len());
    assert!(crate::snapshot::load_bootstrap_mapped(backing(4), &sections, TOOLCHAIN, NonZeroUsize::MIN).is_err());
    let b0 = loaded.t.node(Node::Bound(0));
    let prop = loaded.t.node(Node::Sort(0));
    let body = loaded.t.node(Node::Lam(b0, b0));
    let value = loaded.t.node(Node::Lam(prop, body));
    let b1 = loaded.t.node(Node::Bound(1));
    let ty = loaded.t.node(Node::Pi(b0, b1));
    let ty = loaded.t.node(Node::Pi(prop, ty));
    assert_ne!(
        ty,
        expr(&i, 5),
        "imported compound nodes have no interner hints"
    );
    let name = loaded.env.name("D");
    let state = unchanged(&loaded);
    loaded
        .declare(Declaration::Theorem {
            signature: sig(name, &[], ty),
            value,
        })
        .unwrap();
    assert_eq!(unchanged(&loaded), state);
    loaded.declare(Declaration::Inductive(block)).unwrap();
    loaded
        .declare(Declaration::Definition {
            signature: sig(f, &[], ty),
            value,
            hints: Hints::Abbrev,
            safety: Safety::Safe,
        })
        .unwrap();
    loaded
        .declare(Declaration::Axiom {
            signature: sig(a, &[], expr(&i, 1)),
            unsafe_: false,
        })
        .unwrap();
    loaded
        .declare(Declaration::Opaque {
            signature: sig(o, &[], expr(&i, 1)),
            value: prop,
            unsafe_: false,
        })
        .unwrap();
    assert_eq!(unchanged(&loaded), state);
    assert!(
        loaded
            .declare(Declaration::Opaque {
                signature: sig(name, &[], ty),
                value,
                unsafe_: false
            })
            .is_err(),
        "theorem and opaque are different kinds"
    );
    fs::remove_dir_all(dir).unwrap();
}

#[test]
fn duplicate_identity_includes_hints_safety_parameter_order_and_kind() {
    for case in 0..6 {
        let mut i = input();
        let n = i.env.name("D");
        let u = i.env.name("u");
        let v = i.env.name("v");
        let one = i.t.succ(0);
        let ty = i.t.node(Node::Sort(one));
        let value = i.t.node(Node::Sort(0));
        let signature = sig(n, &[u, v], ty);
        let original = Declaration::Definition {
            signature: signature.clone(),
            value,
            hints: Hints::Regular(4),
            safety: Safety::Safe,
        };
        i.declare(original.clone()).unwrap();
        i.flush().unwrap();
        let mut candidate = original;
        if let Declaration::Definition {
            signature,
            hints,
            safety,
            ..
        } = &mut candidate
        {
            match case {
                0 => *hints = Hints::Abbrev,
                1 => *safety = Safety::Unsafe,
                2 => *safety = Safety::Partial,
                3 => signature.params.reverse(),
                4 => signature.ty = value,
                _ => {}
            }
        }
        if case == 5 {
            candidate = Declaration::Axiom {
                signature,
                unsafe_: false,
            };
        }
        let state = unchanged(&i);
        assert!(i.declare(candidate).is_err(), "case {case}");
        assert_eq!(unchanged(&i), state);
    }
}

#[test]
fn separately_existing_types_cannot_be_redeclared_as_a_mutual_group() {
    let mut i = input();
    let (a, _, _, _, _) = nat_block(&mut i);
    let mut b = a.clone();
    let n = i.env.name("M");
    let nt = i.t.constant(n, &[]);
    let st = i.t.node(Node::Pi(nt, nt));
    b.types[0].signature.name = n;
    b.types[0].constructors[0].signature.name = i.env.str_name(n, "z");
    b.types[0].constructors[0].signature.ty = nt;
    b.types[0].constructors[1].signature.name = i.env.str_name(n, "s");
    b.types[0].constructors[1].signature.ty = st;
    i.declare(Declaration::Inductive(a.clone())).unwrap();
    i.declare(Declaration::Inductive(b.clone())).unwrap();
    i.flush().unwrap();
    let mut group = a;
    group.types.extend(b.types);
    let state = unchanged(&i);
    assert!(
        i.declare(Declaration::Inductive(group))
            .unwrap_err()
            .to_string()
            .contains("metadata")
    );
    assert_eq!(unchanged(&i), state);
}

#[test]
fn typed_metadata_is_computed_and_export_metadata_is_validated() {
    let source = crate::fixtures::text!("tests/api/quotient");
    for (from, to, error) in [
        (r#""numNested":0"#, r#""numNested":1"#, "nested inductive count mismatch"),
        (r#""isRec":false"#, r#""isRec":true"#, "recursion metadata mismatch"),
        (r#""isReflexive":false"#, r#""isReflexive":true"#, "recursion metadata mismatch"),
    ] {
        assert!(source.contains(from));
        let modified = source.replace(from, to);
        let mut exported = input();
        assert!(exported.read(modified.as_bytes(), None).unwrap_err().to_string().contains(error));
        let mut typed = input();
        let mut doc = Document::default();
        for line in modified.lines().skip(1) {
            match crate::ingest::decode(&mut doc, line).unwrap() {
                Record::Other(v) => typed_record(&mut typed, v).unwrap(),
                term => typed.commit(term).unwrap(),
            }
        }
        typed.flush().unwrap();
        let eq = typed.env.name_map()["Eq"];
        assert!(matches!(typed.env.get(eq).unwrap().kind,
            Kind::Inductive { recursive: false, reflexive: false, nested: 0, .. }));
    }
}

fn mutual(i: &mut Input, names: &[&str], refs: &[&str], safety: Safety) -> Declaration {
    let sort = i.t.node(Node::Sort(0));
    let defs = names
        .iter()
        .zip(refs)
        .map(|(&name, &target)| {
            let name = i.env.name(name);
            let target = i.env.name(target);
            MutualDefinition {
                signature: sig(name, &[], sort),
                value: i.t.constant(target, &[]),
                hints: Hints::Opaque,
            }
        })
        .collect();
    Declaration::MutualDefinitions { defs, safety }
}

#[test]
fn unsafe_and_partial_mutual_blocks_install_with_siblings_in_scope() {
    for safety in [Safety::Unsafe, Safety::Partial] {
        let mut i = input();
        // `A` refers to the later member `B`: a single definition could not.
        { let d = mutual(&mut i, &["A", "B"], &["B", "A"], safety); i.declare(d) }.unwrap();
        i.flush().unwrap();
        assert_eq!(i.count, 2);
        for name in ["A", "B"] {
            let d = i.env.get(i.env.name_map()[name]).unwrap();
            assert_eq!(
                (d.unsafe_, d.partial),
                (matches!(safety, Safety::Unsafe), matches!(safety, Safety::Partial))
            );
        }
        { let d = mutual(&mut i, &["A", "B"], &["B", "A"], safety); i.declare(d) }.unwrap();
        assert_eq!(i.count, 2, "identical blocks are no-ops");
        let error = { let d = mutual(&mut i, &["A", "B"], &["A", "A"], safety); i.declare(d) }
            .unwrap_err()
            .to_string();
        assert!(error.contains("conflicting duplicate declaration"), "{error}");
    }
}

#[test]
fn mutual_blocks_reject_safe_partial_presence_duplicates_and_outside_names() {
    let mut i = input();
    let error = { let d = mutual(&mut i, &["A", "B"], &["B", "A"], Safety::Safe); i.declare(d) }
        .unwrap_err()
        .to_string();
    assert!(error.contains("invalid mutual definition, declaration is not tagged as unsafe/partial"), "{error}");

    let mut i = input();
    let error = i
        .declare(Declaration::MutualDefinitions { defs: vec![], safety: Safety::Unsafe })
        .unwrap_err()
        .to_string();
    assert!(error.contains("invalid empty mutual definition"), "{error}");

    let mut i = input();
    let error = { let d = mutual(&mut i, &["A", "A"], &["A", "A"], Safety::Unsafe); i.declare(d) }
        .unwrap_err()
        .to_string();
    assert!(error.contains("duplicate declaration name"), "{error}");

    let mut i = input();
    let error = { let d = mutual(&mut i, &["A", "B"], &["B", "C"], Safety::Unsafe); i.declare(d) }
        .unwrap_err()
        .to_string();
    assert!(error.contains("unknown constant"), "{error}");
    assert_eq!((i.count, i.env.decls().len()), (0, 0), "nothing is installed");

    let mut i = input();
    { let d = mutual(&mut i, &["A"], &["A"], Safety::Unsafe); i.declare(d) }.unwrap();
    let error = { let d = mutual(&mut i, &["A", "B"], &["B", "A"], Safety::Unsafe); i.declare(d) }
        .unwrap_err()
        .to_string();
    assert!(error.contains("partially present mutual definition block"), "{error}");
}

#[test]
fn mutual_block_types_do_not_see_siblings_and_values_use_their_arity() {
    let mut i = input();
    let a = i.env.name("A");
    let b = i.env.name("B");
    let sort = i.t.node(Node::Sort(0));
    let b_const = i.t.constant(b, &[]);
    // A type mentioning a sibling is out of scope.
    let error = i
        .declare(Declaration::MutualDefinitions {
            defs: vec![
                MutualDefinition { signature: sig(a, &[], b_const), value: sort, hints: Hints::Opaque },
                MutualDefinition { signature: sig(b, &[], sort), value: sort, hints: Hints::Opaque },
            ],
            safety: Safety::Partial,
        })
        .unwrap_err()
        .to_string();
    assert!(error.contains("unknown constant"), "{error}");
    // A failed declaration poisons the input until rollback; start afresh.
    let mut i = input();
    let a = i.env.name("A");
    let b = i.env.name("B");
    let u = i.env.name("u");
    let sort = i.t.node(Node::Sort(0));
    let b_const = i.t.constant(b, &[]);
    // `B` has one universe parameter, so `A`'s reference to `B` needs one argument.
    let error = i
        .declare(Declaration::MutualDefinitions {
            defs: vec![
                MutualDefinition { signature: sig(a, &[], sort), value: b_const, hints: Hints::Opaque },
                MutualDefinition { signature: sig(b, &[u], sort), value: sort, hints: Hints::Opaque },
            ],
            safety: Safety::Partial,
        })
        .unwrap_err()
        .to_string();
    assert!(error.contains("incorrect number of universe levels parameters"), "{error}");
    assert_eq!((i.count, i.env.decls().len()), (0, 0));
}

#[test]
fn quotient_lift_requires_quotient_constructor() {
    let fixture = crate::fixtures::text!("tests/api/quotient");
    for ndjson in [false, true] {
        let mut input = input();
        let natural = input.env.name("Nat");
        let zero = input.env.str_name(natural, "zero");
        let succ = input.env.str_name(natural, "succ");
        let one = input.t.succ(0);
        let type_ = input.t.node(Node::Sort(one));
        let natural_type = input.t.constant(natural, &[]);
        let successor_type = input.t.node(Node::Pi(natural_type, natural_type));
        let nat = InductiveBlock {
            params: 0,
            types: vec![ind(sig(natural, &[], type_), vec![
                ctor(zero, &[], natural_type, 0),
                ctor(succ, &[], successor_type, 1),
            ])],
        };
        input.declare(Declaration::Inductive(nat)).unwrap();
        input.flush().unwrap();
        let mut source = String::new();
        let mut doc = Document::default();
        for line in fixture.lines() {
            let value = doc.parse(line).unwrap();
            if let Some(quotient) = value.get("quot") {
                let kind = quotient.field("kind").unwrap().as_str().unwrap();
                if matches!(&*kind, "ctor" | "ind") {
                    continue;
                }
            }
            if value.get("def").is_some() {
                continue;
            }
            source.push_str(line);
            source.push('\n');
        }
        let error = if ndjson {
            input.read(source.as_bytes(), None).unwrap_err()
        } else {
            source.lines().skip(1).try_for_each(|line| {
                match crate::ingest::decode(&mut doc, line).unwrap() {
                    Record::Other(value) => typed_record(&mut input, value),
                    term => input.commit(term),
                }
            }).unwrap_err()
        };
        assert!(matches!(error.exception(),
            crate::error::KernelException::UnknownConstant { name }
            if *name == input.env.name_map()["Quot.mk"]));
        assert!(input.env.get(input.env.name_map()["Quot.lift"]).is_err());
    }
}

#[test]
fn quotient_eliminators_require_both_prerequisites_to_be_installed_and_safe() {
    for kind in ["lift", "ind"] {
        for prerequisite in ["Quot", "Quot.mk"] {
            for fault in ["missing", "unsafe", "partial"] {
                for ndjson in [false, true] {
                    let mut input = input();
                    let mut doc = Document::default();
                    for line in crate::fixtures::text!("tests/api/quotient").lines().skip(1) {
                        let value = doc.parse(line).unwrap();
                        if value.get("quot").is_some_and(|q|
                            &*q.field("kind").unwrap().as_str().unwrap() == kind)
                        {
                            input.flush().unwrap();
                            let name = input.env.name_map()[prerequisite];
                            let mut declaration = input.env.get(name).unwrap().clone();
                            let declarations = input.env.decls_mut();
                            if fault == "missing" {
                                declarations.remove(&name);
                            } else {
                                declaration.unsafe_ = fault == "unsafe";
                                declaration.partial = fault == "partial";
                                declarations.insert(name, std::sync::Arc::new(declaration));
                            }
                            let error = if ndjson { input.record(value) }
                                else { typed_record(&mut input, value) }.unwrap_err();
                            match (fault, error.exception()) {
                                ("missing", crate::error::KernelException::UnknownConstant { name: n }) =>
                                    assert_eq!(*n, name),
                                (_, crate::error::KernelException::Other(message)) =>
                                    assert_eq!(message, if prerequisite == "Quot" {
                                        "quotient package requires the primitive Quot type"
                                    } else {
                                        "quotient eliminators require the primitive Quot.mk constructor"
                                    }),
                                _ => panic!("unexpected quotient prerequisite error: {error}"),
                            }
                            break;
                        }
                        match crate::ingest::decode(&mut doc, line).unwrap() {
                            Record::Other(value) => typed_record(&mut input, value).unwrap(),
                            term => input.commit(term).unwrap(),
                        }
                    }
                }
            }
        }
    }
}
#[test]
fn quotient_primitives_require_the_primitive_quot_type() {
    // An ordinary constant named `Quot` with the canonical type must not let
    // `Quot.mk` and the eliminators in: with `Quot` an inductive that has
    // other inhabitants, `Quot.ind` over an empty `α` would prove anything.
    let source = crate::fixtures::text!("tests/api/quotient").replace(
        r#"{"quot":{"kind":"type","levelParams":[11],"name":15,"type":43}}"#,
        r#"{"axiom":{"isUnsafe":false,"levelParams":[11],"name":15,"type":43}}"#,
    );
    let mut input = input();
    let error = input.read(source.as_bytes(), None).unwrap_err();
    assert!(format!("{error:?}").contains("reserved quotient name is not a quotient declaration"), "{error:?}");
}

#[test]
fn partial_declarations_reject_unsafe_constants() {
    let base = r#"{"in":3,"str":{"pre":0,"str":"U"}}
{"in":4,"str":{"pre":0,"str":"P"}}
{"ie":10,"const":{"name":3,"us":[]}}
{"ie":11,"const":{"name":4,"us":[]}}
{"axiom":{"name":3,"levelParams":[],"type":0,"isUnsafe":true}}
{"def":{"name":4,"levelParams":[],"type":0,"value":0,"hints":"opaque","safety":"partial","all":[4]}}
"#;
    let run = |safety: &str, value: u32| {
        let mut i = input();
        i.read(format!("{PREFIX}{base}").as_bytes(), None).unwrap();
        let mut doc = Document::default();
        let json = format!(
            r#"{{"def":{{"name":1,"levelParams":[],"type":0,"value":{value},"hints":"opaque","safety":"{safety}","all":[1]}}}}"#
        );
        let result = i.record(doc.parse(&json).unwrap());
        verdict(&mut i, result)
    };
    let (code, message) = run("partial", 10);
    assert_ne!(code, 0);
    assert!(message.contains("invalid declaration, it uses unsafe declaration 'U'"), "{message}");
    assert_eq!(run("unsafe", 10).0, 0, "an unsafe declaration may use an unsafe one");
    assert_eq!(run("partial", 11).0, 0, "a partial declaration may use a partial one");
}

#[test]
fn value_fingerprints_follow_declaration_identities() {
    // `λ (x : Sort u), C x`, `C` declared in native module `M`, in two inputs that interned names and levels in
    // different orders.
    let build = |first: bool| {
        let mut i = input();
        if first {
            i.env.name("Unrelated.first");
            i.t.succ(0);
        }
        i.name_native_module(0, "M").unwrap();
        let _module = i.checkpoint().unwrap();
        i.enter_module(0, "M", &[]).unwrap();
        let prop = i.t.node(Node::Sort(0));
        let c = i.env.name("C");
        let one = i.t.succ(0);
        let sort1 = i.t.node(Node::Sort(one));
        let pi = i.t.node(Node::Pi(sort1, prop));
        i.declare(Declaration::Axiom { signature: Signature { name: c, params: vec![], ty: pi }, unsafe_: false }).unwrap();
        let u = i.env.name("u");
        let level = i.t.level(Univ::Param(u));
        let sort = i.t.node(Node::Sort(level));
        let constant = i.t.constant(c, &[]);
        let x = i.t.node(Node::Bound(0));
        let body = i.t.app(constant, x);
        let value = i.t.node(Node::Lam(sort, body));
        let unknown = i.env.name("D");
        let missing = i.t.constant(unknown, &[]);
        (fingerprint_of(&mut i, value).unwrap(), fingerprint_of(&mut i, missing).is_err(), fingerprint_of(&mut i, constant).unwrap())
    };
    let (a, missing, constant) = build(true);
    assert!(missing, "a name without a declaration has no identity");
    assert_eq!(a, build(false).0);
    assert_ne!(a, constant);
}

/// The fingerprints an input keeps are forgotten when a rollback takes back the declarations they read: a constant
/// declared again after the rollback, or not at all, is fingerprinted anew.
#[test]
fn value_fingerprints_are_forgotten_on_rollback() {
    let mut i = input();
    i.name_native_module(0, "M").unwrap();
    let _module = i.checkpoint().unwrap();
    i.enter_module(0, "M", &[]).unwrap();
    let prop = i.t.node(Node::Sort(0));
    let d = i.env.name("D");
    let checkpoint = i.checkpoint().unwrap();
    i.declare(Declaration::Axiom { signature: Signature { name: d, params: vec![], ty: prop }, unsafe_: false }).unwrap();
    let constant = i.t.constant(d, &[]);
    assert!(fingerprint_of(&mut i, constant).is_ok());
    i.rollback(checkpoint).unwrap();
    let constant = i.t.constant(d, &[]);
    assert!(fingerprint_of(&mut i, constant).is_err());
}

#[test]
fn typed_theorems_redeclare_by_value_fingerprint() {
    let mut i = input();
    let prop = i.t.node(Node::Sort(0));
    let (b0, b1) = (i.t.node(Node::Bound(0)), i.t.node(Node::Bound(1)));
    let implication = i.t.node(Node::Pi(b0, b1));
    let ty = i.t.node(Node::Pi(prop, implication));
    let id = i.t.node(Node::Lam(b0, b0));
    let value = i.t.node(Node::Lam(prop, id));
    let applied = i.t.app(id, b0);
    let inner = i.t.node(Node::Lam(b0, applied));
    let other = i.t.node(Node::Lam(prop, inner));
    let name = i.env.name("T");
    let theorem = |value| Declaration::Theorem { signature: Signature { name, params: vec![], ty }, value };
    i.declare(theorem(value)).unwrap();
    i.flush().unwrap();
    let count = i.count;
    i.declare(theorem(value)).unwrap();
    assert_eq!(i.count, count, "an identical proof is a no-op");
    let error = i.declare(theorem(other)).unwrap_err();
    assert!(error.to_string().contains("conflicting duplicate"), "{error}");
}

/// Declares
///
/// ```text
/// inductive U : Type | u
/// inductive Q : U → Prop | mk (n : U) : Q n
/// def G (q : Q U.u) : Type 1 := Q.rec (fun _ _ => Type 1) (fun _ => Type → Type) U.u q
/// def K (_ : Type) : Type := U
/// inductive Cell (A : Type) : Type | mk : A → Cell A
/// inductive Tree (q : Q U.u) (x : G q) (y : U) : Type
/// | mk : (q : Q U.u) → (x : G (Q.mk U.u)) → (y : K third) → [Cell (Tree q x y) →] Tree q x y
/// ```
///
/// and returns the verdict on `Tree`, whose constructor takes the `Cell` field
/// when `nested`. `third` is `x U` when `applied`, and `U` otherwise.
///
/// The constructor's second parameter type converts with the former's by
/// proof irrelevance, but only the constructor's reduces to a function type:
/// `Q.rec` has no rule for the local `q`, and `Q` has an index and a field,
/// so neither K nor structure eta gives it one. `x U` is therefore typed at
/// the constructor's own second parameter and not at the former's.
fn tree_over_stuck_parameter(nested: bool, applied: bool) -> (i32, String) {
    let mut input = input();
    let one = input.t.succ(0);
    let two = input.t.succ(one);
    let three = input.t.succ(two);
    let prop = input.t.node(Node::Sort(0));
    let ty = input.t.node(Node::Sort(one));
    let ty1 = input.t.node(Node::Sort(two));
    let b0 = input.t.node(Node::Bound(0));
    let b1 = input.t.node(Node::Bound(1));
    let b2 = input.t.node(Node::Bound(2));
    let b3 = input.t.node(Node::Bound(3));
    let block = |params, types| Declaration::Inductive(InductiveBlock { params, types });

    let u = input.env.name("U");
    let u_mk = input.env.str_name(u, "u");
    let ut = input.t.constant(u, &[]);
    input
        .declare(block(0, vec![ind(sig(u, &[], ty), vec![ctor(u_mk, &[], ut, 0)])]))
        .unwrap();
    let u_mk = input.t.constant(u_mk, &[]);

    let q = input.env.name("Q");
    let q_mk = input.env.str_name(q, "mk");
    let qt = input.t.constant(q, &[]);
    let q_ty = input.t.node(Node::Pi(ut, prop));
    let q_n = input.t.app(qt, b0);
    let q_mk_ty = input.t.node(Node::Pi(ut, q_n));
    let mut q_ind = ind(sig(q, &[], q_ty), vec![ctor(q_mk, &[], q_mk_ty, 1)]);
    q_ind.indices = 1;
    input.declare(block(0, vec![q_ind])).unwrap();
    input.flush().unwrap();
    let q_rec = input.env.str_name(q, "rec");
    assert!(matches!(
        input.env.get(q_rec).unwrap().kind,
        Kind::Recursor { k: false, .. }
    ));
    let q_rec = input.t.constant(q_rec, &[three]);
    let q_mk = input.t.constant(q_mk, &[]);
    let q_u = input.t.app(qt, u_mk);
    let proof = input.t.app(q_mk, u_mk);

    let motive = input.t.node(Node::Lam(q_n, ty1));
    let motive = input.t.node(Node::Lam(ut, motive));
    let arrow = input.t.node(Node::Pi(ty, ty));
    let minor = input.t.node(Node::Lam(ut, arrow));
    let g_value = input.t.apps(q_rec, &[motive, minor, u_mk, b0]);
    let g_value = input.t.node(Node::Lam(q_u, g_value));
    let g_ty = input.t.node(Node::Pi(q_u, ty1));
    let g = input.env.name("G");
    let k_value = input.t.node(Node::Lam(ty, ut));
    let k = input.env.name("K");
    for (name, ty, value) in [(g, g_ty, g_value), (k, arrow, k_value)] {
        input
            .declare(Declaration::Definition {
                signature: sig(name, &[], ty),
                value,
                hints: Hints::Regular(1),
                safety: Safety::Safe,
            })
            .unwrap();
    }
    let g = input.t.constant(g, &[]);
    let k = input.t.constant(k, &[]);

    let cell = input.env.name("Cell");
    let cell_mk = input.env.str_name(cell, "mk");
    let ct = input.t.constant(cell, &[]);
    let cell_mk_ty = input.t.app(ct, b1);
    let cell_mk_ty = input.t.node(Node::Pi(b0, cell_mk_ty));
    let cell_mk_ty = input.t.node(Node::Pi(ty, cell_mk_ty));
    input
        .declare(block(1, vec![ind(sig(cell, &[], arrow), vec![ctor(cell_mk, &[], cell_mk_ty, 1)])]))
        .unwrap();
    input.flush().unwrap();

    let tree = input.env.name("Tree");
    let tree_mk = input.env.str_name(tree, "mk");
    let tt = input.t.constant(tree, &[]);
    let g_q = input.t.app(g, b0);
    let tree_ty = input.t.node(Node::Pi(ut, ty));
    let tree_ty = input.t.node(Node::Pi(g_q, tree_ty));
    let tree_ty = input.t.node(Node::Pi(q_u, tree_ty));
    let result = if nested {
        let own = input.t.apps(tt, &[b2, b1, b0]);
        let children = input.t.app(ct, own);
        let result = input.t.apps(tt, &[b3, b2, b1]);
        input.t.node(Node::Pi(children, result))
    } else {
        input.t.apps(tt, &[b2, b1, b0])
    };
    let third = if applied { input.t.app(b0, ut) } else { ut };
    let third = input.t.app(k, third);
    let second = input.t.app(g, proof);
    let mk_ty = input.t.node(Node::Pi(third, result));
    let mk_ty = input.t.node(Node::Pi(second, mk_ty));
    let mk_ty = input.t.node(Node::Pi(q_u, mk_ty));
    let declared = input.declare(block(
        3,
        vec![ind(
            sig(tree, &[], tree_ty),
            vec![ctor(tree_mk, &[], mk_ty, u32::from(nested))],
        )],
    ));
    verdict(&mut input, declared)
}

#[test]
fn constructor_parameter_domains_are_typed_at_the_former_parameters() {
    for nested in [false, true] {
        // The first two parameter comparisons pass, the second one between
        // different terms, and so does a third whose domain `K U` is a type
        // at the former's parameters.
        assert_eq!(
            tree_over_stuck_parameter(nested, false),
            (0, String::new()),
            "nested: {nested}"
        );
        // `K (x U)` converts with `U`, but `x U` has no type at `x : G q`.
        let (code, message) = tree_over_stuck_parameter(nested, true);
        assert_ne!(code, 0, "nested: {nested}");
        assert!(
            message.contains("function type expected"),
            "nested: {nested}: {message}"
        );
    }
}
