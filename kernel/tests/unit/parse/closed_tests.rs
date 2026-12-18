//! Declarations read from NDJSON reach the same closedness check as typed ones.
//! The reader has no free-variable record, so the free-local tests bind an export
//! index to a free local directly.
use super::*;
use crate::{error::KernelException, json::Document};

const PREFIX: &str = r#"{"meta":{"format":{"version":"3.1.0"}}}
{"in":1,"str":{"pre":0,"str":"N"}}
{"in":2,"str":{"pre":1,"str":"z"}}
{"in":3,"str":{"pre":1,"str":"rec"}}
{"in":4,"str":{"pre":0,"str":"c"}}
{"in":5,"str":{"pre":0,"str":"Quot"}}
{"in":6,"str":{"pre":0,"str":"u"}}
{"il":1,"succ":0}
{"ie":0,"sort":1}
{"ie":1,"const":{"name":1,"us":[]}}
"#;

/// Expression index 2 is the free local.
fn rejected(record: &str, name: &str) {
    let mut input = Input::new(NonZeroUsize::MIN);
    input.read(PREFIX.as_bytes(), None).unwrap();
    let free = input.t.node(Node::Free(0));
    input.exprs.insert(Index::Small(2), free);
    let mut doc = Document::default();
    let error = input.record(doc.parse(record).unwrap()).unwrap_err();
    let n = input.env.name_map()[name];
    assert!(
        matches!(error.exception(), KernelException::DeclHasFVars { name: m, expr } if *m == n && *expr == free),
        "{record}: {error:?}"
    );
    assert_eq!(error.to_string(), format!("declaration has free variables '{name}'"));
    assert_eq!(input.count, 0);
    assert!(!input.env.decls().contains_key(&n));
}

fn block(former: u32, ctor: u32, recs: &str) -> String {
    format!(
        r#"{{"inductive":{{"types":[{{"name":1,"levelParams":[],"type":{former},"numParams":0,"numIndices":0,"all":[1],"ctors":[2],"numNested":0,"isRec":false,"isUnsafe":false,"isReflexive":false}}],"ctors":[{{"name":2,"levelParams":[],"type":{ctor},"induct":1,"cidx":0,"numParams":0,"numFields":0,"isUnsafe":false}}],"recs":[{recs}]}}}}"#
    )
}
fn rec(ty: u32, rhs: u32) -> String {
    format!(
        r#"{{"name":3,"levelParams":[],"type":{ty},"all":[1],"numParams":0,"numIndices":0,"numMotives":1,"numMinors":1,"rules":[{{"ctor":2,"nfields":0,"rhs":{rhs}}}],"k":false,"isUnsafe":false}}"#
    )
}

#[test]
fn plain_records_with_a_free_local_are_rejected() {
    for record in [
        r#"{"axiom":{"name":4,"levelParams":[],"type":2,"isUnsafe":false}}"#,
        r#"{"axiom":{"name":4,"levelParams":[],"type":2,"isUnsafe":true}}"#,
        r#"{"def":{"name":4,"levelParams":[],"type":2,"value":1,"hints":"opaque","safety":"safe","all":[4]}}"#,
        r#"{"def":{"name":4,"levelParams":[],"type":0,"value":2,"hints":"opaque","safety":"partial","all":[4]}}"#,
        r#"{"thm":{"name":4,"levelParams":[],"type":0,"value":2,"all":[4]}}"#,
        r#"{"opaque":{"name":4,"levelParams":[],"type":0,"value":2,"isUnsafe":false,"all":[4]}}"#,
    ] {
        rejected(record, "c");
    }
}

#[test]
fn inductive_records_with_a_free_local_are_rejected() {
    rejected(&block(2, 1, ""), "N");
    rejected(&block(0, 2, ""), "N.z");
    rejected(&block(0, 1, &rec(2, 1)), "N.rec");
    rejected(&block(0, 1, &rec(0, 2)), "N.rec");
}

#[test]
fn quotient_records_with_a_free_local_are_rejected() {
    rejected(r#"{"quot":{"kind":"type","levelParams":[6],"name":5,"type":2}}"#, "Quot");
}

const LOOSE_BOUND: &str =
    "type checker does not support loose bound variables, replace them with free variables before invoking it";

#[test]
fn safe_definitions_must_be_closed_before_queueing() {
    use crate::declaration::Declaration;

    let mut input = Input::new(NonZeroUsize::MIN);
    let name = input.env.name("bad");
    let ty = input.t.node(Node::Sort(0));
    let var = input.t.node(Node::Bound(0));
    let pi = input.t.node(Node::Pi(ty, ty));
    let loose = input.t.node(Node::Bound(1));
    let open_body = input.t.node(Node::Lam(ty, loose));
    let identity = input.t.node(Node::Lam(ty, var));
    let definition = |ty, value| Declaration::Definition {
        signature: Signature { name, params: vec![], ty },
        value,
        hints: Hints::Abbrev,
        safety: Safety::Safe,
    };
    for (signature, value) in [(ty, var), (var, identity), (pi, open_body)] {
        let checkpoint = input.checkpoint().unwrap();
        let error = input.declare(definition(signature, value)).unwrap_err();
        assert_eq!(error.to_string(), LOOSE_BOUND);
        assert!(input.jobs.is_empty());
        assert_eq!(input.count, 0);
        assert!(!input.env.decls().contains_key(&name));
        input.rollback(checkpoint).unwrap();
    }
    input.declare(definition(pi, identity)).unwrap();
    input.flush().unwrap();
}

#[test]
fn free_local_diagnostic_precedes_loose_bound_diagnostic() {
    let mut input = Input::new(NonZeroUsize::MIN);
    let name = input.env.name("bad");
    let free = input.t.node(Node::Free(0));
    let bound = input.t.node(Node::Bound(0));
    let root = input.t.app(free, bound);
    let error = input.check_closed(name, root).unwrap_err();
    assert!(matches!(error.exception(),
        KernelException::DeclHasFVars { name: n, expr } if *n == name && *expr == root));
}

#[test]
fn loose_indices_in_block_and_quotient_roots_are_rejected() {
    for record in [
        block(2, 1, ""),
        block(0, 2, ""),
        block(0, 1, &rec(2, 1)),
        block(0, 1, &rec(0, 2)),
        r#"{"quot":{"kind":"type","levelParams":[6],"name":5,"type":2}}"#.to_owned(),
    ] {
        let mut input = Input::new(NonZeroUsize::MIN);
        let source = format!("{PREFIX}{{\"ie\":2,\"bvar\":0}}\n");
        input.read(source.as_bytes(), None).unwrap();
        let mut doc = Document::default();
        let error = input.record(doc.parse(&record).unwrap()).unwrap_err();
        assert_eq!(error.to_string(), LOOSE_BOUND, "{record}");
        assert_eq!(input.count, 0);
    }
}
