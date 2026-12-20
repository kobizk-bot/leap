use super::*;
use crate::declaration::{Constructor, Declaration, Inductive, InductiveBlock, Signature};
use std::num::NonZeroUsize;

/// Propositions `P` and `Q` with proofs `hp` and `hq`, outside any module.
struct Base {
    input: Input,
    p: Expr,
    q: Expr,
    hp: Expr,
    hq: Expr,
}

fn axiom(input: &mut Input, name: &str, ty: Expr) -> Expr {
    let name = input.env.name(name);
    input.declare(Declaration::Axiom { signature: Signature { name, params: vec![], ty }, unsafe_: false }).unwrap();
    input.t.constant(name, &[])
}

fn base() -> Base {
    let mut input = Input::new(NonZeroUsize::MIN);
    let prop = input.t.node(Node::Sort(0));
    let p = axiom(&mut input, "P", prop);
    let q = axiom(&mut input, "Q", prop);
    let hp = axiom(&mut input, "hp", p);
    let hq = axiom(&mut input, "hq", q);
    input.flush().unwrap();
    Base { input, p, q, hp, hq }
}

fn theorem(input: &mut Input, name: Name, ty: Expr, value: Expr) -> Result<()> {
    input.declare(Declaration::Theorem { signature: Signature { name, params: vec![], ty }, value })?;
    input.flush()
}

/// Build module `module` importing `imports`, committed when `body` succeeds and rolled back otherwise.
fn module(input: &mut Input, module: u32, imports: &[u32], body: impl FnOnce(&mut Input) -> Result<()>) -> Result<()> {
    let name = input.native_module_name(module).map(str::to_owned).unwrap_or_else(|| format!("Module{module:010}"));
    let cp = input.checkpoint().unwrap();
    let result = input.enter_module(module, &name, imports).and_then(|()| body(input));
    match result {
        Ok(()) => input.commit_checkpoint(&cp),
        Err(e) => {
            input.rollback(cp).unwrap();
            Err(e)
        }
    }
}

/// The name module `module` (importing `imports`) resolves display name `n` to.
fn resolved(input: &mut Input, m: u32, imports: &[u32], n: Name) -> Name {
    let mut seen = 0;
    module(input, m, imports, |input| {
        seen = input.visible_constant(n);
        Ok(())
    })
    .unwrap();
    seen
}

/// `Mathlib.Tactic.Attr.Core` (module 0) and `Mathlib.Tactic.Push` (module 1), neither importing the other,
/// both declare `forall_const._simp_2`, here of different statements.
fn two_simp_lemmas(b: &mut Base) -> (Name, Name) {
    let n = b.input.env.name("forall_const._simp_2");
    let (p, q, hp, hq) = (b.p, b.q, b.hp, b.hq);
    module(&mut b.input, 0, &[], |input| {
        let name = input.declaration_name(n);
        assert_eq!(name, n);
        theorem(input, name, p, hp)
    })
    .unwrap();
    let mut copy = 0;
    module(&mut b.input, 1, &[], |input| {
        assert!(!input.declared(n));
        copy = input.declaration_name(n);
        assert_ne!(copy, n);
        assert_eq!(input.visible_constant(n), copy);
        theorem(input, copy, q, hq)
    })
    .unwrap();
    (n, copy)
}

#[test]
fn modules_outside_each_others_closure_declare_the_same_name() {
    let mut b = base();
    let (n, copy) = two_simp_lemmas(&mut b);
    assert_eq!(b.input.env.names()[copy as usize].as_ref(), "forall_const._simp_2._leap_copy.#1");
    assert_eq!(b.input.display_name(copy), n);
    assert_eq!(b.input.views.owners.declaration_rows_count(), 0);
    for (slot, name) in [(1, n), (2, copy)] {
        assert_eq!(b.input.declaration_identity(name), Some(DeclarationIdentity {
            module: ModuleIdentity::Local(slot),
            row: name,
        }));
    }
    // Without a view the name is its first declaration.
    assert_eq!(b.input.visible_constant(n), n);
}

#[test]
fn lookups_resolve_per_view() {
    let mut b = base();
    let (n, copy) = two_simp_lemmas(&mut b);
    assert_eq!(resolved(&mut b.input, 2, &[0], n), n);
    assert_eq!(resolved(&mut b.input, 3, &[1], n), copy);
    assert_eq!(resolved(&mut b.input, 4, &[3], n), copy);
    // A use of the lemma checks against the copy its module sees.
    let (p, q) = (b.p, b.q);
    for (m, import, ty, accepted) in [(5, 0, p, true), (6, 1, q, true), (7, 0, q, false), (8, 1, p, false)] {
        let user = b.input.env.name(&format!("user{m}"));
        let result = module(&mut b.input, m, &[import], |input| {
            let lemma = input.visible_constant(n);
            let value = input.t.constant(lemma, &[]);
            theorem(input, user, ty, value)
        });
        assert_eq!(result.is_ok(), accepted, "module {m}: {result:?}");
    }
}

#[test]
fn two_visible_copies_are_an_import_clash() {
    let mut b = base();
    let (n, copy) = two_simp_lemmas(&mut b);
    let checkpoint = b.input.checkpoint().unwrap();
    let error = b.input.enter_module(2, "Combined", &[0, 1]).unwrap_err().to_string();
    assert!(error.contains("environment already contains 'forall_const._simp_2'"), "{error}");
    assert!(!b.input.in_module());
    assert_eq!(b.input.visible_constant(n), n);
    b.input.enter_module(2, "Combined", &[1]).unwrap();
    assert_eq!(b.input.visible_constant(n), copy);
    b.input.commit_checkpoint(&checkpoint).unwrap();
    // A module that sees a copy cannot declare another.
    let (q, hq) = (b.q, b.hq);
    let error = module(&mut b.input, 3, &[0], |input| {
        let name = input.declaration_name(n);
        theorem(input, name, q, hq)
    })
    .unwrap_err()
    .to_string();
    assert!(error.contains("duplicate declaration"), "{error}");
}

#[test]
fn subsumed_copies_are_one_declaration() {
    let mut b = base();
    let n = b.input.env.name("realized");
    let (p, hp) = (b.p, b.hp);
    let mut copy = 0;
    module(&mut b.input, 0, &[], |input| theorem(input, n, p, hp)).unwrap();
    module(&mut b.input, 1, &[], |input| {
        copy = input.declaration_name(n);
        theorem(input, copy, p, hp)
    })
    .unwrap();
    // Theorems of the same statement subsume each other: the later stands for both, as stock's import keeps it.
    assert_eq!(resolved(&mut b.input, 2, &[0, 1], n), copy);
}

#[test]
fn equivalent_copies_follow_the_canonical_import_order() {
    for order in [[1, 2], [2, 1]] {
        let mut b = base();
        let claim = b.input.env.name("realized");
        module(&mut b.input, 9, &[], |_| Ok(())).unwrap();
        let mut expected = 0;
        for owner in order {
            let parents: &[u32] = if owner == 1 { &[9] } else { &[] };
            module(&mut b.input, owner, parents, |input| {
                let name = input.declaration_name(claim);
                if owner == 1 { expected = name; }
                theorem(input, name, b.p, b.hp)
            }).unwrap();
        }
        // Module 2 is ready first. Module 1 is ready after its parent 9.
        assert_eq!(resolved(&mut b.input, 10, &[1, 2], claim), expected);
    }
}

#[test]
fn a_rolled_back_module_is_forgotten() {
    let mut b = base();
    let n = b.input.env.name("forall_const._simp_2");
    let (p, q, hp, hq) = (b.p, b.q, b.hp, b.hq);
    module(&mut b.input, 0, &[], |input| theorem(input, n, p, hp)).unwrap();
    let error = module(&mut b.input, 1, &[], |input| {
        let copy = input.declaration_name(n);
        theorem(input, copy, q, hq)?;
        Err("the module fails".into())
    })
    .unwrap_err();
    assert!(error.to_string().contains("the module fails"));
    let error = module(&mut b.input, 2, &[1], |_| Ok(())).unwrap_err().to_string();
    assert!(error.contains("not entered"), "{error}");
    assert!(!b.input.repeated(n));
    // Its stand-in enters afresh and declares the copy again.
    let mut copy = 0;
    module(&mut b.input, 1, &[], |input| {
        copy = input.declaration_name(n);
        theorem(input, copy, q, hq)
    })
    .unwrap();
    assert_eq!(resolved(&mut b.input, 2, &[1], n), copy);
}

#[test]
fn rollback_forgets_base_module_classification() {
    let mut b = base();
    let p = b.input.env.name("P");
    let checkpoint = b.input.checkpoint().unwrap();
    b.input.base_modules(&[("Stock".into(), vec![])]).unwrap();
    b.input.base_owner(p, 0).unwrap();
    b.input.rollback(checkpoint).unwrap();

    assert_eq!(b.input.views.base, 0);
    assert!(!b.input.views.owners.contains_key(p));
    module(&mut b.input, 0, &[], |_| Ok(())).unwrap();
    let error = b.input.base_owner(p, 0).unwrap_err();
    assert!(error.to_string().contains("is not a base module"));
}

#[test]
fn failed_base_modules_leaves_the_registry_empty() {
    let mut b = base();
    let checkpoint = b.input.checkpoint().unwrap();
    let error = b.input
        .base_modules(&[("Base0".into(), vec![]), ("Base1".into(), vec![2])])
        .unwrap_err();
    assert!(error.to_string().contains("module 1 imports module 2"));

    b.input.base_modules(&[("Base0".into(), vec![]), ("Base1".into(), vec![0])]).unwrap();
    b.input.rollback(checkpoint).unwrap();
    b.input.base_modules(&[("Base0".into(), vec![])]).unwrap();
}

/// `T : Prop` with constructors `T.mk` and `T.mk'`, the second only when `two`.
fn inductive(input: &mut Input, two: bool) -> Result<()> {
    let t = input.env.name("T");
    let mk = input.env.str_name(t, "mk");
    let mk2 = input.env.str_name(t, "mk'");
    let t = input.declaration_name(t);
    let mut ctors = vec![input.declaration_name(mk)];
    if two {
        ctors.push(input.declaration_name(mk2));
    }
    let ty = input.t.node(Node::Sort(0));
    let former = input.t.constant(t, &[]);
    let constructors = ctors
        .into_iter()
        .map(|name| Constructor { signature: Signature { name, params: vec![], ty: former }, fields: 0, unsafe_: false })
        .collect();
    input.declare(Declaration::Inductive(InductiveBlock {
        params: 0,
        types: vec![Inductive { signature: Signature { name: t, params: vec![], ty }, indices: 0, constructors, unsafe_: false }],
    }))?;
    input.flush()
}

#[test]
fn generated_names_of_a_copied_type_resolve_per_view() {
    let mut input = Input::new(NonZeroUsize::MIN);
    module(&mut input, 0, &[], |input| inductive(input, false)).unwrap();
    module(&mut input, 1, &[], |input| inductive(input, true)).unwrap();
    let rec = input.env.name("T.rec");
    let mk = input.env.name("T.mk");
    assert_eq!(resolved(&mut input, 2, &[0], rec), rec);
    let copied = resolved(&mut input, 3, &[1], rec);
    assert_eq!(input.env.names()[copied as usize].as_ref(), "T._leap_copy.#1.rec");
    assert_eq!(input.display_name(copied), rec);
    let Kind::Recursor { minors, rules, .. } = &input.env.get(copied).unwrap().kind else { panic!("a recursor") };
    assert_eq!((*minors, rules.len()), (2, 2));
    let copied_mk = resolved(&mut input, 4, &[1], mk);
    assert_eq!(input.env.names()[copied_mk as usize].as_ref(), "T._leap_copy.#1.mk");
    assert_eq!(input.display_name(copied_mk), mk);
    assert_eq!(resolved(&mut input, 5, &[0], mk), mk);
}

#[test]
fn subsumption_compares_statements_by_structure() {
    let mut b = base();
    let n = b.input.env.name("not_or._simp_2");
    let p = b.p;
    let implication = b.input.t.node(Node::Pi(p, p));
    let identity = b.input.t.node(Node::Bound(0));
    let proof = b.input.t.node(Node::Lam(p, identity));
    // An imported statement is stored apart from the equal one built here, as a base declaration's is.
    let imported = b.input.t.import_compound(Node::Pi(p, p));
    assert_ne!(imported, implication);
    module(&mut b.input, 0, &[], |input| theorem(input, n, implication, proof)).unwrap();
    let mut copy = 0;
    module(&mut b.input, 1, &[], |input| {
        copy = input.declaration_name(n);
        theorem(input, copy, imported, proof)
    })
    .unwrap();
    assert_eq!(resolved(&mut b.input, 2, &[0, 1], n), copy);
}

#[test]
fn base_declarations_belong_to_the_base_module_given() {
    let mut b = base();
    let n = b.input.env.name("hp");
    b.input.base_modules(&[("Base0".into(), vec![]), ("Base1".into(), vec![])]).unwrap();
    b.input.base_owner(n, 1).unwrap();
    let (q, hq) = (b.q, b.hq);
    let mut copy = 0;
    module(&mut b.input, 2, &[0], |input| {
        copy = input.declaration_name(n);
        assert_ne!(copy, n);
        theorem(input, copy, q, hq)
    })
    .unwrap();
    assert_eq!(resolved(&mut b.input, 3, &[1], n), n);
    assert_eq!(resolved(&mut b.input, 4, &[2], n), copy);
    // An axiom and a theorem of different statements clash.
    assert!(module(&mut b.input, 5, &[1, 2], |_| Ok(())).is_err());
}

#[test]
fn giving_a_base_owner_again_does_nothing() {
    let mut b = base();
    let n = b.input.env.name("hp");
    b.input.base_modules(&[("Base0".into(), vec![]), ("Base1".into(), vec![])]).unwrap();
    b.input.base_owner(n, 1).unwrap();
    b.input.base_owner(n, 1).unwrap();
    assert!(b.input.base_owner(n, 0).is_err());
    assert_eq!(resolved(&mut b.input, 2, &[1], n), n);
}

#[test]
fn an_identical_redeclaration_keeps_a_base_declaration_unowned() {
    let mut b = base();
    let n = b.input.env.name("hp");
    let p = b.p;
    module(&mut b.input, 0, &[], |input| {
        assert_eq!(input.declaration_name(n), n);
        input.declare(Declaration::Axiom { signature: Signature { name: n, params: vec![], ty: p }, unsafe_: false })?;
        input.flush()
    })
    .unwrap();
    // Another module, not importing the first, still sees the base declaration.
    module(&mut b.input, 1, &[], |input| {
        assert!(input.declared(n));
        Ok(())
    })
    .unwrap();
}

#[test]
fn declaration_dependencies_are_checked_in_each_import_closure() {
    let mut b = base();
    let mut proof = 0;
    module(&mut b.input, 0, &[], |input| {
        proof = axiom(input, "module_proof", b.p);
        Ok(())
    }).unwrap();
    module(&mut b.input, 1, &[0], |_| Ok(())).unwrap();
    module(&mut b.input, 2, &[1], |input| {
        let name = input.env.name("uses_transitive_import");
        theorem(input, name, b.p, proof)
    }).unwrap();

    let error = module(&mut b.input, 3, &[], |input| {
        let name = input.env.name("uses_invisible_proof");
        theorem(input, name, b.p, proof)
    }).unwrap_err();
    assert!(error.to_string().contains("unknown constant module_proof"), "{error}");
}

#[test]
fn unchecked_definition_bodies_cannot_use_an_unimported_constant() {
    use crate::declaration::Safety;

    let mut b = base();
    let mut proof = 0;
    module(&mut b.input, 0, &[], |input| {
        proof = axiom(input, "module_proof", b.p);
        Ok(())
    }).unwrap();
    let error = module(&mut b.input, 1, &[], |input| {
        let name = input.env.name("unsafe_definition");
        input.declare(Declaration::Definition {
            signature: Signature { name, params: vec![], ty: b.p },
            value: proof,
            hints: crate::env::Hints::Opaque,
            safety: Safety::Unsafe,
        })
    }).unwrap_err();
    assert!(error.to_string().contains("unknown constant module_proof"), "{error}");
}

#[test]
fn an_identical_redeclaration_requires_a_visible_original() {
    let mut b = base();
    let name = b.input.env.name("module_axiom");
    let declaration = || Declaration::Axiom {
        signature: Signature { name, params: vec![], ty: b.p },
        unsafe_: false,
    };
    module(&mut b.input, 0, &[], |input| input.declare(declaration())).unwrap();
    module(&mut b.input, 1, &[0], |input| input.declare(declaration())).unwrap();

    let error = module(&mut b.input, 2, &[], |input| input.declare(declaration())).unwrap_err();
    assert!(error.to_string().contains("unknown constant module_axiom"), "{error}");
}

#[test]
fn native_declaration_identities_survive_relocation_and_rollback() {
    fn named_module(b: &mut Base, id: u32) -> (Name, Name) {
        b.input.name_native_module(id, "Proofs").unwrap();
        let display = b.input.env.name("claim");
        let mut names = (0, 0);
        module(&mut b.input, id, &[], |input| {
            let name = input.declaration_name(display);
            theorem(input, name, b.p, b.hp)?;
            names.0 = name;

            let nested = input.checkpoint()?;
            axiom(input, "discarded", b.p);
            input.rollback(nested)?;
            axiom(input, "retained", b.p);
            names.1 = input.env.name("retained");
            Ok(())
        }).unwrap();
        names
    }

    let mut first = base();
    let a = named_module(&mut first, 7);
    let mut second = base();
    module(&mut second.input, 14, &[], |input| {
        axiom(input, "claim", second.p);
        Ok(())
    }).unwrap();
    let b = named_module(&mut second, 22);
    assert_ne!(a.0, b.0);
    for (row, lhs, rhs) in [(0, a.0, b.0), (1, a.1, b.1)] {
        let expected = Some(DeclarationIdentity { module: ModuleIdentity::Native("Proofs"), row });
        assert_eq!(first.input.declaration_identity(lhs), expected);
        assert_eq!(second.input.declaration_identity(rhs), expected);
    }
}

#[test]
fn only_declaration_name_makes_copy_names() {
    let mut b = base();
    let copy = b.input.env.name("x._leap_copy");
    let copy = b.input.env.num_name(copy, 1u8.into());
    let (p, hp) = (b.p, b.hp);
    let error = theorem(&mut b.input, copy, p, hp).unwrap_err().to_string();
    assert!(error.contains("reserved component '_leap_copy'"), "{error}");
    let mut b = base();
    let copy = b.input.env.name("x._leap_copy");
    let copy = b.input.env.num_name(copy, 1u8.into());
    let (p, hp) = (b.p, b.hp);
    let error = module(&mut b.input, 0, &[], |input| theorem(input, copy, p, hp)).unwrap_err().to_string();
    assert!(error.contains("reserved component '_leap_copy'"), "{error}");
    let ndjson = r#"{"meta":{"format":{"version":"3.1.0"}}}
{"in":1,"str":{"pre":0,"str":"x"}}
{"in":2,"str":{"pre":1,"str":"_leap_copy"}}
{"in":3,"num":{"pre":2,"i":1}}
{"ie":0,"sort":0}
{"axiom":{"isUnsafe":false,"levelParams":[],"name":3,"type":0}}
"#;
    let error = Input::new(NonZeroUsize::MIN).read(ndjson.as_bytes(), None).unwrap_err().to_string();
    assert!(error.contains("reserved component '_leap_copy'"), "{error}");
    let ndjson = ndjson.replace(r#"{"axiom":{"isUnsafe":false,"levelParams":[],"name":3,"type":0}}"#,
        r#"{"inductive":{"types":[{"name":3,"levelParams":[],"type":0,"numParams":0,"numIndices":0,"all":[3],"ctors":[],"numNested":0,"isRec":false,"isUnsafe":false,"isReflexive":false}],"ctors":[],"recs":[]}}"#);
    let error = Input::new(NonZeroUsize::MIN).read(ndjson.as_bytes(), None).unwrap_err().to_string();
    assert!(error.contains("reserved component '_leap_copy'"), "{error}");
}

#[test]
fn a_module_redeclares_an_imported_copy() {
    let mut b = base();
    let (n, copy) = two_simp_lemmas(&mut b);
    let (p, q, hp, hq) = (b.p, b.q, b.hp, b.hq);
    module(&mut b.input, 2, &[1], |input| {
        let name = input.declaration_name(n);
        assert_eq!(name, copy);
        theorem(input, name, q, hq)
    })
    .unwrap();
    let error = module(&mut b.input, 3, &[1], |input| {
        let name = input.declaration_name(n);
        theorem(input, name, p, hp)
    })
    .unwrap_err()
    .to_string();
    assert!(!error.contains("reserved component"), "{error}");
}

#[test]
fn without_a_view_a_repeated_name_stays_a_duplicate() {
    let mut b = base();
    let n = b.input.env.name("hp");
    assert_eq!(b.input.declaration_name(n), n);
    let (p, hp) = (b.p, b.hp);
    let error = theorem(&mut b.input, n, p, hp).unwrap_err().to_string();
    assert!(error.contains("duplicate declaration"), "{error}");
}

/// `Bool : Type` with constructors `Bool.false` and `Bool.true`, named as the module's view names them.
fn bool_type(input: &mut Input) -> Result<()> {
    let b = input.env.name("Bool");
    let names = ["false", "true"].map(|c| input.env.str_name(b, c));
    let b = input.declaration_name(b);
    let ctors = names.map(|n| input.declaration_name(n));
    let one = input.t.succ(0);
    let ty = input.t.node(Node::Sort(one));
    let former = input.t.constant(b, &[]);
    let constructors = ctors.into_iter()
        .map(|name| Constructor { signature: Signature { name, params: vec![], ty: former }, fields: 0, unsafe_: false })
        .collect();
    input.declare(Declaration::Inductive(InductiveBlock {
        params: 0,
        types: vec![Inductive { signature: Signature { name: b, params: vec![], ty }, indices: 0, constructors, unsafe_: false }],
    }))?;
    input.flush()
}

/// `n` with the copy components of module views dropped.
fn uncopied(env: &mut crate::env::Environment, n: Name) -> Name {
    match env.name_key(n).clone() {
        NameKey::Root => n,
        NameKey::Num(p, i) => match env.name_key(p).clone() {
            NameKey::Str(q, s) if s.as_ref() == COPY => uncopied(env, q),
            _ => { let p = uncopied(env, p); env.num_name(p, i) }
        },
        NameKey::Str(p, s) => { let p = uncopied(env, p); env.str_name(p, &s) }
    }
}

fn copy_name(source: &str, name: &str) -> String {
    let id = crate::fixtures::name_id(source, name);
    let prefix = format!(r#"{{"in":{id},"#);
    let original = source.lines().find(|line| line.starts_with(&prefix)).unwrap();
    let renamed = format!(
        r#"{{"in":900001,{}
{{"in":900002,"str":{{"pre":900001,"str":"_leap_copy"}}}}
{{"in":{id},"num":{{"i":1,"pre":900002}}}}"#,
        &original[prefix.len()..]
    );
    source.replace(original, &renamed)
}

/// Module 0 declares `Bool`; module 1, not importing it, declares the natural number package with its own `Bool`,
/// which its view installs under the copy name `Bool._leap_copy.#1`. Module 1's `Nat.beq 0 1` is its own
/// `Bool.false`: a type that reduces by its recursor on it is `Nat`.
#[test]
fn a_copied_native_package_reduces_to_its_own_constructors() {
    use crate::declaration::Safety;
    let mut input = Input::new(NonZeroUsize::MIN);
    module(&mut input, 0, &[], bool_type).unwrap();
    let reference = crate::fixtures::text!("tests/nat-init");
    let renamed = copy_name(reference, "Bool");
    let (names, rest): (Vec<&str>, Vec<&str>) = renamed.lines().skip(1).partition(|l| l.starts_with(r#"{"in":"#));
    let header = renamed.lines().next().unwrap();
    let [names, rest] = [names, rest].map(|ls| std::iter::once(header).chain(ls).map(|l| format!("{l}\n")).collect::<String>());
    let result = module(&mut input, 1, &[], |input| {
        // The names the view mints for the package's `Bool` declarations, as `declaration_name` mints them.
        input.read(names.as_bytes(), None)?;
        let all = input.env.name_keys().len() as Name;
        for n in 0..all {
            if has_copy_component(&input.env, n) {
                let original = uncopied(&mut input.env, n);
                input.views.minted.insert(n, original);
            }
        }
        input.read(rest.as_bytes(), None)?;
        let b = input.env.name("Bool");
        let marker = input.env.str_name(b, COPY);
        let own = input.env.num_name(marker, 1u8.into());
        let rec = input.env.str_name(own, "rec");
        let (nat, beq) = (input.env.name_map()["Nat"], input.env.name_map()["Nat.beq"]);
        let one = input.t.succ(0);
        let two = input.t.succ(one);
        let own_ty = input.t.constant(own, &[]);
        let type_ = input.t.node(Node::Sort(one));
        let motive = input.t.node(Node::Lam(own_ty, type_));
        let nat_ty = input.t.constant(nat, &[]);
        let [zero, one_] = [0u32, 1].map(|k| input.t.node(Node::Nat(std::sync::Arc::new(k.into()))));
        let beq = input.t.constant(beq, &[]);
        let test = input.t.apps(beq, &[zero, one_]);
        let rec = input.t.constant(rec, &[two]);
        let ty = input.t.apps(rec, &[motive, nat_ty, own_ty, test]);
        let x = input.env.name("x");
        input.declare(Declaration::Definition {
            signature: Signature { name: x, params: vec![], ty }, value: zero,
            hints: crate::env::Hints::Regular(1), safety: Safety::Safe,
        })?;
        input.flush()
    });
    assert!(result.is_ok(), "{result:?}");
    // The package's `Nat.beq` is not native: its results would be module 0's constructors.
    let beq = input.env.name_map()["Nat.beq"];
    assert!(!crate::native::verdict(&mut input.t, &input.env, &crate::synthetic::Context::LIVE, beq));
}


/// A module whose view installs `Nat.add` and the names under it as copies, `Nat.add._leap_copy.#1`: `Nat.mul`'s
/// schemas find the copy as its addition, so `Nat.mul` computes natively and a huge product checks by `rfl`.
#[test]
fn an_operation_over_a_copied_helper_is_native() {
    let mut input = Input::new(NonZeroUsize::MIN);
    let reference = crate::fixtures::text!("tests/nat-init");
    let renamed = copy_name(reference, "Nat.add");
    let (names, rest): (Vec<&str>, Vec<&str>) = renamed.lines().skip(1).partition(|l| l.starts_with(r#"{"in":"#));
    let header = renamed.lines().next().unwrap();
    let [names, rest] = [names, rest].map(|ls| std::iter::once(header).chain(ls).map(|l| format!("{l}\n")).collect::<String>());
    let result = module(&mut input, 0, &[], |input| {
        input.read(names.as_bytes(), None)?;
        let all = input.env.name_keys().len() as Name;
        for n in 0..all {
            if has_copy_component(&input.env, n) {
                let original = uncopied(&mut input.env, n);
                input.views.minted.insert(n, original);
            }
        }
        input.read(rest.as_bytes(), None)?;
        let add = input.env.name_map()["Nat.add"];
        assert!(!input.env.decls().contains_key(&add));
        let [nat, mul, eq, refl] = ["Nat", "Nat.mul", "Eq", "Eq.refl"].map(|s| input.env.name_map()[s]);
        let one = input.t.succ(0);
        let natt = input.t.constant(nat, &[]);
        let [big, product] = [num_bigint::BigUint::from(1u32) << 40usize, num_bigint::BigUint::from(1u32) << 80usize]
            .map(|k| input.t.node(Node::Nat(std::sync::Arc::new(k))));
        let mulf = input.t.constant(mul, &[]);
        let lhs = input.t.apps(mulf, &[big, big]);
        let eqf = input.t.constant(eq, &[one]);
        let ty = input.t.apps(eqf, &[natt, lhs, product]);
        let reflf = input.t.constant(refl, &[one]);
        let value = input.t.apps(reflf, &[natt, product]);
        let x = input.env.name("x");
        input.declare(Declaration::Theorem { signature: Signature { name: x, params: vec![], ty }, value })?;
        input.flush()
    });
    assert!(result.is_ok(), "{result:?}");
    let copy = input.env.name_map()["Nat.add._leap_copy.#1"];
    assert!(crate::native::verdict(&mut input.t, &input.env, &crate::synthetic::Context::LIVE, copy));
    for op in ["Nat.mul", "Nat.pow", "Nat.shiftLeft", "Nat.land"] {
        let n = input.env.name_map()[op];
        assert!(crate::native::verdict(&mut input.t, &input.env, &crate::synthetic::Context::LIVE, n), "{op}");
    }
}

/// After a failed check, the module registry and the checking stores change only through a rollback.
#[test]
fn a_failed_transaction_refuses_module_registration_and_memory_release() {
    let mut b = base();
    let n = b.input.env.name("refused");
    let (p, hq) = (b.p, b.hq);
    assert!(theorem(&mut b.input, n, p, hq).is_err());
    let hp = b.input.env.name("hp");
    for result in [
        b.input.name_native_module(7, "Native"),
        b.input.base_modules(&[("Base0".into(), vec![])]),
        b.input.base_owner(hp, 0),
        b.input.release_checking_memory(),
    ] {
        let error = result.unwrap_err().to_string();
        assert!(error.contains("rollback required"), "{error}");
    }
}

#[test]
fn a_hidden_blocks_omitted_recursor_name_gets_a_copy() {
    let mut input = Input::new(NonZeroUsize::MIN);
    module(&mut input, 0, &[], |input| inductive(input, false)).unwrap();
    // The export lane leaves an omitted recursor's row out of the installed package.
    let rec = input.env.name("T.rec");
    input.env.decls_mut().remove(&rec);
    let ty = input.t.node(Node::Sort(0));
    let declare = |input: &mut Input| {
        let name = input.declaration_name(rec);
        input.declare(Declaration::Axiom { signature: Signature { name, params: vec![], ty }, unsafe_: false })?;
        input.flush()
    };
    let error = module(&mut input, 1, &[0], declare).unwrap_err().to_string();
    assert!(error.contains("duplicate declaration T.rec"), "{error}");
    module(&mut input, 2, &[], declare).unwrap();
    let copy = resolved(&mut input, 3, &[2], rec);
    assert_eq!(input.env.names()[copy as usize].as_ref(), "T.rec._leap_copy.#1");
}

/// Two modules outside each other's imports each declare `And`, which recognition resolves by spelling, the second
/// under a copy. A job queued in a module importing the first resolves `And` to it; in one importing the second
/// there is no builtin `And`, a copy being none. The two jobs are of different context generations, and a store
/// that checked a job of either view serves a job of the other only fresh, in both directions.
#[test]
fn a_store_does_not_carry_one_views_recognitions_into_another() {
    let mut b = base();
    let and = b.input.env.name("And");
    let prop = b.input.t.node(Node::Sort(0));
    module(&mut b.input, 0, &[], |input| {
        let name = input.declaration_name(and);
        input.declare(Declaration::Axiom { signature: Signature { name, params: vec![], ty: prop }, unsafe_: false })?;
        input.flush()
    })
    .unwrap();
    let mut copy = 0;
    module(&mut b.input, 1, &[], |input| {
        copy = input.declaration_name(and);
        input.declare(Declaration::Axiom { signature: Signature { name: copy, params: vec![], ty: prop }, unsafe_: false })?;
        input.flush()
    })
    .unwrap();
    assert_ne!(copy, and);
    let p = b.p;
    let mut jobs = Vec::new();
    for (m, import) in [(2, 0), (3, 1)] {
        let user = b.input.env.name(&format!("user{m}"));
        module(&mut b.input, m, &[import], |input| {
            input.declare(Declaration::Axiom { signature: Signature { name: user, params: vec![], ty: p }, unsafe_: false })?;
            let job = input.jobs.iter().find(|j| j.decl.name == user).unwrap();
            jobs.push(crate::parse::Job { decl: Arc::clone(&job.decl), value: job.value, theorem: job.theorem, limits: job.limits, context: Arc::clone(&job.context) });
            input.flush()
        })
        .unwrap();
    }
    assert_eq!(jobs[0].context.get("And"), Some(and));
    assert_eq!(jobs[1].context.get("And"), None);
    assert_ne!(jobs[0].context.generation, jobs[1].context.generation);
    b.input.t.freeze();
    let (env, env_lease) = b.input.env.snapshot_for_checking();
    for (first, second) in [(0, 1), (1, 0)] {
        let (base, lease) = b.input.t.fork_leased();
        let (_, store, r) = crate::parse::check_job(base.fork(), &env, crate::nbe::Store::default(), &jobs[first]);
        r.unwrap();
        assert_eq!(store.generation(), Some(jobs[first].context.generation));
        let (_, store, r) = crate::parse::check_job(base.fork(), &env, store, &jobs[second]);
        drop(base);
        b.input.t.retire(lease);
        r.unwrap();
        assert_eq!(store.generation(), Some(jobs[second].context.generation));
    }
    drop(env);
    b.input.env.retire_snapshot(env_lease);
}

/// The reserved prelude without `propext`, its `Nat`, `Nat.zero`, `Nat.succ`, `Iff` and `Eq` owned by base module 0
/// of two; base module 1 holds nothing.
fn prelude_owned_by_base_module_zero() -> Input {
    let source = crate::fixtures::text!("tests/reserved/prelude");
    let propext = format!(r#""name":{},"#, crate::fixtures::name_id(source, "propext"));
    let prelude: String = source
        .lines()
        .filter(|line| !(line.starts_with(r#"{"axiom":"#) && line.contains(&propext)))
        .map(|line| format!("{line}\n"))
        .collect();
    let mut input = Input::new(NonZeroUsize::MIN);
    input.read(prelude.as_bytes(), None).unwrap();
    input.base_modules(&[("Base0".into(), vec![]), ("Base1".into(), vec![])]).unwrap();
    for name in ["Nat", "Nat.zero", "Nat.succ", "Iff", "Eq"] {
        let n = input.env.name_map()[name];
        input.base_owner(n, 0).unwrap();
    }
    input
}

/// A module that does not see `Nat` declares its own `Nat`, `Nat.zero` and `Nat.succ` as definitions of an empty
/// proposition `E`. A numeral there is not typed at its `Nat`, which is no builtin, so `theorem bad : E := 5` is
/// refused.
#[test]
fn a_numeral_is_not_typed_at_a_views_copy_of_nat() {
    use crate::declaration::Safety;
    use crate::env::Hints;
    let mut input = prelude_owned_by_base_module_zero();
    let result = module(&mut input, 2, &[1], |input| {
        let prop = input.t.node(Node::Sort(0));
        let e = input.env.name("E");
        input.declare(Declaration::Inductive(InductiveBlock {
            params: 0,
            types: vec![Inductive { signature: Signature { name: e, params: vec![], ty: prop }, indices: 0, constructors: vec![], unsafe_: false }],
        }))?;
        let et = input.t.constant(e, &[]);
        for name in ["Nat", "Nat.zero", "Nat.succ"] {
            let display = input.env.name(name);
            let name = input.declaration_name(display);
            assert_ne!(name, display);
            input.declare(Declaration::Definition {
                signature: Signature { name, params: vec![], ty: prop }, value: et, hints: Hints::Abbrev, safety: Safety::Safe,
            })?;
        }
        let bad = input.env.name("bad");
        let five = input.t.node(Node::Nat(Arc::new(5u32.into())));
        theorem(input, bad, et, five)
    });
    assert_eq!(result.map_err(|e| e.to_string()), Err("unknown constant Nat".into()));
}

/// A module that does not see `Nat` has no numerals: a declaration using one is refused at installation, as a use of
/// an unknown constant.
#[test]
fn a_module_without_nat_has_no_numerals() {
    let mut input = prelude_owned_by_base_module_zero();
    let result = module(&mut input, 2, &[1], |input| {
        let prop = input.t.node(Node::Sort(0));
        let p = input.env.name("P");
        input.declare(Declaration::Axiom { signature: Signature { name: p, params: vec![], ty: prop }, unsafe_: false })?;
        let pt = input.t.constant(p, &[]);
        let five = input.t.node(Node::Nat(Arc::new(5u32.into())));
        let t = input.env.name("t");
        theorem(input, t, pt, five)
    });
    assert_eq!(result.map_err(|e| e.to_string()), Err("unknown constant Nat".into()));
}

/// A module that does not see `Iff` and `Eq` declares its own and then the real name `propext` over them: its reserved
/// signature is built from the `Iff` and `Eq` spelled so, which the module does not see, so it is refused.
#[test]
fn propext_is_not_validated_against_a_views_copies() {
    let mut input = prelude_owned_by_base_module_zero();
    let result = module(&mut input, 2, &[1], |input| {
        let prop = input.t.node(Node::Sort(0));
        let iff = input.env.name("Iff");
        let iff = input.declaration_name(iff);
        let binary = input.t.node(Node::Pi(prop, prop));
        let binary = input.t.node(Node::Pi(prop, binary));
        input.declare(Declaration::Axiom { signature: Signature { name: iff, params: vec![], ty: binary }, unsafe_: false })?;
        let eq = input.env.name("Eq");
        let eq = input.declaration_name(eq);
        let u = input.env.name("u");
        let ul = input.t.level(crate::level_ast::Univ::Param(u));
        let sort_u = input.t.node(Node::Sort(ul));
        let (b0, b1) = (input.t.node(Node::Bound(0)), input.t.node(Node::Bound(1)));
        let relation = input.t.node(Node::Pi(b1, prop));
        let relation = input.t.node(Node::Pi(b0, relation));
        let eq_ty = input.t.node(Node::Pi(sort_u, relation));
        input.declare(Declaration::Axiom { signature: Signature { name: eq, params: vec![u], ty: eq_ty }, unsafe_: false })?;
        let one = input.t.succ(0);
        let (iffc, eqc) = (input.t.constant(iff, &[]), input.t.constant(eq, &[one]));
        let b2 = input.t.node(Node::Bound(2));
        let hypothesis = input.t.apps(iffc, &[b1, b0]);
        let conclusion = input.t.apps(eqc, &[prop, b2, b1]);
        let ty = input.t.node(Node::Pi(hypothesis, conclusion));
        let ty = input.t.node(Node::Pi(prop, ty));
        let ty = input.t.node(Node::Pi(prop, ty));
        let propext = input.env.name("propext");
        assert_eq!(input.declaration_name(propext), propext);
        input.declare(Declaration::Axiom { signature: Signature { name: propext, params: vec![], ty }, unsafe_: false })?;
        input.flush()
    });
    assert_eq!(result.map_err(|e| e.to_string()), Err("unknown constant Iff".into()));
}

/// The arithmetic definitions as a base, their `PProd.rec` owned by base module 0 of two. A module importing either
/// base module proves `Nat.pow 2 2^20 = 2^2^20` by `Eq.refl` through the native shortcut, in either order: `Nat.pow`'s
/// schemas hold of the installed definitions, which a check unfolds whatever its view names.
#[test]
fn a_native_result_does_not_depend_on_what_the_view_names() {
    use std::sync::atomic::AtomicBool;
    static NEVER: AtomicBool = AtomicBool::new(false);
    for order in [[2, 3], [3, 2]] {
        let mut input = Input::new(NonZeroUsize::MIN);
        input.read(crate::fixtures::text!("tests/nat-init").as_bytes(), None).unwrap();
        input.base_modules(&[("Base0".into(), vec![]), ("Base1".into(), vec![])]).unwrap();
        let rec = input.env.name_map()["PProd.rec"];
        input.base_owner(rec, 0).unwrap();
        let mut results = Vec::new();
        for m in order {
            let user = input.env.name(&format!("power{m}"));
            let result = module(&mut input, m, &[m - 2], |input| {
                let names = |s: &str| input.env.name_map()[s];
                let (nat, pow, eq, refl) = (names("Nat"), names("Nat.pow"), names("Eq"), names("Eq.refl"));
                let one = input.t.succ(0);
                let natt = input.t.constant(nat, &[]);
                let [two, exponent, power] = [2u32.into(), num_bigint::BigUint::from(1u32) << 20usize, num_bigint::BigUint::from(1u32) << (1usize << 20)]
                    .map(|k| input.t.node(Node::Nat(Arc::new(k))));
                let powf = input.t.constant(pow, &[]);
                let lhs = input.t.apps(powf, &[two, exponent]);
                let eqf = input.t.constant(eq, &[one]);
                let ty = input.t.apps(eqf, &[natt, lhs, power]);
                let reflf = input.t.constant(refl, &[one]);
                let value = input.t.apps(reflf, &[natt, power]);
                crate::limits::with_limits(100_000, 0, &NEVER, || theorem(input, user, ty, value))
            });
            results.push((m, result.is_ok()));
        }
        assert_eq!(results, order.map(|m| (m, true)), "{order:?}");
    }
}

/// The job of `name`, queued in `input`, with value `value`.
fn queued_job(input: &Input, name: Name, value: Option<Expr>) -> crate::parse::Job {
    let job = input.jobs.iter().find(|j| j.decl.name == name).unwrap();
    crate::parse::Job { decl: Arc::clone(&job.decl), value, theorem: job.theorem, limits: job.limits, context: Arc::clone(&job.context) }
}

/// Modules 0 and 1 declare `eagerReduce` as the same theorem, module 1 under a copy. Module 2 imports both: it sees
/// the original, but its route for the name selects the copy, so it has no builtin `eagerReduce`. Module 3, importing
/// module 0 alone, has the original.
#[test]
fn a_view_routing_a_builtin_to_a_copy_has_none() {
    let mut b = base();
    let n = b.input.env.name(crate::nbe::EAGER_REDUCE_NAME);
    let (p, hp) = (b.p, b.hp);
    module(&mut b.input, 0, &[], |input| theorem(input, n, p, hp)).unwrap();
    let mut copy = 0;
    module(&mut b.input, 1, &[], |input| {
        copy = input.declaration_name(n);
        theorem(input, copy, p, hp)
    })
    .unwrap();
    let mut contexts = Vec::new();
    for (m, imports) in [(2, &[0, 1][..]), (3, &[0][..])] {
        let user = b.input.env.name(&format!("user{m}"));
        module(&mut b.input, m, imports, |input| {
            if m == 2 {
                assert_eq!(input.visible_constant(n), copy);
                assert!(input.views.visible(n));
            }
            input.declare(Declaration::Axiom { signature: Signature { name: user, params: vec![], ty: p }, unsafe_: false })?;
            contexts.push(Arc::clone(&queued_job(input, user, None).context));
            input.flush()
        })
        .unwrap();
    }
    assert_eq!(contexts[0].get(crate::nbe::EAGER_REDUCE_NAME), None);
    assert_eq!(contexts[1].get(crate::nbe::EAGER_REDUCE_NAME), Some(n));
}

/// In a module whose route for `Nat` leads to its own copy, a check of a numeral refuses it as an unknown constant,
/// whatever reached the check: the job here is built by hand, past the installation walk.
#[test]
fn a_check_refuses_a_numeral_under_a_route_to_a_copy() {
    use crate::declaration::Safety;
    use crate::env::Hints;
    let mut input = prelude_owned_by_base_module_zero();
    let five = input.t.node(Node::Nat(Arc::new(5u32.into())));
    let mut job = None;
    module(&mut input, 2, &[1], |input| {
        let prop = input.t.node(Node::Sort(0));
        let e = input.env.name("E");
        input.declare(Declaration::Axiom { signature: Signature { name: e, params: vec![], ty: prop }, unsafe_: false })?;
        let et = input.t.constant(e, &[]);
        for name in ["Nat", "Nat.zero", "Nat.succ"] {
            let display = input.env.name(name);
            let name = input.declaration_name(display);
            input.declare(Declaration::Definition {
                signature: Signature { name, params: vec![], ty: prop }, value: et, hints: Hints::Abbrev, safety: Safety::Safe,
            })?;
        }
        let d = input.env.name("d");
        input.declare(Declaration::Definition {
            signature: Signature { name: d, params: vec![], ty: prop }, value: et, hints: Hints::Abbrev, safety: Safety::Safe,
        })?;
        job = Some(queued_job(input, d, Some(five)));
        input.flush()
    })
    .unwrap();
    input.t.freeze();
    let (env, env_lease) = input.env.snapshot_for_checking();
    let nat = env.name_map()["Nat"];
    let (base, lease) = input.t.fork_leased();
    let (_, _, r) = crate::parse::check_job(base.fork(), &env, crate::nbe::Store::default(), &job.unwrap());
    drop(base);
    input.t.retire(lease);
    assert_eq!(r.map_err(|e| e.to_string()), Err(env.unknown_constant(nat).to_string()));
    drop(env);
    input.env.retire_snapshot(env_lease);
}

/// Masking partial axioms is refused while checks are queued, which read the declarations unmasked.
#[test]
fn a_mask_waits_for_the_queued_checks() {
    let mut b = base();
    let checkpoint = b.input.checkpoint().unwrap();
    let q = b.input.env.name("queued");
    let p = b.p;
    b.input.declare(Declaration::Axiom { signature: Signature { name: q, params: vec![], ty: p }, unsafe_: false }).unwrap();
    let error = b.input.enter_module_view(0, "Module0000000000", &[], &[(0, q)], true, &[]).unwrap_err().to_string();
    assert_eq!(error, "masking partial axioms requires the earlier checks to be finished");
    b.input.rollback(checkpoint).unwrap();
}

/// A rollback nested in a module, and a base ownership, start a new context generation even when every spelling
/// resolves as before, and a store that checked a job of the earlier one serves a job of the later one fresh.
#[test]
fn a_rollback_or_an_ownership_starts_a_context_generation() {
    let mut b = base();
    let p = b.p;
    let axiom = move |input: &mut Input, name: &str| -> crate::parse::Job {
        let n = input.env.name(name);
        input.declare(Declaration::Axiom { signature: Signature { name: n, params: vec![], ty: p }, unsafe_: false }).unwrap();
        queued_job(input, n, None)
    };
    let mut jobs = Vec::new();
    b.input.base_modules(&[("Base0".into(), vec![])]).unwrap();
    jobs.push(axiom(&mut b.input, "unowned"));
    let hp = b.input.env.name("hp");
    b.input.base_owner(hp, 0).unwrap();
    jobs.push(axiom(&mut b.input, "owned"));
    module(&mut b.input, 1, &[0], |input| {
        jobs.push(axiom(input, "before"));
        let nested = input.checkpoint()?;
        axiom(input, "rolled_back");
        input.rollback(nested)?;
        jobs.push(axiom(input, "after"));
        input.flush()
    })
    .unwrap();
    b.input.flush().unwrap();
    b.input.t.freeze();
    let (env, env_lease) = b.input.env.snapshot_for_checking();
    for pair in [[0, 1], [2, 3]] {
        let [earlier, later] = pair.map(|i| &jobs[i]);
        assert!(later.context.generation > earlier.context.generation);
        let (base, lease) = b.input.t.fork_leased();
        let (_, warm, r) = crate::parse::check_job(base.fork(), &env, crate::nbe::Store::default(), earlier);
        r.unwrap();
        let (_, store, r) = crate::parse::check_job(base.fork(), &env, warm, later);
        drop(base);
        b.input.t.retire(lease);
        r.unwrap();
        assert_eq!(store.generation(), Some(later.context.generation));
    }
    drop(env);
    b.input.env.retire_snapshot(env_lease);
}

/// Constructors of a copied inductive stay inside the copied inductive's namespace (whether or not
/// the constructor display name also collides with a hidden declaration), so a later inductive can
/// nest the copied inductive without failing `replace_prefix`.
#[test]
fn copied_inductive_can_be_nested() {
    let mut input = Input::new(NonZeroUsize::MIN);
    // Module 0 declares `Box : Type → Type` with constructor `Box.mk`.
    module(&mut input, 0, &[], |input| {
        let one = input.t.succ(0);
        let type0 = input.t.node(Node::Sort(one));
        let box_name = input.env.name("Box");
        let box_mk = input.env.str_name(box_name, "mk");
        let box_name = input.declaration_name(box_name);
        let box_mk = input.declaration_name(box_mk);
        let box_ty = input.t.node(Node::Pi(type0, type0));
        let b0 = input.t.node(Node::Bound(0));
        let box_c = input.t.constant(box_name, &[]);
        let box_a = input.t.app(box_c, b0);
        let mk_ty = input.t.node(Node::Pi(type0, box_a));
        input.declare(Declaration::Inductive(InductiveBlock {
            params: 1,
            types: vec![Inductive {
                signature: Signature { name: box_name, params: vec![], ty: box_ty },
                indices: 0,
                constructors: vec![Constructor {
                    signature: Signature { name: box_mk, params: vec![], ty: mk_ty },
                    fields: 0,
                    unsafe_: false,
                }],
                unsafe_: false,
            }],
        }))?;
        input.flush()
    })
    .unwrap();
    // Module 1 (not importing 0) declares its own `Box` with constructors `Box.mk` (colliding) and
    // `Box.val` (non-colliding), then declares `Tree` nesting `Box Tree`.
    module(&mut input, 1, &[], |input| {
        let one = input.t.succ(0);
        let type0 = input.t.node(Node::Sort(one));
        let box_disp = input.env.name("Box");
        let mk_disp = input.env.str_name(box_disp, "mk");
        let val_disp = input.env.str_name(box_disp, "val");
        let box_name = input.declaration_name(box_disp);
        let box_mk = input.declaration_name(mk_disp);
        let box_val = input.declaration_name(val_disp);
        assert_eq!(input.env.names()[box_name as usize].as_ref(), "Box._leap_copy.#1");
        assert_eq!(input.env.names()[box_mk as usize].as_ref(), "Box._leap_copy.#1.mk");
        assert_eq!(input.env.names()[box_val as usize].as_ref(), "Box._leap_copy.#1.val");
        let box_ty = input.t.node(Node::Pi(type0, type0));
        let b0 = input.t.node(Node::Bound(0));
        let b1 = input.t.node(Node::Bound(1));
        let box_c = input.t.constant(box_name, &[]);
        let box_a0 = input.t.app(box_c, b0);
        let box_a1 = input.t.app(box_c, b1);
        let mk_ty = input.t.node(Node::Pi(type0, box_a0));
        let val_inner = input.t.node(Node::Pi(b0, box_a1));
        let val_ty = input.t.node(Node::Pi(type0, val_inner));
        input.declare(Declaration::Inductive(InductiveBlock {
            params: 1,
            types: vec![Inductive {
                signature: Signature { name: box_name, params: vec![], ty: box_ty },
                indices: 0,
                constructors: vec![
                    Constructor { signature: Signature { name: box_mk, params: vec![], ty: mk_ty }, fields: 0, unsafe_: false },
                    Constructor { signature: Signature { name: box_val, params: vec![], ty: val_ty }, fields: 1, unsafe_: false },
                ],
                unsafe_: false,
            }],
        }))?;
        input.flush()?;
        let tree_name = input.env.name("Tree");
        let node_name = input.env.str_name(tree_name, "node");
        let tree_c = input.t.constant(tree_name, &[]);
        let box_tree = input.t.app(box_c, tree_c);
        let node_ty = input.t.node(Node::Pi(box_tree, tree_c));
        input.declare(Declaration::Inductive(InductiveBlock {
            params: 0,
            types: vec![Inductive {
                signature: Signature { name: tree_name, params: vec![], ty: type0 },
                indices: 0,
                constructors: vec![Constructor {
                    signature: Signature { name: node_name, params: vec![], ty: node_ty },
                    fields: 1,
                    unsafe_: false,
                }],
                unsafe_: false,
            }],
        }))?;
        input.flush()
    })
    .unwrap();
}

/// Exact-key installs arriving after a prefix-relocated copy of the same display name still register
/// in `copies[display]`, so import clashes and partial-axiom masks behave identically in both
/// installation orders (`B then D` and `D then B`).
#[test]
fn exact_key_after_prefix_relocated_copy_tracks_clashes_and_partial_masks() {
    use crate::declaration::{MutualDefinition, Safety};
    for b_first in [true, false] {
        let mut input = Input::new(NonZeroUsize::MIN);
        let prop = input.t.node(Node::Sort(0));
        let p_type = input.t.node(Node::Pi(prop, prop));
        let b0 = input.t.node(Node::Bound(0));
        let p_val = input.t.node(Node::Lam(prop, b0));
        // Module 0 takes exact `Box`.
        module(&mut input, 0, &[], |input| {
            let box_name = input.env.name("Box");
            let box_name = input.declaration_name(box_name);
            input.declare(Declaration::Axiom { signature: Signature { name: box_name, params: vec![], ty: prop }, unsafe_: false })?;
            input.flush()
        })
        .unwrap();
        let declare_b = |input: &mut Input| {
            let box_disp = input.env.name("Box");
            let val_disp = input.env.str_name(box_disp, "val");
            let box_name = input.declaration_name(box_disp);
            let val_name = input.declaration_name(val_disp);
            assert_eq!(input.env.names()[box_name as usize].as_ref(), "Box._leap_copy.#1");
            assert_eq!(input.env.names()[val_name as usize].as_ref(), "Box._leap_copy.#1.val");
            input.declare(Declaration::Axiom { signature: Signature { name: box_name, params: vec![], ty: prop }, unsafe_: false })?;
            input.declare(Declaration::Axiom { signature: Signature { name: val_name, params: vec![], ty: p_type }, unsafe_: false })?;
            input.flush()
        };
        let declare_d = |input: &mut Input| {
            let val_disp = input.env.name("Box.val");
            let val_name = input.declaration_name(val_disp);
            if b_first {
                assert_eq!(val_name, val_disp);
            }
            input.declare(Declaration::MutualDefinitions {
                defs: vec![MutualDefinition {
                    signature: Signature { name: val_name, params: vec![], ty: p_type },
                    value: p_val,
                    hints: crate::env::Hints::Opaque,
                }],
                safety: Safety::Partial,
            })?;
            input.flush()
        };
        if b_first {
            module(&mut input, 1, &[], declare_b).unwrap();
            module(&mut input, 2, &[], declare_d).unwrap();
        } else {
            module(&mut input, 2, &[], declare_d).unwrap();
            module(&mut input, 1, &[], declare_b).unwrap();
        }
        // Importing both B (1) and D (2) must report an import clash on `Box.val` in both orders.
        let cp = input.checkpoint().unwrap();
        let clash = input.enter_module(3, "Clash", &[1, 2]).unwrap_err().to_string();
        assert!(clash.contains("Box.val"), "b_first={b_first}: {clash}");
        input.rollback(cp).unwrap();
        // Importing only D (2) and masking D's partial `Box.val` as a partial axiom must succeed in both orders.
        let val_disp = input.env.name("Box.val");
        let cp = input.checkpoint().unwrap();
        input.enter_module_view(4, "MaskD", &[2], &[(2, val_disp)], true, &[]).unwrap();
        let visible = input.visible_constant(val_disp);
        assert!(matches!(input.env.get(visible).unwrap().kind, Kind::Axiom), "b_first={b_first}");
        input.rollback(cp).unwrap();
    }
}

/// Crafted names containing `_leap_copy` are not prefix-relocated and stay rejected by `screen_copy_name`.
#[test]
fn crafted_copy_name_under_copied_prefix_is_rejected() {
    let mut input = Input::new(NonZeroUsize::MIN);
    let prop = input.t.node(Node::Sort(0));
    module(&mut input, 0, &[], |input| {
        let box_name = input.env.name("Box");
        let box_name = input.declaration_name(box_name);
        input.declare(Declaration::Axiom { signature: Signature { name: box_name, params: vec![], ty: prop }, unsafe_: false })?;
        input.flush()
    })
    .unwrap();
    let error = module(&mut input, 1, &[], |input| {
        let box_disp = input.env.name("Box");
        let box_name = input.declaration_name(box_disp);
        assert_eq!(input.env.names()[box_name as usize].as_ref(), "Box._leap_copy.#1");
        input.declare(Declaration::Axiom { signature: Signature { name: box_name, params: vec![], ty: prop }, unsafe_: false })?;
        let crafted = input.env.name("Box._leap_copy.foo");
        let chosen = input.declaration_name(crafted);
        assert_eq!(chosen, crafted);
        input.declare(Declaration::Axiom { signature: Signature { name: chosen, params: vec![], ty: prop }, unsafe_: false })?;
        input.flush()
    })
    .unwrap_err()
    .to_string();
    assert!(error.contains("reserved component '_leap_copy'"), "{error}");
}

/// Prefix relocation survives an in-view nested rollback that clears `minted`, and falls back to
/// `._leap_copy.#k` (preserving `display_name`) if the relocated candidate name is already taken.
#[test]
fn prefix_relocation_survives_nested_rollback_and_taken_candidate_fallback() {
    let mut input = Input::new(NonZeroUsize::MIN);
    let prop = input.t.node(Node::Sort(0));
    module(&mut input, 0, &[], |input| {
        let box_name = input.env.name("Box");
        let box_name = input.declaration_name(box_name);
        input.declare(Declaration::Axiom { signature: Signature { name: box_name, params: vec![], ty: prop }, unsafe_: false })?;
        input.flush()
    })
    .unwrap();
    module(&mut input, 1, &[], |input| {
        let box_disp = input.env.name("Box");
        let box_name = input.declaration_name(box_disp);
        assert_eq!(input.env.names()[box_name as usize].as_ref(), "Box._leap_copy.#1");
        input.declare(Declaration::Axiom { signature: Signature { name: box_name, params: vec![], ty: prop }, unsafe_: false })?;
        input.flush()?;
        // Nested rollback clears `views.minted`, but `Box._leap_copy.#1` is still owned by this view.
        let nested = input.checkpoint()?;
        let tmp = input.env.name("Tmp");
        input.declare(Declaration::Axiom { signature: Signature { name: tmp, params: vec![], ty: prop }, unsafe_: false })?;
        input.rollback(nested)?;
        let extra_disp = input.env.str_name(box_disp, "extra");
        let extra = input.declaration_name(extra_disp);
        assert_eq!(input.env.names()[extra as usize].as_ref(), "Box._leap_copy.#1.extra");
        assert_eq!(input.display_name(extra), extra_disp);
        // Reserve candidate `Box._leap_copy.#1.mk` as taken so fallback appends `._leap_copy.#1`.
        let mk_disp = input.env.str_name(box_disp, "mk");
        let taken_cand = input.env.str_name(box_name, "mk");
        input.views.minted.insert(taken_cand, taken_cand);
        let fallback = input.declaration_name(mk_disp);
        assert_eq!(input.env.names()[fallback as usize].as_ref(), "Box._leap_copy.#1.mk._leap_copy.#1");
        assert_eq!(input.display_name(fallback), mk_disp);
        input.views.minted.remove(&taken_cand);
        input.flush()
    })
    .unwrap();
}

#[test]
fn a_failed_transaction_enters_no_module() {
    let mut b = base();
    let (q, hp) = (b.q, b.hp);
    let wrong = b.input.env.name("wrong");
    let checkpoint = b.input.checkpoint().unwrap();
    assert!(theorem(&mut b.input, wrong, q, hp).is_err());
    let error = b.input.enter_module(1, "Module0000000001", &[]).unwrap_err().to_string();
    assert!(error.contains("rollback required"), "{error}");
    assert!(!b.input.in_module());
    b.input.rollback(checkpoint).unwrap();
    module(&mut b.input, 1, &[], |_| Ok(())).unwrap();
}

#[test]
#[should_panic(expected = "spelling context generation overflow")]
fn spelling_context_generations_do_not_wrap() {
    let mut b = base();
    b.input.generations = u64::MAX;
    b.input.refresh_context(true);
}

#[test]
fn registering_a_copy_of_a_spelling_refreshes_context() {
    let mut b = base();
    let prop = b.input.t.node(Node::Sort(0));
    let out_param = b.input.env.name("outParam");
    b.input.declare(Declaration::Axiom {
        signature: Signature { name: out_param, params: vec![], ty: prop },
        unsafe_: false,
    }).unwrap();
    b.input.flush().unwrap();
    assert_eq!(crate::synthetic::resolve(&b.input.env, &b.input.context(), "outParam"), Some(out_param));
    let copy = b.input.env.str_name(out_param, "_leap_copy.#1");
    module(&mut b.input, 1, &[], |input| {
        input.insert_decl(crate::env::Decl {
            name: copy,
            params: vec![],
            ty: prop,
            kind: crate::env::Kind::Axiom,
            unsafe_: false,
            partial: false,
            identity: None,
        })?;
        // Before `register_artifact_declaration`, `outParam` still resolves to the base declaration.
        assert_eq!(crate::synthetic::resolve(&input.env, &input.context(), "outParam"), Some(out_param));
        input.register_artifact_declaration(copy, out_param);
        // Once `register` routes `outParam` to `copy`, the spelling context eagerly drops `outParam`.
        assert_eq!(crate::synthetic::resolve(&input.env, &input.context(), "outParam"), None);
        Ok(())
    }).unwrap();
}

/// Jobs that reach the builtin `Nat` only through their spelling context, built past the installation walk with
/// `context` as their own: `two_probe : Nat := 2`, and `succ_probe : Eq.{1} Nat (Nat.succ 3) 4 := Eq.refl.{1} Nat 4`,
/// which holds only by the literal's `Nat.succ` reduction. Build them before any checkpoint a later rollback rewinds.
fn builtin_nat_jobs(input: &mut Input) -> impl Fn(&Arc<crate::synthetic::Context>) -> [crate::parse::Job; 2] + use<> {
    let names = |input: &Input, s: &str| input.env.name_map()[s];
    let (nat, succ, eq, refl) = (names(input, "Nat"), names(input, "Nat.succ"), names(input, "Eq"), names(input, "Eq.refl"));
    let natt = input.t.constant(nat, &[]);
    let [two, three, four] = [2u32, 3, 4].map(|k| input.t.node(Node::Nat(Arc::new(k.into()))));
    let succf = input.t.constant(succ, &[]);
    let lhs = input.t.app(succf, three);
    let one = input.t.succ(0);
    let eqf = input.t.constant(eq, &[one]);
    let ty = input.t.apps(eqf, &[natt, lhs, four]);
    let reflf = input.t.constant(refl, &[one]);
    let proof = input.t.apps(reflf, &[natt, four]);
    let decls = [("two_probe", natt, two), ("succ_probe", ty, proof)].map(|(text, ty, value)| {
        let name = input.env.name(text);
        let kind = crate::env::Kind::Definition { value, hints: crate::env::Hints::Abbrev };
        (Arc::new(crate::env::Decl { name, params: vec![], ty, kind, unsafe_: false, partial: false, identity: None }), value)
    });
    move |context| {
        decls.clone().map(|(decl, value)| crate::parse::Job {
            decl, value: Some(value), theorem: false, limits: crate::limits::Limits::declaring(), context: Arc::clone(context),
        })
    }
}

/// The spelling context of a probe axiom declared in the current view, as its queued check captured it.
fn probe_context(input: &mut Input, text: &str) -> Arc<crate::synthetic::Context> {
    let probe = input.env.name(text);
    let prop = input.t.node(Node::Sort(0));
    input.declare(Declaration::Axiom { signature: Signature { name: probe, params: vec![], ty: prop }, unsafe_: false }).unwrap();
    let context = Arc::clone(&queued_job(input, probe, None).context);
    input.flush().unwrap();
    context
}

/// Check the `builtin_nat_jobs` of each context of `cases` (whether its view sees `Nat`'s owner), the seeing views'
/// first, each job with the store the previous one left: a seeing view's jobs are accepted, a hiding view's are
/// refused as reading an unknown `Nat`, and its context resolves none of `owned`'s spellings.
fn check_builtin_nat_jobs(
    mut input: Input, jobs: impl Fn(&Arc<crate::synthetic::Context>) -> [crate::parse::Job; 2],
    mut cases: Vec<(Arc<crate::synthetic::Context>, bool)>, owned: &[&str],
) {
    cases.sort_by_key(|(_, sees)| !sees);
    let nat = input.env.name_map()["Nat"];
    input.t.freeze();
    let (env, env_lease) = input.env.snapshot_for_checking();
    let (base, lease) = input.t.fork_leased();
    let mut store = crate::nbe::Store::default();
    for (i, (context, sees)) in cases.iter().enumerate() {
        for text in owned {
            assert_eq!(context.get(text).is_some(), *sees, "case {i}: {text}");
        }
        for job in jobs(context) {
            let (_, warm, r) = crate::parse::check_job(base.fork(), &env, store, &job);
            store = warm;
            let expected = if *sees { Ok(()) } else { Err(env.unknown_constant(nat).to_string()) };
            assert_eq!(r.map_err(|e| e.to_string()), expected, "case {i}: {}", env.names()[job.decl.name as usize]);
        }
    }
    drop(base);
    input.t.retire(lease);
    drop(env);
    input.env.retire_snapshot(env_lease);
}

/// Native module views entered with `begin_module_artifact` over a prelude module: a view that does not import it
/// resolves no spelling to the prelude's declarations, so a numeral and the literal `Nat.succ` reduction are refused,
/// whatever context was cached before: one resolved outside any view, one from an earlier view that imports the
/// prelude, and one from a rolled-back importing view whose ordinal the hiding view takes over.
#[test]
fn a_module_artifact_view_without_the_builtins_owner_resolves_none_of_its_spellings() {
    use crate::parse::artifact::{Import, Module, Provenance};
    const TOOLCHAIN: crate::parse::artifact::Digest = [17; 32];
    let mut input = Input::new(NonZeroUsize::MIN);
    let prelude = Module { index: 1, name: "Prelude", toolchain: TOOLCHAIN, imports: &[], partial_axioms: &[], expose_all: true, expose_private_of: &[] };
    input.name_native_module(1, "Prelude").unwrap();
    let cp = input.begin_module_artifact(&prelude).unwrap();
    crate::parse::artifact::tests::declare_fragment(&mut input, crate::fixtures::text!("tests/reserved/prelude").as_bytes()).unwrap();
    let section = input.commit_module_artifact(cp, &prelude, Provenance::StockBootstrap).unwrap();
    let imports = [Import { module: 1, hash: section.hash }];
    let owned: Vec<&str> = crate::synthetic::SPELLINGS.iter().copied().filter(|s| input.env.name_map().contains_key(*s)).collect();
    assert!(owned.contains(&"Nat") && owned.contains(&"Eq"));
    let jobs = builtin_nat_jobs(&mut input);
    let mut cases = Vec::new();
    let nat = input.env.name_map()["Nat"];
    assert_eq!(input.context().get("Nat"), Some(nat));
    let mut enter = |input: &mut Input, index: u32, sees: bool, commit: bool| {
        let name = format!("Module{index}");
        input.name_native_module(index, &name).unwrap();
        let module = Module { index, name: &name, toolchain: TOOLCHAIN, imports: if sees { &imports } else { &[] }, partial_axioms: &[], expose_all: true, expose_private_of: &[] };
        let cp = input.begin_module_artifact(&module).unwrap();
        cases.push((probe_context(input, &format!("probe{index}")), sees));
        if commit {
            input.commit_module_artifact(cp, &module, Provenance::Source).unwrap();
        } else {
            input.rollback_module_artifact(cp).unwrap();
        }
    };
    enter(&mut input, 3, false, false);
    enter(&mut input, 2, true, true);
    enter(&mut input, 6, false, true);
    let ordinal = input.views.closures.len();
    enter(&mut input, 4, true, false);
    assert_eq!(input.views.closures.len(), ordinal);
    enter(&mut input, 5, false, false);
    check_builtin_nat_jobs(input, jobs, cases, &owned);
}

/// An import root's view (`enter_root_view`) whose imports omit the base module owning `Nat`, `Nat.zero`,
/// `Nat.succ`, `Iff` and `Eq` resolves none of them, though the input's context resolved them before the view was
/// entered; a root importing that base module resolves them.
#[test]
fn a_root_view_without_the_builtins_owner_resolves_none_of_its_spellings() {
    let owned = ["Nat", "Nat.zero", "Nat.succ", "Iff", "Eq"];
    for (imports, sees) in [(&[1][..], false), (&[0, 1][..], true)] {
        let mut root = prelude_owned_by_base_module_zero().into_root();
        let jobs = builtin_nat_jobs(&mut root);
        let nat = root.env.name_map()["Nat"];
        assert_eq!(root.context().get("Nat"), Some(nat));
        root.checkpoint().unwrap();
        root.enter_root_view(10, "_leap_import_root_1", imports, &[], true, &[]).unwrap();
        let context = probe_context(&mut root, "probe");
        check_builtin_nat_jobs(root, jobs, vec![(context, sees)], &owned);
    }
}

/// `And : Prop → Prop → Prop` with `And.intro : ∀ a b, a → b → And a b`, declared in the current view.
fn and_type(input: &mut Input) -> Result<Name> {
    let display = input.env.name("And");
    let intro = input.env.str_name(display, "intro");
    let and = input.declaration_name(display);
    let intro = input.declaration_name(intro);
    let prop = input.t.node(Node::Sort(0));
    let pp = input.t.node(Node::Pi(prop, prop));
    let ty = input.t.node(Node::Pi(prop, pp));
    let former = input.t.constant(and, &[]);
    let (a, b) = (input.t.node(Node::Bound(3)), input.t.node(Node::Bound(2)));
    let result = input.t.apps(former, &[a, b]);
    let b1 = input.t.node(Node::Bound(1));
    let hb = input.t.node(Node::Pi(b1, result));
    let ha = input.t.node(Node::Pi(b1, hb));
    let over_b = input.t.node(Node::Pi(prop, ha));
    let ctor = input.t.node(Node::Pi(prop, over_b));
    input.declare(Declaration::Inductive(InductiveBlock {
        params: 2,
        types: vec![Inductive {
            signature: Signature { name: and, params: vec![], ty },
            indices: 0,
            constructors: vec![Constructor { signature: Signature { name: intro, params: vec![], ty: ctor }, fields: 2, unsafe_: false }],
            unsafe_: false,
        }],
    }))?;
    input.flush()?;
    Ok(and)
}

/// An inductive type checked in a module whose view does not import an installed `And` is checked under the view's
/// spellings: `And` is no engine-known name of its stages, though the environment names it, and the store of
/// inductive checks carries the view's engine-known names. A block that declares `And` itself sees its own
/// provisional row in its later stages.
#[test]
fn an_inductive_check_resolves_spellings_in_its_view() {
    let mut input = prelude_owned_by_base_module_zero();
    let mut and = 0;
    module(&mut input, 2, &[0], |input| {
        and = and_type(input)?;
        assert_eq!(input.package_verdicts.0.and, Some(and), "a block sees its own provisional row");
        Ok(())
    })
    .unwrap();
    module(&mut input, 3, &[0], |input| {
        assert_eq!(crate::nbe::Known::new(&input.env, &crate::synthetic::Context::LIVE).and, Some(and));
        let t = input.env.name("T");
        let mk = input.env.str_name(t, "mk");
        let prop = input.t.node(Node::Sort(0));
        let former = input.t.constant(t, &[]);
        input.declare(Declaration::Inductive(InductiveBlock {
            params: 0,
            types: vec![Inductive {
                signature: Signature { name: t, params: vec![], ty: prop },
                indices: 0,
                constructors: vec![Constructor { signature: Signature { name: mk, params: vec![], ty: former }, fields: 0, unsafe_: false }],
                unsafe_: false,
            }],
        }))?;
        input.flush()?;
        let context = input.context();
        assert_eq!(context.known().and, None);
        assert_eq!(input.package_verdicts.0, context.known());
        Ok(())
    })
    .unwrap();
}

/// A block that declares `Nat` with a numeral in a constructor type is refused before any of its rows is installed:
/// whether a literal's expansion mentions the block is decided by the spelling of the block's names, not by what a
/// context resolves the literal's support names to, which before the block's install is nothing.
#[test]
fn a_numeral_in_the_block_declaring_nat_is_an_inductive_occurrence() {
    let mut input = Input::new(NonZeroUsize::MIN);
    let prop = input.t.node(Node::Sort(0));
    let one = input.t.succ(0);
    let type_ = input.t.node(Node::Sort(one));
    let b0 = input.t.node(Node::Bound(0));
    let pred = input.t.node(Node::Pi(b0, prop));
    let f_ty = input.t.node(Node::Pi(type_, pred));
    let f = axiom(&mut input, "F", f_ty);
    let nat = input.env.name("Nat");
    let [zero, succ, bad] = ["zero", "succ", "bad"].map(|c| input.env.str_name(nat, c));
    let nt = input.t.constant(nat, &[]);
    let st = input.t.node(Node::Pi(nt, nt));
    let five = input.t.node(Node::Nat(Arc::new(5u32.into())));
    let premise = input.t.apps(f, &[nt, five]);
    let bt = input.t.node(Node::Pi(premise, nt));
    let constructor = |name, ty, fields| Constructor { signature: Signature { name, params: vec![], ty }, fields, unsafe_: false };
    let result = input.declare(Declaration::Inductive(InductiveBlock {
        params: 0,
        types: vec![Inductive {
            signature: Signature { name: nat, params: vec![], ty: type_ },
            indices: 0,
            constructors: vec![constructor(zero, nt, 0), constructor(succ, st, 1), constructor(bad, bt, 1)],
            unsafe_: false,
        }],
    })).and_then(|()| input.flush());
    assert_eq!(result.map_err(|e| e.to_string()), Err("inductive occurrence in literal expansion".into()));
}

/// A block that declares `List` after a stand-in `String`, with a string literal in a constructor type, is refused by
/// the literal check before its inductive checks: a string literal needs the canonical String package, of which the
/// block's `List`, not yet installed, would be part.
#[test]
fn a_string_literal_in_the_block_declaring_list_is_refused() {
    let mut input = Input::new(NonZeroUsize::MIN);
    let prop = input.t.node(Node::Sort(0));
    let one = input.t.succ(0);
    let type_ = input.t.node(Node::Sort(one));
    let string = axiom(&mut input, "String", type_);
    let b0 = input.t.node(Node::Bound(0));
    let pred = input.t.node(Node::Pi(b0, prop));
    let f_ty = input.t.node(Node::Pi(type_, pred));
    let f = axiom(&mut input, "F", f_ty);
    let list = input.env.name("List");
    let [nil, lit] = ["nil", "lit"].map(|c| input.env.str_name(list, c));
    let lt = input.t.constant(list, &[]);
    let text = input.t.node(Node::Str(Arc::new("s".to_string())));
    let premise = input.t.apps(f, &[string, text]);
    let with_literal = input.t.node(Node::Pi(premise, lt));
    let constructor = |name, ty, fields| Constructor { signature: Signature { name, params: vec![], ty }, fields, unsafe_: false };
    let result = input.declare(Declaration::Inductive(InductiveBlock {
        params: 0,
        types: vec![Inductive {
            signature: Signature { name: list, params: vec![], ty: type_ },
            indices: 0,
            constructors: vec![constructor(nil, lt, 0), constructor(lit, with_literal, 1)],
            unsafe_: false,
        }],
    })).and_then(|()| input.flush());
    assert_eq!(result.map_err(|e| e.to_string()), Err("missing literal support: String.ofList".into()));
}

/// Three-module bridge for imported non-exposed safe definitions (`register_unexposed_defs`):
/// M0 defines `d0` and `d_fn` (registered unexposed); M1 (`expose_private_of: &[0]`) proves `h : Eq P d0 hp := rfl`;
/// M2 (`expose_all: false, expose_private_of: &[]`) cannot unfold `d0` in declarations or direct queries,
/// leaves `d_fn ((fun x => x) hp)` untouched in `whnf_under` (like an axiom), can still use `h`, and still observes
/// the installed safe `Kind::Definition` via `get_decl`. After exiting M2, `d0` reduces to `hp` again.
#[test]
fn unexposed_def_three_module_bridge_and_direct_query_isolation() {
    use crate::declaration::Safety;
    use crate::env::Hints;
    let mut b = base();
    let prop = b.input.t.node(Node::Sort(0));
    let one = b.input.t.succ(0);
    let type0 = b.input.t.node(Node::Sort(one));
    let b0 = b.input.t.node(Node::Bound(0));
    let b1 = b.input.t.node(Node::Bound(1));

    // Declare `A : Type`, `a : A`, and `MyEq : (α : Type) → α → α → Prop` (Type 0, avoiding Prop proof irrelevance).
    let a_ty_n = b.input.env.name("TyA");
    let a_val_n = b.input.env.name("valA");
    b.input.declare(Declaration::Axiom {
        signature: Signature { name: a_ty_n, params: vec![], ty: type0 },
        unsafe_: false,
    }).unwrap();
    let a_ty = b.input.t.constant(a_ty_n, &[]);
    b.input.declare(Declaration::Axiom {
        signature: Signature { name: a_val_n, params: vec![], ty: a_ty },
        unsafe_: false,
    }).unwrap();
    let a_val = b.input.t.constant(a_val_n, &[]);

    let eq_n = b.input.env.name("MyEq");
    let refl_n = b.input.env.name("MyEq.refl");
    let eq_c = b.input.t.constant(eq_n, &[]);
    let eq_ty = {
        let t1 = b.input.t.node(Node::Pi(b1, prop));
        let t2 = b.input.t.node(Node::Pi(b0, t1));
        b.input.t.node(Node::Pi(type0, t2))
    };
    let refl_ty = {
        let app1 = b.input.t.app(eq_c, b1);
        let app2 = b.input.t.app(app1, b0);
        let app3 = b.input.t.app(app2, b0);
        let t1 = b.input.t.node(Node::Pi(b0, app3));
        b.input.t.node(Node::Pi(type0, t1))
    };
    b.input.declare(Declaration::Inductive(InductiveBlock {
        params: 2,
        types: vec![Inductive {
            signature: Signature { name: eq_n, params: vec![], ty: eq_ty },
            indices: 1,
            constructors: vec![Constructor {
                signature: Signature { name: refl_n, params: vec![], ty: refl_ty },
                fields: 0,
                unsafe_: false,
            }],
            unsafe_: false,
        }],
    })).unwrap();
    b.input.flush().unwrap();

    // Module 0: declares safe total definitions `d0 : TyA := valA` and `d_fn : TyA → TyA := fun x => x`, registered unexposed.
    let cp0 = b.input.checkpoint().unwrap();
    b.input.enter_module_view(0, "M0", &[], &[], false, &[]).unwrap();
    let d0_n = b.input.env.name("d0");
    let d_fn_n = b.input.env.name("d_fn");
    let a_to_a = b.input.t.node(Node::Pi(a_ty, a_ty));
    let id_a = b.input.t.node(Node::Lam(a_ty, b0));
    b.input.declare(Declaration::Definition {
        signature: Signature { name: d0_n, params: vec![], ty: a_ty },
        value: a_val,
        hints: Hints::Regular(1),
        safety: Safety::Safe,
    }).unwrap();
    b.input.declare(Declaration::Definition {
        signature: Signature { name: d_fn_n, params: vec![], ty: a_to_a },
        value: id_a,
        hints: Hints::Regular(1),
        safety: Safety::Safe,
    }).unwrap();
    b.input.flush().unwrap();
    b.input.commit_checkpoint(&cp0).unwrap();
    b.input.register_unexposed_defs(0, &[d0_n, d_fn_n]).unwrap();

    let d0_e = b.input.t.constant(d0_n, &[]);
    let d_fn_e = b.input.t.constant(d_fn_n, &[]);
    let refl_c = b.input.t.constant(refl_n, &[]);
    let eq_d0_a = b.input.t.apps(eq_c, &[a_ty, d0_e, a_val]);
    let refl_a = b.input.t.apps(refl_c, &[a_ty, a_val]);

    // Module 1 (`import all M0`): `expose_private_of: &[0]` can unfold `d0` to prove `h : MyEq TyA d0 valA := rfl`.
    let cp1 = b.input.checkpoint().unwrap();
    b.input.enter_module_view(1, "M1", &[0], &[], false, &[0]).unwrap();
    let h_n = b.input.env.name("h");
    b.input.declare(Declaration::Theorem {
        signature: Signature { name: h_n, params: vec![], ty: eq_d0_a },
        value: refl_a,
    }).unwrap();
    b.input.commit_checkpoint(&cp1).unwrap();
    let h_e = b.input.t.constant(h_n, &[]);

    // Module 2 (ordinary `module` import of M0 & M1): `d0` and `d_fn` are hidden!
    let cp2 = b.input.checkpoint().unwrap();
    b.input.enter_module_view(2, "M2", &[0, 1], &[], false, &[]).unwrap();

    // 1. Installed-row inspection (`get_decl`) still sees `Kind::Definition`.
    assert!(matches!(b.input.get_decl(d0_n).unwrap().kind, Kind::Definition { .. }));

    // 2. Direct queries respect the mask (`Context::live_with_opaque`).
    assert!(!b.input.is_def_eq_under(vec![], d0_e, a_val, 0).unwrap());
    assert_eq!(b.input.whnf_under(vec![], d0_e, 0).unwrap(), d0_e);

    // 3. Masked ordinary def applied to a beta redex stays untouched in `whnf_under` (matching axiom behavior).
    let beta_redex = b.input.t.app(id_a, a_val);
    let masked_app = b.input.t.app(d_fn_e, beta_redex);
    assert_eq!(b.input.whnf_under(vec![], masked_app, 0).unwrap(), masked_app);

    // 4. Proving `MyEq TyA d0 valA` by `rfl` fails inside M2.
    let bad_cp = b.input.checkpoint().unwrap();
    let bad_n = b.input.env.name("bad_rfl");
    b.input.declare(Declaration::Theorem {
        signature: Signature { name: bad_n, params: vec![], ty: eq_d0_a },
        value: refl_a,
    }).unwrap();
    assert!(b.input.flush().is_err());
    b.input.rollback(bad_cp).unwrap();

    // 5. Using `h` from M1 succeeds inside M2.
    let ok_n = b.input.env.name("use_h");
    b.input.declare(Declaration::Theorem {
        signature: Signature { name: ok_n, params: vec![], ty: eq_d0_a },
        value: h_e,
    }).unwrap();
    b.input.commit_checkpoint(&cp2).unwrap();

    // 6. Outside M2 (no mask active), `d0` reduces to `valA` again and caches from M2 do not leak.
    assert!(b.input.is_def_eq_under(vec![], d0_e, a_val, 0).unwrap());
    assert_eq!(b.input.whnf_under(vec![], d0_e, 0).unwrap(), a_val);
}

/// Validation, rollback, queued-job refusal, and subsumption for unexposed safe definitions.
#[test]
fn unexposed_def_validation_rollback_and_subsumption() {
    use crate::declaration::Safety;
    use crate::env::Hints;
    let mut b = base();
    let p = b.p;
    let hp = b.hp;

    // Module 0 declares safe propositional def `sdef : P := hp` and axiom `sax : P`.
    let cp0 = b.input.checkpoint().unwrap();
    b.input.enter_module_view(0, "M0", &[], &[], false, &[]).unwrap();
    let sdef_n = b.input.env.name("sdef");
    let sax_n = b.input.env.name("sax");
    b.input.declare(Declaration::Definition {
        signature: Signature { name: sdef_n, params: vec![], ty: p },
        value: hp,
        hints: Hints::Regular(1),
        safety: Safety::Safe,
    }).unwrap();
    b.input.declare(Declaration::Axiom {
        signature: Signature { name: sax_n, params: vec![], ty: p },
        unsafe_: false,
    }).unwrap();
    b.input.flush().unwrap();
    // Calling register_unexposed_defs while a module view is active is refused.
    assert!(b.input.register_unexposed_defs(0, &[sdef_n]).is_err());
    b.input.commit_checkpoint(&cp0).unwrap();

    // Validation rejects unknown module and non-definition (axiom).
    assert!(b.input.register_unexposed_defs(99, &[sdef_n]).is_err());
    assert!(b.input.register_unexposed_defs(0, &[sax_n]).is_err());

    // Reject the whole batch, including a valid first name.
    assert!(b.input.register_unexposed_defs(0, &[sdef_n, sax_n]).is_err());
    assert!(b.input.register_unexposed_defs(0, &[sdef_n, sdef_n]).is_err());

    // A nested commit retains the parent's rollback information. Only the outermost commit retires it.
    let outer = b.input.checkpoint().unwrap();
    let inner = b.input.checkpoint().unwrap();
    b.input.register_unexposed_defs(0, &[sdef_n]).unwrap();
    b.input.commit_checkpoint(&inner).unwrap();
    assert!(b.input.register_unexposed_defs(0, &[sdef_n]).is_err());
    b.input.rollback(outer).unwrap();
    let committed = b.input.checkpoint().unwrap();
    b.input.register_unexposed_defs(0, &[sdef_n]).unwrap();
    b.input.commit_checkpoint(&committed).unwrap();
    assert!(b.input.views.unexposed_undo.is_empty());

    assert!(b.input.register_unexposed_defs(0, &[sdef_n]).is_err());

    // Queued job blocks entering a masked view with the specific error message.
    let cp_q = b.input.checkpoint().unwrap();
    let q_n = b.input.env.name("queued_unexp");
    b.input.declare(Declaration::Axiom { signature: Signature { name: q_n, params: vec![], ty: p }, unsafe_: false }).unwrap();
    let err = b.input.enter_module_view(1, "M1", &[0], &[], false, &[]).unwrap_err().to_string();
    assert_eq!(err, "masking unexposed definitions requires the earlier checks to be finished");
    b.input.rollback(cp_q).unwrap();

    // Each failed selection must undo M1's registration before another attempt in the same checkpoint.
    let cp1 = b.input.checkpoint().unwrap();
    for (imports, all, exposed, expected) in [
        (&[0][..], false, &[77][..], "unknown expose_private_of module"),
        (&[], false, &[0], "expose_private_of module is outside the module's imports"),
        (&[0], false, &[1], "expose_private_of module is outside the module's imports"),
        (&[0], false, &[0, 0], "duplicate expose_private_of module"),
        (&[0], true, &[0], "expose_private_of must be empty when expose_all is set"),
    ] {
        let err = b.input.enter_module_view(1, "M1", imports, &[], all, exposed).unwrap_err();
        assert_eq!(err.to_string(), expected);
        assert!(b.input.views.current.is_none());
        assert!(b.input.views.current_opaque.is_none());
    }

    // Disjoint Module 1 declares safe propositional axiom `sdef : P` (same display name -> copy).
    b.input.enter_module_view(1, "M1", &[], &[], false, &[]).unwrap();
    let sdef_copy = b.input.declaration_name(sdef_n);
    assert_ne!(sdef_copy, sdef_n);
    b.input.declare(Declaration::Axiom {
        signature: Signature { name: sdef_copy, params: vec![], ty: p },
        unsafe_: false,
    }).unwrap();
    b.input.commit_checkpoint(&cp1).unwrap();

    // Module 2 imports both M0 (masked safe def `sdef : P`) and M1 (safe axiom `sdef : P`):
    // `subsumes` treats the masked safe def as a safe axiom, so the diamond import succeeds!
    let cp2 = b.input.checkpoint().unwrap();
    b.input.enter_module_view(2, "M2", &[0, 1], &[], false, &[]).unwrap();
    // Redeclaring the masked definition in M2 fails with AlreadyDeclared.
    let dup = b.input.declare(Declaration::Definition {
        signature: Signature { name: sdef_n, params: vec![], ty: p },
        value: hp,
        hints: Hints::Regular(1),
        safety: Safety::Safe,
    });
    assert!(dup.is_err());
    b.input.rollback(cp2).unwrap();
}

/// Native arithmetic verification (`native::verify`) strips only `opaque` via `Context::without_opaque`
/// (preserving captured spellings/`Known`), so a masked `Nat.add` still computes closed numerals natively
/// on both cold masked and warm masked/unmasked orders, while blocking open delta unfolding.
#[test]
fn masked_native_op_verifies_cold_and_warm_in_non_live_context() {
    for cold_masked_first in [true, false] {
        let mut input = Input::new(NonZeroUsize::MIN);
        input.read(crate::fixtures::text!("tests/nat-init").as_bytes(), None).unwrap();
        let nat_n = input.env.name_map()["Nat"];
        let add_n = input.env.name_map()["Nat.add"];
        // Declare a local `TestEq : (α : Type) → α → α → Prop` so the test does not depend on `Eq` being in `nat-init`.
        let prop = input.t.node(Node::Sort(0));
        let one_u = input.t.succ(0);
        let type0 = input.t.node(Node::Sort(one_u));
        let b0 = input.t.node(Node::Bound(0));
        let b1 = input.t.node(Node::Bound(1));
        let eq_n = input.env.name("TestEq");
        let refl_n = input.env.name("TestEq.refl");
        let eq_const = input.t.constant(eq_n, &[]);
        let eq_ty = {
            let t1 = input.t.node(Node::Pi(b1, prop));
            let t2 = input.t.node(Node::Pi(b0, t1));
            input.t.node(Node::Pi(type0, t2))
        };
        let refl_ty = {
            let a1 = input.t.app(eq_const, b1);
            let a2 = input.t.app(a1, b0);
            let a3 = input.t.app(a2, b0);
            let t1 = input.t.node(Node::Pi(b0, a3));
            input.t.node(Node::Pi(type0, t1))
        };
        input.declare(Declaration::Inductive(InductiveBlock {
            params: 2,
            types: vec![Inductive {
                signature: Signature { name: eq_n, params: vec![], ty: eq_ty },
                indices: 1,
                constructors: vec![Constructor {
                    signature: Signature { name: refl_n, params: vec![], ty: refl_ty },
                    fields: 0,
                    unsafe_: false,
                }],
                unsafe_: false,
            }],
        })).unwrap();
        input.flush().unwrap();
        input.base_modules(&[("NatBase".into(), vec![])]).unwrap();
        input.base_owner(add_n, 0).unwrap();
        input.register_unexposed_defs(0, &[add_n]).unwrap();

        let nat_e = input.t.constant(nat_n, &[]);
        let add_e = input.t.constant(add_n, &[]);
        let zero_e = input.t.node(Node::Nat(Arc::new(0u32.into())));
        let two_e = input.t.node(Node::Nat(Arc::new(2u32.into())));
        let three_e = input.t.node(Node::Nat(Arc::new(3u32.into())));
        let five_e = input.t.node(Node::Nat(Arc::new(5u32.into())));
        let sum23_e = {
            let a = input.t.app(add_e, two_e);
            input.t.app(a, three_e)
        };
        let refl_const = input.t.constant(refl_n, &[]);
        let eq_23_5 = {
            let e1 = input.t.app(eq_const, nat_e);
            let e2 = input.t.app(e1, sum23_e);
            input.t.app(e2, five_e)
        };
        let refl_5 = {
            let r1 = input.t.app(refl_const, nat_e);
            input.t.app(r1, five_e)
        };
        // Open delta unfolding: `∀ x : Nat, TestEq Nat (Nat.add x 0) x` requires unfolding `Nat.add`.
        let sum_x_0 = {
            let a = input.t.app(add_e, b0);
            input.t.app(a, zero_e)
        };
        let open_ty = {
            let e1 = input.t.app(eq_const, nat_e);
            let e2 = input.t.app(e1, sum_x_0);
            let e3 = input.t.app(e2, b0);
            input.t.node(Node::Pi(nat_e, e3))
        };
        let open_val = {
            let r1 = input.t.app(refl_const, nat_e);
            let r2 = input.t.app(r1, b0);
            input.t.node(Node::Lam(nat_e, r2))
        };

        let stages = if cold_masked_first {
            [(1u32, "Masked", false), (2u32, "Exposed", true)]
        } else {
            [(1u32, "Exposed", true), (2u32, "Masked", false)]
        };
        for (idx, name, expose_all) in stages {
            let cp = input.checkpoint().unwrap();
            input.enter_module_view(idx, name, &[0], &[], expose_all, &[]).unwrap();
            // Closed native arithmetic ALWAYS succeeds (both masked and exposed).
            let closed_n = input.env.name(&format!("closed_{name}"));
            input.declare(Declaration::Theorem {
                signature: Signature { name: closed_n, params: vec![], ty: eq_23_5 },
                value: refl_5,
            }).unwrap();
            input.flush().unwrap();

            // Open delta unfolding of `Nat.add x 0 = x` succeeds when exposed and FAILS when masked!
            let cp_open = input.checkpoint().unwrap();
            let open_n = input.env.name(&format!("open_{name}"));
            input.declare(Declaration::Theorem {
                signature: Signature { name: open_n, params: vec![], ty: open_ty },
                value: open_val,
            }).unwrap();
            let res = input.flush();
            if expose_all {
                res.unwrap();
                input.commit_checkpoint(&cp_open).unwrap();
            } else {
                assert!(res.is_err(), "open delta unfolding of masked Nat.add must fail");
                input.rollback(cp_open).unwrap();
            }
            input.commit_checkpoint(&cp).unwrap();
        }
    }
}

/// Lean's `subsumesInfo` compares the safety bits of exported axiom forms, including
/// those from unsafe definitions. An `import all` sees the original definition.
#[test]
fn unexposed_unsafe_definition_keeps_axiom_safety() {
    use crate::declaration::Safety;
    use crate::env::Hints;
    for unsafe_ in [false, true] {
        let mut b = base();
        let cp = b.input.checkpoint().unwrap();
        b.input.enter_module_view(0, "Def", &[], &[], false, &[]).unwrap();
        let n = b.input.env.name("proof");
        b.input.declare(Declaration::Definition {
            signature: Signature { name: n, params: vec![], ty: b.p },
            value: b.hp,
            hints: Hints::Regular(1),
            safety: Safety::Unsafe,
        }).unwrap();
        b.input.flush().unwrap();
        b.input.commit_checkpoint(&cp).unwrap();
        b.input.register_unexposed_defs(0, &[n]).unwrap();

        let cp = b.input.checkpoint().unwrap();
        b.input.enter_module_view(1, "Ax", &[], &[], false, &[]).unwrap();
        let copy = b.input.declaration_name(n);
        b.input.declare(Declaration::Axiom {
            signature: Signature { name: copy, params: vec![], ty: b.p },
            unsafe_,
        }).unwrap();
        b.input.commit_checkpoint(&cp).unwrap();

        for (private, accepted) in [(&[][..], unsafe_), (&[0][..], false)] {
            let cp = b.input.checkpoint().unwrap();
            let imported = b.input.enter_module_view(2, "Root", &[0, 1], &[], false, private);
            assert_eq!(imported.is_ok(), accepted, "unsafe={unsafe_}, private={private:?}");
            b.input.rollback(cp).unwrap();
        }
    }
}
