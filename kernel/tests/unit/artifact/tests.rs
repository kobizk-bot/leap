use super::*;
use crate::declaration::{
    Constructor, Declaration, Inductive, InductiveBlock, MutualDefinition, QuotientKind, Safety, Signature,
};
use crate::env::{Decl, Hints, Identity, Kind};
use crate::parse::{Index, IndexMap, flag, uint};
use crate::term::{Expr, Node};
use std::num::NonZeroUsize;

const TOOLCHAIN: Digest = [17; 32];

const BOOTSTRAP_FOUNDATION: &str = r#"{"meta":{"format":{"version":"3.1.0"}}}
{"in":1,"str":{"pre":0,"str":"Claim"}}
{"in":2,"str":{"pre":1,"str":"proof"}}
{"ie":0,"sort":0}
{"ie":1,"const":{"name":1,"us":[]}}
{"axiom":{"name":1,"levelParams":[],"type":0,"isUnsafe":false}}
{"axiom":{"name":2,"levelParams":[],"type":1,"isUnsafe":false}}
"#;

const BOOTSTRAP_DEPENDENT: &str = r#"{"meta":{"format":{"version":"3.1.0"}}}
{"in":1,"str":{"pre":0,"str":"Claim"}}
{"in":2,"str":{"pre":1,"str":"proof"}}
{"in":3,"str":{"pre":1,"str":"theorem"}}
{"ie":0,"const":{"name":1,"us":[]}}
{"ie":1,"const":{"name":2,"us":[]}}
{"thm":{"all":[3],"levelParams":[],"name":3,"type":0,"value":1}}
"#;

fn input() -> Input {
    Input::new(NonZeroUsize::MIN)
}

fn module<'a>(
    index: u32,
    name: &'a str,
    imports: &'a [Import],
) -> Module<'a> {
    Module {
        index,
        name,
        imports,
        toolchain: TOOLCHAIN,
        partial_axioms: &[],
        expose_all: true,
        expose_private_of: &[],
    }
}

fn begin(input: &mut Input, module: &Module<'_>) -> ModuleCheckpoint {
    input.name_native_module(module.index, module.name).unwrap();
    input.begin_module_artifact(module).unwrap()
}

/// Parse an NDJSON fixture fragment and declare its records through the checked module path (`Input::declare`).
pub(crate) fn declare_fragment(input: &mut Input, fragment: &[u8]) -> Result<()> {
    use crate::ingest::Record;
    input.transaction_ready()?;
    input.ensure_reads()?;
    let fragment = fragment.strip_suffix(b"\n").unwrap_or(fragment);

    // Pass 1: intern names into a throwaway index map and mint any copy names for declared constants
    // before Pass 2 interns expressions (needed for mutual/self references in copied modules).
    let saved_names = std::mem::replace(&mut input.names, IndexMap::from_iter([(Index::Small(0), 0)]));
    let plan = (|| -> Result<Vec<Name>> {
        let mut declared = Vec::new();
        let mut doc = crate::json::Document::default();
        for (i, line) in fragment.split(|&b| b == b'\n').enumerate() {
            let result: Result<()> = (|| {
                let text = std::str::from_utf8(line).map_err(|_| "input is not valid UTF-8")?;
                let record = crate::ingest::decode(&mut doc, text)?;
                if i == 0 {
                    return super::super::metadata(record);
                }
                match record {
                    Record::Name(id, prefix, part) => input.commit(Record::Name(id, prefix, part)),
                    Record::Other(v) => {
                        if let Some(block) = v.get("inductive") {
                            for key in ["types", "ctors"] {
                                for rec in block.field(key)?.elements()? {
                                    let name = input.name(rec.field("name")?)?;
                                    input.reject_copy_name(name)?;
                                    declared.push(name);
                                }
                            }
                            return Ok(());
                        }
                        for key in ["quot", "axiom", "def", "opaque", "thm"] {
                            if let Some(rec) = v.get(key) {
                                let name = input.name(rec.field("name")?)?;
                                input.reject_copy_name(name)?;
                                declared.push(name);
                                break;
                            }
                        }
                        Ok(())
                    }
                    Record::Level(..) | Record::Expr(..) => Ok(()),
                }
            })();
            result.map_err(|e| e.context(&format!("line {}", i + 1)))?;
        }
        Ok(declared)
    })();
    input.names = saved_names;
    for name in plan? {
        input.declaration_name(name);
    }

    // Pass 2: intern terms and submit declarations through `Input::declare`.
    let mut doc = crate::json::Document::default();
    let mut clique: Option<(Safety, Vec<Name>, Vec<MutualDefinition>)> = None;
    let parse_sig = |input: &Input, rec: crate::json::Value<'_>| -> Result<Signature> {
        Ok(Signature {
            name: input.constant_name(rec.field("name")?)?,
            params: input.names(rec.field("levelParams")?)?,
            ty: input.expr(rec.field("type")?)?,
        })
    };
    for (i, line) in fragment.split(|&b| b == b'\n').enumerate() {
        let result: Result<()> = (|| {
            let text = std::str::from_utf8(line).map_err(|_| "input is not valid UTF-8")?;
            let record = crate::ingest::decode(&mut doc, text)?;
            if i == 0 {
                return super::super::metadata(record);
            }
            match record {
                Record::Name(..) | Record::Level(..) | Record::Expr(..) => input.commit(record),
                Record::Other(v) => {
                    if clique.is_some() && v.get("def").is_none() {
                        return Err("incomplete mutual definition block".into());
                    }
                    if let Some(rec) = v.get("axiom") {
                        let signature = parse_sig(input, rec)?;
                        let unsafe_ = flag(rec, "isUnsafe")?;
                        input.declare(Declaration::Axiom { signature, unsafe_ })
                    } else if let Some(rec) = v.get("thm") {
                        let signature = parse_sig(input, rec)?;
                        let value = input.expr(rec.field("value")?)?;
                        input.declare(Declaration::Theorem { signature, value })
                    } else if let Some(rec) = v.get("opaque") {
                        let signature = parse_sig(input, rec)?;
                        let value = input.expr(rec.field("value")?)?;
                        let unsafe_ = flag(rec, "isUnsafe")?;
                        input.declare(Declaration::Opaque { signature, value, unsafe_ })
                    } else if let Some(rec) = v.get("def") {
                        let signature = parse_sig(input, rec)?;
                        let value = input.expr(rec.field("value")?)?;
                        let h = rec.field("hints")?;
                        let hints = match h.as_str().ok().as_deref() {
                            Some("abbrev") => Hints::Abbrev,
                            Some("opaque") => Hints::Opaque,
                            _ => Hints::Regular(
                                u32::try_from(uint(h, "regular")?)
                                    .map_err(|_| "definition height too big")?,
                            ),
                        };
                        let safety = match &*rec.field("safety")?.as_str()? {
                            "safe" => Safety::Safe,
                            "unsafe" => Safety::Unsafe,
                            "partial" => Safety::Partial,
                            _ => return Err("unknown definition safety".into()),
                        };
                        let all = input.constant_names(rec.field("all")?)?;
                        if !matches!(safety, Safety::Safe) && (clique.is_some() || all.len() > 1) {
                            let member = MutualDefinition { signature, value, hints };
                            let (_, expected, defs) = clique.get_or_insert_with(|| (safety, all.clone(), Vec::new()));
                            if *expected != all {
                                return Err("inconsistent mutual definition block".into());
                            }
                            defs.push(member);
                            if defs.len() == expected.len() {
                                let (safety, _, defs) = clique.take().unwrap();
                                return input.declare(Declaration::MutualDefinitions { defs, safety });
                            }
                            Ok(())
                        } else {
                            if clique.is_some() {
                                return Err("incomplete mutual definition block".into());
                            }
                            input.declare(Declaration::Definition { signature, value, hints, safety })
                        }
                    } else if let Some(rec) = v.get("quot") {
                        let signature = parse_sig(input, rec)?;
                        let kind = match &*rec.field("kind")?.as_str()? {
                            "type" => QuotientKind::Type,
                            "ctor" => QuotientKind::Constructor,
                            "lift" => QuotientKind::Lift,
                            "ind" => QuotientKind::Induction,
                            _ => return Err("unknown quotient kind".into()),
                        };
                        input.declare(Declaration::Quotient { signature, kind })
                    } else if let Some(block) = v.get("inductive") {
                        let mut params = 0u32;
                        let mut types = Vec::new();
                        for (idx, rec) in block.field("types")?.elements()?.enumerate() {
                            let np = u32::try_from(uint(rec, "numParams")?)
                                .map_err(|_| crate::error::Error::from("parameter count too big"))?;
                            if idx == 0 {
                                params = np;
                            }
                            let indices = u32::try_from(uint(rec, "numIndices")?)
                                .map_err(|_| crate::error::Error::from("index count too big"))?;
                            types.push(Inductive {
                                signature: parse_sig(input, rec)?,
                                indices,
                                constructors: Vec::new(),
                                unsafe_: flag(rec, "isUnsafe")?,
                            });
                        }
                        for rec in block.field("ctors")?.elements()? {
                            let induct = input.constant_name(rec.field("induct")?)?;
                            let ctor = Constructor {
                                signature: parse_sig(input, rec)?,
                                fields: u32::try_from(uint(rec, "numFields")?)
                                    .map_err(|_| crate::error::Error::from("constructor field count too big"))?,
                                unsafe_: flag(rec, "isUnsafe")?,
                            };
                            let target = types
                                .iter_mut()
                                .find(|t| t.signature.name == induct)
                                .ok_or("constructor references unknown inductive")?;
                            target.constructors.push(ctor);
                        }
                        input.declare(Declaration::Inductive(InductiveBlock { params, types }))
                    } else {
                        Err("unknown record".into())
                    }
                }
            }
        })();
        result.map_err(|e| e.context(&format!("line {}", i + 1)))?;
    }
    if clique.is_some() {
        return Err("incomplete mutual definition block".into());
    }
    input.flush()
}

fn commit_stock_fixture(input: &mut Input, module: &Module<'_>, fragment: &[u8]) -> Result<Section> {
    let names = std::mem::replace(&mut input.names, IndexMap::from_iter([(Index::Small(0), 0)]));
    let levels = std::mem::replace(&mut input.levels, IndexMap::from_iter([(Index::Small(0), 0)]));
    let exprs = std::mem::take(&mut input.exprs);
    let result = (|| {
        let checkpoint = input.begin_module_artifact(module)?;
        if let Err(error) = declare_fragment(input, fragment) {
            input.rollback_module_artifact(checkpoint)?;
            return Err(error);
        }
        input.commit_module_artifact(checkpoint, module, Provenance::StockBootstrap)
    })();
    input.names = names;
    input.levels = levels;
    input.exprs = exprs;
    result
}

fn import(input: &mut Input, module: &Module<'_>, section: &Section) {
    input.name_native_module(module.index, module.name).unwrap();
    assert_eq!(
        input
            .import_module_artifact(module, &section.bytes, section.hash)
            .unwrap(),
        Provenance::Source
    );
}

#[test]
fn bootstrap_fragments_use_local_indices_and_exact_imports() {
    let mut producer = input();
    let foundation = module(1, "Foundation", &[]);
    let orphan = module(2, "Dependent", &[]);
    producer.name_native_module(1, foundation.name).unwrap();
    producer.name_native_module(2, orphan.name).unwrap();
    let a = commit_stock_fixture(&mut producer, &foundation, BOOTSTRAP_FOUNDATION.as_bytes())
        .unwrap();
    let error = commit_stock_fixture(&mut producer, &orphan, BOOTSTRAP_DEPENDENT.as_bytes())
        .err()
        .expect("bootstrap declaration references an unimported module");
    // The trusted rows' dependency walk refuses the unimported constant as any declaration's does.
    assert!(error.to_string().contains("unknown constant Claim"), "{error}");
    assert_eq!(producer.env.decls().len(), 2);

    let imports = [Import { module: 1, hash: a.hash }];
    let dependent = module(2, "Dependent", &imports);
    let b = commit_stock_fixture(&mut producer, &dependent, BOOTSTRAP_DEPENDENT.as_bytes())
        .unwrap();
    let mut lane = input();
    for (module, section) in [(&foundation, &a), (&dependent, &b)] {
        lane.name_native_module(module.index, module.name).unwrap();
        assert_eq!(
            lane.import_module_artifact(module, &section.bytes, section.hash).unwrap(),
            Provenance::StockBootstrap,
        );
    }
    let fingerprint = |input: &Input| {
        let name = input.env.name_map()["Claim.theorem"];
        match input.env.get(name).unwrap().identity.as_deref() {
            Some(crate::env::Identity::Theorem { fingerprint }) => *fingerprint,
            _ => panic!("bootstrap theorem must have a fingerprint"),
        }
    };
    assert_eq!(fingerprint(&lane), fingerprint(&producer));
}

#[test]
fn bootstrap_scopes_independent_realizations() {
    let realization = br#"{"meta":{"format":{"version":"3.1.0"}}}
{"in":1,"str":{"pre":0,"str":"Claim"}}
{"in":2,"str":{"pre":1,"str":"realization"}}
{"const":{"name":1,"us":[]},"ie":0}
{"axiom":{"isUnsafe":false,"levelParams":[],"name":2,"type":0}}
"#;
    let use_realization = br#"{"meta":{"format":{"version":"3.1.0"}}}
{"in":1,"str":{"pre":0,"str":"Claim"}}
{"in":2,"str":{"pre":1,"str":"realization"}}
{"in":3,"str":{"pre":1,"str":"useRealization"}}
{"const":{"name":1,"us":[]},"ie":0}
{"const":{"name":2,"us":[]},"ie":1}
{"def":{"all":[3],"hints":"abbrev","levelParams":[],"name":3,"safety":"safe","type":0,"value":1}}
"#;
    let mut producer = input();
    let mut bootstrap = |module: &Module<'_>, fragment| {
        producer.name_native_module(module.index, module.name).unwrap();
        commit_stock_fixture(&mut producer, module, fragment).unwrap()
    };
    let foundation = module(1, "Foundation", &[]);
    let base = bootstrap(&foundation, BOOTSTRAP_FOUNDATION.as_bytes());
    let base_import = Import { module: 1, hash: base.hash };
    let left = module(2, "Left", std::slice::from_ref(&base_import));
    let right = module(3, "Right", std::slice::from_ref(&base_import));
    let a = bootstrap(&left, realization);
    let b = bootstrap(&right, realization);
    let imports = [
        Import { module: 2, hash: a.hash },
        Import { module: 3, hash: b.hash },
    ];
    let joined = module(4, "Joined", &imports);
    let c = bootstrap(&joined, use_realization);
    let direct = [Import { module: 4, hash: c.hash }];
    let downstream = module(5, "Downstream", &direct);
    let downstream_fragment = std::str::from_utf8(use_realization)
        .unwrap()
        .replace("useRealization", "useTransitiveRealization");
    let d = bootstrap(&downstream, downstream_fragment.as_bytes());
    let resolved = downstream.resolve_imports(&producer).unwrap();
    let mut wire = Reader::new(&d.bytes);
    manifest::read(&mut wire, &downstream, &resolved.modules).unwrap();
    let slots = manifest::read_references(&mut wire, &producer, &downstream).unwrap();
    let mut names: Vec<_> = slots.iter().map(|slot| slot.name.as_ref()).collect();
    names.sort_unstable();
    assert_eq!(names, ["Foundation", "Right"]);

    let mut lane = input();
    for (module, section) in [(&foundation, &base), (&left, &a), (&right, &b), (&joined, &c), (&downstream, &d)] {
        lane.name_native_module(module.index, module.name).unwrap();
        lane.import_module_artifact(module, &section.bytes, section.hash).unwrap();
    }
    for input in [&producer, &lane] {
        let name = input.env.name_map()["Claim.realization"];
        let copy = input.env.name_map()["Claim.realization._leap_copy.#1"];
        assert_eq!(input.declaration_identity(name).unwrap().module, crate::parse::ModuleIdentity::Native("Left"));
        assert_eq!(input.declaration_identity(copy).unwrap().module, crate::parse::ModuleIdentity::Native("Right"));
        for consumer in ["Claim.useRealization", "Claim.useTransitiveRealization"] {
            let use_name = input.env.name_map()[consumer];
            let Kind::Definition { value, .. } = input.env.get(use_name).unwrap().kind else {
                panic!("expected realization consumer");
            };
            assert!(matches!(input.t.view_node(value), crate::term::NodeView::Const(n, _) if n == copy), "{consumer}");
        }
    }
}

#[test]
fn bootstrap_resolves_terms_and_members_of_copied_packages() {
    // This package includes a forward reference from one definition to a sibling.
    let stock = crate::fixtures::text!("tests/mutual-definitions/unsafe-clique").as_bytes();
    let mut producer = input();
    let mut lane = input();
    for (index, label) in [(1, "First"), (2, "Second")] {
        let module = module(index, label, &[]);
        for input in [&mut producer, &mut lane] {
            input.name_native_module(index, label).unwrap();
        }
        let section = commit_stock_fixture(&mut producer, &module, &stock[..]).unwrap();
        lane.import_module_artifact(&module, &section.bytes, section.hash).unwrap();
    }
    for input in [&producer, &lane] {
        let first = input.env.name_map()["loop._unsafe_rec"];
        let copied = input.env.name_map()["loop._unsafe_rec._leap_copy.#1"];
        assert_eq!(input.declaration_identity(first).unwrap().module, crate::parse::ModuleIdentity::Native("First"));
        assert_eq!(input.declaration_identity(copied).unwrap().module, crate::parse::ModuleIdentity::Native("Second"));
    }
}

#[test]
fn bootstrap_recursors_follow_their_copied_former() {
    let stock = crate::fixtures::text!("tests/api/quotient");
    let end = stock.find("{\"inductive\":").unwrap();
    let end = end + stock[end..].find('\n').unwrap();
    let fragment = stock[..end].replace(r#""str":"Eq""#, r#""str":"SampleEq""#);
    let mut producer = input();
    let mut lane = input();
    for (index, label) in [(1, "First"), (2, "Second")] {
        let module = module(index, label, &[]);
        for input in [&mut producer, &mut lane] {
            input.name_native_module(index, label).unwrap();
        }
        let section = commit_stock_fixture(&mut producer, &module, fragment.as_bytes()).unwrap();
        lane.import_module_artifact(&module, &section.bytes, section.hash).unwrap();
    }
    for input in [&producer, &lane] {
        let former = input.env.name_map()["SampleEq._leap_copy.#1"];
        let recursor = input.env.name_map()["SampleEq._leap_copy.#1.rec"];
        assert!(matches!(input.env.get(recursor).unwrap().kind, Kind::Recursor { induct, .. } if induct == former));
    }
}

#[test]
fn bootstrap_unsafe_inductives_replay_as_unsafe_axioms() {
    let mut producer = input();
    let module = module(1, "Unsafe", &[]);
    let checkpoint = begin(&mut producer, &module);
    let one = producer.t.succ(0);
    let sort1 = producer.t.node(Node::Sort(one));
    let box_name = producer.env.name("UnsafeBox");
    let mk_name = producer.env.str_name(box_name, "mk");
    let rec_name = producer.env.str_name(box_name, "rec");
    let box_ty = producer.t.constant(box_name, &[]);
    let rec_ty = producer.t.node(Node::Pi(box_ty, box_ty));
    let rows = [
        Decl {
            name: box_name,
            params: vec![],
            ty: sort1,
            kind: Kind::Axiom,
            unsafe_: true,
            partial: false,
            identity: Some(Arc::new(Identity::Inductive {
                params: 0,
                indices: 0,
                ctors: vec![mk_name],
                all: vec![box_name],
                nested: 0,
                recursive: false,
                reflexive: false,
                unsafe_: true,
            })),
        },
        Decl {
            name: mk_name,
            params: vec![],
            ty: box_ty,
            kind: Kind::Axiom,
            unsafe_: true,
            partial: false,
            identity: Some(Arc::new(Identity::Constructor {
                induct: box_name,
                params: 0,
                fields: 0,
                unsafe_: true,
            })),
        },
        Decl {
            name: rec_name,
            params: vec![],
            ty: rec_ty,
            kind: Kind::Axiom,
            unsafe_: true,
            partial: false,
            identity: None,
        },
    ];
    for row in rows {
        producer.env.insert(row).unwrap();
    }
    producer.register_installed(&[box_name, mk_name, rec_name], &[]);
    producer.count += 1;
    let section = producer
        .commit_module_artifact(checkpoint, &module, Provenance::StockBootstrap)
        .unwrap();
    let mut lane = input();
    lane.name_native_module(1, module.name).unwrap();
    assert_eq!(
        lane.import_module_artifact(&module, &section.bytes, section.hash).unwrap(),
        Provenance::StockBootstrap,
    );
    assert_eq!(lane.count, producer.count);
    for name in ["UnsafeBox", "UnsafeBox.mk", "UnsafeBox.rec"] {
        let d = lane.env.get(lane.env.name_map()[name]).unwrap();
        assert!(d.unsafe_ && matches!(d.kind, Kind::Axiom));
    }
}

#[test]
fn bootstrap_preserves_kernel_packages_and_unsafe_mutual_blocks() {
    let fixtures: [&[u8]; 2] = [
        crate::fixtures::text!("tests/api/quotient").as_bytes(),
        crate::fixtures::text!("tests/mutual-definitions/unsafe-clique").as_bytes(),
    ];
    for stock in fixtures {
        let mut producer = input();
        let module = module(1, "Stock", &[]);
        producer.name_native_module(1, module.name).unwrap();
        let section = commit_stock_fixture(&mut producer, &module, stock).unwrap();
        let mut lane = input();
        lane.name_native_module(1, module.name).unwrap();
        assert_eq!(
            lane.import_module_artifact(&module, &section.bytes, section.hash).unwrap(),
            Provenance::StockBootstrap,
        );
        assert_eq!(lane.env.decls().len(), producer.env.decls().len());
        assert_eq!(lane.count, producer.count);
    }
}

#[test]
fn import_rejects_relocating_a_reserved_declaration() {
    let left = module(1, "Left", &[]);
    let right = module(2, "Right", &[]);
    let stock = crate::fixtures::text!("tests/api/quotient").as_bytes();
    let build = |module: &Module<'_>| {
        let mut producer = input();
        producer.name_native_module(module.index, module.name).unwrap();
        commit_stock_fixture(&mut producer, module, &stock[..]).unwrap()
    };
    let a = build(&left);
    let b = build(&right);
    let mut lane = input();
    lane.name_native_module(left.index, left.name).unwrap();
    lane.name_native_module(right.index, right.name).unwrap();
    lane.import_module_artifact(&left, &a.bytes, a.hash).unwrap();
    let before = (lane.env.decls().len(), lane.name_count(), lane.term_counts());
    let error = lane.import_module_artifact(&right, &b.bytes, b.hash).unwrap_err();
    assert!(error.to_string().contains("cannot relocate a reserved or builtin"));
    assert_eq!(before, (lane.env.decls().len(), lane.name_count(), lane.term_counts()));
}

#[test]
fn publication_rejects_a_reserved_declaration_under_an_alias() {
    let mut producer = input();
    let stock = module(1, "Stock", &[]);
    producer.name_native_module(stock.index, stock.name).unwrap();
    let fragment = crate::fixtures::text!("tests/api/quotient").as_bytes();
    commit_stock_fixture(&mut producer, &stock, &fragment[..]).unwrap();

    let before = (producer.env.decls().len(), producer.name_count(), producer.term_counts());
    let unrelated = module(2, "Unrelated", &[]);
    let checkpoint = begin(&mut producer, &unrelated);
    let prop = producer.t.node(Node::Sort(0));
    let alias = axiom(&mut producer, "Eq", prop);
    assert_ne!(alias, producer.env.name_map()["Eq"]);
    let error = producer
        .commit_module_artifact(checkpoint, &unrelated, Provenance::Source)
        .err()
        .expect("publication rejects an alias for the reserved display name");
    assert!(error.to_string().contains("cannot relocate a reserved or builtin"));
    assert_eq!(before, (producer.env.decls().len(), producer.name_count(), producer.term_counts()));
}

/// A module without imports is committed with the toolchain it was entered with, or not at all.
#[test]
fn publication_rejects_a_toolchain_other_than_the_entered_one() {
    let mut producer = input();
    let alone = module(1, "Alone", &[]);
    let before = (producer.env.decls().len(), producer.name_count(), producer.term_counts());
    let checkpoint = begin(&mut producer, &alone);
    let prop = producer.t.node(Node::Sort(0));
    axiom(&mut producer, "a", prop);
    let mut other = module(1, "Alone", &[]);
    other.toolchain[0] ^= 1;
    let error = producer
        .commit_module_artifact(checkpoint, &other, Provenance::Source)
        .err()
        .expect("publication rejects another toolchain");
    assert!(error.to_string().contains("toolchain differs from the entered module"));
    assert_eq!(before, (producer.env.decls().len(), producer.name_count(), producer.term_counts()));
}

fn axiom(input: &mut Input, display: &str, ty: Expr) -> Name {
    let display = input.env.name(display);
    let name = input.declaration_name(display);
    input
        .declare(Declaration::Axiom {
            signature: Signature {
                name,
                params: Vec::new(),
                ty,
            },
            unsafe_: false,
        })
        .unwrap();
    name
}

fn foundation(input: &mut Input, module: &Module<'_>) -> Section {
    let checkpoint = begin(input, module);
    let prop = input.t.node(Node::Sort(0));
    let claim = axiom(input, "Claim", prop);
    let claim = input.t.constant(claim, &[]);
    axiom(input, "Claim.proof", claim);
    axiom(input, "Witness.rec_1", prop);
    let numeric = input.env.name("Numeric");
    let numeric = input.env.num_name(numeric, (1u64 << 40).into());
    input
        .declare(Declaration::Axiom {
            signature: Signature {
                name: numeric,
                params: vec![],
                ty: prop,
            },
            unsafe_: false,
        })
        .unwrap();
    let one = input.t.succ(0);
    let sort = input.t.node(Node::Sort(one));
    let display = input.env.name("Witness");
    let name = input.declaration_name(display);
    let constructor = input.env.str_name(display, "intro");
    let constructor = input.declaration_name(constructor);
    let value_type = input.t.constant(name, &[]);
    input
        .declare(Declaration::Inductive(InductiveBlock {
            params: 0,
            types: vec![Inductive {
                signature: Signature {
                    name,
                    params: Vec::new(),
                    ty: sort,
                },
                indices: 0,
                constructors: vec![Constructor {
                    signature: Signature {
                        name: constructor,
                        params: Vec::new(),
                        ty: value_type,
                    },
                    fields: 0,
                    unsafe_: false,
                }],
                unsafe_: false,
            }],
        }))
        .unwrap();
    input
        .commit_module_artifact(checkpoint, module, Provenance::Source)
        .unwrap()
}

fn dependent(input: &mut Input, module: &Module<'_>) -> Section {
    let checkpoint = begin(input, module);
    let prop = input.t.node(Node::Sort(0));
    let claim = input.env.name("Claim");
    let claim = input.visible_constant(claim);
    let value = input.t.constant(claim, &[]);
    let alias = input.env.name("Alias");
    let name = input.declaration_name(alias);
    input
        .declare(Declaration::Definition {
            signature: Signature {
                name,
                params: Vec::new(),
                ty: prop,
            },
            value,
            hints: Hints::Abbrev,
            safety: Safety::Safe,
        })
        .unwrap();
    let proof = input.env.name("Claim.proof");
    let proof = input.visible_constant(proof);
    let proof = input.t.constant(proof, &[]);
    let name = input.env.name("AliasProof");
    input
        .declare(Declaration::Theorem {
            signature: Signature {
                name,
                params: vec![],
                ty: value,
            },
            value: proof,
        })
        .unwrap();
    input
        .commit_module_artifact(checkpoint, module, Provenance::Source)
        .unwrap()
}

#[test]
fn committed_sections_replay_over_relocated_imports() {
    let mut producer = input();
    let orig_foundation = module(1, "Foundation", &[]);
    let first = foundation(&mut producer, &orig_foundation);
    let deps = [Import {
        module: 1,
        hash: first.hash,
    }; 2];
    let original = module(2, "Consumer", &deps);
    let second = dependent(&mut producer, &original);

    let mut consumer = input();
    let unrelated = consumer.checkpoint().unwrap();
    consumer.enter_module(90, "Unrelated", &[]).unwrap();
    let prop = consumer.t.node(Node::Sort(0));
    let other_claim = axiom(&mut consumer, "Claim", prop);
    let other_claim_type = consumer.t.constant(other_claim, &[]);
    axiom(&mut consumer, "Claim.proof", other_claim_type);
    consumer.commit_checkpoint(&unrelated).unwrap();

    import(&mut consumer, &module(18, "Foundation", &[]), &first);
    let deps = [Import {
        module: 18,
        hash: first.hash,
    }; 2];
    import(
        &mut consumer,
        &module(19, "Consumer", &deps),
        &second,
    );

    let alias = consumer.env.name("Alias");
    let declaration = consumer.env.get(alias).unwrap();
    let Kind::Definition {
        value,
        hints: Hints::Abbrev,
    } = declaration.kind
    else {
        panic!("lost definition")
    };
    let crate::term::NodeView::Const(claim, _) = consumer.t.view_node(value) else {
        panic!("lost constant reference")
    };
    assert_ne!(claim, other_claim);
    assert_eq!(consumer.committed_display_name(claim), other_claim);
    let recursor = consumer.env.name("Witness.rec");
    assert!(
        matches!(&consumer.env.get(recursor).unwrap().kind, Kind::Recursor { rules, .. } if rules.len() == 1)
    );
    let numeric = consumer.env.name("Numeric");
    let numeric = consumer.env.num_name(numeric, (1u64 << 40).into());
    assert!(consumer.env.get(numeric).is_ok());
    assert_eq!(consumer.count, producer.count + 2);

    let count = consumer.count;
    let checkpoint = consumer.checkpoint().unwrap();
    consumer.enter_module(20, "Redeclaration", &[19]).unwrap();
    let theorem = consumer.env.name("AliasProof");
    let proof = consumer.env.name("Claim.proof");
    let proof = consumer.visible_constant(proof);
    let proof = consumer.t.constant(proof, &[]);
    consumer
        .declare(Declaration::Theorem {
            signature: Signature {
                name: theorem,
                params: vec![],
                ty: value,
            },
            value: proof,
        })
        .unwrap();
    consumer.commit_checkpoint(&checkpoint).unwrap();
    assert_eq!(consumer.count, count);

    let mut rebuilt = input();
    let unrelated = rebuilt.checkpoint().unwrap();
    rebuilt.enter_module(90, "Unrelated", &[]).unwrap();
    let prop = rebuilt.t.node(Node::Sort(0));
    let other_claim = axiom(&mut rebuilt, "Claim", prop);
    let other_claim_type = rebuilt.t.constant(other_claim, &[]);
    axiom(&mut rebuilt, "Claim.proof", other_claim_type);
    rebuilt.commit_checkpoint(&unrelated).unwrap();
    import(&mut rebuilt, &module(18, "Foundation", &[]), &first);
    let actual = dependent(&mut rebuilt, &module(19, "Consumer", &deps));
    assert_eq!(actual.bytes, second.bytes);
}

#[test]
fn generated_names_relocate_independently_of_submitted_names() {
    let mut original = input();
    let module = module(1, "Foundation", &[]);
    let section = foundation(&mut original, &module);

    let with_unrelated = || {
        let mut input = input();
        let checkpoint = input.checkpoint().unwrap();
        input.enter_module(90, "Unrelated", &[]).unwrap();
        let prop = input.t.node(Node::Sort(0));
        axiom(&mut input, "Witness", prop);
        input.commit_checkpoint(&checkpoint).unwrap();
        input
    };
    let rebuilt = foundation(&mut with_unrelated(), &module);
    assert_eq!(rebuilt.bytes, section.bytes);

    let mut replayed = with_unrelated();
    import(&mut replayed, &module, &section);
    let checkpoint = replayed.checkpoint().unwrap();
    replayed.enter_module(2, "Consumer", &[1]).unwrap();
    let display = replayed.env.name("Witness");
    let former = replayed.visible_constant(display);
    let constructor_display = replayed.env.name("Witness.intro");
    let constructor = replayed.visible_constant(constructor_display);
    let pre_existing = replayed.env.name("Witness.rec_1");
    let recursor = replayed.env.name("Witness.rec");
    let recursor = replayed.visible_constant(recursor);
    assert_ne!(former, display);
    assert_eq!(recursor, replayed.env.str_name(former, "rec"));
    assert_eq!(constructor, replayed.env.str_name(former, "intro"));
    assert_eq!(replayed.visible_constant(pre_existing), pre_existing);
    assert!(
        matches!(replayed.env.get(constructor).unwrap().kind, Kind::Constructor { induct, .. } if induct == former)
    );
    replayed.rollback(checkpoint).unwrap();
}

#[test]
fn rejects_truncation_wrong_manifest_and_trailing_data_atomically() {
    let mut producer = input();
    let module = module(1, "Foundation", &[]);
    let section = foundation(&mut producer, &module);

    let mut reader = input();
    reader
        .name_native_module(module.index, module.name)
        .unwrap();
    let saved = (reader.env.names().len(), reader.t.checkpoint(), reader.count);
    for len in 0..section.bytes.len() {
        let truncated = &section.bytes[..len];
        assert!(
            reader
                .import_module_artifact(&module, truncated, section_hash(truncated))
                .is_err(),
            "length {len}"
        );
        assert_eq!(
            (reader.env.names().len(), reader.t.checkpoint(), reader.count),
            saved
        );
        assert_eq!(reader.env.decls().len(), 0);
    }
    let mut appended = section.bytes.clone();
    appended.push(0);
    assert!(
        reader
            .import_module_artifact(&module, &appended, section_hash(&appended))
            .is_err()
    );
    let mut wrong = module;
    wrong.toolchain[0] ^= 1;
    assert!(
        reader
            .import_module_artifact(&wrong, &section.bytes, section.hash)
            .is_err()
    );
    wrong.toolchain = TOOLCHAIN;
    reader
        .import_module_artifact(&wrong, &section.bytes, section.hash)
        .unwrap();
    assert_eq!(reader.env.decls().len(), producer.env.decls().len());
}

#[test]
fn rejects_a_manifest_that_changes_the_import_identity() {
    let mut producer = input();
    let base = module(1, "Foundation", &[]);
    let first = foundation(&mut producer, &base);
    let imports = [Import {
        module: 1,
        hash: first.hash,
    }; 2];
    let source = module(2, "Consumer", &imports);
    let section = dependent(&mut producer, &source);

    let mut reader = input();
    import(&mut reader, &base, &first);
    reader
        .name_native_module(source.index, source.name)
        .unwrap();
    let wrong = module(2, "Consumer", &imports[..1]);
    assert!(
        reader
            .import_module_artifact(&wrong, &section.bytes, section.hash)
            .is_err()
    );
    let broken = [Import {
        hash: [12; 32],
        ..imports[0]
    }; 2];
    let wrong = module(2, "Consumer", &broken);
    assert!(
        reader
            .import_module_artifact(&wrong, &section.bytes, section.hash)
            .is_err()
    );
    reader
        .import_module_artifact(&source, &section.bytes, section.hash)
        .unwrap();
}

#[test]
fn rejects_a_sparse_reference_to_an_unrelated_artifact() {
    let mut producer = input();
    let base = module(1, "Foundation", &[]);
    let first = foundation(&mut producer, &base);
    let unrelated = module(2, "Unrelated", &[]);
    let checkpoint = begin(&mut producer, &unrelated);
    let other = producer
        .commit_module_artifact(checkpoint, &unrelated, Provenance::Source)
        .unwrap();
    let imports = [Import { module: base.index, hash: first.hash }];
    let consumer = module(3, "Consumer", &imports);
    let section = dependent(&mut producer, &consumer);

    let mut reader = Reader::new(&section.bytes);
    let resolved = consumer.resolve_imports(&producer).unwrap();
    manifest::read(&mut reader, &consumer, &resolved.modules).unwrap();
    assert_eq!(reader.count(36).unwrap(), 1);
    let start = section.bytes.len() - reader.remaining_len();
    assert_eq!(reader.text().unwrap(), base.name);
    reader.bytes(32).unwrap();
    let end = section.bytes.len() - reader.remaining_len();

    let mut altered = Writer { bytes: section.bytes[..start].to_vec() };
    altered.blob(unrelated.name.as_bytes()).unwrap();
    altered.bytes.extend_from_slice(&other.hash);
    altered.bytes.extend_from_slice(&section.bytes[end..]);
    let mut lane = input();
    import(&mut lane, &base, &first);
    import(&mut lane, &unrelated, &other);
    lane.name_native_module(consumer.index, consumer.name).unwrap();
    let error = lane
        .import_module_artifact(&consumer, &altered.bytes, section_hash(&altered.bytes))
        .unwrap_err();
    assert!(error.to_string().contains("reference module is outside its imports"));
    assert!(!lane.in_module());
    lane.import_module_artifact(&consumer, &section.bytes, section.hash).unwrap();
}

#[test]
fn shared_universe_dag_does_not_require_recursive_validation() {
    let module = module(1, "UniverseDag", &[]);
    let mut writer = Writer::default();
    manifest::write(
        &mut writer,
        module.name,
        &module.toolchain,
        Provenance::Source,
        &[],
        &[],
    )
    .unwrap();
    writer.count(0).unwrap(); // names
    let levels = 4096;
    writer.count(levels).unwrap();
    writer.byte(0);
    for i in 1..levels {
        writer.byte(3);
        let child = Row::local(i - 1).unwrap();
        writer.row(child);
        writer.row(child);
    }
    writer.count(0).unwrap(); // declaration blocks
    writer.count(1).unwrap(); // terms
    writer.byte(1);
    writer.row(Row::local(levels - 1).unwrap());

    let mut input = input();
    input.name_native_module(module.index, module.name).unwrap();
    input
        .import_module_artifact(&module, &writer.bytes, section_hash(&writer.bytes))
        .unwrap();
    let rows = &input.views.artifacts[&module.index].rows;
    assert!(rows.is_owned(), "replay should own its tables");
    assert_eq!(rows.table_len(Table::Levels), levels);
    assert_eq!(rows.table_len(Table::Terms), 1);
    assert!(!input.t.polymorphic_at(rows.get(Table::Terms, 0).unwrap()));
}

#[test]
fn replay_keeps_same_block_references_and_provenance() {
    let module = module(9, "Recursive", &[]);
    let mut producer = input();
    let checkpoint = begin(&mut producer, &module);
    let ty = producer.t.node(Node::Sort(0));
    let left = producer.env.name("left");
    let right = producer.env.name("right");
    let defs = [(left, right), (right, left)]
        .into_iter()
        .map(|(name, other)| MutualDefinition {
            signature: Signature {
                name,
                params: Vec::new(),
                ty,
            },
            value: producer.t.constant(other, &[]),
            hints: Hints::Opaque,
        })
        .collect();
    producer
        .declare(Declaration::MutualDefinitions {
            defs,
            safety: Safety::Unsafe,
        })
        .unwrap();
    let section = producer
        .commit_module_artifact(checkpoint, &module, Provenance::StandIn)
        .unwrap();

    let mut reader = input();
    reader
        .name_native_module(module.index, module.name)
        .unwrap();
    assert_eq!(
        reader
            .import_module_artifact(&module, &section.bytes, section.hash)
            .unwrap(),
        Provenance::StandIn
    );
    assert_eq!(reader.count, producer.count);
    let left = reader.env.name("left");
    let right = reader.env.name("right");
    for (name, expected) in [(left, right), (right, left)] {
        let declaration = reader.env.get(name).unwrap();
        assert!(declaration.unsafe_);
        let Kind::Definition { value, .. } = declaration.kind else {
            panic!("lost definition")
        };
        assert!(
            matches!(reader.t.view_node(value), crate::term::NodeView::Const(other, _) if other == expected)
        );
    }
}

#[test]
fn native_entry_rejects_an_unowned_base_declaration() {
    let mut input = input();
    let ty = input.t.node(Node::Sort(0));
    axiom(&mut input, "Unowned", ty);
    input.flush().unwrap();
    let module = module(1, "Native", &[]);
    input.name_native_module(module.index, module.name).unwrap();
    let Err(error) = input.begin_module_artifact(&module) else {
        panic!("accepted unowned base")
    };
    assert!(error.to_string().contains("unowned declarations"));
    assert_eq!(input.count, 1);
}

#[test]
fn an_encoding_failure_discards_the_committed_module() {
    let module = module(1, "Publisher", &[]);
    let mut input = input();
    let checkpoint = begin(&mut input, &module);
    let prop = input.t.node(Node::Sort(0));
    let required = axiom(&mut input, "Required", prop);
    let proposition = input.t.constant(required, &[]);
    axiom(&mut input, "Requires", proposition);
    // Retain the accepted declarations while making one of them unaddressable to the encoder.
    input.views.installed_blocks.remove(0);
    let Err(error) = input.commit_module_artifact(checkpoint, &module, Provenance::Source) else {
        panic!("encoded an incomplete declaration block list")
    };
    assert!(error.to_string().contains("outside artifact imports"));
    assert_eq!(input.count, 0);
    assert_eq!(input.env.decls().len(), 0);
    let retry = input.begin_module_artifact(&module).unwrap();
    input.rollback_module_artifact(retry).unwrap();
}

#[test]
fn enclosing_rollback_discards_artifact_rows() {
    let module = module(1, "Foundation", &[]);
    let mut producer = input();
    producer
        .name_native_module(module.index, module.name)
        .unwrap();
    let outer = producer.checkpoint().unwrap();
    let checkpoint = producer.begin_module_artifact(&module).unwrap();
    let prop = producer.t.node(Node::Sort(0));
    axiom(&mut producer, "Claim", prop);
    let section = producer
        .commit_module_artifact(checkpoint, &module, Provenance::Source)
        .unwrap();
    assert!(producer.views.artifacts.contains_key(&module.index));
    producer.rollback(outer).unwrap();
    assert!(producer.env.decls().len() == 0);
    assert!(!producer.views.artifacts.contains_key(&module.index));

    let outer = producer.checkpoint().unwrap();
    producer
        .import_module_artifact(&module, &section.bytes, section.hash)
        .unwrap();
    assert!(producer.views.artifacts.contains_key(&module.index));
    producer.rollback(outer).unwrap();
    assert!(producer.env.decls().len() == 0);
    assert!(!producer.views.artifacts.contains_key(&module.index));

    producer
        .import_module_artifact(&module, &section.bytes, section.hash)
        .unwrap();
    assert_eq!(producer.env.decls().len(), 1);
}

#[test]
fn rolled_back_native_module_reenters_as_a_stand_in() {
    let mut lane = input();
    let module = module(7, "Retry", &[]);
    let checkpoint = begin(&mut lane, &module);
    let prop = lane.t.node(Node::Sort(0));
    let abandoned = axiom(&mut lane, "Abandoned", prop);
    assert!(lane.current_module_is(module.index));
    assert!(lane.declaration_identity(abandoned).is_some());

    lane.rollback_module_artifact(checkpoint).unwrap();
    assert!(!lane.in_module());
    assert_eq!(lane.env.decls().len(), 0);
    assert!(lane.declaration_identity(abandoned).is_none());
    assert!(!lane.views.artifacts.contains_key(&module.index));
    assert!(lane.views.direct_imports.is_empty());
    assert!(lane.views.installed_blocks.is_empty());
    assert_eq!(lane.native_module_name(module.index), Some(module.name));

    let retry = lane.begin_module_artifact(&module).unwrap();
    let prop = lane.t.node(Node::Sort(0));
    let replacement = axiom(&mut lane, "Replacement", prop);
    assert_eq!(lane.declaration_identity(replacement).unwrap().row, 0);
    let section = lane
        .commit_module_artifact(retry, &module, Provenance::StandIn)
        .unwrap();
    assert_eq!(
        lane.views.artifacts[&module.index].provenance,
        Provenance::StandIn
    );
    assert_eq!(lane.views.artifacts[&module.index].hash, section.hash);
}

struct BootstrapImageFile(std::path::PathBuf);

impl BootstrapImageFile {
    fn new() -> Self {
        use std::sync::atomic::{AtomicUsize, Ordering};
        static NEXT: AtomicUsize = AtomicUsize::new(0);
        Self(std::env::temp_dir().join(format!(
            "leap-bootstrap-test-{}-{}.image",
            std::process::id(),
            NEXT.fetch_add(1, Ordering::Relaxed),
        )))
    }

    fn backing(&self, edit: impl FnOnce(&mut [u8])) -> crate::snapshot::Backing {
        struct Aligned(Vec<u64>);
        impl AsRef<[u8]> for Aligned {
            fn as_ref(&self) -> &[u8] {
                bytemuck::cast_slice(&self.0)
            }
        }

        let mut bytes = std::fs::read(&self.0).unwrap();
        edit(&mut bytes);
        let words = bytes
            .chunks_exact(8)
            .map(|chunk| u64::from_le_bytes(chunk.try_into().unwrap()))
            .collect();
        Arc::new(Aligned(words))
    }
}

impl Drop for BootstrapImageFile {
    fn drop(&mut self) {
        let _ = std::fs::remove_file(&self.0);
    }
}

#[test]
fn mapped_bootstrap_restores_import_bindings_and_aliases() {
    use crate::snapshot::{load_bootstrap_mapped, write_bootstrap};
    let first = module(4, "First", &[]);
    let sibling = module(2, "Sibling", &[]);
    let stock = |module: &Module<'_>| {
        let mut producer = input();
        producer
            .name_native_module(module.index, module.name)
            .unwrap();
        commit_stock_fixture(&mut producer, module, BOOTSTRAP_FOUNDATION.as_bytes())
            .unwrap()
    };
    let a = stock(&first);
    let b = stock(&sibling);
    let stock_imports = [Import {
        module: first.index,
        hash: a.hash,
    }; 2];
    let dependent = module(6, "Dependent", &stock_imports);
    let mut producer = input();
    producer
        .name_native_module(first.index, first.name)
        .unwrap();
    producer
        .name_native_module(dependent.index, dependent.name)
        .unwrap();
    producer
        .import_module_artifact(&first, &a.bytes, a.hash)
        .unwrap();
    let c = commit_stock_fixture(&mut producer, &dependent, BOOTSTRAP_DEPENDENT.as_bytes())
        .unwrap();
    let sections = [
        (first.index, a.hash),
        (sibling.index, b.hash),
        (dependent.index, c.hash),
    ];
    let mut replay = input();
    for (module, section) in [(&first, &a), (&sibling, &b), (&dependent, &c)] {
        replay
            .name_native_module(module.index, module.name)
            .unwrap();
        assert_eq!(
            replay
                .import_module_artifact(module, &section.bytes, section.hash)
                .unwrap(),
            Provenance::StockBootstrap,
        );
    }
    let file = BootstrapImageFile::new();
    write_bootstrap(&replay, &file.0, &sections, TOOLCHAIN).unwrap();
    let mut mapped = load_bootstrap_mapped(
        file.backing(|_| {}),
        &sections,
        TOOLCHAIN,
        NonZeroUsize::MIN,
    )
    .unwrap();
    let replayed_rows = &replay.views.artifacts[&first.index].rows;
    let mapped_rows = &mapped.views.artifacts[&first.index].rows;
    assert!(mapped_rows.is_mapped());
    assert!(replayed_rows.is_owned(), "replay should own its tables");
    for table in [Table::Names, Table::Levels, Table::Terms, Table::Declarations] {
        let len = replayed_rows.table_len(table);
        for index in 0..len {
            let id = replayed_rows.get(table, index).unwrap();
            let row = Row { slot: 0, index: index as u32 };
            assert_eq!(arena::resolve(row, &Rows::default(), &[mapped_rows], table).unwrap(), id);
        }
        assert!(mapped_rows.get(table, len).is_none());
    }
    assert_eq!(mapped_rows.level(0), replayed_rows.level(0));
    assert_eq!(mapped_rows.address(0), replayed_rows.address(0));
    assert_eq!(
        mapped.views.artifacts[&dependent.index].direct,
        [first.index, first.index]
    );
    let theorem = mapped.env.name("Claim.theorem");
    let identity = mapped.declaration_identity(theorem).unwrap();
    assert!(matches!(
        identity.module,
        ModuleIdentity::Native("Dependent")
    ));
    assert_eq!(identity.row, 0);
    let mut reversed = sections;
    reversed.reverse();
    assert!(
        load_bootstrap_mapped(
            file.backing(|_| {}),
            &reversed,
            TOOLCHAIN,
            NonZeroUsize::MIN,
        )
        .is_err()
    );
    assert!(
        load_bootstrap_mapped(file.backing(|_| {}), &sections, [0; 32], NonZeroUsize::MIN,)
            .is_err()
    );
    for provenance in [3, u8::MAX] {
        let backing = file.backing(|bytes| {
            let magic = b"leap-stock-bootstrp2";
            let start = bytes
                .windows(magic.len())
                .position(|window| window == magic)
                .unwrap();
            bytes[start + magic.len() + 32 + 4 + 4 + 32] = provenance;
        });
        assert!(load_bootstrap_mapped(backing, &sections, TOOLCHAIN, NonZeroUsize::MIN).is_err());
    }
    // Corrupting the mmap'd declaration owner table is rejected on load.
    {
        let backing = file.backing(|bytes| {
            let magic = b"leap-stock-bootstrp2";
            let start = bytes
                .windows(magic.len())
                .position(|window| window == magic)
                .unwrap();
            let after_ids = start + magic.len() + 32 + 4 + sections.len() * 37;
            let aligned = (after_ids + 3) & !3;
            // Flip the first declaration's ordinal word (right after decl_count u32).
            bytes[aligned + 4] ^= 1;
        });
        assert!(load_bootstrap_mapped(backing, &sections, TOOLCHAIN, NonZeroUsize::MIN).is_err());
    }

    let imports = [Import {
        module: sibling.index,
        hash: b.hash,
    }; 2];
    let consumer = module(8, "Consumer", &imports);
    let replayed = begin(&mut replay, &consumer);
    let loaded = begin(&mut mapped, &consumer);
    for lane in [&mut replay, &mut mapped] {
        let claim = lane.env.name("Claim");
        let visible = lane.visible_constant(claim);
        assert_ne!(visible, claim);
        assert_eq!(lane.committed_display_name(visible), claim);
        let identity = lane.declaration_identity(visible).unwrap();
        assert!(matches!(identity.module, ModuleIdentity::Native("Sibling")));
        assert_eq!(identity.row, 0);
        let ty = lane.t.constant(visible, &[]);
        axiom(lane, "UsesSibling", ty);
    }
    let section = replay
        .commit_module_artifact(replayed, &consumer, Provenance::Source)
        .unwrap();
    let mapped_section = mapped
        .commit_module_artifact(loaded, &consumer, Provenance::Source)
        .unwrap();
    assert_eq!(section.bytes, mapped_section.bytes);
    assert_eq!(section.hash, mapped_section.hash);
    let mut importer = load_bootstrap_mapped(
        file.backing(|_| {}),
        &sections,
        TOOLCHAIN,
        NonZeroUsize::MIN,
    )
    .unwrap();
    import(&mut importer, &consumer, &section);
    assert_eq!(importer.count, replay.count);
}

#[test]
fn partial_axiom_views_are_scoped_to_the_importing_module() {
    use crate::snapshot::{load_bootstrap_mapped, write_bootstrap};

    let mut producer = input();
    let source = module(1, "Source", &[]);
    let checkpoint = begin(&mut producer, &source);
    let prop = producer.t.node(Node::Sort(0));
    let claim = axiom(&mut producer, "Claim", prop);
    let ty = producer.t.constant(claim, &[]);
    let name = producer.env.name("loop");
    let value = producer.t.constant(name, &[]);
    let signature = Signature { name, params: vec![], ty };
    producer.declare(Declaration::Definition {
        signature, value, hints: Hints::Opaque, safety: Safety::Partial,
    }).unwrap();
    let section = producer.commit_module_artifact(checkpoint, &source, Provenance::Source).unwrap();
    let sections = [(source.index, section.hash)];

    let file = BootstrapImageFile::new();
    write_bootstrap(&producer, &file.0, &sections, TOOLCHAIN).unwrap();
    let mapped = load_bootstrap_mapped(file.backing(|_| {}), &sections, TOOLCHAIN, NonZeroUsize::MIN).unwrap();
    let mut replayed = input();
    import(&mut replayed, &source, &section);

    for mut lane in [producer, mapped, replayed] {
        let imports = [Import { module: source.index, hash: section.hash }];
        let name = lane.env.name("loop");
        let ty = lane.env.get(name).unwrap().ty;
        assert!(lane.env.get(name).unwrap().partial);
        let axioms = [(source.index, name)];
        let public = Module { partial_axioms: &axioms, ..module(2, "Public", &imports) };
        let outer = begin(&mut lane, &public);
        let d = lane.env.get(name).unwrap();
        assert!(matches!(d.kind, Kind::Axiom) && d.unsafe_ && !d.partial);
        let value = lane.t.constant(name, &[]);
        let downstream = lane.env.name("downstream");
        let inner = lane.checkpoint().unwrap();
        let proof = Declaration::Theorem {
            signature: Signature { name: downstream, params: vec![], ty },
            value,
        };
        let error = lane.declare(proof).and_then(|()| lane.flush()).unwrap_err().to_string();
        assert!(error.contains("it uses unsafe declaration 'loop'"), "{error}");
        lane.rollback(inner).unwrap();
        let use_partial = || Declaration::Definition {
            signature: Signature { name: downstream, params: vec![], ty },
            value, hints: Hints::Opaque, safety: Safety::Partial,
        };
        let inner = lane.checkpoint().unwrap();
        let error = lane.declare(use_partial()).unwrap_err().to_string();
        assert!(error.contains("it uses unsafe declaration 'loop'"), "{error}");
        lane.rollback(inner).unwrap();
        assert!(lane.env.get(name).unwrap().unsafe_);
        lane.commit_module_artifact(outer, &public, Provenance::Source).unwrap();
        assert!(lane.env.get(name).unwrap().partial);

        let private = module(3, "Private", &imports);
        let checkpoint = begin(&mut lane, &private);
        lane.declare(use_partial()).unwrap();
        let private_section = lane.commit_module_artifact(checkpoint, &private, Provenance::Source).unwrap();

        // Replaying a section under the public view must recheck its use of the import.
        let mut check = input();
        import(&mut check, &source, &section);
        check.name_native_module(private.index, private.name).unwrap();
        let axioms = [(source.index, check.env.name("loop"))];
        let exported = Module { partial_axioms: &axioms, ..private };
        let error = check.import_module_artifact(&exported, &private_section.bytes, private_section.hash)
            .unwrap_err().to_string();
        assert!(error.contains("it uses unsafe declaration 'loop'"), "{error}");
        assert!(check.env.get(axioms[0].1).unwrap().partial);
    }
}

#[test]
fn mapped_dependency_image_retains_mixed_section_provenance() {
    use crate::snapshot::{load_bootstrap_mapped, write_bootstrap};

    let mut producer = input();
    let stock = module(4, "Stock", &[]);
    producer
        .name_native_module(stock.index, stock.name)
        .unwrap();
    let stock_section = commit_stock_fixture(&mut producer, &stock, BOOTSTRAP_FOUNDATION.as_bytes())
        .unwrap();

    let stock_imports = [Import { module: stock.index, hash: stock_section.hash }];
    let source = module(1, "Source", &stock_imports);
    let checkpoint = begin(&mut producer, &source);
    let claim = producer.env.name("Claim");
    let claim = producer.visible_constant(claim);
    let ty = producer.t.constant(claim, &[]);
    axiom(&mut producer, "SourceProof", ty);
    let source_section = producer
        .commit_module_artifact(checkpoint, &source, Provenance::Source)
        .unwrap();

    let source_imports = [Import { module: source.index, hash: source_section.hash }];
    let stand_in = module(7, "StandIn", &source_imports);
    let checkpoint = begin(&mut producer, &stand_in);
    let prop = producer.t.node(Node::Sort(0));
    axiom(&mut producer, "StandInClaim", prop);
    let stand_in_section = producer
        .commit_module_artifact(checkpoint, &stand_in, Provenance::StandIn)
        .unwrap();

    let committed = [
        (&stock, &stock_section, Provenance::StockBootstrap),
        (&source, &source_section, Provenance::Source),
        (&stand_in, &stand_in_section, Provenance::StandIn),
    ];
    let sections = committed.map(|(module, section, _)| (module.index, section.hash));
    let mut replay = input();
    for (module, _, _) in committed {
        replay
            .name_native_module(module.index, module.name)
            .unwrap();
    }
    for (module, section, provenance) in committed {
        assert_eq!(
            replay
                .import_module_artifact(module, &section.bytes, section.hash)
                .unwrap(),
            provenance,
        );
    }

    let file = BootstrapImageFile::new();
    write_bootstrap(&replay, &file.0, &sections, TOOLCHAIN).unwrap();
    let mapped = load_bootstrap_mapped(file.backing(|_| {}), &sections, TOOLCHAIN, NonZeroUsize::MIN)
        .unwrap();
    for (module, section, provenance) in committed {
        let installed = &mapped.views.artifacts[&module.index];
        assert_eq!(installed.hash, section.hash);
        assert_eq!(installed.provenance, provenance);
        assert_eq!(installed.direct, replay.views.artifacts[&module.index].direct);
        assert!(installed.rows.is_mapped());
    }
}

#[test]
fn bootstrap_replay_resolves_literal_support_from_earlier_blocks() {
    let module = module(1, "StringLiterals", &[]);
    let mut producer = input();
    producer.name_native_module(module.index, module.name).unwrap();
    let fragment = crate::fixtures::text!("verification/counterexamples/string-ordinary").as_bytes();
    let section = commit_stock_fixture(&mut producer, &module, fragment).unwrap();

    let mut reader = input();
    reader.name_native_module(module.index, module.name).unwrap();
    assert_eq!(
        reader.import_module_artifact(&module, &section.bytes, section.hash).unwrap(),
        Provenance::StockBootstrap,
    );
    let literal = reader.env.get(reader.env.name_map()["literal1"]).unwrap();
    let Kind::Definition { value, .. } = literal.kind else {
        panic!("the literal declaration is a definition");
    };
    assert!(matches!(reader.t.unpack(value), Node::Str(s) if s.as_str() == "abc"));
}

#[test]
fn a_term_table_literal_requires_its_support_package_even_when_no_root_reaches_it() {
    let module = module(1, "MissingLiteralSupport", &[]);
    let mut section = Writer::default();
    manifest::write(
        &mut section,
        module.name,
        &module.toolchain,
        Provenance::Source,
        &[],
        &[],
    )
    .unwrap();
    section.count(0).unwrap(); // names
    section.count(0).unwrap(); // levels
    section.count(0).unwrap(); // declaration blocks
    section.count(1).unwrap(); // terms
    section.byte(9);
    section.blob(b"orphan").unwrap();

    let mut reader_input = input();
    reader_input.name_native_module(module.index, module.name).unwrap();
    let error = reader_input
        .import_module_artifact(&module, &section.bytes, section_hash(&section.bytes))
        .unwrap_err();
    assert!(error.to_string().contains("missing literal support"), "{error}");
    assert!(!reader_input.views.artifacts.contains_key(&module.index));
}

fn declare_pinned_add(input: &mut Input) {
    use crate::ingest::decode;
    use crate::parse::{flag, uint};

    let mut doc = crate::json::Document::default();
    for line in crate::fixtures::text!("tests/nat-init").lines().skip(1) {
        let record = decode(&mut doc, line).unwrap();
        let Some(v) = input.commit_term(record).unwrap() else { continue };
        if let Some(block) = v.get("inductive") {
            let make_signature = |d| {
                let d = input.base_decl(d, Kind::Axiom).unwrap();
                Signature {name: d.name, params: d.params, ty: d.ty}
            };
            let mut types = block.field("types").unwrap().elements().unwrap();
            let Some(record) = types.next() else { continue };
            let signature = make_signature(record);
            if !["Nat", "PProd", "PUnit"].contains(&input.env.names()[signature.name as usize].as_ref()) {
                continue;
            }
            assert!(types.next().is_none());
            let constructors = block.field("ctors").unwrap().elements().unwrap().map(|ctor| {
                Constructor {
                    signature: make_signature(ctor),
                    fields: uint(ctor, "numFields").unwrap() as u32,
                    unsafe_: flag(ctor, "isUnsafe").unwrap(),
                }
            }).collect();
            input.declare(Declaration::Inductive(InductiveBlock {
                params: uint(record, "numParams").unwrap() as u32,
                types: vec![Inductive {
                    signature,
                    indices: uint(record, "numIndices").unwrap() as u32,
                    constructors,
                    unsafe_: flag(record, "isUnsafe").unwrap(),
                }],
            })).unwrap();
        } else if let Some(definition) = v.get("def") {
            let d = input.base_decl(definition, Kind::Axiom).unwrap();
            if !["Nat.add", "Nat.add._f", "Nat.add.match_1", "Nat.below", "Nat.brecOn",
                "Nat.brecOn.go", "Nat.casesOn"].contains(&input.env.names()[d.name as usize].as_ref()) {
                continue;
            }
            let value = input.expr(definition.field("value").unwrap()).unwrap();
            let hint = definition.field("hints").unwrap();
            let hints = match hint.as_str().ok().as_deref() {
                Some("abbrev") => Hints::Abbrev,
                Some("opaque") => Hints::Opaque,
                _ => Hints::Regular(uint(hint, "regular").unwrap() as u32),
            };
            assert_eq!(definition.field("safety").unwrap().as_str().unwrap().as_ref(), "safe");
            input.declare(Declaration::Definition {
                signature: Signature {name: d.name, params: d.params, ty: d.ty},
                value,
                hints,
                safety: Safety::Safe,
            }).unwrap();
        }
    }
    input.flush().unwrap();
}

#[test]
fn pinned_nat_add_authorizes_with_its_helper_under_a_copy_name() {
    let unrelated = module(1, "OtherArithmetic", &[]);
    let pinned = module(2, "PinnedArithmetic", &[]);
    let mut other = input();
    let other_checkpoint = begin(&mut other, &unrelated);
    let prop = other.t.node(Node::Sort(0));
    axiom(&mut other, "Nat.add._f", prop);
    let other_section = other
        .commit_module_artifact(other_checkpoint, &unrelated, Provenance::Source)
        .unwrap();

    let mut writer = input();
    let checkpoint = begin(&mut writer, &pinned);
    declare_pinned_add(&mut writer);
    let writer_add = writer.env.name_map()["Nat.add"];
    assert!(crate::native::verdict(&mut writer.t, &writer.env, &crate::synthetic::Context::LIVE, writer_add));
    let section = writer
        .commit_module_artifact(checkpoint, &pinned, Provenance::Source)
        .unwrap();

    let mut control = input();
    let _ = control.env.name("unrelatedHandlePadding");
    import(&mut control, &pinned, &section);
    let control_add = control.env.name_map()["Nat.add"];
    assert_ne!(control_add, writer_add);
    assert!(crate::native::verdict(&mut control.t, &control.env, &crate::synthetic::Context::LIVE, control_add));

    let mut receiver = input();
    let _ = receiver.env.name("unrelatedHandlePadding");
    import(&mut receiver, &unrelated, &other_section);
    import(&mut receiver, &pinned, &section);
    let receiver_add = receiver.env.name_map()["Nat.add"];
    let copy = receiver.env.name_map()["Nat.add._f._leap_copy.#1"];
    assert!(matches!(receiver.env.get(copy).unwrap().kind, Kind::Definition { .. }));
    assert!(crate::native::verdict(&mut receiver.t, &receiver.env, &crate::synthetic::Context::LIVE, receiver_add));
}

/// What a restage must keep of `input`: every name (key and display), level, node and declaration, and the views'
/// copies, by handle.
fn contents(input: &Input) -> (Vec<String>, Vec<String>, Vec<String>, Vec<String>, String) {
    let names = (0..input.env.names().len()).map(|i| format!("{:?} {}", input.env.name_keys()[i], input.env.names()[i])).collect();
    let levels = (0..input.t.u.levels.len()).map(|i| format!("{:?}", input.t.u.levels[i])).collect();
    let nodes = (0..input.t.node_len()).map(|i| format!("{:?}", input.t.unpack(i as u32))).collect();
    let mut decls: Vec<String> = input.env.decls().iter().map(|(n, d)| format!("{n} {d:?}")).collect();
    decls.sort();
    (names, levels, nodes, decls, format!("{:?}", input.copies()))
}

/// Module `module`, over its imports already installed, with an axiom `display` of the type `Alias`.
fn holds_alias(input: &mut Input, module: &Module<'_>, display: &str) -> Section {
    let checkpoint = begin(input, module);
    let alias = input.env.name("Alias");
    let alias = input.visible_constant(alias);
    let ty = input.t.constant(alias, &[]);
    axiom(input, display, ty);
    input
        .commit_module_artifact(checkpoint, module, Provenance::Source)
        .unwrap()
}

#[test]
fn a_restaged_replay_is_the_replay() {
    use crate::snapshot::{load_bootstrap_mapped, write_bootstrap};
    let mut producer = input();
    let foundation_module = module(1, "Foundation", &[]);
    let f = foundation(&mut producer, &foundation_module);
    let over_f = [Import { module: 1, hash: f.hash }; 2];
    let dependent_module = module(2, "Dependent", &over_f);
    let d = dependent(&mut producer, &dependent_module);
    let over_d = [Import { module: 2, hash: d.hash }];
    let holder = module(3, "Holder", &over_d);
    let e = holds_alias(&mut producer, &holder, "AliasHolds");
    let over_e = [Import { module: 3, hash: e.hash }];
    let checked = module(4, "Checked", &over_e);
    let modules = [(&foundation_module, &f), (&dependent_module, &d), (&holder, &e)];

    // Every section replayed into one input.
    let mut replay = input();
    for (module, section) in modules {
        import(&mut replay, module, section);
    }
    let installed = replay.count;
    let before_check = contents(&replay);
    let replayed = holds_alias(&mut replay, &checked, "AliasAgain");

    // The same sections, with the input written as an image and loaded back after the first and after the second:
    // the second image is written over the first's mapped rows and the second section's replayed ones.
    // As a build does, every module is named before any section comes, and a loaded image names again those it lacks.
    let files = [BootstrapImageFile::new(), BootstrapImageFile::new()];
    let named = [&foundation_module, &dependent_module, &holder, &checked];
    let mut restaged = input();
    for module in named {
        restaged.name_native_module(module.index, module.name).unwrap();
    }
    let mut sections = Vec::new();
    for (i, (module, section)) in modules.into_iter().enumerate() {
        assert_eq!(restaged.import_module_artifact(module, &section.bytes, section.hash).unwrap(), Provenance::Source);
        sections.push((module.index, section.hash));
        if let Some(file) = files.get(i) {
            write_bootstrap(&restaged, &file.0, &sections, TOOLCHAIN).unwrap();
            restaged = load_bootstrap_mapped(file.backing(|_| {}), &sections, TOOLCHAIN, NonZeroUsize::MIN).unwrap();
            assert!(restaged.views.artifacts[&module.index].rows.is_mapped());
            for later in &named[i + 1..] {
                restaged.name_native_module(later.index, later.name).unwrap();
            }
        }
    }
    assert!(restaged.views.artifacts[&holder.index].rows.is_owned());
    assert_eq!(restaged.count, installed);
    // The replay's contents, its theorem's identity included, are the restaged input's, before and after the check.
    assert!(replay.env.decls().iter().any(|(_, d)| d.identity.is_some()));
    assert_eq!(contents(&restaged), before_check);
    let checkpoint = restaged.begin_module_artifact(&checked).unwrap();
    let alias = restaged.env.name("Alias");
    let alias = restaged.visible_constant(alias);
    let ty = restaged.t.constant(alias, &[]);
    axiom(&mut restaged, "AliasAgain", ty);
    let restaged_section = restaged.commit_module_artifact(checkpoint, &checked, Provenance::Source).unwrap();
    assert_eq!(restaged_section.bytes, replayed.bytes);
    assert_eq!(restaged_section.hash, replayed.hash);
    assert_eq!(restaged.count, replay.count);
    assert_eq!(contents(&restaged), contents(&replay));
    for name in ["Claim", "Claim.proof", "Alias", "AliasProof", "AliasHolds", "AliasAgain", "Witness", "Witness.intro", "Witness.rec"] {
        let (a, b) = (replay.env.name(name), restaged.env.name(name));
        let (a, b) = (replay.visible_constant(a), restaged.visible_constant(b));
        assert_eq!(replay.declaration_identity(a).unwrap(), restaged.declaration_identity(b).unwrap(), "{name}");
    }
}

#[test]
fn a_restage_refuses_an_open_checkpoint_and_an_entered_module() {
    use crate::snapshot::write_bootstrap;
    let mut replay = input();
    let foundation_module = module(1, "Foundation", &[]);
    let mut producer = input();
    let f = foundation(&mut producer, &foundation_module);
    import(&mut replay, &foundation_module, &f);
    let sections = [(foundation_module.index, f.hash)];
    let file = BootstrapImageFile::new();
    let checkpoint = replay.checkpoint().unwrap();
    assert!(write_bootstrap(&replay, &file.0, &sections, TOOLCHAIN).is_err());
    replay.enter_module(9, "Open", &[1]).unwrap();
    assert!(write_bootstrap(&replay, &file.0, &sections, TOOLCHAIN).is_err());
    replay.rollback(checkpoint).unwrap();
    write_bootstrap(&replay, &file.0, &sections, TOOLCHAIN).unwrap();
}

/// Module `module`, over `Foundation`, with a theorem of display name `eagerReduce` (a builtin's): under its own name
/// when nothing it sees declares the name, else under a fresh copy.
fn eager_reduce(input: &mut Input, module: &Module<'_>) -> Section {
    let checkpoint = begin(input, module);
    let claim = input.env.name("Claim");
    let claim = input.visible_constant(claim);
    let ty = input.t.constant(claim, &[]);
    let proof = input.env.name("Claim.proof");
    let proof = input.visible_constant(proof);
    let value = input.t.constant(proof, &[]);
    let display = input.env.name(crate::nbe::EAGER_REDUCE_NAME);
    let name = input.declaration_name(display);
    input.declare(Declaration::Theorem { signature: Signature { name, params: vec![], ty }, value }).unwrap();
    input.commit_module_artifact(checkpoint, module, Provenance::Source).unwrap()
}

/// The builtin `eagerReduce` a check in `module` (over its imports, installed) sees, by its spelling, once the module
/// declares `eagerReduce` itself and then an axiom; and the module's commit, which a section relocating a builtin
/// refuses.
fn builtin_seen(input: &mut Input, module: &Module<'_>) -> (Option<String>, std::result::Result<Section, String>) {
    let checkpoint = input.begin_module_artifact(module).unwrap();
    let claim = input.env.name("Claim");
    let claim = input.visible_constant(claim);
    let ty = input.t.constant(claim, &[]);
    let proof = input.env.name("Claim.proof");
    let proof = input.visible_constant(proof);
    let value = input.t.constant(proof, &[]);
    let display = input.env.name(crate::nbe::EAGER_REDUCE_NAME);
    let copy = input.declaration_name(display);
    assert_ne!(copy, display, "a module not importing the builtin's owner mints a copy of its name");
    input.declare(Declaration::Theorem { signature: Signature { name: copy, params: vec![], ty }, value }).unwrap();
    let user = axiom(input, "user", ty);
    let job = input.jobs.iter().find(|job| job.decl.name == user).unwrap();
    let seen = job.context.get(crate::nbe::EAGER_REDUCE_NAME).map(|n| input.env.names()[n as usize].to_string());
    (seen, input.commit_module_artifact(checkpoint, module, Provenance::Source).map_err(|e| e.to_string()))
}

/// `Owner` declares the builtin's name; `Minter`, checked over `Foundation` alone, mints a copy of it and routes its
/// spelling to the copy, so it has no builtin `eagerReduce`. Over a replay restaged after each import, it routes alike
/// and its commit has the same outcome as over the replay alone.
#[test]
fn a_restaged_replay_keeps_a_route_to_a_minted_copy() {
    use crate::snapshot::{load_bootstrap_mapped, write_bootstrap};
    let mut producer = input();
    let foundation_module = module(1, "Foundation", &[]);
    let f = foundation(&mut producer, &foundation_module);
    let over_f = [Import { module: 1, hash: f.hash }];
    let owner = module(2, "Owner", &over_f);
    let o = eager_reduce(&mut producer, &owner);
    let minter = module(3, "Minter", &over_f);
    let modules = [(&foundation_module, &f), (&owner, &o)];

    let mut replay = input();
    for (module, section) in modules {
        import(&mut replay, module, section);
    }
    replay.name_native_module(minter.index, minter.name).unwrap();
    let (seen, replayed) = builtin_seen(&mut replay, &minter);
    assert_eq!(seen, None, "the minter's spelling routes to its copy");

    let named = [&foundation_module, &owner, &minter];
    let mut restaged = input();
    for module in named {
        restaged.name_native_module(module.index, module.name).unwrap();
    }
    let files = [BootstrapImageFile::new(), BootstrapImageFile::new()];
    let mut sections = Vec::new();
    for (i, (module, section)) in modules.into_iter().enumerate() {
        assert_eq!(restaged.import_module_artifact(module, &section.bytes, section.hash).unwrap(), Provenance::Source);
        sections.push((module.index, section.hash));
        write_bootstrap(&restaged, &files[i].0, &sections, TOOLCHAIN).unwrap();
        restaged = load_bootstrap_mapped(files[i].backing(|_| {}), &sections, TOOLCHAIN, NonZeroUsize::MIN).unwrap();
        for later in &named[i + 1..] {
            restaged.name_native_module(later.index, later.name).unwrap();
        }
    }
    let (restaged_seen, restaged_commit) = builtin_seen(&mut restaged, &minter);
    assert_eq!(restaged_seen, seen);
    assert!(replayed.as_ref().is_err_and(|e| e.contains("relocate a reserved or builtin declaration")), "{:?}", replayed.as_ref().err());
    assert_eq!(restaged_commit.map(|s| (s.bytes, s.hash)), replayed.map(|s| (s.bytes, s.hash)));
}

/// A writer may name modules it has not installed (`bootstrap_layout_writable`); its image records the installed ones,
/// and a reader takes exactly those (`bootstrap_layout_matches`). It refuses an expectation naming a module the image
/// lacks or leaving out one it has, and a registry whose module holds fewer declaration rows than the image owns to it.
#[test]
fn a_reader_takes_exactly_the_modules_and_rows_an_image_records() {
    use crate::flat::{BOOTSTRAP, DECL_INDEX, DECLS, Data, Image};
    use crate::snapshot::{load_bootstrap_mapped, write_bootstrap};
    let mut producer = input();
    let foundation_module = module(1, "Foundation", &[]);
    let f = foundation(&mut producer, &foundation_module);
    let over_f = [Import { module: 1, hash: f.hash }; 2];
    let dependent_module = module(2, "Dependent", &over_f);
    let d = dependent(&mut producer, &dependent_module);
    let later = module(3, "Later", &[]);
    let mut writer = input();
    for module in [&foundation_module, &dependent_module, &later] {
        writer.name_native_module(module.index, module.name).unwrap();
    }
    for (module, section) in [(&foundation_module, &f), (&dependent_module, &d)] {
        writer.import_module_artifact(module, &section.bytes, section.hash).unwrap();
    }
    let sections = [(1, f.hash), (2, d.hash)];
    let file = BootstrapImageFile::new();
    write_bootstrap(&writer, &file.0, &sections, TOOLCHAIN).unwrap();
    let load = |backing, sections: &[(u32, Digest)]| load_bootstrap_mapped(backing, sections, TOOLCHAIN, NonZeroUsize::MIN);
    assert!(load(file.backing(|_| {}), &sections).is_ok());
    assert!(load(file.backing(|_| {}), &[(1, f.hash), (2, d.hash), (3, d.hash)]).is_err(), "a module the image lacks");
    assert!(load(file.backing(|_| {}), &sections[..1]).is_err(), "a module the image has, left out");
    // `Dependent`'s declaration rows (`Alias`, `AliasProof`, 44 bytes each) end the registry, after their count.
    let image = Image::load(file.backing(|_| {}), (0, 0)).unwrap();
    let Data::Loaded(_, registry) = &image.sections[BOOTSTRAP - 1] else { panic!("a loaded registry") };
    let count = registry.end - 2 * 44 - 4;
    let short = file.backing(|bytes| bytes[count..count + 4].copy_from_slice(&1u32.to_le_bytes()));
    assert!(load(short, &sections).is_err(), "a registry holding fewer rows than the image owns to the module");

    let previous_magic = b"leap-stock-bootstrap";
    let previous = file.backing(|bytes| {
        bytes[registry.start..registry.start + previous_magic.len()].copy_from_slice(previous_magic);
    });
    let error = load(previous, &sections).err().expect("a previous registry format");
    assert_eq!(error.to_string(), "kernel bootstrap image format or toolchain mismatch");

    let Data::Loaded(_, index) = &image.sections[DECL_INDEX - 1] else { panic!("a loaded declaration index") };
    let slots = image.u32s(DECL_INDEX);
    let unowned = slots.iter().position(|&slot| slot == 0).unwrap();
    let owned = slots.iter().copied().find(|&slot| slot != 0).unwrap();
    let offset = index.start + 4 * unowned;
    for slot in [owned, u32::MAX] {
        let extra = file.backing(|bytes| bytes[offset..offset + 4].copy_from_slice(&slot.to_le_bytes()));
        let error = load(extra, &sections).err().expect("an index slot without a declaration");
        assert_eq!(error.to_string(), "kernel bootstrap image declaration index mismatch");
    }

    let Data::Loaded(_, decls) = &image.sections[DECLS - 1] else { panic!("loaded declarations") };
    let declaration_words = image.u32s(DECLS);
    let names = [declaration_words[0] as usize, declaration_words[8] as usize];
    let after_identities = registry.start + previous_magic.len() + 32 + 4 + sections.len() * (4 + 32 + 1);
    let owner_start = after_identities.next_multiple_of(4) + 4;
    let unsorted = file.backing(|bytes| {
        for (start, width) in [(decls.start, 32), (owner_start, 8)] {
            let (first, second) = bytes[start..start + 2 * width].split_at_mut(width);
            first.swap_with_slice(second);
        }
        for (name, slot) in names.into_iter().zip([2u32, 1]) {
            let offset = index.start + 4 * name;
            bytes[offset..offset + 4].copy_from_slice(&slot.to_le_bytes());
        }
    });
    let error = load(unsorted, &sections).err().expect("declarations out of name order");
    assert_eq!(error.to_string(), "kernel bootstrap image declaration index mismatch");
}

/// A bootstrap image of `Foundation` and `Dependent` replayed, with its kernel ABI fingerprint zeroed (the header's word
/// after the hash name): the format a restage writes, which an encoder change keeps or changes on purpose.
#[test]
fn a_bootstrap_image_has_its_golden_digest() {
    use crate::snapshot::write_bootstrap;
    let mut producer = input();
    let foundation_module = module(1, "Foundation", &[]);
    let f = foundation(&mut producer, &foundation_module);
    let over_f = [Import { module: 1, hash: f.hash }; 2];
    let dependent_module = module(2, "Dependent", &over_f);
    let d = dependent(&mut producer, &dependent_module);
    let mut replay = input();
    for (module, section) in [(&foundation_module, &f), (&dependent_module, &d)] {
        import(&mut replay, module, section);
    }
    let file = BootstrapImageFile::new();
    write_bootstrap(&replay, &file.0, &[(1, f.hash), (2, d.hash)], TOOLCHAIN).unwrap();
    let mut bytes = std::fs::read(&file.0).unwrap();
    bytes[40..48].fill(0);
    assert_eq!(blake3::hash(&bytes).to_hex().as_str(), "52762117209a9bacc261b099d2d42cad8b749512f259a5e7a1bf6d2378b02884");
}

/// The writer's layout check refuses an input with a module view entered, whatever else holds.
#[test]
fn an_entered_module_view_refuses_the_writers_layout() {
    let mut producer = input();
    let foundation_module = module(1, "Foundation", &[]);
    let f = foundation(&mut producer, &foundation_module);
    let mut replay = input();
    import(&mut replay, &foundation_module, &f);
    let sections = [(1, f.hash)];
    let checkpoint = replay.checkpoint().unwrap();
    assert!(replay.bootstrap_layout_writable(&sections), "an open checkpoint alone leaves the layout as it is");
    replay.enter_module(9, "Open", &[1]).unwrap();
    assert!(!replay.bootstrap_layout_writable(&sections));
    replay.rollback(checkpoint).unwrap();
}

/// An import root's input declaring `text` as an axiom of type `ty`: under the name `Input::declaration_name` gives.
fn root_axiom(input: &mut Input, text: &str, ty: Expr) -> (Name, Name, Result<()>) {
    let display = input.env.name(text);
    let name = input.declaration_name(display);
    let declared = input.declare(Declaration::Axiom { signature: Signature { name, params: vec![], ty }, unsafe_: false });
    (display, name, declared)
}

/// An import root's input of no imports (Duper's `mkEmptyEnvironment`): the axioms a running program declares as
/// `Nat`, `Nat.zero`, `Nat.succ`, `propext` and `Nat.add` take copies of their own, which nothing validates as builtins
/// and no spelling resolves to, and a numeral finds no `Nat` to be typed at. A file's input declares `Nat` at its exact
/// key, where it must be the builtin.
#[test]
fn an_import_roots_input_declares_protected_spellings_under_copies() {
    let mut root = Input::new_root(NonZeroUsize::MIN);
    let cp = root.checkpoint().unwrap();
    root.enter_root_view(0, "_leap_import_root_1", &[], &[], true, &[]).unwrap();
    let one = root.t.succ(0);
    let sort = root.t.node(Node::Sort(one));
    let prop = root.t.node(Node::Sort(0));
    let (nat, nat_key, declared) = root_axiom(&mut root, "Nat", sort);
    declared.unwrap();
    assert_ne!(nat_key, nat);
    assert_eq!(root.visible_constant(nat), nat_key);
    let nat_ty = root.t.constant(nat_key, &[]);
    let succ_ty = root.t.node(Node::Pi(nat_ty, nat_ty));
    let add_ty = root.t.node(Node::Pi(nat_ty, succ_ty));
    for (text, ty) in [("Nat.zero", nat_ty), ("Nat.succ", succ_ty), ("propext", prop), ("Nat.add", add_ty)] {
        let (display, key, declared) = root_axiom(&mut root, text, ty);
        declared.unwrap_or_else(|e| panic!("{text}: {e}"));
        assert_ne!(key, display, "{text}");
        assert_eq!(root.visible_constant(display), key, "{text}");
        assert_eq!(root.spelling(text), None, "{text}");
    }
    root.flush().unwrap();
    let two = root.env.name("two");
    let two = root.declaration_name(two);
    let value = root.t.node(Node::Nat(std::sync::Arc::new(2u32.into())));
    let numeral = root
        .declare(Declaration::Definition {
            signature: Signature { name: two, params: vec![], ty: nat_ty },
            value,
            hints: Hints::Regular(1),
            safety: Safety::Safe,
        })
        .and_then(|()| root.flush());
    let error = numeral.unwrap_err().to_string();
    assert!(error.contains("unknown constant"), "{error}");
    root.rollback(cp).unwrap();

    let mut file = input();
    let cp = file.checkpoint().unwrap();
    file.enter_module(0, "File", &[]).unwrap();
    let one = file.t.succ(0);
    let sort = file.t.node(Node::Sort(one));
    let (nat, nat_key, declared) = root_axiom(&mut file, "Nat", sort);
    assert_eq!(nat_key, nat);
    let error = declared.and_then(|()| file.flush()).unwrap_err().to_string();
    assert!(error.contains("reserved"), "{error}");
    file.rollback(cp).unwrap();
}

/// An import root's input declares only in its view, and refuses a fresh declaration at a protected spelling's exact
/// key that bypasses `declaration_name`.
#[test]
fn an_import_roots_input_declares_only_in_its_view_and_never_at_a_protected_key() {
    let mut root = Input::new_root(NonZeroUsize::MIN);
    let prop = root.t.node(Node::Sort(0));
    let p = root.env.name("P");
    let outside = root.declare(Declaration::Axiom { signature: Signature { name: p, params: vec![], ty: prop }, unsafe_: false });
    assert!(outside.unwrap_err().to_string().contains("only in its root's view"));
    assert!(root.enter_module(0, "_leap_import_root_1", &[]).unwrap_err().to_string().contains("enter_root_view"));
    let cp = root.checkpoint().unwrap();
    root.enter_root_view(0, "_leap_import_root_1", &[], &[], true, &[]).unwrap();
    let add = root.env.name("Nat.add");
    let exact = root.declare(Declaration::Axiom { signature: Signature { name: add, params: vec![], ty: prop }, unsafe_: false });
    let error = exact.unwrap_err().to_string();
    assert!(error.contains("does not declare 'Nat.add' at its exact name"), "{error}");
    root.rollback(cp).unwrap();
    let mut file = input();
    assert!(file.enter_root_view(0, "Root", &[], &[], true, &[]).unwrap_err().to_string().contains("only an import root's input"));
}

const ROOT_EXTRA: &str = r#"{"meta":{"format":{"version":"3.1.0"}}}
{"in":1,"str":{"pre":0,"str":"And"}}
{"in":2,"str":{"pre":0,"str":"Nat"}}
{"in":3,"str":{"pre":2,"str":"add"}}
{"ie":0,"sort":0}
{"axiom":{"name":1,"levelParams":[],"type":0,"isUnsafe":false}}
{"axiom":{"name":3,"levelParams":[],"type":0,"isUnsafe":false}}
"#;

/// An import root's input replays the sections of the build's modules among its imports with their names: the fixed
/// names of the prelude and the spellings `And` and `Nat.add` keep their exact keys, and the root's view sees them.
/// Redeclaring an imported visible protected name is the existing rule: identical is nothing, different is refused.
#[test]
fn an_import_roots_input_replays_sections_at_their_names() {
    let prelude_module = module(1, "Prelude", &[]);
    let extra_module = module(2, "Extra", &[]);
    let mut producer = input();
    producer.name_native_module(prelude_module.index, prelude_module.name).unwrap();
    let prelude = commit_stock_fixture(&mut producer, &prelude_module, crate::fixtures::text!("tests/reserved/prelude").as_bytes()).unwrap();
    producer.name_native_module(extra_module.index, extra_module.name).unwrap();
    let extra = commit_stock_fixture(&mut producer, &extra_module, ROOT_EXTRA.as_bytes()).unwrap();
    let mut root = Input::new_root(NonZeroUsize::MIN);
    for (module, section) in [(&prelude_module, &prelude), (&extra_module, &extra)] {
        root.name_native_module(module.index, module.name).unwrap();
        assert_eq!(root.import_module_artifact(module, &section.bytes, section.hash).unwrap(), Provenance::StockBootstrap);
    }
    let cp = root.checkpoint().unwrap();
    root.enter_root_view(10, "_leap_import_root_1", &[1, 2], &[], true, &[]).unwrap();
    for text in ["Nat", "Nat.zero", "Bool.true", "Eq", "Quot", "propext", "And", "Nat.add"] {
        let n = root.env.name_map()[text];
        assert_eq!(root.visible_constant(n), n, "{text}");
        assert!(root.declared(n), "{text}");
        assert_eq!(root.declaration_name(n), n, "{text}");
    }
    let prop = root.t.node(Node::Sort(0));
    let (_, add, again) = root_axiom(&mut root, "Nat.add", prop);
    again.unwrap();
    assert_eq!(add, root.env.name_map()["Nat.add"]);
    let one = root.t.succ(0);
    let sort = root.t.node(Node::Sort(one));
    let (_, nat, conflicting) = root_axiom(&mut root, "Nat", sort);
    assert_eq!(nat, root.env.name_map()["Nat"]);
    let error = conflicting.and_then(|()| root.flush()).unwrap_err().to_string();
    assert!(error.contains("already declared") || error.contains("duplicate"), "{error}");
    root.rollback(cp).unwrap();
}

/// An import root's input refuses every publication: the bootstrap snapshot writer and a module section.
#[test]
fn an_import_roots_input_publishes_nothing() {
    use crate::snapshot::{load_bootstrap_mapped_root, write_bootstrap};
    let file = BootstrapImageFile::new();
    write_bootstrap(&input(), &file.0, &[], TOOLCHAIN).unwrap();
    for mut root in [Input::new_root(NonZeroUsize::MIN), load_bootstrap_mapped_root(file.backing(|_| {}), &[], TOOLCHAIN, NonZeroUsize::MIN).unwrap()] {
        let refused = "an import root's kernel input publishes nothing";
        let other = BootstrapImageFile::new();
        assert!(write_bootstrap(&root, &other.0, &[], TOOLCHAIN).unwrap_err().to_string().contains(refused));
        let error = root.begin_module_artifact(&module(0, "Root", &[])).err().expect("a root input begins no section").to_string();
        assert!(error.contains(refused), "{error}");
    }
}

/// An import root has one view for its life: the closing commit of its entering checkpoint is refused, the view stays,
/// and a second entry is refused.
#[test]
fn an_import_roots_view_is_never_committed() {
    let mut root = Input::new_root(NonZeroUsize::MIN);
    let cp = root.checkpoint().unwrap();
    root.enter_root_view(0, "_leap_import_root_1", &[], &[], true, &[]).unwrap();
    let error = root.commit_checkpoint(&cp).unwrap_err().to_string();
    assert!(error.contains("never committed"), "{error}");
    assert!(root.in_module());
    assert!(root.enter_root_view(1, "_leap_import_root_2", &[], &[], true, &[]).is_err());
    root.rollback(cp).unwrap();
}

/// A root's view is no native module's: `enter_root_view` refuses a registered native module index.
#[test]
fn an_import_roots_view_is_no_native_module() {
    let mut root = Input::new_root(NonZeroUsize::MIN);
    root.name_native_module(7, "Native").unwrap();
    let cp = root.checkpoint().unwrap();
    let error = root.enter_root_view(7, "Native", &[], &[], true, &[]).unwrap_err().to_string();
    assert!(error.contains("no native module's"), "{error}");
    root.rollback(cp).unwrap();
}

/// `commit_module_artifact` refuses a root, given a module checkpoint a root's `begin_module_artifact` would never give.
#[test]
fn an_import_roots_input_commits_no_section() {
    let mut root = Input::new_root(NonZeroUsize::MIN);
    let publication = root.checkpoint().unwrap();
    let inner = root.checkpoint().unwrap();
    let checkpoint = ModuleCheckpoint { module: inner, publication, toolchain: TOOLCHAIN };
    let error = root.commit_module_artifact(checkpoint, &module(0, "Root", &[]), Provenance::Source).err().expect("no section").to_string();
    assert!(error.contains("publishes nothing"), "{error}");
}

/// The export reader refuses a root: it would install outside its view and its naming.
#[test]
fn an_import_roots_input_reads_no_export() {
    let error = Input::new_root(NonZeroUsize::MIN)
        .read(BOOTSTRAP_FOUNDATION.as_bytes(), None)
        .unwrap_err();
    assert!(error.to_string().contains("reads no export"), "{error}");
}

/// A root's own `inductive Nat`, and a block of protected members (`Bool`, `Bool.false`, `Bool.true`), take copies, the
/// generated recursors too, and no spelling resolves to them.
#[test]
fn an_import_roots_inductive_blocks_are_copies() {
    let mut root = Input::new_root(NonZeroUsize::MIN);
    let cp = root.checkpoint().unwrap();
    root.enter_root_view(0, "_leap_import_root_1", &[], &[], true, &[]).unwrap();
    let one = root.t.succ(0);
    let sort = root.t.node(Node::Sort(one));
    let nat = root.env.name("Nat");
    let nat_key = root.declaration_name(nat);
    let former = root.t.constant(nat_key, &[]);
    let succ_ty = root.t.node(Node::Pi(former, former));
    let constructors = [("zero", former, 0), ("succ", succ_ty, 1)].map(|(c, ty, fields)| {
        let display = root.env.str_name(nat, c);
        let name = root.declaration_name(display);
        Constructor { signature: Signature { name, params: vec![], ty }, fields, unsafe_: false }
    });
    root.declare(Declaration::Inductive(InductiveBlock {
        params: 0,
        types: vec![Inductive { signature: Signature { name: nat_key, params: vec![], ty: sort }, indices: 0, constructors: constructors.into(), unsafe_: false }],
    }))
    .unwrap();
    root.flush().unwrap();
    assert_ne!(nat_key, nat);
    let rec = root.env.str_name(nat_key, "rec");
    assert!(root.env.get(rec).is_ok(), "the copy's recursor is installed");
    for text in ["Nat", "Nat.zero", "Nat.succ", "Nat.rec"] {
        assert_eq!(root.spelling(text), None, "{text}");
    }
    let b = root.env.name("Bool");
    let b_key = root.declaration_name(b);
    let former = root.t.constant(b_key, &[]);
    let constructors = ["false", "true"].map(|c| {
        let display = root.env.str_name(b, c);
        let name = root.declaration_name(display);
        assert_ne!(name, display, "Bool.{c}");
        Constructor { signature: Signature { name, params: vec![], ty: former }, fields: 0, unsafe_: false }
    });
    root.declare(Declaration::Inductive(InductiveBlock {
        params: 0,
        types: vec![Inductive { signature: Signature { name: b_key, params: vec![], ty: sort }, indices: 0, constructors: constructors.into(), unsafe_: false }],
    }))
    .unwrap();
    root.flush().unwrap();
    for text in ["Bool", "Bool.false", "Bool.true"] {
        assert_eq!(root.spelling(text), None, "{text}");
    }
    // A block naming a protected member at its exact key is refused whole.
    let exact = root.env.name("Bool.true");
    let p = root.env.name("P");
    let p = root.declaration_name(p);
    let prop = root.t.node(Node::Sort(0));
    let p_ty = root.t.constant(p, &[]);
    let block = root.declare(Declaration::Inductive(InductiveBlock {
        params: 0,
        types: vec![Inductive {
            signature: Signature { name: p, params: vec![], ty: prop }, indices: 0, unsafe_: false,
            constructors: vec![Constructor { signature: Signature { name: exact, params: vec![], ty: p_ty }, fields: 0, unsafe_: false }],
        }],
    }));
    let error = block.unwrap_err().to_string();
    assert!(error.contains("does not declare 'Bool.true' at its exact name"), "{error}");
    root.rollback(cp).unwrap();
}

/// A rollback inside a root's view forgets a copy minted and installed after its checkpoint; the name is minted again.
#[test]
fn a_rollback_inside_a_roots_view_forgets_its_copies() {
    let mut root = Input::new_root(NonZeroUsize::MIN);
    let cp = root.checkpoint().unwrap();
    root.enter_root_view(0, "_leap_import_root_1", &[], &[], true, &[]).unwrap();
    let one = root.t.succ(0);
    let sort = root.t.node(Node::Sort(one));
    let inner = root.checkpoint().unwrap();
    let (nat, first, declared) = root_axiom(&mut root, "Nat", sort);
    declared.unwrap();
    root.flush().unwrap();
    root.rollback(inner).unwrap();
    assert!(root.env.get(first).is_err());
    assert_eq!(root.visible_constant(nat), nat);
    let (_, again, declared) = root_axiom(&mut root, "Nat", sort);
    declared.unwrap();
    root.flush().unwrap();
    assert_ne!(again, nat);
    assert_eq!(root.visible_constant(nat), again);
    root.rollback(cp).unwrap();
}

/// A root over an image with the prelude: importing nothing, the image's `Nat` is a hidden original, so the root's `Nat`
/// is a copy and a numeral is refused; importing the prelude, the root sees the builtin `Nat` at its exact key, cannot
/// declare another, has numerals, and its queries see its declarations.
#[test]
fn an_import_roots_input_over_an_image_sees_its_imports_builtins() {
    use crate::snapshot::{load_bootstrap_mapped_root, write_bootstrap};
    let prelude_module = module(1, "Prelude", &[]);
    let mut producer = input();
    producer.name_native_module(prelude_module.index, prelude_module.name).unwrap();
    let prelude = commit_stock_fixture(&mut producer, &prelude_module, crate::fixtures::text!("tests/reserved/prelude").as_bytes()).unwrap();
    let mut replay = input();
    replay.name_native_module(prelude_module.index, prelude_module.name).unwrap();
    replay.import_module_artifact(&prelude_module, &prelude.bytes, prelude.hash).unwrap();
    let file = BootstrapImageFile::new();
    let sections = [(prelude_module.index, prelude.hash)];
    write_bootstrap(&replay, &file.0, &sections, TOOLCHAIN).unwrap();
    let numeral = |root: &mut Input, nat_ty: Expr| -> Result<()> {
        let two = root.env.name("two");
        let two = root.declaration_name(two);
        let value = root.t.node(Node::Nat(std::sync::Arc::new(2u32.into())));
        root.declare(Declaration::Definition {
            signature: Signature { name: two, params: vec![], ty: nat_ty },
            value,
            hints: Hints::Regular(1),
            safety: Safety::Safe,
        })
        .and_then(|()| root.flush())
    };

    let mut hidden = load_bootstrap_mapped_root(file.backing(|_| {}), &sections, TOOLCHAIN, NonZeroUsize::MIN).unwrap();
    let cp = hidden.checkpoint().unwrap();
    hidden.enter_root_view(10, "_leap_import_root_1", &[], &[], true, &[]).unwrap();
    let original = hidden.env.name_map()["Nat"];
    let one = hidden.t.succ(0);
    let sort = hidden.t.node(Node::Sort(one));
    let (nat, copy, declared) = root_axiom(&mut hidden, "Nat", sort);
    declared.unwrap();
    assert_eq!(nat, original);
    assert_ne!(copy, original);
    let nat_ty = hidden.t.constant(copy, &[]);
    let error = numeral(&mut hidden, nat_ty).unwrap_err().to_string();
    assert!(error.contains("unknown constant"), "{error}");
    hidden.rollback(cp).unwrap();

    let mut seeing = load_bootstrap_mapped_root(file.backing(|_| {}), &sections, TOOLCHAIN, NonZeroUsize::MIN).unwrap();
    let cp = seeing.checkpoint().unwrap();
    seeing.enter_root_view(10, "_leap_import_root_1", &[prelude_module.index], &[], true, &[]).unwrap();
    let nat = seeing.env.name_map()["Nat"];
    assert_eq!(seeing.visible_constant(nat), nat);
    assert_eq!(seeing.spelling("Nat"), Some(nat));
    let one = seeing.t.succ(0);
    let sort = seeing.t.node(Node::Sort(one));
    let inner = seeing.checkpoint().unwrap();
    let (_, key, declared) = root_axiom(&mut seeing, "Nat", sort);
    assert_eq!(key, nat);
    assert!(declared.and_then(|()| seeing.flush()).is_err());
    seeing.rollback(inner).unwrap();
    let nat_ty = seeing.t.constant(nat, &[]);
    numeral(&mut seeing, nat_ty).unwrap();
    let two = seeing.env.name_map()["two"];
    let two = seeing.t.constant(two, &[]);
    let ty = seeing.infer_under(vec![], two, 0).unwrap();
    assert_eq!(ty, nat_ty);
    seeing.rollback(cp).unwrap();
}

/// Terms of the quotient tests: `Π dom, body`, bound variable `k`, an application, a constant.
fn pi(input: &mut Input, dom: Expr, body: Expr) -> Expr { input.t.node(Node::Pi(dom, body)) }
fn var(input: &mut Input, k: u32) -> Expr { input.t.node(Node::Bound(k)) }
fn apps(input: &mut Input, f: Expr, args: &[Expr]) -> Expr {
    args.iter().fold(f, |f, &a| input.t.node(Node::App(f, a)))
}

/// The ways an `Eq` can differ from the primitive one.
#[derive(Clone, Copy, Debug, PartialEq)]
enum EqShape { Primitive, OneParameter, TwoUniverses, ExtraConstructor, WrongRefl, Unsafe, WrongSort }

/// Declare an inductive `text` of shape `shape` in the current view (a root's copy when `text` is protected): its key.
fn declare_eq(input: &mut Input, text: &str, shape: EqShape) -> Name {
    let eq = input.env.name(text);
    let eq_key = input.declaration_name(eq);
    let u = input.env.name("u");
    let w = input.env.name("w");
    let params = if shape == EqShape::TwoUniverses { vec![u, w] } else { vec![u] };
    let level = input.t.level(crate::term::Univ::Param(u));
    let levels: Vec<_> = params.iter().map(|&p| input.t.level(crate::term::Univ::Param(p))).collect();
    let sort_u = input.t.node(Node::Sort(level));
    let prop = input.t.node(Node::Sort(0));
    let one = input.t.succ(0);
    let sort = if shape == EqShape::WrongSort { input.t.node(Node::Sort(one)) } else { prop };
    let (b0, b1, b2) = (var(input, 0), var(input, 1), var(input, 2));
    let eq_c = input.t.constant(eq_key, &levels);
    let (eq_ty, nparams, refl_ty) = if shape == EqShape::OneParameter {
        // `∀ α, α → Prop`, `refl : ∀ α (a : α), Eq α a`.
        let ty = { let x = pi(input, b0, prop); pi(input, sort_u, x) };
        let refl = { let r = apps(input, eq_c, &[b1, b0]); let x = pi(input, b0, r); pi(input, sort_u, x) };
        (ty, 1, refl)
    } else {
        let ty = { let y = pi(input, b1, sort); let x = pi(input, b0, y); pi(input, sort_u, x) };
        let refl = if shape == EqShape::WrongRefl {
            // `refl : ∀ α (a b : α), Eq α a a`: a field more.
            let r = apps(input, eq_c, &[b2, b1, b1]);
            let y = pi(input, b1, r);
            let x = pi(input, b0, y);
            pi(input, sort_u, x)
        } else {
            let r = apps(input, eq_c, &[b1, b0, b0]);
            let x = pi(input, b0, r);
            pi(input, sort_u, x)
        };
        (ty, 2, refl)
    };
    let fields = if matches!(shape, EqShape::WrongRefl | EqShape::OneParameter) { 1 } else { 0 };
    let mut ctors = vec![("refl", refl_ty, fields)];
    if shape == EqShape::ExtraConstructor {
        ctors.push(("refl'", refl_ty, 0));
    }
    let unsafe_ = shape == EqShape::Unsafe;
    let constructors = ctors.into_iter().map(|(c, ty, fields)| {
        let display = input.env.str_name(eq, c);
        let name = input.declaration_name(display);
        Constructor { signature: Signature { name, params: params.clone(), ty }, fields, unsafe_ }
    }).collect();
    input.declare(Declaration::Inductive(InductiveBlock {
        params: nparams,
        types: vec![Inductive { signature: Signature { name: eq_key, params, ty: eq_ty }, indices: 1, constructors, unsafe_ }],
    }))
    .and_then(|()| input.flush())
    .unwrap_or_else(|e| panic!("{text} of shape {shape:?}: {e}"));
    eq_key
}

/// `∀ {α : Sort u} (r : α → α → Prop)` around `body`, which sees α at #1 and r at #0.
fn alpha_r(root: &mut Input, su: Expr, body: Expr) -> Expr {
    let prop = root.t.node(Node::Sort(0));
    let (b0, b1) = (var(root, 0), var(root, 1));
    let to_prop = pi(root, b1, prop);
    let relation = pi(root, b0, to_prop);
    let r = pi(root, relation, body);
    pi(root, su, r)
}

/// Declare the quotient primitive of kind `kind` in the current view with its primitive signature over `quot`, `mk` and
/// `eq` (the type former and constructor, which `Quot` and `Quot.mk` themselves do not use): its key.
fn primitive(input: &mut Input, kind: crate::declaration::QuotientKind, quot: Name, mk: Name, eq: Name) -> Result<Name> {
    use crate::declaration::QuotientKind;
    let text = match kind {
        QuotientKind::Type => "Quot",
        QuotientKind::Constructor => "Quot.mk",
        QuotientKind::Lift => "Quot.lift",
        QuotientKind::Induction => "Quot.ind",
    };
    let display = input.env.name(text);
    let name = input.declaration_name(display);
    let quot = if matches!(kind, QuotientKind::Type) { name } else { quot };
    let (u, v) = (input.env.name("u"), input.env.name("v"));
    let (lu, lv) = (input.t.level(crate::term::Univ::Param(u)), input.t.level(crate::term::Univ::Param(v)));
    let (su, sv) = (input.t.node(Node::Sort(lu)), input.t.node(Node::Sort(lv)));
    let params = if matches!(kind, QuotientKind::Lift) { vec![u, v] } else { vec![u] };
    let prop = input.t.node(Node::Sort(0));
    let (b0, b1, b2, b3, b4) = (var(input, 0), var(input, 1), var(input, 2), var(input, 3), var(input, 4));
    let q = input.t.constant(quot, &[lu]);
    let ty = match kind {
        QuotientKind::Type => alpha_r(input, su, su),
        QuotientKind::Constructor => {
            // `(a : α) → Quot α r`: under a, α #2, r #1.
            let q = apps(input, q, &[b2, b1]);
            let a = pi(input, b1, q);
            alpha_r(input, su, a)
        }
        QuotientKind::Lift => {
            // Depth 2 (α #1, r #0): `{β : Sort v}`; depth 3 (α #2, r #1, β #0): `(f : α → β)`; depth 4 (α #3, r #2,
            // β #1, f #0): `(h : ∀ a b, r a b → Eq β (f a) (f b))`; depth 5: `(q : Quot α r)`; depth 6: `β` = #3.
            let f_ty = pi(input, b2, b1);
            let eq_c = input.t.constant(eq, &[lv]);
            let (fa, fb) = (apps(input, b3, &[b2]), apps(input, b3, &[b1]));
            let eq_fa_fb = apps(input, eq_c, &[b4, fa, fb]);
            let rab = apps(input, b4, &[b1, b0]);
            let h_ab = pi(input, rab, eq_fa_fb);
            let h_b = pi(input, b4, h_ab);
            let h_ty = pi(input, b3, h_b);
            let q_ty = apps(input, q, &[b4, b3]);
            let body = pi(input, q_ty, b3);
            let body = pi(input, h_ty, body);
            let body = pi(input, f_ty, body);
            let body = pi(input, sv, body);
            alpha_r(input, su, body)
        }
        QuotientKind::Induction => {
            // Depth 2 (α #1, r #0): `{β : Quot α r → Prop}`; depth 3 (α #2, r #1, β #0): `(mk : ∀ a, β (Quot.mk α r
            // a))`, under a α #3, r #2, β #1, a #0; depth 4: `(q : Quot α r)`; depth 5: `β q` = `#2 #0`.
            let q_ab = apps(input, q, &[b1, b0]);
            let beta_ty = pi(input, q_ab, prop);
            let mk_c = input.t.constant(mk, &[lu]);
            let mk_a = apps(input, mk_c, &[b3, b2, b0]);
            let beta_mk = apps(input, b1, &[mk_a]);
            let mk_ty = pi(input, b2, beta_mk);
            let q_ty = apps(input, q, &[b3, b2]);
            let beta_q = apps(input, b2, &[b0]);
            let body = pi(input, q_ty, beta_q);
            let body = pi(input, mk_ty, body);
            let body = pi(input, beta_ty, body);
            alpha_r(input, su, body)
        }
    };
    input.declare(Declaration::Quotient { signature: Signature { name, params, ty }, kind }).and_then(|()| input.flush())?;
    Ok(name)
}

/// All four primitives in the current view, over `eq`: their keys.
fn root_quotients(input: &mut Input, eq: Name) -> Result<[Name; 4]> {
    use crate::declaration::QuotientKind;
    let quot = primitive(input, QuotientKind::Type, 0, 0, eq)?;
    let mk = primitive(input, QuotientKind::Constructor, quot, 0, eq)?;
    let lift = primitive(input, QuotientKind::Lift, quot, mk, eq)?;
    let ind = primitive(input, QuotientKind::Induction, quot, mk, eq)?;
    Ok([quot, mk, lift, ind])
}

/// A root of no imports, in its view: with its checkpoint.
fn empty_root() -> (Input, crate::parse::Checkpoint) {
    let mut root = Input::new_root(NonZeroUsize::MIN);
    let cp = root.checkpoint().unwrap();
    root.enter_root_view(0, "_leap_import_root_1", &[], &[], true, &[]).unwrap();
    (root, cp)
}

/// A module section of `text` of shape `shape`, declared in module `index` importing nothing, after the sections
/// `before` the producer imports first.
fn eq_section(index: u32, name: &'static str, before: &[(&Module<'_>, &Section)]) -> (Module<'static>, Section) {
    let mut producer = input();
    for (m, s) in before {
        producer.name_native_module(m.index, m.name).unwrap();
        producer.import_module_artifact(m, &s.bytes, s.hash).unwrap();
    }
    let m = module(index, name, &[]);
    producer.name_native_module(m.index, m.name).unwrap();
    let cp = producer.begin_module_artifact(&m).unwrap();
    declare_eq(&mut producer, "Eq", EqShape::Primitive);
    let section = producer.commit_module_artifact(cp, &m, Provenance::Source).unwrap();
    (m, section)
}

/// The terms of a reduction test on a root at universe `level` (one of α = `T : Sort level`, `R`, `F : T → T`,
/// `H : ∀ a b, R a b → Eq T (F a) (F b)` and `A : T`): `Quot.lift F H (Quot.mk T R A)` and `F A`, and `Quot.ind P G
/// (Quot.mk T R A)` and `G A` for `P : Quot T R → Prop`, `G : ∀ a, P (Quot.mk T R a)`.
fn quotient_redexes(root: &mut Input, [quot, mk, lift, ind]: [Name; 4], eq: Name, level: crate::term::Level) -> [(Expr, Expr); 2] {
    let sort = root.t.node(Node::Sort(level));
    let prop = root.t.node(Node::Sort(0));
    let (t, _, d) = root_axiom(root, "T", sort);
    d.unwrap();
    let t_c = root.t.constant(t, &[]);
    let r_ty = { let x = pi(root, t_c, prop); pi(root, t_c, x) };
    let (r, _, d) = root_axiom(root, "R", r_ty);
    d.unwrap();
    let f_ty = pi(root, t_c, t_c);
    let (f, _, d) = root_axiom(root, "F", f_ty);
    d.unwrap();
    let (r_c, f_c) = (root.t.constant(r, &[]), root.t.constant(f, &[]));
    let h_ty = {
        let (b0, b1, b2) = (var(root, 0), var(root, 1), var(root, 2));
        let eq_c = root.t.constant(eq, &[level]);
        let (fa, fb) = (apps(root, f_c, &[b2]), apps(root, f_c, &[b1]));
        let e = apps(root, eq_c, &[t_c, fa, fb]);
        let rab = apps(root, r_c, &[b1, b0]);
        let h = pi(root, rab, e);
        let b = pi(root, t_c, h);
        pi(root, t_c, b)
    };
    let (h, _, d) = root_axiom(root, "H", h_ty);
    d.unwrap();
    let (a, _, d) = root_axiom(root, "A", t_c);
    d.unwrap();
    let quot_c = root.t.constant(quot, &[level]);
    let q_tr = apps(root, quot_c, &[t_c, r_c]);
    let p_ty = pi(root, q_tr, prop);
    let (p, _, d) = root_axiom(root, "P", p_ty);
    d.unwrap();
    let p_c = root.t.constant(p, &[]);
    let mk_c = root.t.constant(mk, &[level]);
    let g_ty = {
        let b0 = var(root, 0);
        let mk_a = apps(root, mk_c, &[t_c, r_c, b0]);
        let p_mk = apps(root, p_c, &[mk_a]);
        pi(root, t_c, p_mk)
    };
    let (g, _, d) = root_axiom(root, "G", g_ty);
    d.unwrap();
    root.flush().unwrap();
    let (h_c, a_c, g_c) = (root.t.constant(h, &[]), root.t.constant(a, &[]), root.t.constant(g, &[]));
    let mk_a = apps(root, mk_c, &[t_c, r_c, a_c]);
    let lift_c = root.t.constant(lift, &[level, level]);
    let lifted = apps(root, lift_c, &[t_c, r_c, t_c, f_c, h_c, mk_a]);
    let ind_c = root.t.constant(ind, &[level]);
    let induced = apps(root, ind_c, &[t_c, r_c, p_c, g_c, mk_a]);
    let (f_a, g_a) = (apps(root, f_c, &[a_c]), apps(root, g_c, &[a_c]));
    [(lifted, f_a), (induced, g_a)]
}

/// The primitive quotients on a root whose imports lack `Quot`, as stock's `quotDecl`: refused without an `Eq` and over
/// an `Eq` of another shape, including the wrong sort at the right arity, or an unsafe one; refused when a primitive's
/// signature names another `Eq`-shaped inductive; over the root's own primitive `Eq`, the four are declared under copies,
/// and declaring them again is nothing.
#[test]
fn an_import_roots_quotients_rest_on_its_own_eq() {
    let (mut bare, cp) = empty_root();
    let eq = bare.env.name("Eq");
    let error = root_quotients(&mut bare, eq).unwrap_err().to_string();
    assert!(error.contains("unknown constant") && error.contains("Eq"), "{error}");
    bare.rollback(cp).unwrap();
    for (shape, expected) in [
        (EqShape::OneParameter, "requires the primitive Eq inductive"),
        (EqShape::TwoUniverses, "requires the primitive Eq signature"),
        (EqShape::ExtraConstructor, "requires the primitive Eq signature"),
        (EqShape::WrongRefl, "requires Eq's constructor of no fields"),
        (EqShape::Unsafe, "requires a safe Eq"),
        (EqShape::WrongSort, "Eq type mismatch"),
    ] {
        let (mut root, cp) = empty_root();
        let eq = declare_eq(&mut root, "Eq", shape);
        let error = root_quotients(&mut root, eq).err().unwrap_or_else(|| panic!("{shape:?} Eq accepted")).to_string();
        assert!(error.contains(expected), "{shape:?}: {error}");
        root.rollback(cp).unwrap();
    }
    // A signature naming another `Eq`-shaped inductive than the `Eq` the root's view routes: refused at `Quot.lift`.
    let (mut root, cp) = empty_root();
    declare_eq(&mut root, "Eq", EqShape::Primitive);
    let other = declare_eq(&mut root, "SameShape", EqShape::Primitive);
    let error = root_quotients(&mut root, other).unwrap_err().to_string();
    assert!(error.contains("quotient declaration type mismatch"), "{error}");
    root.rollback(cp).unwrap();
    let (mut root, cp) = empty_root();
    let eq = declare_eq(&mut root, "Eq", EqShape::Primitive);
    let keys = root_quotients(&mut root, eq).unwrap();
    for (key, text) in keys.iter().zip(["Quot", "Quot.mk", "Quot.lift", "Quot.ind"]) {
        assert_ne!(*key, root.env.name(text), "{text}");
        assert_eq!(root.spelling(text), None, "{text}");
    }
    // `Quot.sound` is protected: a root's axiom of it is a copy.
    let prop = root.t.node(Node::Sort(0));
    let (sound, sound_key, d) = root_axiom(&mut root, "Quot.sound", prop);
    d.unwrap();
    assert_ne!(sound_key, sound);
    // The primitives again: identical, so nothing, as stock's `add_quot` once the quotients are initialized.
    assert_eq!(root_quotients(&mut root, eq).unwrap(), keys);
    root.rollback(cp).unwrap();
}

/// A root's quotients reduce, at a positive level and at level 0, in a query and in a declaration's check: `Quot.lift F
/// H (Quot.mk T R A)` is `F A` and `Quot.ind P G (Quot.mk T R A)` is `G A`.
#[test]
fn an_import_roots_quotients_reduce() {
    for positive in [true, false] {
        let (mut root, cp) = empty_root();
        let eq = declare_eq(&mut root, "Eq", EqShape::Primitive);
        let keys = root_quotients(&mut root, eq).unwrap();
        let level = if positive { root.t.succ(0) } else { 0 };
        let redexes = quotient_redexes(&mut root, keys, eq, level);
        for (k, &(redex, reduct)) in redexes.iter().enumerate() {
            assert_eq!(root.whnf_under(vec![], redex, 0).unwrap(), reduct, "redex {k}, positive {positive}");
        }
        // The lift's reduction in a declaration's check: `rfl : Quot.lift F H (Quot.mk T R A) = F A`.
        let (lifted, f_a) = redexes[0];
        let t = root.env.name_map()["T"];
        let t_c = root.t.constant(root.visible_constant(t), &[]);
        let eq_c = root.t.constant(eq, &[level]);
        let ty = apps(&mut root, eq_c, &[t_c, lifted, f_a]);
        let eq_display = root.env.name("Eq");
        let refl = root.env.str_name(eq_display, "refl");
        let refl = root.visible_constant(refl);
        let refl_c = root.t.constant(refl, &[level]);
        let value = apps(&mut root, refl_c, &[t_c, f_a]);
        let name = root.env.name("lift_reduces");
        let name = root.declaration_name(name);
        root.declare(Declaration::Theorem { signature: Signature { name, params: vec![], ty }, value })
            .and_then(|()| root.flush())
            .unwrap_or_else(|e| panic!("positive {positive}: {e}"));
        root.rollback(cp).unwrap();
    }
}

/// The primitives one by one: an eliminator before `Quot.mk` is refused, and a rollback between primitives forgets the
/// later ones, which are declared again.
#[test]
fn an_import_roots_quotients_one_by_one() {
    use crate::declaration::QuotientKind;
    let (mut root, cp) = empty_root();
    let eq = declare_eq(&mut root, "Eq", EqShape::Primitive);
    let quot = primitive(&mut root, QuotientKind::Type, 0, 0, eq).unwrap();
    let mk_display = root.env.name("Quot.mk");
    let error = primitive(&mut root, QuotientKind::Induction, quot, mk_display, eq).unwrap_err().to_string();
    assert!(error.contains("unknown constant") && error.contains("Quot.mk"), "{error}");
    root.rollback(cp).unwrap();
    let (mut root, cp) = empty_root();
    let eq = declare_eq(&mut root, "Eq", EqShape::Primitive);
    let quot = primitive(&mut root, QuotientKind::Type, 0, 0, eq).unwrap();
    let inner = root.checkpoint().unwrap();
    let mk = primitive(&mut root, QuotientKind::Constructor, quot, 0, eq).unwrap();
    primitive(&mut root, QuotientKind::Lift, quot, mk, eq).unwrap();
    root.rollback(inner).unwrap();
    assert!(root.env.get(mk).is_err());
    let mk = primitive(&mut root, QuotientKind::Constructor, quot, 0, eq).unwrap();
    primitive(&mut root, QuotientKind::Induction, quot, mk, eq).unwrap();
    primitive(&mut root, QuotientKind::Lift, quot, mk, eq).unwrap();
    root.rollback(cp).unwrap();
}

/// A root's quotients over the `Eq` a build module's section supplies, at its exact key. (A module can't supply a copy
/// of `Eq`: a section refuses to relocate a fixed name.)
#[test]
fn an_import_roots_quotients_rest_on_an_imported_eq() {
    let (m, section) = eq_section(1, "EqModule", &[]);
    let mut root = Input::new_root(NonZeroUsize::MIN);
    root.name_native_module(m.index, m.name).unwrap();
    root.import_module_artifact(&m, &section.bytes, section.hash).unwrap();
    let cp = root.checkpoint().unwrap();
    root.enter_root_view(10, "_leap_import_root_1", &[m.index], &[], true, &[]).unwrap();
    let eq = root.env.name_map()["Eq"];
    assert_eq!(root.visible_constant(eq), eq);
    let keys = root_quotients(&mut root, eq).unwrap();
    let level = root.t.succ(0);
    let [(lifted, f_a), _] = quotient_redexes(&mut root, keys, eq, level);
    assert_eq!(root.whnf_under(vec![], lifted, 0).unwrap(), f_a);
    root.rollback(cp).unwrap();
}

/// A mutual block holding a root's `Eq` is no `Eq` a quotient rests on.
#[test]
fn an_import_roots_mutual_eq_carries_no_quotient() {
    let (mut root, cp) = empty_root();
    let u = root.env.name("u");
    let level = root.t.level(crate::term::Univ::Param(u));
    let sort_u = root.t.node(Node::Sort(level));
    let prop = root.t.node(Node::Sort(0));
    let (b0, b1) = (var(&mut root, 0), var(&mut root, 1));
    let ty = { let y = pi(&mut root, b1, prop); let x = pi(&mut root, b0, y); pi(&mut root, sort_u, x) };
    let mut types = Vec::new();
    let mut eq = 0;
    for text in ["Eq", "Other"] {
        let display = root.env.name(text);
        let key = root.declaration_name(display);
        if text == "Eq" { eq = key; }
        let refl = root.env.str_name(display, "refl");
        let refl = root.declaration_name(refl);
        let c = root.t.constant(key, &[level]);
        let (b0, b1) = (var(&mut root, 0), var(&mut root, 1));
        let r = apps(&mut root, c, &[b1, b0, b0]);
        let x = pi(&mut root, b0, r);
        let refl_ty = pi(&mut root, sort_u, x);
        types.push(Inductive {
            signature: Signature { name: key, params: vec![u], ty }, indices: 1, unsafe_: false,
            constructors: vec![Constructor { signature: Signature { name: refl, params: vec![u], ty: refl_ty }, fields: 0, unsafe_: false }],
        });
    }
    root.declare(Declaration::Inductive(InductiveBlock { params: 2, types })).and_then(|()| root.flush()).unwrap();
    let error = root_quotients(&mut root, eq).unwrap_err().to_string();
    assert!(error.contains("requires Eq to be an inductive of its own block"), "{error}");
    root.rollback(cp).unwrap();
}

/// A root over an image with the prelude it does not import: the prelude's quotients and the root's own are two
/// packages. Each reduces within itself; an eliminator of one over the other's `Quot.mk` does not reduce.
#[test]
fn quotients_of_two_packages_do_not_reduce_across() {
    use crate::snapshot::{load_bootstrap_mapped_root, write_bootstrap};
    let prelude_module = module(1, "Prelude", &[]);
    let mut producer = input();
    producer.name_native_module(prelude_module.index, prelude_module.name).unwrap();
    let prelude = commit_stock_fixture(&mut producer, &prelude_module, crate::fixtures::text!("tests/reserved/prelude").as_bytes()).unwrap();
    let mut replay = input();
    replay.name_native_module(prelude_module.index, prelude_module.name).unwrap();
    replay.import_module_artifact(&prelude_module, &prelude.bytes, prelude.hash).unwrap();
    let file = BootstrapImageFile::new();
    let sections = [(prelude_module.index, prelude.hash)];
    write_bootstrap(&replay, &file.0, &sections, TOOLCHAIN).unwrap();
    let mut root = load_bootstrap_mapped_root(file.backing(|_| {}), &sections, TOOLCHAIN, NonZeroUsize::MIN).unwrap();
    let cp = root.checkpoint().unwrap();
    root.enter_root_view(10, "_leap_import_root_1", &[], &[], true, &[]).unwrap();
    let eq = declare_eq(&mut root, "Eq", EqShape::Primitive);
    let own = root_quotients(&mut root, eq).unwrap();
    let hidden = ["Quot", "Quot.mk", "Quot.lift", "Quot.ind"].map(|text| root.env.name_map()[text]);
    assert!(own.iter().zip(&hidden).all(|(o, h)| o != h));
    let level = root.t.succ(0);
    let [(lifted, f_a), _] = quotient_redexes(&mut root, own, eq, level);
    assert_eq!(root.whnf_under(vec![], lifted, 0).unwrap(), f_a);
    // The same redex with the prelude's `Quot.lift` and `Quot.mk`: it reduces within the prelude's package.
    let swap = |root: &mut Input, e: Expr, from: Name, to: Name| -> Expr {
        fn go(root: &mut Input, e: Expr, from: Name, to: Name) -> Expr {
            match root.t.unpack(e) {
                Node::App(f, a) => { let (f, a) = (go(root, f, from, to), go(root, a, from, to)); root.t.node(Node::App(f, a)) }
                Node::Const(c, us) if c == from => root.t.node(Node::Const(to, us)),
                _ => e,
            }
        }
        go(root, e, from, to)
    };
    let prelude_redex = swap(&mut root, lifted, own[2], hidden[2]);
    let prelude_redex = swap(&mut root, prelude_redex, own[1], hidden[1]);
    assert_eq!(root.whnf_under(vec![], prelude_redex, 0).unwrap(), f_a);
    // Mixed: the prelude's eliminator over the root's constructor, and the root's over the prelude's.
    for (from, to) in [(own[2], hidden[2]), (own[1], hidden[1])] {
        let mixed = swap(&mut root, lifted, from, to);
        let reduced = root.whnf_under(vec![], mixed, 0);
        assert!(!matches!(reduced, Ok(v) if v == f_a), "{from} to {to}");
    }
    root.rollback(cp).unwrap();
}

/// A root importing the prelude has its primitive quotients at their exact keys: declaring them again is an identical
/// redeclaration, nothing, as stock's `add_quot` once the quotients are initialized.
#[test]
fn an_import_root_with_the_prelude_has_its_quotients() {
    let prelude_module = module(1, "Prelude", &[]);
    let mut producer = input();
    producer.name_native_module(prelude_module.index, prelude_module.name).unwrap();
    let prelude = commit_stock_fixture(&mut producer, &prelude_module, crate::fixtures::text!("tests/reserved/prelude").as_bytes()).unwrap();
    let mut root = Input::new_root(NonZeroUsize::MIN);
    root.name_native_module(prelude_module.index, prelude_module.name).unwrap();
    root.import_module_artifact(&prelude_module, &prelude.bytes, prelude.hash).unwrap();
    let cp = root.checkpoint().unwrap();
    root.enter_root_view(10, "_leap_import_root_1", &[prelude_module.index], &[], true, &[]).unwrap();
    let quot = root.env.name_map()["Quot"];
    assert_eq!(root.visible_constant(quot), quot);
    let eq = root.env.name_map()["Eq"];
    let keys = root_quotients(&mut root, eq).unwrap();
    assert_eq!(keys[0], quot);
    root.rollback(cp).unwrap();
}

/// A root input declaring a protected container (`List` with `List.nil` and `List.cons`) gets
/// prefix-relocated constructors and can nest that copied container in a subsequent inductive.
#[test]
fn root_input_can_nest_its_own_copied_protected_container() {
    let mut root = Input::new_root(NonZeroUsize::MIN);
    let cp = root.checkpoint().unwrap();
    root.enter_root_view(10, "_leap_import_root_1", &[], &[], true, &[]).unwrap();
    let one = root.t.succ(0);
    let type0 = root.t.node(Node::Sort(one));
    let list_disp = root.env.name("List");
    let nil_disp = root.env.str_name(list_disp, "nil");
    let cons_disp = root.env.str_name(list_disp, "cons");
    let list_name = root.declaration_name(list_disp);
    let nil_name = root.declaration_name(nil_disp);
    let cons_name = root.declaration_name(cons_disp);
    assert_eq!(root.env.names()[list_name as usize].as_ref(), "List._leap_copy.#1");
    assert_eq!(root.env.names()[nil_name as usize].as_ref(), "List._leap_copy.#1.nil");
    assert_eq!(root.env.names()[cons_name as usize].as_ref(), "List._leap_copy.#1.cons");
    let list_ty = root.t.node(Node::Pi(type0, type0));
    let b0 = root.t.node(Node::Bound(0));
    let b1 = root.t.node(Node::Bound(1));
    let b2 = root.t.node(Node::Bound(2));
    let list_c = root.t.constant(list_name, &[]);
    let list_a0 = root.t.app(list_c, b0);
    let list_a1 = root.t.app(list_c, b1);
    let list_a2 = root.t.app(list_c, b2);
    let nil_ty = root.t.node(Node::Pi(type0, list_a0));
    let cons_inner = root.t.node(Node::Pi(list_a1, list_a2));
    let cons_mid = root.t.node(Node::Pi(b0, cons_inner));
    let cons_ty = root.t.node(Node::Pi(type0, cons_mid));
    root.declare(Declaration::Inductive(InductiveBlock {
        params: 1,
        types: vec![Inductive {
            signature: Signature { name: list_name, params: vec![], ty: list_ty },
            indices: 0,
            constructors: vec![
                Constructor { signature: Signature { name: nil_name, params: vec![], ty: nil_ty }, fields: 0, unsafe_: false },
                Constructor { signature: Signature { name: cons_name, params: vec![], ty: cons_ty }, fields: 2, unsafe_: false },
            ],
            unsafe_: false,
        }],
    })).unwrap();
    root.flush().unwrap();
    let tree_disp = root.env.name("Tree");
    let tree_name = root.declaration_name(tree_disp);
    let node_disp = root.env.name("Tree.node");
    let node_name = root.declaration_name(node_disp);
    let tree_c = root.t.constant(tree_name, &[]);
    let list_tree = root.t.app(list_c, tree_c);
    let node_ty = root.t.node(Node::Pi(list_tree, tree_c));
    root.declare(Declaration::Inductive(InductiveBlock {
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
    })).unwrap();
    root.flush().unwrap();
    root.rollback(cp).unwrap();
}

/// Replaying a container module over a hidden conflicting declaration relocates its constructors
/// under the copied former so a consumer module importing the replayed section can nest it; and a
/// bootstrap image restoring a relocated copy before an exact-key install preserves both in `copies`.
#[test]
fn replayed_copied_container_nests_and_bootstrap_tracks_later_exact_key() {
    let box_mod = module(1, "BoxMod", &[]);
    let mut producer = input();
    let box_section = {
        let cp = begin(&mut producer, &box_mod);
        let one = producer.t.succ(0);
        let type0 = producer.t.node(Node::Sort(one));
        let box_disp = producer.env.name("Box");
        let val_disp = producer.env.str_name(box_disp, "val");
        let box_name = producer.declaration_name(box_disp);
        let val_name = producer.declaration_name(val_disp);
        let box_ty = producer.t.node(Node::Pi(type0, type0));
        let b0 = producer.t.node(Node::Bound(0));
        let b1 = producer.t.node(Node::Bound(1));
        let box_c = producer.t.constant(box_name, &[]);
        let box_a1 = producer.t.app(box_c, b1);
        let val_inner = producer.t.node(Node::Pi(b0, box_a1));
        let val_ty = producer.t.node(Node::Pi(type0, val_inner));
        producer.declare(Declaration::Inductive(InductiveBlock {
            params: 1,
            types: vec![Inductive {
                signature: Signature { name: box_name, params: vec![], ty: box_ty },
                indices: 0,
                constructors: vec![Constructor {
                    signature: Signature { name: val_name, params: vec![], ty: val_ty },
                    fields: 1,
                    unsafe_: false,
                }],
                unsafe_: false,
            }],
        })).unwrap();
        producer.commit_module_artifact(cp, &box_mod, Provenance::Source).unwrap()
    };

    // Unrelated module A declares exact `Box`; unrelated module D declares exact `Box.val`.
    let mod_a = module(2, "ModA", &[]);
    let mod_d = module(3, "ModD", &[]);
    let mut prod_a = input();
    let sec_a = {
        let cp = begin(&mut prod_a, &mod_a);
        let prop = prod_a.t.node(Node::Sort(0));
        axiom(&mut prod_a, "Box", prop);
        prod_a.commit_module_artifact(cp, &mod_a, Provenance::Source).unwrap()
    };
    let mut prod_d = input();
    let sec_d = {
        let cp = begin(&mut prod_d, &mod_d);
        let prop = prod_d.t.node(Node::Sort(0));
        axiom(&mut prod_d, "Box.val", prop);
        prod_d.commit_module_artifact(cp, &mod_d, Provenance::Source).unwrap()
    };

    // Replay A, then BoxMod (relocated `Box._leap_copy.#1` + `Box._leap_copy.#1.val`), then D (exact `Box.val`).
    let mut replayed = input();
    import(&mut replayed, &mod_a, &sec_a);
    import(&mut replayed, &box_mod, &box_section);
    import(&mut replayed, &mod_d, &sec_d);

    // Consumer importing BoxMod can nest `Box`.
    let cp = replayed.checkpoint().unwrap();
    replayed.enter_module(4, "Consumer", &[box_mod.index]).unwrap();
    let box_disp = replayed.env.name("Box");
    let box_vis = replayed.visible_constant(box_disp);
    assert_eq!(replayed.env.names()[box_vis as usize].as_ref(), "Box._leap_copy.#1");
    let one = replayed.t.succ(0);
    let type0 = replayed.t.node(Node::Sort(one));
    let tree_disp = replayed.env.name("Tree");
    let tree_name = replayed.declaration_name(tree_disp);
    let node_disp = replayed.env.name("Tree.node");
    let node_name = replayed.declaration_name(node_disp);
    let box_c = replayed.t.constant(box_vis, &[]);
    let tree_c = replayed.t.constant(tree_name, &[]);
    let box_tree = replayed.t.app(box_c, tree_c);
    let node_ty = replayed.t.node(Node::Pi(box_tree, tree_c));
    replayed.declare(Declaration::Inductive(InductiveBlock {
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
    })).unwrap();
    replayed.flush().unwrap();
    replayed.rollback(cp).unwrap();

    // Write and reload a bootstrap image of [A, BoxMod, D] and verify importing BoxMod + D clashes on `Box.val`.
    let file = BootstrapImageFile::new();
    let sections = [(mod_a.index, sec_a.hash), (box_mod.index, box_section.hash), (mod_d.index, sec_d.hash)];
    crate::snapshot::write_bootstrap(&replayed, &file.0, &sections, TOOLCHAIN).unwrap();
    let mut loaded = crate::snapshot::load_bootstrap_mapped(file.backing(|_| {}), &sections, TOOLCHAIN, NonZeroUsize::MIN).unwrap();
    let cp = loaded.checkpoint().unwrap();
    let clash = loaded.enter_module(5, "ClashBoot", &[box_mod.index, mod_d.index]).unwrap_err().to_string();
    assert!(clash.contains("Box.val"), "{clash}");
    loaded.rollback(cp).unwrap();
}

/// An installer as a base kernel worker is between restages: an image of the foundation's section, then the
/// dependent's and the holder's sections replayed over it; and the sections in replay order.
fn epoch_installer(f: &Section, d: &Section, e: &Section) -> (Input, [(u32, Digest); 3]) {
    use crate::snapshot::{load_bootstrap_mapped, write_bootstrap};
    let over_f = [Import { module: 1, hash: f.hash }; 2];
    let over_d = [Import { module: 2, hash: d.hash }];
    let (foundation_module, dependent_module, holder) =
        (module(1, "Foundation", &[]), module(2, "Dependent", &over_f), module(3, "Holder", &over_d));
    let mut installer = input();
    import(&mut installer, &foundation_module, f);
    let file = BootstrapImageFile::new();
    write_bootstrap(&installer, &file.0, &[(1, f.hash)], TOOLCHAIN).unwrap();
    let mut installer = load_bootstrap_mapped(file.backing(|_| {}), &[(1, f.hash)], TOOLCHAIN, NonZeroUsize::MIN).unwrap();
    import(&mut installer, &dependent_module, d);
    import(&mut installer, &holder, e);
    (installer, [(1, f.hash), (2, d.hash), (3, e.hash)])
}

/// The foundation's, the dependent's and the holder's sections, committed by a producer.
fn epoch_sections() -> (Section, Section, Section) {
    let mut producer = input();
    let f = foundation(&mut producer, &module(1, "Foundation", &[]));
    let over_f = [Import { module: 1, hash: f.hash }; 2];
    let d = dependent(&mut producer, &module(2, "Dependent", &over_f));
    let over_d = [Import { module: 2, hash: d.hash }];
    let e = holds_alias(&mut producer, &module(3, "Holder", &over_d), "AliasHolds");
    (f, d, e)
}

/// `thaw(freeze(I))` is the input `load_bootstrap_mapped(write_bootstrap(I))` gives: the same names, levels, terms,
/// declarations and copies, the same identities, and the same section committed by a module checked over each; and
/// so is a freeze of a thawed input with a section more.
#[test]
fn a_thawed_freeze_is_the_loaded_image() {
    use crate::snapshot::{freeze, load_bootstrap_mapped, thaw, write_bootstrap};
    let (f, d, e) = epoch_sections();
    let (installer, sections) = epoch_installer(&f, &d, &e);
    let over_e = [Import { module: 3, hash: e.hash }];
    let checked = module(4, "Checked", &over_e);
    let file = BootstrapImageFile::new();
    write_bootstrap(&installer, &file.0, &sections, TOOLCHAIN).unwrap();
    let frozen = freeze(installer).unwrap_or_else(|(error, _)| panic!("{error}"));
    let mut thawed = thaw(&frozen, NonZeroUsize::MIN);
    let mut loaded = load_bootstrap_mapped(file.backing(|_| {}), &sections, TOOLCHAIN, NonZeroUsize::MIN).unwrap();
    assert_eq!(contents(&thawed), contents(&loaded));
    assert_eq!(thawed.count, loaded.count);
    for name in ["Claim", "Claim.proof", "Alias", "AliasProof", "AliasHolds", "Witness", "Witness.intro", "Witness.rec"] {
        let (a, b) = (thawed.env.name(name), loaded.env.name(name));
        let (a, b) = (thawed.visible_constant(a), loaded.visible_constant(b));
        assert_eq!(thawed.declaration_identity(a).unwrap(), loaded.declaration_identity(b).unwrap(), "{name}");
    }
    let from_thawed = holds_alias(&mut thawed, &checked, "AliasAgain");
    let from_loaded = holds_alias(&mut loaded, &checked, "AliasAgain");
    assert_eq!((&from_thawed.bytes, from_thawed.hash), (&from_loaded.bytes, from_loaded.hash));
    assert_eq!(thawed.count, loaded.count);

    // The installer thawed again, the checked section replayed into it, and frozen once more.
    let mut installer = thaw(&frozen, NonZeroUsize::MIN);
    let mut twin = thaw(&frozen, NonZeroUsize::MIN);
    import(&mut installer, &checked, &from_thawed);
    import(&mut twin, &checked, &from_thawed);
    let more = [sections[0], sections[1], sections[2], (checked.index, from_thawed.hash)];
    let file = BootstrapImageFile::new();
    write_bootstrap(&twin, &file.0, &more, TOOLCHAIN).unwrap();
    let again = freeze(installer).unwrap_or_else(|(error, _)| panic!("{error}"));
    let loaded = load_bootstrap_mapped(file.backing(|_| {}), &more, TOOLCHAIN, NonZeroUsize::MIN).unwrap();
    let thawed = thaw(&again, NonZeroUsize::MIN);
    assert_eq!(contents(&thawed), contents(&loaded));
    assert_eq!(thawed.count, loaded.count);
    // The first base still denotes what it froze.
    let first = thaw(&frozen, NonZeroUsize::MIN);
    assert_eq!(first.count + 1, thawed.count);
}

/// Inputs thawed from one base do not observe each other: what one declares and commits, another does not have.
#[test]
fn thawed_inputs_are_independent() {
    use crate::snapshot::{freeze, thaw};
    let (f, d, e) = epoch_sections();
    let (installer, _) = epoch_installer(&f, &d, &e);
    let frozen = freeze(installer).unwrap_or_else(|(error, _)| panic!("{error}"));
    let over_e = [Import { module: 3, hash: e.hash }];
    let checked = module(4, "Checked", &over_e);
    let mut one = thaw(&frozen, NonZeroUsize::MIN);
    let mut other = thaw(&frozen, NonZeroUsize::MIN);
    let (count, nodes, names) = (other.count, other.t.node_len(), other.env.names().len());
    holds_alias(&mut one, &checked, "OnlyInOne");
    assert_eq!(one.count, count + 1);
    assert_eq!((other.count, other.t.node_len(), other.env.names().len()), (count, nodes, names));
    assert!(other.env.name_map().get("OnlyInOne").is_none());
    holds_alias(&mut other, &checked, "OnlyInOther");
    assert!(one.env.name_map().get("OnlyInOther").is_none());
}

/// Eight threads check modules over inputs thawed from one base, the same display name in each, each module with a
/// nested checkpoint rolled back: every section is the one a separately loaded image commits.
#[test]
fn concurrent_thaws_commit_what_separate_loads_commit() {
    use crate::snapshot::{freeze, load_bootstrap_mapped, thaw, write_bootstrap};
    let (f, d, e) = epoch_sections();
    let (installer, sections) = epoch_installer(&f, &d, &e);
    let file = BootstrapImageFile::new();
    write_bootstrap(&installer, &file.0, &sections, TOOLCHAIN).unwrap();
    let frozen = freeze(installer).unwrap_or_else(|(error, _)| panic!("{error}"));
    let over_e = [Import { module: 3, hash: e.hash }];
    let session = |input: &mut Input, i: u32| -> Section {
        let name = format!("Module{i}");
        let m = module(10 + i, &name, &over_e);
        let checkpoint = begin(input, &m);
        let alias = input.env.name("Alias");
        let alias = input.visible_constant(alias);
        let mut ty = input.t.constant(alias, &[]);
        for _ in 0..i {
            ty = input.t.node(Node::Pi(ty, ty));
        }
        let inner = input.checkpoint().unwrap();
        axiom(input, "Discarded", ty);
        input.rollback(inner).unwrap();
        axiom(input, "Clash", ty);
        input.commit_module_artifact(checkpoint, &m, Provenance::Source).unwrap()
    };
    let committed: Vec<(Vec<u8>, Digest)> = std::thread::scope(|scope| {
        let threads: Vec<_> = (0..8u32)
            .map(|i| {
                let (frozen, session) = (&frozen, &session);
                scope.spawn(move || {
                    let mut input = thaw(frozen, NonZeroUsize::MIN);
                    let section = session(&mut input, i);
                    (section.bytes, section.hash)
                })
            })
            .collect();
        threads.into_iter().map(|t| t.join().unwrap()).collect()
    });
    for (i, (bytes, hash)) in committed.into_iter().enumerate() {
        let mut loaded = load_bootstrap_mapped(file.backing(|_| {}), &sections, TOOLCHAIN, NonZeroUsize::MIN).unwrap();
        let expected = session(&mut loaded, i as u32);
        assert_eq!((bytes, hash), (expected.bytes, expected.hash), "module {i}");
    }
}

/// The quotient-member rule: a `Quot` has its `Quot.mk`, `Quot.lift` and `Quot.ind` from the module that declares it.
/// Module A declares `Eq` and `Quot`. A module B importing A cannot declare a `Quot.mk` for A's `Quot`, nor can an
/// import root over A, whose view sees A's `Quot` (a second `Quot.mk` beside B's); a section B made without the rule
/// is refused when a root replays it. A module declaring all four primitives replays into a root.
#[test]
fn a_quot_has_its_primitives_from_its_own_module() {
    use crate::declaration::QuotientKind;
    const OUTSIDE: &str = "quotient primitive outside the module of its Quot";
    let mut producer = input();
    let a_module = module(1, "QuotA", &[]);
    let cp = begin(&mut producer, &a_module);
    declare_eq(&mut producer, "Eq", EqShape::Primitive);
    let eq = producer.env.name_map()["Eq"];
    let quot = primitive(&mut producer, QuotientKind::Type, 0, 0, eq).unwrap();
    let a = producer.commit_module_artifact(cp, &a_module, Provenance::Source).unwrap();
    let deps = [Import { module: 1, hash: a.hash }];
    let b_module = module(2, "QuotB", &deps);
    let cp = begin(&mut producer, &b_module);
    let error = primitive(&mut producer, QuotientKind::Constructor, quot, 0, eq).unwrap_err().to_string();
    assert!(error.contains(OUTSIDE), "{error}");
    producer.rollback_module_artifact(cp).unwrap();
    // The same section, made without the rule.
    let cp = producer.begin_module_artifact(&b_module).unwrap();
    crate::quotient::MEMBER_RULE.with(|rule| rule.set(false));
    let made = primitive(&mut producer, QuotientKind::Constructor, quot, 0, eq);
    crate::quotient::MEMBER_RULE.with(|rule| rule.set(true));
    made.unwrap();
    let b = producer.commit_module_artifact(cp, &b_module, Provenance::Source).unwrap();
    let mut root = Input::new_root(NonZeroUsize::MIN);
    root.name_native_module(1, "QuotA").unwrap();
    root.import_module_artifact(&a_module, &a.bytes, a.hash).unwrap();
    root.name_native_module(2, "QuotB").unwrap();
    let error = root.import_module_artifact(&b_module, &b.bytes, b.hash).unwrap_err().to_string();
    assert!(error.contains(OUTSIDE), "{error}");
    let _view = root.checkpoint().unwrap();
    root.enter_root_view(10, "_leap_import_root_1", &[1], &[], true, &[]).unwrap();
    let root_quot = root.visible_constant(root.env.name_map()["Quot"]);
    let root_eq = root.visible_constant(root.env.name_map()["Eq"]);
    let error = primitive(&mut root, QuotientKind::Constructor, root_quot, 0, root_eq).unwrap_err().to_string();
    assert!(error.contains(OUTSIDE), "{error}");
    // An image of the replay of A and B, made without the rule, is refused when it is loaded.
    let mut replay = input();
    crate::quotient::MEMBER_RULE.with(|rule| rule.set(false));
    for (m, section) in [(&a_module, &a), (&b_module, &b)] {
        replay.name_native_module(m.index, m.name).unwrap();
        replay.import_module_artifact(m, &section.bytes, section.hash).unwrap();
    }
    crate::quotient::MEMBER_RULE.with(|rule| rule.set(true));
    let sections = [(1, a.hash), (2, b.hash)];
    let file = BootstrapImageFile::new();
    crate::snapshot::write_bootstrap(&replay, &file.0, &sections, TOOLCHAIN).unwrap();
    let error = crate::snapshot::load_bootstrap_mapped(file.backing(|_| {}), &sections, TOOLCHAIN, NonZeroUsize::MIN)
        .err()
        .expect("an image breaking the rule")
        .to_string();
    assert!(error.contains(OUTSIDE), "{error}");
    // One module with all four primitives.
    let mut producer = input();
    let c_module = module(3, "QuotC", &[]);
    let cp = begin(&mut producer, &c_module);
    declare_eq(&mut producer, "Eq", EqShape::Primitive);
    let eq = producer.env.name_map()["Eq"];
    root_quotients(&mut producer, eq).unwrap();
    let c = producer.commit_module_artifact(cp, &c_module, Provenance::Source).unwrap();
    let mut root = Input::new_root(NonZeroUsize::MIN);
    root.name_native_module(3, "QuotC").unwrap();
    root.import_module_artifact(&c_module, &c.bytes, c.hash).unwrap();
}
