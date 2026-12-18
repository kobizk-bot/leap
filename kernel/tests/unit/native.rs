fn record_verification() {
    VERIFICATIONS.with(|c| c.set(c.get() + 1));
}

thread_local! {
    /// The schema checks this thread ran (`verify`), for tests that a check runs none.
    pub(crate) static VERIFICATIONS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

/// [`authorized`] with no verdict recorded before.
pub(crate) fn verdict(t: &mut Terms, env: &Environment, context: &Context, n: Name) -> bool {
    authorized(t, env, context, &mut FxHashMap::default(), n)
}

mod tests {
    use super::*;
    use crate::parse::Input;
    use std::num::NonZeroUsize;

    const OPERATIONS: [&str; 14] = [
        "add", "sub", "mul", "pow", "div", "mod", "gcd", "beq", "ble", "land", "lor", "xor", "shiftLeft", "shiftRight",
    ];

    /// The definitions of the binary `Nat` operations in the pinned Lean's `Init`, with all they reach.
    fn init() -> Input {
        let mut input = Input::new(NonZeroUsize::MIN);
        input.read(crate::fixtures::text!("tests/nat-init").as_bytes(), None).unwrap();
        input
    }

    /// The operations whose schemas hold, each checked afresh.
    fn native(input: &mut Input) -> Vec<&'static str> {
        let mut found = Vec::new();
        for op in OPERATIONS {
            let n = input.env.name_map()[format!("Nat.{op}").as_str()];
            if verdict(&mut input.t, &input.env, &Context::LIVE, n) {
                found.push(op);
            }
        }
        found
    }

    fn except(excluded: &[&str]) -> Vec<&'static str> {
        OPERATIONS.into_iter().filter(|op| !excluded.contains(op)).collect()
    }

    /// Declaration `text` with `edit` applied, installed without a check.
    fn replace(input: &mut Input, text: &str, edit: impl FnOnce(&mut Terms, &mut crate::env::Decl)) {
        let n = input.env.name_map()[text];
        let mut decl = (*input.env.decls()[&n]).clone();
        edit(&mut input.t, &mut decl);
        input.env.decls_mut().insert(n, Arc::new(decl));
    }

    /// `decl`'s value replaced by `fun xs => body` over the binders of its type.
    fn constant_body(t: &mut Terms, decl: &mut crate::env::Decl, body: Expr) {
        let mut domains = Vec::new();
        let mut ty = decl.ty;
        while let crate::term::NodeView::Pi(d, b) = t.view_node(ty) {
            domains.push(d);
            ty = b;
        }
        let mut value = body;
        while let Some(d) = domains.pop() {
            value = t.node(Node::Lam(d, value));
        }
        let Kind::Definition { hints, .. } = decl.kind else { panic!("not a definition") };
        decl.kind = Kind::Definition { value, hints };
    }

    #[test]
    fn every_operation_of_lean_init_is_native() {
        let mut input = init();
        assert_eq!(native(&mut input), OPERATIONS);
        let nodes = input.t.node_len();
        native(&mut input);
        assert_eq!(input.t.node_len(), nodes, "the schema terms are removed");
    }

    /// A verdict records those of the operations its schemas build on, and is not checked again.
    #[test]
    fn a_verdict_records_its_dependencies() {
        let mut input = init();
        let mut verdicts = FxHashMap::default();
        let land = input.env.name_map()["Nat.land"];
        assert!(authorized(&mut input.t, &input.env, &Context::LIVE, &mut verdicts, land));
        let mut recorded: Vec<String> =
            verdicts.iter().map(|(&n, &v)| { assert!(v); input.env.names()[n as usize].to_string() }).collect();
        recorded.sort();
        assert_eq!(recorded, ["Nat.add", "Nat.beq", "Nat.ble", "Nat.div", "Nat.land", "Nat.mod", "Nat.sub"]);
        verdicts.insert(land, false);
        assert!(!authorized(&mut input.t, &input.env, &Context::LIVE, &mut verdicts, land));
    }

    /// `Nat.add x y := x` fails its schemas, and so does every operation whose schemas build on it or whose
    /// definition counts with `+ 1`: all but subtraction and the comparisons.
    #[test]
    fn a_wrong_addition_is_native_nowhere() {
        let mut input = init();
        replace(&mut input, "Nat.add", |t, d| {
            let x = t.node(Node::Bound(1));
            constant_body(t, d, x)
        });
        assert_eq!(native(&mut input), ["sub", "beq", "ble"]);
    }

    /// A `Nat.div.go` that always gives `0` fails `Nat.div`'s schemas; `Nat.mod`'s recursion is its own.
    #[test]
    fn a_tampered_fuel_recursion_is_not_native() {
        let mut input = init();
        replace(&mut input, "Nat.div.go", |t, d| {
            let zero = t.node(Node::Nat(Arc::new(0u32.into())));
            constant_body(t, d, zero)
        });
        assert_eq!(native(&mut input), except(&["div", "land", "lor", "xor", "shiftRight"]));
    }

    /// `Nat.gcd x y := Nat.gcd._unary ⟨x, x⟩` fails `Nat.gcd`'s schemas.
    #[test]
    fn a_tampered_well_founded_recursion_is_not_native() {
        let mut input = init();
        replace(&mut input, "Nat.gcd", |t, d| {
            let Kind::Definition { value, hints } = d.kind else { panic!() };
            let crate::term::NodeView::Lam(a, inner) = t.view_node(value) else { panic!() };
            let crate::term::NodeView::Lam(b, body) = t.view_node(inner) else { panic!() };
            let crate::term::NodeView::App(unary, pair) = t.view_node(body) else { panic!() };
            let (mk, args) = t.spine(pair);
            let args: Vec<Expr> = args.to_vec();
            let x = t.node(Node::Bound(1));
            let pair = t.apps(mk, &[args[0], args[1], args[2], x]);
            let body = t.node(Node::App(unary, pair));
            let inner = t.node(Node::Lam(b, body));
            let value = t.node(Node::Lam(a, inner));
            d.kind = Kind::Definition { value, hints };
        });
        assert_eq!(native(&mut input), except(&["gcd"]));
    }

    /// Declare the inductive type `name : ty` with `params` parameters and constructors `(suffix, type, fields)`.
    fn block(input: &mut Input, name: &str, params: u32, ty: crate::term::Expr, ctors: &[(&str, crate::term::Expr, u32)]) -> crate::check::Result<()> {
        use crate::declaration::{Constructor, Declaration, Inductive, InductiveBlock, Signature};
        let name = input.env.name(name);
        let constructors = ctors
            .iter()
            .map(|&(c, ty, fields)| {
                let c = input.env.str_name(name, c);
                Constructor { signature: Signature { name: c, params: vec![], ty }, fields, unsafe_: false }
            })
            .collect();
        input.declare(Declaration::Inductive(InductiveBlock {
            params,
            types: vec![Inductive { signature: Signature { name, params: vec![], ty }, indices: 0, constructors, unsafe_: false }],
        }))?;
        input.flush()
    }

    fn schema_checks() -> usize {
        VERIFICATIONS.with(std::cell::Cell::get)
    }

    /// Only a package's front checks schemas, on the declarations installed before the package. A block that
    /// declares `List`, an engine-known spelling, takes its later stages' stores under a whole `Known` its front did
    /// not have: they keep only an equal-`Known` base's verdicts (here none) and check no schemas.
    #[test]
    fn a_package_checks_schemas_only_at_its_front() {
        use crate::term::Node;
        let mut input = init();
        let store = input.take_package_store();
        input.return_package_verdicts(store);
        let front = input.package_verdicts.0;
        assert_eq!(input.package_verdicts.1.len(), OPERATIONS.len());
        VERIFICATIONS.with(|c| c.set(0));
        let one = input.t.succ(0);
        let type_ = input.t.node(Node::Sort(one));
        let list = input.env.name("List");
        let lt = input.t.constant(list, &[]);
        let cons = input.t.node(Node::Pi(lt, lt));
        block(&mut input, "List", 0, type_, &[("nil", lt, 0), ("cons", cons, 1)]).unwrap();
        assert_eq!(schema_checks(), 0);
        assert_ne!(input.package_verdicts.0, front);
        assert_eq!(input.package_verdicts.0.list, Some(list));
        assert!(input.package_verdicts.1.is_empty());
    }

    /// A block that declares no engine-known spelling keeps its front's verdicts through its stages, the nested pass
    /// whose declarations are restored and the recursor rules included, and checks no schemas after its front.
    #[test]
    fn a_block_without_a_spelling_keeps_its_fronts_verdicts() {
        use crate::term::Node;
        let mut input = init();
        let one = input.t.succ(0);
        let type_ = input.t.node(Node::Sort(one));
        let family = input.t.node(Node::Pi(type_, type_));
        let boxed = input.env.name("Box");
        let bf = input.t.constant(boxed, &[]);
        let b0 = input.t.node(Node::Bound(0));
        let b1 = input.t.node(Node::Bound(1));
        let box_b1 = input.t.app(bf, b1);
        let field = input.t.node(Node::Pi(b0, box_b1));
        let mk = input.t.node(Node::Pi(type_, field));
        block(&mut input, "Box", 1, family, &[("mk", mk, 1)]).unwrap();
        let store = input.take_package_store();
        input.return_package_verdicts(store);
        let (front_known, front) = (input.package_verdicts.0, input.package_verdicts.1.clone());
        assert_eq!(front.len(), OPERATIONS.len());
        VERIFICATIONS.with(|c| c.set(0));
        let tree = input.env.name("Tree");
        let tt = input.t.constant(tree, &[]);
        let children = input.t.app(bf, tt);
        let node = input.t.node(Node::Pi(children, tt));
        block(&mut input, "Tree", 0, type_, &[("leaf", tt, 0), ("node", node, 1)]).unwrap();
        assert_eq!(schema_checks(), 0);
        assert_eq!(input.package_verdicts.0, front_known);
        assert_eq!(input.package_verdicts.1, front);
    }

    /// `Nat.mod` is named in Init well before its definition, with inductive types checked in between: those checks
    /// record no verdict for it, and every operation is native in the store of inductive checks once declared.
    #[test]
    fn a_spelling_named_before_its_declaration_gets_no_early_verdict() {
        let mut input = init();
        let store = input.take_package_store();
        input.return_package_verdicts(store);
        for op in OPERATIONS {
            let n = input.env.name_map()[format!("Nat.{op}").as_str()];
            assert_eq!(input.package_verdicts.1.get(&n), Some(&true), "Nat.{op}");
        }
    }

    /// An unsafe or partial helper is not unfolded by the schema check: an unsafe `Nat.add._f` takes every
    /// operation that adds, a partial `Nat.modCore.go` takes `Nat.mod` too.
    #[test]
    fn unsafe_or_partial_helpers_are_not_native() {
        let mut input = init();
        replace(&mut input, "Nat.add._f", |_, d| d.unsafe_ = true);
        replace(&mut input, "Nat.modCore.go", |_, d| d.partial = true);
        assert_eq!(native(&mut input), ["sub", "beq", "ble"]);
    }

    /// The library lemmas the definitions' private proofs use are not consulted: a root without them has every
    /// operation. (`Nat.bitwise_rec_lemma` is referenced directly by `Nat.bitwise._unary` in Lean 4.37, not behind a
    /// private `_proof_1` wrapper, so it is tested separately below.)
    #[test]
    fn library_lemmas_are_not_needed() {
        let mut input = init();
        for text in ["Nat.mod_lt", "Nat.zero_lt_of_ne_zero", "Nat.lt_of_lt_of_le", "Nat.le_of_lt_succ"] {
            if let Some(&n) = input.env.name_map().get(text) {
                input.env.decls_mut().remove(&n);
            }
        }
        assert_eq!(native(&mut input), OPERATIONS);
    }

    /// In Lean 4.37, `Nat.bitwise._unary` references `Nat.bitwise_rec_lemma` directly with two arguments `(n, h)` and
    /// emits no private `_proof_1`; `Nat.land`, `Nat.lor`, and `Nat.xor` authorize directly via that lemma.
    #[test]
    fn bitwise_authorizes_via_direct_two_argument_proof() {
        let mut input = init();
        assert!((0..input.env.names().len()).all(|i| !input.env.names()[i].ends_with("Nat.bitwise._unary._proof_1")));
        assert!(input.env.name_map().get("Nat.bitwise_rec_lemma").is_some());
        for op in ["Nat.land", "Nat.lor", "Nat.xor"] {
            let n = input.env.name_map()[op];
            assert!(verdict(&mut input.t, &input.env, &Context::LIVE, n), "{op}");
        }
    }

    /// Without `Nat.bitwise_rec_lemma`, `Nat.land`, `Nat.lor`, and `Nat.xor` do not authorize.
    #[test]
    fn missing_bitwise_rec_lemma_disables_bitwise_ops() {
        let mut input = init();
        let n = input.env.name_map()["Nat.bitwise_rec_lemma"];
        input.env.decls_mut().remove(&n);
        assert_eq!(native(&mut input), except(&["land", "lor", "xor"]));
    }

    /// A mistyped `Nat.bitwise_rec_lemma` fails the descent schema and disables `Nat.land`, `Nat.lor`, and `Nat.xor`.
    #[test]
    fn mistyped_bitwise_rec_lemma_disables_bitwise_ops() {
        let mut input = init();
        replace(&mut input, "Nat.bitwise_rec_lemma", |t, d| {
            // Keep `(n : Nat) (h : ¬(n = 0))` binders, replace the descent conclusion with `Nat`.
            let crate::term::NodeView::Pi(n_ty, rest) = t.view_node(d.ty) else { panic!() };
            let crate::term::NodeView::Pi(h_ty, _) = t.view_node(rest) else { panic!() };
            let inner = t.node(Node::Pi(h_ty, n_ty));
            d.ty = t.node(Node::Pi(n_ty, inner));
        });
        assert_eq!(native(&mut input), except(&["land", "lor", "xor"]));
    }

    /// Without `Bool`, the operations whose schemas involve no boolean stay native.
    #[test]
    fn a_root_without_bool_keeps_the_numeric_operations() {
        let mut input = init();
        let n = input.env.name_map()["Bool.true"];
        input.env.decls_mut().remove(&n);
        assert_eq!(native(&mut input), ["add", "sub", "mul", "pow", "shiftLeft"]);
    }

    #[test]
    fn spellings_drop_copies_and_private_prefixes() {
        let mut env = Environment::new();
        let name = |env: &mut Environment, parts: &[&str]| {
            let mut n = 0;
            for part in parts {
                n = match part.parse::<u32>() {
                    Ok(k) => env.num_name(n, k.into()),
                    Err(_) => env.str_name(n, part),
                };
            }
            n
        };
        let copy = name(&mut env, &["Nat", "add", "_leap_copy", "1", "_f", "_leap_copy", "2"]);
        assert_eq!(spelling(&env, copy), "Nat.add._f");
        let private = name(&mut env, &["_private", "Init", "Data", "Nat", "Gcd", "0", "Nat", "gcd", "_unary", "_proof_1"]);
        assert_eq!(spelling(&env, private), "Nat.gcd._unary._proof_1");
        let numbered = name(&mut env, &["x", "3"]);
        assert_eq!(spelling(&env, numbered), "x.3");
    }

    #[test]
    fn arbitrary_right_shift_uses_word_and_bit_parts() {
        use num_traits::Zero;
        let value = BigUint::new(vec![0x12345678, 0x9abcdef0, 0x87654321, 1]);
        // All counts use the same digit algorithm, including nonzero results
        // and whole-word boundaries.
        for count in [0usize, 1, 7, 31, 32, 33, 63, 64, 65, 95, 96, 97, 127, 128, 200] {
            assert_eq!(shift_right(value.clone(), &count.into()), &value >> count);
        }
        let huge = BigUint::from(1u32) << 128usize;
        assert_eq!(shift_right(value, &huge), BigUint::zero());
    }
}
