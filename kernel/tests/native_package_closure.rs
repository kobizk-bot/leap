include!("../src/main.rs");

#[test]
fn zero_field_pprod_rejects_native_packages() {
    use std::{num::NonZeroUsize, sync::Arc};
    use term::Node;

    const OPERATIONS: [&str; 14] = [
        "add", "sub", "mul", "pow", "div", "mod", "gcd", "beq", "ble", "land", "lor",
        "xor", "shiftLeft", "shiftRight",
    ];
    let mut fixture = parse::Input::new(NonZeroUsize::MIN);
    fixture
        .read(
            crate::fixtures::text!("verification/counterexamples/partial-package-projection").as_bytes(),
            None,
        )
        .unwrap();
    let family = fixture.env.name_map()["PProd"];
    assert!(!native::verdict(&mut fixture.t, &fixture.env, &crate::synthetic::Context::LIVE, family));

    {
        let source = crate::fixtures::text!("tests/nat-init");
        let mut input = parse::Input::new(NonZeroUsize::MIN);
        input.read(source.as_bytes(), None).unwrap();
        for operation in OPERATIONS {
            let name = input.env.name_map()[format!("Nat.{operation}").as_str()];
            assert!(native::verdict(&mut input.t, &input.env, &crate::synthetic::Context::LIVE, name), "Nat.{operation}");
        }

        let family = input.env.name_map()["PProd"];
        let constructor = input.env.name_map()["PProd.mk"];
        let mut declaration = (*input.env.decls()[&constructor]).clone();
        let Node::Pi(alpha, tail) = input.t.unpack(declaration.ty) else {
            panic!("PProd.mk lacks its first parameter");
        };
        let Node::Pi(beta, _) = input.t.unpack(tail) else {
            panic!("PProd.mk lacks its second parameter");
        };
        let levels = input.t.param_levels(&declaration.params);
        let head = input.t.node(Node::Const(family, levels.into()));
        let a = input.t.node(Node::Bound(1));
        let b = input.t.node(Node::Bound(0));
        let result = input.t.apps(head, &[a, b]);
        let tail = input.t.node(Node::Pi(beta, result));
        declaration.ty = input.t.node(Node::Pi(alpha, tail));
        declaration.kind = env::Kind::Constructor {
            induct: family,
            params: 2,
            fields: 0,
        };
        input.env.decls_mut().insert(constructor, Arc::new(declaration));

        assert!(!native::verdict(&mut input.t, &input.env, &crate::synthetic::Context::LIVE, family));
        for operation in OPERATIONS {
            let name = input.env.name_map()[format!("Nat.{operation}").as_str()];
            assert!(
                !native::verdict(&mut input.t, &input.env, &crate::synthetic::Context::LIVE, name),
                "Nat.{operation} authorized with zero-field PProd.mk"
            );
        }
    }
}
