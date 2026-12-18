mod tests {
    use super::*;

    #[test]
    fn other_preserves_lean_payload_with_cli_context_after_import() {
        let env = Environment::new();
        let mut terms = Terms::new();
        let mut error = Error::from("invalid declaration");
        error.attach(&terms, &env);
        error = error.context("bad").context("line 7");
        error.import(&mut terms);
        assert!(
            matches!(error.exception(), KernelException::Other(message) if message == "invalid declaration")
        );
        assert_eq!(error.to_string(), "line 7: bad: invalid declaration");
    }

    #[test]
    fn worker_diagnostics_reintern_expression_and_universe_suffixes() {
        let mut env = Environment::new();
        let name = env.name("f");
        let mut input = Terms::new();
        let prop = input.node(Node::Sort(0));
        input.freeze();
        let (mut worker, lease) = input.fork_leased();
        let one = worker.succ(0);
        let ty = worker.node(Node::Sort(one));
        let function = worker.constant(name, &[one]);
        let app = worker.app(function, prop);
        let fn_type = worker.node(Node::Pi(ty, ty));
        // The parser reuses both kinds of worker-private ids for other syntax.
        let parameter = env.name("u");
        let parameter = input.level(Univ::Param(parameter));
        assert_eq!(parameter, one);
        let collision = input.node(Node::Free(77));
        assert_eq!(collision, ty);
        let mut error = Error::structured(
            KernelException::AppTypeMismatch {
                lctx: LocalContext {
                    locals: vec![LocalDeclaration {
                        index: 0,
                        ty,
                        value: Some(prop),
                        binder: Some(fn_type),
                        binder_origin: Some((name, 1)),
                    }],
                    bound: vec![],
                },
                app,
                fn_type,
                arg_type: ty,
            },
            "application type mismatch",
        );
        error = error.with_provisional_constants(
            vec![Signature { name, params: vec![parameter], ty }], &worker, &env);
        drop(worker);
        input.retire(lease);
        error.import(&mut input);
        let KernelException::AppTypeMismatch {
            lctx,
            app,
            fn_type,
            arg_type,
        } = error.exception()
        else {
            unreachable!()
        };
        assert_ne!(*arg_type, collision);
        assert_eq!(input.unpack(collision), Node::Free(77));
        let Node::Sort(level) = input.unpack(*arg_type) else {
            panic!("read-back type")
        };
        assert_eq!(input.u.levels[level as usize], Univ::Succ(0));
        assert_eq!(lctx.locals[0].ty, *arg_type);
        assert_eq!(lctx.locals[0].binder, Some(*fn_type));
        assert_eq!(lctx.locals[0].binder_origin, Some((name, 1)));
        let provisional = error.provisional_constants();
        assert_eq!(provisional.len(), 1);
        assert_eq!(provisional[0].name, name);
        assert_eq!(provisional[0].params, [parameter]);
        assert_eq!(provisional[0].ty, *arg_type);
        assert_eq!(
            input.unpack(*fn_type),
            Node::Pi(*arg_type, *arg_type)
        );
        let Node::App(function, arg) = input.unpack(*app) else {
            panic!("application")
        };
        assert_eq!(arg, prop);
        assert!(
            matches!(input.unpack(function), Node::Const(n, us) if n == name && us.as_ref() == [level])
        );
    }
}
