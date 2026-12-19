mod tests {
    use super::*;
    use std::sync::Arc;

    /// Identities are given in increasing order and never again, and none is given once the counter is exhausted.
    #[test]
    fn checkpoint_identities_are_never_given_twice() {
        let counter = std::sync::atomic::AtomicU64::new(u64::MAX - 2);
        assert_eq!(next_checkpoint(&counter), Some(u64::MAX - 1));
        assert_eq!(next_checkpoint(&counter), Some(u64::MAX));
        assert_eq!(next_checkpoint(&counter), None);
        assert_eq!(next_checkpoint(&counter), None);
    }

    /// A checkpoint's token stops being the input's once it closes, also when another checkpoint opens in its place.
    #[test]
    fn a_closed_checkpoint_stays_closed() {
        let mut i = Input::new(NonZeroUsize::MIN);
        let first = i.checkpoint().unwrap();
        i.commit_checkpoint(&first).unwrap();
        let second = i.checkpoint().unwrap();
        assert!(i.commit_checkpoint(&first).is_err());
        assert!(i.rollback(first).is_err());
        i.commit_checkpoint(&second).unwrap();
    }
    use crate::declaration::{
        Constructor, Declaration, Inductive, InductiveBlock, Safety, Signature,
    };
    use std::num::NonZeroUsize;

    fn input() -> Input {
        Input::new(NonZeroUsize::new(2).unwrap())
    }
    fn definition(name: Name, ty: Expr, value: Expr) -> Declaration {
        Declaration::Definition {
            signature: Signature {
                name,
                params: vec![],
                ty,
            },
            value,
            hints: Hints::Abbrev,
            safety: Safety::Safe,
        }
    }

    #[test]
    fn rollback_preserves_free_names_with_retained_generation_scratch() {
        let mut i = input();
        let one = i.t.succ(0);
        let ty = i.t.node(Node::Sort(one));
        let prop = i.t.node(Node::Sort(0));
        let name = i.env.name("Box");
        let ctor = i.env.str_name(name, "mk");
        let former = i.t.constant(name, &[]);
        let ctor_ty = i.t.node(Node::Pi(prop, former));
        i.declare(Declaration::Inductive(InductiveBlock {
            params: 0,
            types: vec![Inductive {
                signature: Signature { name, params: vec![], ty },
                indices: 0,
                constructors: vec![Constructor {
                    signature: Signature { name: ctor, params: vec![], ty: ctor_ty },
                    fields: 1,
                    unsafe_: false,
                }],
                unsafe_: false,
            }],
        })).unwrap();
        i.flush().unwrap();
        let (old, var) = (0..i.t.node_len()).find_map(|index| {
            match i.t.view_node(index as u32) {
                crate::term::NodeView::Free(var) => Some((index, var)),
                _ => None,
            }
        }).expect("constructor checking retains opened local syntax");
        let saved = i.t.checkpoint();
        let checkpoint = i.checkpoint().unwrap();
        i.rollback(checkpoint).unwrap();
        assert_eq!(i.t.checkpoint(), saved);
        assert!(matches!(i.t.view_node(old as u32), crate::term::NodeView::Free(found) if found == var));
        assert_eq!(i.t.free_names.get(&(var, 0, 0)), Some(old as u32));
        let fresh = i.t.node(Node::Free(var));
        assert_eq!(fresh as usize, old);
        assert_eq!(i.t.checkpoint(), saved);
        assert!(matches!(i.t.view_node(old as u32), crate::term::NodeView::Free(found) if found == var));
        assert!(matches!(i.t.view_node(fresh), crate::term::NodeView::Free(found) if found == var));
        assert!(i.env.get(name).is_ok() && i.env.get(ctor).is_ok());
    }

    #[test]
    fn nested_rollback_retains_only_prefix_free_names() {
        let mut i = input();
        let retained = i.t.free_variable(100).unwrap();
        let outer = i.checkpoint().unwrap();
        let outer_local = i.t.free_variable(1).unwrap();
        let inner = i.checkpoint().unwrap();
        let inner_local = i.t.free_variable(2).unwrap();
        i.commit_checkpoint(&inner).unwrap();
        i.rollback(outer).unwrap();
        assert_eq!(i.t.free_variable(100).unwrap(), retained);
        assert_eq!(i.t.node_len(), 1);
        assert_eq!(i.t.free_names.get(&(1, 0, 0)), None);
        assert_eq!(i.t.free_names.get(&(2, 0, 0)), None);
        assert_eq!(i.t.free_variable(3).unwrap(), outer_local);
        assert_eq!(i.t.free_variable(2).unwrap(), inner_local);
        assert!(matches!(i.t.view_node(inner_local), crate::term::NodeView::Free(2)));
    }

    #[test]
    fn failed_flush_requires_rollback_and_preserves_earlier_handles() {
        let mut i = input();
        let name = i.env.name("D");
        let one = i.t.succ(0);
        let ty = i.t.node(Node::Sort(one));
        let prop = i.t.node(Node::Sort(0));
        let prefix = (i.t.checkpoint(), i.env.names().len());
        let cp = i.checkpoint().unwrap();
        i.declare(definition(name, prop, prop)).unwrap();
        assert!(i.env.get(name).is_ok(), "queueing installs the candidate");
        assert!(i.flush().is_err());
        assert!(
            i.commit_checkpoint(&cp).is_err(),
            "a second flush cannot accept a failed batch"
        );
        assert!(i.declare(definition(name, ty, prop)).is_err());
        i.env.name("speculative.name");
        i.t.succ(one);
        i.t.app(prop, prop);
        i.rollback(cp).unwrap();
        assert_eq!((i.t.checkpoint(), i.env.names().len()), prefix);
        assert_eq!(i.env.name("D"), name);
        assert_eq!(i.t.succ(0), one);
        assert_eq!(i.t.node(Node::Sort(one)), ty);
        assert_eq!(i.t.node(Node::Sort(0)), prop);
        assert!(i.env.get(name).is_err());
        assert!(i.jobs.is_empty() && i.stores.is_empty());
        let cp = i.checkpoint().unwrap();
        i.declare(definition(name, ty, prop)).unwrap();
        i.commit_checkpoint(&cp).unwrap();
        assert_eq!(i.count, 1);
        assert!(i.env.get(name).is_ok());
    }

    #[test]
    fn failed_checkpoint_after_flush_preserves_the_checked_prefix() {
        let mut i = input();
        let name = i.env.name("CheckedPrefix");
        let one = i.t.succ(0);
        let ty = i.t.node(Node::Sort(one));
        let prop = i.t.node(Node::Sort(0));
        i.declare(definition(name, ty, prop)).unwrap();
        assert_eq!(i.jobs.len(), 1);
        let prefix = (i.t.checkpoint(), i.env.names().len(), i.count);
        // A save of the declarations, held across the checkpoint outside any guard.
        let shared = i.env.save_decls();
        let label = i.env.decls_label();

        let error = i.checkpoint().err().expect("shared declaration map");
        assert_eq!(error.to_string(), "checkpoint requires exclusive environment maps");
        assert!(i.jobs.is_empty());
        assert!(i.transaction.is_none());
        assert!(!i.transaction_failed);
        assert_eq!((i.t.checkpoint(), i.env.names().len(), i.count), prefix);
        // The refused checkpoint neither wrote nor copied the declarations.
        assert_eq!(i.env.decls_label(), label);
        i.env.discard_decls(shared);

        let checkpoint = i.checkpoint().unwrap();
        let next = i.env.name("UsesCheckedPrefix");
        let previous = i.t.constant(name, &[]);
        i.declare(definition(next, ty, previous)).unwrap();
        i.commit_checkpoint(&checkpoint).unwrap();
        assert!(i.env.get(next).is_ok());
    }

    #[test]
    fn rollback_removes_partial_inductives_and_generated_recursors() {
        let mut i = input();
        let one = i.t.succ(0);
        let ty = i.t.node(Node::Sort(one));
        let names = i.env.names().len();
        let terms = i.t.checkpoint();
        let cp = i.checkpoint().unwrap();
        let n = i.env.name("N");
        let z = i.env.str_name(n, "z");
        let nt = i.t.constant(n, &[]);
        let block = InductiveBlock {
            params: 0,
            types: vec![Inductive {
                signature: Signature {
                    name: n,
                    params: vec![],
                    ty,
                },
                indices: 0,
                constructors: vec![Constructor {
                    signature: Signature {
                        name: z,
                        params: vec![],
                        ty: nt,
                    },
                    fields: 0,
                    unsafe_: false,
                }],
                unsafe_: false,
            }],
        };
        i.declare(Declaration::Inductive(block)).unwrap();
        let bad = i.env.name("Bad");
        let ty = i.t.app(ty, ty); // Closed, but applying a sort fails at flush.
        i.declare(Declaration::Axiom {
            signature: Signature { name: bad, params: vec![], ty }, unsafe_: false,
        }).unwrap();
        assert!(i.flush().is_err());
        assert!(i.env.get(n).is_ok() && i.env.get(z).is_ok());
        assert!(i.env.get(i.env.name_map()["N.rec"]).is_ok());
        i.rollback(cp).unwrap();
        assert_eq!(i.env.names().len(), names);
        assert_eq!(i.t.checkpoint(), terms);
        assert_eq!(i.env.decls().len(), 0);
        assert!(i.env.name_map().get("N").is_none());
    }

    #[test]
    fn rollback_discards_queued_jobs_without_spawning_workers() {
        let mut i = input();
        let sort = i.t.node(Node::Sort(0));
        let bad = i.t.app(sort, sort);
        let terms = i.t.checkpoint();
        let cp = i.checkpoint().unwrap();
        for n in 0..64 {
            let name = i.env.name(&format!("D{n}"));
            i.declare(Declaration::Axiom {
                signature: Signature {
                    name,
                    params: vec![],
                    ty: bad,
                },
                unsafe_: false,
            })
            .unwrap();
        }
        assert!(!i.jobs.is_empty() && !i.t.leased() && !i.env.held());
        i.rollback(cp).unwrap();
        assert!(i.jobs.is_empty() && !i.t.leased() && !i.env.held());
        assert_eq!(i.env.decls().len(), 0);
        assert_eq!(i.count, 0);
        assert_eq!(i.t.checkpoint(), terms);
    }

    #[test]
    fn rollback_restores_dependency_marks_and_ndjson_indices() {
        let mut i = input();
        let missing = i.env.name("Missing");
        let ty = i.t.constant(missing, &[]);
        let d = i.env.name("D");
        for _ in 0..2 {
            let cp = i.checkpoint().unwrap();
            let error = i
                .declare(Declaration::Axiom {
                    signature: Signature {
                        name: d,
                        params: vec![],
                        ty,
                    },
                    unsafe_: false,
                })
                .unwrap_err();
            assert!(error.to_string().contains("unknown constant"));
            i.rollback(cp).unwrap();
        }
        i.names.insert(Index::Small(5), 50);
        let cp = i.checkpoint().unwrap();
        i.names.insert(Index::Small(0), 99);
        for n in 1..=5 {
            i.names.insert(Index::Small(n), n as u32);
        }
        i.names.insert(Index::Small(5), 55);
        i.names.insert(Index::Small(100), 100);
        i.rollback(cp).unwrap();
        assert_eq!(i.names.dense_values(), vec![0]);
        assert_eq!(i.names.sparse.len(), 1);
        assert_eq!(i.names.get(&Index::Small(5)), Some(50));
    }

    #[test]
    fn nested_commit_remains_covered_by_outer_rollback() {
        let mut i = input();
        let one = i.t.succ(0);
        let ty = i.t.node(Node::Sort(one));
        let prop = i.t.node(Node::Sort(0));
        let prefix = (i.t.checkpoint(), i.env.names().len(), i.dependencies.values());
        i.names.insert(Index::Small(9), 90);
        let outer = i.checkpoint().unwrap();
        let a = i.env.name("A");
        i.declare(definition(a, ty, prop)).unwrap();
        i.names.insert(Index::Small(1), 10);
        let inner = i.checkpoint().unwrap();
        assert!(i.commit_checkpoint(&outer).is_err(), "tokens close innermost first");
        let b = i.env.name("B");
        let at = i.t.constant(a, &[]);
        i.declare(definition(b, ty, at)).unwrap();
        i.names.insert(Index::Small(1), 11);
        i.names.insert(Index::Small(9), 99);
        i.levels.insert(Index::Small(0), 50);
        i.exprs.insert(Index::Small(0), prop);
        i.commit_checkpoint(&inner).unwrap();
        assert!(i.commit_checkpoint(&inner).is_err(), "closed tokens cannot be reused");
        assert_eq!(i.count, 2);
        assert!(i.env.get(a).is_ok() && i.env.get(b).is_ok());
        i.rollback(outer).unwrap();
        assert_eq!((i.t.checkpoint(), i.env.names().len(), i.dependencies.values()), prefix);
        assert_eq!(i.count, 0);
        assert_eq!(i.env.decls().len(), 0);
        assert_eq!(i.names.dense_values(), vec![0]);
        assert_eq!(i.names.get(&Index::Small(9)), Some(90));
        assert_eq!(i.levels.dense_values(), vec![0]);
        assert_eq!(i.exprs.len(), 0);
        assert!(i.transaction.is_none());
    }

    #[test]
    fn inner_rollback_restores_its_prefix_and_outer_continues() {
        let mut i = input();
        let one = i.t.succ(0);
        let ty = i.t.node(Node::Sort(one));
        let prop = i.t.node(Node::Sort(0));
        let outer = i.checkpoint().unwrap();
        let a = i.env.name("A");
        i.declare(definition(a, ty, prop)).unwrap();
        i.names.insert(Index::Small(1), 10);
        let inner = i.checkpoint().unwrap();
        let prefix = (i.t.checkpoint(), i.env.names().len(), i.dependencies.values());
        let b = i.env.name("B");
        i.declare(definition(b, ty, prop)).unwrap();
        i.names.insert(Index::Small(1), 11);
        i.names.insert(Index::Small(2), 20);
        i.rollback(inner).unwrap();
        assert_eq!((i.t.checkpoint(), i.env.names().len(), i.dependencies.values()), prefix);
        assert_eq!(i.names.dense_values(), vec![0, 10]);
        assert!(i.env.name_map().get("B").is_none());
        let c = i.env.name("C");
        i.declare(definition(c, ty, prop)).unwrap();
        i.commit_checkpoint(&outer).unwrap();
        assert_eq!(i.count, 2);
        assert!(i.env.get(a).is_ok() && i.env.get(c).is_ok());
        assert!(i.transaction.is_none());
    }

    #[test]
    fn inner_failure_requires_inner_rollback_before_outer_can_continue() {
        let mut i = input();
        let one = i.t.succ(0);
        let ty = i.t.node(Node::Sort(one));
        let prop = i.t.node(Node::Sort(0));
        let outer = i.checkpoint().unwrap();
        let a = i.env.name("A");
        i.declare(definition(a, ty, prop)).unwrap();
        let inner = i.checkpoint().unwrap();
        let bad = i.env.name("Bad");
        i.declare(definition(bad, prop, prop)).unwrap();
        let error = i.flush().unwrap_err();
        let displayed = error.to_string();
        assert!(i.checkpoint().is_err());
        assert!(i.commit_checkpoint(&inner).is_err());
        assert!(i.commit_checkpoint(&outer).is_err());
        i.rollback(inner).unwrap();
        assert_eq!(error.to_string(), displayed, "diagnostics own their read-back syntax");
        assert!(i.jobs.is_empty() && i.stores.is_empty());
        assert!(i.env.get(a).is_ok());
        assert!(i.env.name_map().get("Bad").is_none());
        let c = i.env.name("C");
        i.declare(definition(c, ty, prop)).unwrap();
        i.commit_checkpoint(&outer).unwrap();
        assert_eq!(i.count, 2);
    }

    #[test]
    fn inductive_and_query_inner_transactions_do_not_commit_the_module() {
        let mut i = input();
        let one = i.t.succ(0);
        let ty = i.t.node(Node::Sort(one));
        let prop = i.t.node(Node::Sort(0));
        let prefix = (i.t.checkpoint(), i.env.names().len());
        let module = i.checkpoint().unwrap();
        let a = i.env.name("A");
        i.declare(definition(a, ty, prop)).unwrap();
        let block = i.checkpoint().unwrap();
        let n = i.env.name("N");
        let ctor = i.env.str_name(n, "mk");
        let nt = i.t.constant(n, &[]);
        i.declare(Declaration::Inductive(InductiveBlock {
            params: 0,
            types: vec![Inductive {
                signature: Signature { name: n, params: vec![], ty },
                indices: 0,
                constructors: vec![Constructor {
                    signature: Signature { name: ctor, params: vec![], ty: nt },
                    fields: 0,
                    unsafe_: false,
                }],
                unsafe_: false,
            }],
        })).unwrap();
        i.commit_checkpoint(&block).unwrap();
        let query = i.checkpoint().unwrap();
        let mut checker = crate::check::Checker::new(
            crate::limits::Config::DEFAULT,
            std::mem::take(&mut i.t), &i.env, &crate::synthetic::Context::LIVE, Store::default(), vec![],
        );
        checker.infer(nt, true).unwrap();
        (i.t, _) = checker.into_parts();
        i.commit_checkpoint(&query).unwrap();
        assert!(i.env.get(n).is_ok() && i.env.get(ctor).is_ok());
        assert!(i.env.get(i.env.name_map()["N.rec"]).is_ok());
        i.rollback(module).unwrap();
        assert_eq!((i.t.checkpoint(), i.env.names().len()), prefix);
        assert_eq!(i.count, 0);
        assert_eq!(i.env.decls().len(), 0);
    }

    #[test]
    fn rollback_clears_literal_marks_when_temporary_support_disappears() {
        let mut i = input();
        let nat = i.env.str_name(0, "Nat");
        let zero = i.env.str_name(nat, "zero");
        let succ = i.env.str_name(nat, "succ");
        let names = [nat, zero, succ];
        let literal = i.t.node(Node::Nat(Arc::new(0u32.into())));
        let prop = i.t.node(Node::Sort(0));
        let one = i.t.succ(0);
        let type0 = i.t.node(Node::Sort(one));
        let nat_t = i.t.constant(nat, &[]);
        let succ_t = i.t.node(Node::Pi(nat_t, nat_t));
        i.check_dependencies(prop).unwrap();
        assert!((literal as usize) < i.dependencies.len());
        assert!(!i.dependencies.get(literal as usize));

        let checkpoint = i.checkpoint().unwrap();
        i.declare(Declaration::Inductive(InductiveBlock {
            params: 0,
            types: vec![Inductive {
                signature: Signature { name: nat, params: vec![], ty: type0 },
                indices: 0,
                constructors: vec![
                    Constructor { signature: Signature { name: zero, params: vec![], ty: nat_t }, fields: 0, unsafe_: false },
                    Constructor { signature: Signature { name: succ, params: vec![], ty: succ_t }, fields: 1, unsafe_: false },
                ],
                unsafe_: false,
            }],
        })).unwrap();
        i.check_dependencies(literal).unwrap();
        assert!(i.dependencies.get(literal as usize));
        i.rollback(checkpoint).unwrap();
        assert!(!i.dependencies.get(literal as usize));
        for name in names {
            assert!(i.env.get(name).is_err());
        }
        let error = i.check_dependencies(literal).unwrap_err();
        assert!(error.to_string().contains("Nat"), "{error}");
    }
}
