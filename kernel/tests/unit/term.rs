impl Terms {
    pub(crate) fn import_node(&mut self, n: Node) -> Expr {
        self.import_node_with_hints(n, true)
    }

    /// Append an imported application or binder whose children are stored,
    /// with the metadata `import_node` computes for it. Unlike leaves, such
    /// nodes are not shared with equal ones.
    #[inline(always)]
    pub(crate) fn import_compound(&mut self, n: Node) -> Expr {
        self.scope.import_compound(n)
    }

    pub(crate) fn imax(&mut self, a: Level, b: Level) -> Level {
        self.u.imax(a, b)
    }
}

pub(crate) use crate::scope_backend::Meta;

mod tests {
    use super::*;
    #[test]
    fn universe_instances_change_context_and_survive_rewinding() {
        let mut t = Terms::new();
        let u = t.level(Univ::Param(17));
        let v = t.level(Univ::Param(18));
        let one = t.succ(0);
        let source = t.constant(7, &[u, v]);
        for (params, values, expected) in [
            (vec![17], vec![0], vec![0, v]),
            (vec![17], vec![one], vec![one, v]),
            (vec![18], vec![0], vec![u, 0]),
            (vec![17, 18], vec![one, 0], vec![one, 0]),
            (vec![17, 18], vec![u, v], vec![u, v]),
            (vec![17], vec![0], vec![0, v]),
        ] {
            let result = t.instantiate_levels(source, &params, &values);
            let Node::Const(name, levels) = t.unpack(result) else {
                panic!("wrong syntax")
            };
            assert_eq!(name, 7);
            assert_eq!(levels.as_slice(), expected);
        }
        let checkpoint = t.checkpoint();
        let temporary = t.constant(8, &[u]);
        let _ = t.instantiate_levels(temporary, &[17], &[0]);
        t.rewind(checkpoint);
        let replacement = t.constant(9, &[u]);
        assert_eq!(temporary, replacement);
        let actual = t.instantiate_levels(replacement, &[17], &[0]);
        assert!(
            matches!(t.unpack(actual), Node::Const(9, levels) if levels.as_slice() == [0])
        );
    }
    #[test]
    fn appending_and_freezing_preserve_active_worker_prefixes() {
        let mut t = Terms::new();
        let sort = t.import_node(Node::Sort(0));
        let first = t.import_node(Node::Pi(sort, sort));
        t.freeze();
        let (worker, lease) = t.fork_leased();
        let second = t.import_node(Node::Lam(sort, first));
        assert_eq!(worker.node_len(), 2);
        assert!(matches!(worker.view_node(first), NodeView::Pi(a, b) if a == sort && b == sort));
        drop(worker);
        t.retire(lease);
        t.freeze();
        let (worker, lease) = t.fork_leased();
        assert!(matches!(worker.view_node(second), NodeView::Lam(a, b) if a == sort && b == first));
        let checkpoint = t.checkpoint();
        let _temporary = t.node(Node::Free(40));
        t.rewind(checkpoint);
        assert_eq!(t.node_len(), 3);
        drop(worker);
        t.retire(lease);
        t.freeze();
        assert_eq!(t.node_len(), 3);
    }
    #[test]
    fn rewind_preserves_free_names_and_discards_removed_nodes() {
        for frozen_worker in [false, true] {
            let mut source = Terms::new();
            let retained = source.free_variable(100).unwrap();
            // The frozen case rewinds a worker's fork, whose owner retires it at the end.
            let (mut owner, mut terms, lease) = if frozen_worker {
                source.freeze();
                let (fork, lease) = source.fork_leased();
                (Some(source), fork, Some(lease))
            } else {
                (None, source, None)
            };
            let checkpoint = terms.checkpoint();
            let removed = terms.free_variable(1).unwrap();
            terms.rewind(checkpoint);
            assert_eq!(terms.free_names.get(&(100, 0, 0)), Some(retained));
            assert_eq!(terms.free_names.get(&(1, 0, 0)), None);
            assert_eq!(terms.free_variable(100).unwrap(), retained);
            assert_eq!(terms.node_len(), checkpoint.storage.packed);
            assert_eq!(terms.free_variable(2).unwrap(), removed);
            assert_eq!(terms.free_names.get(&(1, 0, 0)), None);
            let recreated = terms.free_variable(1).unwrap();
            assert_ne!(recreated, removed);
            assert!(matches!(terms.view_node(recreated), NodeView::Free(1)));
            drop(terms);
            if let (Some(owner), Some(lease)) = (owner.as_mut(), lease) {
                owner.retire(lease);
            }
        }
    }
    #[test]
    fn node_layout_stays_compact() {
        if cfg!(target_pointer_width = "64") {
            assert_eq!(std::mem::size_of::<Node>(), 16);
        }
    }
    #[test]
    fn simultaneous_substitution_preserves_binder_scope() {
        let mut terms = Terms::new();
        let sort = terms.node(Node::Sort(0));
        let inner = terms.node(Node::Bound(1));
        let outer = terms.node(Node::Bound(2));
        let app = terms.app(outer, inner);
        let body = terms.node(Node::Lam(sort, app));
        let loose = terms.node(Node::Bound(0));
        let free = terms.node(Node::Free(0));
        let result = terms.subst_many(body, &[loose, free]);
        let shifted = terms.node(Node::Bound(1));
        let app = terms.app(shifted, free);
        let expected = terms.node(Node::Lam(sort, app));
        assert_eq!(result, expected);
    }
    #[test]
    fn maximum_variable_index_retains_its_scope_under_a_binder() {
        let mut terms = Terms::new();
        let domain = terms.node(Node::Sort(0));
        let variable = terms.node(Node::Bound(u32::MAX));
        let body = terms.node(Node::Lam(domain, variable));
        assert_eq!(terms.meta_at(variable).loose(), u64::from(u32::MAX) + 1);
        assert_eq!(terms.meta_at(body).loose(), u64::from(u32::MAX));
        let result = terms.subst_at(body, domain, u32::MAX - 1);
        let expected = terms.node(Node::Lam(domain, domain));
        assert_eq!(result, expected);
    }
    #[test]
    #[should_panic(expected = "abstracted bound variable index overflow")]
    fn abstract_range_refuses_an_index_past_its_type() {
        let mut terms = Terms::new();
        let domain = terms.node(Node::Sort(0));
        let local = terms.node(Node::Free(0));
        let inner = terms.node(Node::Lam(domain, local));
        let outer = terms.node(Node::Lam(domain, inner));
        terms.abstract_range(outer, 0, u32::MAX - 1);
    }
    #[test]
    fn worker_scratch_is_isolated_and_can_be_reused() {
        let mut input = Terms::new();
        let sort = input.node(Node::Sort(0));
        input.freeze();
        let (mut left, left_lease) = input.fork_leased();
        let (mut right, right_lease) = input.fork_leased();
        let checkpoint = left.checkpoint();
        let a = left.node(Node::Free(5));
        let b = right.node(Node::Free(8));
        assert_eq!(a, b);
        assert_ne!(left.unpack(a), right.unpack(b));
        drop(right);
        input.retire(right_lease);
        left.rewind(checkpoint);
        assert_eq!(left.node(Node::Sort(0)), sort);
        drop(left);
        input.retire(left_lease);
        assert_eq!(input.node_len(), 1);
    }
}
