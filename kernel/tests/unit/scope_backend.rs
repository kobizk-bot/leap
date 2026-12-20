impl Meta {
    /// The second field is the exact projection mask when the tag is Masked.
    #[inline]
    pub(crate) fn key_support(self) -> (KeySupport, u64) {
        (self.key_support, self.support_or_bound)
    }
}

impl FrozenStorage {
    pub(crate) fn packed_base(&self) -> &crate::storage::Base<PackedNode> {
        &self.packed
    }
}

impl Storage {
    pub(crate) fn packed_base(&self) -> &crate::storage::Base<PackedNode> {
        self.packed.base()
    }

    pub(crate) fn extra_base(&self) -> &crate::storage::Base<[u32; 2]> {
        self.extra.base()
    }

    pub(crate) fn strs_base(&self) -> &crate::storage::Base<Arc<String>> {
        self.strs.base()
    }

    pub(crate) fn decoded_pages_counts(&self) -> [usize; 6] {
        [
            self.packed.base().decoded_pages(),
            self.extra.base().decoded_pages(),
            self.level_args.base().decoded_pages(),
            self.wide_masks.base().decoded_pages(),
            self.nats.base().decoded_pages(),
            self.strs.base().decoded_pages(),
        ]
    }

    /// Append an imported application or binder whose children are stored,
    /// with the metadata `import` computes for it.
    #[inline(always)]
    pub(crate) fn import_compound(&mut self, n: Node) -> u32 {
        let (kind, a, b, binder) = match n {
            Node::App(a, b) => (PackedKind::App, a, b, false),
            Node::Lam(a, b) => (PackedKind::Lam, a, b, true),
            Node::Pi(a, b) => (PackedKind::Pi, a, b, true),
            _ => unreachable!("import_compound of a leaf"),
        };
        self.import_binary(kind, a, b, binder)
    }
}

mod tests {
    use super::*;

    #[test]
    fn packed_node_is_sixteen_bytes() {
        assert_eq!(std::mem::size_of::<PackedNode>(), 16);
    }

    #[test]
    fn rewind_hint_removal_rejects_an_exposed_base_entry() {
        let mut hints = TermHints::default();
        hints.insert(42, 1);
        let (frozen, lease) = hints.fork_leased();
        hints.insert(42, 2);

        assert!(hints.pop(42, 2));
        assert!(!hints.pop(42, 1));
        assert_eq!(frozen.heads.get(&42), Some(&1));
        drop(frozen);
        hints.retire(lease);
    }

    #[test]
    fn rewind_hint_removal_clears_an_owned_base_and_tail_binding() {
        let mut hints = TermHints::default();
        hints.insert(42, 1);
        let (frozen, lease) = hints.fork_leased();
        hints.insert(42, 2);
        drop(frozen);
        hints.retire(lease);

        assert!(hints.pop(42, 2));
        assert!(hints.pop(42, 1));
        assert!(hints.heads.get(&42).is_none());
    }

    /// The routing a lease changes: an owner whose fork has already gone, but whose lease is not yet retired, sends an
    /// eligible insert to the tail, where an unleased owner writes its base; the lookup is the same, and after the
    /// retirement and a freeze the base is written again.
    #[test]
    fn a_gone_but_unretired_fork_routes_inserts_to_the_tail() {
        let mut hints = TermHints::default();
        hints.insert(1, 10);
        let (fork, lease) = hints.fork_leased();
        drop(fork);
        hints.insert(2, 20);
        assert_eq!(hints.heads.get_local(&2), Some(&20));
        assert_eq!(hints.heads.get(&2), Some(&20));
        hints.retire(lease);
        assert!(hints.heads.freeze() && hints.previous.freeze());
        hints.insert(3, 30);
        assert_eq!(hints.heads.get_local(&3), None);
        assert_eq!(hints.heads.get(&3), Some(&30));
    }

    #[test]
    fn clear_all_if_above_respects_watermark_leases_and_forks() {
        let mut hints = TermHints::default();
        assert_eq!(hints.min_id, u32::MAX);
        // Empty hints clear in O(1) at any checkpoint.
        assert!(hints.clear_all_if_above(10));
        assert_eq!(hints.min_id, u32::MAX);

        // Hints strictly at/above cp=100 clear in O(1) and reset min_id.
        hints.insert(7, 100);
        hints.insert(7, 105);
        hints.insert(9, 102);
        assert_eq!(hints.min_id, 100);
        assert!(!hints.clear_all_if_above(101));
        assert!(hints.clear_all_if_above(100));
        assert_eq!(hints.min_id, u32::MAX);
        assert!(hints.heads.get(&7).is_none());
        assert!(hints.previous.get(&105).is_none());

        // Leased owner and private fork both refuse the O(1) whole-map clear.
        hints.insert(11, 200);
        let (mut fork, lease) = hints.fork_leased();
        assert!(!hints.clear_all_if_above(0));
        assert!(!fork.clear_all_if_above(0));
        assert_eq!(fork.heads.get(&11), Some(&200));
        drop(fork);
        hints.retire(lease);
        assert!(hints.clear_all_if_above(200));
        assert!(hints.heads.get(&11).is_none());
        assert_eq!(hints.min_id, u32::MAX);
    }

    #[test]
    fn compact_metadata_preserves_large_bounds_and_conservative_masks() {
        assert_eq!(std::mem::size_of::<Meta>(), 16);
        for (bound, mask, expected) in [
            (0, 0, KeySupport::Closed),
            (0, ALL_VARIABLES, KeySupport::Closed),
            (5, 0b10010, KeySupport::Masked),
            (64, u64::MAX, KeySupport::Sparse),
            (1, ALL_VARIABLES, KeySupport::Sparse),
            (65_534, ALL_VARIABLES, KeySupport::Sparse),
            (65_535, ALL_VARIABLES, KeySupport::Sparse),
            (u64::from(u32::MAX) + 1, ALL_VARIABLES, KeySupport::Sparse),
        ] {
            let meta = Meta::new(bound, mask, u32::MAX, true);
            assert_eq!(meta.key_support().0, expected);
            if expected == KeySupport::Masked {
                assert_eq!(meta.key_support().1, mask);
            }
            assert_eq!(
                (meta.loose(), meta.mask(), meta.free, meta.polymorphic),
                (bound, mask, u32::MAX, true),
            );
        }
    }

    #[test]
    fn binder_lowers_wide_bound_into_short_range() {
        let domain = Meta::default();
        let wide = Meta::new(u64::from(u16::MAX), ALL_VARIABLES, 7, true);
        let body = domain.combine(wide, true, wide.free);
        assert_eq!(body.short_bound(), u16::MAX - 1);
        assert_eq!(body.loose(), u64::from(u16::MAX - 1));
        assert_eq!(body.mask(), ALL_VARIABLES);
        assert_eq!(body.key_support().0, KeySupport::Sparse);
        assert_eq!((body.free, body.polymorphic), (7, true));
    }

    #[test]
    fn same_node_with_different_parameter_flags_keeps_newest_eligible_id() {
        let mut store = Storage::default();
        let first = store.node(Node::Sort(0), false, true).unwrap();
        let checkpoint = store.checkpoint();
        let second = store.node(Node::Sort(0), true, true).unwrap();
        assert_ne!(first, second);
        assert_eq!(store.node(Node::Sort(0), false, true), Some(second));
        assert!(store.freeze());
        assert!(store.rewind(checkpoint));
        assert_eq!(store.node(Node::Sort(0), false, true), Some(first));
        assert_eq!(store.node(Node::Sort(0), true, true), Some(second));
    }

    #[test]
    fn packed_roundtrip_covers_all_meta_regimes_const_levels_and_free_boundaries() {
        let mut store = Storage::default();
        let base = store.pack_and_push(Node::Sort(0), Meta::default()).unwrap();

        let nodes = vec![
            Node::Bound(0),
            Node::Bound(63),
            Node::Bound(u32::MAX),
            Node::Free(0),
            Node::Free(125),
            Node::Free(126),
            Node::Free(127),
            Node::Free(1000),
            Node::Sort(0),
            Node::Sort(u32::MAX),
            Node::Const(7, UniverseArgs::new(vec![])),
            Node::Const(7, UniverseArgs::new(vec![0])),
            Node::Const(7, UniverseArgs::new(vec![WIDE_BIT - 1])),
            Node::Const(7, UniverseArgs::new(vec![WIDE_BIT])),
            Node::Const(7, UniverseArgs::new(vec![1, 2, 3, 4, 5])),
            Node::App(base, base),
            Node::Lam(base, base),
            Node::Pi(base, base),
            Node::Let(base, base, base),
            Node::Proj(42, 3, base),
            Node::Nat(Arc::new(BigUint::from(0u32))),
            Node::Nat(Arc::new(BigUint::from(1u32) << 128)),
            Node::Str(Arc::new(String::new())),
            Node::Str(Arc::new("packed-utf8-λ".into())),
        ];
        for n in &nodes {
            let id = store.pack_and_push(n.clone(), Meta::default()).unwrap();
            assert_eq!(store.unpack(id), *n);
            assert_eq!(store.unpack_uncached(id), *n);
            assert!(store.same_node(id, n));
            assert_eq!(store.fingerprint_packed(id), crate::verified_node_eq::fingerprint(n));
        }

        // All 4 Meta regimes + free boundary values (0, 1, 126, 127, 128, u32::MAX).
        let metas = [
            Meta::new(0, 0, 0, false),
            Meta::new(0, ALL_VARIABLES, 0, true), // rng == 0 && mask == ALL_VARIABLES
            Meta::new(1, 1, 1, false),
            Meta::new(31, 1 << 30, 126, true),
            Meta::new(32, 1u64 << 31, 127, false), // wide mask + first saturated free (FREE_SAT)
            Meta::new(64, (1u64 << 0) | (1u64 << 63), 128, true),
            Meta::new(100, ALL_VARIABLES, 1000, false),
            Meta::new(u64::from(u16::MAX) - 1, ALL_VARIABLES, u32::MAX, true),
            Meta::new(u64::from(u16::MAX), ALL_VARIABLES, 0, false),
            Meta::new(u64::from(u32::MAX) + 1, ALL_VARIABLES, 127, true),
        ];
        for m in metas {
            let id = store.pack_and_push(Node::Sort(0), m).unwrap();
            let got = store.meta_at(id);
            assert_eq!(got, m);
            assert_eq!(got.key_support(), m.key_support());
            assert_eq!(got.loose(), m.loose());
            assert_eq!(got.mask(), m.mask());
            assert_eq!(store.free_at(id), m.free);
            assert_eq!(store.has_free_at(id), m.free != 0);
            assert_eq!(store.polymorphic_at(id), m.polymorphic);
            assert_eq!(store.short_bound_at(id), m.short_bound());
        }

        // Rewind removes side-arena entries and saturated free_bounds cleanly; reuse at same id works.
        let cp = store.checkpoint();
        let sat = store.pack_and_push(
            Node::Let(base, base, base),
            Meta::new(u64::from(u16::MAX) + 5, ALL_VARIABLES, 500, true),
        ).unwrap();
        let _multi = store.pack_and_push(
            Node::Const(9, UniverseArgs::new(vec![10, 20, 30])),
            Meta::new(40, 1u64 << 35, 127, false),
        ).unwrap();
        let _nat = store.pack_and_push(Node::Nat(Arc::new(BigUint::from(99u32))), Meta::default()).unwrap();
        let _str = store.pack_and_push(Node::Str(Arc::new("tmp".into())), Meta::default()).unwrap();
        assert!(store.rewind(cp));
        assert_eq!(store.checkpoint(), cp);
        assert!(store.free_bound_lookup(sat).is_none());

        // Reuse `sat` slot with a different saturated free value and with free == 0.
        let reused_sat = store.pack_and_push(Node::Sort(1), Meta::new(0, 0, 777, false)).unwrap();
        assert_eq!(reused_sat, sat);
        assert_eq!(store.free_at(reused_sat), 777);
        assert!(store.rewind(cp));
        let reused_zero = store.pack_and_push(Node::Sort(2), Meta::default()).unwrap();
        assert_eq!(reused_zero, sat);
        assert_eq!(store.free_at(reused_zero), 0);
        assert!(!store.has_free_at(reused_zero));
    }

    #[test]
    fn checkpoint_freeze_rewind_preserves_unfrozen_saturated_nodes() {
        let mut store = Storage::default();
        let f125 = store.free_variable(125).unwrap(); // free == 126 (inline max)
        let f126 = store.free_variable(126).unwrap(); // free == 127 (first saturated)
        let f200 = store.free_variable(200).unwrap(); // free == 201 (saturated)
        let kept_app = store.node(Node::App(f126, f200), false, true).unwrap();

        // Take checkpoint while `f126`, `f200`, `kept_app` are still unfrozen in `free_tail`.
        let cp = store.checkpoint();
        let f300 = store.free_variable(300).unwrap(); // free == 301 (above checkpoint)
        let dropped_app = store.node(Node::App(kept_app, f300), false, true).unwrap();

        // Freeze materializes `free_tail` into `free_bounds`, then rewind cuts above `cp.packed`.
        assert!(store.freeze());
        assert!(store.rewind(cp));

        // Every surviving saturated node below `cp` still resolves its exact free bound.
        assert_eq!(store.free_at(f125), 126);
        assert_eq!(store.free_at(f126), 127);
        assert_eq!(store.free_at(f200), 201);
        assert_eq!(store.free_at(kept_app), 201);
        assert_eq!(store.meta_at(f126).free, 127);
        assert_eq!(store.meta_at(f200).free, 201);
        assert_eq!(store.meta_at(kept_app).free, 201);
        assert!(store.may_contain_atom(kept_app, f126));
        assert!(store.may_contain_atom(kept_app, f200));
        assert!(!store.may_contain_atom(f126, f200));
        assert!(store.free_bound_lookup(f300).is_none());
        assert!(store.free_bound_lookup(dropped_app).is_none());

        // Subsequent saturated push at the rewound id and freeze stay sorted and exact.
        let f400 = store.free_variable(400).unwrap();
        assert_eq!(f400, f300);
        assert_eq!(store.free_at(f400), 401);
        assert!(store.freeze());
        assert_eq!(store.free_at(f126), 127);
        assert_eq!(store.free_at(kept_app), 201);
        assert_eq!(store.free_at(f400), 401);
    }

    #[test]
    fn fast_paths_match_reference_across_all_regimes() {
        fn expected_view(node: &Node) -> NodeView {
            match node {
                Node::Bound(i) => NodeView::Bound(*i),
                Node::Free(i) => NodeView::Free(*i),
                Node::Sort(l) => NodeView::Sort(*l),
                Node::Const(n, us) => NodeView::Const(*n, us.as_slice().is_empty()),
                Node::App(a, b) => NodeView::App(*a, *b),
                Node::Lam(a, b) => NodeView::Lam(*a, *b),
                Node::Pi(a, b) => NodeView::Pi(*a, *b),
                Node::Let(t, v, b) => NodeView::Let(*t, *v, *b),
                Node::Proj(n, i, s) => NodeView::Proj(*n, *i, *s),
                Node::Nat(_) => NodeView::Nat,
                Node::Str(_) => NodeView::Str,
            }
        }

        let mut store = Storage::default();

        // Leaves across all 4 MaskTag regimes, free boundaries (0, 126, 127, 128, 1000), poly false/true.
        let sort_mono = store.node(Node::Sort(0), false, true).unwrap();
        let sort_poly = store.node(Node::Sort(1), true, true).unwrap();
        assert_eq!(store.meta_at(sort_mono), store.meta_of(&Node::Sort(0), false).unwrap());
        assert_eq!(store.meta_at(sort_poly), store.meta_of(&Node::Sort(1), true).unwrap());

        let c_empty = store.node(Node::Const(1, UniverseArgs::new(vec![])), false, true).unwrap();
        let c_one = store.node(Node::Const(2, UniverseArgs::new(vec![5])), true, true).unwrap();
        let c_hi = store.node(Node::Const(3, UniverseArgs::new(vec![WIDE_BIT])), true, true).unwrap();
        let c_many = store.node(Node::Const(4, UniverseArgs::new(vec![1, 2, 3])), true, true).unwrap();
        let nat_id = store.node(Node::Nat(Arc::new(BigUint::from(12345u32))), false, true).unwrap();
        let str_id = store.node(Node::Str(Arc::new("hello".into())), false, true).unwrap();
        for (id, node, leaf) in [
            (c_empty, Node::Const(1, UniverseArgs::new(vec![])), false),
            (c_one, Node::Const(2, UniverseArgs::new(vec![5])), true),
            (c_hi, Node::Const(3, UniverseArgs::new(vec![WIDE_BIT])), true),
            (c_many, Node::Const(4, UniverseArgs::new(vec![1, 2, 3])), true),
            (nat_id, Node::Nat(Arc::new(BigUint::from(12345u32))), false),
            (str_id, Node::Str(Arc::new("hello".into())), false),
        ] {
            assert_eq!(store.meta_at(id), store.meta_of(&node, leaf).unwrap());
            assert_eq!(store.unpack(id), node);
            assert_eq!(store.view_node(id), expected_view(&node));
        }

        // Bound nodes across all 4 regimes via both `node` and `Store::intern`.
        let bound_indices = [0u32, 30, 31, 32, 63, 64, u32::from(u16::MAX) - 2, u32::from(u16::MAX) - 1, 70_000];
        let mut bound_ids = Vec::new();
        for &i in &bound_indices {
            let n = Node::Bound(i);
            let id_node = store.node(n.clone(), false, false).unwrap();
            let id_intern = store.intern(Shape::Bound(i)).unwrap();
            let expected = store.meta_of(&n, false).unwrap();
            for id in [id_node, id_intern] {
                assert_eq!(store.meta_at(id), expected, "Bound({i}) meta mismatch");
                assert_eq!(store.unpack(id), n);
                assert_eq!(store.view_node(id), expected_view(&n));
            }
            bound_ids.push(id_intern);
        }

        // Free-variable nodes at 125 (free=126), 126 (free=127), 127 (free=128), 999 (free=1000).
        let f125 = store.free_variable(125).unwrap();
        let f126 = store.free_variable(126).unwrap();
        let f127 = store.free_variable(127).unwrap();
        let f999 = store.free_variable(999).unwrap();
        assert_eq!(store.free_at(f125), 126);
        assert_eq!(store.free_at(f126), 127);
        assert_eq!(store.free_at(f127), 128);
        assert_eq!(store.free_at(f999), 1000);

        // Representative child set spanning all 4 MaskTags × poly × free regimes.
        let wide_low = bound_ids[2]; // Bound(31): WideMask (1 << 31), under binder becomes Inline (1 << 30)!
        let wide_hi = bound_ids[4]; // Bound(63): WideMask (1 << 63)
        let all_short = bound_ids[5]; // Bound(64): AllShort
        let wide_bound = bound_ids[7]; // Bound(u16::MAX - 1): WideBound (u16::MAX), under binder becomes AllShort!
        let inline_b = bound_ids[1]; // Bound(30): Inline (1 << 30)
        let poly_wide = store.node(Node::App(sort_poly, wide_hi), false, false).unwrap();
        let free_wide = store.node(Node::App(f126, wide_low), false, false).unwrap();

        let children = [
            sort_mono, sort_poly, inline_b, wide_low, wide_hi, all_short, wide_bound,
            f125, f126, f127, f999, poly_wide, free_wide,
        ];

        // Test `node` and `Store::intern` on App, Lam, Pi for every pair of children.
        for &a in &children {
            for &b in &children {
                for (n, shape) in [
                    (Node::App(a, b), Shape::App(a, b)),
                    (Node::Lam(a, b), Shape::Bind(true, a, b)),
                    (Node::Pi(a, b), Shape::Bind(false, a, b)),
                ] {
                    let expected = store.meta_of(&n, false).unwrap();
                    let id_node = store.node(n.clone(), false, false).unwrap();
                    let id_intern = store.intern(shape).unwrap();
                    for id in [id_node, id_intern] {
                        assert_eq!(store.meta_at(id), expected, "meta mismatch for {n:?}");
                        assert_eq!(store.unpack(id), n);
                        assert_eq!(store.view_node(id), expected_view(&n));
                        let p = store.packed_ref(id);
                        assert_eq!(store.mask_from_packed(&p), expected.mask());
                        assert_eq!(store.loose_from_packed(&p), expected.loose());
                    }
                }
            }
        }

        // Test `import_compound` on all free == 0 child pairs across all 4 MaskTag regimes.
        let closed_free_children = [sort_mono, sort_poly, inline_b, wide_low, wide_hi, all_short, wide_bound, poly_wide];
        for &a in &closed_free_children {
            for &b in &closed_free_children {
                for n in [Node::App(a, b), Node::Lam(a, b), Node::Pi(a, b)] {
                    let expected = store.meta_of(&n, false).unwrap();
                    let id = store.import_compound(n.clone());
                    assert_eq!(store.meta_at(id), expected, "import_compound mismatch for {n:?}");
                    assert_eq!(store.unpack(id), n);
                    assert_eq!(store.view_node(id), expected_view(&n));
                }
            }
        }

        // Test `Let` and `Proj` via both `node` and `Store::intern` across regimes.
        let let_children = [sort_mono, inline_b, wide_low, all_short, wide_bound, f125, f126, f999, poly_wide];
        for &t in &let_children {
            for &v in &[sort_mono, wide_hi, f127, all_short] {
                for &b in &[sort_poly, wide_low, all_short, wide_bound, f126] {
                    let n = Node::Let(t, v, b);
                    let expected = store.meta_of(&n, false).unwrap();
                    let id_node = store.node(n.clone(), false, false).unwrap();
                    let id_intern = store.intern(Shape::Let(t, v, b)).unwrap();
                    for id in [id_node, id_intern] {
                        assert_eq!(store.meta_at(id), expected, "Let meta mismatch for {n:?}");
                        assert_eq!(store.unpack(id), n);
                        assert_eq!(store.view_node(id), expected_view(&n));
                    }
                }
            }
        }
        for &s in &children {
            let n = Node::Proj(42, 3, s);
            let expected = store.meta_of(&n, false).unwrap();
            let id_node = store.node(n.clone(), false, false).unwrap();
            let id_intern = store.intern(Shape::Proj(42, 3, s)).unwrap();
            for id in [id_node, id_intern] {
                assert_eq!(store.meta_at(id), expected, "Proj meta mismatch for {n:?}");
                assert_eq!(store.unpack(id), n);
                assert_eq!(store.view_node(id), expected_view(&n));
            }
        }
    }

    #[test]
    fn wide_masks_reuse_across_import_intern_and_rewind() {
        let mut store = Storage::default();
        let closed = store.node(Node::Sort(0), false, false).unwrap();
        let b40 = store.node(Node::Bound(40), false, false).unwrap();
        let b45 = store.node(Node::Bound(45), false, false).unwrap();
        assert_eq!(store.wide_masks_len(), 2);

        // Parent reusing `b40`'s wide mask via `import_compound` and `intern` must not grow `wide_masks`.
        let cp = store.checkpoint();
        let app_imp_l = store.import_compound(Node::App(b40, closed));
        let app_imp_r = store.import_compound(Node::App(closed, b40));
        let app_int_l = store.intern(Shape::App(b40, closed)).unwrap();
        let app_int_r = store.intern(Shape::App(closed, b40)).unwrap();
        assert_eq!(store.wide_masks_len(), 2);
        for id in [app_imp_l, app_imp_r, app_int_l, app_int_r] {
            assert_eq!(store.meta_at(id).mask(), 1u64 << 40);
            assert_eq!(store.meta_at(id).short_bound(), 41);
        }

        // Combining two distinct wide masks allocates once, and rewinding keeps pre-checkpoint entries intact.
        let both = store.import_compound(Node::App(b40, b45));
        assert_eq!(store.wide_masks_len(), 3);
        assert_eq!(store.meta_at(both).mask(), (1u64 << 40) | (1u64 << 45));
        let b31 = store.node(Node::Bound(31), false, false).unwrap();
        let lam_drop = store.import_compound(Node::Lam(closed, b31));
        assert_eq!(store.meta_at(lam_drop).mask(), 1u64 << 30);

        store.rewind(cp);
        assert_eq!(store.wide_masks_len(), 2);
        assert_eq!(store.meta_at(b40).mask(), 1u64 << 40);
        assert_eq!(store.meta_at(b45).mask(), 1u64 << 45);
    }

    #[test]
    fn import_const_slice_matches_import_across_arities_and_polymorphism() {
        let mut levels = Arena::default();
        levels.push(crate::level_ast::Univ::Zero);
        let l_zero = 0u32;
        let l_succ = levels.len() as u32;
        levels.push(crate::level_ast::Univ::Succ(l_zero));
        let l_param = levels.len() as u32;
        levels.push(crate::level_ast::Univ::Param(7));

        let mut store = Storage::default();
        for use_hints in [false, true] {
            for us in [&[][..], &[l_zero][..], &[l_param][..], &[l_zero, l_succ][..], &[l_zero, l_param, l_succ][..]] {
                let a = store.import_const(11, us, &levels, use_hints).unwrap();
                let b = store.import(Node::Const(11, UniverseArgs::new(us.to_vec())), &levels, use_hints).unwrap();
                if use_hints {
                    assert_eq!(a, b);
                }
                assert_eq!(store.unpack(a), store.unpack(b));
                assert_eq!(store.meta_at(a), store.meta_at(b));
            }
            // Out-of-bounds level index must return None.
            assert!(store.import_const(11, &[999], &levels, use_hints).is_none());
        }
    }
}
