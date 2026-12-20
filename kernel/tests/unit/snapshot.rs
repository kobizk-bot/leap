mod tests {
    use super::decode::*;
    use super::thaw::freeze_within;
    use super::*;
    use crate::flat::Data;
    use crate::term::Node;
    use std::sync::atomic::{AtomicUsize, Ordering};
    #[test]
    fn frozen_is_send_and_sync() {
        fn shared<T: Send + Sync>() {}
        shared::<Frozen>();
    }

    /// An input over a loaded image, the fixture's terms in its pages.
    fn image_backed() -> Input {
        from_image(encoded(&fixture()), NonZeroUsize::MIN).unwrap()
    }

    #[test]
    fn freezing_refuses_a_root_and_an_open_transaction_and_hands_the_input_back() {
        let frozen = freeze(image_backed()).unwrap_or_else(|(e, _)| panic!("{e}"));
        let (_, root) = freeze(thaw(&frozen, NonZeroUsize::MIN).into_root()).map(|_| ()).unwrap_err();
        assert!(root.is_root());
        let mut open = thaw(&frozen, NonZeroUsize::MIN);
        let nodes = open.t.node_len();
        let checkpoint = open.checkpoint().unwrap();
        let sort = open.t.node(Node::Sort(1));
        let (_, mut open) = freeze(open).map(|_| ()).unwrap_err();
        assert_eq!(open.t.unpack(sort), Node::Sort(1));
        open.rollback(checkpoint).unwrap();
        assert_eq!(open.t.node_len(), nodes);
        assert!(freeze(open).is_ok());
    }

    /// A freeze refused because a fork holds an arena seals nothing: the refused input rewinds as before.
    #[test]
    fn a_refused_freeze_seals_nothing() {
        let mut input = fixture();
        input.t.freeze();
        let (fork, lease) = input.t.fork_leased();
        let (_, mut input) = freeze(input).map(|_| ()).unwrap_err();
        assert!(input.t.packed_base().can_rewind(0) && input.t.extra_base().can_rewind(0));
        drop(fork);
        input.t.retire(lease);
        assert!(freeze(input).is_ok());
    }

    /// The caches other inputs read through count toward the freeze budget, a map's included, and a budget trim
    /// leaves them: it does not evict under a reader.
    #[test]
    fn shared_caches_are_counted_and_pinned() {
        use crate::storage::PageCache;
        let frozen = freeze(image_backed()).unwrap_or_else(|(e, _)| panic!("{e}"));
        let mut one = thaw(&frozen, NonZeroUsize::MIN);
        let _other = thaw(&frozen, NonZeroUsize::MIN);
        assert!(one.env.name_intern.iter().count() > 0);
        assert!(frozen.name_intern.shared_page_bytes() > 0);
        let last = (one.t.node_len() - 1) as u32;
        let _ = one.t.packed_base()[last as usize];
        let decoded = one.t.packed_base().pages().unwrap().bytes();
        assert!(decoded > 0 && frozen.storage.packed_base().shared_page_bytes() == decoded);
        crate::parse::pages::trim(&mut one, 0);
        assert_eq!(one.t.packed_base().pages().unwrap().bytes(), decoded);
    }

    /// Past the budget, a freeze gives the new base fresh image caches; the inputs of the old base keep reading
    /// theirs, which ends with them.
    #[test]
    fn a_freeze_past_the_budget_gives_fresh_caches_and_the_old_ones_end_with_their_readers() {
        use crate::storage::PageCache;
        let first = freeze(image_backed()).unwrap_or_else(|(e, _)| panic!("{e}"));
        let reader = thaw(&first, NonZeroUsize::MIN);
        let installer = thaw(&first, NonZeroUsize::MIN);
        let last = (installer.t.node_len() - 1) as u32;
        assert_eq!(reader.t.packed_base()[last as usize], installer.t.packed_base()[last as usize]);
        let decoded = reader.t.packed_base().pages().unwrap();
        assert!(decoded.bytes() > 0 && decoded.is_shared());
        let second = freeze_within(installer, 0).unwrap_or_else(|(e, _)| panic!("{e}"));
        let renewed = second.storage.packed_base().pages().unwrap();
        assert!(!renewed.same_cache(decoded));
        assert_eq!(renewed.bytes(), 0);
        assert!(first.storage.packed_base().pages().unwrap().same_cache(decoded));
        let next = thaw(&second, NonZeroUsize::MIN);
        assert_eq!(next.t.packed_base()[last as usize], reader.t.packed_base()[last as usize]);
        drop(first);
        assert!(!reader.t.packed_base().pages().unwrap().is_shared());
        drop(next);
        assert!(!second.storage.packed_base().pages().unwrap().is_shared());
    }

    /// `input` encoded into memory through the base writer, and loaded back.
    fn encoded(input: &Input) -> Arc<Image> {
        let bytes = encode(input, &[], &[], (0, 0), io::Cursor::new(Vec::new())).unwrap().into_inner();
        Image::load(flat::owned(&bytes), (0, 0)).unwrap()
    }
    struct Fixture(PathBuf);
    impl Fixture {
        fn new() -> Self {
            static NEXT: AtomicUsize = AtomicUsize::new(0);
            let dir = std::env::temp_dir().join(format!(
                "leap-base-test-{}-{}",
                std::process::id(),
                NEXT.fetch_add(1, Ordering::Relaxed)
            ));
            fs::create_dir(&dir).unwrap();
            let export = dir.join("export.ndjson");
            fs::write(&export, b"fixture").unwrap();
            Self(export)
        }
    }
    impl Drop for Fixture {
        fn drop(&mut self) {
            fs::remove_dir_all(self.0.parent().unwrap()).unwrap();
        }
    }
    /// A flush that rejects a declaration outside a checkpoint leaves it in the reader: no trusted base is written from
    /// that reader.
    #[test]
    fn a_failed_flush_refuses_the_snapshot() {
        use crate::declaration::{Declaration, Safety, Signature};
        let fixture = Fixture::new();
        let mut input = Input::new(NonZeroUsize::MIN);
        let name = input.env.name("bad");
        // `bad : Prop := Prop` is ill-typed: `Prop : Type`.
        let prop = input.t.node(Node::Sort(0));
        let declared = input.declare(Declaration::Definition {
            signature: Signature { name, params: vec![], ty: prop },
            value: prop,
            hints: Hints::Abbrev,
            safety: Safety::Safe,
        });
        let flushed = input.flush();
        assert!(declared.is_err() || flushed.is_err(), "the ill-typed definition is rejected");
        assert!(write_bootstrap(&input, &fixture.0, &[], [0; 32]).is_err());
    }

    /// The fixture's image with its kernel ABI fingerprint zeroed (the header's word after the hash name, which every
    /// change to the kernel's sources changes): the format's golden bytes, which an encoder change keeps or changes on
    /// purpose.
    #[test]
    fn the_fixture_image_has_its_golden_digest() {
        let mut bytes = encode(&fixture(), b"registry", &[], (3, 4), io::Cursor::new(Vec::new())).unwrap().into_inner();
        bytes[40..48].fill(0);
        assert_eq!(blake3::hash(&bytes).to_hex().as_str(), "6fb4ea308b8707d43fefc43a8f24d637b8738bc10841eb9b69c8abf51e52ae0f");
    }

    /// An input loaded from an image encodes to the image's own bytes.
    #[test]
    fn a_loaded_image_encodes_to_its_own_bytes() {
        let bytes = encode(&fixture(), b"registry", &[], (3, 4), io::Cursor::new(Vec::new())).unwrap().into_inner();
        let image = Image::load(flat::owned(&bytes), (3, 4)).unwrap();
        let registry = image.bootstrap().to_vec();
        let loaded = from_image(image, NonZeroUsize::MIN).unwrap();
        assert_eq!(encode(&loaded, &registry, &[], (3, 4), io::Cursor::new(Vec::new())).unwrap().into_inner(), bytes);
    }

    /// A staged base dropped before its rename, after a partial write or a panic, leaves neither its temporary file
    /// nor anything under its name.
    #[test]
    fn a_failed_write_leaves_no_file() {
        let f = Fixture::new();
        let dir = f.0.parent().unwrap();
        let destination = dir.join("base");
        let temp = dir.join(format!("base.{}.tmp", std::process::id()));
        {
            let (_staged, mut file) = Staged::create(&destination).unwrap();
            file.write_all(&[0; 4096]).unwrap();
            assert!(temp.exists());
        }
        assert!(!destination.exists() && !temp.exists());
        let panicked = std::panic::catch_unwind(|| {
            let (_staged, _file) = Staged::create(&destination).unwrap();
            panic!("the encoder panicked")
        });
        assert!(panicked.is_err());
        assert!(!destination.exists() && !temp.exists());
    }

    /// An empty section (here the registry) is written and loaded as one; a writer refuses a sink that is not empty, and
    /// sections out of order.
    #[test]
    fn the_writer_takes_empty_sections_in_order_into_an_empty_sink() {
        let bytes = encode(&fixture(), &[], &[], (3, 4), io::Cursor::new(Vec::new())).unwrap().into_inner();
        assert!(Image::load(flat::owned(&bytes), (3, 4)).unwrap().bootstrap().is_empty());
        let mut used = io::Cursor::new(vec![1u8]);
        used.set_position(1);
        assert!(flat::Writer::new(used).is_err());
        let out_of_order = std::panic::catch_unwind(|| {
            let mut w = flat::Writer::new(io::Cursor::new(Vec::new())).unwrap();
            w.u32s(LEVELS, &[0; 3]).unwrap();
            let _ = w.u32s(PACKED_NODES, &[0; 4]);
        });
        assert!(out_of_order.is_err());
    }

    fn fixture() -> Input {
        let mut input = Input::new(NonZeroUsize::MIN);
        let prefix = input.env.name("test");
        input.env.str_name(prefix, "a.b");
        input.env.num_name(prefix, BigUint::from(1u32) << 90);
        input.t.level(Univ::Param(prefix));
        input.t.succ(0);
        input.t.max(1, 2);
        input.t.imax(2, 1);
        let sort = input.t.node(Node::Sort(0));
        input.t.constant(prefix, &[0, 1]);
        input
            .t
            .node(Node::Nat(Arc::new(BigUint::from(1u32) << 150)));
        input.t.node(Node::Str(Arc::new("héllo".into())));
        for i in 0..600 {
            input.t.node(Node::Bound(i));
        }
        let kinds = vec![
            Kind::Axiom,
            Kind::Opaque,
            Kind::Definition {
                value: sort,
                hints: Hints::Opaque,
            },
            Kind::Definition {
                value: sort,
                hints: Hints::Abbrev,
            },
            Kind::Definition {
                value: sort,
                hints: Hints::Regular(17),
            },
            Kind::Inductive {
                params: 2,
                indices: 3,
                ctors: vec![prefix],
                recursive: true,
                reflexive: true,
                nested: 7,
                all: vec![prefix],
                result: 1,
                index: 0,
            },
            Kind::Constructor {
                induct: prefix,
                params: 2,
                fields: 4,
            },
            Kind::Recursor {
                params: 1,
                indices: 2,
                motives: 3,
                minors: 4,
                rules: vec![Rule {
                    ctor: prefix,
                    nfields: 5,
                    rhs: sort,
                }],
                k: true,
                induct: prefix,
            },
            Kind::Quot("lift".into()),
        ];
        for (i, kind) in kinds.into_iter().enumerate() {
            let name = input.env.name(&format!("decl{i}"));
            input
                .env
                .insert(Decl {
                    name,
                    params: vec![prefix],
                    ty: sort,
                    kind,
                    unsafe_: i % 2 == 0,
                    partial: i % 3 == 0,
                    identity: None,
                })
                .unwrap();
            input.count += 1;
        }
        input
    }
    #[test]
    fn loading_restores_canonical_free_variable_nodes() {
        let mut original = fixture();
        let free = original.t.free_variable(5).unwrap();
        let mut loaded = from_image(encoded(&original), NonZeroUsize::MIN).unwrap();
        assert_eq!(loaded.t.free_names.get(&(5, 0, 0)), Some(free));
        let len = loaded.t.node_len();
        assert_eq!(loaded.t.free_variable(5), Some(free));
        assert_eq!(loaded.t.node_len(), len);
    }

    #[test]
    fn loading_restores_every_free_variable_pair() {
        let mut original = fixture();
        let free: Vec<_> = [5, 7, 9].into_iter().map(|v| (v, original.t.free_variable(v).unwrap())).collect();
        let loaded = from_image(encoded(&original), NonZeroUsize::MIN).unwrap();
        for (v, node) in free {
            assert_eq!(loaded.t.free_names.get(&(v, 0, 0)), Some(node));
        }
    }

    #[test]
    fn colliding_term_hints_survive_fork_rewind_and_snapshot() {
        use crate::verified_node_eq::fingerprint;

        let mut input = Input::new(NonZeroUsize::MIN);
        let sort = Node::Sort(0);
        let bound = Node::Bound((fingerprint(&sort) as u32)
            .wrapping_sub(fingerprint(&Node::Bound(0)) as u32));
        assert_ne!(fingerprint(&sort), fingerprint(&bound));
        assert_eq!(fingerprint(&sort) as u32, fingerprint(&bound) as u32);
        let first = input.t.node(sort.clone());
        input.t.freeze();
        let checkpoint = input.t.checkpoint();
        let (mut fork, lease) = input.t.fork_leased();
        let second = input.t.node(bound.clone());
        assert_ne!(first, second);
        assert_eq!(fork.node(bound.clone()), second);
        assert_eq!(fork.node(sort.clone()), first);
        drop(fork);
        input.t.retire(lease);
        input.t.freeze();
        assert_eq!(input.t.node(sort.clone()), first);

        let mut loaded = from_image(encoded(&input), NonZeroUsize::MIN).unwrap();
        assert_eq!(loaded.t.node(bound.clone()), second);
        assert_eq!(loaded.t.node(sort.clone()), first);
        let third = loaded.t.node(Node::Bound(0));
        let mut reloaded = from_image(encoded(&loaded), NonZeroUsize::MIN).unwrap();
        assert_eq!(reloaded.t.node(sort.clone()), first);
        assert_eq!(reloaded.t.node(bound.clone()), second);
        assert_eq!(reloaded.t.node(Node::Bound(0)), third);

        input.t.rewind(checkpoint);
        assert_eq!(input.t.node(Node::Bound(0)), second);
        assert_eq!(input.t.node(sort), first);
        assert_ne!(input.t.node(bound), second);
    }

    #[test]
    fn hint_sections_match_full_sort_with_shadowed_and_packed_heads() {
        use crate::{hint_index, verified_node_eq::fingerprint};

        let sort = Node::Sort(0);
        let tag = fingerprint(&sort) as u32;
        let bound = Node::Bound(tag.wrapping_sub(fingerprint(&Node::Bound(0)) as u32));
        assert_eq!(fingerprint(&bound) as u32, tag);
        assert_ne!(fingerprint(&bound), fingerprint(&sort));

        // Put the older collision in the mutable base or the separate image index.
        for packed in [false, true] {
            let mut input = Input::new(NonZeroUsize::MIN);
            let first = input.t.node(sort.clone());
            let other = input.t.node(Node::Bound(7));
            input.t.freeze();
            if packed {
                input = from_image(encoded(&input), NonZeroUsize::MIN).unwrap();
            }
            let (fork, lease) = input.t.fork_leased();
            let before = encoded(&input);
            let checkpoint = input.t.checkpoint();
            let second = input.t.node(bound.clone());
            assert_ne!(first, second);
            input.t.node(Node::App(other, second));
            let unhinted = input.t.import_node_with_hints(Node::Bound(9), false);

            let nodes = input.t.node_len() as u32;
            let names = input.env.names().len() as u32;
            let entries = (0..nodes).filter(|&id| id != unhinted).map(|id| {
                let node = input.t.unpack(id);
                (hint_index::key(&node, nodes, names).unwrap(), fingerprint(&node), id)
            }).collect();
            let (directory, records) = hint_index::build(entries, hint_index::keys(nodes, names));
            let image = encoded(&input);
            assert_eq!(image.u32s(HINTS), records);
            assert_eq!(image.u32s(HINT_TABLE), directory);

            // Popping the collision restores the same ID in the tail and in the shared base.
            input.t.rewind(checkpoint);
            let restored = encoded(&input);
            assert_eq!(restored.u32s(HINTS), before.u32s(HINTS));
            assert_eq!(restored.u32s(HINT_TABLE), before.u32s(HINT_TABLE));
            if !packed {
                assert_eq!(input.t.hints.heads.get_local(&tag), Some(&first));
                let mut heads = input.t.hints.heads.local_entries();
                let mut restored_heads = Vec::new();
                while let Some((key, id)) = heads.next() {
                    if key == tag {
                        restored_heads.push(id);
                    }
                }
                assert_eq!(restored_heads, [first]);
            }
            drop(fork);
            input.t.retire(lease);
        }
    }

    #[test]
    fn extending_hint_buckets_match_full_sort_on_fingerprint_and_id_ties() {
        use crate::{hint_index, verified_node_eq::fingerprint};

        // These distinct two-limb naturals have the same polynomial fingerprint.
        let a = Node::Nat(Arc::new(BigUint::new(vec![2_954_322_389, 1])));
        let b = Node::Nat(Arc::new(BigUint::new(vec![0, 2_870_863_338])));
        let hash = fingerprint(&a);
        assert_eq!(fingerprint(&b), hash);
        let c = Node::Bound((hash as u32).wrapping_sub(fingerprint(&Node::Bound(0)) as u32));
        assert_eq!(fingerprint(&c) as u32, hash as u32);
        assert_ne!(fingerprint(&c), hash);

        // A chain already visits newer IDs first. Start in the opposite order here so dropping
        // the ID tiebreak changes the result. All of these nodes belong to the final leaf bucket.
        let mut leaves = Input::new(NonZeroUsize::MIN);
        let older = leaves.t.node(a.clone());
        let newer = leaves.t.node(b.clone());
        let mut ids = vec![older, newer, leaves.t.node(c.clone())];
        for digit in [1u32, 2, 3] {
            let prefix = crate::verified_node_eq::mix_hint(10, u64::from(digit));
            let high = (hash as u32).wrapping_sub(crate::verified_node_eq::mix_hint(prefix, 0) as u32);
            let n = Node::Nat(Arc::new(BigUint::new(vec![digit, high])));
            assert_eq!(fingerprint(&n) as u32, hash as u32);
            assert_ne!(fingerprint(&n), hash);
            ids.push(leaves.t.node(n));
        }
        let mut pairs: Vec<_> = ids.iter().map(|&id| (0, id)).collect();
        encode::order_hint_bucket(&leaves, &mut pairs);
        ids.sort_unstable_by_key(|&id| (fingerprint(&leaves.t.unpack(id)), std::cmp::Reverse(id)));
        assert_eq!(pairs, ids.iter().map(|&id| (hash as u32, id)).collect::<Vec<_>>());

        // Exercise the same tie within the mutable bucket and across the merge with the base.
        for split in [false, true] {
            let mut input = Input::new(NonZeroUsize::MIN);
            let f = input.t.node(Node::Sort(0));
            if split {
                input.t.node(a.clone());
            }
            let mut input = from_image(encoded(&input), NonZeroUsize::MIN).unwrap();
            let base_count = input.t.node_len();
            let older = input.t.node(a.clone());
            assert_eq!((older as usize) < base_count, split);
            input.t.node(c.clone());
            let newer = input.t.node(b.clone());
            assert!(older < newer);
            let name = input.env.name("HintBucket");
            let constant = input.t.constant(name, &[]);
            input.t.node(Node::Lam(newer, older));
            input.t.node(Node::Pi(older, newer));
            input.t.node(Node::Let(constant, older, newer));
            input.t.node(Node::Proj(name, 0, constant));
            // Many applications share one key, alongside singleton and empty buckets.
            for i in 0..4096 {
                let x = input.t.node(Node::Bound(i));
                input.t.node(Node::App(f, x));
            }
            let nodes = input.t.node_len() as u32;
            let names = input.env.names().len() as u32;
            let entries = (0..nodes).map(|id| {
                let node = input.t.unpack(id);
                (hint_index::key(&node, nodes, names).unwrap(), fingerprint(&node), id)
            }).collect();
            let (directory, records) = hint_index::build(entries, hint_index::keys(nodes, names));
            let image = encoded(&input);
            assert_eq!(image.u32s(HINTS), records);
            assert_eq!(image.u32s(HINT_TABLE), directory);
        }
    }

    #[test]
    fn the_hint_index_finds_the_nodes_hash_consing_found() {
        use crate::verified_node_eq::fingerprint;

        let mut input = fixture();
        // Large buckets (applications of a few heads) and fingerprints equal in their low word.
        let heads: Vec<u32> = (0..4).map(|i| input.t.node(Node::Bound(100_000 + i))).collect();
        for i in 0..4000u32 {
            let x = input.t.node(Node::Bound(i));
            input.t.node(Node::App(heads[(i % 4) as usize], x));
            input.t.node(Node::Lam(x, heads[(i % 4) as usize]));
        }
        let sort = Node::Sort(0);
        input.t.node(sort.clone());
        input.t.node(Node::Bound((fingerprint(&sort) as u32).wrapping_sub(fingerprint(&Node::Bound(0)) as u32)));
        input.t.freeze();
        let nodes: Vec<Node> = (0..input.t.node_len()).map(|i| input.t.unpack(i as u32)).collect();
        let mut loaded = from_image(encoded(&input), NonZeroUsize::MIN).unwrap();
        let mut reloaded = from_image(encoded(&loaded), NonZeroUsize::MIN).unwrap();
        let mut checked = 0;
        for n in nodes.into_iter().filter(|n| !matches!(n, Node::Free(_))) {
            let expected = input.t.node(n.clone());
            assert_eq!(loaded.t.node(n.clone()), expected, "{n:?}");
            assert_eq!(reloaded.t.node(n), expected);
            checked += 1;
        }
        assert!(checked > 12_000);
    }
    #[test]
    fn a_malformed_hint_index_is_a_miss() {
        let input = fixture();
        let nodes: Vec<Node> = (0..input.t.node_len()).map(|i| input.t.unpack(i as u32)).collect();
        let mut image = Arc::try_unwrap(encoded(&input)).ok().expect("a fresh image");
        let keys = image.u32s(HINT_TABLE).len();
        let records = image.u32s(HINTS).len() / 2;
        // Offsets running backwards and past the records, and ids past the nodes.
        image.sections[HINT_TABLE - 1] = Data::U32(Arc::new((0..keys as u32).map(|k| (keys as u32 - k) * 7).collect()));
        image.sections[HINTS - 1] = Data::U32(Arc::new((0..records as u32 * 2).map(|i| if i % 2 == 0 { i } else { u32::MAX - i }).collect()));
        let mut loaded = from_image(Arc::new(image), NonZeroUsize::MIN).unwrap();
        for n in nodes.into_iter().filter(|n| !matches!(n, Node::Free(_))) {
            let id = loaded.t.node(n.clone());
            assert_eq!(loaded.t.unpack(id), n);
        }
    }
    #[test]
    fn page_budget_preserves_pinned_views_and_committed_overlays() {
        use crate::storage::PageCache;

        let original = fixture();
        let mut input = from_image(encoded(&original), NonZeroUsize::MIN).unwrap();
        let base_decl = input.env.name("decl5");
        let added_name = input.env.name("extension");
        let added_term = input.t.node(Node::Bound(9999));
        let mut decl = input.env.get(base_decl).unwrap().clone();
        decl.name = added_name;
        input.env.insert(decl).unwrap();
        input.t.freeze();

        for i in 0..original.t.node_len() {
            assert_eq!(input.t.unpack(i as u32), original.t.unpack(i as u32));
            assert_eq!(input.t.meta_at(i as u32), original.t.meta_at(i as u32));
        }
        // A view of a fork holds the pages it reads through the first trim.
        let (fork, lease) = input.t.fork_leased();
        let frozen = fork.frozen();
        let held = frozen.packed()[17];
        let bytes = frozen.packed().pages().unwrap().bytes();
        assert!(bytes > 0);
        crate::parse::pages::trim(&mut input, bytes);
        assert_eq!(held, original.t.packed_ref(17));
        assert_eq!(input.env.decls().pages().unwrap().bytes(), 0);
        assert_eq!(input.env.name_intern.pages().unwrap().bytes(), 0);

        // The fork's family is retired before the second trim, which then finds the pages unheld.
        drop(frozen);
        drop(fork);
        input.t.retire(lease);
        crate::parse::pages::trim(&mut input, 0);
        assert_eq!(input.t.packed_base().decoded_pages(), 0);
        assert_eq!(input.t.extra_base().decoded_pages(), 0);
        assert_eq!(input.t.node(Node::Bound(9999)), added_term);
        assert_eq!(input.env.name("extension"), added_name);
        assert_eq!(input.env.get(added_name).unwrap().name, added_name);
        assert_eq!(input.env.get(base_decl).unwrap().name, base_decl);
        for i in 0..original.t.node_len() {
            assert_eq!(input.t.unpack(i as u32), original.t.unpack(i as u32));
            assert_eq!(input.t.meta_at(i as u32), original.t.meta_at(i as u32));
        }
        // Packed term tables are read uncached by value; packed pages stay empty.
        let packed = input.t.packed_base().pages().unwrap();
        assert_eq!(packed.bytes(), 0);
    }

    #[test]
    fn oversized_literal_payload_counts_toward_the_page_budget() {
        let mut original = Input::new(NonZeroUsize::MIN);
        let s = Arc::new("x".repeat(65536));
        let id = original.t.node(Node::Str(s.clone()));
        let mut input = from_image(encoded(&original), NonZeroUsize::MIN).unwrap();
        assert_eq!(input.t.unpack(id), Node::Str(s.clone()));
        crate::parse::pages::trim(&mut input, s.len() / 2);
        assert_eq!(input.t.strs_base().decoded_pages(), 0);
        assert_eq!(input.t.unpack(id), Node::Str(s));
    }

    #[test]
    fn flat_roundtrip_preserves_handles_safety_and_lazy_forks() {
        let original = fixture();
        let mut loaded = from_image(encoded(&original), NonZeroUsize::MIN).unwrap();
        assert_eq!(loaded.t.packed_base().decoded_pages(), 0);
        assert_eq!(original.count, loaded.count);
        for i in 0..original.t.node_len() {
            assert_eq!(original.t.unpack(i as u32), loaded.t.unpack(i as u32));
            assert_eq!(original.t.meta_at(i as u32), loaded.t.meta_at(i as u32));
        }
        for i in 0..original.t.u.levels.len() {
            assert_eq!(original.t.u.levels[i], loaded.t.u.levels[i]);
            assert_eq!(loaded.t.level(original.t.u.levels[i]), i as u32);
        }
        for i in 0..original.env.names().len() {
            assert_eq!(original.env.names()[i], loaded.env.names()[i]);
            assert!(original.env.same_name(i as u32, &loaded.env, i as u32));
            assert_eq!(
                loaded.env.name_intern.get(&original.env.name_keys()[i]),
                Some(&(i as u32))
            );
        }
        for (name, d) in original.env.decls().iter() {
            assert_eq!(format!("{d:?}"), format!("{:?}", loaded.env.decls()[name]));
        }
        let prefix = original.env.name_map()["test"];
        assert_eq!(loaded.t.constant(prefix, &[0, 1]), 1);
        let frozen_overlay = loaded.t.app(1, 0);
        let expected = loaded.t.unpack(frozen_overlay);
        let checkpoint = loaded.t.checkpoint();
        loaded.t.freeze();
        let (mut fork, fork_lease) = loaded.t.fork_leased();
        assert_eq!(fork.unpack(frozen_overlay), expected);
        assert!(fork.try_view_node(u32::MAX).is_none());
        assert!(fork.try_view_node(checkpoint.storage.packed as u32).is_none());
        let added = fork.app(0, 0);
        assert_eq!(fork.unpack(added), Node::App(0, 0));
        assert_eq!(loaded.t.node_len(), checkpoint.storage.packed);
        fork.rewind(checkpoint);
        assert_eq!(fork.node_len(), checkpoint.storage.packed);
        assert_eq!(fork.app(0, 1), added);
        drop(fork);
        loaded.t.retire(fork_lease);
        let (snapshot, snapshot_lease) = loaded.env.snapshot_for_checking();
        let new_name = loaded.env.name("new.name");
        assert!(snapshot.name_map().get("new.name").is_none());
        assert_eq!(loaded.env.name_map().get("new.name"), Some(&new_name));
        let old = loaded.env.name_map()["decl0"];
        assert!(loaded.env.decls_mut().remove(&old));
        assert!(loaded.env.decls().get(&old).is_none());
        assert!(snapshot.decls().get(&old).is_some());
        drop(snapshot);
        loaded.env.retire_snapshot(snapshot_lease);
    }
    #[test]
    fn loader_rejects_bad_envelopes_before_records_are_decoded() {
        let good = encode(&fixture(), &[], &[], (0, 0), io::Cursor::new(Vec::new())).unwrap().into_inner();
        // Magic, version, hash, ABI, source identity, section id/width/count/offset.
        for offset in [0, 8, 16, 40, 48, 88, 96, 104, 112] {
            let mut damaged = good.clone();
            damaged[offset] ^= 0x80;
            assert!(Image::load(flat::owned(&damaged), (0, 0)).is_err(), "offset {offset}");
        }
        assert!(Image::load(flat::owned(&good[..good.len() - 1]), (0, 0)).is_err());
        let mut appended = good;
        appended.push(0);
        assert!(Image::load(flat::owned(&appended), (0, 0)).is_err());
    }
    #[test]
    fn fresh_export_indices_and_checked_extension_survive_loading() {
        let text=b"{\"meta\":{\"format\":{\"version\":\"3.1.0\"}}}\n{\"in\":1,\"str\":{\"pre\":0,\"str\":\"Dependency\"}}\n{\"ie\":0,\"sort\":0}\n{\"axiom\":{\"name\":1,\"levelParams\":[],\"type\":0,\"isUnsafe\":false}}\n";
        let mut original = Input::new(NonZeroUsize::MIN);
        original.read(&text[..], None).unwrap();
        let mut input = from_image(encoded(&original), NonZeroUsize::MIN).unwrap();
        let extension=b"{\"meta\":{\"format\":{\"version\":\"3.1.0\"}}}\n{\"in\":1,\"str\":{\"pre\":0,\"str\":\"Extension\"}}\n{\"in\":2,\"str\":{\"pre\":0,\"str\":\"Dependency\"}}\n{\"ie\":0,\"sort\":0}\n{\"ie\":1,\"const\":{\"name\":2,\"us\":[]}}\n{\"def\":{\"name\":1,\"levelParams\":[],\"type\":0,\"value\":1,\"hints\":\"abbrev\",\"safety\":\"safe\",\"all\":[1]}}\n";
        input.read(&extension[..], None).unwrap();
        assert_eq!(input.count, 2);
        assert!(input.env.get(input.env.name_map()["Extension"]).is_ok());
    }
    #[test]
    fn uninterpreted_definitions_keep_unsafe_and_partial_flags() {
        use crate::declaration::{Declaration, Safety, Signature};
        let mut original = Input::new(NonZeroUsize::MIN);
        let prop = original.t.node(Node::Sort(0));
        for (label, safety) in [("unsafe", Safety::Unsafe), ("partial", Safety::Partial)] {
            let name = original.env.name(label);
            original.declare(Declaration::Definition {
                signature: Signature { name, params: vec![], ty: prop },
                value: prop,
                hints: Hints::Abbrev,
                safety,
            }).unwrap();
        }
        original.flush().unwrap();
        let input = from_image(encoded(&original), NonZeroUsize::MIN).unwrap();
        let unsafe_decl = input.env.get(input.env.name_map()["unsafe"]).unwrap();
        assert!(unsafe_decl.unsafe_);
        assert!(!unsafe_decl.partial);
        let partial = input.env.get(input.env.name_map()["partial"]).unwrap();
        assert!(partial.partial);
        assert!(!partial.unsafe_);
    }
    #[test]
    fn encoding_a_mapped_base_does_not_populate_decoded_pages() {
        let original = encode(&fixture(), &[], &[], (0, 0), io::Cursor::new(Vec::new())).unwrap().into_inner();
        let loaded = from_image(Image::load(flat::owned(&original), (0, 0)).unwrap(), NonZeroUsize::MIN).unwrap();
        let reencoded = encode(&loaded, &[], &[], (0, 0), io::Cursor::new(Vec::new()))
            .unwrap()
            .into_inner();
        assert_eq!(reencoded, original);
        assert_eq!(loaded.t.decoded_pages_counts(), [0; 6]);
        assert_eq!(loaded.t.u.levels.base().decoded_pages(), 0);
        assert_eq!(loaded.env.names().base().decoded_pages(), 0);
        assert_eq!(loaded.env.name_keys().base().decoded_pages(), 0);
        assert_eq!(crate::storage::PageCache::pages(loaded.env.decls()).unwrap().decoded_pages(), 0);
    }

    #[test]
    fn prefix_byte_copy_matches_full_encode_and_handles_escapes_and_mutations() {
        use crate::verified_node_eq::fingerprint;

        let extend = |input: &mut Input| {
            let p = input.env.name("ext_prefix");
            let s_name = input.env.str_name(p, "sub");
            let _n_name = input.env.num_name(p, BigUint::from(1u32) << 100);
            let l_new = input.t.level(Univ::Param(s_name));
            let l_max = input.t.max(l_new, 1);

            let sort = input.t.node(Node::Sort(l_max));
            let c_empty = input.t.constant(s_name, &[]);
            let c_one = input.t.constant(s_name, &[l_new]);
            let c_args = input.t.constant(s_name, &[0, l_new, l_max]);
            let b0 = input.t.node(Node::Bound(0));
            let b29 = input.t.node(Node::Bound(29));
            let b45 = input.t.node(Node::Bound(45));
            let b70 = input.t.node(Node::Bound(70));
            let b70k = input.t.node(Node::Bound(70_000));
            let app = input.t.app(c_args, b29);
            let _app_one = input.t.app(c_one, b45);
            let _app_hi = input.t.app(c_empty, b70);
            let _app_wide = input.t.app(c_empty, b70k);
            let _lam = input.t.node(Node::Lam(sort, app));
            let _pi = input.t.node(Node::Pi(sort, b0));
            let _let0 = input.t.node(Node::Let(sort, c_empty, 0));
            let _let1 = input.t.node(Node::Let(sort, c_empty, app));
            let _proj0 = input.t.node(Node::Proj(s_name, 0, 0));
            let _proj1 = input.t.node(Node::Proj(s_name, 2, app));
            let _nat0 = input.t.node(Node::Nat(Arc::new(BigUint::from(0u32))));
            let _nat_big = input.t.node(Node::Nat(Arc::new(BigUint::from(1u32) << 200)));
            let _str0 = input.t.node(Node::Str(Arc::new(String::new())));
            let _str1 = input.t.node(Node::Str(Arc::new("dense-utf8-λ".into())));
            let _free = input.t.free_variable(42).unwrap();
            let free_sat = input.t.free_variable(200).unwrap();
            let _app_free_sat = input.t.app(c_empty, free_sat);

            // Add a node whose low 32-bit fingerprint collides with base Node::Sort(0).
            let colliding = Node::Bound(
                (fingerprint(&Node::Sort(0)) as u32).wrapping_sub(fingerprint(&Node::Bound(0)) as u32),
            );
            input.t.node(colliding);

            // Add a Recursor declaration with rules (exercises pool.words_pos() with non-zero base).
            let rec_name = input.env.name("ext_recursor");
            input
                .env
                .insert(Decl {
                    name: rec_name,
                    params: vec![p, s_name],
                    ty: sort,
                    kind: Kind::Recursor {
                        params: 1,
                        indices: 0,
                        motives: 1,
                        minors: 1,
                        rules: vec![Rule { ctor: s_name, nfields: 2, rhs: c_empty }],
                        k: false,
                        induct: p,
                    },
                    unsafe_: false,
                    partial: true,
                    identity: Some(Arc::new(Identity::Body { value: c_args, theorem: true })),
                })
                .unwrap();
            input.count += 1;
            input.t.freeze();
        };

        let mut full = fixture();
        let img1 = encoded(&full);
        let mut incremental = from_image(img1, NonZeroUsize::MIN).unwrap();

        extend(&mut full);
        extend(&mut incremental);

        let decoded_before = (
            incremental.t.decoded_pages_counts(),
            incremental.t.u.levels.base().decoded_pages(),
            incremental.env.names().base().decoded_pages(),
            incremental.env.name_keys().base().decoded_pages(),
            crate::storage::PageCache::pages(incremental.env.decls()).unwrap().decoded_pages(),
        );
        let full_bytes = encode(&full, b"reg", &[], (7, 8), io::Cursor::new(Vec::new())).unwrap().into_inner();
        let inc_bytes = encode(&incremental, b"reg", &[], (7, 8), io::Cursor::new(Vec::new())).unwrap().into_inner();

        // Prefix byte-copy did not populate any additional decoded page cache on `incremental`.
        let decoded_after = (
            incremental.t.decoded_pages_counts(),
            incremental.t.u.levels.base().decoded_pages(),
            incremental.env.names().base().decoded_pages(),
            incremental.env.name_keys().base().decoded_pages(),
            crate::storage::PageCache::pages(incremental.env.decls()).unwrap().decoded_pages(),
        );
        assert_eq!(decoded_after, decoded_before);

        let full_img = Image::load(flat::owned(&full_bytes), (7, 8)).unwrap();
        let inc_img = Image::load(flat::owned(&inc_bytes), (7, 8)).unwrap();
        for sec in [
            PACKED_NODES, EXTRA, LEVEL_ARGS, WIDE_MASKS, LEVELS, HINTS, HINT_TABLE,
            LEVEL_TABLE, NAME_TABLE, DISPLAY_TABLE, DECL_INDEX, FREE_NAMES, FREE_BOUNDS,
        ] {
            assert_eq!(inc_img.section_bytes(sec), full_img.section_bytes(sec), "section {sec} mismatch");
        }

        let mut from_full = from_image(full_img, NonZeroUsize::MIN).unwrap();
        let mut from_inc = from_image(inc_img, NonZeroUsize::MIN).unwrap();
        assert_eq!(from_inc.count, from_full.count);
        assert_eq!(from_inc.t.node_len(), from_full.t.node_len());
        assert_eq!(from_full.t.node_len(), full.t.node_len());
        for i in 0..from_full.t.node_len() as u32 {
            assert_eq!(from_full.t.unpack(i), full.t.unpack(i), "full truth node {i}");
            assert_eq!(from_full.t.meta_at(i), full.t.meta_at(i), "full truth meta {i}");
            assert_eq!(from_inc.t.unpack(i), from_full.t.unpack(i), "node {i}");
            assert_eq!(from_inc.t.meta_at(i), from_full.t.meta_at(i), "meta {i}");
        }
        for i in 0..from_full.t.u.levels.len() {
            assert_eq!(from_inc.t.u.levels[i], from_full.t.u.levels[i], "level {i}");
        }
        for i in 0..from_full.env.names().len() {
            assert_eq!(from_inc.env.names()[i], from_full.env.names()[i], "display {i}");
            assert_eq!(from_inc.env.name_keys()[i], from_full.env.name_keys()[i], "name key {i}");
        }
        for (name, d) in from_full.env.decls().iter() {
            assert_eq!(format!("{d:?}"), format!("{:?}", from_inc.env.decls()[name]), "decl {name}");
        }
        assert_eq!(from_inc.t.free_variable(42), from_full.t.free_variable(42));
        assert_eq!(from_inc.t.free_variable(100), from_full.t.free_variable(100));

        // Shadow and remove base decls on an image-backed input and verify re-encoding reflects both.
        let decl0 = from_inc.env.name_map()["decl0"];
        let decl1 = from_inc.env.name_map()["decl1"];
        assert!(from_inc.env.decls_mut().remove(&decl0));
        let mut replacement = (*from_inc.env.decls()[&decl1]).clone();
        replacement.partial = !replacement.partial;
        from_inc.env.decls_mut().insert(decl1, Arc::new(replacement.clone()));
        let mutated = from_image(encoded(&from_inc), NonZeroUsize::MIN).unwrap();
        assert!(mutated.env.decls().get(&decl0).is_none());
        assert_eq!(mutated.env.decls()[&decl1].partial, replacement.partial);
    }

    #[test]
    fn malformed_packed_nodes_and_side_indices_are_rejected() {
        use crate::scope_backend::{ALL_VARIABLES, PackedKind};
        const WIDE_BIT_TEST: u32 = 1 << 31;
        let mut image = Arc::try_unwrap(encoded(&fixture())).ok().expect("fresh image");
        let orig = image.u32s(PACKED_NODES).to_vec();

        // Invalid PackedKind discriminant (11).
        let mut bad = orig.clone();
        bad[3] = 11;
        image.sections[PACKED_NODES - 1] = Data::U32(Arc::new(bad));
        assert!(std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| decode_packed_node(&image, 0))).is_err());

        // Out-of-bounds EXTRA index on Let.
        let mut bad = orig.clone();
        bad[1] = u32::MAX;
        bad[3] = u32::from(PackedKind::Let.to_u8());
        image.sections[PACKED_NODES - 1] = Data::U32(Arc::new(bad));
        assert!(std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| decode_packed_node(&image, 0))).is_err());

        // Out-of-bounds WIDE_MASKS index.
        let mut bad = orig.clone();
        bad[2] = WIDE_BIT_TEST | 0x00FF_FFFF;
        bad[3] = u32::from(PackedKind::Sort.to_u8());
        image.sections[PACKED_NODES - 1] = Data::U32(Arc::new(bad));
        assert!(std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| decode_packed_node(&image, 0))).is_err());

        // Non-canonical WideMask values: below (1 << 31), equal to ALL_VARIABLES, and rng > 64.
        let orig_wide = image.u64s(WIDE_MASKS).to_vec();
        for (mask_val, rng_val) in [
            (0u64, 1u32),
            ((1u64 << 31) - 1, 31u32),
            (ALL_VARIABLES, 64u32),
            (1u64 << 35, 65u32),
        ] {
            image.sections[WIDE_MASKS - 1] = Data::U64(Arc::new(vec![mask_val]));
            let mut bad = orig.clone();
            bad[0] = 0;
            bad[1] = 0;
            bad[2] = WIDE_BIT_TEST; // WideMask(0)
            bad[3] = u32::from(PackedKind::Sort.to_u8()) | (rng_val << 16);
            image.sections[PACKED_NODES - 1] = Data::U32(Arc::new(bad));
            assert!(
                std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| decode_packed_node(&image, 0))).is_err(),
                "expected reject for WideMask({mask_val:#x}, rng={rng_val})"
            );
        }
        // Invalid WideBound tag (rng == u16::MAX with u == U_ALL or without WIDE_BIT) and value < u16::MAX.
        image.sections[WIDE_MASKS - 1] = Data::U64(Arc::new(vec![u64::from(u16::MAX) - 1]));
        for u_val in [0u32, u32::MAX, WIDE_BIT_TEST] {
            let mut bad = orig.clone();
            bad[0] = 0;
            bad[1] = 0;
            bad[2] = u_val;
            bad[3] = u32::from(PackedKind::Sort.to_u8()) | (u32::from(u16::MAX) << 16);
            image.sections[PACKED_NODES - 1] = Data::U32(Arc::new(bad));
            assert!(
                std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| decode_packed_node(&image, 0))).is_err(),
                "expected reject for WideBound(u={u_val:#x})"
            );
        }
        image.sections[WIDE_MASKS - 1] = Data::U64(Arc::new(orig_wide));

        // Out-of-bounds LEVEL_ARGS offset on Const.
        let mut bad = orig.clone();
        bad[1] = 0x00FF_FFFF;
        bad[3] = u32::from(PackedKind::Const.to_u8());
        image.sections[PACKED_NODES - 1] = Data::U32(Arc::new(bad));
        assert!(std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| decode_packed_node(&image, 0))).is_err());

        // Out-of-bounds NATS / STRS indices.
        for kind in [PackedKind::Nat, PackedKind::Str] {
            let mut bad = orig.clone();
            bad[0] = u32::MAX;
            bad[1] = 0;
            bad[3] = u32::from(kind.to_u8());
            image.sections[PACKED_NODES - 1] = Data::U32(Arc::new(bad));
            assert!(std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| decode_packed_node(&image, 0))).is_err());
        }
    }

    #[test]
    fn freeze_thaw_preserves_unfrozen_saturated_free_nodes() {
        let mut input = Input::new(NonZeroUsize::MIN);
        let sort = input.t.node(Node::Sort(0));
        // Push unfrozen saturated free nodes (free = 127 and 201) without calling `input.t.freeze()`.
        let f126 = input.t.free_variable(126).unwrap();
        let f200 = input.t.free_variable(200).unwrap();
        let app = input.t.app(sort, f200);

        let frozen = freeze(input).unwrap_or_else(|(e, _)| panic!("{e}"));
        let mut thawed = thaw(&frozen, NonZeroUsize::MIN);
        let len_after_thaw = thawed.t.node_len();

        assert_eq!(thawed.t.free_at(f126), 127);
        assert_eq!(thawed.t.free_at(f200), 201);
        assert_eq!(thawed.t.free_at(app), 201);
        assert_eq!(thawed.t.meta_at(f126).free, 127);
        assert_eq!(thawed.t.meta_at(f200).free, 201);
        assert_eq!(thawed.t.meta_at(app).free, 201);
        // Inherited `free_names` returns the exact saturated node without reallocating.
        assert_eq!(thawed.t.free_variable(126), Some(f126));
        assert_eq!(thawed.t.free_variable(200), Some(f200));
        assert_eq!(thawed.t.node_len(), len_after_thaw);

        // Encoding the thawed input also preserves all saturated bounds.
        let reloaded = from_image(encoded(&thawed), NonZeroUsize::MIN).unwrap();
        assert_eq!(reloaded.t.free_at(f126), 127);
        assert_eq!(reloaded.t.free_at(f200), 201);
        assert_eq!(reloaded.t.free_at(app), 201);
    }

    #[test]
    fn image_load_rejects_inconsistent_counts_and_rewind_encodes_cleanly() {
        // Negative Image::load count check: corrupt FREE_BOUNDS count above PACKED_NODES count.
        let mut bytes = encode(&fixture(), b"reg", &[], (1, 2), io::Cursor::new(Vec::new())).unwrap().into_inner();
        // Header: 8B magic + 8B version + 24B hash + 6*8B metadata = 88B, then 20 * 32B section entries.
        // Section 19 (FREE_BOUNDS, index 18) starts at 88 + 18 * 32 = 664; its `n` field is at +16 = 680.
        let bad_n = (u32::MAX as u64).to_le_bytes();
        bytes[680..688].copy_from_slice(&bad_n);
        assert!(Image::load(flat::owned(&bytes), (1, 2)).is_err());

        // Rewind-then-encode on an image-backed input preserves exact prefix and remaining suffix.
        let mut inc = image_backed();
        let base_nodes = inc.t.node_len();
        let kept = inc.t.node(Node::Bound(4242));
        let cp = inc.t.checkpoint();
        let _discarded = inc.t.node(Node::Bound(4243));
        inc.t.rewind(cp);
        inc.t.freeze();
        assert_eq!(inc.t.node_len(), base_nodes + 1);
        let roundtripped = from_image(encoded(&inc), NonZeroUsize::MIN).unwrap();
        assert_eq!(roundtripped.t.node_len(), base_nodes + 1);
        assert_eq!(roundtripped.t.unpack(kept), inc.t.unpack(kept));
        assert_eq!(roundtripped.t.meta_at(kept), inc.t.meta_at(kept));
    }

    /// Load the same terms with distinct process limits. Even a process that
    /// refuses every literal must be able to authorize native arithmetic.
    #[test]
    fn nat_limit_across_queries_and_frozen_verdicts() {
        use num_bigint::BigUint;
        const IMAGE: &str = "LEAP_TEST_NAT_IMAGE";
        let Some(path) = std::env::var_os(IMAGE) else {
            // Default 128 MiB limit accepts both Nat alias conversion fixtures (including the 2 ^ 16777217 alias that stock refuses at 128 MiB).
            for fixture in [
                crate::fixtures::text!("tests/nat-alias-conversion"),
                crate::fixtures::text!("tests/nat-big-alias-conversion"),
            ] {
                let (alias_res, _) = Input::new(NonZeroUsize::MIN).read_and_check(fixture.as_bytes(), None);
                alias_res.unwrap();
            }
            let fixture = Fixture::new();
            let mut input = Input::new(NonZeroUsize::MIN);
            input.read(crate::fixtures::text!("tests/nat-init").as_bytes(), None).unwrap();
            let bytes = encode(&input, &[], &[], (0, 0), io::Cursor::new(Vec::new())).unwrap().into_inner();
            fs::write(&fixture.0, bytes).unwrap();
            for limit in ["0", "7", "8", "16", "16 ", "+16", "-1"] {
                let output = std::process::Command::new(std::env::current_exe().unwrap())
                    .args(["--exact", std::thread::current().name().unwrap()])
                    .env(IMAGE, &fixture.0)
                    .env("LEAN_NAT_MAX_SIZE", limit)
                    .output().unwrap();
                assert!(output.status.success() && String::from_utf8_lossy(&output.stdout).contains("1 passed"),
                    "{limit}: {} {}", String::from_utf8_lossy(&output.stdout), String::from_utf8_lossy(&output.stderr));
            }
            return;
        };
        let raw = std::env::var("LEAN_NAT_MAX_SIZE").unwrap();
        if matches!(raw.as_str(), "8" | "16") {
            crate::limits::configure(crate::limits::Rules {}).unwrap();
            crate::limits::configure(crate::limits::Rules {}).unwrap();
        }
        let expected = match raw.as_str() {
            "16 " => crate::limits::DEFAULT_NAT_MAX_SIZE,
            "-1" => u64::MAX,
            text => text.parse().unwrap(),
        };
        let bytes = fs::read(path).unwrap();
        let image = Image::load(flat::owned(&bytes), (0, 0)).unwrap();
        let mut input = from_image(image, NonZeroUsize::MIN).unwrap();
        // Query on a fresh thread before any declaration or main-thread TLS read.
        let mut input = std::thread::spawn(move || {
            use crate::limits::{Limits, Rules, configure, with_limits};
            static FLAG: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);
            let a = input.t.node(Node::Nat((BigUint::from(1u32) << 64usize).into()));
            assert_eq!(input.infer_under(vec![], a, 0).is_ok(), expected >= 16);
            let cfg = Limits::declaring().config;
            assert_eq!(cfg.nat_max_size, expected);
            assert!(cfg.rules == Rules {});
            configure(Rules {}).unwrap();
            with_limits(1, 2, &FLAG, || {
                let inner = Limits::declaring().config;
                assert_eq!(inner.nat_max_size, expected);
                assert!(inner.rules == Rules {});
                with_limits(3, 4, &FLAG, || {
                    let nested = Limits::declaring().config;
                    assert_eq!(nested.nat_max_size, expected);
                    assert!(nested.rules == Rules {});
                });
                assert_eq!(Limits::declaring().config.nat_max_size, expected);
            });
            assert_eq!(Limits::declaring().config.nat_max_size, expected);
            input
        }).join().unwrap();
        let limit = crate::limits::Limits::declaring().config.nat_max_size;
        assert_eq!(limit, expected);
        crate::limits::configure(crate::limits::Rules {}).unwrap();
        let mul = input.env.name_map()["Nat.mul"];
        let pow = input.env.name_map()["Nat.pow"];
        let succ = input.env.name_map()["Nat.succ"];
        let zero_ctor = input.env.name_map()["Nat.zero"];
        let a = input.t.node(Node::Nat((BigUint::from(1u32) << 64usize).into()));
        let max = input.t.node(Node::Nat(BigUint::from(u64::MAX).into()));
        let f = input.t.constant(mul, &[]);
        let partial = input.t.app(f, a);
        let product = input.t.app(partial, a);
        let s = input.t.constant(succ, &[]);
        let z = input.t.constant(zero_ctor, &[]);
        let succ_zero = input.t.app(s, z);
        let next = input.t.app(s, max);
        let one = input.t.node(Node::Nat(BigUint::from(1u32).into()));
        let id = input.t.app(f, one);
        let reducible = input.t.app(id, max);
        let wrapped = input.t.app(s, reducible);
        let checks = |input: &mut Input| {
            assert_eq!(input.whnf_under(vec![], a, 0).unwrap(), a);
            assert_eq!(input.infer_under(vec![], a, 0).is_ok(), limit >= 16);
            assert_eq!(input.infer_under(vec![], one, 0).is_ok(), limit >= 8);
            for (expr, size) in [(succ_zero, 8), (product, 24), (next, 16), (wrapped, 16)] {
                let result = input.whnf_under(vec![], expr, 0);
                if limit < size {
                    let err = result.unwrap_err();
                    assert!(matches!(err, crate::error::Error::Unsupported(_)) && err.to_string().contains("LEAN_NAT_MAX_SIZE"), "{err}");
                } else {
                    result.unwrap();
                }
            }
        };
        crate::native::VERIFICATIONS.with(|n| n.set(0));
        checks(&mut input);
        assert!(crate::native::VERIFICATIONS.with(|n| n.get()) > 0);
        let frozen = freeze(input).unwrap_or_else(|(e, _)| panic!("{e}"));
        for op in [mul, pow] {
            assert_eq!(frozen.verdicts.1.get(&op), Some(&true));
        }
        let mut thawed = thaw(&frozen, NonZeroUsize::new(2).unwrap());
        crate::native::VERIFICATIONS.with(|n| n.set(0));
        checks(&mut thawed);
        checks(&mut thawed);
        assert_eq!(crate::native::VERIFICATIONS.with(|n| n.get()), 0);
        // Conversion-order resource-cutoff regressions: unfolding an alias (`oneAlias` or `big`) to a structurally
        // identical expression avoids numeral reduction, so Leap accepts `oneAlias` at all limits (including 0 and 7,
        // where stock refuses) and accepts `big` at any limit >= 8 (including default 128 MiB, where stock refuses;
        // limits < 8 refuse the 8-byte `2` and `16777217` literals themselves).
        let (alias_res, _) = Input::new(NonZeroUsize::MIN)
            .read_and_check(crate::fixtures::text!("tests/nat-alias-conversion").as_bytes(), None);
        alias_res.unwrap();
        let (big_res, _) = Input::new(NonZeroUsize::MIN)
            .read_and_check(crate::fixtures::text!("tests/nat-big-alias-conversion").as_bytes(), None);
        assert_eq!(big_res.is_ok(), limit >= 8);
        if let Err(err) = big_res {
            assert!(matches!(err, crate::error::Error::Unsupported(_)) && err.to_string().contains("LEAN_NAT_MAX_SIZE"), "{err}");
        }
        // Declaration check (multi-threaded flush) honours the same process limit.
        let cp = thawed.checkpoint().unwrap();
        let def_name = thawed.str_name(0, "TestNatLit");
        let a_thawed = thawed.node(Node::Nat((BigUint::from(1u32) << 64usize).into()));
        let nat_thawed = thawed.t.constant(thawed.env.name_map()["Nat"], &[]);
        thawed.declare(crate::declaration::Declaration::Definition {
            signature: crate::declaration::Signature { name: def_name, params: vec![], ty: nat_thawed },
            value: a_thawed,
            hints: crate::env::Hints::Regular(0),
            safety: crate::declaration::Safety::Safe,
        }).unwrap();
        let decl_res = thawed.flush();
        assert_eq!(decl_res.is_ok(), limit >= 16);
        if let Err(err) = decl_res {
            assert!(err.to_string().contains("LEAN_NAT_MAX_SIZE"), "{err}");
        }
        thawed.rollback(cp).unwrap();
    }

    /// A frozen base carries the native verdicts of the operations it declares into every input thawed from it.
    #[test]
    fn a_thaw_starts_with_the_bases_native_verdicts() {
        let mut input = Input::new(NonZeroUsize::MIN);
        input.read(crate::fixtures::text!("tests/nat-init").as_bytes(), None).unwrap();
        let frozen = freeze(input).unwrap_or_else(|(e, _)| panic!("{e}"));
        let thawed = thaw(&frozen, NonZeroUsize::new(2).unwrap());
        let known = frozen.verdicts.0;
        assert!([known.nat, known.nat_zero, known.nat_succ, known.bool_true, known.bool_false].iter().all(Option::is_some));
        let verdicts = thawed.pooled_verdicts(known);
        assert_eq!(verdicts.len(), 14);
        assert!(verdicts.values().all(|&v| v));
        let refrozen = freeze(thawed).unwrap_or_else(|(e, _)| panic!("{e}"));
        assert_eq!(refrozen.verdicts, frozen.verdicts);
    }

    /// A base frozen while `Nat.mod` is named but not yet declared records no verdict for it, so an input thawed from
    /// the base checks it once it is declared.
    #[test]
    fn a_freeze_records_no_verdict_for_an_undeclared_spelling() {
        let text = crate::fixtures::text!("tests/nat-init");
        let modulo = crate::fixtures::name_id(text, "Nat.mod");
        let cut = text.find(&format!(r#"{{"def":{{"all":[{modulo}],"#)).unwrap();
        let mut input = Input::new(NonZeroUsize::MIN);
        input.read(text[..cut].as_bytes(), None).unwrap();
        let modulo = input.env.name_map()["Nat.mod"];
        assert!(!input.env.contains_decl(modulo));
        let frozen = freeze(input).unwrap_or_else(|(e, _)| panic!("{e}"));
        assert!(!frozen.verdicts.1.contains_key(&modulo));
        assert!(!frozen.verdicts.1.is_empty() && frozen.verdicts.1.values().all(|&v| v));
        let thawed = thaw(&frozen, NonZeroUsize::MIN);
        assert!(!thawed.pooled_verdicts(frozen.verdicts.0).contains_key(&modulo));
    }

    struct TempDir(PathBuf);

    impl TempDir {
        fn new(tag: &str) -> Self {
            static COUNTER: AtomicUsize = AtomicUsize::new(0);
            let pid = std::process::id();
            loop {
                let n = COUNTER.fetch_add(1, Ordering::Relaxed);
                let dir = std::env::temp_dir().join(format!("leap-staging-lock-{tag}-{pid}-{n}"));
                match fs::create_dir(&dir) {
                    Ok(()) => return Self(dir),
                    Err(error) if error.kind() == io::ErrorKind::AlreadyExists => continue,
                    Err(error) => panic!("failed to create temp dir {}: {error}", dir.display()),
                }
            }
        }
    }

    impl Drop for TempDir {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.0);
        }
    }

    struct StagingHook {
        entered: std::sync::mpsc::Sender<()>,
        release: std::sync::mpsc::Receiver<()>,
    }

    thread_local! {
        static STAGING_HOOK: std::cell::RefCell<Option<StagingHook>> = const { std::cell::RefCell::new(None) };
    }

    pub(super) fn on_staged_created() {
        let hook = STAGING_HOOK.with(|slot| slot.borrow_mut().take());
        if let Some(hook) = hook {
            hook.entered.send(()).unwrap();
            hook.release.recv().unwrap();
        }
    }

    /// Deterministic regression for the same-process staging-path aliasing race:
    /// two concurrent `write_bootstrap` calls in one process where writer B's destination
    /// `dest_b = dest_a.<pid>.tmp` is writer A's staging path. A thread-local test-only
    /// rendezvous pauses writer A inside `write_staged` right after `Staged::create` has
    /// created `dest_b`; writer B then performs a nonblocking contention check on
    /// `STAGING_LOCK` before A may proceed, and enters `write_bootstrap(&input_b, &dest_b, ...)`.
    /// If writer A misses the rendezvous, thread-local destruction drops `entered` so
    /// `entered_rx.recv()` fails immediately rather than hanging; if `STAGING_LOCK` is absent
    /// or released early, contention fails deterministically without relying on timing.
    #[test]
    fn write_bootstrap_serializes_aliased_staging_path() {
        use std::sync::{TryLockError, mpsc};

        let dir = TempDir::new("alias");
        let dest_a = dir.0.join("base");
        let dest_b = dir.0.join(format!("base.{}.tmp", std::process::id()));
        let tc_a: Digest = [0x11; 32];
        let tc_b: Digest = [0x22; 32];

        let (entered_tx, entered_rx) = mpsc::channel();
        let (release_tx, release_rx) = mpsc::channel();

        let dest_a_worker = dest_a.clone();
        let worker_a = std::thread::spawn(move || {
            STAGING_HOOK.with(|slot| {
                let prev = slot.borrow_mut().replace(StagingHook { entered: entered_tx, release: release_rx });
                assert!(prev.is_none(), "unexpected active staging hook");
            });
            let input_a = Input::new(NonZeroUsize::MIN);
            write_bootstrap(&input_a, &dest_a_worker, &[], tc_a).unwrap();
            let remaining = STAGING_HOOK.with(|slot| slot.borrow_mut().take().is_some());
            assert!(!remaining, "staging rendezvous hook was not consumed");
        });

        // Rendezvous: writer A is paused inside write_staged immediately after Staged::create(&dest_a).
        // If writer A returns or panics without hitting the hook, its thread-local drops `entered_tx`
        // and recv() immediately fails with Disconnected.
        entered_rx.recv().expect("writer A missed the staging rendezvous");
        assert!(dest_b.exists(), "writer A must have created its staging file at dest_b");

        let (checked_tx, checked_rx) = mpsc::channel();
        let dest_b_worker = dest_b.clone();
        let worker_b = std::thread::spawn(move || {
            let contended = match STAGING_LOCK.try_lock() {
                Err(TryLockError::WouldBlock) => true,
                Ok(guard) => {
                    crate::storage::page_cache::unlock(guard);
                    false
                }
                Err(TryLockError::Poisoned(err)) => {
                    crate::storage::page_cache::unlock(err.into_inner());
                    false
                }
            };
            checked_tx.send(contended).unwrap();
            let input_b = Input::new(NonZeroUsize::MIN);
            write_bootstrap(&input_b, &dest_b_worker, &[], tc_b).unwrap();
        });

        let contended = checked_rx.recv().expect("writer B did not report lock contention");
        let release_res = release_tx.send(());
        let a_res = worker_a.join();
        let b_res = worker_b.join();

        release_res.unwrap();
        a_res.unwrap();
        b_res.unwrap();
        assert!(contended, "STAGING_LOCK must be held while writer A is in the file-producing region");

        let bytes_a = fs::read(&dest_a).unwrap();
        let bytes_b = fs::read(&dest_b).unwrap();
        assert!(load_bootstrap_mapped(flat::owned(&bytes_a), &[], tc_a, NonZeroUsize::MIN).is_ok());
        assert!(load_bootstrap_mapped(flat::owned(&bytes_a), &[], tc_b, NonZeroUsize::MIN).is_err());
        assert!(load_bootstrap_mapped(flat::owned(&bytes_b), &[], tc_b, NonZeroUsize::MIN).is_ok());
        assert!(load_bootstrap_mapped(flat::owned(&bytes_b), &[], tc_a, NonZeroUsize::MIN).is_err());
    }

    /// A panic while `STAGING_LOCK` is held poisons the mutex, and a subsequent `write_bootstrap`
    /// recovers via `PoisonError::into_inner` rather than panicking.
    #[test]
    fn write_bootstrap_recovers_from_poisoned_staging_lock() {
        let _ = std::thread::spawn(|| {
            let _guard = STAGING_LOCK.lock().unwrap_or_else(PoisonError::into_inner);
            panic!("intentional poison");
        })
        .join();

        let dir = TempDir::new("poison");
        let dest = dir.0.join("base");
        let tc: Digest = [0x33; 32];
        let input = Input::new(NonZeroUsize::MIN);
        write_bootstrap(&input, &dest, &[], tc).unwrap();
        let bytes = fs::read(&dest).unwrap();
        assert!(load_bootstrap_mapped(flat::owned(&bytes), &[], tc, NonZeroUsize::MIN).is_ok());
    }

    fn build_bootstrap_replay(
        module_specs: &[(u32, String, usize)],
        toolchain: Digest,
    ) -> (Input, Vec<(u32, Digest)>) {
        use crate::declaration::{Declaration, Signature};
        use crate::parse::artifact::{Import, Module, Provenance};

        let mut replay = Input::new(NonZeroUsize::MIN);
        let mut sections: Vec<(u32, Digest)> = Vec::new();
        let mut committed: Vec<(u32, String, Vec<Import>, Vec<u8>, Digest)> = Vec::new();

        for (i, (index, name, direct_repeats)) in module_specs.iter().enumerate() {
            let mut producer = Input::new(NonZeroUsize::MIN);
            for (dep_idx, dep_name, dep_imports, dep_bytes, dep_hash) in &committed {
                producer.name_native_module(*dep_idx, dep_name).unwrap();
                let dep_mod = Module {
                    index: *dep_idx,
                    name: dep_name,
                    toolchain,
                    imports: dep_imports,
                    partial_axioms: &[],
                    expose_all: true,
                    expose_private_of: &[],
                };
                producer.import_module_artifact(&dep_mod, dep_bytes, *dep_hash).unwrap();
            }
            producer.name_native_module(*index, name).unwrap();
            let imports: Vec<Import> = if *direct_repeats > 0 && !committed.is_empty() {
                vec![Import { module: committed[0].0, hash: committed[0].4 }; *direct_repeats]
            } else {
                Vec::new()
            };
            let module = Module {
                index: *index,
                name,
                toolchain,
                imports: &imports,
                partial_axioms: &[],
                expose_all: true,
                expose_private_of: &[],
            };
            let cp = producer.begin_module_artifact(&module).unwrap();
            let prop = producer.t.node(Node::Sort(0));
            let decl_name = producer.env.name(&format!("Mod{i}.ax"));
            producer
                .declare(Declaration::Axiom {
                    signature: Signature { name: decl_name, params: vec![], ty: prop },
                    unsafe_: false,
                })
                .unwrap();
            producer.flush().unwrap();
            let section = producer.commit_module_artifact(cp, &module, Provenance::Source).unwrap();
            replay.name_native_module(*index, name).unwrap();
            replay.import_module_artifact(&module, &section.bytes, section.hash).unwrap();
            sections.push((*index, section.hash));
            committed.push((*index, name.clone(), imports, section.bytes, section.hash));
        }

        (replay, sections)
    }

    #[test]
    fn write_bootstrap_streamed_matches_materialized_reference_across_boundaries() {
        use crate::parse::artifact::materialize_bootstrap_registry_reference;
        let dir = TempDir::new("stream-ref");
        let tc: Digest = [0x44; 32];

        // Empty registry + all four padding residues (sections.len() % 4 in {0, 1, 2, 3}),
        // including a > 70 KiB module name and > 16,000 direct imports (> 64 KiB chunk flush).
        let long_name = format!("LongMod_{}", "a".repeat(70 * 1024));
        let specs = [
            (1, "M0".to_string(), 0),
            (2, long_name, 16_500),
            (3, "M2".to_string(), 3),
            (4, "M3".to_string(), 1),
        ];

        for count in 0..=specs.len() {
            let (replay, sections) = build_bootstrap_replay(&specs[..count], tc);
            let expected_reg = materialize_bootstrap_registry_reference(&replay, &sections, tc);
            let expected_img = encode(&replay, &expected_reg, &[], BOOTSTRAP_SOURCE, io::Cursor::new(Vec::new()))
                .unwrap()
                .into_inner();

            let dest = dir.0.join(format!("base-{count}"));
            write_bootstrap(&replay, &dest, &sections, tc).unwrap();
            let actual_img = fs::read(&dest).unwrap();
            assert_eq!(actual_img, expected_img, "byte mismatch for {count} sections");

            let loaded = load_bootstrap_mapped(flat::owned(&actual_img), &sections, tc, NonZeroUsize::MIN).unwrap();
            let dest_re = dir.0.join(format!("base-re-{count}"));
            write_bootstrap(&loaded, &dest_re, &sections, tc).unwrap();
            assert_eq!(fs::read(&dest_re).unwrap(), expected_img, "extending re-encode mismatch for {count} sections");
        }
    }

    #[test]
    fn stream_bootstrap_modules_propagates_put_failure() {
        #[derive(Debug)]
        struct FailingSink {
            inner: io::Cursor<Vec<u8>>,
            written: usize,
            limit: usize,
        }
        impl io::Write for FailingSink {
            fn write(&mut self, buf: &[u8]) -> io::Result<usize> {
                if self.written.saturating_add(buf.len()) > self.limit {
                    return Err(io::Error::new(io::ErrorKind::WriteZero, "injected sink failure"));
                }
                let n = self.inner.write(buf)?;
                self.written += n;
                Ok(n)
            }
            fn flush(&mut self) -> io::Result<()> {
                self.inner.flush()
            }
        }
        impl io::Seek for FailingSink {
            fn seek(&mut self, pos: io::SeekFrom) -> io::Result<u64> {
                self.inner.seek(pos)
            }
        }

        #[derive(Debug)]
        struct RecordingSink {
            inner: io::Cursor<Vec<u8>>,
            written: usize,
            writes: Vec<(usize, usize)>,
        }
        impl io::Write for RecordingSink {
            fn write(&mut self, buf: &[u8]) -> io::Result<usize> {
                let start = self.written;
                let n = self.inner.write(buf)?;
                self.written += n;
                self.writes.push((start, n));
                Ok(n)
            }
            fn flush(&mut self) -> io::Result<()> {
                self.inner.flush()
            }
        }
        impl io::Seek for RecordingSink {
            fn seek(&mut self, pos: io::SeekFrom) -> io::Result<u64> {
                self.inner.seek(pos)
            }
        }

        let tc: Digest = [0x55; 32];
        let big_name = format!("Big_{}", "b".repeat(8 * 1024));
        let direct_count = 16_500usize;
        let chunk_bytes = 60 * 1024;
        let residual_tail_bytes = (4 + direct_count * 4) % chunk_bytes;
        assert_eq!(residual_tail_bytes, 4_564);
        let specs = [
            (1, "Base".to_string(), 0),
            (2, big_name.clone(), direct_count),
        ];
        let (replay, sections) = build_bootstrap_replay(&specs, tc);
        let head = encode_bootstrap_registry_head(&replay, &sections, tc).unwrap();
        let recorded = encode(
            &replay,
            &head,
            &sections,
            BOOTSTRAP_SOURCE,
            RecordingSink { inner: io::Cursor::new(Vec::new()), written: 0, writes: Vec::new() },
        )
        .unwrap();
        let head_write_idx = recorded
            .writes
            .iter()
            .position(|&(_, len)| len == head.len())
            .expect("bootstrap head write");
        let after_head = &recorded.writes[head_write_idx + 1..];
        let name_write = after_head
            .iter()
            .copied()
            .find(|&(_, len)| len == big_name.len())
            .expect("streamed module name write");
        let chunk_flush = after_head
            .iter()
            .copied()
            .find(|&(_, len)| len == chunk_bytes)
            .expect("60 KiB direct-ID chunk flush");
        let residual_tail = after_head
            .iter()
            .copied()
            .find(|&(start, len)| start > chunk_flush.0 && len == residual_tail_bytes)
            .expect("residual direct-ID tail after 60 KiB flush");
        let tables_write = after_head
            .iter()
            .copied()
            .find(|&(start, len)| start > residual_tail.0 && len > 0)
            .expect("encoded tables write after residual direct-ID tail");

        // Fail inside each streamed put: start of stream, module name, 60 KiB direct-ID flush,
        // residual direct-ID tail after the flush, and the trailing encoded tables write.
        let stream_start = after_head[0].0;
        let fault_limits = [
            ("stream start", stream_start),
            ("name bytes", name_write.0 + name_write.1 / 2),
            ("60 KiB direct-ID flush", chunk_flush.0 + chunk_flush.1 / 2),
            ("residual direct-ID tail start", residual_tail.0),
            ("residual direct-ID tail mid", residual_tail.0 + residual_tail.1 / 2),
            ("encoded tables", tables_write.0),
        ];
        for (label, limit) in fault_limits {
            let sink = FailingSink {
                inner: io::Cursor::new(Vec::new()),
                written: 0,
                limit,
            };
            let err = encode(&replay, &head, &sections, BOOTSTRAP_SOURCE, sink).unwrap_err();
            assert_eq!(err.kind(), io::ErrorKind::WriteZero, "{label} (limit {limit})");
        }
    }

    #[test]
    fn write_bootstrap_refuses_before_staging_without_touching_filesystem() {
        use std::sync::mpsc;

        let dir = TempDir::new("prelock-refusal");
        let tc: Digest = [0x66; 32];
        let specs = [(1, "One".to_string(), 0), (2, "Two".to_string(), 1)];
        let (replay, sections) = build_bootstrap_replay(&specs, tc);

        let dest = dir.0.join("base");
        let wrong_hash = [(sections[0].0, [0xff; 32]), sections[1]];
        let wrong_order = [sections[1], sections[0]];
        let bad_tc: Digest = [0x77; 32];

        for (label, bad_secs, use_tc, expected_msg) in [
            ("wrong order", wrong_order.as_slice(), tc, "must contain exactly the requested modules"),
            ("missing section", &sections[..1], tc, "must contain exactly the requested modules"),
            ("hash mismatch", wrong_hash.as_slice(), tc, "section identity mismatch"),
            ("toolchain mismatch", sections.as_slice(), bad_tc, "section identity mismatch"),
        ] {
            let (entered_tx, _entered_rx) = mpsc::channel();
            let (release_tx, release_rx) = mpsc::channel();
            release_tx.send(()).unwrap();
            STAGING_HOOK.with(|slot| {
                let prev = slot.borrow_mut().replace(StagingHook { entered: entered_tx, release: release_rx });
                assert!(prev.is_none());
            });

            let err = write_bootstrap(&replay, &dest, bad_secs, use_tc).unwrap_err();
            assert_eq!(err.kind(), io::ErrorKind::Other, "{label}");
            assert!(err.to_string().contains(expected_msg), "{label}: got {err}");

            let still_present = STAGING_HOOK.with(|slot| slot.borrow_mut().take().is_some());
            assert!(still_present, "{label}: Staged::create must not run on pre-lock refusal");
            assert_eq!(fs::read_dir(&dir.0).unwrap().count(), 0, "{label}: directory must stay empty");
        }
    }

    #[test]
    fn uncached_term_and_display_reads_keep_pages_empty_across_backings() {
        let mut original = fixture();
        // Add Let and Proj before encoding so the mapped `extra` and `wide_masks` bases are nonempty.
        let orig_s0 = original.t.node(Node::Sort(0));
        let orig_b0 = original.t.node(Node::Bound(0));
        let orig_b100 = original.t.node(Node::Bound(100));
        let orig_let = original.t.node(Node::Let(orig_s0, orig_b0, orig_b100));
        let _orig_proj = original.t.node(Node::Proj(0, 0, orig_let));
        let mut input = from_image(encoded(&original), NonZeroUsize::MIN).unwrap();
        let base_nodes = input.t.node_len();
        let base_names = input.env.names().len();
        assert!(input.t.extra_base().len() > 0);

        // Spelling/protected checks on image-backed and out-of-range names populate zero display pages.
        for i in 0..base_names as u32 {
            assert_eq!(crate::synthetic::is_spelling(&input.env, i), crate::synthetic::is_spelling(&original.env, i));
            assert_eq!(crate::synthetic::is_protected(&input.env, i), crate::synthetic::is_protected(&original.env, i));
        }
        assert!(!crate::synthetic::is_spelling(&input.env, base_names as u32));
        assert!(!crate::synthetic::is_protected(&input.env, base_names as u32 + 7));
        assert!(!crate::synthetic::is_spelling(&input.env, u32::MAX));
        assert!(!crate::synthetic::is_protected(&input.env, u32::MAX));
        assert_eq!(input.env.names().base().decoded_pages(), 0);

        // valid_name bounds check handles valid and invalid names with zero display page fills.
        assert!(input.valid_name(0).is_ok());
        assert!(input.valid_name((base_names - 1) as u32).is_ok());
        assert!(input.valid_name(base_names as u32).unwrap_err().to_string().contains("unknown name handle"));
        assert_eq!(input.env.names().base().decoded_pages(), 0);

        // Reading all mapped packed/extra/level_args/wide_masks nodes leaves all four page caches at 0 pages.
        let mut saw_const = false;
        for i in 0..base_nodes as u32 {
            let unpacked = original.t.unpack(i);
            assert_eq!(input.t.unpack(i), unpacked);
            assert_eq!(input.t.view_node(i), original.t.view_node(i));
            assert_eq!(input.t.meta_at(i), original.t.meta_at(i));
            assert_eq!(input.t.packed_ref(i), original.t.packed_ref(i));
            if matches!(unpacked, Node::Const(_, _)) {
                saw_const = true;
                assert_eq!(input.t.const_universe_args(i), original.t.const_universe_args(i));
            }
        }
        assert!(saw_const);
        assert_eq!(input.t.try_view_node(base_nodes as u32), None);
        assert_eq!(input.t.try_meta_at(base_nodes as u32), None);
        assert_eq!(input.t.packed_base().decoded_pages(), 0);
        assert_eq!(input.t.extra_base().decoded_pages(), 0);
        let counts = input.t.scope.decoded_pages_counts();
        assert_eq!(&counts[0..4], &[0, 0, 0, 0]);

        // Sealed chunks + private tail still match after freezing and extending.
        let s0 = input.t.node(Node::Sort(0));
        let b0 = input.t.node(Node::Bound(0));
        let sealed_node = input.t.node(Node::Let(s0, b0, b0));
        let frozen = freeze(input).unwrap_or_else(|(e, _)| panic!("{e}"));
        let mut thawed = thaw(&frozen, NonZeroUsize::MIN);
        let tail_node = thawed.t.node(Node::Proj(0, 0, sealed_node));
        assert_eq!(thawed.t.unpack(sealed_node), Node::Let(s0, b0, b0));
        assert_eq!(thawed.t.unpack(tail_node), Node::Proj(0, 0, sealed_node));
        assert_eq!(thawed.t.view_node(sealed_node), crate::scope_backend::NodeView::Let(s0, b0, b0));
        assert_eq!(thawed.t.view_node(tail_node), crate::scope_backend::NodeView::Proj(0, 0, sealed_node));
        assert_eq!(thawed.t.try_view_node(tail_node), Some(crate::scope_backend::NodeView::Proj(0, 0, sealed_node)));
        assert_eq!(thawed.t.try_view_node(tail_node + 1), None);
        assert_eq!(thawed.t.packed_base().decoded_pages(), 0);
        assert_eq!(thawed.t.extra_base().decoded_pages(), 0);
    }

    #[test]
    fn diagnostic_attach_text_and_application_keep_names_pages_empty_across_rewind() {
        use crate::declaration::{Constructor, Declaration, Inductive, InductiveBlock, Safety, Signature};
        use crate::env::Hints;
        use crate::expr_ast::UniverseArgs;
        use crate::term::Univ;

        // Build a mapped base with a structure, two axioms, and a function so we can trigger both
        // Text and Application diagnostics (with repeated Const and nested Proj) after a transaction rollback.
        let mut base = Input::new(NonZeroUsize::MIN);
        let prop = base.t.u.level(Univ::Zero);
        let type0 = base.t.u.level(Univ::Succ(prop));
        let sort0 = base.t.node(Node::Sort(prop));
        let sort1 = base.t.node(Node::Sort(type0));
        let p_name = base.env.name("Box1");
        let p_ctor = base.env.name("Box1.mk");
        let p2_name = base.env.name("Box2");
        let p2_ctor = base.env.name("Box2.mk");
        let a_name = base.env.name("A");
        let b_name = base.env.name("B");
        let f_name = base.env.name("f");
        let x_name = base.env.name("x");
        let y_name = base.env.name("y");
        let a_const = base.t.node(Node::Const(a_name, UniverseArgs::new(vec![])));
        let b_const = base.t.node(Node::Const(b_name, UniverseArgs::new(vec![])));
        let p_const = base.t.node(Node::Const(p_name, UniverseArgs::new(vec![])));
        let p2_const = base.t.node(Node::Const(p2_name, UniverseArgs::new(vec![])));
        let f_ty = base.t.node(Node::Pi(a_const, a_const));
        base.declare(Declaration::Axiom {
            signature: Signature { name: a_name, params: vec![], ty: sort1 },
            unsafe_: false,
        }).unwrap();
        base.declare(Declaration::Axiom {
            signature: Signature { name: b_name, params: vec![], ty: sort1 },
            unsafe_: false,
        }).unwrap();
        let ctor_ty = base.t.node(Node::Pi(b_const, p_const));
        base.declare(Declaration::Inductive(InductiveBlock {
            params: 0,
            types: vec![Inductive {
                signature: Signature { name: p_name, params: vec![], ty: sort1 },
                indices: 0,
                constructors: vec![Constructor {
                    signature: Signature {
                        name: p_ctor,
                        params: vec![],
                        ty: ctor_ty,
                    },
                    fields: 1,
                    unsafe_: false,
                }],
                unsafe_: false,
            }],
        })).unwrap();
        let ctor2_ty = base.t.node(Node::Pi(p_const, p2_const));
        base.declare(Declaration::Inductive(InductiveBlock {
            params: 0,
            types: vec![Inductive {
                signature: Signature { name: p2_name, params: vec![], ty: sort1 },
                indices: 0,
                constructors: vec![Constructor {
                    signature: Signature {
                        name: p2_ctor,
                        params: vec![],
                        ty: ctor2_ty,
                    },
                    fields: 1,
                    unsafe_: false,
                }],
                unsafe_: false,
            }],
        })).unwrap();
        base.declare(Declaration::Axiom {
            signature: Signature { name: f_name, params: vec![], ty: f_ty },
            unsafe_: false,
        }).unwrap();
        base.declare(Declaration::Axiom {
            signature: Signature { name: x_name, params: vec![], ty: p2_const },
            unsafe_: false,
        }).unwrap();
        base.declare(Declaration::Axiom {
            signature: Signature { name: y_name, params: vec![], ty: sort0 },
            unsafe_: false,
        }).unwrap();
        base.flush().unwrap();

        let bytes = encoded(&base);
        let mut mapped = from_image(bytes.clone(), NonZeroUsize::MIN).unwrap();
        let mut plain = base;

        // 1. Application mismatch with repeated Const (`f`) and nested Proj (`Box1.0(Box2.0(x))`).
        let run_app_err = |inp: &mut Input| -> String {
            let p_nm = inp.env.name("Box1");
            let p2_nm = inp.env.name("Box2");
            let f_nm = inp.env.name("f");
            let x_nm = inp.env.name("x");
            let a_nm = inp.env.name("A");
            let bad_nm = inp.env.name("bad_app");
            let f_e = inp.t.node(Node::Const(f_nm, UniverseArgs::new(vec![])));
            let x_e = inp.t.node(Node::Const(x_nm, UniverseArgs::new(vec![])));
            let a_e = inp.t.node(Node::Const(a_nm, UniverseArgs::new(vec![])));
            let proj1 = inp.t.node(Node::Proj(p2_nm, 0, x_e));
            let arg = inp.t.node(Node::Proj(p_nm, 0, proj1));
            let inner = inp.t.node(Node::App(f_e, arg));
            let val = inp.t.node(Node::App(f_e, inner));
            let err = inp.declare(Declaration::Definition {
                signature: Signature { name: bad_nm, params: vec![], ty: a_e },
                value: val,
                hints: Hints::Abbrev,
                safety: Safety::Safe,
            }).and_then(|()| inp.flush()).unwrap_err();
            // Rollback happened on failure; formatting after rewind must still print exact names.
            err.to_string()
        };
        let mapped_msg = run_app_err(&mut mapped);
        let plain_msg = run_app_err(&mut plain);
        assert_eq!(mapped_msg, plain_msg);
        assert!(mapped_msg.contains("Box1.0(Box2.0(x))"), "expected nested Proj in {mapped_msg}");
        assert!(mapped_msg.contains("application type mismatch"), "got {mapped_msg}");
        assert_eq!(mapped.env.names().base().decoded_pages(), 0);

        // 2. Text error (`ThmTypeIsNotProp`) also keeps names pages at 0.
        let mut mapped2 = from_image(bytes, NonZeroUsize::MIN).unwrap();
        let bad_thm = mapped2.env.name("bad_thm");
        let a_nm = mapped2.env.name("A");
        let a_e = mapped2.t.node(Node::Const(a_nm, UniverseArgs::new(vec![])));
        let err = mapped2.declare(Declaration::Theorem {
            signature: Signature { name: bad_thm, params: vec![], ty: a_e },
            value: a_e,
        }).and_then(|()| mapped2.flush()).unwrap_err();
        assert!(!err.to_string().is_empty());
        assert_eq!(mapped2.env.names().base().decoded_pages(), 0);
    }
}
