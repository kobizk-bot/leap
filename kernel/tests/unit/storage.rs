impl<T> Base<T> {
    pub(crate) fn iter(&self) -> impl Iterator<Item = &T>
    where
        T: PageRecord,
    {
        (0..self.len()).map(|i| &self[i])
    }

    pub(crate) fn decoded_pages(&self) -> usize {
        self.flat
            .as_ref()
            .and_then(|f| f.pages.as_ref())
            .map_or(0, |p| p.decoded_pages())
    }

    pub(crate) fn as_ptr(&self) -> *const T {
        self.values.as_ptr()
    }

    pub(crate) fn as_slice(&self) -> &[T] {
        assert!(self.flat.is_none());
        &self.values
    }
}

mod tests {
    use super::*;
    #[derive(Clone, Hash, PartialEq, Eq)]
    struct Key(u32);
    impl StableHash for Key {
        fn stable_hash(&self) -> u32 {
            7
        }
    }
    impl PageRecord for (Key, i32) {
        const PAGE: usize = 64;
        fn decode(_: &crate::flat::Image, _: usize) -> Self {
            unreachable!("imageless test map has no packed pages")
        }
        fn decoded_bytes(_: &[Self]) -> usize {
            unreachable!("imageless test map has no packed pages")
        }
    }
    #[test]
    fn first_append_preserves_reserved_base_capacity() {
        let mut base = Base::new();
        base.reserve(1024);
        let capacity = base.capacity();
        let mut tail = vec![1, 2, 3];
        base.append(&mut tail);
        assert!(tail.is_empty());
        assert_eq!(base.contiguous(), &[1, 2, 3]);
        assert_eq!(base.capacity(), capacity);
    }

    #[test]
    #[should_panic(expected = "base length overflow")]
    fn push_rejects_exhausted_base_length() {
        let mut base = Base {
            values: Vec::new(),
            len: usize::MAX,
            flat: Some(Flat {
                prefix_len: usize::MAX,
                chunks: Vec::new(),
                sealed_len: usize::MAX,
                tail: Vec::new(),
                pages: None,
            }),
        };
        base.push(1u32);
    }

    #[test]
    fn probing_compares_full_keys_and_overlays_shadow_shared_entries() {
        let mut base = Base::new();
        base.append(&mut vec![(Key(1), 10), (Key(2), 20), (Key(3), 30)]);
        let mut map = Map::from_mapped_hash(base, packed::HashSlots::owned(table(&[7, 7, 7])));
        let fork = map.clone();
        assert_eq!(map.get(&Key(2)), Some(&20));
        assert_eq!(map.get(&Key(4)), None);
        map.insert(Key(2), 99);
        map.remove(&Key(1));
        map.insert(Key(4), 40);
        assert_eq!(map.get(&Key(2)), Some(&99));
        assert_eq!(map.get(&Key(1)), None);
        assert_eq!(fork.get(&Key(2)), Some(&20));
        assert_eq!(fork.get(&Key(1)), Some(&10));
        assert_eq!(map.len(), 3);
        assert_eq!(map.iter().count(), 3);
        assert!(map.remove(&Key(4)));
        assert!(!map.local.contains_key(&Key(4)));
        assert!(map.removed.contains(&Key(1)));
    }
    #[test]
    fn transaction_restores_shadows_tombstones_and_copy_on_write_changes() {
        let mut base = Base::new();
        base.append(&mut vec![(Key(1), 10), (Key(2), 20), (Key(3), 30)]);
        let mut map = Map::from_mapped_hash(base, packed::HashSlots::owned(table(&[7, 7, 7])));
        map.remove(&Key(1));
        map.insert(Key(2), 22);
        map.insert(Key(4), 40);
        let mut expected = map.iter().map(|(k, v)| (k.0, *v)).collect::<Vec<_>>();
        expected.sort();
        map.begin();
        map.insert(Key(1), 11);
        map.insert(Key(2), 99);
        map.remove(&Key(3));
        map.remove(&Key(4));
        // Copy-on-write during checking and nested-inductive generation keeps
        // the transaction's complete inverse, including earlier changes.
        let mut fork = map.clone();
        fork.insert(Key(5), 50);
        fork.remove(&Key(1));
        fork.rollback();
        let mut actual = fork.iter().map(|(k, v)| (k.0, *v)).collect::<Vec<_>>();
        actual.sort();
        assert_eq!(actual, expected);
        assert_eq!(fork.len(), expected.len());
        assert!(Arc::ptr_eq(map.flat.as_ref().unwrap(), fork.flat.as_ref().unwrap()));
    }

    #[test]
    fn nested_journals_restore_repeated_writes_and_flat_tombstones() {
        let mut base = Base::new();
        base.append(&mut vec![(Key(1), 10), (Key(2), 20), (Key(3), 30)]);
        let mut map = Map::from_mapped_hash(base, packed::HashSlots::owned(table(&[7, 7, 7])));
        map.begin();
        map.insert(Key(1), 11);
        map.begin();
        map.remove(&Key(1));
        map.insert(Key(2), 22);
        map.begin();
        map.insert(Key(1), 111);
        map.remove(&Key(3));
        map.commit();
        assert_eq!(map.get(&Key(1)), Some(&111));
        map.rollback();
        assert_eq!(map.get(&Key(1)), Some(&11));
        assert_eq!(map.get(&Key(2)), Some(&20));
        assert_eq!(map.get(&Key(3)), Some(&30));
        map.begin();
        map.remove(&Key(2));
        map.insert(Key(4), 40);
        map.commit();
        map.rollback();
        assert_eq!(map.len(), 3);
        assert_eq!(map.get(&Key(1)), Some(&10));
        assert_eq!(map.get(&Key(2)), Some(&20));
        assert_eq!(map.get(&Key(3)), Some(&30));
        assert_eq!(map.get(&Key(4)), None);
    }

    /// Sealing keeps the sequence; a shared base reads the sealed values and the image through the same cache and
    /// chunks, and writes a tail of its own; the sealer's later writes reach neither.
    #[test]
    fn sealed_bases_share_their_prefix_and_keep_private_tails() {
        use crate::flat::Image;
        /// Record `i` is `i`.
        #[derive(Clone, Copy, Debug, PartialEq, Eq)]
        struct Ordinal(u64);
        impl PageRecord for Ordinal {
            const PAGE: usize = 64;
            fn decode(_: &Image, i: usize) -> Self {
                Self(i as u64)
            }
            fn decoded_bytes(page: &[Self]) -> usize {
                std::mem::size_of_val(page)
            }
        }
        let image = std::sync::Arc::new(Image { count: 0, sections: Vec::new() });
        let mut base = Base::from_packed(100, page_cache::Pages::<Ordinal>::new(image, 100));
        base.append(&mut (100..110).map(Ordinal).collect());
        base.seal();
        let mut shared = base.share();
        base.append(&mut (110..120).map(Ordinal).collect());
        base.seal();
        base.append(&mut vec![Ordinal(999)]);
        shared.append(&mut vec![Ordinal(555), Ordinal(556)]);
        assert_eq!((base.len(), shared.len()), (121, 112));
        for i in 0..110 {
            assert_eq!((base[i], shared[i]), (Ordinal(i as u64), Ordinal(i as u64)));
        }
        assert_eq!((base[110], base[119], base[120]), (Ordinal(110), Ordinal(119), Ordinal(999)));
        assert_eq!((shared[110], shared[111], shared.get(112)), (Ordinal(555), Ordinal(556), None));
        assert_eq!(std::ptr::from_ref(&base[3]), std::ptr::from_ref(&shared[3]));
        assert_eq!(std::ptr::from_ref(&base[105]), std::ptr::from_ref(&shared[105]));
        assert!(!shared.can_rewind(109) && shared.can_rewind(110));
        shared.truncate(111);
        assert_eq!((shared.len(), shared[110]), (111, Ordinal(555)));

        let mut imageless = Base::new();
        imageless.append(&mut vec![7u64, 8, 9]);
        imageless.seal();
        let copy = imageless.share();
        imageless.append(&mut vec![10]);
        assert_eq!((copy.len(), copy[2], imageless[3]), (3, 9, 10));
        assert!(copy.contiguous().is_empty());
    }
}
