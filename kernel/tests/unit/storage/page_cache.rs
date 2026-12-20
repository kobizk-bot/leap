impl<T> Pages<T> {
    pub(crate) fn decoded_pages(&self) -> usize {
        self.cache.decoded_pages()
    }

    /// Whether `other` reads through this handle's decode cache.
    pub(crate) fn same_cache(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.cache, &other.cache)
    }
}

impl<T> Cache<T> {
    fn decoded_pages(&self) -> usize {
        let residents = self.residents.lock().unwrap();
        let pages = residents.active.len() + residents.probation.len();
        unlock(residents);
        pages
    }
}

mod tests {
    use super::*;

    /// Record `i` is `i`.
    #[derive(Debug, PartialEq, Eq)]
    struct Identity(usize);
    impl PageRecord for Identity {
        const PAGE: usize = 64;
        fn decode(_: &Image, i: usize) -> Self {
            Self(i)
        }
        fn decoded_bytes(page: &[Self]) -> usize {
            std::mem::size_of_val(page)
        }
    }
    /// Record `i` is `3 * i`.
    #[derive(Debug, PartialEq, Eq)]
    struct Triple(usize);
    impl PageRecord for Triple {
        const PAGE: usize = 64;
        fn decode(_: &Image, i: usize) -> Self {
            Self(3 * i)
        }
        fn decoded_bytes(page: &[Self]) -> usize {
            std::mem::size_of_val(page)
        }
    }
    /// Record `i` is `7 * i + 1`.
    #[derive(Debug, PartialEq, Eq)]
    struct Affine(usize);
    impl PageRecord for Affine {
        const PAGE: usize = 64;
        fn decode(_: &Image, i: usize) -> Self {
            Self(i * 7 + 1)
        }
        fn decoded_bytes(page: &[Self]) -> usize {
            std::mem::size_of_val(page)
        }
    }
    /// Record `i` is `i + 11`, decoded in 4-record pages.
    #[derive(Debug, PartialEq, Eq)]
    struct Small4(usize);
    impl PageRecord for Small4 {
        const PAGE: usize = 4;
        fn decode(_: &Image, i: usize) -> Self {
            Self(i + 11)
        }
        fn decoded_bytes(page: &[Self]) -> usize {
            std::mem::size_of_val(page)
        }
    }
    /// Record `i` is `i * 5 + 3`, decoded in 8-record pages.
    #[derive(Debug, PartialEq, Eq)]
    struct Small8(usize);
    impl PageRecord for Small8 {
        const PAGE: usize = 8;
        fn decode(_: &Image, i: usize) -> Self {
            Self(i * 5 + 3)
        }
        fn decoded_bytes(page: &[Self]) -> usize {
            std::mem::size_of_val(page)
        }
    }

    #[test]
    fn probationary_hit_keeps_the_allocation_and_survives_eviction() {
        let image = Arc::new(Image { count: 0, sections: Vec::new() });
        let page = Identity::PAGE;
        let mut pages = Pages::<Identity>::new(image, 8 * page);
        for i in 0..8 {
            assert_eq!(pages.get(i * page).0, i * page);
        }
        let page_bytes = page * size_of::<Identity>();
        let first = std::ptr::from_ref(pages.get(0));
        pages.trim(8 * page_bytes);
        assert!(pages.cache.cache[0].get().unwrap()[0].get().is_none());
        assert_eq!(std::ptr::from_ref(pages.get(0)), first);
        pages.trim(7 * page_bytes);
        assert_eq!(pages.decoded_pages(), 7);
        assert_eq!(std::ptr::from_ref(pages.get(0)), first);
        assert_eq!(pages.bytes(), 7 * page_bytes);
        assert_eq!(pages.get(page).0, page);
        assert_eq!(pages.bytes(), 8 * page_bytes);
        pages.trim(0);
        assert_eq!(pages.decoded_pages(), 0);
        assert_eq!(pages.bytes(), 0);
    }

    #[test]
    fn shared_pages_decode_once_and_are_not_trimmed_under_a_reader() {
        let image = Arc::new(Image { count: 0, sections: Vec::new() });
        let page = Triple::PAGE;
        let mut pages = Pages::<Triple>::new(image, 4 * page);
        let reader = pages.share();
        assert!(pages.is_shared() && reader.is_shared());
        let first = std::ptr::from_ref(reader.get(page + 1));
        assert_eq!(reader.get(page + 1).0, 3 * (page + 1));
        assert_eq!(std::ptr::from_ref(pages.get(page + 1)), first);
        assert_eq!(pages.decoded_pages(), 1);
        pages.trim(0);
        assert_eq!(pages.decoded_pages(), 1);
        assert_eq!(std::ptr::from_ref(reader.get(page + 1)), first);
        let fresh = pages.renewed();
        assert_eq!((fresh.decoded_pages(), fresh.get(2).0), (0, 6));
        drop(reader);
        assert!(!pages.is_shared());
        pages.trim(0);
        assert_eq!(pages.decoded_pages(), 0);
    }

    #[test]
    fn two_level_directory_allocates_sub_blocks_on_demand() {
        let image = Arc::new(Image { count: 0, sections: Vec::new() });
        let total = 100_000usize;
        let mut pages = Pages::<Affine>::new(image, total);
        let expected_super = total.div_ceil(Affine::PAGE).div_ceil(SUPER_PAGES);
        assert_eq!(pages.cache.cache.len(), expected_super);
        assert!(pages.cache.cache.iter().all(|s| s.get().is_none()));
        // Touch first, middle, and very last record (partial trailing page and partial trailing super-block).
        for idx in [0, 50_000, total - 1] {
            assert_eq!(pages.get(idx).0, idx * 7 + 1);
        }
        let populated = pages.cache.cache.iter().filter(|s| s.get().is_some()).count();
        assert_eq!(populated, 3);
        assert_eq!(pages.decoded_pages(), 3);
        pages.trim(0);
        assert_eq!(pages.decoded_pages(), 0);
        assert_eq!(pages.bytes(), 0);
        assert_eq!(pages.get(total - 1).0, (total - 1) * 7 + 1);
    }

    fn check_page_len_boundaries<T: PageRecord + Eq + std::fmt::Debug>(expected: fn(usize) -> T) {
        let p = T::PAGE;
        let image = Arc::new(Image { count: 0, sections: Vec::new() });
        // Empty, single, exact page, partial page, exact super-block, partial super-block + partial page.
        for len in [0, 1, p, p + 1, p * SUPER_PAGES, p * SUPER_PAGES + 1, p * SUPER_PAGES + p + 3] {
            let mut pages = Pages::<T>::new(Arc::clone(&image), len);
            let exp_pages = len.div_ceil(p);
            let exp_super = exp_pages.div_ceil(SUPER_PAGES);
            assert_eq!(pages.cache.num_pages, exp_pages);
            assert_eq!(pages.cache.cache.len(), exp_super);
            if len == 0 {
                let fresh = pages.renewed();
                assert_eq!((fresh.cache.num_pages, fresh.cache.cache.len()), (0, 0));
                continue;
            }
            let probes = [0, p.saturating_sub(1).min(len - 1), p.min(len - 1), (p * SUPER_PAGES).min(len - 1), len - 1];
            for idx in probes {
                assert_eq!(*pages.get(idx), expected(idx));
            }
            // Share blocks trim; renewal preserves num_pages and super-block layout with an empty cache.
            let shared = pages.share();
            let before = pages.decoded_pages();
            pages.trim(0);
            assert_eq!(pages.decoded_pages(), before);
            let renewed = pages.renewed();
            assert_eq!(renewed.cache.num_pages, exp_pages);
            assert_eq!(renewed.cache.cache.len(), exp_super);
            assert_eq!(renewed.decoded_pages(), 0);
            assert_eq!(*renewed.get(len - 1), expected(len - 1));
            assert_eq!(renewed.decoded_pages(), 1);
            drop(shared);
            pages.trim(0);
            assert_eq!((pages.decoded_pages(), pages.bytes()), (0, 0));
            // Probation and eviction with non-64 page lengths.
            let page_bytes = p * size_of::<T>();
            if exp_pages >= 8 {
                for pg in 0..8 {
                    assert_eq!(*pages.get(pg * p), expected(pg * p));
                }
                let ptr0 = std::ptr::from_ref(pages.get(0));
                pages.trim(8 * page_bytes);
                assert_eq!(std::ptr::from_ref(pages.get(0)), ptr0);
                pages.trim(0);
                assert_eq!((pages.decoded_pages(), pages.bytes()), (0, 0));
            }
        }
    }

    #[test]
    fn per_record_page_lengths_4_8_64_cover_boundaries_and_lifecycle() {
        check_page_len_boundaries(|i| Small4(i + 11));
        check_page_len_boundaries(|i| Small8(i * 5 + 3));
        check_page_len_boundaries(Identity);
    }
}
