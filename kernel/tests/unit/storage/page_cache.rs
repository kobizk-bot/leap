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
        fn decode(_: &Image, i: usize) -> Self {
            Self(i * 7 + 1)
        }
        fn decoded_bytes(page: &[Self]) -> usize {
            std::mem::size_of_val(page)
        }
    }

    #[test]
    fn probationary_hit_keeps_the_allocation_and_survives_eviction() {
        let image = Arc::new(Image { count: 0, sections: Vec::new() });
        let mut pages = Pages::<Identity>::new(image, 8 * PAGE);
        for i in 0..8 {
            assert_eq!(pages.get(i * PAGE).0, i * PAGE);
        }
        let page_bytes = PAGE * size_of::<Identity>();
        let first = std::ptr::from_ref(pages.get(0));
        pages.trim(8 * page_bytes);
        assert!(pages.cache.cache[0].get().unwrap()[0].get().is_none());
        assert_eq!(std::ptr::from_ref(pages.get(0)), first);
        pages.trim(7 * page_bytes);
        assert_eq!(pages.decoded_pages(), 7);
        assert_eq!(std::ptr::from_ref(pages.get(0)), first);
        assert_eq!(pages.bytes(), 7 * page_bytes);
        assert_eq!(pages.get(PAGE).0, PAGE);
        assert_eq!(pages.bytes(), 8 * page_bytes);
        pages.trim(0);
        assert_eq!(pages.decoded_pages(), 0);
        assert_eq!(pages.bytes(), 0);
    }

    #[test]
    fn shared_pages_decode_once_and_are_not_trimmed_under_a_reader() {
        let image = Arc::new(Image { count: 0, sections: Vec::new() });
        let mut pages = Pages::<Triple>::new(image, 4 * PAGE);
        let reader = pages.share();
        assert!(pages.is_shared() && reader.is_shared());
        let first = std::ptr::from_ref(reader.get(PAGE + 1));
        assert_eq!(reader.get(PAGE + 1).0, 3 * (PAGE + 1));
        assert_eq!(std::ptr::from_ref(pages.get(PAGE + 1)), first);
        assert_eq!(pages.decoded_pages(), 1);
        pages.trim(0);
        assert_eq!(pages.decoded_pages(), 1);
        assert_eq!(std::ptr::from_ref(reader.get(PAGE + 1)), first);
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
        let expected_super = total.div_ceil(PAGE).div_ceil(SUPER_PAGES);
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
}
