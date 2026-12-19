mod tests {
    use super::*;

    #[test]
    fn behaves_like_a_map() {
        let mut t = Table::<u32>::default();
        let mut m = std::collections::HashMap::new();
        let mut x: u64 = 1;
        for i in 0..20_000u32 {
            x = x
                .wrapping_mul(6364136223846793005)
                .wrapping_add(1442695040888963407);
            let key = pack((x % 31) as u32, (x % 997) as u32);
            match t.probe(key) {
                Probe::Found(v) => assert_eq!(Some(&v), m.get(&key)),
                Probe::Vacant(slot) => {
                    assert!(!m.contains_key(&key));
                    t.insert_at(slot, key, i);
                    m.insert(key, i);
                }
            }
            assert_eq!(t.get(key), m.get(&key).copied());
        }
        assert_eq!(t.len(), m.len());
        assert!(t.slots.len() > MIN_SLOTS);
        let entries = t.entries();
        assert_eq!(entries.len(), m.len());
        assert_eq!(entries.into_iter().collect::<std::collections::HashMap<_, _>>(), m);
        t.clear();
        assert_eq!(t.len(), 0);
        assert!(t.entries().is_empty());
        assert_eq!(t.get(1), None);
        t.insert(1, 42);
        assert_eq!(t.get(u64::MAX), None);
    }

    #[test]
    fn lossy_answers_only_what_was_inserted_and_grows_to_its_bound() {
        let mut c = Lossy::<12>::default();
        assert_eq!((c.get(7), c.size()), (None, 0));
        c.insert(7, 70);
        assert_eq!((c.get(7), c.size()), (Some(70), 16 << FIRST_BITS));
        let mut x: u64 = 1;
        for _ in 0..20_000 {
            x = x.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            c.insert(x, x as u32 ^ 0x5555);
            assert_eq!(c.get(x), Some(x as u32 ^ 0x5555));
        }
        assert_eq!(c.size(), 16 << 12);
        let mut hits = 0;
        let mut y: u64 = 1;
        for _ in 0..20_000 {
            y = y.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            if let Some(v) = c.get(y) {
                assert_eq!(v, y as u32 ^ 0x5555);
                hits += 1;
            }
        }
        assert!(hits > 1000);
        c.clear();
        assert_eq!(c.get(x), None);
    }
}
