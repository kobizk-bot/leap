mod tests {
    use super::*;

    #[test]
    fn first_freeze_retains_the_suffix_allocation() {
        let mut arena = Arena::default();
        for i in 0..1000u32 {
            arena.push(i);
        }
        let allocation = arena.tail.as_ptr();
        let capacity = arena.tail.capacity();
        assert!(arena.freeze());
        assert_eq!(arena.base.as_ptr(), allocation);
        assert_eq!(arena.base.capacity(), capacity);
        assert!(arena.tail.is_empty());
        assert_eq!(arena.base.as_slice(), (0..1000).collect::<Vec<_>>());
        arena.push(1000);
        assert!(arena.freeze());
        assert_eq!(arena.get(1000), &1000);
    }
}
