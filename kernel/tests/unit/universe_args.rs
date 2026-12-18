mod tests {
    use super::UniverseArgs;

    #[test]
    fn same_compares_universe_sequences() {
        assert!(UniverseArgs::new(Vec::new()).same(&UniverseArgs::from_slice(&[])));
        assert!(UniverseArgs::from_slice(&[3, 5]).same(&UniverseArgs::new(vec![3, 5])));
        assert!(!UniverseArgs::from_slice(&[3]).same(&UniverseArgs::new(Vec::new())));
        assert!(!UniverseArgs::from_slice(&[3, 5]).same(&UniverseArgs::from_slice(&[3, 6])));
    }
}
