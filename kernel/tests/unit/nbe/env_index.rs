mod tests {
    use super::*;

    #[test]
    fn identical_hashes_remain_exact_through_growth_and_id_widening() {
        let mut index = EnvIndex::default();
        let ids = (1..=1024).chain([0x0134_5678, 0x8000_0001]);
        let hash = 0xff00_03ff;
        for id in ids.clone() {
            let Probe::Vacant(slot) = index.probe(hash, |e| e.0 == id, |_| hash) else {
                panic!("unexpected match");
            };
            index.insert_at(slot, hash, EnvId(id));
        }
        for id in ids {
            assert!(matches!(index.probe(hash, |e| e.0 == id, |_| hash),
                Probe::Found(found) if found.0 == id));
        }
        index.clear();
        assert!(matches!(
            index.probe(hash, |_| true, |_| hash),
            Probe::Vacant(_)
        ));
    }
}
