impl OwnerMap {
    pub(crate) fn declaration_rows_count(&self) -> usize {
        let base_rows = self.base.as_ref().map_or(0, |b| {
            let words: &[u32] = bytemuck::cast_slice(&b.owners.bytes()[b.range.clone()]);
            (0..b.len).filter(|&i| words[i * 2 + 1] != NO_DECLARATION_ROW).count()
        });
        let mut count = base_rows;
        for (&name, &(_, row)) in &self.local {
            let had_row = self
                .base
                .as_ref()
                .and_then(|b| b.get(name))
                .is_some_and(|(_, r)| r != NO_DECLARATION_ROW);
            if had_row && row == NO_DECLARATION_ROW {
                count -= 1;
            } else if !had_row && row != NO_DECLARATION_ROW {
                count += 1;
            }
        }
        count
    }
}

impl HashSlots {
    /// The hash index `slots`, held in memory.
    pub(crate) fn owned(slots: Vec<u64>) -> Self {
        Self(Data::U64(std::sync::Arc::new(slots)))
    }
}

mod tests {
    use super::*;

    #[test]
    fn owner_map_mapped_overlay_and_rollback_roundtrip() {
        // DECL_INDEX: name 1 -> record 0 (slot 1), name 3 -> record 1 (slot 2), others 0.
        let decl_index = DenseIndex(Data::U32(Arc::new(vec![0, 1, 0, 2, 0])));
        // Owners: record 0 -> (mod 10, row 0), record 1 -> (mod 20, NO_DECLARATION_ROW).
        let owners_data = Data::U32(Arc::new(vec![10, 0, 20, NO_DECLARATION_ROW]));
        let mut map = OwnerMap::from_mapped(decl_index, owners_data, 0..16, 2);
        assert_eq!(map.len(), 2);
        assert_eq!(map.owner(0), None);
        assert_eq!(map.owner(1), Some(10));
        assert_eq!(map.declaration_row(1), Some((10, 0)));
        assert_eq!(map.owner(3), Some(20));
        assert_eq!(map.declaration_row(3), None);
        assert_eq!(map.declaration_rows_count(), 1);

        map.begin();
        map.insert(2, (30, 5));
        assert_eq!(map.len(), 3);
        assert_eq!(map.declaration_row(2), Some((30, 5)));
        assert_eq!(map.declaration_rows_count(), 2);
        map.begin();
        map.insert(4, (30, NO_DECLARATION_ROW));
        assert_eq!(map.len(), 4);
        assert_eq!(map.owner(4), Some(30));
        assert_eq!(map.declaration_row(4), None);
        map.rollback();
        assert_eq!(map.len(), 3);
        assert_eq!(map.owner(4), None);
        map.commit();
        assert_eq!(map.len(), 3);
        assert_eq!(map.declaration_row(2), Some((30, 5)));
    }

    #[test]
    fn mapped_artifact_rows_from_owned_roundtrips_tables() {
        let addr = ([7u8; 32], 3u32);
        let rows = MappedArtifactRows::from_owned(
            &[1, 4],
            &[0, 2],
            &[false, true],
            &[5, 6, 7],
            &[4],
            &[1],
            &[addr],
            10,
            10,
            10,
        );
        assert_eq!(rows.name(0), Some(1));
        assert_eq!(rows.name(1), Some(4));
        assert_eq!(rows.name(2), None);
        assert_eq!(rows.level(0), Some((0, false)));
        assert_eq!(rows.level(1), Some((2, true)));
        assert_eq!(rows.level(2), None);
        assert_eq!(rows.term(0), Some(5));
        assert_eq!(rows.term(2), Some(7));
        assert_eq!(rows.term(3), None);
        assert_eq!(rows.declaration_count(), 1);
        assert_eq!(rows.declaration(0), Some(4));
        assert_eq!(rows.address(0), Some(addr));
        assert_eq!(rows.encoded_tables().len(), 4 + 8 + 4 + 10 + 4 + 12 + 4 + 44);
    }
}
