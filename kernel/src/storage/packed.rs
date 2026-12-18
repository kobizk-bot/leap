//! Mapped index backing over an image's sections: hash slots, dense indexes, declaration owners and artifact rows.
use crate::flat::{Data, Image};
use rustc_hash::FxHashMap;
use std::{ops::Range, sync::Arc};

/// A hash index sharing the immutable image backing.
#[derive(Clone)]
pub(crate) struct HashSlots(Data);

impl HashSlots {
    pub(crate) fn new(image: &Image, section: usize) -> Self {
        Self(image.section(section))
    }

    pub(super) fn as_slice(&self) -> &[u64] {
        bytemuck::cast_slice(self.0.bytes())
    }
}

/// A dense `u32` index sharing the immutable image backing (e.g. `DECL_INDEX`).
#[derive(Clone)]
pub(crate) struct DenseIndex(Data);

impl DenseIndex {
    pub(crate) fn new(image: &Image, section: usize) -> Self {
        Self(image.section(section))
    }

    pub(super) fn as_slice(&self) -> &[u32] {
        bytemuck::cast_slice(self.0.bytes())
    }
}

/// Sentinel row value for declarations owned by a non-native/base module (no section-local row).
pub(crate) const NO_DECLARATION_ROW: u32 = u32::MAX;

/// Immutable mmap-backed declaration ownership `(ordinal, row)` table indexed via `DECL_INDEX`.
struct MappedOwnerBase {
    decl_index: DenseIndex,
    owners: Data,
    range: Range<usize>,
    len: usize,
}

impl MappedOwnerBase {
    #[inline]
    fn get(&self, name: u32) -> Option<(u32, u32)> {
        let slot = *self.decl_index.as_slice().get(name as usize)?;
        if slot == 0 {
            return None;
        }
        let record = (slot - 1) as usize;
        if record >= self.len {
            return None;
        }
        let words: &[u32] = bytemuck::cast_slice(&self.owners.bytes()[self.range.clone()]);
        let off = record.checked_mul(2)?;
        let ordinal = *words.get(off)?;
        let row = *words.get(off.checked_add(1)?)?;
        Some((ordinal, row))
    }
}

#[derive(Clone)]
struct OwnerUndo {
    entries: Vec<(u32, Option<(u32, u32)>)>,
    checkpoints: Vec<(usize, usize)>,
}

/// Unified declaration ownership `(ordinal, row)` map backed by mmap'd `DECL_INDEX` + `BOOTSTRAP`
/// for image declarations and a small local overlay for tail modules, with checkpoint/rollback.
#[derive(Clone, Default)]
pub(crate) struct OwnerMap {
    base: Option<Arc<MappedOwnerBase>>,
    local: FxHashMap<u32, (u32, u32)>,
    len: usize,
    undo: Option<OwnerUndo>,
}

impl OwnerMap {
    pub(crate) fn from_mapped(
        decl_index: DenseIndex,
        owners: Data,
        range: Range<usize>,
        len: usize,
    ) -> Self {
        assert_eq!(range.len(), len.checked_mul(8).expect("owner table size overflow"));
        assert!(range.end <= owners.bytes().len(), "owner table range out of bounds");
        let _check: &[u32] = bytemuck::cast_slice(&owners.bytes()[range.clone()]);
        Self {
            base: Some(Arc::new(MappedOwnerBase { decl_index, owners, range, len })),
            local: FxHashMap::default(),
            len,
            undo: None,
        }
    }

    #[inline]
    pub(crate) fn len(&self) -> usize {
        if self.base.is_none() { self.local.len() } else { self.len }
    }

    #[inline]
    pub(crate) fn lookup_entry(&self, name: u32) -> Option<(u32, u32)> {
        if let Some(&v) = self.local.get(&name) {
            return Some(v);
        }
        self.base.as_ref()?.get(name)
    }

    #[inline]
    pub(crate) fn owner(&self, name: u32) -> Option<u32> {
        self.lookup_entry(name).map(|(o, _)| o)
    }

    #[inline]
    pub(crate) fn declaration_row(&self, name: u32) -> Option<(u32, u32)> {
        self.lookup_entry(name).and_then(|(o, r)| (r != NO_DECLARATION_ROW).then_some((o, r)))
    }

    #[inline]
    pub(crate) fn contains_key(&self, name: u32) -> bool {
        self.lookup_entry(name).is_some()
    }

    #[inline]
    pub(crate) fn insert(&mut self, name: u32, value: (u32, u32)) {
        if self.base.is_none() && self.undo.is_none() {
            self.local.insert(name, value);
            return;
        }
        let existed = self.contains_key(name);
        if self.base.is_some() && !existed {
            self.len += 1;
        }
        let old = self.local.insert(name, value);
        if let Some(undo) = &mut self.undo {
            undo.entries.push((name, old));
        }
    }

    pub(crate) fn begin(&mut self) {
        let len = self.len;
        let undo = self.undo.get_or_insert_with(|| OwnerUndo {
            entries: Vec::new(),
            checkpoints: Vec::new(),
        });
        undo.checkpoints.push((undo.entries.len(), len));
    }

    pub(crate) fn commit(&mut self) {
        let Some(undo) = &mut self.undo else {
            panic!("commit without checkpoint");
        };
        undo.checkpoints.pop().expect("commit without checkpoint");
        if undo.checkpoints.is_empty() {
            self.undo = None;
        }
    }

    pub(crate) fn rollback(&mut self) {
        let Some(undo) = &mut self.undo else {
            panic!("rollback without checkpoint");
        };
        let (mark, old_len) = undo.checkpoints.pop().expect("rollback without checkpoint");
        while undo.entries.len() > mark {
            let (key, old) = undo.entries.pop().unwrap();
            match old {
                Some(v) => {
                    self.local.insert(key, v);
                }
                None => {
                    self.local.remove(&key);
                }
            }
        }
        self.len = old_len;
        if undo.checkpoints.is_empty() {
            self.undo = None;
        }
    }

}

/// Section-local row tables backed by the immutable stock image registry or exact-sized packed bytes.
pub(crate) struct MappedArtifactRows {
    pub(crate) data: Data,
    pub(crate) names: Range<usize>,
    pub(crate) levels: Range<usize>,
    pub(crate) terms: Range<usize>,
    pub(crate) declarations: Range<usize>,
    pub(crate) name_bound: usize,
    pub(crate) level_bound: usize,
    pub(crate) term_bound: usize,
}

impl MappedArtifactRows {
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn from_owned(
        names: &[u32],
        levels: &[u32],
        level_parameters: &[bool],
        terms: &[u32],
        declarations: &[u32],
        display_names: &[u32],
        addresses: &[([u8; 32], u32)],
        name_bound: usize,
        level_bound: usize,
        term_bound: usize,
    ) -> Self {
        assert_eq!(levels.len(), level_parameters.len());
        assert_eq!(declarations.len(), display_names.len());
        assert_eq!(declarations.len(), addresses.len());
        let names_bytes = names.len().checked_mul(4).expect("artifact names size overflow");
        let levels_bytes = levels.len().checked_mul(5).expect("artifact levels size overflow");
        let terms_bytes = terms.len().checked_mul(4).expect("artifact terms size overflow");
        let decls_bytes = declarations.len().checked_mul(44).expect("artifact decls size overflow");
        let total = 16usize
            .checked_add(names_bytes)
            .and_then(|n| n.checked_add(levels_bytes))
            .and_then(|n| n.checked_add(terms_bytes))
            .and_then(|n| n.checked_add(decls_bytes))
            .expect("artifact table size overflow");
        let mut buf = Vec::with_capacity(total);
        buf.extend_from_slice(&u32::try_from(names.len()).expect("name count").to_le_bytes());
        let names_start = buf.len();
        for &id in names {
            buf.extend_from_slice(&id.to_le_bytes());
        }
        let names_range = names_start..buf.len();

        buf.extend_from_slice(&u32::try_from(levels.len()).expect("level count").to_le_bytes());
        let levels_start = buf.len();
        for (&id, &has_param) in levels.iter().zip(level_parameters) {
            buf.extend_from_slice(&id.to_le_bytes());
            buf.push(u8::from(has_param));
        }
        let levels_range = levels_start..buf.len();

        buf.extend_from_slice(&u32::try_from(terms.len()).expect("term count").to_le_bytes());
        let terms_start = buf.len();
        for &id in terms {
            buf.extend_from_slice(&id.to_le_bytes());
        }
        let terms_range = terms_start..buf.len();

        buf.extend_from_slice(&u32::try_from(declarations.len()).expect("decl count").to_le_bytes());
        let decls_start = buf.len();
        for ((&name, &display), (address, member)) in
            declarations.iter().zip(display_names).zip(addresses)
        {
            buf.extend_from_slice(&name.to_le_bytes());
            buf.extend_from_slice(&display.to_le_bytes());
            buf.extend_from_slice(address);
            buf.extend_from_slice(&member.to_le_bytes());
        }
        let decls_range = decls_start..buf.len();
        debug_assert_eq!(buf.len(), total);

        Self {
            data: Data::Bytes(Arc::new(buf)),
            names: names_range,
            levels: levels_range,
            terms: terms_range,
            declarations: decls_range,
            name_bound,
            level_bound,
            term_bound,
        }
    }

    pub(crate) fn declaration_count(&self) -> usize {
        self.declarations.len() / 44
    }

    fn row(&self, table: &Range<usize>, width: usize, index: usize) -> Option<&[u8]> {
        if index >= table.len() / width {
            return None;
        }
        let start = table.start + index * width;
        Some(&self.data.bytes()[start..start + width])
    }

    pub(crate) fn name(&self, index: usize) -> Option<u32> {
        let id = artifact_id(self.row(&self.names, 4, index)?);
        ((id as usize) < self.name_bound).then_some(id)
    }

    pub(crate) fn level(&self, index: usize) -> Option<(u32, bool)> {
        let row = self.row(&self.levels, 5, index)?;
        let id = artifact_id(row);
        if id as usize >= self.level_bound || row[4] > 1 {
            return None;
        }
        Some((id, row[4] == 1))
    }

    pub(crate) fn term(&self, index: usize) -> Option<u32> {
        let id = artifact_id(self.row(&self.terms, 4, index)?);
        ((id as usize) < self.term_bound).then_some(id)
    }

    pub(crate) fn declaration(&self, index: usize) -> Option<u32> {
        Some(artifact_id(self.row(&self.declarations, 44, index)?))
    }

    pub(crate) fn address(&self, index: usize) -> Option<([u8; 32], u32)> {
        let row = self.row(&self.declarations, 44, index)?;
        let mut digest = [0; 32];
        digest.copy_from_slice(&row[8..40]);
        Some((digest, artifact_id(&row[40..])))
    }

    pub(crate) fn encoded_tables(&self) -> &[u8] {
        &self.data.bytes()[self.names.start - 4..self.declarations.end]
    }
}

fn artifact_id(bytes: &[u8]) -> u32 {
    u32::from_le_bytes([bytes[0], bytes[1], bytes[2], bytes[3]])
}

#[cfg(test)]
include!("../../tests/unit/storage/packed.rs");
