//! Open addressing over arena IDs whose immutable interning keys live in the arena.

use std::marker::PhantomData;

use super::{EnvId, Probe, V};

/// A non-zero 32-bit arena index (`0` marks an empty table slot).
pub(super) trait NonZeroId: Copy {
    fn raw(self) -> u32;
    fn from_raw(raw: u32) -> Self;
}

impl NonZeroId for EnvId {
    #[inline(always)]
    fn raw(self) -> u32 {
        self.0
    }

    #[inline(always)]
    fn from_raw(raw: u32) -> Self {
        EnvId(raw)
    }
}

impl NonZeroId for V {
    #[inline(always)]
    fn raw(self) -> u32 {
        self.0
    }

    #[inline(always)]
    fn from_raw(raw: u32) -> Self {
        V(raw)
    }
}

pub(super) type EnvIndex = IdIndex<EnvId>;
pub(super) type NeuIndex = IdIndex<V>;

#[derive(Clone)]
pub(super) struct IdIndex<T: NonZeroId> {
    slots: Vec<u32>,
    len: usize,
    limit: usize,
    /// Low bits hold the non-zero arena ID. High bits hold a fingerprint.
    id_mask: u32,
    _marker: PhantomData<T>,
}

impl<T: NonZeroId> Default for IdIndex<T> {
    fn default() -> Self {
        Self {
            slots: Vec::new(),
            len: 0,
            limit: 0,
            id_mask: 0,
            _marker: PhantomData,
        }
    }
}

impl<T: NonZeroId> IdIndex<T> {
    #[inline]
    pub(super) fn get(&self, hash: u32, matches: impl Fn(T) -> bool) -> Option<T> {
        if self.slots.is_empty() {
            return None;
        }
        let mask = self.slots.len() - 1;
        let tag = hash & !self.id_mask;
        let mut i = hash as usize & mask;
        loop {
            let word = self.slots[i];
            if word == 0 {
                return None;
            }
            let id = T::from_raw(word & self.id_mask);
            if word & !self.id_mask == tag && matches(id) {
                return Some(id);
            }
            i = (i + 1) & mask;
        }
    }

    #[inline]
    pub(super) fn probe(
        &mut self,
        hash: u32,
        matches: impl Fn(T) -> bool,
        hash_of: impl Fn(T) -> u32,
    ) -> Probe<T> {
        if self.len >= self.limit {
            self.grow(hash_of);
        }
        let mask = self.slots.len() - 1;
        let tag = hash & !self.id_mask;
        let mut i = hash as usize & mask;
        loop {
            let word = self.slots[i];
            if word == 0 {
                return Probe::Vacant(i);
            }
            let id = T::from_raw(word & self.id_mask);
            if word & !self.id_mask == tag && matches(id) {
                return Probe::Found(id);
            }
            i = (i + 1) & mask;
        }
    }

    #[inline]
    pub(super) fn insert_at(&mut self, i: usize, hash: u32, id: T) {
        let raw = id.raw();
        debug_assert!(raw != 0 && self.slots[i] == 0);
        if raw > self.id_mask {
            self.widen(raw);
        }
        self.slots[i] = raw | (hash & !self.id_mask);
        self.len += 1;
    }

    /// Arena IDs need not be dense in the index. Give the ID as many bits as it
    /// needs, removing those bits from every stored fingerprint.
    #[cold]
    fn widen(&mut self, raw: u32) {
        let mask = u32::MAX >> raw.leading_zeros();
        let keep = !(mask ^ self.id_mask);
        for word in &mut self.slots {
            *word &= keep;
        }
        self.id_mask = mask;
    }

    #[cold]
    fn grow(&mut self, hash_of: impl Fn(T) -> u32) {
        let size = (2 * self.slots.len()).max(1024);
        self.id_mask |= 0x00ff_ffff;
        let old = std::mem::replace(&mut self.slots, vec![0; size]);
        let mask = size - 1;
        self.limit = size / 64 * 49;
        for word in old {
            if word != 0 {
                let mut i = hash_of(T::from_raw(word & self.id_mask)) as usize & mask;
                while self.slots[i] != 0 {
                    i = (i + 1) & mask;
                }
                self.slots[i] = word;
            }
        }
    }

    pub(super) fn match_capacity(&mut self, working: &Self, hash_of: impl Fn(T) -> u32) {
        while self.slots.len() < working.slots.len() {
            self.grow(&hash_of);
        }
    }

    #[cfg(any(debug_assertions, test))]
    pub(super) fn ids_below(&self, end: usize) -> bool {
        self.slots
            .iter()
            .all(|word| *word == 0 || ((word & self.id_mask) as usize) < end)
    }

    pub(super) fn clear(&mut self) {
        if self.len > 0 {
            self.slots.fill(0);
            self.len = 0;
            self.id_mask = 0x00ff_ffff;
        }
    }

    pub(super) fn len(&self) -> usize {
        self.len
    }

    pub(super) fn size(&self) -> usize {
        self.slots.capacity() * std::mem::size_of::<u32>()
    }

    pub(super) fn live_size(&self) -> usize {
        self.len * std::mem::size_of::<u32>()
    }
}

#[cfg(test)]
include!("../../tests/unit/nbe/env_index.rs");
