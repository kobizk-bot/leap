//! Interning maps used as hints by the scope backend.
#![allow(clippy::manual_map, clippy::question_mark)]
use crate::storage::{Map, PageRecord, StableHash};
use crate::verified_exclusive::arc_exclusive_mut;
use rustc_hash::FxHashMap;
use std::{collections::hash_map::Iter, hash::Hash, sync::Arc};

impl<K, V> crate::storage::PageCache for Interner<K, V> {
    type Record = (K, V);
    fn pages(&self) -> Option<&crate::storage::page_cache::Pages<Self::Record>> {
        self.base.pages()
    }
    fn pages_mut(&mut self) -> Option<&mut crate::storage::page_cache::Pages<Self::Record>> {
        self.base.pages_mut()
    }
}

impl<K: Hash + Eq + StableHash, V> Interner<K, V> {
    pub(crate) fn from_base(base: Map<K, V>) -> Self {
        Self { base: Arc::new(base), tail: FxHashMap::default(), private: false, leases: 0 }
    }
    /// Whether forks of this owner are outstanding.
    pub(crate) fn leased(&self) -> bool {
        self.leases > 0
    }
    /// The interner's map, its tail merged into its base: `None` when the interner is a fork or forks of it are
    /// outstanding.
    pub(crate) fn frozen_map(&mut self) -> Option<Map<K, V>>
    where
        K: Copy,
        V: Clone,
        (K, V): PageRecord,
    {
        if self.private || self.leases > 0 || !self.freeze() {
            return None;
        }
        Some((*self.base).clone())
    }
    /// Iterate the visible bindings. Panics if the base map has a flat component.
    /// Term hints keep the image index separately from the mutable heads interner.
    pub(crate) fn local_entries(&self) -> LocalEntries<'_, K, V> {
        LocalEntries { base: self.base.local_entries(), tail: &self.tail, remaining: self.tail.iter() }
    }
    pub fn entry_counts(&self) -> (usize, usize) {
        (self.base.len(), self.tail.len())
    }
    pub fn allocation_counts(&self) -> (usize, usize, usize, usize) {
        (
            self.base.len(),
            self.base.capacity(),
            self.tail.len(),
            self.tail.capacity(),
        )
    }
}

/// Live entries of an interner without a flat map. Each key occurs once, with its newest value.
pub(crate) struct LocalEntries<'a, K, V> {
    base: Iter<'a, K, V>,
    tail: &'a FxHashMap<K, V>,
    remaining: Iter<'a, K, V>,
}

impl<K: Hash + Eq + Copy, V: Copy> LocalEntries<'_, K, V> {
    pub(crate) fn next(&mut self) -> Option<(K, V)> {
        while let Some((key, value)) = self.base.next() {
            if !self.tail.contains_key(key) {
                return Some((*key, *value));
            }
        }
        match self.remaining.next() {
            Some((key, value)) => Some((*key, *value)),
            None => None,
        }
    }
}

/// `leases` counts the owner's outstanding forks: their families hold `base` until each lease is retired.
pub struct Interner<K, V = u32> {
    base: Arc<Map<K, V>>,
    tail: FxHashMap<K, V>,
    private: bool,
    leases: usize,
}

/// A fork of an interner's base, which its owner counts until the lease is retired.
#[must_use]
pub(crate) struct InternerLease {
    held: (),
}

impl<K, V> Default for Interner<K, V> {
    fn default() -> Self {
        Self { base: Arc::new(Map::default()), tail: FxHashMap::default(), private: false, leases: 0 }
    }
}

impl<K: Hash + Eq + StableHash + Clone, V> Interner<K, V> {
    #[inline]
    pub fn get(&self, key: &K) -> Option<&V>
    where
        (K, V): PageRecord,
    {
        if let Some(value) = self.tail.get(key) {
            Some(value)
        } else {
            self.base.get(key)
        }
    }

    #[inline]
    pub fn get_local(&self, key: &K) -> Option<&V> {
        self.tail.get(key)
    }

    pub fn clear_local(&mut self) {
        if self.tail.capacity() <= 16384 {
            self.tail.clear();
        } else {
            self.tail = FxHashMap::default();
        }
    }

    // While forks are outstanding, or the tail is already in use, a key goes to the tail.
    #[inline]
    pub fn insert(&mut self, key: K, value: V)
    where
        (K, V): PageRecord,
    {
        #[cfg(feature = "diagnostic")]
        if !self.private && self.tail.is_empty() && self.leases > 0 {
            crate::diagnostic::leased_insert(Arc::strong_count(&self.base) > 1);
        }
        if self.private || !self.tail.is_empty() || self.leases > 0 {
            self.tail.insert(key, value);
        } else {
            arc_exclusive_mut(&mut self.base).insert(key, value);
        }
    }

    pub fn remove(&mut self, key: &K) -> bool
    where
        (K, V): PageRecord,
    {
        if self.tail.remove(key).is_some() {
            true
        } else if self.private || self.leases > 0 {
            false
        } else {
            arc_exclusive_mut(&mut self.base).remove(key);
            true
        }
    }

    // Remove both bindings when the base is the owner's alone. Otherwise only a
    // tail-only key can be removed while preserving the inherited base.
    #[inline]
    pub fn remove_exact(&mut self, key: &K) -> bool
    where
        (K, V): PageRecord,
    {
        if !self.private && self.leases == 0 {
            self.tail.remove(key);
            arc_exclusive_mut(&mut self.base).remove(key);
            return true;
        }
        if self.base.get(key).is_some() {
            false
        } else {
            self.tail.remove(key).is_some()
        }
    }

    // A private fork of a private fork: a member of that fork's family.
    pub fn fork(&self) -> Self {
        assert!(self.tail.is_empty() && self.private);
        Self { base: self.base.clone(), tail: FxHashMap::default(), private: true, leases: 0 }
    }

    // A private fork of this owner's frozen interner, counted until `retire` takes its lease back.
    pub(crate) fn fork_leased(&mut self) -> (Self, InternerLease) {
        assert!(self.tail.is_empty() && !self.private && self.leases < usize::MAX);
        self.leases = self.leases + 1;
        (
            Self { base: self.base.clone(), tail: FxHashMap::default(), private: true, leases: 0 },
            InternerLease { held: () },
        )
    }

    // Retire a fork of this owner whose family is gone.
    pub(crate) fn retire(&mut self, lease: InternerLease) {
        let InternerLease { held: () } = lease;
        assert!(self.leases > 0);
        self.leases = self.leases - 1;
    }
}

impl<K: Hash + Eq + StableHash + Copy, V: Clone> Interner<K, V>
where
    (K, V): PageRecord,
{
    pub fn freeze(&mut self) -> bool {
        if self.tail.is_empty() {
            return true;
        }
        if self.private || self.leases > 0 {
            return false;
        }
        #[cfg(feature = "diagnostic")]
        crate::diagnostic::merged(self.tail.len());
        {
            let base = arc_exclusive_mut(&mut self.base);
            let mut remaining = self.tail.len();
            let mut entries = self.tail.iter();
            while remaining > 0 {
                if let Some((key, value)) = entries.next() {
                    base.insert(*key, value.clone());
                } else {
                    break;
                }
                remaining -= 1;
            }
        }
        self.tail = FxHashMap::default();
        true
    }
}
