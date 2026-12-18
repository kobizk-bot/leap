//! Immutable-prefix/private-suffix arena.
#![allow(clippy::collapsible_if, clippy::manual_map)]
use crate::storage::Base;
use crate::verified_exclusive::arc_exclusive_mut;
use std::sync::Arc;

impl<T> crate::storage::PageCache for Arena<T> {
    type Record = T;
    fn pages(&self) -> Option<&crate::storage::page_cache::Pages<Self::Record>> {
        self.base.pages()
    }
    fn pages_mut(&mut self) -> Option<&mut crate::storage::page_cache::Pages<Self::Record>> {
        self.base.pages_mut()
    }
}

impl<T> Arena<T> {
    pub(crate) fn from_base(base: Base<T>) -> Self {
        Self { base: Arc::new(base), tail: Vec::new(), private: false, leases: 0 }
    }
    pub fn allocation_counts(&self) -> (usize, usize) {
        (self.base.capacity(), self.tail.capacity())
    }
    /// The length of the frozen prefix, shared with every fork.
    pub fn base_len(&self) -> usize {
        self.base.len()
    }
    /// The frozen prefix, shared with every fork.
    pub fn base(&self) -> &Base<T> {
        &self.base
    }
    /// The frozen prefix as the allocation a fork shares, for a read view of a private fork, a member of that fork's
    /// family (`Terms::frozen`).
    pub(crate) fn shared_base(&self) -> Arc<Base<T>> {
        assert!(self.private, "only a fork's base is lent to a view");
        self.base.clone()
    }
    /// Whether forks of this owner are outstanding.
    pub(crate) fn leased(&self) -> bool {
        self.leases > 0
    }
    /// Seal this owner's values into its base and give a base sharing them (`Base::share`): the arena's sequence
    /// does not change. `None` when the arena is a fork or forks of it are outstanding.
    pub(crate) fn seal_shared(&mut self) -> Option<Base<T>> {
        if self.private || self.leases > 0 || !self.freeze() {
            return None;
        }
        let base = arc_exclusive_mut(&mut self.base);
        base.seal();
        Some(base.share())
    }
    /// Direct read slice when the frozen prefix is empty (empty slice otherwise),
    /// matching `Base::contiguous`.
    #[inline(always)]
    pub(crate) fn unfrozen_tail(&self) -> &[T] {
        if self.base.is_empty() {
            self.tail.as_slice()
        } else {
            &[]
        }
    }
    /// Make room for `n` more elements in an unshared arena; the contents do
    /// not change. When the frozen prefix is still empty, reserve `tail` so
    /// subsequent pushes write directly into it and the first `freeze()` swaps
    /// the single allocation into `base` without copying or holding both.
    /// While forks are outstanding the base is not grown.
    pub fn reserve(&mut self, n: usize) {
        if !self.private && self.tail.is_empty() {
            if self.base.is_empty() {
                self.tail.reserve(n);
            } else if self.leases == 0 {
                arc_exclusive_mut(&mut self.base).reserve(n);
            }
        }
    }
}

pub struct Arena<T> {
    base: Arc<Base<T>>,
    tail: Vec<T>,
    private: bool,
    /// The owner's outstanding forks: their families hold `base` until each lease is retired.
    leases: usize,
}

/// A fork of an arena's base, which its owner counts until the lease is retired.
#[must_use]
pub(crate) struct ArenaLease {
    held: (),
}

impl<T> Default for Arena<T> {
    fn default() -> Self {
        Self { base: Arc::new(Base::new()), tail: Vec::new(), private: false, leases: 0 }
    }
}

impl<T> Arena<T> {
    pub fn len(&self) -> usize {
        self.base.len() + self.tail.len()
    }

    pub fn freeze(&mut self) -> bool {
        if self.tail.is_empty() {
            return true;
        }
        if self.private || self.leases > 0 {
            return false;
        }
        let base = arc_exclusive_mut(&mut self.base);
        base.append(&mut self.tail);
        true
    }

    pub fn push(&mut self, value: T) {
        self.tail.push(value);
    }

    pub fn can_truncate(&self, n: usize) -> bool {
        if n >= self.base.len() {
            n <= self.len()
        } else {
            !self.private && self.tail.is_empty() && self.leases == 0 && self.base.can_rewind(n)
        }
    }

    pub fn truncate(&mut self, n: usize) -> bool {
        if n >= self.base.len() {
            self.tail.truncate(n - self.base.len());
            true
        } else if self.private || !self.tail.is_empty() || self.leases > 0 {
            false
        } else {
            let base = arc_exclusive_mut(&mut self.base);
            if !base.can_rewind(n) {
                return false;
            }
            base.truncate(n);
            true
        }
    }

    pub fn drain_from(&mut self, n: usize) -> Option<Vec<T>> {
        if n >= self.base.len() {
            Some(self.tail.split_off(n - self.base.len()))
        } else if self.private || !self.tail.is_empty() || self.leases > 0 {
            None
        } else {
            let base = arc_exclusive_mut(&mut self.base);
            if !base.can_rewind(n) {
                return None;
            }
            Some(base.split_off(n))
        }
    }

    // A private fork of a private fork: a member of that fork's family.
    pub fn fork(&self) -> Self {
        assert!(self.tail.is_empty() && self.private);
        Self { base: self.base.clone(), tail: Vec::new(), private: true, leases: 0 }
    }

    // A private fork of this owner's frozen arena, which the owner counts until `retire` takes its lease back.
    pub(crate) fn fork_leased(&mut self) -> (Self, ArenaLease) {
        assert!(self.tail.is_empty() && !self.private && self.leases < usize::MAX);
        self.leases = self.leases + 1;
        (
            Self { base: self.base.clone(), tail: Vec::new(), private: true, leases: 0 },
            ArenaLease { held: () },
        )
    }

    // Retire a fork of this owner whose family is gone.
    pub(crate) fn retire(&mut self, lease: ArenaLease) {
        let ArenaLease { held: () } = lease;
        assert!(self.leases > 0);
        self.leases = self.leases - 1;
    }

    pub fn get(&self, i: usize) -> &T
    where
        T: crate::storage::PageRecord,
    {
        self.base.get_with_tail(i, &self.tail).expect("arena index out of bounds")
    }

    pub fn try_get(&self, i: usize) -> Option<&T>
    where
        T: crate::storage::PageRecord,
    {
        self.base.get_with_tail(i, &self.tail)
    }
}

impl<T: crate::storage::PageRecord> std::ops::Index<usize> for Arena<T> {
    type Output = T;

    fn index(&self, i: usize) -> &Self::Output {
        self.get(i)
    }
}

#[cfg(test)]
include!("../tests/unit/verified_arena.rs");
