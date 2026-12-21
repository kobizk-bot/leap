//! Addresses of immutable converted objects whose owners made them persistent. Runtime allocations are
//! eight-byte aligned; each bitmap covers a 4 KiB address range without retaining the objects themselves.
#![forbid(unsafe_code)]
use rustc_hash::FxHashMap;

use std::cell::Cell;

pub(super) struct Persistent {
    zygote_pages: FxHashMap<usize, [u64; 8]>,
    pages: FxHashMap<usize, [u64; 8]>,
    len: usize,
    miss0: Cell<usize>,
    miss1: Cell<usize>,
}

impl Default for Persistent {
    fn default() -> Self {
        Self {
            zygote_pages: FxHashMap::default(),
            pages: FxHashMap::default(),
            len: 0,
            miss0: Cell::new(usize::MAX),
            miss1: Cell::new(usize::MAX),
        }
    }
}

impl Persistent {
    pub(super) fn len(&self) -> usize { self.len }

    pub(super) fn layer_for_lane(&mut self) {
        assert!(self.zygote_pages.is_empty(), "a lane forked from a lane");
        self.zygote_pages = std::mem::take(&mut self.pages);
        self.miss0.set(usize::MAX);
        self.miss1.set(usize::MAX);
    }

    #[inline(always)]
    pub(super) fn contains(&self, address: usize) -> bool {
        debug_assert_eq!(address & 7, 0);
        if self.pages.is_empty() && self.zygote_pages.is_empty() { return false; }
        let page_key = address >> 12;
        if page_key == self.miss0.get() || page_key == self.miss1.get() { return false; }
        let bit = address >> 3 & 511;
        let mask = 1u64 << (bit & 63);
        let mut found_page = false;
        if let Some(page) = self.pages.get(&page_key) {
            if page[bit >> 6] & mask != 0 { return true; }
            found_page = true;
        }
        if !self.zygote_pages.is_empty() && let Some(page) = self.zygote_pages.get(&page_key) {
            if page[bit >> 6] & mask != 0 { return true; }
            found_page = true;
        }
        if !found_page {
            self.miss1.set(self.miss0.get());
            self.miss0.set(page_key);
        }
        false
    }

    pub(super) fn insert(&mut self, address: usize) -> bool {
        debug_assert_eq!(address & 7, 0);
        let page_key = address >> 12;
        let bit = address >> 3 & 511;
        let mask = 1u64 << (bit & 63);
        if !self.zygote_pages.is_empty()
            && let Some(page) = self.zygote_pages.get(&page_key)
            && page[bit >> 6] & mask != 0
        {
            return false;
        }
        let word = &mut self.pages.entry(page_key).or_default()[bit >> 6];
        let fresh = *word & mask == 0;
        *word |= mask;
        if fresh {
            self.len += 1;
            if self.miss0.get() == page_key {
                self.miss0.set(usize::MAX);
            } else if self.miss1.get() == page_key {
                self.miss1.set(usize::MAX);
            }
        }
        fresh
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn aligned_addresses_keep_distinct_bits_across_sparse_pages() {
        let mut addresses = Persistent::default();
        let mut expected = rustc_hash::FxHashSet::default();
        let mut seed = 0x123456789abcdefusize;
        let mut samples = vec![0, 8, 504, 512, 4088, 4096, usize::MAX & !7];
        for i in 0..8192 {
            seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1);
            samples.push(if i % 2 == 0 { seed & !7 } else { seed & 0xfff8 });
        }
        for &address in &samples {
            assert_eq!(addresses.contains(address), expected.contains(&address));
            assert_eq!(addresses.insert(address), expected.insert(address));
            assert_eq!(addresses.len(), expected.len());
            assert!(addresses.contains(address));
        }
        for &address in &samples {
            for bit in 0..512 {
                let adjacent = address & !4095 | bit * 8;
                assert_eq!(addresses.contains(adjacent), expected.contains(&adjacent));
            }
        }
    }

    #[test]
    fn layer_for_lane_preserves_zygote_bits_and_isolates_inserts() {
        let mut p = Persistent::default();
        assert!(p.insert(0x1000));
        assert!(p.insert(0x2008));
        p.layer_for_lane();
        assert!(p.contains(0x1000));
        assert!(p.contains(0x2008));
        assert!(!p.contains(0x1008));
        assert!(!p.insert(0x1000));
        assert!(p.pages.is_empty());
        assert_eq!(p.len(), 2);
        assert!(p.insert(0x1008));
        assert!(p.contains(0x1000));
        assert!(p.contains(0x1008));
        assert!(!p.contains(0x1010));
        assert_eq!(p.len(), 3);
        assert!(!p.contains(0x5000));
        assert!(p.insert(0x5000));
        assert!(p.contains(0x5000));
        assert_eq!(p.len(), 4);
    }
}
