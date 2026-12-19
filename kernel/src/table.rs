//! An open-addressing hash table for keys packed into a `u64`.
//!
//! Lookups hash with one multiplication and probe linearly through slots that
//! hold key and value side by side, so a hit usually touches one cache line.
//! `u64::MAX` marks an empty slot and is not a valid key. The table stays at
//! most 77% full; clearing keeps the allocation.

const EMPTY: [u32; 2] = [u32::MAX; 2];
const MIN_SLOTS: usize = 1 << 10;

/// Two words keep a key beside a 32-bit value without rounding the slot up
/// to the alignment of a `u64`.
#[derive(Clone, Copy)]
struct Slot<T> {
    key: [u32; 2],
    value: T,
}

#[derive(Clone)]
pub(crate) struct Table<T: Copy> {
    slots: Vec<Slot<T>>,
    len: usize,
    /// The length at which the table grows.
    limit: usize,
    shift: u32,
    filler: T,
}

/// Where a lookup ended: the value found, or the empty slot to insert into.
pub(crate) enum Probe<T> {
    Found(T),
    Vacant(usize),
}

#[inline]
pub(crate) fn pack(a: u32, b: u32) -> u64 {
    (u64::from(a) << 32) | u64::from(b)
}

#[inline]
fn words(key: u64) -> [u32; 2] {
    // Match the little-endian layout of a packed key without requiring
    // eight-byte slot alignment or rotating the key on every lookup.
    [key as u32, (key >> 32) as u32]
}

impl<T: Copy + Default> Default for Table<T> {
    fn default() -> Self {
        Self {
            slots: Vec::new(),
            len: 0,
            limit: 0,
            shift: 64,
            filler: T::default(),
        }
    }
}

impl<T: Copy + Default> Table<T> {
    #[inline]
    fn home(&self, key: u64) -> usize {
        (key.wrapping_mul(0x9E37_79B9_7F4A_7C15) >> self.shift) as usize
    }

    /// Look `key` up; on a miss, return the slot `insert_at` fills, valid
    /// until the next insertion.
    #[inline(always)]
    pub(crate) fn probe(&mut self, key: u64) -> Probe<T> {
        debug_assert!(key != u64::MAX);
        if self.len >= self.limit {
            self.grow();
        }
        let mask = self.slots.len() - 1;
        let mut i = self.home(key);
        let key = words(key);
        loop {
            let slot = self.slots[i];
            if slot.key == EMPTY {
                return Probe::Vacant(i);
            }
            if slot.key == key {
                return Probe::Found(slot.value);
            }
            i = (i + 1) & mask;
        }
    }

    #[inline(always)]
    pub(crate) fn insert_at(&mut self, slot: usize, key: u64, value: T) {
        debug_assert!(self.slots[slot].key == EMPTY);
        debug_assert!(key != u64::MAX);
        self.slots[slot] = Slot {
            key: words(key),
            value,
        };
        self.len += 1;
    }

    #[inline(always)]
    pub(crate) fn get(&self, key: u64) -> Option<T> {
        if self.len == 0 {
            return None;
        }
        let mask = self.slots.len() - 1;
        let mut i = self.home(key);
        let key = words(key);
        loop {
            let slot = self.slots[i];
            if slot.key == EMPTY {
                return None;
            }
            if slot.key == key {
                return Some(slot.value);
            }
            i = (i + 1) & mask;
        }
    }

    pub(crate) fn insert(&mut self, key: u64, value: T) {
        debug_assert!(key != u64::MAX);
        if self.len >= self.limit {
            self.grow();
        }
        let mask = self.slots.len() - 1;
        let mut i = self.home(key);
        let key_words = words(key);
        loop {
            let slot = self.slots[i].key;
            if slot == EMPTY {
                self.insert_at(i, key, value);
                return;
            }
            if slot == key_words {
                self.slots[i].value = value;
                return;
            }
            i = (i + 1) & mask;
        }
    }

    /// Retain the working table's allocation size across a reduction rollback.
    pub(crate) fn match_capacity(&mut self, working: &Self) {
        while self.slots.len() < working.slots.len() {
            self.grow();
        }
    }

    #[cfg(any(debug_assertions, test))]
    pub(crate) fn all_entries(&self, valid: impl Fn(u32, u32, T) -> bool) -> bool {
        self.slots.iter().all(|slot| slot.key == EMPTY || valid(slot.key[1], slot.key[0], slot.value))
    }

    /// Copy the occupied slots in table order for a reduction checkpoint.
    pub(crate) fn entries(&self) -> Vec<(u64, T)> {
        let mut pairs = Vec::new();
        if self.len != 0 {
            for slot in &self.slots {
                if slot.key != EMPTY {
                    pairs.push((pack(slot.key[1], slot.key[0]), slot.value));
                }
            }
        }
        pairs
    }

    pub(crate) fn len(&self) -> usize {
        self.len
    }

    pub(crate) fn size(&self) -> usize {
        self.slots.capacity() * std::mem::size_of::<Slot<T>>()
    }

    pub(crate) fn live_size(&self) -> usize {
        self.len * std::mem::size_of::<Slot<T>>()
    }

    pub(crate) fn clear(&mut self) {
        if self.len > 0 {
            if self.slots.len() > (1 << 16) && self.len * 4 < self.slots.len() {
                self.slots = Vec::new();
                self.limit = 0;
                self.shift = 64;
            } else {
                for slot in &mut self.slots {
                    slot.key = EMPTY;
                }
            }
            self.len = 0;
        }
    }

    #[cold]
    #[inline(never)]
    fn grow(&mut self) {
        let size = (2 * self.slots.len()).max(MIN_SLOTS);
        let empty = Slot {
            key: EMPTY,
            value: self.filler,
        };
        let old = std::mem::replace(&mut self.slots, vec![empty; size]);
        self.shift = 64 - size.trailing_zeros();
        self.limit = size / 64 * 49;
        let mask = size - 1;
        for slot in old {
            if slot.key != EMPTY {
                let mut i = self.home(pack(slot.key[1], slot.key[0]));
                while self.slots[i].key != EMPTY {
                    i = (i + 1) & mask;
                }
                self.slots[i] = slot;
            }
        }
    }
}

/// Direct-mapped cache of `u32` values with O(1) epoch clearing, of up to `2^BITS` slots. It is allocated on first
/// insertion, so that empty stores use no heap memory, at `2^FIRST_BITS` slots, and grows fourfold, dropping its
/// entries, whenever half as many insertions as it has slots were made at its size: short-lived stores stay small.
/// A slot is its key and its epoch and value packed (`epoch << 32 | value`); an all-zero slot is empty, as epoch 0
/// is never current.
#[derive(Clone)]
pub(crate) struct Lossy<const BITS: u32> {
    slots: Vec<[u64; 2]>,
    /// `64 - log2(slots.len())`: the shift that maps a key's hash to a slot.
    shift: u32,
    /// Insertions at the current size, counted while it can still grow (at most half its slots).
    inserted: usize,
    epoch: u32,
}

const FIRST_BITS: u32 = 10;

impl<const BITS: u32> Default for Lossy<BITS> {
    fn default() -> Self {
        Self {
            slots: Vec::new(),
            shift: 64,
            inserted: 0,
            epoch: 1,
        }
    }
}

impl<const BITS: u32> Lossy<BITS> {
    #[inline(always)]
    fn idx(&self, key: u64) -> usize {
        (key.wrapping_mul(0x9E37_79B9_7F4A_7C15) >> self.shift) as usize
    }

    #[inline(always)]
    pub(crate) fn get(&self, key: u64) -> Option<u32> {
        if self.slots.is_empty() {
            return None;
        }
        let [slot_key, packed] = self.slots[self.idx(key)];
        if (packed >> 32) as u32 == self.epoch && slot_key == key {
            Some(packed as u32)
        } else {
            None
        }
    }

    #[inline(always)]
    pub(crate) fn insert(&mut self, key: u64, value: u32) {
        if self.slots.len() < 1 << BITS {
            if self.inserted >= self.slots.len() / 2 {
                self.grow();
            }
            self.inserted += 1;
        }
        let i = self.idx(key);
        self.slots[i] = [key, (u64::from(self.epoch) << 32) | u64::from(value)];
    }

    #[cold]
    #[inline(never)]
    fn grow(&mut self) {
        let bits = if self.slots.is_empty() { FIRST_BITS.min(BITS) } else { (64 - self.shift + 2).min(BITS) };
        self.slots = vec![[0; 2]; 1usize << bits];
        self.shift = 64 - bits;
        self.inserted = 0;
    }

    #[inline]
    pub(crate) fn clear(&mut self) {
        if self.slots.is_empty() {
            return;
        }
        self.epoch = self.epoch.wrapping_add(1);
        if self.epoch == 0 {
            for slot in &mut self.slots {
                slot[1] &= u64::from(u32::MAX);
            }
            self.epoch = 1;
        }
    }

    pub(crate) fn size(&self) -> usize {
        self.slots.capacity() * std::mem::size_of::<[u64; 2]>()
    }
}

#[cfg(test)]
include!("../tests/unit/table.rs");
