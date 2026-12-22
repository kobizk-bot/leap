//! Membership in immutable object images, with the last image, unmapped gap, and a direct-mapped interval cache.
#![forbid(unsafe_code)]

const CACHE_SIZE: usize = 64;
const CACHE_MASK: usize = CACHE_SIZE - 1;

pub(super) struct ImageRanges {
    generation: usize,
    startup_pack: (usize, usize),
    exports: Vec<(usize, usize)>,
    ranges: Vec<(usize, usize)>,
    /// Last hit and miss `(lo, len)` intervals: `address.wrapping_sub(lo) < len` is a single branch.
    hit: (usize, usize),
    miss: (usize, usize),
    /// Direct-mapped cache of `(lo, len)` intervals (both hits and misses), indexed by page hash.
    /// Empty slots hold `(0, 0)` so `address.wrapping_sub(0) < 0` is always false.
    table: [(usize, usize); CACHE_SIZE],
    /// Bit `s` is set iff `table[s]` is a mapped (hit) interval rather than an unmapped gap (miss).
    inside: u64,
}

impl Default for ImageRanges {
    fn default() -> Self {
        Self {
            generation: 0,
            startup_pack: (0, 0),
            exports: Vec::new(),
            ranges: Vec::new(),
            hit: (0, 0),
            miss: (0, 0),
            table: [(0, 0); CACHE_SIZE],
            inside: 0,
        }
    }
}

impl ImageRanges {
    #[inline(always)]
    fn slot(address: usize) -> usize {
        ((address >> 12) ^ (address >> 18)) & CACHE_MASK
    }

    fn clear_cache(&mut self) {
        self.hit = (0, 0);
        self.miss = (0, 0);
        self.table = [(0, 0); CACHE_SIZE];
        self.inside = 0;
    }

    pub(super) fn update(&mut self, images: &lean_rt::images::Images) {
        let generation = images.generation();
        let pack = crate::elab::lean_meta::startup_pack_range().unwrap_or_default();
        if self.generation == generation && self.startup_pack == pack { return; }
        self.ranges.clear();
        self.generation = images.mapped_ranges(&mut self.ranges);
        self.startup_pack = pack;
        let (begin, size) = pack;
        if size > 0 {
            let raw_end = begin.saturating_add(size);
            let end = if begin != 0 && begin & 4095 == 0 {
                raw_end.checked_next_multiple_of(4096).unwrap_or(raw_end)
            } else {
                raw_end
            };
            self.ranges.push((begin, end));
        }
        self.sort_ranges();
    }

    /// The startup pack contains only immutable data. Test its address interval before
    /// reading an object header, which can fault a cold page into each forked lane.
    #[inline(always)]
    pub(super) fn in_startup_pack(&self, address: usize) -> bool {
        address.wrapping_sub(self.startup_pack.0) < self.startup_pack.1
    }

    /// A build module's published entry region contains only immutable serialized data.
    pub(super) fn insert_export(&mut self, begin: usize, size: usize) {
        if size == 0 { return; }
        // Page-aligned mappings (`ZygotePack` and mmap regions) own their trailing partial page exclusively;
        // rounding `end` to the page boundary lets contiguous packed sections coalesce into one interval.
        let end = if begin & 4095 == 0 { (begin + size).next_multiple_of(4096) } else { begin + size };
        let range = (begin, end);
        self.exports.push(range);
        let pos = self.ranges.partition_point(|r| r.0 < begin);
        if pos > 0 && begin <= self.ranges[pos - 1].1 {
            self.ranges[pos - 1].1 = self.ranges[pos - 1].1.max(end);
            while pos < self.ranges.len() && self.ranges[pos].0 <= self.ranges[pos - 1].1 {
                self.ranges[pos - 1].1 = self.ranges[pos - 1].1.max(self.ranges[pos].1);
                self.ranges.remove(pos);
            }
        } else if pos < self.ranges.len() && end >= self.ranges[pos].0 {
            self.ranges[pos].0 = begin;
            self.ranges[pos].1 = self.ranges[pos].1.max(end);
            while pos + 1 < self.ranges.len() && self.ranges[pos + 1].0 <= self.ranges[pos].1 {
                self.ranges[pos].1 = self.ranges[pos].1.max(self.ranges[pos + 1].1);
                self.ranges.remove(pos + 1);
            }
        } else {
            self.ranges.insert(pos, range);
        }
        self.clear_cache();
    }

    fn sort_ranges(&mut self) {
        self.ranges.extend_from_slice(&self.exports);
        self.ranges.sort_unstable();
        let mut out = 0usize;
        for i in 0..self.ranges.len() {
            let r = self.ranges[i];
            if r.0 >= r.1 { continue; }
            if out > 0 && r.0 <= self.ranges[out - 1].1 {
                self.ranges[out - 1].1 = self.ranges[out - 1].1.max(r.1);
            } else {
                self.ranges[out] = r;
                out += 1;
            }
        }
        self.ranges.truncate(out);
        self.clear_cache();
    }

    #[inline(always)]
    pub(super) fn contains(&mut self, address: usize) -> bool {
        let m0 = self.miss;
        if address.wrapping_sub(m0.0) < m0.1 { return false; }
        let h0 = self.hit;
        if address.wrapping_sub(h0.0) < h0.1 { return true; }
        self.contains_slow(address)
    }

    #[inline(never)]
    fn contains_slow(&mut self, address: usize) -> bool {
        let s = Self::slot(address);
        let entry = self.table[s];
        if address.wrapping_sub(entry.0) < entry.1 {
            let hit = (self.inside >> s) & 1 != 0;
            if hit {
                self.hit = entry;
            } else {
                self.miss = entry;
            }
            return hit;
        }
        let i = self.ranges.partition_point(|r| r.0 <= address);
        if i > 0 && address < self.ranges[i - 1].1 {
            let r = self.ranges[i - 1];
            let entry = (r.0, r.1 - r.0);
            self.hit = entry;
            self.table[s] = entry;
            self.inside |= 1u64 << s;
            true
        } else {
            let lo = if i == 0 { 0 } else { self.ranges[i - 1].1 };
            let hi = self.ranges.get(i).map_or(usize::MAX, |r| r.0);
            let entry = (lo, hi - lo);
            self.miss = entry;
            self.table[s] = entry;
            self.inside &= !(1u64 << s);
            false
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn reset(images: &mut ImageRanges, ranges: impl Iterator<Item = (usize, usize)>) {
        images.ranges.clear();
        images.ranges.extend(ranges);
        images.sort_ranges();
    }

    #[test]
    fn startup_pack_membership_is_exact_and_independent_of_cached_gaps() {
        let mut images = ImageRanges::default();
        assert!(!images.in_startup_pack(0));
        assert!(!images.in_startup_pack(usize::MAX));
        images.startup_pack = (0x4000, 0x1234);
        assert!(!images.in_startup_pack(0x3fff));
        assert!(images.in_startup_pack(0x4000));
        assert!(images.in_startup_pack(0x5233));
        assert!(!images.in_startup_pack(0x5234));
        assert!(!images.in_startup_pack(usize::MAX));
        images.update(&lean_rt::images::Images::new(Vec::new()));
        assert!(!images.in_startup_pack(0x4000));
    }

    #[test]
    fn published_module_entries_invalidate_cached_gaps_and_survive_image_loads() {
        let mut images = ImageRanges::default();
        reset(&mut images, [(100, 200)].into_iter());
        assert!(!images.contains(50));
        images.insert_export(48, 8);
        assert!(images.contains(50));
        reset(&mut images, [(120, 200)].into_iter());
        assert!(images.contains(55));
        assert!(!images.contains(56));
    }

    #[test]
    fn cached_images_and_gaps_match_membership_across_image_changes() {
        let mut images = ImageRanges::default();
        assert!(!images.contains(42));
        for ranges in [vec![(10, 20), (30, 50), (60, 65)], vec![(0, 15), (40, 60)], vec![]] {
            reset(&mut images, ranges.iter().rev().copied());
            for offset in 0..73 {
                for i in 0..73 {
                    let address = (offset + i * 17) % 73;
                    assert_eq!(images.contains(address), ranges.iter().any(|&(lo, hi)| lo <= address && address < hi));
                }
            }
        }
    }

    #[test]
    fn direct_mapped_table_handles_many_page_ranges_and_export_invalidation() {
        let mut images = ImageRanges::default();
        let base = 0x1000_0000usize;
        // 300 mapped 4 KiB pages separated by 4 KiB gaps (more than CACHE_SIZE so slots collide too).
        let ranges: Vec<(usize, usize)> = (0..300)
            .map(|k| {
                let lo = base + k * 0x2000;
                (lo, lo + 0x1000)
            })
            .collect();
        reset(&mut images, ranges.iter().copied());
        for round in 0..3 {
            for k in 0..300 {
                let idx = (k * 37 + round * 13) % 300;
                let lo = base + idx * 0x2000;
                assert!(images.contains(lo));
                assert!(images.contains(lo + 0xfff));
                assert!(!images.contains(lo + 0x1000));
                assert!(!images.contains(lo + 0x1fff));
            }
        }
        // Populate a table slot with gap 5, then move `miss` to gap 10 so gap 5 lives only in `table`.
        let gap5 = base + 5 * 0x2000 + 0x1000;
        let gap10 = base + 10 * 0x2000 + 0x1000;
        assert!(!images.contains(gap5 + 16));
        assert!(!images.contains(gap10 + 16));
        assert_ne!(images.miss.0, gap5);
        // Publishing an export covering gap 5 must invalidate the table entry too.
        images.insert_export(gap5, 0x1000);
        assert!(images.contains(gap5 + 16));
        assert!(!images.contains(gap10 + 16));
        assert!(!images.contains(usize::MAX));
    }
}
