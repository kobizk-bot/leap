//! Membership in immutable object images, with the last image and unmapped gap cached independently.
#![forbid(unsafe_code)]

#[derive(Default)]
pub(super) struct ImageRanges {
    generation: usize,
    exports: Vec<(usize, usize)>,
    ranges: Vec<(usize, usize)>,
    /// Cached `(lo, len)` hit and miss intervals: `address.wrapping_sub(lo) < len` is a single branch.
    hit: [(usize, usize); 2],
    miss: [(usize, usize); 2],
}

impl ImageRanges {
    pub(super) fn update(&mut self, images: &lean_rt::images::Images) {
        let generation = images.generation();
        if self.generation == generation { return; }
        self.ranges.clear();
        self.generation = images.mapped_ranges(&mut self.ranges);
        self.sort_ranges();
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
        self.miss = [(0, 0); 2];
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
        self.hit = [(0, 0); 2];
        self.miss = [(0, 0); 2];
    }

    #[inline(always)]
    pub(super) fn contains(&mut self, address: usize) -> bool {
        let m0 = self.miss[0];
        if address.wrapping_sub(m0.0) < m0.1 { return false; }
        let h0 = self.hit[0];
        if address.wrapping_sub(h0.0) < h0.1 { return true; }
        self.contains_slow(address)
    }

    #[cold]
    #[inline(never)]
    fn contains_slow(&mut self, address: usize) -> bool {
        let m1 = self.miss[1];
        if address.wrapping_sub(m1.0) < m1.1 {
            self.miss.swap(0, 1);
            return false;
        }
        let h1 = self.hit[1];
        if address.wrapping_sub(h1.0) < h1.1 {
            self.hit.swap(0, 1);
            return true;
        }
        let i = self.ranges.partition_point(|r| r.0 <= address);
        if i > 0 && address < self.ranges[i - 1].1 {
            let r = self.ranges[i - 1];
            self.hit[1] = self.hit[0];
            self.hit[0] = (r.0, r.1 - r.0);
            true
        } else {
            let lo = if i == 0 { 0 } else { self.ranges[i - 1].1 };
            let hi = self.ranges.get(i).map_or(usize::MAX, |r| r.0);
            self.miss[1] = self.miss[0];
            self.miss[0] = (lo, hi - lo);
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
}
