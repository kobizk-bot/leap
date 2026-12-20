//! Packed pages decoded on demand. A Pages<T> denotes one immutable
//! sequence; get(i) returns its ith value, independently of page-cache state.
//! Decoding dispatches directly through the `PageRecord` trait on `T`, keeping
//! OnceLock initialization behind this API.
//! The decoded pages are a cache shared by every Pages made from one by
//! `share`: inputs thawed from one frozen base read through one cache, which
//! nothing evicts while it is shared.
use super::PageRecord;
use crate::flat::Image;
use rustc_hash::FxHashMap;
use std::{
    collections::VecDeque,
    sync::{Arc, Mutex, MutexGuard, OnceLock},
};

// Group page slots into lazily allocated super-blocks (64 pages each) so
// large mapped bases do not allocate an eager flat OnceLock array for every page.
const SUPER_PAGES: usize = 64;
struct Residents<T> {
    bytes: usize,
    active: VecDeque<(usize, usize)>,
    // The oldest active pages pass through probation before eviction. Clearing
    // their OnceLocks makes the first reuse observable without taxing hot hits.
    probation: VecDeque<(usize, usize)>,
    probation_bytes: usize,
    parked: FxHashMap<usize, Box<[T]>>,
}

/// The sequence over its image, and its decode cache, which every handle `share` gives reads.
pub(crate) struct Pages<T> {
    cache: Arc<Cache<T>>,
}

struct Cache<T> {
    residents: Mutex<Residents<T>>,
    image: Arc<Image>,
    len: usize,
    num_pages: usize,
    cache: Box<[OnceLock<Box<[OnceLock<Box<[T]>>]>>]>,
}
impl<T> Pages<T> {
    /// The `len` records of `image` that `T::decode` reads.
    pub(crate) fn new(image: Arc<Image>, len: usize) -> Self
    where
        T: PageRecord,
    {
        Self { cache: Arc::new(Cache::new(image, len)) }
    }
    #[inline]
    pub(crate) fn get(&self, i: usize) -> &T
    where
        T: PageRecord,
    {
        self.cache.get(i)
    }
    /// Decode record `i` directly from the image without populating the page cache.
    #[inline(always)]
    pub(crate) fn decode_uncached(&self, i: usize) -> T
    where
        T: PageRecord,
    {
        self.cache.decode_uncached(i)
    }
    /// The immutable flat image backing this packed sequence.
    pub(crate) fn image(&self) -> &Arc<Image> {
        &self.cache.image
    }
    pub(crate) fn bytes(&self) -> usize {
        self.cache.bytes()
    }
    /// The same sequence reading through the same decode cache.
    pub(crate) fn share(&self) -> Self {
        Self { cache: Arc::clone(&self.cache) }
    }
    /// The same sequence over a decode cache of its own, empty.
    pub(crate) fn renewed(&self) -> Self {
        let c = &self.cache;
        Self { cache: Arc::new(Cache::new_empty(Arc::clone(&c.image), c.len, c.num_pages)) }
    }
    /// Whether another handle reads through this decode cache.
    pub(crate) fn is_shared(&self) -> bool {
        Arc::strong_count(&self.cache) > 1
    }
    /// Evict decoded pages down to `limit` bytes, when no other handle shares the cache: a shared cache keeps
    /// what its readers may hold references into, and is replaced rather than trimmed.
    pub(crate) fn trim(&mut self, limit: usize) {
        if let Some(cache) = Arc::get_mut(&mut self.cache) {
            cache.trim(limit);
        }
    }
}

impl<T> Cache<T> {
    fn new(image: Arc<Image>, len: usize) -> Self
    where
        T: PageRecord,
    {
        let num_pages = len.div_ceil(T::PAGE);
        Self::new_empty(image, len, num_pages)
    }
    fn new_empty(image: Arc<Image>, len: usize, num_pages: usize) -> Self {
        let num_super = num_pages.div_ceil(SUPER_PAGES);
        Self {
            image,
            len,
            num_pages,
            residents: Mutex::new(Residents {
                bytes: 0,
                active: VecDeque::new(),
                probation: VecDeque::new(),
                probation_bytes: 0,
                parked: FxHashMap::default(),
            }),
            cache: (0..num_super).map(|_| OnceLock::new()).collect(),
        }
    }
    #[inline]
    fn get(&self, i: usize) -> &T
    where
        T: PageRecord,
    {
        let page = i / T::PAGE;
        let super_idx = page / SUPER_PAGES;
        let sub_idx = page % SUPER_PAGES;
        let sub = self.cache[super_idx].get_or_init(|| {
            let base = super_idx * SUPER_PAGES;
            let count = (self.num_pages - base).min(SUPER_PAGES);
            (0..count).map(|_| OnceLock::new()).collect()
        });
        let values = sub[sub_idx].get_or_init(|| self.decode_page(page));
        &values[i % T::PAGE]
    }
    #[inline(always)]
    fn decode_uncached(&self, i: usize) -> T
    where
        T: PageRecord,
    {
        T::decode(&self.image, i)
    }
    fn decode_page(&self, page: usize) -> Box<[T]>
    where
        T: PageRecord,
    {
        // A probationary hit restores the same allocation. Its queue entry
        // stays in place until the next eviction sweep recognizes the reuse.
        let mut residents = self.residents.lock().unwrap();
        let parked = residents.parked.remove(&page);
        unlock(residents);
        if let Some(values) = parked {
            return values;
        }
        let start = page * T::PAGE;
        let end = (start + T::PAGE).min(self.len);
        let mut values = Vec::with_capacity(end - start);
        for i in start..end {
            values.push(T::decode(&self.image, i));
        }
        let values = values.into_boxed_slice();
        let bytes = T::decoded_bytes(&values);
        let mut residents = self.residents.lock().unwrap();
        residents.bytes += bytes;
        residents.active.push_back((page, bytes));
        unlock(residents);
        values
    }
    fn bytes(&self) -> usize {
        let residents = self.residents.lock().unwrap();
        let bytes = residents.bytes;
        unlock(residents);
        bytes
    }

    fn trim(&mut self, limit: usize) {
        let Self { residents, cache, .. } = self;
        let mut residents = residents.lock().unwrap();
        trim_residents(&mut residents, cache, limit);
        unlock(residents);
    }

}

/// Ends a critical section, releasing `guard` explicitly rather than by its falling out of scope, so that the release
/// shows in extracted code.
pub(crate) fn unlock<T>(guard: MutexGuard<'_, T>) {
    drop(guard)
}

/// Evicts decoded pages until `residents` holds at most `limit` bytes, then
/// moves the oldest active pages to probation until probation holds a quarter of
/// the remaining bytes.
fn trim_residents<T>(
    residents: &mut Residents<T>,
    cache: &mut [OnceLock<Box<[OnceLock<Box<[T]>>]>>],
    limit: usize,
) {
    while residents.bytes > limit {
        if let Some((page, bytes)) = residents.probation.pop_front() {
            residents.probation_bytes -= bytes;
            if residents.parked.remove(&page).is_none() {
                residents.active.push_back((page, bytes));
                continue;
            }
            residents.bytes -= bytes;
        } else {
            let (page, bytes) = residents.active.pop_front().unwrap();
            take_slot(cache, page);
            residents.bytes -= bytes;
        }
    }
    // Keep one quarter of the budget available for observing reuse between
    // sweeps. Only exclusive access can move an initialized slot to probation.
    let target = residents.bytes / 4;
    while residents.probation_bytes < target {
        let (page, bytes) = residents.active.pop_front().unwrap();
        let values = take_slot(cache, page).unwrap();
        residents.parked.insert(page, values);
        residents.probation.push_back((page, bytes));
        residents.probation_bytes += bytes;
    }
}

fn take_slot<T>(
    cache: &mut [OnceLock<Box<[OnceLock<Box<[T]>>]>>],
    page: usize,
) -> Option<Box<[T]>> {
    match cache[page / SUPER_PAGES].get_mut() {
        Some(sub) => sub[page % SUPER_PAGES].take(),
        None => None,
    }
}

#[cfg(test)]
include!("../../tests/unit/storage/page_cache.rs");
