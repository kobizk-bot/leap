//! Shared storage contract for trusted flat bases and private mutable overlays.
//!
//! A base denotes a fixed sequence. `get` returns its exact indexed value,
//! with a stable reference for the base's lifetime. Decoding a page does not
//! change that sequence. An arena appends above its base; forks share the base
//! and have independent suffixes. Rewinding cannot remove trusted base values.
//! Maps compare complete keys after probing and overlays shadow base entries,
//! including deletions. Hashes affect lookup speed, never key equality.
//!
//! `page_cache::Pages<T>` denotes a fixed sequence and `get(i)` returns its ith
//! value, record `i` as `T::decode` (`PageRecord`) decodes it.
use rustc_hash::{FxHashMap, FxHashSet};
use std::{
    borrow::Borrow,
    hash::Hash,
    ops::Index,
    sync::Arc,
};
#[path = "storage/packed.rs"]
pub(crate) mod packed;
#[path = "storage/page_cache.rs"]
pub(crate) mod page_cache;
#[path = "storage/producer.rs"]
mod producer;
pub(crate) use producer::EntryRef;

/// How a page cache reads records of type `Self` from an image.
pub(crate) trait PageRecord: Sized {
    /// Records decoded per cache page for this record type.
    const PAGE: usize;
    /// Record `i` of `image`.
    fn decode(image: &crate::flat::Image, i: usize) -> Self;
    /// The bytes a decoded page of records charges against the cache budget.
    fn decoded_bytes(page: &[Self]) -> usize;
}

macro_rules! imageless_records {
    ($($t:ty),* $(,)?) => {$(
        impl PageRecord for $t {
            const PAGE: usize = 64;
            fn decode(_: &crate::flat::Image, _: usize) -> Self {
                unreachable!("imageless base has no packed pages")
            }
            fn decoded_bytes(_: &[Self]) -> usize {
                unreachable!("imageless base has no packed pages")
            }
        }
    )*};
}
imageless_records!(
    (u32, u32),
    Vec<u32>,
    Vec<u64>,
    (u32, Arc<str>),
    Option<Arc<str>>,
    (u32, Vec<u32>),
);

pub(crate) struct Base<T> {
    values: Vec<T>,
    len: usize,
    flat: Option<Flat<T>>,
}
/// A base over an image's records (`pages`, the first `prefix_len`), then sealed chunks shared with the bases a
/// freeze gave out, then a private tail from `sealed_len`.
struct Flat<T> {
    prefix_len: usize,
    chunks: Vec<Chunk<T>>,
    sealed_len: usize,
    tail: Vec<T>,
    pages: Option<page_cache::Pages<T>>,
}
/// Values `start..start + values.len()` of a base, sealed: no base writes them again.
struct Chunk<T> {
    start: usize,
    values: Arc<Vec<T>>,
}
impl<T> Default for Base<T> {
    fn default() -> Self {
        Self::new()
    }
}
impl<T> Base<T> {
    pub(crate) fn new() -> Self {
        Self {
            values: Vec::new(),
            len: 0,
            flat: None,
        }
    }
    pub(crate) fn from_packed(len: usize, pages: page_cache::Pages<T>) -> Self
    where
        T: PageRecord,
    {
        Self {
            values: Vec::new(),
            len,
            flat: Some(Flat {
                prefix_len: len,
                chunks: Vec::new(),
                sealed_len: len,
                tail: Vec::new(),
                pages: Some(pages),
            }),
        }
    }
    /// Seal the values written so far: they become a chunk shared with the bases `share` gives, and later writes go
    /// to a new private tail. The sequence does not change.
    pub(crate) fn seal(&mut self) {
        let flat = self.flat.get_or_insert_with(|| Flat {
            prefix_len: 0,
            chunks: Vec::new(),
            sealed_len: 0,
            tail: Vec::new(),
            pages: None,
        });
        // An imageless base's values come first: they are the sequence's prefix.
        if !self.values.is_empty() {
            let values = std::mem::take(&mut self.values);
            let start = flat.sealed_len;
            flat.sealed_len += values.len();
            flat.chunks.push(Chunk { start, values: Arc::new(values) });
        }
        if !flat.tail.is_empty() {
            let tail = std::mem::take(&mut flat.tail);
            let start = flat.sealed_len;
            flat.sealed_len += tail.len();
            flat.chunks.push(Chunk { start, values: Arc::new(tail) });
        }
    }
    /// A base denoting the same sequence, sharing this one's image decode cache and sealed chunks, with a private
    /// tail of its own. All of this base must be sealed.
    pub(crate) fn share(&self) -> Self {
        assert!(self.values.is_empty(), "share an unsealed base");
        let Some(flat) = &self.flat else { return Self::new() };
        assert!(flat.tail.is_empty(), "share an unsealed base");
        Self {
            values: Vec::new(),
            len: self.len,
            flat: Some(Flat {
                prefix_len: flat.prefix_len,
                chunks: flat.chunks.iter().map(|c| Chunk { start: c.start, values: Arc::clone(&c.values) }).collect(),
                sealed_len: flat.sealed_len,
                tail: Vec::new(),
                pages: flat.pages.as_ref().map(page_cache::Pages::share),
            }),
        }
    }
    /// The bytes decoded in this base's image cache when another base reads through it too, else 0.
    pub(crate) fn shared_page_bytes(&self) -> usize {
        match &self.flat {
            Some(Flat { pages: Some(pages), .. }) if pages.is_shared() => pages.bytes(),
            _ => 0,
        }
    }
    /// Read the image through an empty decode cache of this base's own: the old one stays with the bases reading it.
    pub(crate) fn renew_pages(&mut self) {
        if let Some(Flat { pages: Some(pages), .. }) = &mut self.flat {
            *pages = pages.renewed();
        }
    }
    #[inline(always)]
    pub(crate) fn len(&self) -> usize {
        self.len
    }
    /// Direct slice for ordinary frozen terms; packed bases use indexed access.
    #[inline]
    pub(crate) fn contiguous(&self) -> &[T] {
        &self.values
    }
    #[inline(always)]
    pub(crate) fn get(&self, i: usize) -> Option<&T>
    where
        T: PageRecord,
    {
        if let Some(value) = self.values.get(i) { return Some(value); }
        if self.flat.is_none() { return None; }
        self.get_packed(i)
    }
    /// Lookup in the frozen sequence followed by an arena's private suffix.
    /// Subtracting with wrap lets out-of-range packed-prefix indices miss the
    /// suffix bounds check before the packed lookup; a well-formed arena cannot
    /// span that wrap.
    #[inline(always)]
    pub(crate) fn get_with_tail<'a>(&'a self, i: usize, tail: &'a [T]) -> Option<&'a T>
    where
        T: PageRecord,
    {
        if let Some(value) = self.values.get(i) { return Some(value); }
        if let Some(value) = tail.get(i.wrapping_sub(self.len)) { return Some(value); }
        self.get_packed(i)
    }
    /// A read past the in-memory values: on a base loaded from an image, the path of most reads.
    #[inline]
    fn get_packed(&self, i: usize) -> Option<&T>
    where
        T: PageRecord,
    {
        let flat = self.flat.as_ref()?;
        if i >= flat.sealed_len { return flat.tail.get(i - flat.sealed_len); }
        if i < flat.prefix_len { return Some(flat.pages.as_ref()?.get(i)); }
        // The last chunk starting at or before `i` holds it: chunks are contiguous from `prefix_len`.
        let at = flat.chunks.partition_point(|c| c.start <= i).checked_sub(1)?;
        let chunk = &flat.chunks[at];
        chunk.values.get(i - chunk.start)
    }
    pub(crate) fn capacity(&self) -> usize {
        match &self.flat {
            Some(flat) => flat.sealed_len + flat.tail.capacity(),
            None => self.values.capacity(),
        }
    }
    #[inline]
    pub(crate) fn is_empty(&self) -> bool { self.len == 0 }
    pub(crate) fn reserve(&mut self, n: usize) {
        match &mut self.flat {
            Some(flat) => flat.tail.reserve(n),
            None => self.values.reserve(n),
        }
    }
    pub(crate) fn append(&mut self, tail: &mut Vec<T>) {
        self.len += tail.len();
        let values = match &mut self.flat {
            Some(flat) => &mut flat.tail,
            None => &mut self.values,
        };
        // Keep the larger allocation in the frozen base for subsequent batches.
        if values.is_empty() && tail.capacity() >= values.capacity() { std::mem::swap(values, tail); }
        else { values.append(tail); }
    }
    pub(crate) fn push(&mut self, value: T) {
        let len = self.len.checked_add(1).expect("base length overflow");
        match &mut self.flat {
            Some(flat) => flat.tail.push(value),
            None => self.values.push(value),
        }
        self.len = len;
    }
    /// Take the last value back, which must not be sealed.
    pub(crate) fn pop(&mut self) -> Option<T> {
        let value = match &mut self.flat {
            Some(flat) => {
                if self.len > 0 && self.len == flat.sealed_len { panic!("pop a sealed value"); }
                flat.tail.pop()
            }
            None => self.values.pop(),
        };
        if value.is_some() { self.len -= 1; }
        value
    }
    pub(crate) fn can_rewind(&self, n: usize) -> bool {
        match &self.flat {
            None => true,
            Some(flat) => n >= flat.sealed_len,
        }
    }
    pub(crate) fn truncate(&mut self, n: usize) {
        match &mut self.flat {
            Some(flat) => flat.tail.truncate(n.checked_sub(flat.sealed_len).expect("rewind below base")),
            None => self.values.truncate(n),
        }
        self.len = self.len.min(n);
    }
    pub(crate) fn split_off(&mut self, n: usize) -> Vec<T> {
        let result = match &mut self.flat {
            Some(flat) => flat.tail.split_off(n.checked_sub(flat.sealed_len).expect("rewind below base")),
            None => self.values.split_off(n),
        };
        self.len = n;
        result
    }
}
impl<T: PageRecord> Index<usize> for Base<T> {
    type Output = T;
    #[inline(always)]
    fn index(&self, i: usize) -> &T {
        self.get(i).expect("base index out of bounds")
    }
}

/// Stable, kernel-owned `leap-splitmix32-v1` hashing. Equal borrowed and owned
/// keys have equal hashes. The on-disk algorithm is independent of crate Hash.
pub(crate) trait StableHash {
    fn stable_hash(&self) -> u32;
    fn dense_id(&self) -> Option<usize> {
        None
    }
}
pub(crate) fn mix(mut h: u64, word: u64) -> u64 {
    h ^= word;
    h = h.wrapping_mul(0x9e3779b97f4a7c15);
    h ^= h >> 31;
    h = h.wrapping_mul(0xbf58476d1ce4e5b9);
    h ^= h >> 29;
    h.wrapping_mul(0x94d049bb133111eb)
}
pub(crate) fn words_hash(words: &[u32]) -> u32 {
    let mut h = 0u64;
    for &word in words {
        h = mix(h, word as u64);
    }
    (h >> 32) as u32
}
impl StableHash for u64 {
    fn stable_hash(&self) -> u32 {
        (mix(0, *self) >> 32) as u32
    }
}
impl StableHash for u32 {
    fn stable_hash(&self) -> u32 {
        (*self as u64).stable_hash()
    }
    fn dense_id(&self) -> Option<usize> {
        Some(*self as usize)
    }
}
impl StableHash for str {
    fn stable_hash(&self) -> u32 {
        let mut h = 0;
        for &b in self.as_bytes() {
            h = mix(h, b as u64);
        }
        (h >> 32) as u32
    }
}
impl StableHash for Arc<str> {
    fn stable_hash(&self) -> u32 {
        (**self).stable_hash()
    }
}
pub(crate) fn slot(hash: u32, len: usize) -> usize {
    ((hash as u64).wrapping_mul(0x9e3779b97f4a7c15) >> 32) as usize & (len - 1)
}
pub(crate) fn table(hashes: &[u32]) -> Vec<u64> {
    let cap = hashes
        .len()
        .checked_mul(2)
        .and_then(usize::checked_next_power_of_two)
        .expect("table too large")
        .max(16);
    let mut slots = vec![0; cap];
    for (i, &hash) in hashes.iter().enumerate() {
        let id = u32::try_from(i)
            .expect("table exhausted")
            .checked_add(1)
            .expect("table exhausted");
        let mut s = slot(hash, cap);
        while slots[s] != 0 {
            s = (s + 1) & (cap - 1);
        }
        slots[s] = (hash as u64) << 32 | id as u64;
    }
    slots
}

#[derive(Clone)]
enum Lookup {
    MappedHash(packed::HashSlots),
    MappedDense(packed::DenseIndex),
}
pub(crate) struct FlatMap<K, V> {
    entries: Base<(K, V)>,
    lookup: Lookup,
}
pub(crate) struct Map<K, V> {
    flat: Option<Arc<FlatMap<K, V>>>,
    local: FxHashMap<K, V>,
    removed: FxHashSet<K>,
    len: usize,
    undo: Option<MapUndo<K, V>>,
}
#[derive(Clone)]
struct MapUndo<K, V> {
    len: usize,
    entries: Vec<(K, Option<V>, bool)>,
    checkpoints: Vec<(usize, usize)>,
}
impl<K, V> Default for Map<K, V> {
    fn default() -> Self {
        Self {
            flat: None,
            local: FxHashMap::default(),
            removed: FxHashSet::default(),
            len: 0,
            undo: None,
        }
    }
}
impl<K: Clone, V: Clone> Clone for Map<K, V> {
    fn clone(&self) -> Self {
        Self {
            flat: self.flat.clone(),
            local: self.local.clone(),
            removed: self.removed.clone(),
            len: self.len,
            undo: self.undo.clone(),
        }
    }
}
/// A packed page can be evicted only through exclusive access to its backing
/// store. A frozen view or a cloned map can still hold references into it.
pub(crate) trait PageCache {
    type Record;
    fn pages(&self) -> Option<&page_cache::Pages<Self::Record>>;
    fn pages_mut(&mut self) -> Option<&mut page_cache::Pages<Self::Record>>;
}

impl<T> PageCache for Base<T> {
    type Record = T;
    fn pages(&self) -> Option<&page_cache::Pages<T>> {
        self.flat.as_ref()?.pages.as_ref()
    }
    fn pages_mut(&mut self) -> Option<&mut page_cache::Pages<T>> {
        match &mut self.flat {
            Some(flat) => flat.pages.as_mut(),
            None => None,
        }
    }
}

impl<K, V> PageCache for Map<K, V> {
    type Record = (K, V);
    fn pages(&self) -> Option<&page_cache::Pages<(K, V)>> {
        self.flat.as_ref()?.entries.pages()
    }
    fn pages_mut(&mut self) -> Option<&mut page_cache::Pages<(K, V)>> {
        let Some(flat) = &mut self.flat else { return None };
        match Arc::get_mut(flat) {
            Some(flat) => flat.entries.pages_mut(),
            None => None,
        }
    }
}

impl<C: PageCache> PageCache for Arc<C> {
    type Record = C::Record;
    fn pages(&self) -> Option<&page_cache::Pages<Self::Record>> {
        (**self).pages()
    }
    fn pages_mut(&mut self) -> Option<&mut page_cache::Pages<Self::Record>> {
        match Arc::get_mut(self) {
            Some(cache) => cache.pages_mut(),
            None => None,
        }
    }
}

/// Name interning holds one ordinary hash-table probe while building its value.
pub(crate) enum Entry<'a, K, V> {
    Occupied(V),
    Vacant(VacantEntry<'a, K, V>),
}
pub(crate) enum VacantEntry<'a, K, V> {
    Local(std::collections::hash_map::VacantEntry<'a, K, V>),
    Overlay(&'a mut Map<K, V>, K),
}
impl<K: Hash + Eq + StableHash + Clone, V> VacantEntry<'_, K, V> {
    pub(crate) fn with_key(self) -> (K, Self) {
        match self {
            Self::Local(entry) => {
                let key = entry.key().clone();
                (key, Self::Local(entry))
            }
            Self::Overlay(map, key) => (key.clone(), Self::Overlay(map, key)),
        }
    }
    pub(crate) fn insert(self, value: V)
    where
        (K, V): PageRecord,
    {
        match self {
            Self::Local(entry) => { entry.insert(value); }
            Self::Overlay(map, key) => map.insert(key, value),
        }
    }
}
impl<K: Hash + Eq + StableHash + Clone, V: Clone> Map<K, V>
where
    (K, V): PageRecord,
{
    #[inline]
    pub(crate) fn entry(&mut self, key: K) -> Entry<'_, K, V> {
        if self.flat.is_none() && self.undo.is_none() {
            self.local_entry(key)
        } else {
            self.overlay_entry(key)
        }
    }
    #[inline]
    fn local_entry(&mut self, key: K) -> Entry<'_, K, V> {
        match self.local.entry(key) {
            std::collections::hash_map::Entry::Occupied(entry) => Entry::Occupied(entry.get().clone()),
            std::collections::hash_map::Entry::Vacant(entry) => Entry::Vacant(VacantEntry::Local(entry)),
        }
    }
    #[inline]
    fn overlay_entry(&mut self, key: K) -> Entry<'_, K, V> {
        match self.get(&key) {
            Some(value) => Entry::Occupied(value.clone()),
            None => Entry::Vacant(VacantEntry::Overlay(self, key)),
        }
    }

}
impl<K: Hash + Eq + StableHash, V> Map<K, V> {
    /// The bytes decoded in this map's image cache when another map reads through it too, else 0.
    pub(crate) fn shared_page_bytes(&self) -> usize {
        match &self.flat {
            // Maps cloned from one share its flat part, and its cache with it.
            Some(flat) if Arc::strong_count(flat) > 1 => flat.entries.pages().map_or(0, |pages| pages.bytes()),
            Some(flat) => flat.entries.shared_page_bytes(),
            None => 0,
        }
    }
    /// Read this map's image entries through an empty decode cache of its own: the old one stays with the maps
    /// reading it.
    pub(crate) fn renew_pages(&mut self) {
        let renewed = match &self.flat {
            Some(flat) if flat.entries.pages().is_some() => {
                let mut entries = flat.entries.share();
                entries.renew_pages();
                Arc::new(FlatMap { entries, lookup: flat.lookup.clone() })
            }
            _ => return,
        };
        self.flat = Some(renewed);
    }
    pub(crate) fn from_mapped_hash(entries: Base<(K, V)>, slots: packed::HashSlots) -> Self {
        Self::from_lookup(entries, Lookup::MappedHash(slots))
    }
    pub(crate) fn from_mapped_dense(entries: Base<(K, V)>, index: packed::DenseIndex) -> Self {
        Self::from_lookup(entries, Lookup::MappedDense(index))
    }
    fn from_lookup(entries: Base<(K, V)>, lookup: Lookup) -> Self {
        let len = entries.len();
        Self {
            flat: Some(Arc::new(FlatMap { entries, lookup })),
            local: FxHashMap::default(),
            removed: FxHashSet::default(),
            len,
            undo: None,
        }
    }
    pub(crate) fn len(&self) -> usize {
        if self.flat.is_none() { self.local.len() } else { self.len }
    }
    pub(crate) fn reserve(&mut self, additional: usize) {
        self.local.reserve(additional);
    }
    pub(crate) fn is_local_only(&self) -> bool {
        self.flat.is_none()
    }
    /// The entries of a map without a flat base ([`Map::is_local_only`]).
    pub(crate) fn local_entries(&self) -> std::collections::hash_map::Iter<'_, K, V> {
        assert!(self.flat.is_none(), "the local entries of a map with a flat base are not all of it");
        self.local.iter()
    }
    pub(crate) fn capacity(&self) -> usize {
        self.local.capacity()
            + self.flat.as_ref().map_or(0, |f| match &f.lookup {
                Lookup::MappedHash(s) => s.as_slice().len(),
                Lookup::MappedDense(s) => s.as_slice().len(),
            })
    }
    #[inline(always)]
    pub(crate) fn get<Q: Hash + Eq + StableHash + ?Sized>(&self, key: &Q) -> Option<&V>
    where
        K: Borrow<Q>,
        (K, V): PageRecord,
    {
        if let Some(value) = self.local.get(key) {
            return Some(value);
        }
        if self.flat.is_none() || self.removed.contains(key) {
            return None;
        }
        self.get_base(key)
    }
    #[cold]
    fn get_base<Q: Hash + Eq + StableHash + ?Sized>(&self, key: &Q) -> Option<&V>
    where
        K: Borrow<Q>,
        (K, V): PageRecord,
    {
        let flat = self.flat.as_ref()?;
        let slots = match &flat.lookup {
            Lookup::MappedHash(slots) => slots.as_slice(),
            Lookup::MappedDense(index) => {
                let id = *index.as_slice().get(key.dense_id()?)?;
                if id == 0 {
                    return None;
                }
                let (k, v) = &flat.entries[id as usize - 1];
                return if k.borrow() == key { Some(v) } else { None };
            }
        };
        let hash = key.stable_hash();
        let mut s = slot(hash, slots.len());
        // A malformed trusted file cannot make probing loop forever.
        let mut remaining = slots.len();
        while remaining > 0 {
            let entry = slots[s];
            if entry == 0 {
                return None;
            }
            if (entry >> 32) as u32 == hash {
                let id = (entry as u32).checked_sub(1).expect("invalid flat slot");
                let (k, v) = &flat.entries[id as usize];
                if k.borrow() == key {
                    return Some(v);
                }
            }
            s = (s + 1) & (slots.len() - 1);
            remaining -= 1;
        }
        None
    }
    pub(crate) fn contains_key<Q: Hash + Eq + StableHash + ?Sized>(&self, key: &Q) -> bool
    where
        K: Borrow<Q>,
        (K, V): PageRecord,
    {
        self.get(key).is_some()
    }
    #[inline]
    pub(crate) fn insert(&mut self, key: K, value: V)
    where
        K: Clone,
        (K, V): PageRecord,
    {
        if self.flat.is_none() && self.undo.is_none() {
            self.local.insert(key, value);
            return;
        }
        if self.flat.is_some() && !self.contains_key(&key) {
            self.len += 1;
        }
        let undo_key = self.undo.as_ref().map(|_| key.clone());
        let removed = self.removed.remove(&key);
        let old = self.local.insert(key, value);
        if let Some(key) = undo_key {
            self.undo.as_mut().unwrap().entries.push((key, old, removed));
        }
    }
    /// Insert `(key, value)` if `key` is absent, returning `true` when inserted.
    /// In the unshared local non-transactional fast path this does a single hash probe.
    #[inline]
    pub(crate) fn insert_if_absent(&mut self, key: K, value: V) -> bool
    where
        K: Clone,
        (K, V): PageRecord,
    {
        if self.flat.is_none() && self.undo.is_none() {
            return match self.local.entry(key) {
                std::collections::hash_map::Entry::Occupied(_) => false,
                std::collections::hash_map::Entry::Vacant(e) => {
                    e.insert(value);
                    true
                }
            };
        }
        if self.contains_key(&key) {
            return false;
        }
        self.insert(key, value);
        true
    }
    pub(crate) fn remove(&mut self, key: &K) -> bool
    where
        K: Clone,
        (K, V): PageRecord,
    {
        if self.flat.is_none() && self.undo.is_none() {
            return self.local.remove(key).is_some();
        }
        if !self.contains_key(key) {
            return false;
        }
        let removed = self.removed.contains(key);
        if self.get_base(key).is_some() {
            self.removed.insert(key.clone());
        }
        let old = self.local.remove(key);
        if self.flat.is_some() { self.len -= 1; }
        if let Some(undo) = &mut self.undo {
            undo.entries.push((key.clone(), old, removed));
        }
        true
    }
    pub(crate) fn begin(&mut self) {
        if let Some(undo) = &mut self.undo {
            undo.checkpoints.push((self.len, undo.entries.len()));
        } else {
            self.undo = Some(MapUndo { len: self.len, entries: Vec::new(), checkpoints: Vec::new() });
        }
    }
    pub(crate) fn commit(&mut self) {
        let undo = self.undo.as_mut().expect("missing map checkpoint");
        if undo.checkpoints.pop().is_none() {
            self.undo = None;
        }
    }
    pub(crate) fn rollback(&mut self) where K: Clone {
        let undo = self.undo.as_mut().expect("missing map checkpoint");
        let checkpoint = undo.checkpoints.pop();
        let (len, start) = checkpoint.unwrap_or((undo.len, 0));
        while undo.entries.len() > start {
            let (key, old, removed) = undo.entries.pop().unwrap();
            if removed { self.removed.insert(key.clone()); }
            else { self.removed.remove(&key); }
            match old {
                Some(value) => { self.local.insert(key, value); }
                None => { self.local.remove(&key); }
            }
        }
        self.len = len;
        if checkpoint.is_none() {
            self.undo = None;
        }
    }

}
impl<K: Hash + Eq + StableHash, Q: Hash + Eq + StableHash + ?Sized, V> Index<&Q> for Map<K, V>
where
    K: Borrow<Q>,
    (K, V): PageRecord,
{
    type Output = V;
    fn index(&self, key: &Q) -> &V {
        self.get(key).expect("missing map key")
    }
}
impl<K: Hash + Eq + StableHash + Clone, V> FromIterator<(K, V)> for Map<K, V>
where
    (K, V): PageRecord,
{
    fn from_iter<I: IntoIterator<Item = (K, V)>>(entries: I) -> Self {
        let mut map = Self::default();
        for (key, value) in entries {
            map.insert(key, value);
        }
        map
    }
}

#[cfg(test)]
include!("../tests/unit/storage.rs");
