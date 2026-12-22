//! Reserved memory mappings, copy-on-write snapshot arrays, two-segment slabs, immutable file mappings, and huge-page
//! collapsing.
use std::cell::Cell;
use std::fs::File;
use std::io;
use std::os::fd::AsRawFd;
use std::os::unix::fs::FileExt;
use std::path::Path;
use std::sync::{Arc, Once};

/// The default capacity of a [`MapVec`].
pub const MAPVEC_CAP: usize = 1 << 30;

struct MapAllocation<T: Copy> {
    ptr: *mut T,
    bytes: usize,
    file: Option<memmap2::Mmap>,
}

// SAFETY: owning a reservation confers no access. An array or slab writes its own cells,
// and a published prefix or read-only file mapping only borrows immutable initialized cells.
unsafe impl<T: Copy + Send> Send for MapAllocation<T> {}
unsafe impl<T: Copy + Sync> Sync for MapAllocation<T> {}

impl<T: Copy> Drop for MapAllocation<T> {
    fn drop(&mut self) {
        if self.bytes > 0 {
            // SAFETY: `self.ptr` was allocated by `libc::mmap` with length `self.bytes` and is uniquely owned here.
            unsafe {
                libc::munmap(self.ptr.cast(), self.bytes);
            }
        }
    }
}

impl<T: Copy> MapAllocation<T> {
    fn reserve(cap: usize) -> Arc<Self> {
        let bytes = cap.checked_mul(size_of::<T>()).expect("mapped array size");
        // SAFETY: an anonymous private mapping, owned by the allocation; pages are committed when written.
        let p = unsafe {
            libc::mmap(
                std::ptr::null_mut(),
                bytes,
                libc::PROT_READ | libc::PROT_WRITE,
                libc::MAP_PRIVATE | libc::MAP_ANONYMOUS | libc::MAP_NORESERVE,
                -1,
                0,
            )
        };
        assert!(p != libc::MAP_FAILED, "reserving a mapped array");
        Arc::new(Self { ptr: p.cast(), bytes, file: None })
    }

    fn map_file(&self, file: &File, cap: usize) -> usize
    where
        T: bytemuck::Pod,
    {
        let bytes = file.metadata().expect("snapshot file").len() as usize;
        assert!(bytes % size_of::<T>() == 0 && bytes / size_of::<T>() <= cap, "bad mapped array length");
        if bytes > 0 {
            // SAFETY: replaces the start of the reservation by a private copy-on-write mapping of the file, which
            // is only ever replaced atomically, never modified in place.
            let p = unsafe {
                libc::mmap(
                    self.ptr as *mut libc::c_void,
                    bytes,
                    libc::PROT_READ | libc::PROT_WRITE,
                    libc::MAP_PRIVATE | libc::MAP_FIXED,
                    file.as_raw_fd(),
                    0,
                )
            };
            assert!(p == self.ptr as *mut libc::c_void, "mapping a snapshot array");
        }
        bytes / size_of::<T>()
    }

    #[inline(always)]
    fn slice(&self, start: usize, len: usize) -> &[T] {
        // SAFETY: callers only request initialized prefixes within `self`'s reservation or mapped file.
        unsafe { std::slice::from_raw_parts(self.ptr.add(start), len) }
    }

    /// Return whole pages in `[min_byte, end_byte)` of this private mapping to the OS; returns the OS page size.
    fn release_pages(&self, min_byte: usize, end_byte: usize) -> usize {
        // SAFETY: `sysconf` queries the OS page size; `madvise` operates on whole pages of this private mapping
        // strictly beyond the live prefix (`T: Copy`, no drop glue).
        unsafe {
            let page = libc::sysconf(libc::_SC_PAGESIZE);
            assert!(page > 0, "the OS page size");
            let page = page as usize;
            let begin = min_byte.div_ceil(page) * page;
            let end = end_byte.div_ceil(page) * page;
            if begin < end {
                let result = libc::madvise((self.ptr as *mut u8).add(begin).cast(), end - begin, libc::MADV_DONTNEED);
                assert_eq!(result, 0, "release unused term pages: {}", io::Error::last_os_error());
            }
            page
        }
    }
}

/// The host's page size, which `mmap`'s file offsets and `madvise`'s addresses are multiples of. x86-64 has 4 KiB pages;
/// an AArch64 kernel is built with 4, 16 or 64 KiB ones and says which in the auxiliary vector (`AT_PAGESZ`).
#[inline]
pub fn page_size() -> usize {
    if cfg!(target_arch = "x86_64") { return 4096; }
    static PAGE: std::sync::OnceLock<usize> = std::sync::OnceLock::new();
    *PAGE.get_or_init(|| {
        const AT_PAGESZ: usize = 6;
        let auxv = std::fs::read("/proc/self/auxv").expect("the auxiliary vector");
        let word = |b: &[u8]| usize::from_ne_bytes(b.try_into().expect("a word"));
        auxv.chunks_exact(2 * size_of::<usize>()).map(|pair| pair.split_at(size_of::<usize>()))
            .find(|(key, _)| word(key) == AT_PAGESZ).map(|(_, value)| word(value))
            .filter(|page| *page >= 4096 && page.is_power_of_two()).expect("the page size in the auxiliary vector")
    })
}

/// Map an immutable file read-only: callers only pass files written atomically by rename and never mutated in place.
pub fn map_immutable(file: &File) -> io::Result<memmap2::Mmap> {
    // SAFETY: leap's artifacts, snapshots, exports, and caches are replaced only by atomic rename, never written in place.
    unsafe { memmap2::Mmap::map(file) }
}

/// Map a byte range of an immutable file read-only from the host page it starts in, returning `(mmap, prefix)` where
/// `&mmap[prefix..prefix + len]` is the requested slice.
pub fn map_immutable_range(file: &File, offset: usize, len: usize) -> io::Result<(memmap2::Mmap, usize)> {
    let prefix = offset % page_size();
    let aligned = offset - prefix;
    // SAFETY: callers only pass immutable files replaced atomically by rename, never mutated in place.
    let mmap = unsafe { memmap2::MmapOptions::new().offset(aligned as u64).len(prefix + len).map(file)? };
    Ok((mmap, prefix))
}

/// Which pages of the file mapping `map` are in the page cache (`mincore`): the OS page size and one flag per page of
/// it. Nothing of the mapping is read, so the file may change meanwhile.
pub fn resident_pages(map: &memmap2::Mmap) -> io::Result<(usize, Vec<bool>)> {
    let mut flags = Vec::new();
    // SAFETY: `sysconf` queries the OS page size. `map` is a live mapping of `map.len()` bytes, checked to start on a
    // page boundary, and `flags` holds one byte for each page it spans, as `mincore` writes; it writes nothing else.
    let (page, rc) = unsafe {
        let page = libc::sysconf(libc::_SC_PAGESIZE);
        assert!(page > 0, "the OS page size");
        let page = page as usize;
        if !(map.as_ptr() as usize).is_multiple_of(page) {
            return Err(io::Error::new(io::ErrorKind::InvalidInput, "mapping not page-aligned"));
        }
        flags.resize(map.len().div_ceil(page), 0u8);
        (page, libc::mincore(map.as_ptr().cast_mut().cast(), map.len(), flags.as_mut_ptr()))
    };
    if rc != 0 {
        return Err(io::Error::last_os_error());
    }
    Ok((page, flags.into_iter().map(|f| f & 1 != 0).collect()))
}

/// Release clean pages of an immutable read-only file mapping back to the OS (`MADV_DONTNEED`),
/// dropping them from this process's page tables while keeping the pages in the kernel page cache.
pub fn release_mmap_pages(image: &memmap2::Mmap) -> io::Result<()> {
    // SAFETY: callers only pass read-only mappings of immutable files (written atomically by rename,
    // never mutated in place), so `MADV_DONTNEED` only unmaps clean file-backed PTEs and subsequent
    // reads fault the identical immutable bytes back from the page cache.
    unsafe { image.unchecked_advise(memmap2::UncheckedAdvice::DontNeed) }
}

/// A read-only published prefix of a [`MapVec`] or read-only file mapping.
#[derive(Clone)]
pub struct MapPrefix<T: Copy> {
    mapping: Arc<MapAllocation<T>>,
    len: usize,
}

impl<T: Copy> MapPrefix<T> {
    pub fn from_static(xs: &'static [T]) -> Self {
        let mapping = Arc::new(MapAllocation { ptr: xs.as_ptr().cast_mut(), bytes: 0, file: None });
        Self { mapping, len: xs.len() }
    }

    pub fn from_mmap(image: memmap2::Mmap, prefix: Option<usize>) -> Self
    where
        T: bytemuck::Pod,
    {
        let slice = bytemuck::cast_slice::<u8, T>(&image[..]);
        let len = prefix.unwrap_or(slice.len());
        assert!(len <= slice.len(), "snapshot slice prefix {len} exceeds {}", slice.len());
        let ptr = slice.as_ptr().cast_mut();
        let mapping = Arc::new(MapAllocation { ptr, bytes: 0, file: Some(image) });
        Self { mapping, len }
    }

    pub fn release_file_pages(&mut self) -> io::Result<()> {
        if let Some(mapping) = Arc::get_mut(&mut self.mapping)
            && let Some(image) = &mapping.file
        {
            release_mmap_pages(image)?;
        }
        Ok(())
    }

    #[inline(always)]
    pub fn as_slice(&self) -> &[T] {
        self.mapping.slice(0, self.len)
    }
}

/// A growable array of plain values in one reserved mapping, starting with a snapshot file's values mapped
/// copy-on-write: the file is not copied, and appending never moves the values.
pub struct MapVec<T: Copy, const CAP: usize = MAPVEC_CAP> {
    mapping: Arc<MapAllocation<T>>,
    ptr: *mut T,
    len: Cell<usize>,
    /// High-water mark of elements published via [`Self::publish_prefix`]: cells below this index stay immutable.
    published: Cell<usize>,
}

impl<T: Copy, const CAP: usize> MapVec<T, CAP> {
    /// The values of the file at `path`, then room for more.
    pub fn of_file(path: &Path) -> Self
    where
        T: bytemuck::Pod,
    {
        let file = File::open(path).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
        Self::from_file(&file)
    }

    /// Fallibly map `path`, returning `None` if the file cannot be opened or its byte length is invalid.
    pub fn try_of_file(path: &Path) -> Option<Self>
    where
        T: bytemuck::Pod,
    {
        let file = File::open(path).ok()?;
        let bytes = usize::try_from(file.metadata().ok()?.len()).ok()?;
        if size_of::<T>() == 0 || bytes % size_of::<T>() != 0 || bytes / size_of::<T>() > CAP {
            return None;
        }
        Some(Self::from_file(&file))
    }

    pub fn from_file(file: &File) -> Self
    where
        T: bytemuck::Pod,
    {
        let mapping = MapAllocation::reserve(CAP);
        let ptr = mapping.ptr;
        let len = mapping.map_file(file, CAP);
        Self { mapping, ptr, len: Cell::new(len), published: Cell::new(0) }
    }

    #[inline]
    pub fn len(&self) -> usize {
        self.len.get()
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.len.get() == 0
    }

    #[inline]
    pub fn push(&mut self, x: T) {
        self.push_shared(x);
    }

    #[inline(always)]
    fn write_at(&self, start: usize, xs: &[T]) {
        // SAFETY: every caller verifies `start..start + xs.len()` lies within `0..CAP` and does not alias live borrows.
        unsafe { std::ptr::copy_nonoverlapping(xs.as_ptr(), self.ptr.add(start), xs.len()) };
    }

    /// Append `x` through a shared reference. Sound because the backing mmap reservation never moves
    /// and appending only writes past the previous length without invalidating existing slices.
    #[inline]
    pub fn push_shared(&self, x: T) {
        self.extend_from_slice_shared(std::slice::from_ref(&x));
    }

    pub fn extend_from_slice(&mut self, xs: &[T]) {
        self.extend_from_slice_shared(xs);
    }

    pub fn extend_from_slice_shared(&self, xs: &[T]) {
        let len = self.len.get();
        let next = len.checked_add(xs.len()).expect("mapped array length overflow");
        assert!(next <= CAP, "mapped array exceeds its capacity of {CAP}");
        self.write_at(len, xs);
        self.len.set(next);
    }

    #[inline(always)]
    pub fn as_slice(&self) -> &[T] {
        // SAFETY: `0..self.len.get()` has been initialized and is never moved.
        unsafe { std::slice::from_raw_parts(self.ptr, self.len.get()) }
    }

    /// Keep a prefix initialized and immutable for the lifetime of the returned view.
    pub fn publish_prefix(&self, len: usize) -> MapPrefix<T> {
        assert!(len <= self.len.get());
        self.published.set(self.published.get().max(len));
        MapPrefix { mapping: self.mapping.clone(), len }
    }

    pub fn truncate(&mut self, len: usize) {
        assert!(len >= self.published.get() && len <= self.len.get(), "truncating past published prefix or length");
        self.len.set(len);
    }

    /// Replace the `i`-th value (a mapped file's page is copied on the first write).
    pub fn set(&mut self, i: usize, x: T) {
        assert!(i >= self.published.get() && i < self.len.get(), "setting published or past the end");
        self.write_at(i, std::slice::from_ref(&x));
    }
}

impl<T: Copy, const CAP: usize> Default for MapVec<T, CAP> {
    fn default() -> Self {
        let mapping = MapAllocation::reserve(CAP);
        let ptr = mapping.ptr;
        Self { mapping, ptr, len: Cell::new(0), published: Cell::new(0) }
    }
}

impl<T: Copy, const CAP: usize> std::ops::Index<usize> for MapVec<T, CAP> {
    type Output = T;
    #[inline]
    fn index(&self, i: usize) -> &T {
        &self.as_slice()[i]
    }
}

/// A two-segment reserved mapping: a local segment at `0..LOCAL_CAP` that can be truncated and
/// reclaimed, and an append-only persistent segment starting at `LOCAL_CAP`, so one index space
/// covers both.
pub struct Slab<T: Copy, const LOCAL_CAP: usize> {
    mapping: Arc<MapAllocation<T>>,
    ptr: *mut T,
    len: usize,
    plen: Cell<usize>,
    published: Cell<usize>,
    persistent_capacity: usize,
    /// Largest local prefix truncated since unused pages were returned to the OS.
    truncated: usize,
}

/// A read-only prefix of the entries persisted at the time it was taken.
#[derive(Clone)]
pub struct PersistedSlab<T: Copy, const LOCAL_CAP: usize> {
    mapping: Arc<MapAllocation<T>>,
    len: usize,
}

impl<T: Copy, const LOCAL_CAP: usize> PersistedSlab<T, LOCAL_CAP> {
    #[inline(always)]
    pub fn as_slice(&self) -> &[T] {
        self.mapping.slice(LOCAL_CAP, self.len)
    }
}

impl<T: Copy, const LOCAL_CAP: usize> Slab<T, LOCAL_CAP> {
    pub fn new(persistent_capacity: usize) -> Self {
        let cap = LOCAL_CAP.checked_add(persistent_capacity).expect("slab capacity overflow");
        let mapping = MapAllocation::reserve(cap);
        let ptr = mapping.ptr;
        Self { mapping, ptr, len: 0, plen: Cell::new(0), published: Cell::new(0), persistent_capacity, truncated: 0 }
    }

    /// Start a new independent pair of segments. A published prefix can
    /// outlive the writer, in which case its reservation stays with it.
    pub fn recycle(mut self, persistent_capacity: usize) -> Self {
        let cap = LOCAL_CAP.checked_add(persistent_capacity).expect("slab capacity overflow");
        if self.published.get() != 0 || Arc::get_mut(&mut self.mapping).is_none()
            || cap > self.mapping.bytes / size_of::<T>()
        {
            return Self::new(persistent_capacity);
        }
        self.truncate(0);
        let persisted = self.plen.replace(0);
        let size = size_of::<T>();
        if self.truncated * size > 1 << 20 {
            self.release_unused();
        }
        if persisted * size > 1 << 20 {
            self.mapping.release_pages(LOCAL_CAP * size + (1 << 20), (LOCAL_CAP + persisted) * size);
        }
        self.persistent_capacity = persistent_capacity;
        self
    }

    #[inline(always)]
    fn slice(&self, start: usize, len: usize) -> &[T] {
        // SAFETY: callers only index initialized elements in the local or persistent segment.
        unsafe { std::slice::from_raw_parts(self.ptr.add(start), len) }
    }

    #[inline(always)]
    fn write_one(&self, idx: usize, x: T) {
        // SAFETY: callers only write to an uninitialized slot strictly past live elements within capacity.
        unsafe { self.ptr.add(idx).write(x) };
    }

    #[inline(always)]
    pub fn at(&self, i: usize) -> &T {
        debug_assert!(i < self.len || (i >= LOCAL_CAP && i < LOCAL_CAP + self.plen.get()));
        &self.slice(i, 1)[0]
    }

    pub fn len(&self) -> usize {
        self.len
    }

    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    #[inline(always)]
    pub fn plen(&self) -> usize {
        self.plen.get()
    }

    #[inline(always)]
    pub fn persistent_capacity(&self) -> usize {
        self.persistent_capacity
    }

    #[inline(always)]
    pub fn push(&mut self, x: T) {
        assert!(self.len < LOCAL_CAP, "a declaration made more than {LOCAL_CAP} terms");
        self.write_one(self.len, x);
        self.len += 1;
    }

    /// Publish the part of the local segment kept across declarations.
    /// No later rewind can make these slots writable again.
    pub fn publish_prefix(&self, len: usize) -> MapPrefix<T> {
        assert!(len <= self.len);
        self.published.set(self.published.get().max(len));
        MapPrefix { mapping: self.mapping.clone(), len }
    }

    pub fn truncate(&mut self, n: usize) {
        assert!(n >= self.published.get(), "truncating a published slab prefix");
        self.truncated = self.truncated.max(self.len);
        self.len = self.len.min(n);
    }

    pub fn release_unused(&mut self) -> usize {
        let size = size_of::<T>();
        // Keep a small reusable prefix; persistent entries live beyond the local address range.
        let min_byte = (self.len * size).max(1 << 20);
        let end_byte = self.truncated * size;
        let page = self.mapping.release_pages(min_byte, end_byte);
        self.truncated = self.len;
        page
    }

    #[inline(always)]
    pub fn local(&self) -> &[T] {
        self.slice(0, self.len)
    }

    #[inline(always)]
    pub fn persisted(&self) -> &[T] {
        self.slice(LOCAL_CAP, self.plen.get())
    }

    pub fn persisted_prefix(&self) -> PersistedSlab<T, LOCAL_CAP> {
        PersistedSlab { mapping: self.mapping.clone(), len: self.plen.get() }
    }

    pub fn persist(&mut self, x: T) {
        self.persist_shared(x);
    }

    /// Append `x` to the persistent segment through `&self`. Sound because the slab is a fixed
    /// mmap reservation and writes occur strictly past `LOCAL_CAP + plen`.
    #[inline(always)]
    pub fn persist_shared(&self, x: T) {
        let plen = self.plen.get();
        debug_assert!(plen < self.persistent_capacity);
        self.write_one(LOCAL_CAP + plen, x);
        self.plen.set(plen + 1);
    }
}

/// An append-only UTF-8 string table backed by [`MapVec`] byte and end-offset arrays.
#[derive(Default)]
pub struct StrTable {
    bytes: MapVec<u8>,
    ends: MapVec<u32>,
}

/// A read-only published snapshot of a [`StrTable`].
#[derive(Clone)]
pub struct PublishedStrTable {
    bytes: MapPrefix<u8>,
    ends: MapPrefix<u32>,
}

fn try_validate_str_table(bytes: &[u8], ends: &[u32]) -> bool {
    let mut prev = 0usize;
    for &end in ends {
        let end = end as usize;
        if end < prev || end > bytes.len() {
            return false;
        }
        prev = end;
    }
    if prev != bytes.len() {
        return false;
    }
    let Ok(text) = std::str::from_utf8(bytes) else {
        return false;
    };
    for &end in ends {
        if !text.is_char_boundary(end as usize) {
            return false;
        }
    }
    true
}

fn validate_str_table(bytes: &[u8], ends: &[u32]) {
    let mut prev = 0usize;
    for &end in ends {
        let end = end as usize;
        assert!(end >= prev && end <= bytes.len(), "bad string table offsets: {prev}..{end} in {}", bytes.len());
        prev = end;
    }
    let used = &bytes[..prev];
    let text = std::str::from_utf8(used).expect("non-UTF-8 string table entry");
    for &end in ends {
        assert!(text.is_char_boundary(end as usize), "non-UTF-8 string table entry");
    }
}

#[inline(always)]
fn unchecked_entry<'a>(bytes: &'a [u8], ends: &[u32], id: u32) -> &'a str {
    let start = if id == 0 { 0 } else { ends[id as usize - 1] };
    let range = start as usize..ends[id as usize] as usize;
    // SAFETY: every entry in `StrTable` / `PublishedStrTable` is either pushed from `&str` or validated by
    // `validate_str_table` on load.
    unsafe { std::str::from_utf8_unchecked(&bytes[range]) }
}

impl StrTable {
    /// Load a string table from `bytes_path` and `ends_path`, validating UTF-8 and offset monotonicity once.
    pub fn of_files(bytes_path: &Path, ends_path: &Path) -> Self {
        let bytes = MapVec::of_file(bytes_path);
        let ends = MapVec::of_file(ends_path);
        validate_str_table(bytes.as_slice(), ends.as_slice());
        Self { bytes, ends }
    }

    /// Fallibly load and validate a string table, returning `None` on missing, misaligned, out-of-bounds, or non-UTF-8 data.
    pub fn try_of_files(bytes_path: &Path, ends_path: &Path) -> Option<Self> {
        let bytes = MapVec::try_of_file(bytes_path)?;
        let ends = MapVec::try_of_file(ends_path)?;
        if !try_validate_str_table(bytes.as_slice(), ends.as_slice()) {
            return None;
        }
        Some(Self { bytes, ends })
    }

    #[inline]
    pub fn len(&self) -> usize {
        self.ends.len()
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.ends.is_empty()
    }

    #[inline(always)]
    pub fn get(&self, id: u32) -> &str {
        unchecked_entry(self.bytes.as_slice(), self.ends.as_slice(), id)
    }

    /// Append `s` and return its new id.
    #[inline]
    pub fn push(&self, s: &str) -> u32 {
        let id = self.ends.len() as u32;
        self.bytes.extend_from_slice_shared(s.as_bytes());
        let end = u32::try_from(self.bytes.len()).expect("string table byte length fits in u32");
        self.ends.push_shared(end);
        id
    }

    pub fn bytes(&self) -> &[u8] {
        self.bytes.as_slice()
    }

    pub fn ends(&self) -> &[u32] {
        self.ends.as_slice()
    }

    pub fn truncate(&mut self, len: usize) {
        let byte_len = if len == 0 { 0 } else { self.ends[len - 1] as usize };
        self.bytes.truncate(byte_len);
        self.ends.truncate(len);
    }

    pub fn publish_prefix(&self) -> PublishedStrTable {
        let ends = self.ends.publish_prefix(self.ends.len());
        let bytes = self.bytes.publish_prefix(self.bytes.len());
        PublishedStrTable { bytes, ends }
    }
}

impl PublishedStrTable {
    #[inline(always)]
    pub fn get(&self, id: u32) -> &str {
        unchecked_entry(self.bytes.as_slice(), self.ends.as_slice(), id)
    }
}

/// Back each 2 MiB range of this process's heap (mimalloc's arenas, `[anon:mimalloc]`) that is nearly all resident with a
/// huge page, before it forks: the fork copies one entry for it where it copies 512 for small pages, and the forked
/// process clears one when it exits. A forked process writing into a huge page it shares splits only its own mapping
/// and copies the 4 KiB page it writes, so it holds no more memory; ranges with absent pages stay as they are, so that
/// collapsing them does not make their holes resident. On a host with larger pages than 4 KiB, whose huge pages are
/// larger too, the heap stays as it is.
pub fn collapse_heap() {
    if page_size() != 4096 {
        return;
    }
    // Once, before the first fork: a range collapsed later is copied while the children forked before map its old pages.
    static ONCE: Once = Once::new();
    if ONCE.is_completed() {
        return;
    }
    ONCE.call_once(|| ());
    const PAGE: usize = 4096;
    const HUGE: usize = 2 << 20;
    const PAGES: usize = HUGE / PAGE;
    /// The resident pages of a range it takes to collapse it.
    const FULL: usize = PAGES - PAGES / 16;
    /// `MADV_COLLAPSE` (Linux 6.1).
    const MADV_COLLAPSE: libc::c_int = 25;
    let maps = std::fs::read_to_string("/proc/self/maps").expect("/proc/self/maps");
    let pagemap = File::open("/proc/self/pagemap").expect("/proc/self/pagemap");
    let mut entries = vec![0u8; PAGES * 8];
    for line in maps.lines() {
        if !line.ends_with("[anon:mimalloc]") {
            continue;
        }
        let range = line.split_whitespace().next().expect("a mapping's range");
        let (a, b) = range.split_once('-').expect("a mapping's range");
        let (a, b) = (
            usize::from_str_radix(a, 16).expect("a mapping's start"),
            usize::from_str_radix(b, 16).expect("a mapping's end"),
        );
        let mut at = a.next_multiple_of(HUGE);
        while at + HUGE <= b {
            if pagemap.read_exact_at(&mut entries, (at / PAGE * 8) as u64).is_err() {
                break;
            }
            let resident = entries.chunks_exact(8).filter(|e| u64::from_le_bytes((*e).try_into().unwrap()) >> 63 == 1).count();
            // A range the kernel cannot collapse now (its pages pinned, or no huge page free) stays as it is.
            if resident >= FULL {
                // SAFETY: `at..at + HUGE` is a 2 MiB-aligned anonymous mapping from `/proc/self/maps`;
                // `MADV_COLLAPSE` only changes page table backing without altering bytes.
                unsafe {
                    libc::madvise(at as *mut libc::c_void, HUGE, MADV_COLLAPSE);
                }
            }
            at += HUGE;
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn recycling_a_slab_never_reuses_a_live_view() {
        let mut slab = Slab::<u32, 16>::new(4);
        slab.push(1);
        slab.persist(2);
        let view = slab.persisted_prefix();
        let mut slab = slab.recycle(3);
        assert!(slab.is_empty());
        assert_eq!(slab.plen(), 0);
        slab.persist(3);
        assert_eq!(view.as_slice(), &[2]);
        slab.push(4);
        let local = slab.publish_prefix(1);
        let mut slab = slab.recycle(2);
        slab.push(5);
        assert_eq!(local.as_slice(), &[4]);
        let ptr = slab.ptr;
        let mut slab = slab.recycle(1);
        assert_eq!(ptr, slab.ptr);
        assert_eq!(slab.persistent_capacity(), 1);
        slab = slab.recycle(6);
        for i in 0..6 { slab.persist(i); }
        assert_eq!(slab.persisted(), &[0, 1, 2, 3, 4, 5]);
    }

    #[test]
    fn slab_reclamation_preserves_live_partial_pages_and_persisted_terms() {
        const LOCAL_CAP: usize = 1 << 24;
        let mut slab = Slab::<u64, LOCAL_CAP>::new(1);
        let count = (4 << 20) / 8;
        let kept = (2 << 20) / 8 + 3;
        for i in 0..count {
            slab.push(i as u64 + 1);
        }
        slab.persist(0x123456789);
        slab.truncate(kept);
        let page = slab.release_unused();
        for i in 0..kept {
            assert_eq!(*slab.at(i), i as u64 + 1);
        }
        assert_eq!(*slab.at(LOCAL_CAP), 0x123456789);
        let discarded = (kept * 8).div_ceil(page) * page / 8;
        // The discarded page remains mapped and is demand-zero memory.
        assert_eq!(slab.mapping.slice(discarded, 1)[0], 0);
        for i in kept..count {
            slab.push(i as u64 + 2);
        }
        slab.release_unused();
        for i in kept..count {
            assert_eq!(*slab.at(i), i as u64 + 2);
        }
        slab.truncate(0);
        slab.release_unused();
        assert_eq!(*slab.at(LOCAL_CAP), 0x123456789);
    }

    #[test]
    fn str_table_validation_checks_utf8_and_char_boundaries() {
        assert!(try_validate_str_table(b"", &[]));
        assert!(!try_validate_str_table(b"a", &[]));
        validate_str_table(b"", &[]);
        validate_str_table(b"trailing", &[]);

        let s = "fooαβ🙂bar";
        let b = s.as_bytes();
        let e1 = "foo".len() as u32;
        let e2 = "fooαβ".len() as u32;
        let e3 = "fooαβ🙂".len() as u32;
        let e4 = b.len() as u32;
        assert!(try_validate_str_table(b, &[e1, e1, e2, e3, e4]));
        validate_str_table(b, &[e1, e1, e2, e3, e4]);

        // Splitting inside a multi-byte UTF-8 sequence must be rejected.
        assert!(!try_validate_str_table(b, &[e1 + 1, e4]));
        assert!(std::panic::catch_unwind(|| validate_str_table(b, &[e1 + 1, e4])).is_err());

        // Non-monotonic or out-of-bounds ends must be rejected.
        assert!(!try_validate_str_table(b, &[e2, e1, e4]));
        assert!(!try_validate_str_table(b, &[e4 + 1]));
        assert!(std::panic::catch_unwind(|| validate_str_table(b, &[e2, e1, e4])).is_err());

        // Invalid UTF-8 bytes must be rejected.
        let bad = [b'a', 0xff, b'b'];
        assert!(!try_validate_str_table(&bad, &[1, 3]));
        assert!(std::panic::catch_unwind(|| validate_str_table(&bad, &[1, 3])).is_err());

        // Trailing bytes past the last offset are rejected by try_validate_str_table, ignored by validate_str_table.
        assert!(!try_validate_str_table(&bad, &[1]));
        validate_str_table(&bad, &[1]);
    }
}
