//! Compacted regions: `.olean` and `.ir` files, which are images of Lean objects at the base address
//! their header names ([the `.olean` format](../../../refs/olean.md)).
//!
//! A file is mapped at its base address when that range is free, so its pointers are valid as they are;
//! otherwise it is mapped elsewhere and every pointer is relocated, as Lean's `region_reader` does. The
//! parts of a module-system module (`.olean`, `.olean.server`, `.olean.private`; `.ir.sig`, `.ir`) are
//! written as one compaction, so later parts point into earlier ones, which are given as dependencies.
use crate::obj::*;
use leap_sys::mmap::page_size;
use std::fs::File;
use std::os::unix::io::AsRawFd;
use std::os::unix::fs::{FileExt, MetadataExt};
use std::io::Write;

const HEADER: usize = 88;
/// Byte offset where v4 compacted data begins (after the 8-byte `data_size` field following `HEADER`): the `root` word
/// sits at `DATA_OFFSET..FIRST_OBJ`, and compacted objects span `FIRST_OBJ..DATA_OFFSET + data_size`.
const DATA_OFFSET: usize = HEADER + 8;
const FIRST_OBJ: usize = DATA_OFFSET + 8;
/// Stock Lean 4.37's `.olean` format version (`OLEAN_VERSION` in `src/library/module.cpp`).
pub const OLEAN_VERSION: u8 = 4;
/// The Lean version whose images these are (`leap/lean-meta/lean-toolchain`), at offset 7 of the header (33-byte NUL-padded field).
const LEAN_VERSION: &str = env!("LEAN_VERSION");
const LEAN_GITHASH: &str = env!("LEAN_GITHASH");
const _: () = assert!(LEAN_VERSION.len() < 33);
/// The header's version byte of an image holding closures (`CompactedRegion.save`'s `allowClosures`). Its closures name
/// their functions, which the reading process resolves ([`closures`]), so stock Lean, whose version 3 relocates native
/// function pointers instead, refuses it.
pub const CLOSURE_VERSION: u8 = 0x83;

/// A mapped region; it lives as long as the process.
#[derive(Clone, Copy, Debug)]
pub struct Region {
    /// The address the file asks to be mapped at.
    pub base: usize,
    /// First byte of the image. A mapping that starts on an earlier page has this above [`Self::map_begin`].
    pub begin: usize,
    pub size: usize,
    /// Page-aligned address passed to `mmap`. `munmap` uses this, not [`Self::begin`], when the file offset was
    /// rounded down to the host page.
    pub map_begin: usize,
    /// Length passed to `mmap` and `munmap`.
    pub map_len: usize,
    pub root: O,
    /// File identity of this image and the images its pointers refer to.
    pub fingerprint: [u8; 32],
}

impl Region {
    /// The root object, borrowed for the rest of the process: a mapped region is never unmapped.
    pub fn root(&self) -> crate::obj::Ref<'static> {
        // SAFETY: the region's root, mapped for the process's lifetime.
        unsafe { crate::obj::Ref::from_word(self.root as u64) }
    }
    /// This region with `root` as its persistent root object.
    pub fn with_root(self, root: crate::obj::Ref<'static>) -> Self {
        Self { root: std::ptr::with_exposed_provenance_mut(root.addr()), ..self }
    }
    /// Encode `value` relative to this region (`encode_ptr`).
    pub fn encode_ref(&self, value: crate::obj::Ref<'_>) -> Option<usize> {
        encode_ptr(self, std::ptr::with_exposed_provenance_mut(value.addr()))
    }
    /// Decode a `rel` produced by [`Region::encode_ref`] back into a borrowed object inside this region.
    pub fn decode_ref(&self, rel: usize) -> Option<crate::obj::Ref<'static>> {
        if rel == 0 {
            None
        } else if rel & 1 == 1 {
            Some(crate::obj::Ref::scalar(rel >> 1))
        } else {
            self.object_at(rel, 8)
        }
    }
    /// The un-displaced (`begin == base`) mapped byte range of this region, safe to advise from worker threads.
    pub fn undisplaced_range(&self) -> Option<RegionRange> {
        (self.begin == self.base && self.size > 0).then_some(RegionRange { begin: self.begin, size: self.size })
    }
    /// Release clean file-backed pages of an un-displaced region back to the OS (`MADV_DONTNEED`).
    /// A displaced region (`begin != base`) holds relocated pointers in private anon pages and is untouched.
    pub fn release_pages(&self) {
        if let Some(r) = self.undisplaced_range() {
            r.release_pages();
        }
    }
}

/// An un-displaced (`begin == base`) permanent file-backed range of a [`Region`], safe to advise across threads.
#[derive(Clone, Copy)]
pub struct RegionRange {
    begin: usize,
    size: usize,
}

impl RegionRange {
    pub fn begin(self) -> usize { self.begin }
    pub fn size(self) -> usize { self.size }
    /// Advise the pages that hold the range. A section inside a pack starts on a 4 KiB boundary, which may be inside a
    /// host page: that page's other sections are the pack's too, and as clean.
    fn advise(self, advice: libc::c_int) {
        let before = self.begin % page_size();
        // SAFETY: constructed only from an un-displaced permanent `Region` (`begin == base`, `size > 0`).
        unsafe { libc::madvise((self.begin - before) as *mut libc::c_void, before + self.size, advice); }
    }
    /// Release clean file-backed pages back to the OS (`MADV_DONTNEED`).
    pub fn release_pages(self) {
        self.advise(libc::MADV_DONTNEED);
    }
    /// Request the kernel to read pages ahead (`MADV_WILLNEED`).
    pub fn prefetch(self) {
        self.advise(libc::MADV_WILLNEED);
    }
}

impl Region {
    /// Borrow the permanent image object at byte `offset` within this region (at least `min_bytes` wide).
    pub fn object_at(&self, offset: usize, min_bytes: usize) -> Option<crate::obj::Ref<'static>> {
        if offset < FIRST_OBJ || offset % 8 != 0 || offset.checked_add(min_bytes)? > self.size {
            return None;
        }
        // SAFETY: `(self.begin + offset)` is an aligned object inside permanent mapped region `self`.
        Some(unsafe { crate::obj::Ref::from_word((self.begin + offset) as u64) })
    }
    /// Resolve a cached byte `offset` inside this permanent mapped region as a [`Persistent`] handle.
    pub fn persistent_at(&self, offset: usize, min_bytes: usize) -> Option<crate::obj::Persistent> {
        let r = self.object_at(offset, min_bytes)?;
        // SAFETY: `r` belongs to this permanent mapped image region.
        Some(unsafe { crate::obj::Persistent::image_ref(r) })
    }
}

/// A region `CompactedRegion.read` mapped, which `CompactedRegion.free` unmaps (Lean's contract: nothing points into it
/// then). Its root is borrowed from this value, which a primitive makes only for the call that reads or frees the
/// region, so no reference to the root outlives the call; an image [`Region`] is never unmapped and lends its root for
/// the process.
pub struct CompactedMapping(Region);

impl CompactedMapping {
    /// Map `path`, whose pointers may also point into `deps`, and resolve each closure's function: the image holds its
    /// function's name, which `fun_of_name` resolves to this process's function.
    pub fn read(path: &std::path::Path, deps: &[Region], mut fun_of_name: impl FnMut(Ref<'_, crate::views::Name>) -> usize) -> Result<CompactedMapping, Error> {
        let r = read(path, deps)?;
        for c in closures(&r) {
            // SAFETY: a closure object of the region's private writable mapping, whose function field holds the
            // address of its function's name.
            unsafe {
                let fun = (c as *mut u8).add(crate::layout::CLOSURE_FUN as usize) as *mut usize;
                *fun = fun_of_name(Ref::from_word(*fun as u64).cast());
            }
        }
        Ok(CompactedMapping(r))
    }
    /// The region a `CompactedRegion` object `o` describes ({ filePath, root; size, baseAddr, bufferOffset; … }).
    pub fn of_object(o: crate::obj::Ref<'_>) -> CompactedMapping {
        let root = o.field(1);
        let (size, base, offset) = (o.scalar_field::<usize>(2, 0), o.scalar_field::<usize>(2, 8), o.scalar_field::<usize>(2, 16));
        let begin = root.addr() - offset;
        CompactedMapping(Region {
            base,
            begin,
            size,
            // Whole-file images are mapped at offset 0, so the image starts on the mapping.
            map_begin: begin,
            map_len: size,
            root: std::ptr::with_exposed_provenance_mut(root.addr()),
            fingerprint: [0; 32],
        })
    }
    /// The root object, borrowed while this value lives.
    pub fn root(&self) -> crate::obj::Ref<'_> {
        self.0.root()
    }
    /// The mapping's size, the address its pointers assume, and the root's offset from its start.
    pub fn layout(&self) -> (usize, usize, usize) {
        (self.0.size, self.0.base, self.0.root as usize - self.0.begin)
    }
    /// The region as another's dependency: its addresses and identity, without its root.
    pub fn dependency(&self) -> Region {
        Region { root: bx(0), ..self.0 }
    }
    /// `CompactedRegion.free`: unmap the region, after clearing the root field of `object` (the `CompactedRegion` that
    /// describes it), so that releasing the object reads no unmapped page.
    pub fn free(self, object: crate::obj::Ref<'_>) {
        assert!(object.field(1).addr() == self.0.root as usize, "the region of the object freed");
        // SAFETY: the object's root field holds the region's root, which no Lean value points into once freed (Lean's
        // contract) and no Rust reference outlives (this value is consumed); the mapping is this region's.
        unsafe {
            ctor_set(std::ptr::with_exposed_provenance_mut(object.addr()), 1, bx(0));
            libc::munmap(self.0.map_begin as *mut _, self.0.map_len);
        }
    }
}

#[derive(Debug)]
pub enum Error {
    Io(std::io::Error),
    Format(String),
}
impl From<std::io::Error> for Error {
    fn from(e: std::io::Error) -> Self {
        Error::Io(e)
    }
}
impl std::fmt::Display for Error {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
        match self {
            Error::Io(e) => write!(f, "{e}"),
            Error::Format(s) => write!(f, "{s}"),
        }
    }
}

/// Map `path`, whose pointers may also point into the regions `deps`.
pub fn read(path: &std::path::Path, deps: &[Region]) -> Result<Region, Error> {
    let f = File::open(path)?;
    let metadata = f.metadata()?;
    let fingerprint = file_fingerprint(&metadata, deps);
    map_file(path, &f, 0, metadata.len() as usize, fingerprint, deps)
}

/// The Lean version string validated in region headers.
pub fn lean_version() -> &'static str {
    LEAN_VERSION
}

/// Cached header metadata for a single compacted-region artifact section, keyed by its 32-byte
/// content hash. Allows mapping an un-displaced section with zero file reads and zero page faults.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CachedHeader {
    pub base: usize,
    /// Scalar (`odd`) or 8-byte-aligned offset from `base` in `[HEADER + 8, size)`.
    pub root_rel: usize,
}

/// Advise the kernel against sequential readahead on `[offset, offset + size)` of `file` before
/// header probes (`read_at` / `read_exact_at`).
pub fn try_advise_random(file: &File, offset: usize, size: usize) -> std::io::Result<()> {
    // SAFETY: `file.as_raw_fd()` is an open descriptor; `posix_fadvise` is advisory.
    let rc = unsafe { libc::posix_fadvise(file.as_raw_fd(), offset as libc::off_t, size as libc::off_t, libc::POSIX_FADV_RANDOM) };
    if rc == 0 { Ok(()) } else { Err(std::io::Error::from_raw_os_error(rc)) }
}

/// Advise the kernel against sequential readahead on `[offset, offset + size)` of `file`, ignoring errors.
pub fn advise_random(file: &File, offset: usize, size: usize) {
    let _ = try_advise_random(file, offset, size);
}

/// Encode `value` relative to `region` (scalar kept as odd `usize`, pointer as offset in `[FIRST_OBJ, size)`).
pub fn encode_ptr(region: &Region, value: O) -> Option<usize> {
    if is_scalar(value) {
        return Some(value as usize);
    }
    let off = (value as usize).checked_sub(region.begin)?;
    (off >= FIRST_OBJ && off % 8 == 0 && off < region.size).then_some(off)
}

/// Decode a `rel` produced by [`encode_ptr`] back into an object pointer inside `region`.
pub fn decode_ptr(region: &Region, rel: usize) -> Option<O> {
    let addr = if rel == 0 {
        return None;
    } else if rel & 1 == 1 {
        rel
    } else if rel >= FIRST_OBJ && rel % 8 == 0 && rel < region.size {
        region.begin + rel
    } else {
        return None;
    };
    Some(std::ptr::with_exposed_provenance_mut(addr))
}

/// Map the region of `size` bytes at `offset` of `file` (at `path`), whose bytes hash to `content`
/// and point into nothing outside it. `offset` is a multiple of 8, as the objects' words are read in place; another is
/// refused. It need not be a host-page multiple: the mapping starts at the page that contains it.
pub fn map_section(path: &std::path::Path, file: &File, offset: usize, size: usize, content: &[u8; 32]) -> Result<Region, Error> {
    map_section_cached(path, file, offset, size, content, None)
}

/// Like [`map_section`], skipping the header `pread` when `cached` supplies validated header metadata
/// for `content` and the mapping lands at its preferred base address.
pub fn map_section_cached(
    path: &std::path::Path, file: &File, offset: usize, size: usize, content: &[u8; 32],
    cached: Option<CachedHeader>,
) -> Result<Region, Error> {
    if !offset.is_multiple_of(8) {
        return Err(Error::Format(format!("{}: a region at offset {offset}, not a multiple of 8", path.display())));
    }
    let mut hash = blake3::Hasher::new();
    hash.update(content);
    hash.update(&0u64.to_le_bytes());
    let fingerprint = *hash.finalize().as_bytes();
    if let Some(hdr) = cached
        && size >= FIRST_OBJ
        && hdr.base != 0
        && hdr.base % page_size() == 0
    {
        let probe = Region { base: hdr.base, begin: hdr.base, size, map_begin: hdr.base, map_len: size, root: std::ptr::null_mut(), fingerprint };
        if let Some(root) = decode_ptr(&probe, hdr.root_rel) {
            return map_region_bytes(path, file, offset, size, hdr.base, root, fingerprint, &[]);
        }
    }
    map_file(path, file, offset, size, fingerprint, &[])
}

struct FileMap {
    /// First byte of the requested range.
    begin: usize,
    /// Page-aligned address passed to `mmap`.
    map_begin: usize,
    /// Length passed to `mmap`.
    map_len: usize,
}

fn map_file_range(f: &File, offset: usize, size: usize, base: usize, readonly_shared: bool) -> Result<FileMap, Error> {
    let fd = f.as_raw_fd();
    let prot = if readonly_shared { libc::PROT_READ } else { libc::PROT_READ | libc::PROT_WRITE };
    let flags = if readonly_shared { libc::MAP_SHARED } else { libc::MAP_PRIVATE };
    // Round the file offset down to a host page and map that prefix with the requested bytes. The image stays
    // file-backed. A fixed address can put the first requested byte at `base` only when `offset` is already a
    // multiple of the page (so `base - prefix` is page-aligned). Otherwise the mapping is placed anywhere and the
    // caller relocates.
    let page = page_size();
    let prefix = offset % page;
    let map_off = offset - prefix;
    let map_len = prefix.checked_add(size).ok_or_else(|| Error::Format(format!("a region of {size} bytes at offset {offset}")))?;
    let fixed = if prefix == 0 && base != 0 && base.is_multiple_of(page) { base } else { 0 };
    // SAFETY: `fd` is an open file descriptor; `mmap` + `MADV_RANDOM` establishes a process-lifetime mapping.
    unsafe {
        let mut map_begin = if fixed == 0 {
            libc::MAP_FAILED
        } else {
            libc::mmap(fixed as *mut libc::c_void, map_len, prot, flags | libc::MAP_FIXED_NOREPLACE, fd, map_off as libc::off_t)
        };
        if map_begin == libc::MAP_FAILED || map_begin as usize != fixed {
            if map_begin != libc::MAP_FAILED {
                libc::munmap(map_begin, map_len);
            }
            if readonly_shared {
                return Err(std::io::Error::last_os_error().into());
            }
            map_begin = libc::mmap(std::ptr::null_mut(), map_len, prot, flags, fd, map_off as libc::off_t);
            if map_begin == libc::MAP_FAILED {
                return Err(std::io::Error::last_os_error().into());
            }
        }
        // Importers read a region's objects scattered over it: readahead around each fault would read the rest of the
        // file into the page cache with them.
        if libc::madvise(map_begin, map_len, libc::MADV_RANDOM) != 0 {
            let e = std::io::Error::last_os_error();
            libc::munmap(map_begin, map_len);
            return Err(e.into());
        }
        Ok(FileMap { begin: map_begin as usize + prefix, map_begin: map_begin as usize, map_len })
    }
}

fn map_region_bytes(
    path: &std::path::Path, f: &File, offset: usize, size: usize,
    base: usize, unrelocated_root: O, fingerprint: [u8; 32], deps: &[Region],
) -> Result<Region, Error> {
    let mapped = map_file_range(f, offset, size, base, false)?;
    let begin = mapped.begin;
    let mut r = Region { base, begin, size, map_begin: mapped.map_begin, map_len: mapped.map_len, root: std::ptr::null_mut(), fingerprint };
    if begin == base && deps.iter().all(|d| d.begin == d.base) {
        // The root word follows the header. Using the header/cached root leaves unused
        // image parts (including relocation dependencies) out of the resident set.
        r.root = unrelocated_root;
    } else {
        r.root = (if deps.is_empty() {
            relocate_to::<false, true>(&r, deps, r.begin)
        } else {
            relocate_to::<false, false>(&r, deps, r.begin)
        }).map_err(|e| Error::Format(format!("{}: {e}", path.display())))?.expect("non-rejecting relocation");
    }
    crate::obj::register_immutable_range(r.begin, r.size);
    Ok(r)
}

/// Map a pre-relocated packed region file read-only (`PROT_READ | MAP_SHARED`) at fixed address `base`
/// and register the whole range once as an immutable compacted region.
pub fn map_pack_readonly(f: &File, base: usize, size: usize) -> Result<RegionRange, Error> {
    let mapped = map_file_range(f, 0, size, base, true)?;
    crate::obj::register_immutable_range(mapped.begin, size);
    Ok(RegionRange { begin: mapped.begin, size })
}

/// Construct a [`Region`] view over an already-mapped packed section at `begin` (pre-relocated to `begin`).
pub fn packed_region(begin: usize, size: usize, root_rel: usize, content: &[u8; 32]) -> Option<Region> {
    let mut hash = blake3::Hasher::new();
    hash.update(content);
    hash.update(&0u64.to_le_bytes());
    let fingerprint = *hash.finalize().as_bytes();
    let probe = Region { base: begin, begin, size, map_begin: begin, map_len: size, root: std::ptr::null_mut(), fingerprint };
    let root = decode_ptr(&probe, root_rel)?;
    Some(Region { root, ..probe })
}

/// Validate and relocate a self-contained compacted section in `buf` in place so its internal pointers target
/// `target_base`. Returns `Ok(None)` for closure regions or regions holding mutable cells (`Ref`, `Thunk`, `Task`),
/// and `Ok(Some((root_rel, parts_rel)))` for immutable regions ready to be written into a read-only packed file.
pub fn prepare_packed_section(buf: &mut [u8], target_base: usize) -> Result<Option<(usize, [usize; 4])>, Error> {
    if buf.len() < FIRST_OBJ {
        return Err(Error::Format("packed region too short".into()));
    }
    if &buf[0..5] != b"olean" || buf[5] != OLEAN_VERSION {
        return Ok(None);
    }
    if &buf[7..7 + LEAN_VERSION.len()] != LEAN_VERSION.as_bytes() || buf[7 + LEAN_VERSION.len()] != 0 {
        return Ok(None);
    }
    let old_base = usize::from_le_bytes(buf[80..88].try_into().unwrap());
    let tmp = Region {
        base: old_base,
        begin: buf.as_ptr() as usize,
        size: buf.len(),
        map_begin: buf.as_ptr() as usize,
        map_len: buf.len(),
        root: std::ptr::null_mut(),
        fingerprint: [0; 32],
    };
    let Some(root) = relocate_to::<true, true>(&tmp, &[], target_base).map_err(Error::Format)? else {
        return Ok(None);
    };
    let root_addr = root as usize;
    buf[80..88].copy_from_slice(&target_base.to_le_bytes());
    buf[DATA_OFFSET..FIRST_OBJ].copy_from_slice(&root_addr.to_le_bytes());
    let root_rel = if root_addr & 1 == 1 {
        root_addr
    } else {
        let Some(rel) = root_addr.checked_sub(target_base) else {
            return Err(Error::Format("relocated root outside target region".into()));
        };
        rel
    };
    let mut parts_rel = [0usize; 4];
    if root_rel & 1 == 0 && root_rel + 8 <= buf.len() {
        let tag_byte = buf[root_rel + 7];
        let num_objs = buf[root_rel + 6] as usize;
        if tag_byte <= MAX_CTOR_TAG {
            for k in 0..num_objs.min(4) {
                let off = root_rel + 8 + k * 8;
                if off + 8 <= buf.len() {
                    let word = usize::from_le_bytes(buf[off..off + 8].try_into().unwrap());
                    if word & 1 == 1 {
                        parts_rel[k] = word;
                    } else if let Some(rel) = word.checked_sub(target_base) && rel >= FIRST_OBJ && rel < buf.len() {
                        parts_rel[k] = rel;
                    }
                }
            }
        }
    }
    Ok(Some((root_rel, parts_rel)))
}

/// An append-only unlinked read-only mapped file (`PROT_READ | MAP_SHARED`) holding immutable compacted sections
/// appended during a zygote build, collapsing thousands of per-module VMAs into one mapping.
///
/// Only the process that created the arena (`owner_pid`) may append to the underlying file; forked children inherit
/// read-only access to the prefix populated before `fork()` and must never compete with the parent or siblings for
/// offsets.
pub struct RegionArena {
    file: File,
    base: usize,
    cap: usize,
    cursor: usize,
    owner_pid: u32,
}

impl RegionArena {
    fn open_inner(dir: &std::path::Path, base: usize, cap: usize, register_immutable: bool) -> Result<Self, Error> {
        std::fs::create_dir_all(dir)?;
        static NEXT: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
        let id = NEXT.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        let owner_pid = std::process::id();
        let path = dir.join(format!(".zygote-pack-{owner_pid}-{id}.tmp"));
        let file = std::fs::OpenOptions::new().read(true).write(true).create_new(true).open(&path)?;
        let _ = std::fs::remove_file(&path);
        let mapped = map_file_range(&file, 0, cap, base, true)?;
        if register_immutable {
            crate::obj::register_immutable_range(mapped.begin, cap);
        }
        Ok(Self { file, base: mapped.begin, cap, cursor: 0, owner_pid })
    }

    pub fn open(dir: &std::path::Path, base: usize, cap: usize) -> Result<Self, Error> {
        Self::open_inner(dir, base, cap, true)
    }

    /// Open a growing read-only byte arena (not registered as Lean immutable object memory), for packing
    /// immutable constant sections into a single VMA.
    pub fn open_bytes(dir: &std::path::Path, base: usize, cap: usize) -> Result<Self, Error> {
        Self::open_inner(dir, base, cap, false)
    }

    /// Whether the calling process created this arena and may append to it.
    #[inline]
    pub fn is_owner(&self) -> bool {
        std::process::id() == self.owner_pid
    }

    /// The populated range of this read-only `MAP_SHARED` file arena, if non-empty.
    pub fn used_range(&self) -> Option<RegionRange> {
        (self.cursor > 0).then_some(RegionRange { begin: self.base, size: self.cursor })
    }

    fn write_all_at_chunked(&self, buf: &[u8], mut offset: u64) -> Result<(), Error> {
        // Cap individual write(2) calls at 64 KiB so filesystems with large folios (e.g. ext4 on Linux 7.0)
        // do not allocate 1-2 MiB folios that inflate subsequent `MADV_RANDOM` mmap PSS.
        const CHUNK: usize = 64 << 10;
        for part in buf.chunks(CHUNK) {
            self.file.write_all_at(part, offset)?;
            offset += part.len() as u64;
        }
        Ok(())
    }

    pub fn append_section(&mut self, src: &File, offset: usize, len: usize, content: &[u8; 32]) -> Result<Option<Region>, Error> {
        if !self.is_owner() {
            return Ok(None);
        }
        let aligned = len.next_multiple_of(page_size());
        if aligned == 0 || self.cursor.saturating_add(aligned) > self.cap {
            return Ok(None);
        }
        let mut buf = vec![0u8; len];
        src.read_exact_at(&mut buf, offset as u64)?;
        let target_base = self.base + self.cursor;
        let Some((root_rel, _)) = prepare_packed_section(&mut buf, target_base)? else {
            return Ok(None);
        };
        self.write_all_at_chunked(&buf, self.cursor as u64)?;
        self.cursor += aligned;
        Ok(packed_region(target_base, len, root_rel, content))
    }

    /// Append raw immutable bytes from `src[offset..offset+len]` into the arena and return a process-lifetime read-only slice.
    pub fn append_bytes(&mut self, src: &File, offset: usize, len: usize) -> Result<Option<&'static [u8]>, Error> {
        if !self.is_owner() {
            return Ok(None);
        }
        let aligned = len.next_multiple_of(page_size());
        if aligned == 0 || self.cursor.saturating_add(aligned) > self.cap {
            return Ok(None);
        }
        let mut buf = vec![0u8; len];
        src.read_exact_at(&mut buf, offset as u64)?;
        let target_base = self.base + self.cursor;
        self.write_all_at_chunked(&buf, self.cursor as u64)?;
        self.cursor += aligned;
        // SAFETY: `target_base..target_base+len` lies within our process-lifetime read-only `MAP_SHARED` file mapping
        // and was just populated via `write_all_at`.
        Ok(Some(unsafe { std::slice::from_raw_parts(std::ptr::with_exposed_provenance(target_base), len) }))
    }
}

/// Release clean pages of a page-aligned arena slice back to the OS (`MADV_DONTNEED`).
pub fn release_arena_slice(bytes: &[u8]) {
    let aligned = bytes.len().next_multiple_of(page_size());
    if aligned == 0 { return; }
    RegionRange { begin: bytes.as_ptr() as usize, size: aligned }.release_pages();
}

fn map_file(path: &std::path::Path, f: &File, offset: usize, size: usize, fingerprint: [u8; 32], deps: &[Region]) -> Result<Region, Error> {
    if size < FIRST_OBJ {
        return Err(Error::Format(format!("{}: too short", path.display())));
    }
    advise_random(f, offset, size);
    let mut hdr = [0u8; FIRST_OBJ];
    f.read_exact_at(&mut hdr, offset as u64)?;
    if &hdr[0..5] != b"olean" || (hdr[5] != OLEAN_VERSION && hdr[5] != CLOSURE_VERSION) {
        return Err(Error::Format(format!("{}: not a version {OLEAN_VERSION} olean image (got version {})", path.display(), hdr[5])));
    }
    if &hdr[7..7 + LEAN_VERSION.len()] != LEAN_VERSION.as_bytes() || hdr[7 + LEAN_VERSION.len()] != 0 {
        return Err(Error::Format(format!("{}: not written by Lean {LEAN_VERSION}", path.display())));
    }
    let base = usize::from_le_bytes(hdr[80..88].try_into().unwrap());
    let data_size = usize::from_le_bytes(hdr[HEADER..DATA_OFFSET].try_into().unwrap());
    if data_size < 8 || DATA_OFFSET.checked_add(data_size).is_none_or(|end| end > size) {
        return Err(Error::Format(format!("{}: invalid olean data size {data_size} for file of {size} bytes", path.display())));
    }
    let root = std::ptr::with_exposed_provenance_mut(usize::from_le_bytes(hdr[DATA_OFFSET..FIRST_OBJ].try_into().unwrap()));
    map_region_bytes(path, f, offset, size, base, root, fingerprint, deps)
}

/// Identity of the open file supplying a mapping and the regions its pointers may reference.
fn file_fingerprint(metadata: &std::fs::Metadata, deps: &[Region]) -> [u8; 32] {
    let mut hash = blake3::Hasher::new();
    hash.update(&file_identity(metadata));
    hash.update(&(deps.len() as u64).to_le_bytes());
    for dependency in deps { hash.update(&dependency.fingerprint); }
    *hash.finalize().as_bytes()
}

/// Change time also detects in-place rewrites that preserve length and modification time.
pub fn file_identity(metadata: &std::fs::Metadata) -> [u8; 56] {
    let mut bytes = [0; 56];
    let fields = [metadata.dev(), metadata.ino(), metadata.len(), metadata.mtime() as u64,
        metadata.mtime_nsec() as u64, metadata.ctime() as u64, metadata.ctime_nsec() as u64];
    for (slot, field) in bytes.chunks_exact_mut(8).zip(fields) { slot.copy_from_slice(&field.to_le_bytes()); }
    bytes
}

/// The walk of `region_reader::read`: objects follow the root slot back to back, 8-byte aligned.
fn relocate_to<const REJECT_MUTABLE: bool, const SELF_ONLY: bool>(
    r: &Region, deps: &[Region], target_base: usize,
) -> Result<Option<O>, String> {
    let own_base = r.base;
    let own_size = r.size;
    let own_delta = target_base.wrapping_sub(own_base);
    let dep_spans: smallvec::SmallVec<[(usize, usize, usize); 8]> = if SELF_ONLY {
        smallvec::SmallVec::new()
    } else {
        deps.iter().map(|d| (d.base, d.size, d.begin.wrapping_sub(d.base))).collect()
    };
    let mut last_dep = dep_spans.first().copied().unwrap_or((0, 0, 0));
    let mut fix_ptr = |p: O| -> Result<O, String> {
        if is_scalar(p) {
            return Ok(p);
        }
        let a = p as usize;
        if a.wrapping_sub(own_base) < own_size {
            return Ok(std::ptr::with_exposed_provenance_mut(a.wrapping_add(own_delta)));
        }
        if !SELF_ONLY {
            if a.wrapping_sub(last_dep.0) < last_dep.1 {
                return Ok(std::ptr::with_exposed_provenance_mut(a.wrapping_add(last_dep.2)));
            }
            for &(base, size, delta) in &dep_spans {
                if a.wrapping_sub(base) < size {
                    last_dep = (base, size, delta);
                    return Ok(std::ptr::with_exposed_provenance_mut(a.wrapping_add(delta)));
                }
            }
        }
        Err(format!("pointer {a:#x} outside the region and its dependencies"))
    };
    unsafe {
        let data_size = *((r.begin + HEADER) as *const usize);
        if data_size < 8 || DATA_OFFSET.checked_add(data_size).is_none_or(|end| end > r.size) {
            return Err(format!("invalid olean data size {data_size} for region of {} bytes", r.size));
        }
        let root = fix_ptr(std::ptr::with_exposed_provenance_mut(*((r.begin + DATA_OFFSET) as *const usize)))?;
        let mut next = r.begin + FIRST_OBJ;
        let end = r.begin + DATA_OFFSET + data_size;
        while next < end {
            let o: O = std::ptr::with_exposed_provenance_mut(next);
            let t = tag(o);
            let sz;
            if t <= MAX_CTOR_TAG {
                let fields = (o as *mut O).add(1);
                for i in 0..(*o).other as usize {
                    let slot = fields.add(i);
                    let p = *slot;
                    if !is_scalar(p) {
                        *slot = fix_ptr(p)?;
                    }
                }
                sz = (*o).size() as usize;
            } else {
                let r_o = Ref::from_word(o as u64);
                match t {
                    ARRAY => {
                        let data = (o as *mut u8).add(crate::layout::ARRAY_DATA as usize) as *mut O;
                        for i in 0..r_o.array_size() {
                            let slot = data.add(i);
                            let p = *slot;
                            if !is_scalar(p) {
                                *slot = fix_ptr(p)?;
                            }
                        }
                        sz = 24 + 8 * r_o.array_cap();
                    }
                    SCALAR_ARRAY => sz = 24 + (((*o).other & !LINEAR_MARK) as usize) * r_o.array_cap(),
                    STRING => sz = 32 + r_o.str_capacity(),
                    MPZ => {
                        let p = o as *mut u8;
                        let n = (*(p.add(12) as *const i32)).unsigned_abs() as usize;
                        *(p.add(16) as *mut usize) = target_base + (p as usize - r.begin) + 24;
                        sz = 24 + 8 * n;
                    }
                    THUNK | REF | TASK => {
                        if REJECT_MUTABLE {
                            return Ok(None);
                        }
                        let val = (o as *mut u8).add(crate::layout::CELL_VALUE as usize) as *mut O;
                        *val = fix_ptr(*val)?;
                        sz = if t == REF { 16 } else { 24 };
                    }
                    CLOSURE => {
                        let fun = (o as *mut u8).add(crate::layout::CLOSURE_FUN as usize) as *mut usize;
                        *fun = fix_ptr(std::ptr::with_exposed_provenance_mut(*fun))? as usize;
                        for i in 0..closure_fixed(o) {
                            let slot = closure_args(o).add(i);
                            let p = *slot;
                            if !is_scalar(p) {
                                *slot = fix_ptr(p)?;
                            }
                        }
                        sz = 24 + 8 * closure_fixed(o);
                    }
                    _ => return Err(format!("object with tag {t} in a compacted region")),
                }
            }
            next += (sz + 7) & !7;
        }
        Ok(Some(root))
    }
}

/// The objects of region `r`, in the order they are laid out, along with their tags.
fn for_each_object(r: &Region, mut f: impl FnMut(O, u8) -> bool) {
    unsafe {
        let data_size = *((r.begin + HEADER) as *const usize);
        let mut next = r.begin + FIRST_OBJ;
        let end = r.begin + (DATA_OFFSET + data_size).min(r.size);
        while next < end {
            let o: O = std::ptr::with_exposed_provenance_mut(next);
            let r_o = Ref::from_word(o as u64);
            let t = tag(o);
            let sz = if t <= MAX_CTOR_TAG { (*o).size() as usize } else {
                match t {
                    ARRAY => 24 + 8 * r_o.array_cap(),
                    SCALAR_ARRAY => 24 + (((*o).other & !LINEAR_MARK) as usize) * r_o.array_cap(),
                    STRING => 32 + r_o.str_capacity(),
                    MPZ => 24 + 8 * (*((o as *const u8).add(12) as *const i32)).unsigned_abs() as usize,
                    REF => 16,
                    THUNK | TASK => 24,
                    CLOSURE => 24 + 8 * closure_fixed(o),
                    _ => unreachable!("an image's objects are sized when it is mapped"),
                }
            };
            if !f(o, t) {
                return;
            }
            next += (sz + 7) & !7;
        }
    }
}

/// The closures of region `r` when its image holds some ([`CLOSURE_VERSION`]): each one's function field is the address
/// of the function's name (a Lean name in the image), for the reading process to resolve to its function.
pub fn closures(r: &Region) -> Vec<O> {
    let mut out = Vec::new();
    if unsafe { *((r.begin + 5) as *const u8) } != CLOSURE_VERSION {
        return out;
    }
    for_each_object(r, |o, t| { if t == CLOSURE { out.push(o) } true });
    out
}

/// Whether region `r` holds a mutable cell (a `Ref`, `Thunk` or `Task`): one without any holds only immutable values.
pub fn holds_mutable_cells(r: &Region) -> bool {
    let mut mutable = false;
    for_each_object(r, |_, t| {
        if matches!(t, REF | THUNK | TASK) {
            mutable = true;
            return false;
        }
        true
    });
    mutable
}

/// A compacted region's bytes.
pub struct Compacted {
    pub bytes: Vec<u8>,
    /// Whether the compacted region contains any mutable cell (`Ref`, `Thunk`, `Task`).
    pub has_mutable_cells: bool,
}

/// The objects reachable from `root` as a compacted region at base address `base`, which [`map_section`] maps
/// ([`Compactor::compact`] of a new compactor without dependencies).
pub fn compact(root: crate::obj::Ref<'_>, base: usize, external: &mut dyn FnMut(crate::obj::Ref<'_>) -> Result<crate::obj::Obj, String>) -> Result<Compacted, Error> {
    Compactor::new(base, Vec::new()).compact(root, external, None)
}

/// Open-addressed Fibonacci hash table mapping non-zero 8-byte-aligned object addresses to image addresses.
struct AddrMap {
    slots: Vec<(usize, usize)>,
    len: usize,
    shift: u32,
}

impl AddrMap {
    fn new() -> Self {
        Self { slots: Vec::new(), len: 0, shift: 64 }
    }

    #[inline(always)]
    fn idx(k: usize, shift: u32) -> usize {
        (k >> 3).wrapping_mul(0x9e37_79b9_7f4a_7c15) >> shift
    }

    #[cold]
    #[inline(never)]
    fn grow(&mut self) {
        let new_cap = if self.slots.is_empty() { 2048 } else { self.slots.len() * 2 };
        let new_mask = new_cap - 1;
        let new_shift = 64 - new_cap.trailing_zeros();
        let mut new_slots = vec![(0usize, 0usize); new_cap];
        for &(k, v) in &self.slots {
            if k != 0 {
                let mut i = Self::idx(k, new_shift);
                while new_slots[i].0 != 0 {
                    i = (i + 1) & new_mask;
                }
                new_slots[i] = (k, v);
            }
        }
        self.slots = new_slots;
        self.shift = new_shift;
    }

    #[inline(always)]
    fn insert(&mut self, k: usize, v: usize) -> (usize, usize) {
        if (self.len + 1) * 3 > self.slots.len() * 2 {
            self.grow();
        }
        let cap = self.slots.len();
        let mask = cap - 1;
        let slots = self.slots.as_mut_slice();
        let mut i = Self::idx(k, self.shift);
        loop {
            let ek = slots[i].0;
            if ek == 0 {
                slots[i] = (k, v);
                self.len += 1;
                return (i, cap);
            }
            if ek == k {
                slots[i].1 = v;
                return (i, cap);
            }
            i = (i + 1) & mask;
        }
    }

    /// Update the value of `k` in O(1) without probing if the table has not grown since `(slot, cap)` was recorded.
    #[inline(always)]
    fn update_slot(&mut self, slot: usize, cap: usize, k: usize, v: usize) {
        if self.slots.len() == cap
            && let Some(entry) = self.slots.get_mut(slot)
        {
            entry.1 = v;
        } else {
            self.insert(k, v);
        }
    }

    /// Lookup `k`; if absent, insert `(k, Compactor::IN_PROGRESS)` in the same probe and return `Err((slot, cap))`.
    #[inline(always)]
    fn get_or_insert_in_progress(&mut self, k: usize) -> Result<usize, (usize, usize)> {
        if (self.len + 1) * 3 > self.slots.len() * 2 {
            self.grow();
        }
        let cap = self.slots.len();
        let mask = cap - 1;
        let slots = self.slots.as_mut_slice();
        let mut i = Self::idx(k, self.shift);
        loop {
            let (ek, ev) = slots[i];
            if ek == k {
                return Ok(ev);
            }
            if ek == 0 {
                slots[i] = (k, Compactor::IN_PROGRESS);
                self.len += 1;
                return Err((i, cap));
            }
            i = (i + 1) & mask;
        }
    }
}

/// Open-addressed hash table for `max_sharing` deduplication of 8-byte-aligned compacted objects.
struct SharedMap {
    /// Packed `(hash_hi32 << 32) | (byte_offset >> 3)`, with `0` marking an empty slot.
    /// Every compacted object starts at `byte_offset >= FIRST_OBJ > 0` on an 8-byte boundary,
    /// so non-empty slots are always non-zero even when `hash_hi32 == 0`.
    /// The top `log2(cap)` bits index the table and the remaining `32 - log2(cap)` bits filter byte compares.
    slots: Vec<u64>,
    len: usize,
    shift: u32,
}

impl SharedMap {
    const HASH_MASK: u64 = 0xffff_ffff_0000_0000;

    fn new() -> Self {
        let cap = 2048usize;
        Self {
            slots: vec![0; cap],
            len: 0,
            shift: 64 - cap.trailing_zeros(),
        }
    }

    #[inline(always)]
    fn hash_hi(words: &[u64]) -> u64 {
        let mut h: u64 = 0x517c_c1b7_2722_0a95;
        for &w in words {
            h = h.wrapping_add(w).wrapping_mul(0xf135_7aea_2e62_a9c5);
        }
        (h ^ (h >> 32)).wrapping_mul(0x9e37_79b9_7f4a_7c15) & Self::HASH_MASK
    }

    #[cold]
    #[inline(never)]
    fn grow(&mut self) {
        let new_cap = self.slots.len() * 2;
        let new_mask = new_cap - 1;
        let new_shift = 64 - new_cap.trailing_zeros();
        assert!(new_shift >= 32, "SharedMap exceeded 2^32 slots");
        let mut new_slots = vec![0u64; new_cap];
        for &slot in &self.slots {
            if slot != 0 {
                let mut i = (slot >> new_shift) as usize;
                while new_slots[i] != 0 {
                    i = (i + 1) & new_mask;
                }
                new_slots[i] = slot;
            }
        }
        self.slots = new_slots;
        self.shift = new_shift;
    }

    #[inline(always)]
    fn intern(&mut self, out: &mut Vec<u8>, words: &[u64], word_bytes: &[u8]) -> Result<usize, Error> {
        let h_hi = Self::hash_hi(words);
        if (self.len + 1) * 3 > self.slots.len() * 2 {
            self.grow();
        }
        let slots = self.slots.as_mut_slice();
        let mask = slots.len() - 1;
        let mut i = (h_hi >> self.shift) as usize;
        loop {
            let slot = slots[i];
            if slot == 0 {
                let off = out.len();
                debug_assert!(off >= FIRST_OBJ && off % 8 == 0);
                let off_w = u32::try_from(off >> 3).map_err(|_| Error::Format("a part of 32 GiB or more".into()))?;
                out.extend_from_slice(word_bytes);
                slots[i] = h_hi | (off_w as u64);
                self.len += 1;
                return Ok(off);
            }
            if (slot & Self::HASH_MASK) == h_hi {
                let soff = ((slot as u32) as usize) << 3;
                if let Some(cand) = out.get(soff..soff + word_bytes.len())
                    && cand == word_bytes
                {
                    return Ok(soff);
                }
            }
            i = (i + 1) & mask;
        }
    }
}

/// Lean's `object_compactor`: the parts it saves form one image at its base address, each part a file of its own
/// beginning at a 64 KiB boundary, so a later part points into earlier ones; objects in its dependency regions are not
/// written but pointed to at their base addresses.
pub struct Compactor {
    base: usize,
    /// The image's size so far.
    size: usize,
    /// The image address of each object written so far (an external maps to its replacement's address,
    /// or to the odd scalar word when replaced by a scalar).
    at: AddrMap,
    deps: Vec<Region>,
    /// Bounding address range `[deps_min, deps_min + deps_span)` covering all `deps`, for O(1) negative filtering.
    deps_min: usize,
    deps_span: usize,
    /// The objects written for externals, kept so that their addresses keep standing for them.
    replacements: Vec<crate::obj::Obj>,
}

const PART_ALIGN: usize = 1 << 16;

impl Compactor {
    pub fn new(base: usize, deps: Vec<Region>) -> Compactor {
        let (deps_min, deps_span) = if deps.is_empty() {
            (0, 0)
        } else {
            let min = deps.iter().map(|d| d.begin).min().unwrap_or(0);
            let max = deps.iter().map(|d| d.begin.saturating_add(d.size)).max().unwrap_or(min);
            (min, max - min)
        };
        Compactor { base, size: 0, at: AddrMap::new(), deps, deps_min, deps_span, replacements: Vec::new() }
    }

    /// Sentinel stored in `self.at` while an object's children are on the traversal stack (cycle detection).
    /// Even and not 8-byte aligned, so it cannot collide with any aligned pointer or any odd tagged scalar.
    const IN_PROGRESS: usize = 2;

    /// The dependency's base-relative address for object address `a`, when `a` lies in one of `self.deps`.
    #[inline(always)]
    fn dep_addr(&self, a: usize) -> Option<usize> {
        if a.wrapping_sub(self.deps_min) < self.deps_span {
            self.deps.iter().find(|d| a >= d.begin && a < d.begin + d.size).map(|d| d.base + (a - d.begin))
        } else {
            None
        }
    }

    /// Write the next part to `path` ([`Compactor::compact`]).
    pub fn save<'n>(&mut self, path: &std::path::Path, root: crate::obj::Ref<'_>, external: &mut dyn FnMut(crate::obj::Ref<'_>) -> Result<crate::obj::Obj, String>,
                closure_name: Option<&mut dyn FnMut(usize) -> crate::obj::Ref<'n>>) -> Result<(), Error> {
        let mut names = closure_name.map(|f| move |i: usize| std::ptr::with_exposed_provenance_mut(f(i).addr()));
        let names = names.as_mut().map(|f| f as &mut dyn FnMut(usize) -> O);
        let part = self.compact(root, external, names).map_err(|e| match e {
            Error::Format(e) => Error::Format(format!("{}: {e}", path.display())),
            e => e,
        })?;
        let temp = path.with_extension(format!("tmp{}", std::process::id()));
        let mut file = File::options().write(true).create(true).truncate(true).open(&temp)?;
        file.write_all(&part.bytes)?;
        std::fs::rename(&temp, path)?;
        Ok(())
    }

    /// The objects reachable from `root` not written before, as the next part: each object once, and byte-equal objects
    /// once (max sharing), persistent, arrays and strings without spare capacity, big numbers in GMP's layout, thunks and tasks by their
    /// values, as Lean's `object_compactor` writes them. An external object is written as the owned object `external`
    /// gives for it, retained until serialization finishes. Unforced thunks are not data and fail; so do closures unless
    /// `closure_name` gives the name of a closure's function (borrowed), which the image then holds in its place
    /// ([`CLOSURE_VERSION`]).
    pub fn compact(&mut self, root: crate::obj::Ref<'_>, external: &mut dyn FnMut(crate::obj::Ref<'_>) -> Result<crate::obj::Obj, String>,
                   mut closure_name: Option<&mut dyn FnMut(usize) -> O>) -> Result<Compacted, Error> {
        enum FrameKind {
            Ctor { n: usize, size: usize },
            Array { n: usize },
            Ref { off: usize },
            ThunkTask,
            Closure { fixed: usize, arity: u16, fun_name: O },
            Alias,
        }
        struct Frame {
            o: O,
            tag: u8,
            kind: FrameKind,
            next: usize,
            vals_start: usize,
            at_slot: usize,
            at_cap: usize,
        }

        let root: O = std::ptr::with_exposed_provenance_mut(root.addr());
        let fail = Error::Format;
        let start = self.size.div_ceil(PART_ALIGN) * PART_ALIGN;
        let part_base = self.base + start;
        let mut replaced: Vec<crate::obj::Obj> = Vec::new();
        let mut ref_values: Vec<crate::obj::Obj> = Vec::new();
        let mut shared = SharedMap::new();
        let mut out = Vec::with_capacity(16384);
        out.resize(FIRST_OBJ, 0);
        let mut has_closures = false;
        let mut has_mutable_cells = false;
        let mut frames: Vec<Frame> = Vec::with_capacity(64);
        let mut vals: Vec<u64> = Vec::with_capacity(256);
        let mut scratch: Vec<u64> = Vec::with_capacity(64);
        let mut buf: [u64; 16] = [0; 16];

        #[inline(always)]
        fn pack_header(cs_sz: u16, other: u8, tag: u8) -> u64 {
            ((cs_sz as u64) << 32) | ((other as u64) << 48) | ((tag as u64) << 56)
        }

        // `cur` is the next non-scalar object to process, and `cur_slot` is `Some((slot, cap))` if Step B already
        // inserted `(cur, IN_PROGRESS)` in `self.at`, or `None` if `cur` has not yet been checked in `self.at`.
        let mut cur: O = root;
        let mut cur_slot: Option<(usize, usize)> = None;
        let root_ptr: u64 = unsafe {
            'outer: loop {
                // Step A: resolve `cur` to a compacted address or push a frame for its children.
                let mut resolved_opt: Option<u64> = None;
                'step_a: {
                    if is_scalar(cur) {
                        resolved_opt = Some(cur as u64);
                        break 'step_a;
                    }
                    let o = cur;
                    let a = o as usize;
                    let (at_slot, at_cap) = match cur_slot.take() {
                        Some(sc) => sc,
                        None => {
                            if let Some(x) = self.dep_addr(a) {
                                resolved_opt = Some(x as u64);
                                break 'step_a;
                            }
                            match self.at.get_or_insert_in_progress(a) {
                                Ok(x) => {
                                    if x == Self::IN_PROGRESS {
                                        return Err(fail("a cycle of objects not through a reference".into()));
                                    }
                                    resolved_opt = Some(x as u64);
                                    break 'step_a;
                                }
                                Err(sc) => sc,
                            }
                        }
                    };
                    let t = tag(o);
                    match t {
                        _ if t <= MAX_CTOR_TAG => {
                            let n = (*o).other as usize;
                            let size = (*o).size() as usize;
                            if n == 0 {
                                let wlen = (size + 7) >> 3;
                                let words: &mut [u64] = if wlen <= buf.len() {
                                    &mut buf[..wlen]
                                } else {
                                    scratch.resize(wlen, 0);
                                    &mut scratch[..wlen]
                                };
                                words[0] = pack_header(size as u16, 0, t);
                                if size > 8 {
                                    words[wlen - 1] = 0;
                                    let dst = words.as_mut_ptr().cast::<u8>().add(8);
                                    std::ptr::copy_nonoverlapping(o.cast::<u8>().add(8), dst, size - 8);
                                }
                                let bytes = std::slice::from_raw_parts(words.as_ptr().cast::<u8>(), wlen * 8);
                                let off = shared.intern(&mut out, words, bytes)?;
                                let addr = part_base + off;
                                self.at.update_slot(at_slot, at_cap, a, addr);
                                resolved_opt = Some(addr as u64);
                                break 'step_a;
                            }
                            let vals_start = vals.len();
                            vals.resize(vals_start + n, 0);
                            frames.push(Frame { o, tag: t, kind: FrameKind::Ctor { n, size }, next: n, vals_start, at_slot, at_cap });
                        }
                        ARRAY => {
                            let n = Ref::from_word(o as u64).array_size();
                            if n == 0 {
                                buf[0] = pack_header(0, 0, ARRAY);
                                buf[1] = 0;
                                buf[2] = 0;
                                let bytes = std::slice::from_raw_parts(buf.as_ptr().cast::<u8>(), 24);
                                let off = shared.intern(&mut out, &buf[..3], bytes)?;
                                let addr = part_base + off;
                                self.at.update_slot(at_slot, at_cap, a, addr);
                                resolved_opt = Some(addr as u64);
                                break 'step_a;
                            }
                            let vals_start = vals.len();
                            vals.resize(vals_start + n, 0);
                            frames.push(Frame { o, tag: t, kind: FrameKind::Array { n }, next: n, vals_start, at_slot, at_cap });
                        }
                        STRING => {
                            let r_o = Ref::from_word(o as u64);
                            let n = r_o.bytes().len() + 1;
                            let size = 32 + n;
                            let wlen = (size + 7) >> 3;
                            let words: &mut [u64] = if wlen <= buf.len() {
                                &mut buf[..wlen]
                            } else {
                                scratch.resize(wlen, 0);
                                &mut scratch[..wlen]
                            };
                            words[0] = pack_header(0, 0, STRING);
                            words[1] = n as u64;
                            words[2] = n as u64;
                            words[3] = r_o.str_char_count() as u64;
                            words[wlen - 1] = 0;
                            if n > 0 {
                                let dst = words.as_mut_ptr().cast::<u8>().add(32);
                                std::ptr::copy_nonoverlapping(o.cast::<u8>().add(32), dst, n);
                            }
                            let bytes = std::slice::from_raw_parts(words.as_ptr().cast::<u8>(), wlen * 8);
                            let off = shared.intern(&mut out, words, bytes)?;
                            let addr = part_base + off;
                            self.at.update_slot(at_slot, at_cap, a, addr);
                            resolved_opt = Some(addr as u64);
                            break 'step_a;
                        }
                        SCALAR_ARRAY => {
                            let r_o = Ref::from_word(o as u64);
                            let n = r_o.array_size();
                            let nbytes = r_o.scalar_array().1.len();
                            let size = 24 + nbytes;
                            let wlen = (size + 7) >> 3;
                            let words: &mut [u64] = if wlen <= buf.len() {
                                &mut buf[..wlen]
                            } else {
                                scratch.resize(wlen, 0);
                                &mut scratch[..wlen]
                            };
                            words[0] = pack_header(0, (*o).other, SCALAR_ARRAY);
                            words[1] = n as u64;
                            words[2] = n as u64;
                            words[wlen - 1] = 0;
                            if nbytes > 0 {
                                let dst = words.as_mut_ptr().cast::<u8>().add(24);
                                std::ptr::copy_nonoverlapping(o.cast::<u8>().add(24), dst, nbytes);
                            }
                            let bytes = std::slice::from_raw_parts(words.as_ptr().cast::<u8>(), wlen * 8);
                            let off = shared.intern(&mut out, words, bytes)?;
                            let addr = part_base + off;
                            self.at.update_slot(at_slot, at_cap, a, addr);
                            resolved_opt = Some(addr as u64);
                            break 'step_a;
                        }
                        MPZ => {
                            let v = Ref::from_word(o as u64).big_number().expect("a big number");
                            let limbs = mpz_limbs(&v);
                            let size = 24 + 8 * limbs.len();
                            let padded = (size + 7) & !7;
                            let off = out.len();
                            out.resize(off + padded, 0);
                            let b = &mut out[off..off + padded];
                            b[7] = MPZ;
                            let n = limbs.len() as i32;
                            b[8..12].copy_from_slice(&n.to_le_bytes());
                            let signed = if v.sign() == num_bigint::Sign::Minus { -n } else { n };
                            b[12..16].copy_from_slice(&signed.to_le_bytes());
                            b[16..24].copy_from_slice(&((part_base + off + 24) as u64).to_le_bytes());
                            for (i, l) in limbs.iter().enumerate() {
                                b[24 + 8 * i..32 + 8 * i].copy_from_slice(&l.to_le_bytes());
                            }
                            let addr = part_base + off;
                            self.at.update_slot(at_slot, at_cap, a, addr);
                            resolved_opt = Some(addr as u64);
                            break 'step_a;
                        }
                        THUNK | TASK | REF => {
                            has_mutable_cells = true;
                            let r_o = Ref::from_word(o as u64);
                            let v = if t == REF && r_o.is_shared_cell() {
                                let value = r_o.read_ref_cell(false);
                                let raw: O = std::ptr::with_exposed_provenance_mut(value.borrow().addr());
                                ref_values.push(value);
                                raw
                            } else if t == THUNK {
                                r_o.thunk_value_ref().map_or(std::ptr::null_mut(), |v| std::ptr::with_exposed_provenance_mut(v.addr()))
                            } else if t == TASK {
                                r_o.task_result().map_or(std::ptr::null_mut(), |v| std::ptr::with_exposed_provenance_mut(v.addr()))
                            } else {
                                std::ptr::with_exposed_provenance_mut(r_o.local_ref_borrow().addr())
                            };
                            if v.is_null() {
                                return Err(fail("an unforced thunk".into()));
                            }
                            let vals_start = vals.len();
                            vals.push(0);
                            if t == REF {
                                let ref_off = out.len();
                                let addr = part_base + ref_off;
                                self.at.update_slot(at_slot, at_cap, a, addr);
                                // Publish the cell's address to any enclosing external aliases before walking its value,
                                // so cycles from the cell back through those externals resolve to this `Ref`.
                                for f in frames.iter().rev() {
                                    if !matches!(f.kind, FrameKind::Alias) {
                                        break;
                                    }
                                    self.at.update_slot(f.at_slot, f.at_cap, f.o as usize, addr);
                                }
                                out.resize(ref_off + 16, 0);
                                frames.push(Frame { o, tag: t, kind: FrameKind::Ref { off: ref_off }, next: 0, vals_start, at_slot: 0, at_cap: 0 });
                            } else {
                                frames.push(Frame { o, tag: t, kind: FrameKind::ThunkTask, next: 0, vals_start, at_slot, at_cap });
                            }
                            cur = v;
                            continue 'outer;
                        }
                        EXTERNAL => {
                            let r_obj = external(crate::obj::Ref::from_word(o as u64)).map_err(fail)?;
                            let r: O = std::ptr::with_exposed_provenance_mut(r_obj.borrow().addr());
                            replaced.push(r_obj);
                            if is_scalar(r) {
                                self.at.update_slot(at_slot, at_cap, a, r as usize);
                                resolved_opt = Some(r as u64);
                                break 'step_a;
                            }
                            let ra = r as usize;
                            if let Some(x) = self.dep_addr(ra) {
                                self.at.update_slot(at_slot, at_cap, a, x);
                                resolved_opt = Some(x as u64);
                                break 'step_a;
                            }
                            match self.at.get_or_insert_in_progress(ra) {
                                Ok(x) => {
                                    if x == Self::IN_PROGRESS {
                                        return Err(fail("a cycle of objects not through a reference".into()));
                                    }
                                    self.at.update_slot(at_slot, at_cap, a, x);
                                    resolved_opt = Some(x as u64);
                                    break 'step_a;
                                }
                                Err(r_slot) => {
                                    let vals_start = vals.len();
                                    vals.push(0);
                                    frames.push(Frame { o, tag: t, kind: FrameKind::Alias, next: 0, vals_start, at_slot, at_cap });
                                    cur = r;
                                    cur_slot = Some(r_slot);
                                    continue 'outer;
                                }
                            }
                        }
                        CLOSURE => {
                            let Some(name_of) = closure_name.as_mut() else {
                                return Err(fail("a closure".into()));
                            };
                            let fun_name = name_of(closure_fun(o));
                            has_closures = true;
                            let fixed = closure_fixed(o);
                            let arity = closure_arity(o) as u16;
                            let vals_start = vals.len();
                            vals.resize(vals_start + fixed + 1, 0);
                            frames.push(Frame {
                                o,
                                tag: t,
                                kind: FrameKind::Closure { fixed, arity, fun_name },
                                next: fixed + 1,
                                vals_start,
                                at_slot,
                                at_cap,
                            });
                        }
                        _ => return Err(fail(format!("an object with tag {t}"))),
                    }
                }

                // Step B: unified advance & finish loop.
                loop {
                    if let Some(val) = resolved_opt.take() {
                        let Some(parent) = frames.last_mut() else {
                            break 'outer val;
                        };
                        vals[parent.vals_start + parent.next] = val;
                    }
                    let parent = frames.last_mut().unwrap();
                    let mut descended = false;
                    while parent.next > 0 {
                        parent.next -= 1;
                        let idx = parent.next;
                        let c = match parent.kind {
                            FrameKind::Ctor { .. } => *(parent.o as *const O).add(1 + idx),
                            FrameKind::Array { .. } => std::ptr::with_exposed_provenance_mut(Ref::from_word(parent.o as u64).array_get(idx).addr()),
                            FrameKind::Closure { fun_name, .. } => {
                                if idx == 0 { fun_name } else { *closure_args(parent.o).add(idx - 1) }
                            }
                            FrameKind::Ref { .. } | FrameKind::ThunkTask | FrameKind::Alias => unreachable!(),
                        };
                        if is_scalar(c) {
                            vals[parent.vals_start + idx] = c as u64;
                            continue;
                        }
                        let ca = c as usize;
                        if let Some(x) = self.dep_addr(ca) {
                            vals[parent.vals_start + idx] = x as u64;
                            continue;
                        }
                        // Probe `self.at` before dereferencing `*c` so shared children avoid reading `(*c).tag`.
                        match self.at.get_or_insert_in_progress(ca) {
                            Ok(x) => {
                                if x == Self::IN_PROGRESS {
                                    return Err(fail("a cycle of objects not through a reference".into()));
                                }
                                vals[parent.vals_start + idx] = x as u64;
                                continue;
                            }
                            Err(slot_cap) => {
                                cur = c;
                                cur_slot = Some(slot_cap);
                                descended = true;
                                break;
                            }
                        }
                    }
                    if descended {
                        continue 'outer;
                    }
                    let f = frames.pop().unwrap();
                    let child_vals = &vals[f.vals_start..];
                    let res = match f.kind {
                        FrameKind::Ctor { n, size } => {
                            let wlen = (size + 7) >> 3;
                            let words: &mut [u64] = if wlen <= buf.len() {
                                &mut buf[..wlen]
                            } else {
                                scratch.resize(wlen, 0);
                                &mut scratch[..wlen]
                            };
                            words[0] = pack_header(size as u16, n as u8, f.tag);
                            words[1..1 + n].copy_from_slice(&child_vals[..n]);
                            let scalar = 8 + 8 * n;
                            if size > scalar {
                                words[wlen - 1] = 0;
                                let dst = words.as_mut_ptr().cast::<u8>().add(scalar);
                                std::ptr::copy_nonoverlapping(f.o.cast::<u8>().add(scalar), dst, size - scalar);
                            }
                            let bytes = std::slice::from_raw_parts(words.as_ptr().cast::<u8>(), wlen * 8);
                            let off = shared.intern(&mut out, words, bytes)?;
                            let addr = part_base + off;
                            self.at.update_slot(f.at_slot, f.at_cap, f.o as usize, addr);
                            addr as u64
                        }
                        FrameKind::Array { n } => {
                            let wlen = 3 + n;
                            let words: &mut [u64] = if wlen <= buf.len() {
                                &mut buf[..wlen]
                            } else {
                                scratch.resize(wlen, 0);
                                &mut scratch[..wlen]
                            };
                            words[0] = pack_header(0, 0, ARRAY);
                            words[1] = n as u64;
                            words[2] = n as u64;
                            words[3..3 + n].copy_from_slice(&child_vals[..n]);
                            let bytes = std::slice::from_raw_parts(words.as_ptr().cast::<u8>(), wlen * 8);
                            let off = shared.intern(&mut out, words, bytes)?;
                            let addr = part_base + off;
                            self.at.update_slot(f.at_slot, f.at_cap, f.o as usize, addr);
                            addr as u64
                        }
                        FrameKind::Ref { off } => {
                            let p = child_vals[0];
                            let b = &mut out[off..off + 16];
                            b[4..6].copy_from_slice(&16u16.to_le_bytes());
                            b[6] = 0;
                            b[7] = REF;
                            b[8..16].copy_from_slice(&p.to_le_bytes());
                            (part_base + off) as u64
                        }
                        FrameKind::ThunkTask => {
                            buf[0] = pack_header(24, 0, f.tag);
                            buf[1] = child_vals[0];
                            buf[2] = 0;
                            let bytes = std::slice::from_raw_parts(buf.as_ptr().cast::<u8>(), 24);
                            let off = shared.intern(&mut out, &buf[..3], bytes)?;
                            let addr = part_base + off;
                            self.at.update_slot(f.at_slot, f.at_cap, f.o as usize, addr);
                            addr as u64
                        }
                        FrameKind::Closure { fixed, arity, .. } => {
                            let wlen = 3 + fixed;
                            let words: &mut [u64] = if wlen <= buf.len() {
                                &mut buf[..wlen]
                            } else {
                                scratch.resize(wlen, 0);
                                &mut scratch[..wlen]
                            };
                            words[0] = pack_header(0, 0, CLOSURE);
                            words[1] = child_vals[0];
                            words[2] = (arity as u64) | ((fixed as u64) << 16);
                            words[3..3 + fixed].copy_from_slice(&child_vals[1..1 + fixed]);
                            let bytes = std::slice::from_raw_parts(words.as_ptr().cast::<u8>(), wlen * 8);
                            let off = shared.intern(&mut out, words, bytes)?;
                            let addr = part_base + off;
                            self.at.update_slot(f.at_slot, f.at_cap, f.o as usize, addr);
                            addr as u64
                        }
                        FrameKind::Alias => {
                            let val = child_vals[0];
                            self.at.update_slot(f.at_slot, f.at_cap, f.o as usize, val as usize);
                            val
                        }
                    };
                    vals.truncate(f.vals_start);
                    resolved_opt = Some(res);
                }
            }
        };
        let data_size = out.len() - DATA_OFFSET;
        out[..5].copy_from_slice(b"olean");
        out[5] = if has_closures { CLOSURE_VERSION } else { OLEAN_VERSION };
        out[7..7 + LEAN_VERSION.len()].copy_from_slice(LEAN_VERSION.as_bytes());
        let gh = LEAN_GITHASH.as_bytes();
        out[40..40 + gh.len().min(40)].copy_from_slice(&gh[..gh.len().min(40)]);
        out[80..88].copy_from_slice(&part_base.to_le_bytes());
        out[HEADER..DATA_OFFSET].copy_from_slice(&data_size.to_le_bytes());
        out[DATA_OFFSET..FIRST_OBJ].copy_from_slice(&root_ptr.to_le_bytes());
        // v4 trailer: `num_closure_offsets: u32 = 0`, `num_libs: u32 = 0`.
        out.extend_from_slice(&[0u8; 8]);
        let end = out.len();
        self.replacements.extend(replaced);
        self.replacements.extend(ref_values);
        self.size = start + end;
        Ok(Compacted { bytes: out, has_mutable_cells })
    }
}

/// The 64-bit limbs of `v`'s magnitude, least significant first.
fn mpz_limbs(v: &num_bigint::BigInt) -> Vec<u64> {
    v.magnitude().to_u64_digits()
}

/// `ModuleData`'s fields:`imports`, `constNames`, `constants`, `extraConstNames`, `entries`, `constTrie?`,
/// `extraConstTrie?`, then the scalar `isModule`.
pub mod module_data {
    pub const IMPORTS: usize = 0;
    pub const CONST_NAMES: usize = 1;
    pub const CONSTANTS: usize = 2;
    pub const EXTRA_CONST_NAMES: usize = 3;
    pub const ENTRIES: usize = 4;
    pub const CONST_TRIE: usize = 5;
    pub const EXTRA_CONST_TRIE: usize = 6;
}

/// Compute a canonical BLAKE3 hash of the exported (`.olean`, level 0) slice of a compacted
/// `(exported, server, private)` entries region without running a second compaction pass.
///
/// Filters out any extension named `skip_ext` and any extension with an empty entries array, sorts
/// the surviving `(ext_name, entries)` pairs by extension name, and streams every reachable object
/// in canonical preorder with dense DAG back-reference IDs (independent of `part_base`, extension
/// order, and `server`/`private` siblings, since `Compactor` structurally deduplicates all
/// non-`MPZ`/non-`REF` objects via `SharedMap`).
///
/// Returns `Ok(None)` when the exported slice has no surviving non-empty extensions.
pub fn hash_exported_entries(bytes: &[u8], skip_ext: &str) -> Result<Option<[u8; 32]>, Error> {
    let fail = |msg: &str| Error::Format(msg.to_owned());
    let read_u64 = |off: usize| -> Result<u64, Error> {
        let slice = bytes.get(off..off + 8).ok_or_else(|| fail("truncated compacted region"))?;
        Ok(u64::from_le_bytes(slice.try_into().expect("8 bytes")))
    };
    let read_u16 = |off: usize| -> Result<u16, Error> {
        let slice = bytes.get(off..off + 2).ok_or_else(|| fail("truncated compacted header"))?;
        Ok(u16::from_le_bytes(slice.try_into().expect("2 bytes")))
    };
    let read_i32 = |off: usize| -> Result<i32, Error> {
        let slice = bytes.get(off..off + 4).ok_or_else(|| fail("truncated compacted mpz"))?;
        Ok(i32::from_le_bytes(slice.try_into().expect("4 bytes")))
    };

    if bytes.len() < FIRST_OBJ {
        return Err(fail("compacted region smaller than header"));
    }
    let part_base = read_u64(80)? as usize;
    let root_word = read_u64(DATA_OFFSET)?;

    let resolve_off = |w: u64| -> Result<usize, Error> {
        if w & 1 == 1 {
            return Err(fail("expected heap object, found scalar"));
        }
        let off = (w as usize)
            .checked_sub(part_base)
            .ok_or_else(|| fail("pointer below part_base"))?;
        if off < FIRST_OBJ || off % 8 != 0 || off + 8 > bytes.len() {
            return Err(fail("pointer outside compacted region"));
        }
        Ok(off)
    };

    let decode_str = |w: u64| -> Result<&str, Error> {
        let off = resolve_off(w)?;
        if bytes[off + 7] != STRING {
            return Err(fail("expected string object"));
        }
        let n = read_u64(off + 8)? as usize;
        if n == 0 {
            return Err(fail("empty NUL-less string"));
        }
        let slice = bytes
            .get(off + 32..off + 32 + n - 1)
            .ok_or_else(|| fail("truncated string payload"))?;
        std::str::from_utf8(slice).map_err(|_| fail("invalid utf-8 in extension name"))
    };

    let decode_name = |mut w: u64| -> Result<String, Error> {
        enum Comp<'a> {
            Str(&'a str),
            Num(String),
        }
        let mut parts: Vec<Comp<'_>> = Vec::with_capacity(8);
        let mut depth = 0usize;
        while w & 1 == 0 {
            depth += 1;
            if depth > 4096 {
                return Err(fail("name depth limit exceeded"));
            }
            let off = resolve_off(w)?;
            let tag = bytes[off + 7];
            let other = bytes[off + 6];
            if other < 2 {
                return Err(fail("malformed Name ctor"));
            }
            let pre = read_u64(off + 8)?;
            let arg = read_u64(off + 16)?;
            match tag {
                1 => parts.push(Comp::Str(decode_str(arg)?)),
                2 => {
                    if arg & 1 == 1 {
                        parts.push(Comp::Num((arg >> 1).to_string()));
                    } else {
                        let moff = resolve_off(arg)?;
                        if bytes[moff + 7] != MPZ {
                            return Err(fail("expected MPZ in Name.num"));
                        }
                        let signed = read_i32(moff + 12)?;
                        let nlimbs = signed.unsigned_abs() as usize;
                        let mut limbs = Vec::with_capacity(nlimbs);
                        for i in 0..nlimbs {
                            limbs.push(read_u64(moff + 24 + 8 * i)?);
                        }
                        let sign = if signed < 0 {
                            num_bigint::Sign::Minus
                        } else if nlimbs == 0 {
                            num_bigint::Sign::NoSign
                        } else {
                            num_bigint::Sign::Plus
                        };
                        let big = num_bigint::BigInt::from_slice(
                            sign,
                            &limbs
                                .iter()
                                .flat_map(|&l| [l as u32, (l >> 32) as u32])
                                .collect::<Vec<u32>>(),
                        );
                        parts.push(Comp::Num(big.to_string()));
                    }
                }
                _ => return Err(fail("unexpected Name ctor tag")),
            }
            w = pre;
        }
        if parts.is_empty() {
            return Ok("[anonymous]".to_owned());
        }
        let mut out = String::new();
        for (i, part) in parts.into_iter().rev().enumerate() {
            if i != 0 {
                out.push('.');
            }
            match part {
                Comp::Str(s) => out.push_str(s),
                Comp::Num(s) => out.push_str(&s),
            }
        }
        Ok(out)
    };

    let root_off = resolve_off(root_word)?;
    if bytes[root_off + 7] > MAX_CTOR_TAG || bytes[root_off + 6] < 1 {
        return Err(fail("compacted entries root is not a ctor"));
    }
    let exported_word = read_u64(root_off + 8)?;
    let exported_off = resolve_off(exported_word)?;
    if bytes[exported_off + 7] != ARRAY {
        return Err(fail("exported entries slice is not an array"));
    }
    let n = read_u64(exported_off + 8)? as usize;
    if n == 0 {
        return Ok(None);
    }

    let mut pairs: Vec<(String, u64)> = Vec::with_capacity(n);
    for k in 0..n {
        let pair_word = read_u64(exported_off + 24 + 8 * k)?;
        let pair_off = resolve_off(pair_word)?;
        if bytes[pair_off + 7] > MAX_CTOR_TAG || bytes[pair_off + 6] < 2 {
            return Err(fail("exported extension entry is not a pair"));
        }
        let entries_arr_word = read_u64(pair_off + 16)?;
        let entries_arr_off = resolve_off(entries_arr_word)?;
        if bytes[entries_arr_off + 7] != ARRAY {
            return Err(fail("exported extension entries is not an array"));
        }
        if read_u64(entries_arr_off + 8)? == 0 {
            continue;
        }
        let ext_name_word = read_u64(pair_off + 8)?;
        let ext_name = decode_name(ext_name_word)?;
        if ext_name == skip_ext {
            continue;
        }
        pairs.push((ext_name, pair_word));
    }
    if pairs.is_empty() {
        return Ok(None);
    }
    pairs.sort_by(|a, b| a.0.cmp(&b.0));

    static H_EXPORTED: std::sync::LazyLock<blake3::Hasher> =
        std::sync::LazyLock::new(|| blake3::Hasher::new_derive_key("leap exported entries v2"));
    let mut h = H_EXPORTED.clone();
    let mut hbuf: Vec<u8> = Vec::with_capacity(16384);
    #[inline(always)]
    fn push_bytes(h: &mut blake3::Hasher, buf: &mut Vec<u8>, data: &[u8]) {
        if buf.len() + data.len() > 8192 {
            if !buf.is_empty() {
                h.update(buf);
                buf.clear();
            }
            if data.len() >= 4096 {
                h.update(data);
                return;
            }
        }
        buf.extend_from_slice(data);
    }

    push_bytes(&mut h, &mut hbuf, &(pairs.len() as u64).to_le_bytes());

    // Direct 8-byte-aligned offset table (`0` = unvisited, `id + 1` = assigned canonical ID); zero-initialized
    // pages avoid hash-table probes and untouched pages stay unmapped.
    let mut visited: Vec<u32> = vec![0u32; (bytes.len() >> 3) + 1];
    let mut next_id: u32 = 0;
    let mut stack: Vec<u64> = Vec::with_capacity(256);

    for (_, pair_word) in pairs {
        stack.push(pair_word);
        while let Some(w) = stack.pop() {
            if w & 1 == 1 {
                let mut tmp = [0u8; 9];
                tmp[0] = 0;
                tmp[1..9].copy_from_slice(&w.to_le_bytes());
                push_bytes(&mut h, &mut hbuf, &tmp);
                continue;
            }
            let off = resolve_off(w)?;
            let tag = bytes[off + 7];
            if tag == MPZ {
                // `MPZ` objects are not interned by `SharedMap`; hash their value inline.
                let signed = read_i32(off + 12)?;
                let nlimbs = signed.unsigned_abs() as usize;
                let end = off
                    .checked_add(24)
                    .and_then(|p| p.checked_add(nlimbs.checked_mul(8)?))
                    .ok_or_else(|| fail("mpz overflow"))?;
                let payload = bytes.get(off + 24..end).ok_or_else(|| fail("truncated mpz limbs"))?;
                let mut hdr = [0u8; 6];
                hdr[0] = 2;
                hdr[1] = MPZ;
                hdr[2..6].copy_from_slice(&signed.to_le_bytes());
                push_bytes(&mut h, &mut hbuf, &hdr);
                push_bytes(&mut h, &mut hbuf, payload);
                continue;
            }
            let slot = &mut visited[off >> 3];
            let prev = *slot;
            if prev != 0 {
                let mut tmp = [0u8; 5];
                tmp[0] = 1;
                tmp[1..5].copy_from_slice(&(prev - 1).to_le_bytes());
                push_bytes(&mut h, &mut hbuf, &tmp);
                continue;
            }
            let id = next_id;
            next_id = next_id.wrapping_add(1);
            *slot = id.wrapping_add(1);

            let other = bytes[off + 6];
            if tag <= MAX_CTOR_TAG {
                let cs_sz = read_u16(off + 4)? as usize;
                let n_fields = other as usize;
                let scalar_start = 8 + 8 * n_fields;
                if cs_sz < scalar_start {
                    return Err(fail("ctor cs_sz smaller than fields"));
                }
                let scalar_len = cs_sz - scalar_start;
                let scalar_end = off.checked_add(cs_sz).ok_or_else(|| fail("ctor overflow"))?;
                let scalars = bytes
                    .get(off + scalar_start..scalar_end)
                    .ok_or_else(|| fail("truncated ctor scalars"))?;
                let mut hdr = [0u8; 7];
                hdr[0] = 2;
                hdr[1] = tag;
                hdr[2] = other;
                hdr[3..7].copy_from_slice(&(scalar_len as u32).to_le_bytes());
                push_bytes(&mut h, &mut hbuf, &hdr);
                if !scalars.is_empty() {
                    push_bytes(&mut h, &mut hbuf, scalars);
                }
                for i in (0..n_fields).rev() {
                    stack.push(read_u64(off + 8 + 8 * i)?);
                }
            } else {
                match tag {
                    ARRAY => {
                        let len = read_u64(off + 8)? as usize;
                        let mut hdr = [0u8; 10];
                        hdr[0] = 2;
                        hdr[1] = ARRAY;
                        hdr[2..10].copy_from_slice(&(len as u64).to_le_bytes());
                        push_bytes(&mut h, &mut hbuf, &hdr);
                        let data_end = off
                            .checked_add(24)
                            .and_then(|p| p.checked_add(len.checked_mul(8)?))
                            .ok_or_else(|| fail("array overflow"))?;
                        if data_end > bytes.len() {
                            return Err(fail("truncated array elements"));
                        }
                        for i in (0..len).rev() {
                            stack.push(read_u64(off + 24 + 8 * i)?);
                        }
                    }
                    SCALAR_ARRAY => {
                        let len = read_u64(off + 8)? as usize;
                        let nbytes = len.checked_mul(other as usize).ok_or_else(|| fail("scalar array overflow"))?;
                        let end = off.checked_add(24).and_then(|p| p.checked_add(nbytes)).ok_or_else(|| fail("scalar array end overflow"))?;
                        let payload = bytes.get(off + 24..end).ok_or_else(|| fail("truncated scalar array"))?;
                        let mut hdr = [0u8; 11];
                        hdr[0] = 2;
                        hdr[1] = SCALAR_ARRAY;
                        hdr[2] = other;
                        hdr[3..11].copy_from_slice(&(len as u64).to_le_bytes());
                        push_bytes(&mut h, &mut hbuf, &hdr);
                        push_bytes(&mut h, &mut hbuf, payload);
                    }
                    STRING => {
                        let len = read_u64(off + 8)? as usize;
                        let end = off.checked_add(32).and_then(|p| p.checked_add(len)).ok_or_else(|| fail("string overflow"))?;
                        let payload = bytes.get(off + 32..end).ok_or_else(|| fail("truncated string"))?;
                        let mut hdr = [0u8; 10];
                        hdr[0] = 2;
                        hdr[1] = STRING;
                        hdr[2..10].copy_from_slice(&(len as u64).to_le_bytes());
                        push_bytes(&mut h, &mut hbuf, &hdr);
                        push_bytes(&mut h, &mut hbuf, payload);
                    }
                    THUNK | TASK | REF => {
                        push_bytes(&mut h, &mut hbuf, &[2, tag]);
                        stack.push(read_u64(off + 8)?);
                    }
                    CLOSURE => {
                        let arity_fixed = read_u64(off + 16)?;
                        let fixed = ((arity_fixed >> 16) & 0xffff) as usize;
                        let data_end = off
                            .checked_add(24)
                            .and_then(|p| p.checked_add(fixed.checked_mul(8)?))
                            .ok_or_else(|| fail("closure overflow"))?;
                        if data_end > bytes.len() {
                            return Err(fail("truncated closure args"));
                        }
                        let mut hdr = [0u8; 10];
                        hdr[0] = 2;
                        hdr[1] = CLOSURE;
                        hdr[2..10].copy_from_slice(&arity_fixed.to_le_bytes());
                        push_bytes(&mut h, &mut hbuf, &hdr);
                        for i in (0..fixed).rev() {
                            stack.push(read_u64(off + 24 + 8 * i)?);
                        }
                        stack.push(read_u64(off + 8)?);
                    }
                    _ => return Err(Error::Format(format!("unexpected compacted tag {tag}"))),
                }
            }
        }
    }

    if !hbuf.is_empty() {
        h.update(&hbuf);
    }
    Ok(Some(*h.finalize().as_bytes()))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn unmap(r: Region) {
        crate::obj::unregister_immutable_range(r.begin, r.size);
        unsafe { libc::munmap(r.map_begin as *mut libc::c_void, r.map_len); }
    }

    #[test]
    fn external_replacements_are_released_after_success_and_errors() {
        let dir = std::env::temp_dir().join(format!("leap-region-replacements-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        for failure in 0..4 {
            let value = crate::obj::Obj::string("shared replacement");
            let first = crate::obj::Obj::external_word(7, 0);
            let second = crate::obj::Obj::external_word(7, 1);
            let mut fields = vec![first.clone(), first, second];
            if failure == 1 { fields.insert(0, crate::obj::Obj::closure_of(0, 1, Vec::new())); }
            let root = crate::obj::Obj::array(fields.into_iter());
            let path = if failure == 2 { dir.join("missing/entries") } else { dir.join("entries") };
            let mut calls = 0;
            let result = Compactor::new(0x5a5a_0000_0000, Vec::new()).save(&path, root.borrow(), &mut |_| {
                calls += 1;
                if failure == 3 && calls == 2 { return Err("external conversion".into()); }
                Ok(value.clone())
            }, None);
            assert_eq!(result.is_err(), failure != 0);
            assert_eq!(calls, 2, "each external is converted once");
            assert_eq!(value.borrow().ref_count(), 1, "the caller owns the only remaining reference");
            drop(root);
            drop(value);
        }
        std::fs::remove_dir_all(dir).unwrap();
    }

    #[test]
    fn image_identity_tracks_replaced_files_and_region_dependencies() {
        let dir = std::env::temp_dir().join(format!("leap-region-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let path = dir.join("fixture.olean");
        let mut bytes = vec![0; FIRST_OBJ + 8];
        bytes[..5].copy_from_slice(b"olean");
        bytes[5] = OLEAN_VERSION;
        bytes[7..7 + super::LEAN_VERSION.len()].copy_from_slice(super::LEAN_VERSION.as_bytes());
        bytes[HEADER..DATA_OFFSET].copy_from_slice(&8usize.to_le_bytes());
        bytes[DATA_OFFSET..FIRST_OBJ].copy_from_slice(&1usize.to_le_bytes());
        std::fs::write(&path, &bytes).unwrap();
        let time = path.metadata().unwrap().modified().unwrap();
        let old = read(&path, &[]).unwrap();
        bytes[15] = 1;
        let replacement = dir.join("replacement");
        std::fs::write(&replacement, bytes).unwrap();
        File::options().write(true).open(&replacement).unwrap().set_modified(time).unwrap();
        std::fs::rename(&replacement, &path).unwrap();
        let new = read(&path, &[]).unwrap();
        let again = read(&path, &[]).unwrap();
        let dependent = read(&path, &[old]).unwrap();
        assert_eq!(old.root, bx(0));
        assert_ne!(old.fingerprint, new.fingerprint);
        assert_eq!(new.fingerprint, again.fingerprint);
        assert_ne!(new.fingerprint, dependent.fingerprint);
        for region in [old, new, again, dependent] {
            unmap(region);
        }
        std::fs::remove_dir_all(dir).unwrap();
    }

    #[test]
    fn written_region_reads_back() {
        let dir = std::env::temp_dir().join(format!("leap-region-write-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let path = dir.join("entries.olean");
        let s = Obj::string("entry");
        let big = Obj::<crate::containers::Int>::of_int(num_bigint::BigInt::from(-1) << 100).erase();
        let ext = Obj::external_word(7, 3);
        let arr = Obj::array([s.clone(), big, ext, Obj::scalar(5)].into_iter());
        let root = Obj::ctor(1, [arr, s], 0);
        let entries = compact(root.borrow(), 0x5a5a_0000_0000, &mut |o| Ok(if o.external_word().map(|(k, _)| k) == Some(7) { Obj::string("handle") } else { Obj::scalar(0) })).unwrap();
        // The region at a host-page boundary inside a larger file, as module artifacts hold it.
        let page = page_size();
        let mut file = vec![9u8; page];
        file.extend_from_slice(&entries.bytes);
        std::fs::write(&path, &file).unwrap();
        let content = *blake3::hash(&entries.bytes).as_bytes();
        let r = map_section(&path, &File::open(&path).unwrap(), page, entries.bytes.len(), &content).unwrap();
        assert_eq!(r.begin, r.map_begin);
        assert!(!holds_mutable_cells(&r));
        let root_rel = encode_ptr(&r, r.root).expect("encoded root");
        assert_eq!(decode_ptr(&r, root_rel), Some(r.root));
        assert_eq!(encode_ptr(&r, bx(5)), Some(bx(5) as usize));
        assert_eq!(decode_ptr(&r, bx(5) as usize), Some(bx(5)));
        let cached = CachedHeader { base: r.base, root_rel };
        // Displaced cached map (while `r` still occupies `r.base`) must relocate and match.
        let displaced = map_section_cached(&path, &File::open(&path).unwrap(), page, entries.bytes.len(), &content, Some(cached)).unwrap();
        assert_ne!(displaced.begin, displaced.base);
        assert_eq!(displaced.root().field(0).array_get(0).str(), "entry");
        let root = r.root();
        let a = root.field(0);
        assert_eq!(a.array_size(), 4);
        assert!(a.array_get(0).same(root.field(1)));
        assert_eq!(a.array_get(0).str(), "entry");
        assert_eq!(a.array_get(2).str(), "handle");
        assert_eq!(a.array_get(3).unbox(), 5);
        assert!(a.is_persistent());
        assert_eq!(a.array_get(1).big_number(), Some(num_bigint::BigInt::from(-1) << 100));
        unmap(displaced);
        unmap(r);
        // Un-displaced cached map after freeing `r.base` must map at `base` with exact root.
        let direct = map_section_cached(&path, &File::open(&path).unwrap(), page, entries.bytes.len(), &content, Some(cached)).unwrap();
        assert_eq!(direct.begin, direct.base);
        assert_eq!(direct.root, r.root);
        assert_eq!(direct.root().field(0).array_get(0).str(), "entry");
        unmap(direct);
        // An offset inside a host page still maps, file-backed, and relocates (8192 is one on larger pages than 4 KiB);
        // one that would misalign the region's words is refused. Both with and without a cached header.
        for offset in [8, 8192, 1, 4, page + 1] {
            let path = dir.join(format!("at-{offset}.olean"));
            let mut file = vec![9u8; offset];
            file.extend_from_slice(&entries.bytes);
            std::fs::write(&path, &file).unwrap();
            for cached in [None, Some(cached)] {
                let r = map_section_cached(&path, &File::open(&path).unwrap(), offset, entries.bytes.len(), &content, cached);
                if offset % 8 != 0 {
                    assert!(matches!(r, Err(Error::Format(_))), "offset {offset}");
                    continue;
                }
                let r = r.unwrap();
                assert_eq!(r.map_begin + offset % page, r.begin);
                assert_eq!(r.begin == r.base, offset % page == 0);
                assert_eq!(r.root().field(0).array_get(0).str(), "entry");
                unmap(r);
            }
        }
        std::fs::remove_dir_all(dir).unwrap();
    }

    #[test]
    fn compacted_references_publish_and_serialize_new_values() {
        let dir = std::env::temp_dir().join(format!("leap-region-ref-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let path = dir.join("ref.olean");
        let cell = Obj::new_cell(Obj::scalar(42));
        Compactor::new(0x5a5a_1000_0000, Vec::new()).save(&path, cell.borrow(), &mut |_| unreachable!(), None).unwrap();
        drop(cell);
        let initial = read(&path, &[]).unwrap();
        assert!(holds_mutable_cells(&initial));
        let mut ref_bytes = std::fs::read(&path).unwrap();
        assert!(prepare_packed_section(&mut ref_bytes, 0x5a5d_0000_0000).unwrap().is_none());
        let updated = dir.join("updated.olean");
        assert!(initial.root().is_shared_cell());
        assert_eq!(initial.root().read_ref_cell(true).borrow().unbox(), 42);
        initial.root().put_shared_ref(Obj::string("replacement"));
        Compactor::new(0x5a5a_2000_0000, Vec::new()).save(&updated, initial.root(), &mut |_| unreachable!(), None).unwrap();
        drop(initial.root().read_ref_cell(true));
        unmap(initial);
        let image = read(&updated, &[]).unwrap();
        assert_eq!(image.root().read_ref_cell(false).borrow().str(), "replacement");
        unmap(image);
        std::fs::remove_dir_all(dir).unwrap();
    }

    #[test]
    fn closures_are_written_with_their_functions_names() {
        let dir = std::env::temp_dir().join(format!("leap-region-closure-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let path = dir.join("closure.olean");
        let name = Obj::<crate::views::Name>::of_str("Test.addCaptured");
        let closure = Obj::closure_of(7, 3, vec![Obj::string("captured"), Obj::scalar(5)]);
        let refused = Compactor::new(0x5a5a_3000_0000, Vec::new()).save(&path, closure.borrow(), &mut |_| unreachable!(), None);
        assert!(refused.is_err());
        let mut name_of = |f: usize| { assert_eq!(f, 7); name.borrow().erase() };
        // Mapped elsewhere than its base, so that the closure's fields are relocated too.
        unsafe {
            let blocker = libc::mmap(0x5a5a_4000_0000 as *mut libc::c_void, 1 << 16, libc::PROT_NONE,
                libc::MAP_PRIVATE | libc::MAP_ANONYMOUS | libc::MAP_FIXED_NOREPLACE, -1, 0);
            Compactor::new(0x5a5a_4000_0000, Vec::new()).save(&path, closure.borrow(), &mut |_| unreachable!(), Some(&mut name_of)).unwrap();
            drop(closure);
            let image = read(&path, &[]).unwrap();
            assert_ne!(image.begin, image.base);
            assert_eq!(closures(&image), vec![image.root]);
            let c = image.root().closure().expect("a closure");
            assert_eq!((c.arity(), c.fixed()), (3, 2));
            let fn_name = Ref::from_word(closure_fun(image.root) as u64).downcast::<crate::views::Name>().unwrap();
            assert!(crate::name::eq(fn_name, name.borrow()));
            assert_eq!(c.arg(0).unwrap().str(), "captured");
            assert_eq!(c.arg(1).unwrap().unbox(), 5);
            unmap(image);
            libc::munmap(blocker, 1 << 16);
        }
        std::fs::remove_dir_all(dir).unwrap();
    }

    #[test]
    fn packed_sections_and_region_arena_relocate_immutable_regions() {
        let dir = std::env::temp_dir().join(format!("leap-region-pack-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let imm_path = dir.join("imm.olean");
        let pair = Obj::ctor(0, [Obj::string("hello packed"), Obj::string("world")], 0);
        Compactor::new(0x5a5b_1000_0000, Vec::new())
            .save(&imm_path, pair.borrow(), &mut |_| unreachable!(), None).unwrap();
        drop(pair);

        // Test prepare_packed_section + map_pack_readonly + packed_region
        let mut imm_bytes = std::fs::read(&imm_path).unwrap();
        let target_base = 0x5a5c_0000_0000usize;
        let (root_rel, _parts) = prepare_packed_section(&mut imm_bytes, target_base).unwrap().expect("immutable section");
        let pack_file_path = dir.join("single.pack");
        std::fs::write(&pack_file_path, &imm_bytes).unwrap();
        let pack_file = std::fs::File::open(&pack_file_path).unwrap();
        let mapped = map_pack_readonly(&pack_file, target_base, imm_bytes.len()).unwrap();
        assert_eq!(mapped.begin(), target_base);
        assert_eq!(mapped.size(), imm_bytes.len());
        let reg = packed_region(mapped.begin(), imm_bytes.len(), root_rel, &[1u8; 32]).unwrap();
        assert_eq!(reg.root().field(0).str(), "hello packed");
        assert_eq!(reg.root().field(1).str(), "world");
        mapped.release_pages();

        // Test RegionArena append_section
        let mut arena = RegionArena::open(&dir, 0x5a5e_0000_0000, 1 << 24).unwrap();
        let imm_f = std::fs::File::open(&imm_path).unwrap();
        let imm_len = imm_f.metadata().unwrap().len() as usize;
        let a_reg = arena.append_section(&imm_f, 0, imm_len, &[2u8; 32]).unwrap().expect("arena immutable");
        assert_eq!(a_reg.root().field(0).str(), "hello packed");
        assert_eq!(a_reg.root().field(1).str(), "world");

        // Test RegionArena::open_bytes + append_bytes + release_arena_slice
        let mut byte_arena = RegionArena::open_bytes(&dir, 0x5a5f_0000_0000, 1 << 24).unwrap();
        let slice = byte_arena.append_bytes(&imm_f, 0, imm_len).unwrap().expect("arena bytes");
        assert_eq!(slice.len(), imm_len);
        assert_eq!(&slice[..5], b"olean");
        release_arena_slice(slice);

        unsafe {
            crate::obj::unregister_immutable_range(mapped.begin(), imm_bytes.len());
            libc::munmap(mapped.begin() as *mut libc::c_void, imm_bytes.len());
            crate::obj::unregister_immutable_range(0x5a5e_0000_0000, 1 << 24);
            libc::munmap(0x5a5e_0000_0000 as *mut libc::c_void, 1 << 24);
            libc::munmap(0x5a5f_0000_0000 as *mut libc::c_void, 1 << 24);
        }
        std::fs::remove_dir_all(dir).unwrap();
    }

    #[test]
    fn hash_exported_entries_is_canonical_across_order_base_and_private_siblings() {
        let mk_name = |parts: &[&str]| -> Obj {
            let mut n = Obj::scalar(0);
            for &p in parts {
                n = Obj::ctor(1, [n, Obj::string(p)], 8);
            }
            n
        };
        let mk_skip_name = || -> Obj {
            let n = mk_name(&["_private", "Lean", "OriginalConstKind"]);
            let n = Obj::ctor(2, [n, Obj::scalar(0)], 8);
            Obj::ctor(1, [n, Obj::string("ext")], 8)
        };
        let mk_pair = |name: Obj, vals: Vec<Obj>| -> Obj {
            Obj::ctor(0, [name, Obj::array(vals.into_iter())], 0)
        };
        let mk_root = |exported: Vec<Obj>, server: Vec<Obj>, private: Vec<Obj>| -> Obj {
            Obj::ctor(0, [Obj::array(exported.into_iter()), Obj::array(server.into_iter()), Obj::array(private.into_iter())], 0)
        };

        let shared_val = Obj::ctor(1, [Obj::string("payload"), Obj::scalar(42)], 0);
        let ext_a = || mk_pair(mk_name(&["Lean", "extA"]), vec![shared_val.clone(), Obj::big_int(num_bigint::BigInt::from(1u128 << 80))]);
        let ext_b = || mk_pair(mk_name(&["Lean", "extB"]), vec![Obj::string("hello")]);
        let ext_skip = || mk_pair(mk_skip_name(), vec![Obj::scalar(99)]);
        let ext_empty = || mk_pair(mk_name(&["Lean", "emptyExt"]), Vec::new());

        let r1 = mk_root(vec![ext_a(), ext_b()], Vec::new(), Vec::new());
        let r2 = mk_root(
            vec![ext_b(), ext_skip(), ext_empty(), ext_a()],
            vec![mk_pair(mk_name(&["Srv", "x"]), vec![shared_val.clone()])],
            vec![mk_pair(mk_name(&["Priv", "y"]), vec![shared_val.clone(), Obj::string("extra")])],
        );
        let r3 = mk_root(vec![ext_a(), mk_pair(mk_name(&["Lean", "extB"]), vec![Obj::string("changed")])], Vec::new(), Vec::new());
        let r_empty = mk_root(vec![ext_skip(), ext_empty()], vec![ext_a()], Vec::new());

        let c1 = compact(r1.borrow(), 0x1000_0000_0000, &mut |_| unreachable!()).unwrap();
        let c2 = compact(r2.borrow(), 0x2222_0000_0000, &mut |_| unreachable!()).unwrap();
        let c3 = compact(r3.borrow(), 0x1000_0000_0000, &mut |_| unreachable!()).unwrap();
        let ce = compact(r_empty.borrow(), 0x1000_0000_0000, &mut |_| unreachable!()).unwrap();

        let skip = "_private.Lean.OriginalConstKind.0.ext";
        let h1 = hash_exported_entries(&c1.bytes, skip).unwrap().expect("non-empty");
        let h2 = hash_exported_entries(&c2.bytes, skip).unwrap().expect("non-empty");
        let h3 = hash_exported_entries(&c3.bytes, skip).unwrap().expect("non-empty");
        let he = hash_exported_entries(&ce.bytes, skip).unwrap();

        assert_eq!(h1, h2, "hash must ignore base, extension order, skipped/empty extensions, and server/private siblings");
        assert_ne!(h1, h3, "hash must change when an exported entry changes");
        assert_eq!(he, None, "skipped + empty extensions only must yield None");
    }

    #[test]
    fn compactor_handles_repeated_scalar_chained_externals_and_shared_map_growth() {
        struct Tag(u8);
        impl crate::containers::ExternalKind for Tag {
            const KIND: usize = 243;
        }
        let dir = std::env::temp_dir().join(format!("leap-region-ext-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();

        // Repeated scalar external (including max 63-bit small nat whose tagged word is `usize::MAX`)
        // and chained external -> external -> heap value.
        let ext_max = Obj::<crate::containers::External<Tag>>::new(Tag(1)).erase();
        let ext_chain_inner = Obj::<crate::containers::External<Tag>>::new(Tag(2)).erase();
        let ext_chain_outer = Obj::<crate::containers::External<Tag>>::new(Tag(3)).erase();
        let root = Obj::ctor(0, [
            ext_max.clone(),
            ext_max.clone(),
            ext_chain_outer.clone(),
            ext_chain_outer.clone(),
        ], 0);
        let max_small = usize::MAX >> 1;
        let calls = std::cell::RefCell::new([0usize; 4]);
        let p1 = dir.join("p1.olean");
        let p2 = dir.join("p2.olean");
        let mut comp = Compactor::new(0x5a60_0000_0000, Vec::new());
        let mut replace = |r: Ref<'_>| -> Result<Obj, String> {
            let tag = r.external::<Tag>().expect("Tag").get().0;
            calls.borrow_mut()[tag as usize] += 1;
            match tag {
                1 => Ok(Obj::scalar(max_small)),
                2 => Ok(Obj::string("chained-leaf")),
                3 => Ok(ext_chain_inner.clone()),
                _ => Err("unexpected".into()),
            }
        };
        comp.save(&p1, root.borrow(), &mut replace, None).unwrap();
        // Each external must be translated once even when referenced twice in the same part.
        assert_eq!(*calls.borrow(), [0, 1, 1, 1]);
        // Second part referencing the same externals reuses `self.at` without calling `replace` again.
        let root2 = Obj::ctor(0, [ext_max.clone(), ext_chain_outer.clone()], 0);
        comp.save(&p2, root2.borrow(), &mut replace, None).unwrap();
        assert_eq!(*calls.borrow(), [0, 1, 1, 1]);

        let r1 = read(&p1, &[]).unwrap();
        let r2 = read(&p2, &[r1.clone()]).unwrap();
        assert_eq!(r1.root().field(0).unbox(), max_small);
        assert_eq!(r1.root().field(1).unbox(), max_small);
        assert_eq!(r1.root().field(2).str(), "chained-leaf");
        assert!(r1.root().field(2).same(r1.root().field(3)));
        assert_eq!(r2.root().field(0).unbox(), max_small);
        assert!(r2.root().field(1).same(r1.root().field(2)));

        // Dependency region fast path: compact a fresh object referencing `r1` and `r2` via `deps`.
        let p3 = dir.join("p3.olean");
        let dep_holder = Obj::ctor(0, [r1.root().field(2).to_owned(), Obj::string("fresh")], 0);
        Compactor::new(0x5a61_0000_0000, vec![r1.clone(), r2.clone()])
            .save(&p3, dep_holder.borrow(), &mut |_| unreachable!(), None)
            .unwrap();
        drop(dep_holder);
        let r3 = read(&p3, &[r1.clone(), r2.clone()]).unwrap();
        assert!(r3.root().field(0).same(r1.root().field(2)));
        assert_eq!(r3.root().field(1).str(), "fresh");

        // Self-replacing external must fail with a cycle error.
        let ext_cycle = Obj::<crate::containers::External<Tag>>::new(Tag(4)).erase();
        let cyc = Compactor::new(0x5a62_0000_0000, Vec::new())
            .compact(ext_cycle.borrow(), &mut |_| Ok(ext_cycle.clone()), None);
        assert!(cyc.is_err());

        // External (including a chain of externals) replaced by a `Ref` cell whose value points back
        // to the outer external must resolve the cycle to the `Ref` cell's address.
        let ext_ref_outer = Obj::<crate::containers::External<Tag>>::new(Tag(5)).erase();
        let ext_ref_inner = Obj::<crate::containers::External<Tag>>::new(Tag(6)).erase();
        let cyclic_cell = Obj::new_cell(Obj::ctor(0, [ext_ref_outer.clone()], 0));
        let p_ref = dir.join("p_ref.olean");
        Compactor::new(0x5a64_0000_0000, Vec::new())
            .save(
                &p_ref,
                ext_ref_outer.borrow(),
                &mut |r| match r.external::<Tag>().expect("Tag").get().0 {
                    5 => Ok(ext_ref_inner.clone()),
                    6 => Ok(cyclic_cell.clone()),
                    _ => Err("unexpected".into()),
                },
                None,
            )
            .unwrap();
        // Break the cycle in the local `Ref` cell before dropping it.
        cyclic_cell.borrow().set_cell(Obj::scalar(0));
        drop(cyclic_cell);
        let r_ref = read(&p_ref, &[]).unwrap();
        assert!(r_ref.root().is_shared_cell());
        let val = r_ref.root().read_ref_cell(false);
        assert!(val.borrow().field(0).same(r_ref.root()));
        drop(val);
        unmap(r_ref);

        // SharedMap growth (> 2048 unique objects) and max-sharing deduplication of identical fresh objects.
        let mut elems = Vec::with_capacity(5000);
        for i in 0..2500usize {
            let s = format!("item-{i}");
            elems.push(Obj::ctor(0, [Obj::string(&s), Obj::scalar(i)], 0));
            elems.push(Obj::ctor(0, [Obj::string(&s), Obj::scalar(i)], 0));
        }
        let arr = Obj::array_of(elems.into_iter());
        let p4 = dir.join("p4.olean");
        Compactor::new(0x5a63_0000_0000, Vec::new())
            .save(&p4, arr.borrow().erase(), &mut |_| unreachable!(), None)
            .unwrap();
        let r4 = read(&p4, &[]).unwrap();
        let out_arr = r4.root();
        assert_eq!(out_arr.array_size(), 5000);
        for i in 0..2500usize {
            let a = out_arr.array_get(2 * i);
            let b = out_arr.array_get(2 * i + 1);
            assert!(a.same(b), "duplicate pair {i} should be max-shared");
            assert_eq!(a.field(1).unbox(), i);
        }

        unmap(r4);
        unmap(r3);
        unmap(r2);
        unmap(r1);
        std::fs::remove_dir_all(dir).unwrap();
    }
}
