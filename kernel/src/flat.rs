//! Position-independent trusted image. Loading validates its envelope; individual
//! records are decoded with checked indexing when touched by storage operations.
use std::{
    io::{self, Read, Seek, SeekFrom, Write},
    sync::Arc,
};

pub(crate) const PACKED_NODES: usize = 1;
pub(crate) const EXTRA: usize = 2;
pub(crate) const LEVEL_ARGS: usize = 3;
pub(crate) const WIDE_MASKS: usize = 4;
pub(crate) const NATS: usize = 5;
pub(crate) const STRS: usize = 6;
pub(crate) const LEVELS: usize = 7;
pub(crate) const NAMES: usize = 8;
pub(crate) const DECLS: usize = 9;
pub(crate) const WORDS: usize = 10;
pub(crate) const BYTES: usize = 11;
pub(crate) const HINTS: usize = 12;
pub(crate) const HINT_TABLE: usize = 13;
pub(crate) const LEVEL_TABLE: usize = 14;
pub(crate) const NAME_TABLE: usize = 15;
pub(crate) const DISPLAY_TABLE: usize = 16;
pub(crate) const DECL_INDEX: usize = 17;
pub(crate) const FREE_NAMES: usize = 18;
pub(crate) const FREE_BOUNDS: usize = 19;
pub(crate) const BOOTSTRAP: usize = 20;
const SECTIONS: usize = 20;
const WIDTHS: [u64; SECTIONS] = [
    16, 8, 4, 8, 12, 12, 12, 32, 32, 4, 1, 8, 4, 8, 8, 8, 4, 8, 8, 1,
];
const MAGIC: &[u8; 8] = b"leapbase";
const VERSION: u64 = 10;
const HASH: &[u8; 24] = b"leap-splitmix32-v1\0\0\0\0\0\0";
const HEADER: u64 = 8 + 8 * 7 + 24 + SECTIONS as u64 * 32;

/// The bytes of a loaded base: a file mapping supplied by the caller, or a
/// heap copy of the file. Its start is 8-byte aligned.
pub(crate) type Backing = Arc<dyn AsRef<[u8]> + Send + Sync>;
use mapped::Mapped;

/// The caller's backing behind a handle whose field only `Mapped::new` and `Mapped::read` touch, and the test of the
/// alignment of the bytes read.
mod mapped {
    /// A loaded base's backing as its sections hold it, read only through `observe` and `mapped_bytes`.
    #[derive(Clone)]
    pub(crate) struct Mapped(super::Backing);

    impl Mapped {
        /// Wrap a caller-supplied backing at the OS boundary.
        pub(crate) fn new(backing: super::Backing) -> Self {
            Self(backing)
        }

        /// The backing's bytes.
        #[inline]
        pub(crate) fn read(&self) -> &[u8] {
            (*self.0).as_ref()
        }
    }

    /// Whether `bytes` start 8-byte aligned.
    #[inline]
    pub(crate) fn aligned(bytes: &[u8]) -> bool {
        bytes.as_ptr() as usize % 8 == 0
    }
}

#[derive(Clone)]
pub(crate) enum Data {
    U32(Arc<Vec<u32>>),
    U64(Arc<Vec<u64>>),
    Bytes(Arc<Vec<u8>>),
    /// A section of a loaded base, as a byte range of its backing.
    Loaded(Mapped, std::ops::Range<usize>),
}
impl Data {
    pub(crate) fn bytes(&self) -> &[u8] {
        match self {
            Self::U32(v) => bytemuck::cast_slice(v.as_slice()),
            Self::U64(v) => bytemuck::cast_slice(v.as_slice()),
            Self::Bytes(v) => v,
            Self::Loaded(mapped, range) => &mapped_bytes(mapped)[range.clone()],
        }
    }
}
/// The bytes of `mapped` and whether they start 8-byte aligned, from one reading of it.
fn observe(mapped: &Mapped) -> (&[u8], bool) {
    let all = mapped.read();
    (all, mapped::aligned(all))
}
/// The bytes of `mapped`.
fn mapped_bytes(mapped: &Mapped) -> &[u8] {
    mapped.read()
}
pub(crate) struct Image {
    pub count: usize,
    pub sections: Vec<Data>,
}
pub(crate) fn bad(message: &str) -> io::Error {
    io::Error::new(io::ErrorKind::InvalidData, message)
}
fn fingerprint() -> u64 {
    u64::from_str_radix(env!("KERNEL_BASE_ABI"), 16).expect("kernel ABI fingerprint")
}

/// The accepted layout of a base: its declaration count and each section's byte range.
pub(crate) struct Layout {
    pub count: usize,
    pub starts: [usize; SECTIONS],
    pub ends: [usize; SECTIONS],
}

/// Why `read_directory` rejects a base's envelope or directory.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Rejection {
    /// The header ends before a field.
    Eof,
    Format,
    HashOrAbi,
    Identity,
    DeclarationCount,
    Size,
    SectionSize,
    Directory,
    SectionOffset,
    SectionBounds,
    SectionCount,
    Counts,
    HintIndex,
    TableCapacity,
}

impl Rejection {
    /// The error `Image::load` returns for this rejection.
    fn into_io(self) -> io::Error {
        let message = match self {
            // The error of the header read that ran out of bytes.
            Self::Eof => return (&[][..]).read_exact(&mut [0]).unwrap_err(),
            Self::Format => "unsupported kernel base format",
            Self::HashOrAbi => "kernel base hash or ABI mismatch",
            Self::Identity => "kernel base export identity mismatch",
            Self::DeclarationCount => "declaration count too large",
            Self::Size => "kernel base size mismatch",
            Self::SectionSize => "section size overflow",
            Self::Directory => "invalid section directory",
            Self::SectionOffset => "section offset overflow",
            Self::SectionBounds => "section exceeds file bounds",
            Self::SectionCount => "section count too large",
            Self::Counts => "inconsistent kernel base counts",
            Self::HintIndex => "inconsistent kernel base hint index",
            Self::TableCapacity => "invalid base table capacity",
        };
        bad(message)
    }
}

/// The `len` bytes at `*pos`, advancing it.
fn take<'a>(all: &'a [u8], pos: &mut usize, len: usize) -> Result<&'a [u8], Rejection> {
    let end = pos.checked_add(len).ok_or(Rejection::Eof)?;
    if end > all.len() {
        return Err(Rejection::Eof);
    }
    let bytes = &all[*pos..end];
    *pos = end;
    Ok(bytes)
}

/// The little-endian word at `*pos`, advancing it.
fn word(all: &[u8], pos: &mut usize) -> Result<u64, Rejection> {
    let b = take(all, pos, 8)?;
    Ok(b[0] as u64
        | (b[1] as u64) << 8
        | (b[2] as u64) << 16
        | (b[3] as u64) << 24
        | (b[4] as u64) << 32
        | (b[5] as u64) << 40
        | (b[6] as u64) << 48
        | (b[7] as u64) << 56)
}

/// A base's envelope and section directory, read from its bytes: the checks of `Image::load` after its host
/// checks, in its order.
pub(crate) fn read_directory(all: &[u8], source: (u64, u64), fingerprint: u64) -> Result<Layout, Rejection> {
    let file_len = all.len() as u64;
    let mut pos = 0;
    let magic = take(all, &mut pos, 8)?;
    if magic != MAGIC || word(all, &mut pos)? != VERSION {
        return Err(Rejection::Format);
    }
    let hash = take(all, &mut pos, 24)?;
    if hash != HASH || word(all, &mut pos)? != fingerprint {
        return Err(Rejection::HashOrAbi);
    }
    let length = word(all, &mut pos)?;
    let stamp = word(all, &mut pos)?;
    if length != source.0 || stamp != source.1 {
        return Err(Rejection::Identity);
    }
    let count = usize::try_from(word(all, &mut pos)?).map_err(|_| Rejection::DeclarationCount)?;
    if word(all, &mut pos)? != SECTIONS as u64 || word(all, &mut pos)? != file_len {
        return Err(Rejection::Size);
    }
    let mut counts = [0usize; SECTIONS];
    let mut starts = [0usize; SECTIONS];
    let mut ends = [0usize; SECTIONS];
    let mut end = HEADER;
    let mut i = 0;
    while i < SECTIONS {
        let id = word(all, &mut pos)?;
        let width = word(all, &mut pos)?;
        let n = word(all, &mut pos)?;
        let offset = word(all, &mut pos)?;
        let bytes = n.checked_mul(width).ok_or(Rejection::SectionSize)?;
        if id != (i + 1) as u64 || width != WIDTHS[i] || offset != end || offset % 8 != 0 {
            return Err(Rejection::Directory);
        }
        let sum = offset.checked_add(bytes).ok_or(Rejection::SectionOffset)?;
        end = sum.checked_add(7).ok_or(Rejection::SectionOffset)? & !7;
        if end > file_len || bytes > isize::MAX as u64 {
            return Err(Rejection::SectionBounds);
        }
        counts[i] = usize::try_from(n).map_err(|_| Rejection::SectionCount)?;
        starts[i] = offset as usize;
        ends[i] = (offset + bytes) as usize;
        i += 1;
    }
    if end != file_len
        || counts[EXTRA - 1] > u32::MAX as usize
        || counts[LEVEL_ARGS - 1] >= (1 << 31)
        || counts[WIDE_MASKS - 1] >= (1 << 31) - 1
        || counts[NATS - 1] > u32::MAX as usize
        || counts[STRS - 1] > u32::MAX as usize
        || counts[FREE_BOUNDS - 1] > counts[PACKED_NODES - 1]
        || counts[DECL_INDEX - 1] != counts[NAMES - 1]
        || counts[LEVELS - 1] == 0
        || counts[NAMES - 1] == 0
        || counts[DECLS - 1] > counts[NAMES - 1]
        || counts[PACKED_NODES - 1] >= u32::MAX as usize
        || counts[NAMES - 1] > u32::MAX as usize
        || counts[LEVELS - 1] > u32::MAX as usize
    {
        return Err(Rejection::Counts);
    }
    // The hint index's directory has a bucket offset per key and one past the last, which counts its records.
    let directory_end = ends[HINT_TABLE - 1];
    if counts[HINT_TABLE - 1] != crate::hint_index::keys(counts[PACKED_NODES - 1] as u32, counts[NAMES - 1] as u32) + 1 {
        return Err(Rejection::HintIndex);
    }
    let last = &all[directory_end - 4..directory_end];
    let records = last[0] as u32 | (last[1] as u32) << 8 | (last[2] as u32) << 16 | (last[3] as u32) << 24;
    if records as usize != counts[HINTS - 1] {
        return Err(Rejection::HintIndex);
    }
    for (table, entries) in [(LEVEL_TABLE, LEVELS), (NAME_TABLE, NAMES), (DISPLAY_TABLE, NAMES)] {
        let slots = counts[table - 1];
        if slots < 16 || !slots.is_power_of_two() || counts[entries - 1] > slots / 2 {
            return Err(Rejection::TableCapacity);
        }
    }
    Ok(Layout { count, starts, ends })
}

impl Image {
    pub(crate) fn u32s(&self, id: usize) -> &[u32] {
        bytemuck::cast_slice(self.sections[id - 1].bytes())
    }
    pub(crate) fn u64s(&self, id: usize) -> &[u64] {
        bytemuck::cast_slice(self.sections[id - 1].bytes())
    }
    pub(crate) fn section(&self, id: usize) -> Data {
        self.sections[id - 1].clone()
    }
    pub(crate) fn section_bytes(&self, id: usize) -> &[u8] {
        self.sections[id - 1].bytes()
    }
    /// A hash table section as the owned vector the storage maps index.
    pub(crate) fn table(&self, id: usize) -> Arc<Vec<u64>> {
        match &self.sections[id - 1] {
            Data::U64(v) => v.clone(),
            _ => Arc::new(self.u64s(id).to_vec()),
        }
    }
    /// An index section as the owned vector the storage maps index.
    pub(crate) fn index(&self, id: usize) -> Arc<Vec<u32>> {
        match &self.sections[id - 1] {
            Data::U32(v) => v.clone(),
            _ => Arc::new(self.u32s(id).to_vec()),
        }
    }
    pub(crate) fn bytes(&self) -> &[u8] {
        self.sections[BYTES - 1].bytes()
    }
    pub(crate) fn bootstrap(&self) -> &[u8] {
        self.sections[BOOTSTRAP - 1].bytes()
    }
    pub(crate) fn records(&self, id: usize) -> usize {
        self.sections[id - 1].bytes().len() / WIDTHS[id - 1] as usize
    }
    /// Validate a base's envelope and section directory. Its sections are
    /// ranges of `backing`, which must start 8-byte aligned and must not change.
    pub(crate) fn load(backing: Backing, source: (u64, u64)) -> io::Result<Arc<Self>> {
        Self::from_mapped(Mapped::new(backing), source)
    }
    /// `load`'s checks and assembly over the backing as the sections hold it.
    fn from_mapped(mapped: Mapped, source: (u64, u64)) -> io::Result<Arc<Self>> {
        if !cfg!(target_endian = "little") {
            return Err(bad("flat bases require a little-endian host"));
        }
        let (all, aligned) = observe(&mapped);
        if !aligned {
            return Err(bad("kernel base backing is not 8-byte aligned"));
        }
        let layout = read_directory(all, source, fingerprint()).map_err(Rejection::into_io)?;
        let ranges = layout.starts.into_iter().zip(layout.ends).map(|(start, end)| start..end);
        let sections = ranges.map(|range| Data::Loaded(mapped.clone(), range)).collect();
        Ok(Arc::new(Self { count: layout.count, sections }))
    }
}

mod writer;
pub(crate) use writer::Writer;

#[cfg(test)]
include!("../tests/unit/flat.rs");
