//! Stock images read from files leap does not trust ([the `.olean` format](../../../refs/olean.md)): the parts of a
//! module (`.olean`, `.olean.server`, `.olean.private`; `.ir.sig`, `.ir`), each read once into memory leap owns and
//! checked before any of its objects is used, and never mapped. A part is refused, with the reason, unless its bytes are
//! those the build's trace recorded (Lake's hash, [`lake_hash`]), its header names the exact toolchain, and its objects
//! form a well-formed heap: each of a kind an image holds, of a size within the part, every pointer the start of an
//! object before its holder, in the part or an earlier one (which also rules out cycles), every string terminated
//! UTF-8 of its recorded length, every big number's limbs its own. A verified image's pointers are then relocated to
//! where its parts are, so that its objects are usable as they are: persistent (reference count 0), which reference
//! counting never touches.
//!
//! Well-formed is not well-typed: whether an object is the Lean value its reader takes it for rests on the trace, that
//! stock Lean of this toolchain wrote these bytes.
use crate::obj::{ARRAY, MAX_CTOR_TAG, MPZ, Ref, SCALAR_ARRAY, STRING, THUNK};
use std::path::Path;

/// A header's size (`olean_header` = 88 bytes), followed by `data_size` (8 bytes) and the root's word.
const HEADER: usize = 88;
/// Byte offset where compacted data begins (after `olean_header` and `data_size: u64`).
const DATA_OFFSET: usize = HEADER + 8;
/// The format version of the images stock Lean writes and reads.
const VERSION: u8 = 4;
/// The header's flags: Lean's big numbers are GMP's.
const GMP: u8 = 1;

/// The toolchain whose images are taken: its version string and the git hash of its build.
pub struct Toolchain<'a> {
    pub version: &'a str,
    pub githash: &'a str,
}

/// Why a file was not used: its path and what is wrong with it.
#[derive(Debug, PartialEq, Eq)]
pub struct Refusal(pub String);

impl std::fmt::Display for Refusal {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result { f.write_str(&self.0) }
}

/// Lake's hash of a file's bytes (`Hash.ofByteArray`, which its `.hash` files and traces hold): `mixHash` of
/// `Hash.nil` and `ByteArray.hash`.
pub fn lake_hash(bytes: &[u8]) -> u64 {
    crate::name::mix_hash(1723, crate::name::murmur_hash_64a(bytes, 11))
}

/// A verified part: its bytes, the address its header names (which its pointers are relative to), its root's address
/// there, its objects' offsets (a bit per word) and the offsets of the pointers it holds, which relocation rewrites.
struct Part {
    words: Box<[std::sync::atomic::AtomicPtr<()>]>,
    len: usize,
    base: usize,
    root: usize,
    starts: Vec<u64>,
    pointers: Vec<u32>,
}

impl Part {
    /// Whether an object starts at offset `off`.
    fn starts(&self, off: usize) -> bool { self.starts[off / 8 / 64] & (1 << (off / 8 % 64)) != 0 }

    /// Where the part's bytes are.
    fn at(&self) -> usize { self.words.as_ptr() as usize }

    /// Pointer with provenance to offset `off` inside this part.
    fn ptr_at(&self, off: usize) -> *mut () {
        self.words.as_ptr().cast::<()>().cast_mut().wrapping_byte_add(off)
    }
}

/// A module's parts, verified and relocated: their objects are where the parts are.
pub struct Image {
    parts: Vec<Part>,
    hashes: Vec<[u8; 32]>,
}

impl Image {
    /// Read the parts `files`, each with the hash its build's trace recorded, in their order (a later part points into
    /// earlier ones), and verify them for `toolchain`.
    pub fn read(files: &[(&Path, u64)], toolchain: &Toolchain) -> Result<Image, Refusal> {
        let mut parts: Vec<Part> = Vec::with_capacity(files.len());
        let mut hashes: Vec<[u8; 32]> = Vec::with_capacity(files.len());
        for &(path, recorded) in files {
            let bytes = std::fs::read(path).map_err(|e| Refusal(format!("{}: {e}", path.display())))?;
            let at = |what: String| Refusal(format!("{}: {what}", path.display()));
            let actual = lake_hash(&bytes);
            if actual != recorded {
                return Err(at(format!("its hash {actual:016x} is not the {recorded:016x} its build recorded")));
            }
            let blake = *blake3::hash(&bytes).as_bytes();
            let part = verify(bytes, toolchain, &parts).map_err(at)?;
            parts.push(part);
            hashes.push(blake);
        }
        for i in 0..parts.len() {
            let (earlier, rest) = parts.split_at_mut(i);
            relocate(&mut rest[0], earlier);
        }
        Ok(Image { parts, hashes })
    }

    /// BLAKE3 hashes of the exact bytes consumed for each part of `files` (in order).
    pub fn hashes(&self) -> &[[u8; 32]] {
        &self.hashes
    }

    /// The addresses its parts' objects are at.
    pub fn spans(&self) -> impl Iterator<Item = std::ops::Range<usize>> + '_ {
        self.parts.iter().map(|p| p.at()..p.at() + p.len)
    }
    /// The root object of part `i`, where it now is, borrowed while the image lives.
    pub fn root(&self, i: usize) -> crate::obj::Ref<'_> {
        let root = self.parts[i].root;
        let p = self.parts.iter().find(|p| root >= p.base && root < p.base + p.len).expect("a verified root");
        // SAFETY: an object of the image's parts, which live as long as `self`.
        unsafe { crate::obj::Ref::from_word((p.at() + (root - p.base)) as u64) }
    }
    /// The root of part `i`, the `ModuleData` an `.olean` part holds, checked with all it holds.
    pub fn module_data(&self, i: usize) -> Result<crate::obj::Ref<'_, crate::views::ModuleData>, String> {
        self.root(i).check_shape::<crate::views::ModuleData>()
    }
    /// The image kept for the rest of the process: its objects never move or go, so a cache may key them by address.
    pub fn into_immortal(self) -> &'static Image {
        Box::leak(Box::new(self))
    }
}

/// The bytes `bytes` of a part, after the verified parts `earlier`: checked for `toolchain`, as a part with its root.
fn verify(bytes: Vec<u8>, toolchain: &Toolchain, earlier: &[Part]) -> Result<Part, String> {
    let len = bytes.len();
    if len < DATA_OFFSET + 16 || len % 8 != 0 {
        return Err(format!("{len} bytes, not an image"));
    }
    if &bytes[0..5] != b"olean" { return Err("not an image (no `olean` magic)".into()); }
    if bytes[5] != VERSION { return Err(format!("image format {}, not {VERSION}", bytes[5])); }
    if bytes[6] != GMP { return Err(format!("flags {}, not GMP's big numbers", bytes[6])); }
    let version = &bytes[7..40];
    let named = version.split(|&b| b == 0).next().unwrap_or_default();
    if named != toolchain.version.as_bytes() || version[named.len()..].iter().any(|&b| b != 0) {
        return Err(format!("written by Lean {:?}, not {}", String::from_utf8_lossy(named), toolchain.version));
    }
    if &bytes[40..80] != toolchain.githash.as_bytes() {
        return Err(format!("written by the Lean build {:?}, not {}", String::from_utf8_lossy(&bytes[40..80]), toolchain.githash));
    }
    let word = |off: usize| u64::from_le_bytes(bytes[off..off + 8].try_into().expect("8 bytes")) as usize;
    let base = word(80);
    let data_size = word(HEADER);
    if data_size < 8 || data_size % 8 != 0 {
        return Err(format!("data_size {data_size:#x}"));
    }
    let Some(data_end) = DATA_OFFSET.checked_add(data_size).filter(|&end| end + 8 == len) else {
        return Err(format!("data_size {data_size:#x} does not match image length {len:#x}"));
    };
    let num_closures = u32::from_le_bytes(bytes[data_end..data_end + 4].try_into().expect("4 bytes"));
    let num_libs = u32::from_le_bytes(bytes[data_end + 4..data_end + 8].try_into().expect("4 bytes"));
    if num_closures != 0 || num_libs != 0 {
        return Err(format!("image trailer has {num_closures} closures and {num_libs} libs"));
    }
    if base % 8 != 0 || base.checked_add(data_end).is_none() {
        return Err(format!("base address {base:#x}"));
    }
    if let Some(p) = earlier.iter().find(|p| base < p.base + p.len && p.base < base + data_end) {
        return Err(format!("base address {base:#x} overlaps an earlier part's at {:#x}", p.base));
    }
    let mut starts = vec![0u64; data_end / 8 / 64 + 1];
    let start = |starts: &mut [u64], off: usize| starts[off / 8 / 64] |= 1 << (off / 8 % 64);
    let is_start = |starts: &[u64], off: usize| starts[off / 8 / 64] & (1 << (off / 8 % 64)) != 0;
    if data_end > u32::MAX as usize { return Err(format!("{data_end} bytes, more than a part holds")); }
    let mut pointers: Vec<u32> = Vec::new();
    // A pointer field of the object at `holder`: a boxed scalar, or an object before it in this part or an earlier one.
    let pointer = |starts: &[u64], pointers: &mut Vec<u32>, holder: usize, field: usize| -> Result<(), String> {
        let p = word(field);
        if p & 1 == 1 { return Ok(()); }
        pointers.push(field as u32);
        if p >= base && p < base + data_end {
            let off = p - base;
            if off < holder && is_start(starts, off) { return Ok(()); }
            return Err(format!("object at {holder:#x}: field at {field:#x} points to {off:#x}, not an object before it"));
        }
        if earlier.iter().any(|e| p >= e.base && p < e.base + e.len && e.starts(p - e.base)) { return Ok(()); }
        Err(format!("object at {holder:#x}: field at {field:#x} points to {p:#x}, outside the image"))
    };
    let mut off = DATA_OFFSET + 8;
    while off < data_end {
        let rest = data_end - off;
        if rest < 8 { return Err(format!("object at {off:#x}: truncated")); }
        let rc = i32::from_le_bytes(bytes[off..off + 4].try_into().expect("4 bytes"));
        let cs_sz = u16::from_le_bytes(bytes[off + 4..off + 6].try_into().expect("2 bytes")) as usize;
        let other = bytes[off + 6] as usize;
        let tag = bytes[off + 7];
        let bad = |what: String| Err(format!("object at {off:#x} (tag {tag}): {what}"));
        if rc != 0 { return bad(format!("reference count {rc}, not an image's 0")); }
        let size = if tag <= MAX_CTOR_TAG {
            // Fields, then scalars: `other` objects, `cs_sz` bytes in all.
            if cs_sz < 8 + 8 * other || cs_sz > rest { return bad(format!("size {cs_sz} for {other} fields")); }
            for i in 0..other { pointer(&starts, &mut pointers, off, off + 8 + 8 * i)?; }
            cs_sz
        } else {
            let header = |n: usize| if rest < n { Err(format!("object at {off:#x} (tag {tag}): truncated")) } else { Ok(()) };
            match tag {
                ARRAY => {
                    header(24)?;
                    let (n, cap) = (word(off + 8), word(off + 16));
                    let Some(size) = cap.checked_mul(8).and_then(|b| b.checked_add(24)).filter(|&s| s <= rest) else {
                        return bad(format!("capacity {cap}"));
                    };
                    if n > cap { return bad(format!("size {n} above capacity {cap}")); }
                    for i in 0..n { pointer(&starts, &mut pointers, off, off + 24 + 8 * i)?; }
                    size
                }
                SCALAR_ARRAY => {
                    header(24)?;
                    let (n, cap) = (word(off + 8), word(off + 16));
                    if !matches!(other, 1 | 2 | 4 | 8) { return bad(format!("element size {other}")); }
                    let Some(size) = cap.checked_mul(other).and_then(|b| b.checked_add(24)).filter(|&s| s <= rest) else {
                        return bad(format!("capacity {cap}"));
                    };
                    if n > cap { return bad(format!("size {n} above capacity {cap}")); }
                    size
                }
                STRING => {
                    header(32)?;
                    let (n, cap, chars) = (word(off + 8), word(off + 16), word(off + 24));
                    let Some(size) = cap.checked_add(32).filter(|&s| s <= rest) else { return bad(format!("capacity {cap}")) };
                    if n == 0 || n > cap { return bad(format!("size {n}, capacity {cap}")); }
                    let data = &bytes[off + 32..off + 32 + n];
                    if data[n - 1] != 0 { return bad("unterminated".into()); }
                    let Ok(s) = std::str::from_utf8(&data[..n - 1]) else { return bad("not UTF-8".into()) };
                    if s.chars().count() != chars { return bad(format!("{} characters, not {chars}", s.chars().count())); }
                    size
                }
                MPZ => {
                    header(24)?;
                    let limbs = i32::from_le_bytes(bytes[off + 12..off + 16].try_into().expect("4 bytes")).unsigned_abs() as usize;
                    let Some(size) = limbs.checked_mul(8).and_then(|b| b.checked_add(24)).filter(|&s| s <= rest) else {
                        return bad(format!("{limbs} limbs"));
                    };
                    if limbs == 0 { return bad("no limbs".into()); }
                    if word(off + 16) != base + off + 24 { return bad("limbs not its own".into()); }
                    pointers.push((off + 16) as u32);
                    size
                }
                THUNK => {
                    header(24)?;
                    // A forced thunk: its value, and no closure.
                    if word(off + 16) != 0 { return bad("an unforced thunk".into()); }
                    if word(off + 8) == 0 { return bad("a thunk without a value".into()); }
                    pointer(&starts, &mut pointers, off, off + 8)?;
                    24
                }
                _ => return bad("not a kind of object an image holds".into()),
            }
        };
        start(&mut starts, off);
        off += size.next_multiple_of(8);
    }
    if off != data_end { return Err(format!("the last object ends at {off:#x}, past the end")); }
    // The root: an object of the part, or of an earlier one when the compactor found it there.
    let root = word(DATA_OFFSET);
    if !(root >= base && root < base + data_end && is_start(&starts, root - base))
        && !earlier.iter().any(|e| root >= e.base && root < e.base + e.len && e.starts(root - e.base)) {
        return Err(format!("root {root:#x}: not an object of the image"));
    }
    let words: Box<[std::sync::atomic::AtomicPtr<()>]> = bytes[..data_end]
        .chunks_exact(8)
        .map(|b| std::sync::atomic::AtomicPtr::new(std::ptr::without_provenance_mut(u64::from_le_bytes(b.try_into().expect("8 bytes")) as usize)))
        .collect();
    Ok(Part { words, len: data_end, base, root, starts, pointers })
}

/// Rewrite the pointers of `part`, verified after `earlier`, to where the objects they point to now are.
fn relocate(part: &mut Part, earlier: &[Part]) {
    use std::sync::atomic::Ordering;
    let (base, len) = (part.base, part.len);
    for &field in &part.pointers {
        let idx = field as usize / 8;
        let p = part.words[idx].load(Ordering::Relaxed) as usize;
        let moved = if p >= base && p < base + len {
            part.ptr_at(p - base)
        } else {
            let e = earlier.iter().find(|e| p >= e.base && p < e.base + e.len).expect("a verified pointer");
            e.ptr_at(p - e.base)
        };
        part.words[idx].store(moved, Ordering::Relaxed);
    }
    part.pointers = Vec::new();
}

/// What a value is, read from its word: a boxed scalar, or an object of a constructor tag, object fields and size.
#[derive(Debug)]
pub enum Ctor {
    Scalar(usize),
    Heap { tag: u8, objs: usize, size: usize },
    /// An object of another kind (an array, a string, ...): its tag.
    Other(u8),
}

impl Ctor {
    /// The value `o` of a verified image, as a constructor's.
    #[inline(always)]
    pub fn of(o: Ref<'_>) -> Ctor {
        let Some(h) = o.header() else { return Ctor::Scalar(o.unbox()); };
        if h.tag <= MAX_CTOR_TAG { Ctor::Heap { tag: h.tag, objs: h.other as usize, size: h.size() as usize } } else { Ctor::Other(h.tag) }
    }
}

impl std::fmt::Display for Ctor {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
        match self {
            Ctor::Scalar(n) => write!(f, "the scalar {n}"),
            Ctor::Heap { tag, objs, size } => write!(f, "constructor {tag} of {objs} fields in {size} bytes"),
            Ctor::Other(t) => write!(f, "an object of tag {t}"),
        }
    }
}

/// A Lean type whose values a verified image's objects are checked to be built as (the views' types, generated with
/// their layouts, and Lean core's containers): each constructor's tag, fields and size, so that reading one through its
/// view stays within it. The check of a value queues its object fields' ([`Shapes`]).
pub trait Shape {
    fn shape<'a>(o: Ref<'a>, todo: &mut Shapes<'a>) -> Result<(), String>;
}

/// The values still to check, each with its type's check, and those checked (a value shared by several holders, at
/// one type, is checked once). `None` when checking the outermost object alone ([`Shapes::outermost`]): 8 bytes, no
/// stack work or drop glue.
#[derive(Default)]
pub struct Shapes<'a> {
    inner: Option<Box<ShapesInner<'a>>>,
}

#[derive(Default)]
struct ShapesInner<'a> {
    todo: Vec<(Ref<'a>, fn(Ref<'a>, &mut Shapes<'a>) -> Result<(), String>)>,
    seen: rustc_hash::FxHashSet<(usize, usize)>,
}

impl<'a> Shapes<'a> {
    /// Queue object field `i` of the checked constructor `o` for a check as a `T`.
    #[inline(always)]
    pub fn push<T: Shape>(&mut self, o: Ref<'a>, i: usize) {
        if self.inner.is_none() { return; }
        self.queue::<T>(o.field(i));
    }

    #[cold]
    fn queue<T: Shape>(&mut self, f: Ref<'a>) {
        let Some(inner) = self.inner.as_deref_mut() else { return; };
        let check = T::shape as fn(Ref<'a>, &mut Shapes<'a>) -> Result<(), String>;
        if inner.seen.insert((f.addr(), check as usize)) { inner.todo.push((f, check)); }
    }

    /// Check that the value `o` is a `T` in its outermost object, what it holds unchecked.
    #[inline(always)]
    pub(crate) fn outermost<T: Shape>(o: Ref<'a>) -> Result<(), String> {
        T::shape(o, &mut Shapes { inner: None })
    }

    /// Check that the value `o` of a verified image is a `T`, and so are the values it holds, as far as their types are
    /// known.
    pub(crate) fn check<T: Shape>(o: Ref<'a>) -> Result<(), String> {
        let mut shapes = Shapes { inner: Some(Box::default()) };
        shapes.queue::<T>(o);
        while let Some((o, check)) = shapes.inner.as_deref_mut().and_then(|i| i.todo.pop()) {
            check(o, &mut shapes)?;
        }
        Ok(())
    }
}

#[cold]
#[inline(never)]
pub(crate) fn bad_shape(expected: &'static str, c: Ctor) -> String {
    format!("{expected}: {c}")
}

/// A value of a type the views do not know: not checked, and not read through a view.
impl Shape for crate::obj::Any {
    #[inline(always)]
    fn shape<'a>(_: Ref<'a>, _: &mut Shapes<'a>) -> Result<(), String> { Ok(()) }
}

impl<T: Shape> Shape for crate::view::Array<T> {
    #[inline]
    fn shape<'a>(o: Ref<'a>, todo: &mut Shapes<'a>) -> Result<(), String> {
        if !matches!(Ctor::of(o), Ctor::Other(ARRAY)) { return Err(bad_shape("an array", Ctor::of(o))); }
        if todo.inner.is_none() { return Ok(()); }
        for e in o.children() {
            todo.queue::<T>(e);
        }
        Ok(())
    }
}

impl<T: Shape> Shape for crate::view::List<T> {
    #[inline]
    fn shape<'a>(o: Ref<'a>, todo: &mut Shapes<'a>) -> Result<(), String> {
        match Ctor::of(o) {
            Ctor::Scalar(0) => Ok(()),
            Ctor::Heap { tag: 1, objs: 2, size } if size >= 24 => {
                todo.push::<T>(o, 0);
                todo.push::<crate::view::List<T>>(o, 1);
                Ok(())
            }
            c => Err(bad_shape("a list", c)),
        }
    }
}

impl<T: Shape> Shape for crate::view::Opt<T> {
    #[inline]
    fn shape<'a>(o: Ref<'a>, todo: &mut Shapes<'a>) -> Result<(), String> {
        match Ctor::of(o) {
            Ctor::Scalar(0) => Ok(()),
            Ctor::Heap { tag: 1, objs: 1, size } if size >= 16 => { todo.push::<T>(o, 0); Ok(()) }
            c => Err(bad_shape("an option", c)),
        }
    }
}

impl<A: Shape, B: Shape> Shape for crate::view::Prod<A, B> {
    #[inline]
    fn shape<'a>(o: Ref<'a>, todo: &mut Shapes<'a>) -> Result<(), String> {
        match Ctor::of(o) {
            Ctor::Heap { tag: 0, objs: 2, size } if size >= 24 => { todo.push::<A>(o, 0); todo.push::<B>(o, 1); Ok(()) }
            c => Err(bad_shape("a pair", c)),
        }
    }
}

impl Shape for crate::view::Nat {
    #[inline]
    fn shape<'a>(o: Ref<'a>, _: &mut Shapes<'a>) -> Result<(), String> {
        match Ctor::of(o) {
            Ctor::Scalar(_) | Ctor::Other(MPZ) => Ok(()),
            c => Err(bad_shape("a natural number", c)),
        }
    }
}

impl Shape for crate::view::Str {
    #[inline]
    fn shape<'a>(o: Ref<'a>, _: &mut Shapes<'a>) -> Result<(), String> {
        match Ctor::of(o) {
            Ctor::Other(STRING) => Ok(()),
            c => Err(bad_shape("a string", c)),
        }
    }
}

impl Shape for crate::view::Bool {
    #[inline]
    fn shape<'a>(o: Ref<'a>, _: &mut Shapes<'a>) -> Result<(), String> {
        match Ctor::of(o) {
            Ctor::Scalar(0 | 1) => Ok(()),
            c => Err(bad_shape("a Bool", c)),
        }
    }
}

/// An image holds no mutable cell.
impl<T> Shape for crate::view::StRef<T> {
    #[inline]
    fn shape<'a>(o: Ref<'a>, _: &mut Shapes<'a>) -> Result<(), String> { Err(bad_shape("a reference", Ctor::of(o))) }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::obj::*;

    const TOOLCHAIN: Toolchain = Toolchain { version: env!("LEAN_VERSION"), githash: env!("LEAN_GITHASH") };

    /// An image as stock writes it: a constructor holding a string, an array of a boxed scalar and the string again,
    /// and a scalar array.
    fn image() -> Vec<u8> {
        let s = Obj::string("Nat.succ_le ∀");
        let array = Obj::array([Obj::scalar(7), s.clone()].into_iter());
        let bytes = Obj::<crate::containers::ByteArray>::of_slice(&[1, 2, 3]).erase();
        let root = Obj::ctor(1, [s, array, bytes], 0);
        let mut out = crate::region::compact(root.borrow(), 0x7a00_0000_0000, &mut |_| Err("no externals".into())).unwrap().bytes;
        out[6] = GMP;
        out[40..80].copy_from_slice(TOOLCHAIN.githash.as_bytes());
        out
    }

    fn read(dir: &Path, bytes: &[u8], recorded: u64) -> Result<Image, Refusal> {
        let path = dir.join("M.olean");
        std::fs::write(&path, bytes).unwrap();
        Image::read(&[(&path, recorded)], &TOOLCHAIN)
    }

    fn scratch(name: &str) -> std::path::PathBuf {
        let dir = std::env::temp_dir().join(format!("leap-verified-{name}-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        dir
    }

    /// A stock image reads as the objects it holds, wherever it lands.
    #[test]
    fn a_verified_image_holds_its_objects() {
        let dir = scratch("valid");
        let bytes = image();
        let image = read(&dir, &bytes, lake_hash(&bytes)).unwrap();
        let root = image.root(0);
        assert_eq!(root.tag(), 1);
        assert_eq!(root.field(0).str(), "Nat.succ_le ∀");
        let array = root.field(1);
        assert_eq!(array.array_size(), 2);
        assert_eq!(array.array_get(0).unbox(), 7);
        assert!(array.array_get(1).same(root.field(0)));
        std::fs::remove_dir_all(dir).unwrap();
    }

    /// Bytes other than those the trace recorded are refused before anything is read.
    #[test]
    fn a_file_its_build_did_not_write_is_refused() {
        let dir = scratch("hash");
        let bytes = image();
        let e = read(&dir, &bytes, lake_hash(&bytes) ^ 1).err().unwrap();
        assert!(e.0.contains("its build recorded"), "{e}");
        std::fs::remove_dir_all(dir).unwrap();
    }

    /// Every byte of the header and the root's word, changed (and the hash recorded for the changed file): refused.
    #[test]
    fn every_header_byte_matters() {
        let dir = scratch("header");
        let bytes = image();
        for i in 0..DATA_OFFSET + 8 {
            let mut b = bytes.clone();
            b[i] ^= 0x41;
            assert!(read(&dir, &b, lake_hash(&b)).is_err(), "header byte {i} changed and taken");
        }
        std::fs::remove_dir_all(dir).unwrap();
    }

    /// A part cut short anywhere is refused.
    #[test]
    fn a_truncated_image_is_refused() {
        let dir = scratch("truncated");
        let bytes = image();
        for len in 0..bytes.len() {
            let b = &bytes[..len];
            assert!(read(&dir, b, lake_hash(b)).is_err(), "truncated to {len} and taken");
        }
        std::fs::remove_dir_all(dir).unwrap();
    }

    /// Bytes of the objects changed at random, with the hash recorded for them: refused or read, never a fault, and a
    /// read image's objects are within it.
    #[test]
    fn changed_objects_are_refused_or_well_formed() {
        let dir = scratch("fuzz");
        let bytes = image();
        let mut seed = 0x9e37_79b9_7f4a_7c15u64;
        let mut next = || { seed ^= seed << 13; seed ^= seed >> 7; seed ^= seed << 17; seed };
        for _ in 0..4000 {
            let mut b = bytes.clone();
            for _ in 0..1 + next() % 4 {
                let i = DATA_OFFSET + 8 + (next() as usize) % (b.len() - DATA_OFFSET - 16);
                b[i] = next() as u8;
            }
            if let Ok(image) = read(&dir, &b, lake_hash(&b)) {
                let p = &image.parts[0];
                let root = image.root(0).addr();
                assert!(root >= p.at() && root < p.at() + p.len);
            }
        }
        std::fs::remove_dir_all(dir).unwrap();
    }

    /// Every module's parts under `LEAP_VERIFY_LIB` (a Lake build's `lib/lean`), each with its `.hash`: verified, or
    /// the refusals listed. Run on the VM over a Mathlib build: `LEAP_VERIFY_LIB=… cargo test --release -p lean-rt
    /// stock_images -- --ignored --nocapture`.
    #[test]
    #[ignore]
    fn stock_images() {
        let lib = std::path::PathBuf::from(std::env::var_os("LEAP_VERIFY_LIB").expect("LEAP_VERIFY_LIB"));
        let mut todo = vec![lib];
        let (mut modules, mut refused) = (0, Vec::new());
        while let Some(dir) = todo.pop() {
            for e in std::fs::read_dir(&dir).unwrap().flatten() {
                let path = e.path();
                if path.is_dir() { todo.push(path); continue; }
                if path.extension().is_none_or(|x| x != "olean") { continue; }
                modules += 1;
                let mut parts = Vec::new();
                for ext in ["olean", "olean.server", "olean.private"] {
                    let part = path.with_extension(ext);
                    if !part.exists() { continue; }
                    let hash = std::fs::read_to_string(format!("{}.hash", part.display())).unwrap();
                    parts.push((part, u64::from_str_radix(hash.trim(), 16).unwrap()));
                }
                let files: Vec<(&Path, u64)> = parts.iter().map(|(p, h)| (p.as_path(), *h)).collect();
                match Image::read(&files, &TOOLCHAIN) {
                    Err(e) => refused.push(e.0),
                    Ok(image) => for i in 0..files.len() {
                        if let Err(e) = image.module_data(i) {
                            refused.push(format!("{}: {e}", files[i].0.display()));
                        }
                    },
                }
                let ir: Vec<_> = ["ir.sig", "ir"].iter().map(|ext| path.with_extension(ext)).filter(|p| p.exists())
                    .map(|p| { let h = std::fs::read_to_string(format!("{}.hash", p.display())).unwrap(); (p, u64::from_str_radix(h.trim(), 16).unwrap()) }).collect();
                let files: Vec<(&Path, u64)> = ir.iter().map(|(p, h)| (p.as_path(), *h)).collect();
                if !files.is_empty() && let Err(e) = Image::read(&files, &TOOLCHAIN) { refused.push(e.0); }
            }
        }
        println!("{modules} modules, {} refusals", refused.len());
        for r in refused.iter().take(20) { println!("  {r}"); }
        assert!(refused.is_empty());
    }
}
