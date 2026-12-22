//! Lean's runtime object layout (`lean.h` of Lean 4.35), so that objects of compacted `.olean` and `.ir`
//! images are used in place next to objects the interpreter allocates.
//!
//! A value is a pointer-sized word: a pointer to an object, or a scalar `n` boxed as `2n + 1`. Objects
//! start with Lean's header; a reference count of 0 marks a persistent object (from an image, or a
//! cached constant), which reference counting never touches.
use num_bigint::BigInt;
use num_traits::ToPrimitive;
use std::alloc::{Layout, alloc, dealloc};
use std::ptr;
use std::sync::atomic::{AtomicU16, AtomicI32, AtomicPtr, AtomicUsize, Ordering};
use crate::layout;

#[repr(C)]
pub struct Header {
    pub(crate) rc: AtomicI32,
    pub(crate) cs_sz: AtomicU16,
    pub other: u8,
    pub tag: u8,
}

impl Header {
    // Heap constructors, arrays and closures have word-aligned sizes. Bit zero
    // records that no child needs further cooperative task sharing. It is
    // independent of reference counts: a local value remains eligible for reuse.
    // Subtract one so rounding a constructor up to its size class still works.
    // Clear the bit on exclusive edits and before publishing to another thread.
    #[inline(always)]
    pub(crate) fn size(&self) -> u16 {
        let size = self.cs_sz.load(Ordering::Relaxed);
        if size & 1 == 0 || self.rc.load(Ordering::Relaxed) == 0 { size } else { size.wrapping_add(1) }
    }
    /// Logical byte size of a non-persistent heap allocation (always 8-byte aligned before `visit_children`).
    #[inline(always)]
    pub(crate) fn heap_size(&self) -> u16 {
        let size = self.cs_sz.load(Ordering::Relaxed);
        size.wrapping_add(size & 1)
    }
    #[inline(always)]
    fn is_visited(&self) -> bool {
        self.cs_sz.load(Ordering::Relaxed) & 1 != 0
    }
    #[inline(always)]
    fn forget_children(&self) {
        let size = self.cs_sz.load(Ordering::Relaxed);
        if size & 1 != 0 { self.cs_sz.store(size.wrapping_add(1), Ordering::Relaxed); }
    }
    #[inline(always)]
    fn visit_children(&self) -> bool {
        let size = self.cs_sz.load(Ordering::Relaxed);
        if size & 1 != 0 { return false; }
        self.cs_sz.store(size.wrapping_sub(1), Ordering::Relaxed);
        true
    }
    #[inline(always)]
    const fn new(rc: i32, cs_sz: u16, other: u8, tag: u8) -> Self {
        Self { rc: AtomicI32::new(rc), cs_sz: AtomicU16::new(cs_sz), other, tag }
    }
    #[inline(always)]
    fn init(&mut self, tag: u8, other: u8, cs_sz: u16) {
        self.rc = AtomicI32::new(1);
        self.cs_sz = AtomicU16::new(cs_sz);
        self.other = other;
        self.tag = tag;
    }
}

#[repr(C)]
struct ArrayHeader {
    header: Header,
    size: usize,
    capacity: usize,
}

#[repr(C)]
struct StringHeader {
    header: Header,
    size: usize,
    capacity: usize,
    length: usize,
}

#[repr(C)]
struct ClosureHeader {
    header: Header,
    fun: usize,
    arity: u16,
    fixed: u16,
}

#[repr(C)]
struct CellValHeader {
    header: Header,
    value: AtomicPtr<Header>,
}

#[repr(C)]
struct CellFunHeader {
    base: CellValHeader,
    fun: AtomicPtr<Header>,
}

#[repr(C)]
struct CellCtxHeader {
    base: CellFunHeader,
    context: AtomicUsize,
}

#[repr(C)]
struct ExternalHeader {
    header: Header,
    kind: AtomicUsize,
    data: AtomicUsize,
}

#[repr(C)]
struct ExternalFieldsHeader {
    base: ExternalHeader,
    tag: AtomicUsize,
    fields: [AtomicPtr<Header>; EXTERNAL_FIELD_COUNT],
}

#[repr(C)]
struct MpzOurHeader {
    header: Header,
    value: BigInt,
}

#[repr(C)]
struct MpzGmpHeader {
    header: Header,
    _alloc: i32,
    size: i32,
    _ptr: usize,
}

const _: () = {
    assert!(std::mem::size_of::<Header>() == layout::HEADER as usize);
    assert!(std::mem::offset_of!(ArrayHeader, size) == layout::ARRAY_SIZE as usize);
    assert!(std::mem::offset_of!(ArrayHeader, capacity) == layout::ARRAY_CAPACITY as usize);
    assert!(std::mem::size_of::<ArrayHeader>() == layout::ARRAY_DATA as usize);
    assert!(std::mem::offset_of!(StringHeader, size) == layout::STRING_SIZE as usize);
    assert!(std::mem::offset_of!(StringHeader, capacity) == layout::STRING_CAPACITY as usize);
    assert!(std::mem::offset_of!(StringHeader, length) == layout::STRING_LENGTH as usize);
    assert!(std::mem::size_of::<StringHeader>() == layout::STRING_DATA as usize);
    assert!(std::mem::offset_of!(ClosureHeader, fun) == layout::CLOSURE_FUN as usize);
    assert!(std::mem::offset_of!(ClosureHeader, arity) == layout::CLOSURE_ARITY as usize);
    assert!(std::mem::offset_of!(ClosureHeader, fixed) == layout::CLOSURE_FIXED as usize);
    assert!(std::mem::size_of::<ClosureHeader>() == layout::CLOSURE_ARGS as usize);
    assert!(std::mem::offset_of!(CellValHeader, value) == layout::CELL_VALUE as usize);
    assert!(std::mem::offset_of!(CellFunHeader, fun) == layout::CELL_FUN as usize);
    assert!(std::mem::offset_of!(CellCtxHeader, context) == layout::CELL_CONTEXT as usize);
    assert!(std::mem::offset_of!(ExternalHeader, kind) == layout::EXTERNAL_KIND as usize);
    assert!(std::mem::offset_of!(ExternalHeader, data) == layout::EXTERNAL_DATA as usize);
    assert!(std::mem::size_of::<ExternalHeader>() == 24);
    assert!(std::mem::offset_of!(ExternalFieldsHeader, tag) == layout::EXTERNAL_TAG as usize);
    assert!(std::mem::offset_of!(ExternalFieldsHeader, fields) == layout::EXTERNAL_FIELDS as usize);
    assert!(std::mem::offset_of!(MpzOurHeader, value) == layout::HEADER as usize);
    assert!(std::mem::offset_of!(MpzGmpHeader, size) == 12);
    assert!(std::mem::size_of::<MpzGmpHeader>() == 24);
};

/// A Lean value: an object pointer or a boxed scalar.
pub type O = *mut Header;

pub const MAX_CTOR_TAG: u8 = 243;
pub const PROMISE: u8 = 244;
pub const CLOSURE: u8 = 245;
pub const ARRAY: u8 = 246;
pub const STRUCT_ARRAY: u8 = 247;
pub const SCALAR_ARRAY: u8 = 248;
pub const STRING: u8 = 249;
pub const MPZ: u8 = 250;
pub const THUNK: u8 = 251;
pub const TASK: u8 = 252;
pub const REF: u8 = 253;
pub const EXTERNAL: u8 = 254;

/// `m_other` of a big number allocated here (its payload is a `BigInt`), as opposed to one of an image
/// (GMP's layout).
const MPZ_OURS: u8 = 0xab;

#[inline(always)]
pub fn is_scalar(o: O) -> bool {
    (o as usize) & 1 == 1
}
#[inline(always)]
pub fn bx(n: usize) -> O {
    std::ptr::without_provenance_mut((n << 1) | 1)
}
#[inline(always)]
pub fn unbx(o: O) -> usize {
    (o as usize) >> 1
}
/// Read the header tag of a live heap object pointer `o`.
///
/// # Safety
/// `o` must be a valid, live, non-scalar Lean heap object pointer.
#[inline(always)]
pub(crate) unsafe fn tag(o: O) -> u8 {
    // SAFETY: caller guarantees `o` is a live non-scalar heap object pointer.
    Ref(o, std::marker::PhantomData::<(&Obj, fn() -> Any)>).tag()
}

/// Under `rc-check`, the object `LEAN_RT_WATCH` names (an address in hexadecimal): its allocation, reference
/// counting, stores and releases are printed with the IR functions running (the addresses of a run are
/// deterministic there, since nothing is freed).
#[cfg(feature = "rc-check")]
pub static WATCH: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
#[inline(always)]
pub fn watch(o: O, what: &str) {
    #[cfg(feature = "rc-check")]
    {
        let w = WATCH.load(std::sync::atomic::Ordering::Relaxed);
        if w != 0 && o as usize == w {
            let (rc, tag) = if is_scalar(o) { (0, 0) } else {
                // SAFETY: `watch` inspects a live watched heap object under `rc-check`.
                let h = unsafe { &*o };
                (h.rc.load(Ordering::Relaxed), h.tag)
            };
            let fr = crate::segv::frames();
            eprintln!("[watch] {what} rc {rc} tag {tag} in {fr}");
        }
    }
    #[cfg(not(feature = "rc-check"))]
    let _ = (o, what);
}

/// The reference count of a freed object under `rc-check`.
#[cfg(feature = "rc-check")]
const POISON: i32 = -0x5eadbeef;

/// Under `rc-check`: whether `o` is a freed object.
#[cfg(feature = "rc-check")]
#[inline(always)]
pub fn is_freed(o: O) -> bool {
    // SAFETY: under `rc-check`, small cells are poisoned in place instead of recycled, so any previously live `o` remains readable.
    !is_scalar(o) && !o.is_null() && unsafe { (*o).rc.load(Ordering::Relaxed) == POISON }
}

/// Under `rc-check`: that `o` (an object) is live.
#[inline(always)]
pub fn check_live(o: O, what: &str) {
    #[cfg(feature = "rc-check")]
    if is_freed(o) {
        // SAFETY: poisoned cells stay mapped under `rc-check`; `raise(SIGSEGV)` invokes the crash reporter.
        unsafe {
            eprintln!("rc-check: {what} of a freed object {o:?} (tag {}), in {}:\n{}", (*o).tag, crate::segv::frames(),
                std::backtrace::Backtrace::force_capture());
            libc::raise(libc::SIGSEGV);
        }
    }
    #[cfg(not(feature = "rc-check"))]
    let _ = (o, what);
}
/// The top bit of `m_other` on an array, scalar array or string: the linearity mark `markLinear` sets. Every copy of
/// a marked value is marked; copying a shared marked value is an error under `LEAN_ABORT_ON_NONLINEAR`.
pub const LINEAR_MARK: u8 = 0x80;
/// Report that a value marked linear (`what` names its kind) is about to be copied because it is shared, when
/// `LEAN_ABORT_ON_NONLINEAR` asks for the check.
pub fn report_nonlinear(what: &str) {
    if std::env::var_os("LEAN_ABORT_ON_NONLINEAR").is_some() {
        // Written to the stream itself, as `lean_internal_panic` does: `eprintln!` goes to a test harness's capture,
        // which the exit discards.
        use std::io::Write;
        let _ = writeln!(std::io::stderr().lock(), "INTERNAL PANIC: {what} was used non-linearly");
        std::process::exit(1);
    }
}

// Allocation.
//
// Cells up to `SMALL` bytes come from per-thread free lists by size class (multiples of 8 bytes), carved from
// chunks; larger ones come from the global allocator. Empty chunks can be returned at declaration boundaries.
// A cell is freed with the size it was allocated with, which `byte_size` recomputes from the object.

const SMALL: usize = 512;
const CHUNK: usize = 1 << 16;
// Bit zero locks the process-wide layout as soon as an allocator starts. All threads use the same
// alignment, including when a cell is released by a thread other than its allocator.
static CHUNK_LAYOUT: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(CHUNK);

/// File builds reclaim declaration scratch between commands. Page-sized chunks keep a retained export
/// from pinning a large scratch chunk. Set the layout before ordinary Lean small-object allocation.
pub fn prepare_file_build_allocator() {
    CHUNK_LAYOUT.compare_exchange(CHUNK, 1 << 12, std::sync::atomic::Ordering::Relaxed,
        std::sync::atomic::Ordering::Relaxed).expect("file-build allocator initialized before Lean objects");
}

/// Cold-path metadata at the start of each aligned chunk. Only its owning thread mutates it.
struct Chunk {
    owner: usize,
    used: usize,
    free: usize,
}

const CHUNK_HEADER: usize = std::mem::size_of::<Chunk>();
static NEXT_OWNER: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(1);

/// Immutable cache objects use their own bump storage for the process lifetime.
struct Permanent {
    next: *mut u8,
    end: *mut u8,
    reserved: usize,
    live: usize,
}

impl Permanent {
    const fn new() -> Self { Self { next: ptr::null_mut(), end: ptr::null_mut(), reserved: 0, live: 0 } }
}

struct Free {
    /// The head of each size class's list; a free cell's first word is the next one.
    heads: [*mut u8; SMALL / 8 + 1],
    /// The unused rest of the current chunk.
    next: *mut u8,
    end: *mut u8,
    /// Lean's heartbeats: the objects counted by kind ([`count_object`]), and what the host adds.
    beats: u64,
    /// The objects whose address Lean code took (`ptrAddrUnsafe`), whatever path ran it ([`addr_uses`]).
    addr_uses: u64,
    /// Monotonic counter bumped on impure operations (cell allocation, shared-cell read, thunk force, task/promise read, etc.).
    impure_epoch: u64,
    /// Bytes in the small-object arena and the unused tails of its completed chunks.
    reserved: usize,
    tails: usize,
    chunks: Vec<*mut Chunk>,
    chunk_size: usize,
    owner: usize,
    reclaim_at: usize,
    permanent: Permanent,
}

impl Free {
    const fn new() -> Self {
        Self { heads: [ptr::null_mut(); SMALL / 8 + 1], next: ptr::null_mut(), end: ptr::null_mut(), beats: 0, addr_uses: 0, impure_epoch: 0, reserved: 0, tails: 0,
            chunks: Vec::new(), chunk_size: 0, owner: 0, reclaim_at: 8 << 20, permanent: Permanent::new() }
    }
}

thread_local! {
    static FREE: std::cell::UnsafeCell<Free> = const { std::cell::UnsafeCell::new(Free::new()) };
    #[cfg(debug_assertions)]
    static FREE_IN_USE: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

/// Borrow this thread's small-object allocator state without reentering it (checked in debug builds).
#[inline(always)]
fn with_free<T>(k: impl FnOnce(&mut Free) -> T) -> T {
    #[cfg(debug_assertions)]
    struct Guard;
    #[cfg(debug_assertions)]
    impl Drop for Guard {
        fn drop(&mut self) { FREE_IN_USE.set(false); }
    }
    #[cfg(debug_assertions)]
    let _guard = {
        assert!(!FREE_IN_USE.replace(true), "reentrant access to thread-local small-object allocator");
        Guard
    };
    // SAFETY: `FREE` is thread-local and never reentered (checked by `FREE_IN_USE` in debug builds).
    FREE.with(|cell| k(unsafe { &mut *cell.get() }))
}

/// In a forked process: this thread's small objects come from chunks of its own. The inherited chunks, their free cells
/// and the current chunk's unused rest are left as they are, shared with the processes forked alike: allocating into
/// them, or counting their cells to release empty ones, would write their pages and so copy them.
pub fn after_fork() {
    with_free(|f| {
        f.heads = [ptr::null_mut(); SMALL / 8 + 1];
        f.next = ptr::null_mut();
        f.end = ptr::null_mut();
        f.chunks = Vec::new();
        f.reserved = 0;
        f.tails = 0;
        f.reclaim_at = 8 << 20;
        // Inherited chunks belong to another owner: this thread neither counts nor releases them.
        f.owner = NEXT_OWNER.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        f.permanent = Permanent::new();
    })
}

/// A small object's shape in the structure census: its tag; for a constructor, its object fields, its scalar bytes and
/// the kinds of its first two fields ([`field_kind`]).
pub type CensusShape = (u8, u16, u16, u16, u16);

/// The kind of a field in a [`CensusShape`]: 0 a boxed scalar, 1 null, else 2 plus the object's tag, plus 0x100 when
/// it is persistent (an image's or a region's).
fn field_kind(x: Ref<'_>) -> u16 {
    if x.is_scalar() { return 0; }
    if x.addr() == 0 { return 1; }
    (if x.is_persistent() { 0x100 } else { 0 }) | (x.obj_tag() as u16 + 2)
}

/// The structure census (`LEAP_STRUCTURE_CENSUS`, census builds only): this thread's live small objects in the chunks
/// it owns, by shape, each with its count and bytes; and the bytes of its free cells. Each cell of a chunk's used part
/// is on a free list or a live object, so the walk steps from cell to cell by [`Ref::cell_size`].
pub fn census_small_objects() -> (rustc_hash::FxHashMap<CensusShape, (usize, usize)>, usize) {
    // SAFETY: on the thread that owns them and between its allocations, the free lists, the chunks and their headers
    // are this allocator's own, as `small_object_memory` reads them; a cell of a chunk's used part not on a free list
    // is a live object, which `Ref::from_raw` borrows for the walk.
    FREE.with(|f| unsafe {
        let f = &*f.get();
        let mut free: rustc_hash::FxHashMap<usize, usize> = Default::default();
        for (class, &head) in f.heads.iter().enumerate() {
            let mut cell = head;
            while !cell.is_null() {
                free.insert(cell as usize, class * 8);
                cell = *(cell as *const *mut u8);
            }
        }
        let (mut shapes, mut free_bytes) = (rustc_hash::FxHashMap::default(), 0usize);
        for &chunk in &f.chunks {
            let start = chunk as usize + CHUNK_HEADER;
            let end = if chunk as usize + f.chunk_size == f.end as usize { f.next as usize } else { start + (*chunk).used };
            let mut p = start;
            while p < end {
                let size = match free.get(&p) {
                    Some(&size) => { free_bytes += size; size }
                    None => {
                        let r = Ref::from_word(p as u64);
                        let size = r.cell_size();
                        let shape = match r.object_kind() {
                            ObjKind::Ctor(t) => {
                                let n = r.num_objs();
                                let kind = |i: usize| if i < n { field_kind(r.field(i)) } else { 0 };
                                (t, n as u16, size.saturating_sub(8 + 8 * n) as u16, kind(0), kind(1))
                            }
                            _ => (r.obj_tag() as u8, 0, 0, 0, 0),
                        };
                        let e = shapes.entry(shape).or_insert((0usize, 0usize));
                        e.0 += 1;
                        e.1 += size;
                        size
                    }
                };
                if size == 0 { break; }
                p += size;
            }
        }
        (shapes, free_bytes)
    })
}

/// Bytes reserved by this thread's small-object allocator.
pub fn small_object_reserved() -> usize { with_free(|f| f.reserved + f.permanent.reserved) }

/// Reserved bytes and live bytes, excluding free-list cells and unused chunk tails. Scans the free lists.
pub fn small_object_memory() -> (usize, usize) {
    with_free(|f| {
        let chunk_size = CHUNK_LAYOUT.load(Ordering::Relaxed) & !1;
        let mut unused = f.tails + (f.end as usize - f.next as usize) + f.chunks.len() * CHUNK_HEADER;
        for (class, &head) in f.heads.iter().enumerate() {
            let mut cell = head;
            while !cell.is_null() {
                // SAFETY: every cell on `f.heads` lies in a `chunk_size`-aligned chunk whose `Chunk` header
                // starts at the aligned base (`owner` is immutable after chunk creation), and its first word holds
                // the next free-list pointer.
                unsafe {
                    let chunk = cell.map_addr(|a| a & !(chunk_size - 1)) as *const Chunk;
                    if (*chunk).owner == f.owner { unused += class * 8; }
                    cell = *(cell as *const *mut u8);
                }
            }
        }
        (f.reserved + f.permanent.reserved, f.reserved - unused + f.permanent.live)
    })
}

/// Return completely empty small-object chunks at a declaration boundary. Geometric scan intervals bound
/// the free-list traversal when live objects occupy most chunks. Allocation and release keep their fast paths.
pub fn release_unused_small_objects() -> usize {
    with_free(|f| {
        if f.reserved < f.reclaim_at { return 0; }
        let released = release_empty_chunks(f);
        f.reclaim_at = (f.reserved + (f.reserved / 2).max(8 << 20)).max(8 << 20);
        released
    })
}

/// Return completely empty small-object chunks whenever reserved bytes exceed 8 MiB, without geometric backoff.
pub fn reclaim_unused_small_objects_now() -> usize {
    with_free(|f| {
        if f.reserved < (8 << 20) { return 0; }
        release_empty_chunks(f)
    })
}

fn release_empty_chunks(f: &mut Free) -> usize {
    if f.chunks.is_empty() { return 0; }
    // SAFETY: `f` is this thread's exclusive allocator state; every chunk in `f.chunks` was allocated with
    // `Layout::from_size_align(chunk_size, chunk_size)` and only this owning thread mutates its `Chunk` counters
    // or deallocates it after unlinking every cell belonging to it from `f.heads`.
    unsafe {
        let chunk_size = f.chunk_size;
        let current = if f.end.is_null() { None } else { Some(f.end.sub(chunk_size)) };
        if let Some(base) = current { (*(base as *mut Chunk)).used = f.next as usize - base as usize - CHUNK_HEADER; }
        for &chunk in &f.chunks { (*chunk).free = 0; }
        for (class, &head) in f.heads.iter().enumerate() {
            let mut cell = head;
            while !cell.is_null() {
                let chunk = cell.map_addr(|a| a & !(chunk_size - 1)) as *mut Chunk;
                // A cross-thread free can place another allocator's cells on this free list. Its immutable
                // owner is readable, but only this thread's chunk counters may be read or modified.
                if (*chunk).owner == f.owner { (*chunk).free += class * 8; }
                cell = *(cell as *const *mut u8);
            }
        }
        let empty = f.chunks.iter().filter(|&&chunk| {
            #[cfg(feature = "heap-check")]
            if (*chunk).free > (*chunk).used { heap_check::overfull(chunk as *mut u8, (*chunk).free, (*chunk).used); }
            debug_assert!((*chunk).free <= (*chunk).used);
            (*chunk).free == (*chunk).used
        }).count();
        if empty == 0 { return 0; }
        // Unlink every cell of an empty chunk before returning any chunk to the allocator.
        for (_class, head) in f.heads.iter_mut().enumerate() {
            let mut link = head as *mut *mut u8;
            let _list = link;
            let mut cell = *link;
            while !cell.is_null() {
                let next = *(cell as *const *mut u8);
                let chunk = cell.map_addr(|a| a & !(chunk_size - 1)) as *mut Chunk;
                if (*chunk).owner == f.owner && (*chunk).free == (*chunk).used {
                    *link = next;
                    #[cfg(feature = "heap-check")]
                    if link != _list { heap_check::relinked(link as *mut u8, _class); }
                } else {
                    link = cell as *mut *mut u8;
                }
                cell = next;
            }
        }
        f.chunks.retain(|&chunk| {
            if (*chunk).free != (*chunk).used { return true; }
            if current.is_some_and(|base| chunk as usize == base as usize) {
                f.next = ptr::null_mut();
                f.end = ptr::null_mut();
            } else {
                f.tails -= chunk_size - CHUNK_HEADER - (*chunk).used;
            }
            dealloc(chunk as *mut u8, Layout::from_size_align_unchecked(chunk_size, chunk_size));
            false
        });
        let released = empty * chunk_size;
        f.reserved -= released;
        released
    }
}

/// The calling thread's small-object free lists and heartbeat count, for code that allocates inline (native code):
/// `heads[c]` lists the free cells of `8c` bytes, up to [`SMALL_BYTES`]. Inline allocation pops a cell and counts a
/// heartbeat, as `alloc_ctor` does (a constructor object is counted), and calls `alloc_ctor` when the list is empty.
pub fn small_lists() -> (*mut *mut u8, *mut u64) {
    with_free(|f| (f.heads.as_mut_ptr(), &mut f.beats as *mut u64))
}

/// The largest cell size of the small-object free lists.
pub const SMALL_BYTES: usize = SMALL;

/// One heartbeat for an object of a kind Lean's runtime makes with `lean_alloc_small_object` (constructor objects,
/// thunks, tasks, promises, references, externals, big numbers), at any size. Closures, arrays, scalar arrays and
/// strings (`lean_alloc_object`) are not counted.
#[inline(always)]
pub fn count_object() {
    add_heartbeats(1)
}

/// How many times this thread's Lean code took an object's address (`ptrAddrUnsafe`). What such code does can depend
/// on where objects were allocated, so its heartbeats can differ between identical runs, as stock's do
/// (ideas/heartbeats.md, G3).
pub fn addr_uses() -> u64 {
    with_free(|f| f.addr_uses)
}
/// An object's address taken: [`addr_uses`].
#[inline(always)]
pub fn note_addr_use() {
    with_free(|f| f.addr_uses += 1)
}
/// [`addr_uses`]' cell, which native code increments.
pub fn addr_uses_cell() -> *mut u64 {
    with_free(|f| &mut f.addr_uses as *mut u64)
}

/// This thread's heartbeat count (`IO.getNumHeartbeats`).
pub fn heartbeats() -> u64 {
    with_free(|f| f.beats)
}
/// Count `n` more heartbeats: the host's allocations Lean's would make.
#[inline(always)]
pub fn add_heartbeats(n: u64) {
    with_free(|f| f.beats += n)
}
/// `IO.setNumHeartbeats`.
pub fn set_heartbeats(n: u64) {
    with_free(|f| f.beats = n)
}

/// Under `heap-check`: the integrity of the small-object free lists. A free cell of `8 * class` bytes, `class` at least 2,
/// holds after its link a check word of its address and link, and [`heap_check::FILL`] in its other words.
#[cfg(feature = "heap-check")]
pub mod heap_check {
    const KEY: usize = 0x9e37_79b9_7f4a_7c15;
    pub const FILL: usize = 0xf7ee_f7ee_f7ee_f7ee;

    fn check_word(cell: usize, next: usize) -> usize {
        next ^ cell.rotate_left(17) ^ KEY
    }

    fn holds_free_marks(words: &[usize], cell: usize) -> bool {
        words[1] == check_word(cell, words[0]) && words[2..].iter().all(|&w| w == FILL)
    }

    #[cold]
    fn report(what: &str, cell: *mut u8, class: usize, words: &[usize]) -> ! {
        let shown: Vec<String> = words.iter().take(16).map(|w| format!("{w:#018x}")).collect();
        eprintln!("heap-check: a free cell of {} bytes at {cell:?} {what}; its words: {}\nin {}:\n{}", 8 * class,
            shown.join(" "), crate::segv::frames(), std::backtrace::Backtrace::force_capture());
        std::process::abort()
    }

    /// Before `cell` of `8 * class` bytes joins a free list: it is not free already.
    ///
    /// # Safety
    /// `cell` must be an 8-byte aligned small-allocator cell of `8 * class` readable words.
    pub unsafe fn freeing(cell: *mut u8, class: usize) {
        if class < 2 { return; }
        // SAFETY: caller guarantees `cell` is 8-byte aligned and valid for `class` readable words.
        let words = unsafe { std::slice::from_raw_parts(cell as *const usize, class) };
        if holds_free_marks(words, cell as usize) {
            report("is freed again", cell, class, words);
        }
    }

    /// `cell`, of `8 * class` bytes, is free with the link it now holds.
    ///
    /// # Safety
    /// `cell` must be an exclusively owned 8-byte aligned free cell of `8 * class` bytes whose first word is its link.
    pub unsafe fn mark(cell: *mut u8, class: usize) {
        if class < 2 { return; }
        // SAFETY: caller guarantees exclusive access to `class` words at `cell`.
        let words = unsafe { std::slice::from_raw_parts_mut(cell as *mut usize, class) };
        words[1] = check_word(cell as usize, words[0]);
        words[2..].fill(FILL);
    }

    /// `cell`, of `8 * class` bytes, leaves its free list: it holds what freeing it left.
    ///
    /// # Safety
    /// `cell` must be an 8-byte aligned free-list cell of `8 * class` readable words.
    pub unsafe fn taking(cell: *mut u8, class: usize) {
        if class < 2 { return; }
        // SAFETY: caller guarantees `cell` is 8-byte aligned and valid for `class` readable words.
        let words = unsafe { std::slice::from_raw_parts(cell as *const usize, class) };
        if !holds_free_marks(words, cell as usize) {
            report("was written after it was freed", cell, class, words);
        }
    }

    /// Chunk reclamation found more free bytes on this thread's lists in the chunk at `chunk` than it ever handed out:
    /// a cell of it is on the lists twice.
    #[cold]
    pub fn overfull(chunk: *mut u8, free: usize, used: usize) -> ! {
        eprintln!("heap-check: the chunk at {chunk:?} has {free} bytes on the free lists of the {used} it handed out (a cell \
            listed twice)\nin {}:\n{}", crate::segv::frames(), std::backtrace::Backtrace::force_capture());
        std::process::abort()
    }

    /// `cell`, of `8 * class` bytes, links to another cell now: its check word follows.
    ///
    /// # Safety
    /// `cell` must be an exclusively owned 8-byte aligned free-list cell of `8 * class` bytes.
    pub unsafe fn relinked(cell: *mut u8, class: usize) {
        if class < 2 { return; }
        // SAFETY: caller guarantees exclusive access to `class` words at `cell`.
        let words = unsafe { std::slice::from_raw_parts_mut(cell as *mut usize, class) };
        words[1] = check_word(cell as usize, words[0]);
    }
}

/// Allocate an 8-byte aligned cell of at least `sz` bytes (`sz > 0`) from this thread's free lists or the global allocator.
#[inline(always)]
pub(crate) fn raw_alloc(sz: usize) -> O {
    debug_assert!(sz > 0);
    if sz > SMALL {
        return big_alloc(sz);
    }
    let c = (sz + 7) / 8;
    with_free(|f| {
        let h = f.heads[c];
        if !h.is_null() {
            // SAFETY: `h` is the head of size-class `c`'s free list, exclusively owned by this thread;
            // its first word holds the next free-list link and its memory is `8 * c` bytes, 8-byte aligned.
            unsafe {
                #[cfg(feature = "heap-check")]
                heap_check::taking(h, c);
                f.heads[c] = *(h as *mut *mut u8);
            }
            return h.cast();
        }
        carve(f, 8 * c)
    })
}

/// Allocate a cache object from bump-allocated process-lifetime storage.
fn permanent_alloc(sz: usize) -> O {
    debug_assert!(sz > 0);
    if sz > SMALL { return big_alloc(sz); }
    with_free(|f| {
        let p = &mut f.permanent;
        let bytes = align8(sz);
        // SAFETY: `p.next..p.end` is a valid bump slice of an 8-byte aligned `CHUNK`-byte allocation.
        unsafe {
            if p.end as usize - (p.next as usize) < bytes {
                let chunk = alloc(Layout::from_size_align_unchecked(CHUNK, 8));
                if chunk.is_null() { panic!("out of memory"); }
                p.next = chunk;
                p.end = chunk.add(CHUNK);
                p.reserved += CHUNK;
            }
            let object = p.next;
            p.next = object.add(bytes);
            p.live += bytes;
            object.cast()
        }
    })
}

#[cold]
fn carve(f: &mut Free, sz: usize) -> O {
    if f.chunk_size == 0 {
        f.chunk_size = CHUNK_LAYOUT.fetch_or(1, std::sync::atomic::Ordering::Relaxed) & !1;
    }
    let chunk_size = f.chunk_size;
    // SAFETY: `f` is exclusively borrowed; new chunks are allocated with power-of-two size/alignment `chunk_size`,
    // initialized with a `Chunk` header at offset 0, and carved sequentially up to `f.end`.
    unsafe {
        if (f.end as usize) - (f.next as usize) < sz {
            if !f.next.is_null() {
                (**f.chunks.last().expect("current small-object chunk")).used =
                    f.next as usize - (f.end as usize - chunk_size) - CHUNK_HEADER;
            }
            f.tails += (f.end as usize) - (f.next as usize);
            f.reserved += chunk_size;
            f.next = alloc(Layout::from_size_align_unchecked(chunk_size, chunk_size));
            if f.next.is_null() { panic!("out of memory"); }
            f.end = f.next.add(chunk_size);
            if f.owner == 0 { f.owner = NEXT_OWNER.fetch_add(1, std::sync::atomic::Ordering::Relaxed); }
            let chunk = f.next as *mut Chunk;
            chunk.write(Chunk { owner: f.owner, used: 0, free: 0 });
            f.chunks.push(chunk);
            f.next = f.next.add(CHUNK_HEADER);
        }
        let p = f.next;
        f.next = p.add(sz);
        p.cast()
    }
}

#[cold]
fn big_alloc(sz: usize) -> O {
    let layout = Layout::from_size_align(align8(sz), 8).expect("valid Lean object layout");
    // SAFETY: `layout` has non-zero size (`sz > SMALL`) and 8-byte alignment.
    let p = unsafe { alloc(layout).cast::<Header>() };
    if p.is_null() {
        panic!("out of memory");
    }
    p
}

/// Return a dead cell `o` of allocation size `sz` to its small-object free list or global allocator.
///
/// # Safety
/// `o` must have been allocated by `raw_alloc(sz)` (with the same `sz`), have no remaining live references,
/// and have already had any owned Rust payload (`BigInt`/finalizer) dropped.
#[inline(always)]
unsafe fn raw_free(o: O, sz: usize, free: Option<&mut Free>) {
    #[cfg(feature = "rc-check")]
    // SAFETY: caller guarantees exclusive dead cell `o`; under `rc-check` cells are poisoned in place rather than freed.
    unsafe {
        let _ = (sz, free);
        (*o).rc.store(POISON, Ordering::Relaxed);
    }
    #[cfg(not(feature = "rc-check"))]
    if sz > SMALL {
        let layout = Layout::from_size_align(align8(sz), 8).expect("valid Lean object layout");
        // SAFETY: `o` was allocated by `big_alloc(sz)` with `layout` and has no remaining references.
        unsafe { dealloc(o as *mut u8, layout); }
    } else {
        let c = (sz + 7) / 8;
        let push = |f: &mut Free| {
            // SAFETY: `o` is a dead `8 * c`-byte small cell pushed onto this thread's free list.
            unsafe {
                #[cfg(feature = "heap-check")]
                heap_check::freeing(o as *mut u8, c);
                *(o as *mut *mut u8) = f.heads[c];
                #[cfg(feature = "heap-check")]
                heap_check::mark(o as *mut u8, c);
                f.heads[c] = o as *mut u8;
            }
        };
        match free {
            Some(f) => push(f),
            None => with_free(push),
        }
    }
}
#[inline(always)]
fn align8(n: usize) -> usize {
    (n + 7) & !7
}

/// Allocate a constructor cell of `tag`, `num_objs` uninitialized object slots, and `scalar_sz` zeroed scalar bytes.
#[inline(always)]
fn alloc_ctor_cell(tag: u8, num_objs: usize, scalar_sz: usize, permanent: bool) -> O {
    let sz = align8(8 + 8 * num_objs + scalar_sz);
    let o = if permanent { permanent_alloc(sz) } else { count_object(); raw_alloc(sz) };
    // SAFETY: `o` is a freshly allocated exclusive cell of `sz` bytes (`sz >= 8 + 8 * num_objs`, 8-byte aligned).
    unsafe {
        (*o).init(tag, num_objs as u8, sz as u16);
        if permanent { (*o).rc.store(0, Ordering::Relaxed); }
        let w = (o as *mut u64).add(1 + num_objs);
        match (sz - 8 - 8 * num_objs) / 8 {
            0 => {}
            1 => *w = 0,
            2 => {
                *w = 0;
                *w.add(1) = 0;
            }
            n => ptr::write_bytes(w, 0, n),
        }
        watch(o, "alloc_ctor");
    }
    o
}

/// `lean_alloc_ctor`, with the scalar area zeroed (fields not set read as 0, `false`).
///
/// # Safety
/// The returned constructor's `num_objs` object slots are uninitialized; the caller must initialize all of them
/// before exposing the object to GC/RC or dropping it.
pub(crate) unsafe fn alloc_ctor(tag: u8, num_objs: usize, scalar_sz: usize) -> O {
    alloc_ctor_cell(tag, num_objs, scalar_sz, false)
}

/// Allocate a constructor cell of `tag`, `num_objs` object slots populated from `fields`, and `scalar_sz` trailing
/// scalar bytes (leading `scalars.len()` copied from `scalars`, the rest zeroed).
#[inline(always)]
fn alloc_ctor_fields(
    tag: u8,
    fields: impl ExactSizeIterator<Item = O>,
    scalar_sz: usize,
    scalars: &[u8],
    permanent: bool,
) -> O {
    let num_objs = fields.len();
    assert!(
        tag <= MAX_CTOR_TAG && num_objs <= u8::MAX as usize && scalars.len() <= scalar_sz,
        "valid constructor header"
    );
    let o = alloc_ctor_cell(tag, num_objs, scalar_sz, permanent);
    // SAFETY: `o` is a fresh exclusive constructor cell of `num_objs` object slots followed by at least `scalar_sz`
    // scalar bytes; all `num_objs` slots and `scalars` are written before exposing `o`.
    unsafe {
        let base = o as *mut u8;
        let slots = std::slice::from_raw_parts_mut(base.add(layout::HEADER as usize) as *mut O, num_objs);
        let mut written = 0usize;
        for (slot, raw) in slots.iter_mut().zip(fields) {
            watch(raw, "stored by ctor");
            *slot = raw;
            written += 1;
        }
        debug_assert_eq!(written, num_objs, "ExactSizeIterator length mismatch");
        if !scalars.is_empty() {
            ptr::copy_nonoverlapping(scalars.as_ptr(), base.add(layout::HEADER as usize + 8 * num_objs), scalars.len());
        }
    }
    o
}

/// A persistent 2-field constructor with one `u64` scalar for process-lifetime, context-independent caches.
/// Not counted: whether a cache already holds an object depends on what the process did before, and the cache is the
/// runtime's own, not an allocation of the Lean code it serves.
pub fn cached_ctor_u64(tag: u8, a: Ref<'static>, b: Ref<'static>, scalar: u64) -> Ref<'static> {
    let o = alloc_ctor_fields(tag, [a.0, b.0].into_iter(), 8, &scalar.to_ne_bytes(), true);
    Ref(o, std::marker::PhantomData)
}

/// Write object field `i` of constructor `o` without dropping the prior value (used by `region.rs` when clearing a root).
///
/// # Safety
/// `o` must be a live constructor with `i < num_objs` and no conflicting Rust references to field `i`.
#[inline(always)]
pub(crate) unsafe fn ctor_set(o: O, i: usize, v: O) {
    watch(o, "ctor_set");
    watch(v, "stored by ctor_set");
    // SAFETY: caller guarantees `o` is a live constructor and `i < num_objs`.
    unsafe { *((o as *mut u8).add(layout::HEADER as usize) as *mut O).add(i) = v }
}

/// [`empty_array_literal`], borrowed for good.
#[inline(always)]
pub fn empty_array() -> Ref<'static> {
    Ref(empty_array_literal(), std::marker::PhantomData)
}

/// The closed Lean literal `#[]`. Like an array in a compacted image, it is shared and updates copy it.
#[inline(always)]
fn empty_array_literal() -> O {
    static EMPTY: ArrayHeader = ArrayHeader {
        header: Header::new(0, 0, 0, ARRAY),
        size: 0,
        capacity: 0,
    };
    (&raw const EMPTY as *const Header).cast_mut()
}

/// Allocate an array object with `size` uninitialized slots and room for `cap` elements.
fn alloc_array_raw(size: usize, cap: usize) -> *mut ArrayHeader {
    alloc_array_with(size, cap, false, std::iter::empty())
}

/// Allocate an array object with room for `cap` elements, populating the first `items.len()` slots.
#[inline(always)]
fn alloc_array_with(
    size: usize,
    cap: usize,
    permanent: bool,
    items: impl ExactSizeIterator<Item = O>,
) -> *mut ArrayHeader {
    let n = items.len();
    assert!(n <= cap, "array items exceed capacity");
    let sz = 24 + 8 * cap;
    let p = if permanent { permanent_alloc(sz) } else { raw_alloc(sz) } as *mut ArrayHeader;
    // SAFETY: `p` is a fresh 8-byte aligned cell of `24 + 8 * cap` bytes (`n <= cap`).
    unsafe {
        p.write(ArrayHeader {
            header: Header::new(if permanent { 0 } else { 1 }, 0, 0, ARRAY),
            size: size.max(n),
            capacity: cap,
        });
        if n > 0 {
            let data = (p as *mut u8).add(layout::ARRAY_DATA as usize) as *mut O;
            let mut written = 0usize;
            for (i, raw) in items.enumerate() {
                *data.add(i) = raw;
                written += 1;
            }
            debug_assert_eq!(written, n, "ExactSizeIterator length mismatch");
        }
    }
    p
}

/// Allocate a scalar array object of `elem`-byte elements with `size` elements and room for `cap`.
fn alloc_sarray_raw(elem: usize, size: usize, cap: usize) -> *mut ArrayHeader {
    let p = raw_alloc(24 + elem * cap) as *mut ArrayHeader;
    // SAFETY: `p` is a fresh 8-byte aligned cell of `24 + elem * cap` bytes.
    unsafe {
        p.write(ArrayHeader { header: Header::new(1, 0, elem as u8, SCALAR_ARRAY), size, capacity: cap });
    }
    p
}

/// A string object for `s`, with capacity `cap` bytes (at least `s.len() + 1`).
fn alloc_string_cap(s: &[u8], cap: usize, len_chars: usize) -> O {
    assert!(cap >= s.len() + 1, "string capacity must fit bytes and terminator");
    let o = raw_alloc(32 + cap);
    init_string_cell(o, s, cap, len_chars, 1);
    o
}

#[inline(always)]
fn init_string_cell(o: O, s: &[u8], cap: usize, len_chars: usize, rc: i32) {
    // SAFETY: callers (`alloc_string_cap` and `cached_string`) pass a freshly allocated exclusive cell of `32 + cap` bytes with `cap >= s.len() + 1`.
    unsafe {
        (o as *mut StringHeader).write(StringHeader {
            header: Header::new(rc, 0, 0, STRING),
            size: s.len() + 1,
            capacity: cap,
            length: len_chars,
        });
        let data = (o as *mut u8).add(layout::STRING_DATA as usize);
        ptr::copy_nonoverlapping(s.as_ptr(), data, s.len());
        *data.add(s.len()) = 0;
    }
}

/// A persistent string in immutable-cache storage, borrowed for the rest of the process.
pub fn cached_string(s: &str) -> Ref<'static> {
    let cap = s.len() + 1;
    let o = permanent_alloc(32 + cap);
    init_string_cell(o, s.as_bytes(), cap, s.chars().count(), 0);
    Ref(o, std::marker::PhantomData)
}

/// Allocate a closure header with `fixed` uninitialized argument slots.
fn alloc_closure_raw(fun: usize, arity: u16, fixed: u16) -> *mut ClosureHeader {
    let p = raw_alloc(24 + 8 * fixed as usize) as *mut ClosureHeader;
    // SAFETY: `p` is a fresh 8-byte aligned cell of `24 + 8 * fixed` bytes.
    unsafe {
        p.write(ClosureHeader { header: Header::new(1, 0, 0, CLOSURE), fun, arity, fixed });
    }
    p
}

/// Read the function id of closure `o` (for `region.rs`).
///
/// # Safety
/// `o` must be a live `CLOSURE` object pointer.
#[inline(always)]
pub(crate) unsafe fn closure_fun(o: O) -> usize {
    // SAFETY: caller guarantees `o` is a live `CLOSURE`.
    Ref(o, std::marker::PhantomData::<(&Obj, fn() -> Any)>).closure_parts().expect("closure").0.fun
}
/// Read the arity of closure `o` (for `region.rs`).
///
/// # Safety
/// `o` must be a live `CLOSURE` object pointer.
#[inline(always)]
pub(crate) unsafe fn closure_arity(o: O) -> usize {
    // SAFETY: caller guarantees `o` is a live `CLOSURE`.
    Ref(o, std::marker::PhantomData::<(&Obj, fn() -> Any)>).closure_parts().expect("closure").0.arity as usize
}
/// Read the fixed-argument count of closure `o` (for `region.rs`).
///
/// # Safety
/// `o` must be a live `CLOSURE` object pointer.
#[inline(always)]
pub(crate) unsafe fn closure_fixed(o: O) -> usize {
    // SAFETY: caller guarantees `o` is a live `CLOSURE`.
    Ref(o, std::marker::PhantomData::<(&Obj, fn() -> Any)>).closure_parts().expect("closure").0.fixed as usize
}
/// Pointer to the captured-argument array of closure `o` (for `region.rs`).
///
/// # Safety
/// `o` must be a live `CLOSURE` object pointer.
#[inline(always)]
pub(crate) unsafe fn closure_args(o: O) -> *mut O {
    // SAFETY: caller guarantees `o` is a live `CLOSURE`; arguments start at `layout::CLOSURE_ARGS`.
    unsafe { (o as *mut u8).add(layout::CLOSURE_ARGS as usize) as *mut O }
}

/// The `other` byte of a cell with a context word (`cell_context`).
pub const CELL_CONTEXT_MARK: u8 = 0xc7;
/// A cooperative task shares the cell's contents without sharing the cell across OS threads.
/// A raw context with this bit set cannot match a native invocation, so compiled reference
/// writes take the runtime path and propagate sharing to the new value.
const TASK_SHARED_CELL: usize = 1 << (usize::BITS - 1);
/// An imported thunk's work belongs to the import. This is independent of
/// task sharing, which must traverse the closure and its captures.
const IMPORT_THUNK: usize = TASK_SHARED_CELL >> 1;
/// A cell whose contents may be read outside the native context that created it.
pub const ESCAPED_CONTEXT: usize = IMPORT_THUNK - 1;

static GLOBAL_HAS_IMPURE: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

/// Monotonic counter bumped whenever the current thread allocates a cell, reads a shared/persistent cell,
/// forces a thunk, reads a task or promise, initializes a global constant, or mints/returns a local handle
/// or extension version handle. Used to certify pure immutable fold outputs in O(1).
#[inline(always)]
pub fn impure_epoch() -> u64 {
    with_free(|f| f.impure_epoch)
}

#[inline(always)]
pub fn mark_impure() {
    with_free(|f| f.impure_epoch = f.impure_epoch.wrapping_add(1));
}

/// [`impure_epoch`]'s cell, which native code increments when allocating a cell inline.
pub fn impure_epoch_cell() -> *mut u64 {
    with_free(|f| &mut f.impure_epoch as *mut u64)
}

#[inline(always)]
pub fn global_has_impure() -> bool {
    GLOBAL_HAS_IMPURE.load(Ordering::Relaxed)
}

pub fn mark_global_impure() {
    GLOBAL_HAS_IMPURE.store(true, Ordering::Relaxed);
}

/// A one-field cell: `ST.Ref`, `Thunk`, `Task` or `Promise` (value, optional function/action, native context).
/// The runtime's allocation appends a native context identity to Lean's cell layout.
fn alloc_cell(tag: u8, v: Option<Obj>, f: Option<Obj>, context: usize, shared: bool) -> Obj {
    count_object();
    mark_impure();
    let p = raw_alloc(32) as *mut CellCtxHeader;
    // SAFETY: `p` is a fresh exclusive 32-byte cell initialized as `CellCtxHeader`, taking ownership of `v` and `f`.
    unsafe {
        p.write(CellCtxHeader {
            base: CellFunHeader {
                base: CellValHeader {
                    header: Header::new(if shared { -1 } else { 1 }, 32, CELL_CONTEXT_MARK, tag),
                    value: AtomicPtr::new(v.map_or(ptr::null_mut(), Obj::into_raw)),
                },
                fun: AtomicPtr::new(f.map_or(ptr::null_mut(), Obj::into_raw)),
            },
            context: AtomicUsize::new(context),
        });
    }
    Obj(p.cast(), std::marker::PhantomData)
}

/// A task's result and action are published between schedulers. Pending tasks have shared counts from creation.
// Heap values are eight-byte aligned and boxed scalars are odd, so this word cannot be a Lean value.
const OBSERVED_PENDING_TASK: O = std::ptr::without_provenance_mut(2);
const CONVERTED_TASK_RESULT: usize = 1;
const STABLE_TASK_RESULT: usize = 2;
const SHARED_PROMISE_RESOLVER: usize = 4;
/// `Task.pure` keeps a local value until the task itself escapes. Scheduled tasks and
/// promises share their results when they resolve (`task_manager::resolve_core`).
const LOCAL_TASK_RESULT: usize = 8;
const TASK_OWNER_SHIFT: u32 = 4;
pub(crate) const MAX_RUNTIME_ID: usize = usize::MAX >> TASK_OWNER_SHIFT;

/// Result of attempting to publish a local task result before another runtime observes the task.
pub enum TaskLocalPublish {
    Published,
    Observed(Obj),
    AlreadyResolved,
}

/// An external object: a kind and a payload, both chosen by the host (store handles).
fn alloc_external(kind: usize, data: usize, other: u8) -> O {
    count_object();
    let p = raw_alloc(std::mem::size_of::<ExternalHeader>()) as *mut ExternalHeader;
    // SAFETY: `p` is a fresh exclusive 24-byte cell initialized as `ExternalHeader`.
    unsafe {
        p.write(ExternalHeader {
            header: Header::new(1, 24, other, EXTERNAL),
            kind: AtomicUsize::new(kind),
            data: AtomicUsize::new(data),
        });
    }
    p.cast()
}

const EXTERNAL_OWNED: u8 = 1;
const EXTERNAL_SYNC: u8 = 4;
static EXTERNAL_FINALIZERS: [std::sync::OnceLock<(std::any::TypeId, fn(usize))>; 256] =
    [const { std::sync::OnceLock::new() }; 256];
use crate::native::{EXTERNAL_FIELDS, EXTERNAL_FIELD_COUNT};

/// An `EXTERNAL_FIELDS` external (`native::EXTERNAL_FIELDS`) of constructor tag `tag`, with no fields known yet.
fn alloc_external_fields(kind: usize, data: usize, tag: usize) -> O {
    let size = std::mem::size_of::<ExternalFieldsHeader>();
    count_object();
    let p = raw_alloc(size) as *mut ExternalFieldsHeader;
    // SAFETY: `p` is a fresh exclusive cell of `size` bytes initialized as `ExternalFieldsHeader`.
    unsafe {
        p.write(ExternalFieldsHeader {
            base: ExternalHeader {
                header: Header::new(1, size as u16, EXTERNAL_FIELDS, EXTERNAL),
                kind: AtomicUsize::new(kind),
                data: AtomicUsize::new(data),
            },
            tag: AtomicUsize::new(tag + 1),
            fields: [const { AtomicPtr::new(ptr::null_mut()) }; EXTERNAL_FIELD_COUNT],
        });
    }
    p.cast()
}

/// A big number (`Nat` beyond `2^63 - 1`, `Int` beyond 32 bits).
fn alloc_mpz(v: BigInt, permanent: bool) -> O {
    let sz = std::mem::size_of::<MpzOurHeader>();
    let p = if permanent { permanent_alloc(sz) } else { count_object(); raw_alloc(sz) } as *mut MpzOurHeader;
    // SAFETY: `p` is a fresh exclusive cell of `size_of::<MpzOurHeader>()` bytes.
    unsafe {
        p.write(MpzOurHeader { header: Header::new(if permanent { 0 } else { 1 }, 0, MPZ_OURS, MPZ), value: v });
    }
    p.cast()
}

/// A persistent big-number object (`MPZ`) for runtime caches, allocated without charging heartbeats.
pub fn cached_big_int(v: BigInt) -> Ref<'static> {
    Ref(alloc_mpz(v, true), std::marker::PhantomData)
}


// Owned and borrowed values.

/// The type of a handle whose Lean type is not known to the host: a type parameter's value, or code that has not
/// moved to typed handles yet. Typed handles name the Lean type with a marker from [`crate::view`] and
/// [`crate::views`].
pub enum Any {}

/// A Lean value type whose handles ([`Obj<T>`], [`Ref<'a, T>`]) may be type-erased or passed to a Lean call.
///
/// Monadic and frame result wrappers ([`crate::views::EstOut`], [`crate::views::StateResult`],
/// [`crate::views::FrameOut`]) deliberately do not implement `Erasable`, so an unwrapped `IO` / `EStateM` result
/// cannot be erased or passed as an argument to compiled Lean code without unwrapping it first.
pub trait Erasable {}

impl Erasable for Any {}

/// An owned reference to a Lean value of type `T`: released when dropped, another one taken only by [`Obj::clone`].
#[repr(transparent)]
pub struct Obj<T = Any>(O, std::marker::PhantomData<fn() -> T>);

/// An owned Lean value in transit between runtimes.
pub struct PublishedObj<T = Any> {
    obj: Option<Obj<T>>,
    /// Process that created this handoff via [`PublishedObj::new`], which may carry a pending task or promise.
    transit_pid: Option<u32>,
}

// SAFETY: construction marks the reachable heap objects for shared reference
// counting and requires host-specific payloads to be valid on the receiver.
unsafe impl<T> Send for PublishedObj<T> {}

impl<T> PublishedObj<T> {
    /// Prepare an object to cross a thread boundary.
    ///
    /// # Safety
    /// The caller owns every positive-count object that marking visits. All reachable
    /// host payloads and closures must be meaningful on the receiver and safe to drop
    /// there. A pending task's result can be awaited by another runtime.
    pub unsafe fn new(object: Obj<T>) -> Self {
        object.mark_mt();
        let pid = std::process::id();
        crate::tasks::transit_enter(pid);
        Self { obj: Some(object), transit_pid: Some(pid) }
    }

    /// Prepare a pure value (no externals, closures, cells, thunks, promises, or tasks) to cross a thread boundary.
    pub fn pure(object: Obj<T>) -> Result<Self, String> {
        let mut stack = vec![object.borrow().erase_any()];
        let mut seen = rustc_hash::FxHashSet::default();
        while let Some(o) = stack.pop() {
            if o.is_scalar() || o.is_persistent() || !seen.insert(o.addr()) { continue; }
            match o.object_kind() {
                ObjKind::Ctor(_) | ObjKind::Array => stack.extend(o.children()),
                ObjKind::String | ObjKind::ScalarArray | ObjKind::BigNum => {}
                k => return Err(format!("cannot publish {k:?} across runtimes")),
            }
        }
        mark_mt(object.0);
        Ok(Self { obj: Some(object), transit_pid: None })
    }

    /// Take a runtime-local reference to a published immutable root.
    pub fn acquire(&self) -> Obj<T> {
        assert!(self.transit_pid.is_none(), "a pending task handoff has a single receiver");
        self.obj.as_ref().expect("published object").clone()
    }

    pub fn into_obj(mut self) -> Obj<T> { self.obj.take().expect("published object") }
}

impl<T> Drop for PublishedObj<T> {
    fn drop(&mut self) {
        drop(self.obj.take());
        if let Some(pid) = self.transit_pid.take() {
            crate::tasks::transit_leave(pid);
        }
    }
}

impl Obj {
    /// Take over an owned reference encoded as a machine word.
    ///
    /// # Safety
    /// `w` must encode either a boxed scalar (odd word) or a valid, live Lean heap object pointer whose ownership
    /// (one reference count) is transferred to the returned `Obj`.
    #[inline(always)]
    pub unsafe fn from_word(w: u64) -> Obj {
        Obj(std::ptr::with_exposed_provenance_mut(w as usize), std::marker::PhantomData)
    }
    /// The scalar `n`, boxed.
    #[inline(always)]
    pub fn scalar(n: usize) -> Obj {
        Obj(bx(n), std::marker::PhantomData)
    }
    /// A constructor of tag `tag` with the object fields `fields`, which it takes over, and `scalar_sz` bytes of
    /// scalars, zeroed.
    #[inline(always)]
    pub fn ctor<const N: usize>(tag: u8, fields: [Obj; N], scalar_sz: usize) -> Obj {
        Obj::ctor_of(tag, fields.into_iter(), scalar_sz)
    }
    /// [`Obj::ctor`] with as many object fields as `fields` yields.
    #[inline(always)]
    pub fn ctor_of(tag: u8, fields: impl ExactSizeIterator<Item = Obj>, scalar_sz: usize) -> Obj {
        Obj(alloc_ctor_fields(tag, fields.map(Obj::into_raw), scalar_sz, &[], false), std::marker::PhantomData)
    }
    /// Install a constructor's scalar area with its newly bound object fields.
    #[inline]
    pub(crate) fn ctor_with_scalars(tag: u8, fields: impl ExactSizeIterator<Item = Obj>, bytes: &[u8]) -> Obj {
        Obj(alloc_ctor_fields(tag, fields.map(Obj::into_raw), bytes.len(), bytes, false), std::marker::PhantomData)
    }

    /// A constructor of tag `tag`, `num_objs` object fields produced by `f(0..num_objs)`, and `scalar_sz` zeroed scalar bytes.
    #[inline(always)]
    pub fn ctor_from_fn(tag: u8, num_objs: usize, scalar_sz: usize, mut f: impl FnMut(usize) -> Obj) -> Obj {
        Self::ctor_of(tag, (0..num_objs).map(|i| f(i)), scalar_sz)
    }
    /// A string object for `s`.
    #[inline(always)]
    pub fn string(s: &str) -> Obj {
        Obj(alloc_string_cap(s.as_bytes(), s.len() + 1, s.chars().count()), std::marker::PhantomData)
    }
    /// A big-number object (`MPZ`) holding `v`.
    #[inline(always)]
    pub fn big_int(v: BigInt) -> Obj {
        Obj(alloc_mpz(v, false), std::marker::PhantomData)
    }
    /// An array of `items`, which it takes over.
    pub fn array(items: impl ExactSizeIterator<Item = Obj>) -> Obj {
        let n = items.len();
        let mut a = Obj(alloc_array_raw(0, n).cast(), std::marker::PhantomData);
        let (ah, _, spare) = a.array_parts_mut();
        for (i, v) in items.enumerate() {
            spare[i].write(v.into_raw());
            ah.size = i + 1;
        }
        a
    }
    /// The `List` of `items` in order (`nil` the scalar 0, `cons` constructor 1), which it takes over.
    pub fn list(items: impl DoubleEndedIterator<Item = Obj>) -> Obj {
        items.rev().fold(Obj::scalar(0), |tail, head| Obj::ctor(1, [head, tail], 0))
    }
    /// An external object of the host's kind `kind` holding the word `data`, which it does not own: a marker whose
    /// kind and word the host reads back ([`Ref::external_word`]).
    pub fn external_word(kind: usize, data: usize) -> Obj {
        Obj(alloc_external(kind, data, 0), std::marker::PhantomData)
    }
    /// An external object owning a boxed Rust `value` of kind `kind`, dropped when the object is freed.
    /// Each kind has a single finalizer type.
    pub fn external_owned<T: 'static>(kind: usize, value: T) -> Obj {
        Self::external_owned_with_flags(kind, value, EXTERNAL_OWNED)
    }
    /// An external object owning a `Send + Sync` boxed Rust `value` of kind `kind`, marked safe to share across
    /// threads (see [`crate::containers::SendObjs`]).
    pub fn external_owned_sync<T: Send + Sync + 'static>(kind: usize, value: T) -> Obj {
        Self::external_owned_with_flags(kind, value, EXTERNAL_OWNED | EXTERNAL_SYNC)
    }
    fn external_owned_with_flags<T: 'static>(kind: usize, value: T, flags: u8) -> Obj {
        fn finalize<T>(data: usize) {
            // SAFETY: the boxed `T` that `external_owned` gave this object, released once on finalization.
            drop(unsafe { Box::from_raw(data as *mut T) });
        }
        let tid = std::any::TypeId::of::<T>();
        let &(registered, _) = EXTERNAL_FINALIZERS[kind].get_or_init(|| (tid, finalize::<T>));
        assert_eq!(registered, tid, "external kind finalizer");
        let o = alloc_external(kind, Box::into_raw(Box::new(value)) as usize, flags);
        Obj(o, std::marker::PhantomData)
    }
    /// An `EXTERNAL_FIELDS` external object of the host's kind `kind` and word `data`, standing for a constructor of tag
    /// `tag` whose fields it records ([`Ref::record_external_field`]).
    pub fn external_fields(kind: usize, data: usize, tag: usize) -> Obj {
        Obj(alloc_external_fields(kind, data, tag), std::marker::PhantomData)
    }
    /// A completed task of `value`, owned by the runtime `owner`.
    pub fn completed_task(value: Obj, owner: usize) -> Obj {
        assert!(owner > 0 && owner <= MAX_RUNTIME_ID, "a completed task has a runtime owner");
        let converted = value.borrow().is_scalar() || value.borrow().is_persistent();
        let ctx = (owner << TASK_OWNER_SHIFT) | LOCAL_TASK_RESULT | if converted { CONVERTED_TASK_RESULT } else { 0 };
        alloc_cell(TASK, Some(value), Some(Obj::scalar(0)), ctx, false)
    }
    /// A pending task holding `action`, owned by `owner`. Stays single-threaded until `mark_mt` or
    /// `mark_persistent` publishes it across runtimes (which also marks `action` and observes completion).
    pub fn pending_task(action: Obj, owner: usize) -> Obj {
        assert!(owner > 0 && owner <= MAX_RUNTIME_ID, "a pending task has a runtime owner");
        alloc_cell(TASK, None, Some(action), owner << TASK_OWNER_SHIFT, false)
    }
    /// A new cell (`REF`, `THUNK`, `PROMISE`) in native `context`.
    pub fn new_cell_in(tag: u8, value: Obj, fun: Obj, context: usize) -> Obj {
        assert!(matches!(tag, REF | THUNK | PROMISE), "a cell tag");
        alloc_cell(tag, Some(value), Some(fun), context, false)
    }
    /// An unevaluated thunk holding closure `fun` in native `context`.
    pub fn new_thunk_in(fun: Obj, context: usize) -> Obj {
        alloc_cell(THUNK, None, Some(fun), context, false)
    }
    /// An unevaluated thunk constructed by an import.
    pub fn new_imported_thunk(fun: Obj, context: usize) -> Obj {
        Self::new_thunk_in(fun, context | IMPORT_THUNK)
    }
    /// A closure of function `fun` of `arity` parameters, none of them applied.
    pub fn closure(fun: u32, arity: u16) -> Obj {
        Obj::closure_of(fun, arity as usize, Vec::new())
    }
    /// The closure of function `f` of `arity` parameters applied to `fixed`, fewer than `arity`, which it takes over.
    pub fn closure_of(f: u32, arity: usize, fixed: Vec<Obj>) -> Obj {
        assert!(fixed.len() < arity && arity <= u16::MAX as usize, "a closure holds fewer arguments than its function takes");
        let mut it = fixed.into_iter();
        Self::closure_from_fn(f, arity as u16, it.len() as u16, |_| it.next().expect("ExactSizeIterator length"))
    }
    /// A closure of function `f` of `arity` parameters with `fixed` captured arguments produced by `arg(0..fixed)`.
    #[inline(always)]
    pub fn closure_from_fn(f: u32, arity: u16, fixed: u16, mut arg: impl FnMut(usize) -> Obj) -> Obj {
        assert!(fixed <= arity, "closure fixed arguments exceed arity");
        let p = alloc_closure_raw(f as usize, arity, fixed);
        // SAFETY: `p` is a fresh exclusive closure cell with room for `fixed` captured arguments.
        unsafe {
            let slots = std::slice::from_raw_parts_mut((p as *mut u8).add(layout::CLOSURE_ARGS as usize) as *mut O, fixed as usize);
            for (i, slot) in slots.iter_mut().enumerate() {
                *slot = arg(i).into_raw();
            }
        }
        Obj(p.cast(), std::marker::PhantomData)
    }
    /// Consume a closure `self`, writing its `fixed` captured arguments (with owned references transferred) into `dst`.
    /// When `self` is exclusive its cell is freed directly without touching child reference counts; when shared each
    /// capture is retained and `self` is dropped.
    #[inline(always)]
    pub fn take_closure_captures(self, dst: &mut [u64]) {
        let (_, args) = self.borrow().closure_parts().expect("a closure");
        assert_eq!(dst.len(), args.len(), "closure capture slice length");
        if self.is_exclusive() {
            for (slot, &arg) in dst.iter_mut().zip(args) {
                *slot = arg.addr() as u64;
            }
            self.del();
        } else {
            for (slot, &arg) in dst.iter_mut().zip(args) {
                arg.retain_n(1);
                *slot = arg.addr() as u64;
            }
            drop(self);
        }
    }
    /// Transfer this closure's captured arguments into uninitialized storage `dst` (`dst.len() == fixed`), consuming `self`.
    #[inline]
    pub fn take_closure_captures_uninit(self, dst: &mut [std::mem::MaybeUninit<u64>]) {
        let (_, args) = self.borrow().closure_parts().expect("a closure");
        assert_eq!(dst.len(), args.len(), "closure capture slice length");
        if self.is_exclusive() {
            for (slot, &arg) in dst.iter_mut().zip(args) {
                slot.write(arg.addr() as u64);
            }
            self.del();
        } else {
            for (slot, &arg) in dst.iter_mut().zip(args) {
                arg.retain_n(1);
                slot.write(arg.addr() as u64);
            }
            drop(self);
        }
    }
    /// Append `extra` owned arguments to closure `self`, consuming `self` and producing a new undersaturated closure.
    #[inline]
    pub fn extend_closure(self, mut extra: impl ExactSizeIterator<Item = Obj>) -> Obj {
        let (ch, args) = self.borrow().closure_parts().expect("a closure");
        let (fun, arity, fixed) = (ch.fun as u32, ch.arity, ch.fixed as usize);
        let n = extra.len();
        assert!(fixed + n < arity as usize, "extended closure must remain undersaturated");
        let unique = self.is_exclusive();
        let next = Self::closure_from_fn(fun, arity, (fixed + n) as u16, |i| {
            if i < fixed {
                let a = args[i];
                if unique { Obj(a.0, std::marker::PhantomData) } else { a.to_owned() }
            } else {
                extra.next().expect("ExactSizeIterator length")
            }
        });
        if unique { self.del(); } else { drop(self); }
        next
    }
    /// Reset a constructor for reuse (IR's `reset[n]`): when exclusive, releases its first `n` object fields
    /// (replacing them with boxed 0) and returns `self` as the reuse token; otherwise drops `self` and returns scalar 0.
    #[inline(always)]
    pub fn reset_ctor(mut self, n: usize) -> Obj {
        watch(self.0, "reset");
        if let Some((_, objs)) = self.ctor_fields_mut() {
            assert!(n <= objs.len(), "reset field count exceeds constructor fields");
            for slot in &mut objs[..n] {
                let old = std::mem::replace(slot, bx(0));
                drop(Obj::<Any>(old, std::marker::PhantomData));
            }
            self
        } else {
            drop(self);
            Obj::scalar(0)
        }
    }
    /// Reuse a reset token (IR's `reuse`): allocates a fresh constructor if `self` is a scalar, or reuses `self`'s
    /// exclusive cell in place, optionally updating its tag and writing `fields` into its object slots.
    #[inline(always)]
    pub fn reuse_ctor_of(mut self, cidx: u8, scalar_sz: usize, upd: bool, fields: impl ExactSizeIterator<Item = Obj>) -> Obj {
        if self.borrow().is_scalar() {
            return Self::ctor_of(cidx, fields, scalar_sz);
        }
        assert!(cidx <= MAX_CTOR_TAG, "valid constructor tag");
        let Some((h, objs)) = self.ctor_fields_mut() else { misuse("reusing a constructor", self.0); };
        assert_eq!(objs.len(), fields.len(), "reuse object field count");
        if upd {
            h.tag = cidx;
        }
        for (slot, v) in objs.iter_mut().zip(fields) {
            let raw = v.into_raw();
            watch(raw, "stored by reuse");
            *slot = raw;
        }
        self
    }
    /// Take field `i` from a constructor `self` with `n` references while dropping `self` (IR's `TakeProj`):
    /// returns `Ok(field)` for a constructor (moving the field out without RC traffic when `self` is exclusive),
    /// or `Err(self)` when `self` is not a constructor (e.g. an external object).
    #[inline(always)]
    pub fn take_ctor_field(mut self, i: usize, n: u32) -> Result<Obj, Obj> {
        let Some((h, fields)) = self.borrow().ctor_header_and_fields() else { return Err(self); };
        let v = if h.rc.load(Ordering::Relaxed) == 1 {
            let (_, objs) = self.ctor_fields_mut().expect("exclusive constructor");
            let old = std::mem::replace(&mut objs[i], bx(0));
            let v = Obj(old, std::marker::PhantomData);
            if n > 1 { v.borrow().retain_n(n - 1); }
            v
        } else {
            let v = fields[i];
            v.retain_n(n);
            Obj(v.0, std::marker::PhantomData)
        };
        drop(self);
        Ok(v)
    }
    /// Free an exclusive object's cell alone without releasing its children (IR's `del` / `lean_del_object`),
    /// or no-op for a scalar.
    #[inline(always)]
    pub fn del(self) {
        if self.borrow().is_scalar() {
            return;
        }
        assert!(self.is_exclusive(), "deleting a shared object cell");
        let o = self.into_raw();
        // SAFETY: `o` is an exclusive non-scalar cell whose ownership was transferred into `del`.
        unsafe { free_cell(o); }
    }
    /// Replace element `i` of an exclusive array by `v`, giving back the old value.
    #[inline(always)]
    #[track_caller]
    pub fn array_replace<F: Erasable>(&mut self, i: usize, v: Obj<F>) -> Obj {
        if self.borrow().array_len().is_none_or(|n| i >= n) || !self.is_exclusive() { misuse("replacing an element", self.0); }
        let (_, init, _) = self.array_parts_mut();
        let old = std::mem::replace(&mut init[i], v.into_raw());
        Obj(old, std::marker::PhantomData)
    }
    /// Replace element `i` of an exclusive array by `v`, releasing the old value.
    #[inline(always)]
    #[track_caller]
    pub fn array_set<F: Erasable>(&mut self, i: usize, v: Obj<F>) {
        drop(self.array_replace(i, v));
    }
}

impl Obj {
    /// Replace field `i` of an exclusive constructor by `v`, releasing the old value.
    #[inline(always)]
    #[track_caller]
    pub fn set<F: Erasable>(&mut self, i: usize, v: Obj<F>) {
        self.set_field(i, v.erase());
    }
    /// Replace field `i` of an exclusive constructor by `v`, giving back the old value.
    #[inline(always)]
    #[track_caller]
    pub fn replace<F: Erasable>(&mut self, i: usize, v: Obj<F>) -> Obj {
        self.replace_field(i, v.erase())
    }
    /// Overwrite field `i` of an exclusive constructor with `v` without releasing the prior word (IR's `set`).
    #[inline(always)]
    #[track_caller]
    pub fn set_field_unowned(&mut self, i: usize, v: Obj) {
        let o = self.0;
        let Some((_, objs)) = self.ctor_fields_mut() else { misuse("setting a field", o); };
        let Some(slot) = objs.get_mut(i) else { misuse("setting a field", o); };
        let raw = v.into_raw();
        watch(o, "ctor_set");
        watch(raw, "stored by ctor_set");
        *slot = raw;
    }
    /// Update the constructor tag of an exclusive constructor (IR's `setTag`).
    #[inline(always)]
    #[track_caller]
    pub fn set_tag(&mut self, tag: u8) {
        assert!(tag <= MAX_CTOR_TAG, "valid constructor tag");
        let Some((h, _)) = self.ctor_fields_mut() else { misuse("setting a constructor tag", self.0); };
        h.tag = tag;
    }
}

impl<T> Obj<T> {
    /// Exclusive mutable access to a heap object's header.
    #[inline(always)]
    fn header_mut(&mut self) -> &mut Header {
        assert!(self.is_exclusive(), "mutating a shared or scalar header");
        check_live(self.0, "header_mut");
        // SAFETY: `self` is an exclusive (`rc == 1`), live, non-scalar Lean object.
        unsafe { &mut *self.0 }
    }
    /// Exclusive mutable access to a constructor's `(header, object_fields)`.
    #[inline(always)]
    fn ctor_fields_mut(&mut self) -> Option<(&mut Header, &mut [O])> {
        if !self.is_exclusive() { return None; }
        check_live(self.0, "ctor_fields_mut");
        let base = self.0 as *mut u8;
        // SAFETY: `self` is an exclusive (`rc == 1`), live constructor; header (`0..8`) and object fields
        // (`8..8 + 8*n`) are disjoint ranges within the allocation.
        unsafe {
            let h = &mut *self.0;
            if h.tag > MAX_CTOR_TAG { return None; }
            h.forget_children();
            let objs = std::slice::from_raw_parts_mut(base.add(layout::HEADER as usize) as *mut O, h.other as usize);
            Some((h, objs))
        }
    }
    /// Exclusive mutable access to a constructor's `(header, object_fields, scalar_bytes)`.
    #[inline(always)]
    pub(crate) fn ctor_parts_mut(&mut self) -> Option<(&mut Header, &mut [O], &mut [u8])> {
        if !self.is_exclusive() { return None; }
        check_live(self.0, "ctor_parts_mut");
        let base = self.0 as *mut u8;
        // SAFETY: `self` is an exclusive (`rc == 1`), live constructor; header (`0..8`), object fields
        // (`8..8 + 8*n`), and scalar bytes (`8 + 8*n..cs_sz`) are disjoint ranges within the allocation.
        unsafe {
            let h = &mut *self.0;
            if h.tag > MAX_CTOR_TAG { return None; }
            h.forget_children();
            let n = h.other as usize;
            let scalar_off = layout::HEADER as usize + 8 * n;
            let scalar_len = (h.size() as usize).saturating_sub(scalar_off);
            let objs = std::slice::from_raw_parts_mut(base.add(layout::HEADER as usize) as *mut O, n);
            let scalars = std::slice::from_raw_parts_mut(base.add(scalar_off), scalar_len);
            Some((h, objs, scalars))
        }
    }
    /// Exclusive mutable access to an array's `(header, initialized_elems, spare_capacity)`.
    #[inline(always)]
    fn array_parts_mut(&mut self) -> (&mut ArrayHeader, &mut [O], &mut [std::mem::MaybeUninit<O>]) {
        assert!(!is_scalar(self.0) && self.is_exclusive(), "mutating a shared or scalar array");
        check_live(self.0, "array_parts_mut");
        let base = self.0 as *mut u8;
        // SAFETY: `self` is an exclusive `ARRAY`; `ArrayHeader` (`0..24`), initialized slots (`0..size`), and
        // spare slots (`size..capacity`) are disjoint ranges within the allocation.
        unsafe {
            let ah = &mut *(base as *mut ArrayHeader);
            assert_eq!(ah.header.tag, ARRAY, "an array");
            ah.header.forget_children();
            let (len, cap) = (ah.size, ah.capacity);
            let data = base.add(layout::ARRAY_DATA as usize);
            let init = std::slice::from_raw_parts_mut(data as *mut O, len);
            let spare = std::slice::from_raw_parts_mut((data as *mut std::mem::MaybeUninit<O>).add(len), cap - len);
            (ah, init, spare)
        }
    }
    /// Exclusive mutable access to a string's `(header, capacity_bytes)` where `0..header.size` are initialized.
    #[inline(always)]
    fn string_parts_mut(&mut self) -> (&mut StringHeader, &mut [std::mem::MaybeUninit<u8>]) {
        assert!(!is_scalar(self.0) && self.is_exclusive(), "mutating a shared or scalar string");
        check_live(self.0, "string_parts_mut");
        let base = self.0 as *mut u8;
        // SAFETY: `self` is an exclusive `STRING`; `StringHeader` (`0..32`) and its `capacity` payload bytes
        // (`32..32 + capacity`) are disjoint ranges within the allocation.
        unsafe {
            let sh = &mut *(base as *mut StringHeader);
            assert_eq!(sh.header.tag, STRING, "a string");
            let cap = sh.capacity;
            let buf = std::slice::from_raw_parts_mut(
                base.add(layout::STRING_DATA as usize) as *mut std::mem::MaybeUninit<u8>,
                cap,
            );
            (sh, buf)
        }
    }
    /// Exclusive mutable access to a scalar array's `(header, elem_size, capacity_bytes)`.
    #[inline(always)]
    fn sarray_parts_mut_bytes(&mut self) -> (&mut ArrayHeader, usize, &mut [std::mem::MaybeUninit<u8>]) {
        assert!(!is_scalar(self.0) && self.is_exclusive(), "mutating a shared or scalar sarray");
        check_live(self.0, "sarray_parts_mut");
        let base = self.0 as *mut u8;
        // SAFETY: `self` is an exclusive `SCALAR_ARRAY`; `ArrayHeader` (`0..24`) and its `capacity * elem` payload
        // bytes (`24..24 + capacity * elem`) are disjoint ranges within the allocation.
        unsafe {
            let ah = &mut *(base as *mut ArrayHeader);
            assert_eq!(ah.header.tag, SCALAR_ARRAY, "a scalar array");
            let elem = (ah.header.other & !LINEAR_MARK) as usize;
            let nbytes = ah.capacity * elem;
            let buf = std::slice::from_raw_parts_mut(
                base.add(layout::ARRAY_DATA as usize) as *mut std::mem::MaybeUninit<u8>,
                nbytes,
            );
            (ah, elem, buf)
        }
    }
    /// Replace field `i` of an exclusive constructor by `v`, releasing the old value.
    #[inline(always)]
    #[track_caller]
    pub(crate) fn set_field(&mut self, i: usize, v: Obj) {
        drop(self.replace_field(i, v));
    }
    /// Replace field `i` of an exclusive constructor by `v`, giving back the old value.
    #[inline(always)]
    #[track_caller]
    pub(crate) fn replace_field(&mut self, i: usize, v: Obj) -> Obj {
        let o = self.0;
        let Some((_, objs)) = self.ctor_fields_mut() else { misuse("replacing a field", o); };
        let Some(slot) = objs.get_mut(i) else { misuse("replacing a field", o); };
        let raw = v.into_raw();
        watch(o, "ctor_set");
        watch(raw, "stored by ctor_set");
        let old = std::mem::replace(slot, raw);
        Obj(old, std::marker::PhantomData)
    }
    /// Write word `i` (counting the object fields) of an exclusive constructor: a `USize` field.
    #[inline(always)]
    #[track_caller]
    pub fn set_usize_field(&mut self, i: usize, v: usize) {
        self.set_scalar_field(i, 0, v);
    }
    /// Write `USize` word `i` of an exclusive constructor.
    #[inline(always)]
    #[track_caller]
    pub(crate) fn set_usize_at(&mut self, i: usize, v: usize) {
        self.set_usize_field(i, v);
    }
    /// Write the scalar at byte `off` past the first `n` words of an exclusive constructor.
    #[inline(always)]
    #[track_caller]
    pub fn set_scalar_field<S: Copy>(&mut self, n: usize, off: usize, v: S) {
        if !self.is_exclusive() { misuse("setting a scalar field", self.0); }
        check_live(self.0, "set_scalar_field");
        let base = self.0 as *mut u8;
        // SAFETY: `self` is an exclusive (`rc == 1`), live constructor; the bounds check verifies
        // `[byte_off .. end]` lies within the constructor's scalar area `[8 + 8*other .. cs_sz]`.
        unsafe {
            let h = &*self.0;
            if h.tag > MAX_CTOR_TAG || n < h.other as usize || n > 8192 || off > 65536 {
                misuse("setting a scalar field", self.0);
            }
            let byte_off = layout::HEADER as usize + 8 * n + off;
            let end = byte_off + std::mem::size_of::<S>();
            if end > h.size() as usize {
                misuse("setting a scalar field", self.0);
            }
            (base.add(byte_off) as *mut S).write_unaligned(v);
        }
    }
    /// Write the scalar at byte `off` past the first `n` words of an exclusive constructor.
    #[inline(always)]
    #[track_caller]
    pub(crate) fn set_scalar_at<S: Copy>(&mut self, n: usize, off: usize, v: S) {
        self.set_scalar_field(n, off, v);
    }
    /// Run `f` on field `i` of an exclusive constructor and store what it gives.
    #[inline(always)]
    #[track_caller]
    pub(crate) fn update_field(&mut self, i: usize, f: impl FnOnce(Obj) -> Obj) {
        let old = self.replace_field(i, Obj::scalar(0));
        // The field holds no value of its type while `f` runs: unwinding out of it would leave the hole behind.
        let guard = AbortOnUnwind;
        let new = f(old);
        std::mem::forget(guard);
        self.set_field(i, new);
    }
    /// Run `f` on field `i` of an exclusive constructor and store the value it gives. On its error the field holds a
    /// boxed 0, which only a caller that drops the whole value may allow.
    #[inline(always)]
    #[track_caller]
    pub(crate) fn try_update_field<E>(&mut self, i: usize, f: impl FnOnce(Obj) -> Result<Obj, E>) -> Result<(), E> {
        let new = f(self.replace_field(i, Obj::scalar(0)))?;
        self.set_field(i, new);
        Ok(())
    }
}

/// Aborts the process when dropped: alive across code that must not unwind, forgotten after it.
pub(crate) struct AbortOnUnwind;

impl Drop for AbortOnUnwind {
    fn drop(&mut self) {
        eprintln!("a panic while a field held no value of its type");
        std::process::abort();
    }
}

/// Single-dispatch classification of a heap object for graph walks, returning compound children directly.
#[derive(Clone, Copy)]
pub enum GraphNode<'a> {
    Compound(&'a [Ref<'a>]),
    Promise,
    Ref,
    Thunk,
    Task,
    External,
    Leaf,
}

/// What an erased value is, read from its header: the kind of object, or a boxed scalar.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ObjKind {
    Scalar,
    /// A constructor of this tag.
    Ctor(u8),
    Promise,
    Closure,
    Array,
    StructArray,
    ScalarArray,
    String,
    /// A natural number or integer too large for a scalar.
    BigNum,
    Thunk,
    Task,
    Ref,
    External,
}

/// An erased value read as what it is not: its access stops the process, which would otherwise read or write outside
/// the object or a published value.
#[cold]
#[inline(never)]
fn unknown_tag(t: u8) -> ! {
    unreachable!("an object of tag {t}")
}
#[cold]
#[inline(never)]
#[track_caller]
pub(crate) fn misuse(what: &str, o: O) -> ! {
    let r = Ref(o, std::marker::PhantomData::<(&Obj, fn() -> Any)>);
    let found = match (r.object_kind(), r.ctor_layout(), r.array_len()) {
        (ObjKind::Scalar, _, _) => format!("the scalar {}", r.unbox()),
        (ObjKind::Ctor(t), Some((objs, bytes)), _) => format!("constructor {t} with {objs} object fields of {bytes} bytes"),
        (ObjKind::Array, _, Some(n)) => format!("an array of {n} elements"),
        (k, _, _) => format!("{k:?}"),
    };
    panic!("{what} of {found}{}", if !r.is_scalar() && r.is_shared() { ", shared" } else { "" });
}

impl<T> Obj<T> {
    /// Hand the reference over to a caller that owns it from now on (crate-internal, for any `T` including result wrappers).
    #[inline(always)]
    pub(crate) fn into_raw_any(self) -> O {
        let o = self.0;
        std::mem::forget(self);
        o
    }
    /// The same reference, its Lean type forgotten (crate-internal, for generic `lean-rt` helpers).
    #[inline(always)]
    pub(crate) fn erase_any(self) -> Obj {
        Obj(self.into_raw_any(), std::marker::PhantomData)
    }
    #[inline(always)]
    pub fn borrow(&self) -> Ref<'_, T> {
        Ref(self.0, std::marker::PhantomData)
    }
    #[inline(always)]
    pub fn is_exclusive(&self) -> bool {
        self.borrow().ref_count() == 1
    }
    /// The constructor itself when exclusive, else a copy sharing its fields.
    #[inline]
    #[track_caller]
    pub fn unshared(self) -> Obj<T> {
        if !self.borrow().erase_any().is_ctor() { misuse("making a constructor exclusive", self.0); }
        if self.is_exclusive() {
            return self;
        }
        let copy = self.borrow().copy_ctor();
        drop(self);
        copy
    }
    /// The same reference as a value of type `U`, which it is.
    ///
    /// # Safety
    /// The underlying Lean value must have the runtime representation of `U`.
    #[inline(always)]
    pub unsafe fn cast<U>(self) -> Obj<U> {
        Obj(self.into_raw_any(), std::marker::PhantomData)
    }
    /// [`mark_persistent`] this value and everything it reaches.
    pub fn mark_persistent(&self) {
        mark_persistent(self.0)
    }
    /// Make the counts of the object and of every object it reaches atomic, for references on other threads.
    pub fn mark_mt(&self) {
        mark_mt(self.0)
    }
}

impl<T: Erasable> Obj<T> {
    /// Hand the reference over to a caller that owns it from now on.
    #[inline(always)]
    pub fn into_raw(self) -> O {
        self.into_raw_any()
    }
    /// The same reference, its Lean type forgotten.
    #[inline(always)]
    pub fn erase(self) -> Obj {
        self.erase_any()
    }
}

impl<T> Drop for Obj<T> {
    #[inline(always)]
    fn drop(&mut self) {
        release_obj(self.0)
    }
}

impl<T> Clone for Obj<T> {
    #[inline(always)]
    fn clone(&self) -> Obj<T> {
        inc_n(self.0, 1);
        Obj(self.0, std::marker::PhantomData)
    }
}

/// An object identity that owns its reference, so its address cannot be reused while it is a key.
pub struct Identity<T>(Obj<T>);

impl<T> Identity<T> {
    #[inline(always)]
    pub fn new(value: Obj<T>) -> Self { Self(value) }
    #[inline(always)]
    pub fn borrow(&self) -> Ref<'_, T> { self.0.borrow() }
}

impl<T> PartialEq for Identity<T> {
    #[inline(always)]
    fn eq(&self, other: &Self) -> bool { self.borrow().same(other.borrow()) }
}

impl<T> Eq for Identity<T> {}

impl<T> std::hash::Hash for Identity<T> {
    #[inline(always)]
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) { state.write_usize(self.borrow().addr()) }
}

/// An owned object held as its raw word, for host code that has not moved to [`Obj`]: the word is the reference its
/// holder owns, released on drop. New code uses [`Obj`].
/// The non-null address identity of a Lean object (`Root` / `Ref`), usable as a `HashSet<Root>` lookup key.
#[repr(transparent)]
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct ObjId(std::ptr::NonNull<Header>);

impl ObjId {
    /// Wrap a non-zero object address (without dereferencing it) for set/map lookup.
    #[inline(always)]
    pub fn from_addr(addr: usize) -> Option<Self> {
        std::ptr::NonNull::new(std::ptr::without_provenance_mut(addr)).map(Self)
    }
    #[inline(always)]
    pub fn addr(self) -> usize {
        self.0.as_ptr() as usize
    }
}

#[repr(transparent)]
#[derive(PartialEq, Eq, Hash)]
pub struct Root(ObjId);

const _: () = assert!(std::mem::size_of::<Option<Root>>() == 8);

impl std::borrow::Borrow<ObjId> for Root {
    #[inline(always)]
    fn borrow(&self) -> &ObjId {
        &self.0
    }
}

impl Root {
    /// Wrap an already-owned non-null Lean object pointer.
    #[inline(always)]
    pub fn adopt(o: O) -> Self {
        Self(ObjId(std::ptr::NonNull::new(o).expect("a non-null Lean value")))
    }
    /// The raw pointer of this root.
    #[inline(always)]
    pub fn raw(&self) -> O {
        self.0.0.as_ptr()
    }
    /// The address of this root's object.
    #[inline(always)]
    pub fn addr(&self) -> usize {
        self.0.addr()
    }
    /// The object's non-null address identity.
    #[inline(always)]
    pub fn id(&self) -> ObjId {
        self.0
    }
    /// The object, borrowed while the root holds it.
    #[inline(always)]
    pub fn ref_handle(&self) -> Ref<'_> {
        Ref(self.0.0.as_ptr(), std::marker::PhantomData)
    }
    /// A root of another reference to `o`.
    #[inline(always)]
    pub fn of(o: Ref<'_>) -> Self { Self::adopt(o.to_owned().into_raw()) }
    /// The root's reference, handed over.
    #[inline(always)]
    pub fn into_object(self) -> O { let o = self.0.0.as_ptr(); std::mem::forget(self); o }
    /// The root's reference as an [`Obj`].
    #[inline(always)]
    pub fn into_obj(self) -> Obj {
        Obj(self.into_object(), std::marker::PhantomData)
    }
}

impl std::fmt::Debug for Root {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result { write!(f, "Root({:p})", self.0.0) }
}

impl<T: Erasable> From<Obj<T>> for Root {
    #[inline(always)]
    fn from(o: Obj<T>) -> Self { Self::adopt(o.into_raw()) }
}

impl Clone for Root {
    #[inline(always)]
    fn clone(&self) -> Self { inc_n(self.0.0.as_ptr(), 1); Self(self.0) }
}

impl Drop for Root {
    #[inline(always)]
    fn drop(&mut self) { release_obj(self.0.0.as_ptr()); }
}

/// A persistent object that lives for the rest of the process: a mapped image's, or a static literal. Its count is
/// never read or changed, so holding one leaves its page untouched.
#[derive(Clone, Copy)]
pub struct Persistent(Ref<'static>);

// SAFETY: a `Persistent` points into permanent immutable storage (a mapped image or static literal)
// whose reference count is never mutated.
unsafe impl Send for Persistent {}
unsafe impl Sync for Persistent {}

impl Persistent {
    /// A registered image is persistent by construction. Consult its address range before
    /// reading a header so an unused image field can stay off the resident set.
    pub fn of(o: Ref<'static>) -> Option<Self> {
        (SpanLookup::new().is_immutable(o.addr()) || o.is_persistent()).then_some(Self(o))
    }
    /// Fast path for an object already known to come from mapped immutable region `region`:
    /// checks the region's bounds directly without consulting the global immutable span table.
    /// The caller vouches that `region` describes a mapped immutable image (`begin..begin + size`).
    #[inline(always)]
    pub fn from_region(region: &crate::region::Region, o: Ref<'static>) -> Option<Self> {
        let addr = o.addr();
        let end = region.begin.saturating_add(region.size);
        if o.is_scalar() || (addr >= region.begin && addr < end) {
            Some(Self(o))
        } else {
            Self::of(o)
        }
    }
    /// An owned handle without touching the persistent object's reference count.
    pub fn to_obj(self) -> Obj { Obj(self.0.0, std::marker::PhantomData) }
    /// [`empty_array`].
    #[inline(always)]
    pub fn empty_array() -> Self { Self(empty_array()) }
    /// A boxed scalar (which is always persistent).
    #[inline(always)]
    pub fn scalar(n: usize) -> Self { Self(Ref::scalar(n)) }
    /// A persistent string in immutable-cache storage.
    #[inline(always)]
    pub fn string(s: &str) -> Self { Self(cached_string(s)) }
    /// A persistent constructor in immutable-cache storage whose fields are already [`Persistent`],
    /// avoiding `mark_persistent` graph walks and immutable-range lookups.
    #[inline]
    pub fn ctor_with_scalars<const N: usize>(tag: u8, fields: [Persistent; N], scalars: &[u8]) -> Self {
        let o = alloc_ctor_fields(tag, fields.into_iter().map(|f| f.0.0), scalars.len(), scalars, true);
        Self(Ref(o, std::marker::PhantomData))
    }
    /// A persistent array in immutable-cache storage whose elements are already [`Persistent`].
    #[inline]
    pub fn array(items: impl ExactSizeIterator<Item = Persistent>) -> Self {
        let n = items.len();
        if n == 0 {
            return Self::empty_array();
        }
        let o = alloc_array_with(n, n, true, items.map(|p| p.0.0)).cast();
        Self(Ref(o, std::marker::PhantomData))
    }
    /// Object `o` of a mapped image, which is never unmapped.
    ///
    /// # Safety
    /// `o` is an object of a mapped image, whose objects are persistent.
    #[inline(always)]
    pub(crate) unsafe fn image_ref(o: Ref<'static>) -> Self {
        Self(o)
    }
    /// The object.
    #[inline(always)]
    pub fn get(self) -> Ref<'static> { self.0 }
}

/// A field of a [`LastingArray`].
#[derive(Clone, Copy)]
pub enum LastingField<'a> {
    /// Taken without reading its header.
    Persistent(Persistent),
    /// Counted by the array unless it is a scalar or persistent.
    Lasting(Ref<'a>),
}

impl<'a> LastingField<'a> {
    /// The object.
    pub fn get(self) -> Ref<'a> {
        match self { Self::Persistent(p) => p.get(), Self::Lasting(o) => o }
    }
}

/// An array of objects that live for the rest of the process. It holds a reference to each of its fields that is not
/// persistent, so that Lean can release it as any array; released here as the last holder, it releases those fields
/// without reading its persistent fields' headers.
#[derive(Clone)]
pub struct LastingArray {
    array: Root,
    counted: Vec<O>,
}

impl LastingArray {
    #[inline]
    pub fn repeated(field: Persistent, len: usize) -> Self {
        let array = Obj::<crate::view::Array<Any>>::array_of((0..len).map(|_| field.to_obj())).erase();
        Self { array: Root::from(array), counted: Vec::new() }
    }
    #[inline]
    pub fn new<'a>(fields: impl ExactSizeIterator<Item = LastingField<'a>>) -> Self {
        let mut counted = Vec::new();
        let items = fields.map(|field| {
            let o = match field {
                LastingField::Persistent(p) => p.0,
                LastingField::Lasting(o) => {
                    if !o.is_scalar() && !o.is_persistent() {
                        counted.push(o.to_owned().into_raw());
                    }
                    o
                }
            };
            Obj(o.0, std::marker::PhantomData)
        });
        let array = Obj::<crate::view::Array<Any>>::array_of(items).erase();
        Self { array: Root::from(array), counted }
    }
    /// The array.
    pub fn array(&self) -> Ref<'_> { self.array.ref_handle() }
    /// Another reference to the array.
    pub fn to_obj(&self) -> Obj { self.array.ref_handle().to_owned() }
    pub fn len(&self) -> usize { self.array.ref_handle().array_size() }
}

impl Drop for LastingArray {
    fn drop(&mut self) {
        if self.array.ref_handle().ref_count() == 1 {
            // SAFETY: `self.array` is exclusive (`rc == 1`); temporarily wrap it without dropping so we can
            // clear `size = 0` via `array_parts_mut` before `self.array`'s `Root::drop` frees the empty array.
            let mut arr = std::mem::ManuallyDrop::new(Obj::<Any>(self.array.0.0.as_ptr(), std::marker::PhantomData));
            arr.array_parts_mut().0.size = 0;
            for &field in &self.counted { drop(Obj::<Any>(field, std::marker::PhantomData)); }
        }
    }
}

/// A Lean value of type `T` borrowed for `'a`: neither released nor kept past it.
#[repr(transparent)]
pub struct Ref<'a, T = Any>(O, std::marker::PhantomData<(&'a Obj, fn() -> T)>);

impl<T> Clone for Ref<'_, T> {
    #[inline(always)]
    fn clone(&self) -> Self {
        *self
    }
}

impl<T> Copy for Ref<'_, T> {}

enum MpzRef<'a> {
    Ours(&'a BigInt),
    Gmp { size: i32, limbs: &'a [u64] },
}

impl<'a> Ref<'a> {
    /// Checked `ExternalHeader` view of a live `EXTERNAL` object.
    #[inline(always)]
    fn external_header(self) -> Option<&'a ExternalHeader> {
        let h = self.header()?;
        if h.tag != EXTERNAL { return None; }
        // SAFETY: `self` is a live `EXTERNAL` object with at least `ExternalHeader` (24 bytes).
        Some(unsafe { &*(self.0 as *const ExternalHeader) })
    }
    /// Whether `self` is an external object safe to transport across threads: a pure host word/fields handle (not a
    /// C external class) or an owned external constructed via [`Obj::external_owned_sync`].
    #[inline]
    pub fn is_sendable_external(self) -> bool {
        let Some(h) = self.header() else { return false };
        if h.tag != EXTERNAL {
            return false;
        }
        let Some((kind, _)) = self.external_word() else { return false };
        if crate::capi::c_class(kind).is_some() {
            return false;
        }
        h.other == 0 || h.other == EXTERNAL_FIELDS || h.other == (EXTERNAL_OWNED | EXTERNAL_SYNC)
    }
    /// Checked `ExternalFieldsHeader` view of a live `EXTERNAL_FIELDS` object.
    #[inline(always)]
    fn external_fields_header(self) -> Option<&'a ExternalFieldsHeader> {
        let h = self.header()?;
        if h.tag != EXTERNAL || h.other != EXTERNAL_FIELDS { return None; }
        // SAFETY: `self` is a live `EXTERNAL_FIELDS` object initialized as `ExternalFieldsHeader`.
        Some(unsafe { &*(self.0 as *const ExternalFieldsHeader) })
    }
    /// Checked `MPZ` view of a live big-number object (either our `BigInt` or GMP's layout).
    #[inline(always)]
    fn mpz_parts(self) -> Option<MpzRef<'a>> {
        let h = self.header()?;
        if h.tag != MPZ { return None; }
        // SAFETY: `self` is a live `MPZ` object holding either `MpzOurHeader` (`other == MPZ_OURS`) or
        // `MpzGmpHeader` followed by `|size|` 64-bit limbs.
        unsafe {
            if h.other == MPZ_OURS {
                Some(MpzRef::Ours(&(*(self.0 as *const MpzOurHeader)).value))
            } else {
                let gmp = &*(self.0 as *const MpzGmpHeader);
                let n = gmp.size.unsigned_abs() as usize;
                let limbs = std::slice::from_raw_parts((self.0 as *const u8).add(std::mem::size_of::<MpzGmpHeader>()) as *const u64, n);
                Some(MpzRef::Gmp { size: gmp.size, limbs })
            }
        }
    }
    /// Record field `i` of an `EXTERNAL_FIELDS` object (no-op for other externals or shared ones).
    #[inline(always)]
    fn set_external_field_raw(self, i: usize, v: O) {
        if self.ref_count() < 0 { return; }
        if let Some(ext) = self.external_fields_header() && let Some(slot) = ext.fields.get(i) {
            slot.store(v, Ordering::Relaxed);
        }
    }
    /// Clear carried fields of an `EXTERNAL_FIELDS` object (and its carried tag when `retire` is true).
    #[inline(always)]
    fn clear_external_fields(self, retire: bool) {
        if let Some(ext) = self.external_fields_header() {
            if retire { ext.tag.store(0, Ordering::Relaxed); }
            for slot in &ext.fields {
                slot.store(ptr::null_mut(), Ordering::Relaxed);
            }
        }
    }
    /// The kind and word of an external object, `None` for another value.
    #[inline(always)]
    pub fn external_word(self) -> Option<(usize, usize)> {
        self.external_header().map(|e| (e.kind.load(Ordering::Acquire), e.data.load(Ordering::Relaxed)))
    }
    /// Checked `Header` view of a live heap object, `None` for a boxed scalar.
    #[inline(always)]
    pub(crate) fn header(self) -> Option<&'a Header> {
        if is_scalar(self.0) { return None; }
        check_live(self.0, "header");
        // SAFETY: a non-scalar `Ref<'a>` points to a live Lean object for `'a`; `Header.rc` is `AtomicI32`.
        Some(unsafe { &*self.0 })
    }
    /// Unchecked object field `i` of a typed constructor view (`view.rs` / generated `views.rs`).
    ///
    /// # Safety
    /// `self` must be a live constructor with `i < num_objs`.
    #[inline(always)]
    pub(crate) unsafe fn ctor_field_unchecked(self, i: usize) -> Ref<'a> {
        // SAFETY: caller guarantees `self` is a live constructor with `i < num_objs`.
        let field = unsafe { *((self.0 as *const u8).add(layout::HEADER as usize) as *const O).add(i) };
        Ref(field, std::marker::PhantomData)
    }
    /// Checked constructor object-fields slice, `None` for scalars and non-constructors.
    #[inline(always)]
    pub fn ctor_fields(self) -> Option<&'a [Ref<'a>]> {
        self.ctor_header_and_fields().map(|(_, objs)| objs)
    }
    /// Checked constructor `(header, object_fields)`, `None` for scalars and non-constructors.
    #[inline(always)]
    fn ctor_header_and_fields(self) -> Option<(&'a Header, &'a [Ref<'a>])> {
        let h = self.header()?;
        if h.tag > MAX_CTOR_TAG { return None; }
        // SAFETY: `self` is a live constructor of `h.other` object fields immediately following `Header`.
        Some((h, unsafe {
            std::slice::from_raw_parts((self.0 as *const u8).add(layout::HEADER as usize) as *const Ref<'a>, h.other as usize)
        }))
    }
    /// Checked constructor layout: `(header, object_fields, scalar_bytes)`.
    #[inline(always)]
    pub(crate) fn ctor_parts(self) -> Option<(&'a Header, &'a [Ref<'a>], &'a [u8])> {
        let (h, objs) = self.ctor_header_and_fields()?;
        let scalar_off = layout::HEADER as usize + 8 * objs.len();
        let scalar_len = (h.size() as usize).saturating_sub(scalar_off);
        // SAFETY: `self` is a live constructor with `scalar_len` trailing scalar bytes at `scalar_off`.
        let scalars = unsafe { std::slice::from_raw_parts((self.0 as *const u8).add(scalar_off), scalar_len) };
        Some((h, objs, scalars))
    }
    /// Checked array layout: `(header, elements)`.
    #[inline(always)]
    fn array_parts(self) -> Option<(&'a ArrayHeader, &'a [Ref<'a>])> {
        let h = self.header()?;
        if h.tag != ARRAY { return None; }
        // SAFETY: `self` is a live `ARRAY` with `ArrayHeader` followed by `size` contiguous object words.
        unsafe {
            let ah = &*(self.0 as *const ArrayHeader);
            let elems = std::slice::from_raw_parts((self.0 as *const u8).add(layout::ARRAY_DATA as usize) as *const Ref<'a>, ah.size);
            Some((ah, elems))
        }
    }
    /// Checked scalar array layout: `(header, elem_size, bytes)`.
    #[inline(always)]
    fn sarray_parts(self) -> Option<(&'a ArrayHeader, usize, &'a [u8])> {
        let h = self.header()?;
        if h.tag != SCALAR_ARRAY { return None; }
        let elem = (h.other & !LINEAR_MARK) as usize;
        // SAFETY: `self` is a live `SCALAR_ARRAY` with `ArrayHeader` followed by `size * elem` payload bytes.
        unsafe {
            let ah = &*(self.0 as *const ArrayHeader);
            let nbytes = ah.size * elem;
            let bytes = std::slice::from_raw_parts((self.0 as *const u8).add(layout::ARRAY_DATA as usize), nbytes);
            Some((ah, elem, bytes))
        }
    }
    /// Checked string layout: `(header, utf8_str_without_nul)`.
    #[inline(always)]
    fn string_parts(self) -> Option<(&'a StringHeader, &'a str)> {
        let h = self.header()?;
        if h.tag != STRING { return None; }
        // SAFETY: `self` is a live `STRING` with `StringHeader` followed by `size - 1` valid UTF-8 bytes and NUL.
        unsafe {
            let sh = &*(self.0 as *const StringHeader);
            let bytes = std::slice::from_raw_parts((self.0 as *const u8).add(layout::STRING_DATA as usize), sh.size - 1);
            Some((sh, std::str::from_utf8_unchecked(bytes)))
        }
    }
    /// Checked closure layout: `(header, captured_args)`.
    #[inline(always)]
    fn closure_parts(self) -> Option<(&'a ClosureHeader, &'a [Ref<'a>])> {
        let h = self.header()?;
        if h.tag != CLOSURE { return None; }
        // SAFETY: `self` is a live `CLOSURE` with `ClosureHeader` followed by `fixed` object words.
        unsafe {
            let ch = &*(self.0 as *const ClosureHeader);
            let n = ch.fixed as usize;
            let args = std::slice::from_raw_parts((self.0 as *const u8).add(layout::CLOSURE_ARGS as usize) as *const Ref<'a>, n);
            Some((ch, args))
        }
    }
    /// What the value is in a single tag dispatch, returning a compound's child slice directly.
    #[inline(always)]
    pub fn graph_node(self) -> GraphNode<'a> {
        let Some(h) = self.header() else { return GraphNode::Leaf; };
        if h.tag <= MAX_CTOR_TAG {
            GraphNode::Compound(self.ctor_fields().expect("constructor"))
        } else {
            match h.tag {
                ARRAY => GraphNode::Compound(self.array_parts().expect("array").1),
                CLOSURE => GraphNode::Compound(self.closure_parts().expect("closure").1),
                PROMISE => GraphNode::Promise,
                REF => GraphNode::Ref,
                THUNK => GraphNode::Thunk,
                TASK => GraphNode::Task,
                EXTERNAL => GraphNode::External,
                _ => GraphNode::Leaf,
            }
        }
    }
    /// The values an immutable compound holds, in order: a constructor's object fields, an array's elements and a
    /// closure's held arguments; empty for another value.
    #[inline(always)]
    pub fn children_slice(self) -> &'a [Ref<'a>] {
        match self.graph_node() {
            GraphNode::Compound(fields) => fields,
            _ => &[],
        }
    }
    /// The values an immutable compound holds, in order: a constructor's object fields, an array's elements and a
    /// closure's held arguments; none for another value.
    #[inline(always)]
    pub fn children(self) -> std::iter::Copied<std::slice::Iter<'a, Ref<'a>>> {
        self.children_slice().iter().copied()
    }
    /// Borrow a reference encoded as a machine word for `'a`, during which its owner keeps it.
    ///
    /// # Safety
    /// `w` must encode either a boxed scalar (odd word) or a valid Lean heap object pointer kept alive for `'a`.
    #[inline(always)]
    pub unsafe fn from_word(w: u64) -> Ref<'a> {
        Ref(std::ptr::with_exposed_provenance_mut(w as usize), std::marker::PhantomData)
    }
    /// The boxed scalar `n`, which no owner keeps.
    #[inline(always)]
    pub fn scalar(n: usize) -> Ref<'static> {
        Ref(bx(n), std::marker::PhantomData)
    }
    /// The boxed scalar's value.
    #[inline(always)]
    pub fn unbox(self) -> usize {
        unbx(self.0)
    }
    /// A natural number's value when it is a boxed scalar, else `usize::MAX` (a big number is no valid index).
    #[inline(always)]
    pub fn index(self) -> usize {
        if is_scalar(self.0) { unbx(self.0) } else { usize::MAX }
    }
    /// Field `i` an `EXTERNAL_FIELDS` external object records (`set_external_field`): `None` for another object or a
    /// field it has not recorded.
    #[inline(always)]
    pub fn external_field(self, i: usize) -> Option<Ref<'a>> {
        let v = self.external_fields_header()?.fields.get(i)?.load(Ordering::Relaxed);
        (!v.is_null()).then_some(Ref(v, std::marker::PhantomData))
    }
    /// Record `v`, a persistent object, as field `i` of the `EXTERNAL_FIELDS` external object `self` (no-op for
    /// another object).
    pub fn record_external_field(self, i: usize, v: Ref<'static>) {
        self.set_external_field_raw(i, v.0);
    }
    /// The result of a task, `None` while it is pending: a completed task keeps its result as long as it lives.
    #[inline(always)]
    #[track_caller]
    pub fn task_result(self) -> Option<Ref<'a>> {
        if self.heap_tag() != Some(TASK) { misuse("reading a task", self.0); }
        let r = self.task_result_raw();
        (!r.is_null()).then_some(Ref(r, std::marker::PhantomData))
    }
    /// The evaluated value of a thunk, `None` while unevaluated: once forced, a thunk keeps its value while alive.
    #[inline(always)]
    #[track_caller]
    pub fn thunk_value_ref(self) -> Option<Ref<'a>> {
        if self.heap_tag() != Some(THUNK) { misuse("reading a thunk", self.0); }
        let r = self.thunk_value_raw();
        (!r.is_null()).then_some(Ref(r, std::marker::PhantomData))
    }
    /// Field `i` of a constructor.
    #[inline(always)]
    #[track_caller]
    pub fn field(self, i: usize) -> Ref<'a> {
        let Some(objs) = self.ctor_fields() else { misuse("reading a field", self.0); };
        objs.get(i).copied().unwrap_or_else(|| misuse("reading a field", self.0))
    }
    /// Element `i` of an array.
    #[inline(always)]
    #[track_caller]
    pub fn array_get(self, i: usize) -> Ref<'a> {
        let Some((_, elems)) = self.array_parts() else { misuse("reading an element", self.0); };
        elems.get(i).copied().unwrap_or_else(|| misuse("reading an element", self.0))
    }
    /// The size of an array.
    #[inline(always)]
    #[track_caller]
    pub fn array_size(self) -> usize {
        if let Some((ah, _)) = self.array_parts() {
            ah.size
        } else if let Some((ah, _, _)) = self.sarray_parts() {
            ah.size
        } else {
            misuse("reading an array's size", self.0)
        }
    }
    /// The capacity of an array or scalar array.
    #[inline(always)]
    #[track_caller]
    pub(crate) fn array_cap(self) -> usize {
        if let Some((ah, _)) = self.array_parts() {
            ah.capacity
        } else if let Some((ah, _, _)) = self.sarray_parts() {
            ah.capacity
        } else {
            misuse("reading an array's capacity", self.0)
        }
    }
    #[inline(always)]
    #[track_caller]
    pub fn str(self) -> &'a str {
        self.string_parts().unwrap_or_else(|| misuse("reading a string", self.0)).1
    }
    /// The bytes of a string, without the terminator.
    #[inline(always)]
    #[track_caller]
    pub fn bytes(self) -> &'a [u8] {
        self.str().as_bytes()
    }
    /// The Unicode character count recorded in a string's header.
    #[inline(always)]
    #[track_caller]
    pub fn str_char_count(self) -> usize {
        self.string_parts().unwrap_or_else(|| misuse("reading a string", self.0)).0.length
    }
    /// The capacity (in bytes, including NUL) recorded in a string's header.
    #[inline(always)]
    #[track_caller]
    pub(crate) fn str_capacity(self) -> usize {
        self.string_parts().unwrap_or_else(|| misuse("reading a string", self.0)).0.capacity
    }
    /// The object fields of a constructor.
    #[inline(always)]
    #[track_caller]
    pub fn num_objs(self) -> usize {
        self.ctor_layout().unwrap_or_else(|| misuse("counting the fields", self.0)).0
    }
    /// The scalar at byte `off` past the first `n` words of a constructor (the IR's `sproj[n, off]`).
    #[inline(always)]
    #[track_caller]
    pub fn scalar_field<S: Copy>(self, n: usize, off: usize) -> S {
        let Some(h) = self.header() else { misuse("reading a scalar field", self.0); };
        if h.tag > MAX_CTOR_TAG || n < h.other as usize || n > 8192 || off > 65536 {
            misuse("reading a scalar field", self.0);
        }
        let byte_off = layout::HEADER as usize + 8 * n + off;
        let end = byte_off + std::mem::size_of::<S>();
        if end > h.size() as usize {
            misuse("reading a scalar field", self.0);
        }
        // SAFETY: `self` is a live constructor and `[byte_off .. end]` lies within its initialized scalar area `[8 + 8*other .. cs_sz]`.
        unsafe { ((self.0 as *const u8).add(byte_off) as *const S).read_unaligned() }
    }
    /// The scalar bytes of a constructor: those past its object fields, within its size.
    #[track_caller]
    pub fn scalars(self) -> &'a [u8] {
        self.ctor_parts().unwrap_or_else(|| misuse("reading a constructor's scalars", self.0)).2
    }
    /// A scalar array's element size and its elements' bytes.
    #[track_caller]
    pub fn scalar_array(self) -> (usize, &'a [u8]) {
        let Some((_, elem, bytes)) = self.sarray_parts() else { misuse("reading a scalar array", self.0); };
        (elem, bytes)
    }
    /// The object fields and byte size of a constructor; none for another value.
    #[inline(always)]
    pub(crate) fn ctor_layout(self) -> Option<(usize, usize)> {
        let h = self.header()?;
        (h.tag <= MAX_CTOR_TAG).then_some((h.other as usize, h.size() as usize))
    }
    /// Whether the value is a constructor object.
    #[inline(always)]
    fn is_ctor(self) -> bool {
        self.heap_tag().is_some_and(|t| t <= MAX_CTOR_TAG)
    }
    /// The size of an array; none for another value.
    #[inline(always)]
    pub(crate) fn array_len(self) -> Option<usize> {
        (self.heap_tag() == Some(ARRAY)).then(|| self.array_size())
    }
    /// Borrow the value of a cell that the runtime can keep unchanged.
    #[inline(always)]
    #[track_caller]
    pub fn cell<'r, H: crate::interp::Host>(self, _rt: &'r crate::interp::Rt<H>) -> Ref<'r> where 'a: 'r {
        let value = match self.heap_tag() {
            Some(THUNK) => self.thunk_value_raw(),
            Some(TASK) => self.task_result_raw(),
            Some(REF) => {
                assert!(!self.is_shared_cell(), "a shared reference requires an owning read");
                self.local_cell_val().get()
            }
            Some(PROMISE) => self.cell_val_atomic().load(Ordering::Relaxed),
            _ => misuse("reading a cell", self.0),
        };
        Ref(value, std::marker::PhantomData)
    }
}

impl<'a, T> Ref<'a, T> {
    /// The borrowed value, for code that has not moved to these types yet.
    #[inline(always)]
    pub fn raw(self) -> O {
        self.0
    }
    /// A reference of its own to the value.
    #[inline(always)]
    pub fn to_owned(self) -> Obj<T> {
        self.retain_n(1);
        Obj(self.0, std::marker::PhantomData)
    }
    /// Add `n` references to this live value (no-op for scalars and persistent objects).
    #[inline(always)]
    pub fn retain_n(self, n: u32) {
        if let Some(h) = self.erase_any().header() {
            watch(self.0, "inc_n");
            increase_count(h, n);
        }
    }
    /// The scalar area of a constructor, including its alignment padding.
    #[inline(always)]
    pub(crate) fn ctor_scalars(self) -> &'a [u8] {
        self.erase_any().ctor_parts().expect("scalar area of a constructor").2
    }

    /// A fresh exclusive copy of a borrowed constructor, sharing its fields.
    #[inline(always)]
    pub fn copy_ctor(self) -> Obj<T> {
        let (h, objs, scalars) = self.erase_any().ctor_parts().expect("copying a borrowed constructor of another object kind");
        let copy = Obj::ctor_with_scalars(h.tag, objs.iter().map(|&o| o.to_owned()), scalars);
        Obj(copy.into_raw_any(), std::marker::PhantomData)
    }
    /// The same value, its Lean type forgotten (crate-internal, for generic `lean-rt` helpers).
    #[inline(always)]
    pub(crate) fn erase_any(self) -> Ref<'a> {
        Ref(self.0, std::marker::PhantomData)
    }
    /// The same value as one of type `U`, which it is.
    ///
    /// # Safety
    /// The underlying Lean value must have the runtime representation of `U`.
    #[inline(always)]
    pub unsafe fn cast<U>(self) -> Ref<'a, U> {
        Ref(self.0, std::marker::PhantomData)
    }
    /// Whether `self` and `other` are the same object (or the same scalar).
    #[inline(always)]
    pub fn same<U>(self, other: Ref<'_, U>) -> bool {
        self.0 == other.0
    }
    #[inline(always)]
    pub fn is_scalar(self) -> bool {
        is_scalar(self.0)
    }
    /// Make the counts of the object and of every object it reaches atomic, for references on other threads.
    pub fn mark_mt(self) {
        mark_mt(self.0)
    }
    /// [`mark_persistent`] this value and everything it reaches.
    pub fn mark_persistent(self) {
        mark_persistent(self.0)
    }
    /// The header tag of an object.
    #[inline(always)]
    #[track_caller]
    pub fn tag(self) -> u8 {
        self.erase_any().header().unwrap_or_else(|| misuse("reading a tag", self.0)).tag
    }
    /// The value as the `U` that `typed` is, when it is the same object: typed by identity, with no check of its own.
    #[inline(always)]
    pub fn as_same<U>(self, typed: Ref<'_, U>) -> Option<Ref<'a, U>> {
        (self.0 == typed.0).then_some(Ref(self.0, std::marker::PhantomData))
    }
}

impl<'a, T: Erasable> Ref<'a, T> {
    /// The same value, its Lean type forgotten.
    #[inline(always)]
    pub fn erase(self) -> Ref<'a> {
        self.erase_any()
    }
    /// The value as a `U`, checked to be one in its outermost object: what it holds keeps its types unchecked.
    #[inline(always)]
    pub fn downcast<U: crate::verified::Shape>(self) -> Result<Ref<'a, U>, String> {
        crate::verified::Shapes::outermost::<U>(self.erase())?;
        Ok(Ref(self.0, std::marker::PhantomData))
    }
    /// The value as a `U`, checked to be one with all it holds, as far as their types are known: for values leap did
    /// not make (images it did not write).
    pub fn check_shape<U: crate::verified::Shape>(self) -> Result<Ref<'a, U>, String> {
        crate::verified::Shapes::check::<U>(self.erase())?;
        Ok(Ref(self.0, std::marker::PhantomData))
    }
}

impl<'a, T> Ref<'a, T> {
    /// The raw header tag of a heap object, `None` for a scalar.
    #[inline(always)]
    fn heap_tag(self) -> Option<u8> {
        self.erase_any().header().map(|h| h.tag)
    }
    /// What the value is: a boxed scalar or the kind of object, read from its header.
    #[inline(always)]
    pub fn object_kind(self) -> ObjKind {
        let Some(t) = self.heap_tag() else { return ObjKind::Scalar };
        match t {
            t if t <= MAX_CTOR_TAG => ObjKind::Ctor(t),
            PROMISE => ObjKind::Promise,
            CLOSURE => ObjKind::Closure,
            ARRAY => ObjKind::Array,
            STRUCT_ARRAY => ObjKind::StructArray,
            SCALAR_ARRAY => ObjKind::ScalarArray,
            STRING => ObjKind::String,
            MPZ => ObjKind::BigNum,
            THUNK => ObjKind::Thunk,
            TASK => ObjKind::Task,
            REF => ObjKind::Ref,
            EXTERNAL => ObjKind::External,
            t => unknown_tag(t),
        }
    }
    /// The bytes the allocator gave the object (its cell): the allocation size from its header, so an array's or a
    /// string's capacity, not its length, rounded to the allocator's 8-byte classes; 0 for a boxed scalar.
    #[inline]
    pub fn cell_size(self) -> usize {
        let r = self.erase_any();
        let Some(h) = r.header() else { return 0; };
        let sz = if h.tag <= MAX_CTOR_TAG {
            h.heap_size() as usize
        } else {
            match h.tag {
                ARRAY => 24 + 8 * r.array_cap(),
                SCALAR_ARRAY => 24 + ((h.other & !LINEAR_MARK) as usize) * r.array_cap(),
                STRING => 32 + r.str_capacity(),
                CLOSURE => 24 + 8 * r.closure_parts().expect("closure").0.fixed as usize,
                PROMISE | REF | THUNK | TASK => if h.other == CELL_CONTEXT_MARK { 32 } else { 24 },
                EXTERNAL => h.size() as usize,
                MPZ => 8 + std::mem::size_of::<BigInt>(),
                t => unreachable!("byte size of an object with tag {t}"),
            }
        };
        align8(sz)
    }
    /// The constructor index of a boxed scalar or an object (`lean_obj_tag`).
    #[inline(always)]
    pub fn obj_tag(self) -> usize {
        if is_scalar(self.0) { unbx(self.0) } else { self.tag() as usize }
    }
    /// Whether the value is an external object.
    #[inline(always)]
    pub fn is_external(self) -> bool {
        self.heap_tag() == Some(EXTERNAL)
    }
    /// The object's reference count: 0 for a persistent object, negative for a multi-threaded one's references.
    #[inline(always)]
    pub fn ref_count(self) -> i32 {
        self.erase_any().header().map_or(0, |h| h.rc.load(Ordering::Relaxed))
    }
    /// Whether this object is shared between threads (atomic negative reference count).
    #[inline(always)]
    pub fn is_mt(self) -> bool {
        self.ref_count() < 0
    }
    /// More than one reference (persistent objects count as shared).
    #[inline(always)]
    pub fn is_shared(self) -> bool {
        self.ref_count() != 1
    }
    /// Whether this heap object lives for the process lifetime.
    #[inline(always)]
    pub fn is_persistent(self) -> bool {
        !self.is_scalar() && self.ref_count() == 0
    }
    /// Under `rc-check`: verify that `self` is live.
    #[inline(always)]
    pub fn check_live(self, what: &str) {
        check_live(self.0, what)
    }
    /// The object's address, which identifies it while it lives.
    #[inline(always)]
    pub fn addr(self) -> usize {
        self.0 as usize
    }
    /// The object's non-null address identity, usable as a lookup key in `HashSet<Root>`.
    #[inline(always)]
    pub fn id(self) -> ObjId {
        ObjId(std::ptr::NonNull::new(self.0).expect("a non-null Lean value"))
    }
}

// Reference counting.

/// Increment the reference count of `o` by `n` (for C ABI shims and internal wrappers; prefers `Ref::retain_n`).
#[inline(always)]
pub(crate) fn inc_n(o: O, n: u32) {
    // SAFETY: callers (`capi.rs` and `obj.rs`) pass a valid Lean scalar or live heap object.
    Ref(o, std::marker::PhantomData::<(&Obj, fn() -> Any)>).retain_n(n);
}

#[cold]
#[inline(never)]
fn increase_shared(h: &Header, n: u32) {
    h.rc.fetch_sub(n as i32, Ordering::Relaxed);
}

#[inline(always)]
fn increase_count(h: &Header, n: u32) {
    let count = h.rc.load(Ordering::Relaxed);
    if count > 0 {
        // A positive count is owned by this thread.
        h.rc.store(count + n as i32, Ordering::Relaxed);
    } else if count < 0 {
        increase_shared(h, n);
    }
}

#[inline(always)]
fn release_obj(o: O) {
    let r = Ref(o, std::marker::PhantomData::<(&Obj, fn() -> Any)>);
    if let Some(h) = r.header() {
        watch(o, "dec");
        if release_ref(h) {
            // SAFETY: `release_ref` just dropped the final reference to `o`.
            unsafe { destroy(o); }
        }
    }
}

#[cold]
#[inline(never)]
fn release_shared(h: &Header) -> bool {
    h.rc.fetch_add(1, Ordering::AcqRel) == -1
}

/// Release one edge to a heap object and report whether its final owner released it.
#[inline(always)]
fn release_ref(h: &Header) -> bool {
    let count = h.rc.load(Ordering::Relaxed);
    if count == 1 { return true; }
    if count > 1 {
        // A positive count is owned by this thread.
        h.rc.store(count - 1, Ordering::Relaxed);
        return false;
    }
    count < 0 && release_shared(h)
}

/// Share `o` and everything it reaches between threads (`lean_mark_mt`): their counts become atomic. The traversal
/// stops at persistent objects and at objects already shared. The calling thread owns every object it marks, and
/// publishes `o` to another thread only after marking it, through a release/acquire handoff. Reference cells
/// synchronize access to their payloads and thunks publish their evaluation once. Pending tasks and promises are
/// marked shared and observed when published.
/// An `EXTERNAL_FIELDS` object's carried tag and
/// fields are a cache its host fills, borrowed from the host's tables, so a shared one carries none: native code asks
/// the host of the thread it runs on.
pub fn mark_mt(o: O) { mark_mt_inner(o); }

/// Address ranges `[begin, end)` of mapped compacted regions (`.olean`/`.ir`/`Section::Entries`/`Section::Ir`).
/// Every object inside a compacted region has `rc == 0` and is never a `Task` or `Promise`, so `mark_persistent`
/// and `mark_mt` can skip them without dereferencing their headers (avoiding major page faults on unfaulted pages).
static IMMUTABLE_RANGES: std::sync::RwLock<Vec<(usize, usize)>> = std::sync::RwLock::new(Vec::new());
static IMMUTABLE_MIN: AtomicUsize = AtomicUsize::new(usize::MAX);
static IMMUTABLE_MAX: AtomicUsize = AtomicUsize::new(0);
static IMMUTABLE_EPOCH: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(1);

const SPAN_CACHE_LEN: usize = 16;

struct ImmutableSpanCache {
    epoch: std::cell::Cell<u64>,
    next: std::cell::Cell<u8>,
    last_mut: std::cell::Cell<(usize, usize)>,
    last_imm: std::cell::Cell<(usize, usize)>,
    entries: [std::cell::Cell<(usize, usize, bool)>; SPAN_CACHE_LEN],
}

impl ImmutableSpanCache {
    const fn new() -> Self {
        Self {
            epoch: std::cell::Cell::new(0),
            next: std::cell::Cell::new(0),
            last_mut: std::cell::Cell::new((0, 0)),
            last_imm: std::cell::Cell::new((0, 0)),
            entries: [const { std::cell::Cell::new((0, 0, false)) }; SPAN_CACHE_LEN],
        }
    }
}

thread_local! {
    static IMMUTABLE_SPAN_CACHE: ImmutableSpanCache = const { ImmutableSpanCache::new() };
}

/// Register a mapped compacted region `[begin, begin + size)` as persistent/immutable.
pub fn register_immutable_range(begin: usize, size: usize) {
    if size == 0 { return; }
    let end = begin.saturating_add(size);
    let mut ranges = IMMUTABLE_RANGES.write().expect("immutable ranges lock");
    let pos = ranges.partition_point(|r| r.0 < begin);
    ranges.insert(pos, (begin, end));
    let _ = IMMUTABLE_MIN.fetch_min(begin, Ordering::Release);
    let _ = IMMUTABLE_MAX.fetch_max(end, Ordering::Release);
    IMMUTABLE_EPOCH.fetch_add(1, Ordering::Release);
}

/// Remove a previously registered compacted region range (used by tests that explicitly `munmap` regions).
pub fn unregister_immutable_range(begin: usize, size: usize) {
    if size == 0 { return; }
    let end = begin.saturating_add(size);
    let mut ranges = IMMUTABLE_RANGES.write().expect("immutable ranges lock");
    if let Some(pos) = ranges.iter().position(|&r| r == (begin, end)) {
        ranges.remove(pos);
    }
    if ranges.is_empty() {
        IMMUTABLE_MIN.store(usize::MAX, Ordering::Release);
        IMMUTABLE_MAX.store(0, Ordering::Release);
    }
    IMMUTABLE_EPOCH.fetch_add(1, Ordering::Release);
}

/// Per-traversal immutable-range membership checker backed by a 16-entry TLS span cache, keeping both the
/// most recently hit non-immutable (heap) span and immutable (region) span in registers so mixed graphs do
/// not ping-pong through the TLS cache.
///
/// A cache miss lazily holds a read guard on `IMMUTABLE_RANGES` until `SpanLookup` is dropped, so callers
/// must not keep a `SpanLookup` alive across `register_immutable_range`/`unregister_immutable_range` or any
/// call that constructs another `SpanLookup`.
pub(crate) struct SpanLookup<'a> {
    min: usize,
    max: usize,
    epoch: u64,
    mut_lo: usize,
    mut_hi: usize,
    imm_lo: usize,
    imm_hi: usize,
    guard: Option<std::sync::RwLockReadGuard<'a, Vec<(usize, usize)>>>,
}

impl SpanLookup<'_> {
    #[inline(always)]
    pub(crate) fn new() -> Self {
        let max = IMMUTABLE_MAX.load(Ordering::Acquire);
        let min = if max != 0 { IMMUTABLE_MIN.load(Ordering::Acquire) } else { usize::MAX };
        let epoch = if max != 0 { IMMUTABLE_EPOCH.load(Ordering::Acquire) } else { 0 };
        let ((mut_lo, mut_hi), (imm_lo, imm_hi)) = if epoch != 0 {
            IMMUTABLE_SPAN_CACHE.with(|cache| {
                if cache.epoch.get() == epoch {
                    (cache.last_mut.get(), cache.last_imm.get())
                } else {
                    ((0, 0), (0, 0))
                }
            })
        } else {
            ((0, 0), (0, 0))
        };
        Self { min, max, epoch, mut_lo, mut_hi, imm_lo, imm_hi, guard: None }
    }

    #[inline(always)]
    pub(crate) fn is_immutable(&mut self, addr: usize) -> bool {
        if self.max == 0 || addr < self.min || addr >= self.max {
            return false;
        }
        if addr >= self.mut_lo && addr < self.mut_hi {
            return false;
        }
        if addr >= self.imm_lo && addr < self.imm_hi {
            return true;
        }
        self.lookup_miss(addr)
    }

    #[inline(always)]
    fn record_inline(&mut self, lo: usize, hi: usize, imm: bool) {
        if imm {
            self.imm_lo = lo;
            self.imm_hi = hi;
        } else {
            self.mut_lo = lo;
            self.mut_hi = hi;
        }
    }

    #[cold]
    fn lookup_miss(&mut self, addr: usize) -> bool {
        let hit = IMMUTABLE_SPAN_CACHE.with(|cache| {
            if cache.epoch.get() == self.epoch {
                for slot in &cache.entries {
                    let (lo, hi, imm) = slot.get();
                    if addr >= lo && addr < hi {
                        if imm {
                            cache.last_imm.set((lo, hi));
                        } else {
                            cache.last_mut.set((lo, hi));
                        }
                        return Some((lo, hi, imm));
                    }
                }
            } else {
                cache.epoch.set(self.epoch);
                cache.next.set(0);
                cache.last_mut.set((0, 0));
                cache.last_imm.set((0, 0));
                for slot in &cache.entries {
                    slot.set((0, 0, false));
                }
            }
            None
        });
        if let Some((lo, hi, imm)) = hit {
            self.record_inline(lo, hi, imm);
            return imm;
        }
        let guard = self.guard.get_or_insert_with(|| IMMUTABLE_RANGES.read().expect("immutable ranges lock"));
        let (lo, hi, imm) = range_span(guard, self.min, self.max, addr);
        IMMUTABLE_SPAN_CACHE.with(|cache| {
            let slot = (cache.next.get() as usize) & (SPAN_CACHE_LEN - 1);
            cache.entries[slot].set((lo, hi, imm));
            cache.next.set(((slot + 1) & (SPAN_CACHE_LEN - 1)) as u8);
            if imm {
                cache.last_imm.set((lo, hi));
            } else {
                cache.last_mut.set((lo, hi));
            }
        });
        self.record_inline(lo, hi, imm);
        imm
    }
}

impl Ref<'_, crate::views::Info> {
    /// Record the Info constructors whose fields cannot contain a cooperative task,
    /// reference or thunk. See Lean/Elab/InfoTree/Types.lean. Expressions (including
    /// KVMap metadata), syntax and local and metavariable contexts are data only.
    /// Leave dynamic values, callbacks and opaque payloads to the task traversal.
    #[inline]
    pub fn note_task_free_info(self) {
        use crate::views::InfoView::*;
        match self.view() {
            OfTacticInfo(_) | OfTermInfo(_) | OfPartialTermInfo(_) | OfCommandInfo(_)
            | OfMacroExpansionInfo(_) | OfErrorNameInfo(_) | OfFieldInfo(_) | OfCompletionInfo(_)
            | OfFVarAliasInfo(_) | OfFieldRedeclInfo(_) | OfChoiceInfo(_) | OfDocInfo(_) => {
                if let Some(h) = self.erase().header() && h.rc.load(Ordering::Relaxed) > 0 {
                    h.visit_children();
                }
            }
            OfUserWidgetInfo(_) | OfCustomInfo(_) | OfDelabTermInfo(_) | OfOptionInfo(_)
            | OfChoiceResolutionInfo(_) | OfDocElabInfo(_) => {}
        }
    }
}

impl Ref<'_, crate::views::MetavarContext> {
    /// Lean/MetavarContext.lean stores counters and persistent maps of declarations,
    /// names, assignments and instance flags. None can contain a task, reference or
    /// thunk. Only the local root needs a visit bit, even for a large shared context.
    #[inline]
    pub fn note_task_free_mctx(self) {
        if let Some(h) = self.erase().header() && h.rc.load(Ordering::Relaxed) > 0 {
            h.visit_children();
        }
    }
}

/// Whether a non-scalar, non-immutable heap object `r` is already a no-op for `mark_task_shared`:
/// persistent/MT (`rc <= 0`), leaf (`STRING`/`MPZ`/`SCALAR_ARRAY`/`PROMISE`/`EXTERNAL`), empty
/// compound, already-visited compound (`cs_sz & 1 != 0`), already-task-shared cell, or non-local task.
#[inline(always)]
fn is_task_shared_node_done(r: Ref<'_>) -> bool {
    let h = r.header().expect("a heap object");
    if h.rc.load(Ordering::Relaxed) <= 0 {
        return true;
    }
    let tag = h.tag;
    if tag <= MAX_CTOR_TAG {
        h.other == 0 || h.is_visited()
    } else if tag == ARRAY {
        h.is_visited() || r.array_parts().is_none_or(|(_, f)| f.is_empty())
    } else if tag == CLOSURE {
        h.is_visited() || r.closure_parts().is_none_or(|(_, f)| f.is_empty())
    } else if tag == THUNK || tag == REF {
        r.is_task_shared_cell()
    } else if tag == TASK {
        r.task_context_atomic().is_none_or(|c| c.load(Ordering::Relaxed) & LOCAL_TASK_RESULT == 0)
    } else {
        true
    }
}

/// Mark `c` as visited/task-shared on entry, returning `true` iff its children still need traversal.
/// Marking on push prevents duplicate DAG references from entering the worklist and avoids re-checking
/// popped nodes.
#[inline(always)]
fn enter_task_share(c: Ref<'_>, imm: &mut SpanLookup<'_>) -> bool {
    if c.is_scalar() || imm.is_immutable(c.addr()) {
        return false;
    }
    let h = c.header().expect("a heap object");
    if h.rc.load(Ordering::Relaxed) <= 0 {
        return false;
    }
    let tag = h.tag;
    if tag <= MAX_CTOR_TAG {
        h.other != 0 && h.visit_children()
    } else if tag == ARRAY {
        c.array_parts().is_some_and(|(_, f)| !f.is_empty()) && h.visit_children()
    } else if tag == CLOSURE {
        c.closure_parts().is_some_and(|(_, f)| !f.is_empty()) && h.visit_children()
    } else if tag == THUNK || tag == REF {
        if let Some(ctx) = c.cell_context_atomic() {
            let old = ctx.load(Ordering::Relaxed);
            if old & TASK_SHARED_CELL != 0 {
                return false;
            }
            // A thunk may first be forced outside its creating invocation. A reference
            // keeps its provenance for undo tracking and conversion on writes.
            let context = if tag == THUNK { ESCAPED_CONTEXT | (old & IMPORT_THUNK) } else { old };
            ctx.store(context | TASK_SHARED_CELL, Ordering::Relaxed);
            true
        } else {
            // Cells from Lean's C ABI have no context word.
            h.visit_children()
        }
    } else if tag == TASK {
        let ctx = c.task_context_atomic().expect("a local task has a context");
        let old = ctx.load(Ordering::Relaxed);
        if old & LOCAL_TASK_RESULT == 0 {
            return false;
        }
        ctx.store(old & !LOCAL_TASK_RESULT, Ordering::Relaxed);
        true
    } else {
        // Leaf, Promise, and External carry no cooperative-task-shared children.
        false
    }
}

/// Returns `(lo, hi, imm)` covering `addr` (`lo <= addr < hi`), where every address in `[lo, hi)` has the same
/// immutable-range membership `imm`. Caching this single span in registers avoids repeated binary searches on
/// consecutive pointers in the same compacted region or heap arena.
#[inline(always)]
fn range_span(ranges: &[(usize, usize)], min: usize, max: usize, addr: usize) -> (usize, usize, bool) {
    if addr < min {
        return (0, min, false);
    }
    if addr >= max {
        return (max, usize::MAX, false);
    }
    let idx = ranges.partition_point(|r| r.0 <= addr);
    if idx > 0 && addr < ranges[idx - 1].1 {
        let (lo, hi) = ranges[idx - 1];
        (lo, hi, true)
    } else {
        let lo = if idx > 0 { ranges[idx - 1].1 } else { 0 };
        let hi = if idx < ranges.len() { ranges[idx].0 } else { usize::MAX };
        (lo, hi, false)
    }
}

#[cfg(test)]
fn is_in_immutable_range(addr: usize) -> bool {
    let max = IMMUTABLE_MAX.load(Ordering::Acquire);
    if max == 0 || addr >= max { return false; }
    let min = IMMUTABLE_MIN.load(Ordering::Acquire);
    if addr < min { return false; }
    let ranges = IMMUTABLE_RANGES.read().expect("immutable ranges lock");
    range_span(&ranges, min, max, addr).2
}

fn mark_mt_inner(o: O) {
    if is_scalar(o) || o.is_null() { return; }
    let mut imm = SpanLookup::new();
    if imm.is_immutable(o as usize) { return; }
    let root_r = Ref(o, std::marker::PhantomData::<(&Obj, fn() -> Any)>);
    let root_h = root_r.header().expect("heap object");
    let root_count = root_h.rc.load(Ordering::Relaxed);
    if root_count <= 0 && !matches!(root_h.tag, TASK | PROMISE) { return; }
    let root_t = root_h.tag;
    if root_count > 0 && ((root_t <= MAX_CTOR_TAG && root_h.other == 0)
        || matches!(root_t, STRING | MPZ | SCALAR_ARRAY))
    {
        root_h.rc.store(-root_count, Ordering::Relaxed);
        return;
    }
    #[inline(always)]
    fn pop_heap(todo: &mut smallvec::SmallVec<[O; 32]>) -> Option<O> {
        while let Some(p) = todo.pop() {
            if !is_scalar(p) && !p.is_null() {
                return Some(p);
            }
        }
        None
    }
    let mut todo: smallvec::SmallVec<[O; 32]> = smallvec::SmallVec::new();
    let mut seen_tasks = rustc_hash::FxHashSet::default();
    let mut cur = o;
    let mut cur_checked = true;
    loop {
        if !cur_checked && imm.is_immutable(cur as usize) {
            let Some(p) = pop_heap(&mut todo) else { return; };
            cur = p;
            continue;
        }
        cur_checked = false;
        let r = Ref(cur, std::marker::PhantomData::<(&Obj, fn() -> Any)>);
        let h = r.header().expect("heap object");
        let count = h.rc.load(Ordering::Relaxed);
        if count <= 0 {
            match h.tag {
                TASK => mark_task_result(r, &mut todo, &mut seen_tasks),
                PROMISE => mark_promise_shared(r, &mut todo),
                _ => {}
            }
            let Some(p) = pop_heap(&mut todo) else { return; };
            cur = p;
            continue;
        }
        let tag = h.tag;
        let mut next: O = std::ptr::null_mut();
        match tag {
            t if t <= MAX_CTOR_TAG => {
                if let GraphNode::Compound(fields) = r.graph_node() {
                    for &c in fields {
                        let p = c.0;
                        if is_scalar(p) || p.is_null() { continue; }
                        if imm.is_immutable(p as usize) { continue; }
                        let ch = c.header().expect("heap object");
                        let cc = ch.rc.load(Ordering::Relaxed);
                        if cc <= 0 {
                            if matches!(ch.tag, TASK | PROMISE) {
                                if next.is_null() { next = p; } else { todo.push(p); }
                            }
                            continue;
                        }
                        let ct = ch.tag;
                        if (ct <= MAX_CTOR_TAG && ch.other == 0) || matches!(ct, STRING | MPZ | SCALAR_ARRAY) {
                            ch.rc.store(-cc, Ordering::Relaxed);
                            continue;
                        }
                        if next.is_null() { next = p; } else { todo.push(p); }
                    }
                }
            }
            REF | THUNK => {
                r.set_cell_context(ESCAPED_CONTEXT);
                push_borrowable_children(r, &mut todo);
            }
            TASK => {
                mark_task_result(r, &mut todo, &mut seen_tasks);
                let f = r.cell_fun_atomic().load(Ordering::Acquire);
                if !is_scalar(f) && !f.is_null() { todo.push(f); }
            }
            EXTERNAL => {
                r.clear_external_fields(true);
            }
            PROMISE => {
                mark_promise_shared(r, &mut todo);
                let f = r.cell_fun_raw_relaxed();
                if !is_scalar(f) && !f.is_null() { todo.push(f); }
            }
            ARRAY | CLOSURE => {
                if let GraphNode::Compound(fields) = r.graph_node() {
                    for &c in fields {
                        let p = c.0;
                        if is_scalar(p) || p.is_null() { continue; }
                        if imm.is_immutable(p as usize) { continue; }
                        let ch = c.header().expect("heap object");
                        let cc = ch.rc.load(Ordering::Relaxed);
                        if cc <= 0 {
                            if matches!(ch.tag, TASK | PROMISE) {
                                if next.is_null() { next = p; } else { todo.push(p); }
                            }
                            continue;
                        }
                        let ct = ch.tag;
                        if (ct <= MAX_CTOR_TAG && ch.other == 0) || matches!(ct, STRING | MPZ | SCALAR_ARRAY) {
                            ch.rc.store(-cc, Ordering::Relaxed);
                            continue;
                        }
                        if next.is_null() { next = p; } else { todo.push(p); }
                    }
                } else {
                    push_borrowable_children(r, &mut todo);
                }
            }
            _ => {}
        }
        h.forget_children();
        h.rc.store(-count, Ordering::Relaxed);
        if !next.is_null() {
            cur = next;
            cur_checked = true;
            continue;
        }
        let Some(p) = pop_heap(&mut todo) else { return; };
        cur = p;
    }
}

fn mark_promise_shared(r: Ref<'_>, todo: &mut smallvec::SmallVec<[O; 32]>) {
    let v = r.cell_val_atomic().load(Ordering::Relaxed);
    if !is_scalar(v) && !v.is_null() {
        Ref(v, std::marker::PhantomData).task_mark_shared_resolver();
        todo.push(v);
    }
}

fn mark_task_result(r: Ref<'_>, todo: &mut smallvec::SmallVec<[O; 32]>, seen: &mut rustc_hash::FxHashSet<usize>) {
    if !seen.insert(r.0 as usize) { return; }
    let result = r.task_result_raw();
    if result.is_null() {
        r.task_observe();
    } else {
        assert!(r.task_state().converted, "a completed task is converted before sharing");
        todo.push(result);
    }
}
/// Make `o` and everything it reaches persistent (cached constants). An object shared between threads keeps its
/// atomic count, which other threads may be changing, and stays alive instead through one reference never released.
pub fn mark_persistent(o: O) {
    if is_scalar(o) || o.is_null() { return; }
    let mut imm = SpanLookup::new();
    if imm.is_immutable(o as usize) { return; }
    let root_r = Ref(o, std::marker::PhantomData::<(&Obj, fn() -> Any)>);
    let root_h = root_r.header().expect("heap object");
    let root_count = root_h.rc.load(Ordering::Relaxed);
    if root_count == 0 { return; }
    let root_t = root_h.tag;
    if root_count > 0 && ((root_t <= MAX_CTOR_TAG && root_h.other == 0)
        || matches!(root_t, STRING | MPZ | SCALAR_ARRAY))
    {
        root_h.rc.store(0, Ordering::Relaxed);
        return;
    }
    let mut todo: smallvec::SmallVec<[O; 32]> = smallvec::SmallVec::new();
    let mut seen_tasks = rustc_hash::FxHashSet::default();
    let mut seen_promises = rustc_hash::FxHashSet::default();
    let mut cur = o;
    let mut cur_checked = true;
    loop {
        if !cur_checked && imm.is_immutable(cur as usize) {
            loop {
                let Some(p) = todo.pop() else { return; };
                if !is_scalar(p) && !p.is_null() { cur = p; break; }
            }
            continue;
        }
        cur_checked = false;
        let r = Ref(cur, std::marker::PhantomData::<(&Obj, fn() -> Any)>);
        let h = r.header().expect("heap object");
        let count = h.rc.load(Ordering::Relaxed);
        if count == 0 {
            loop {
                let Some(p) = todo.pop() else { return; };
                if !is_scalar(p) && !p.is_null() { cur = p; break; }
            }
            continue;
        }
        if count < 0 {
            let t = h.tag;
            if t == TASK && seen_tasks.contains(&(cur as usize)) {
                loop {
                    let Some(p) = todo.pop() else { return; };
                    if !is_scalar(p) && !p.is_null() { cur = p; break; }
                }
                continue;
            }
            if t == PROMISE && !seen_promises.insert(cur as usize) {
                loop {
                    let Some(p) = todo.pop() else { return; };
                    if !is_scalar(p) && !p.is_null() { cur = p; break; }
                }
                continue;
            }
            h.rc.fetch_sub(1, Ordering::Relaxed);
            match t {
                TASK => mark_task_result(r, &mut todo, &mut seen_tasks),
                PROMISE => mark_promise_shared(r, &mut todo),
                _ => {}
            }
            loop {
                let Some(p) = todo.pop() else { return; };
                if !is_scalar(p) && !p.is_null() { cur = p; break; }
            }
            continue;
        }
        let tag = h.tag;
        let mut next: O = std::ptr::null_mut();
        if tag == TASK {
            mark_task_result(r, &mut todo, &mut seen_tasks);
            todo.push(r.cell_fun_atomic().load(Ordering::Acquire));
        } else if tag <= MAX_CTOR_TAG || tag == ARRAY || tag == CLOSURE {
            if let GraphNode::Compound(fields) = r.graph_node() {
                for &c in fields {
                    let p = c.0;
                    if is_scalar(p) || p.is_null() { continue; }
                    if imm.is_immutable(p as usize) { continue; }
                    let ch = c.header().expect("heap object");
                    let cc = ch.rc.load(Ordering::Relaxed);
                    if cc == 0 { continue; }
                    if cc > 0 {
                        let ct = ch.tag;
                        if (ct <= MAX_CTOR_TAG && ch.other == 0) || matches!(ct, STRING | MPZ | SCALAR_ARRAY) {
                            ch.rc.store(0, Ordering::Relaxed);
                            continue;
                        }
                    }
                    if next.is_null() { next = p; } else { todo.push(p); }
                }
            }
        } else if tag == PROMISE {
            mark_promise_shared(r, &mut todo);
            let f = r.cell_fun_raw_relaxed();
            if !is_scalar(f) && !f.is_null() { todo.push(f); }
        } else {
            push_borrowable_children(r, &mut todo);
        }
        h.forget_children();
        h.rc.store(0, Ordering::Relaxed);
        if !next.is_null() {
            cur = next;
            cur_checked = true;
            continue;
        }
        loop {
            let Some(p) = todo.pop() else { return; };
            if !is_scalar(p) && !p.is_null() { cur = p; break; }
        }
    }
}

/// Push the objects `r` keeps alive through borrowable edges onto `out`.
fn push_borrowable_children(r: Ref<'_>, out: &mut smallvec::SmallVec<[O; 32]>) {
    match r.graph_node() {
        GraphNode::Compound(fields) => out.extend(fields.iter().map(|c| c.0)),
        GraphNode::Ref if r.is_shared_cell() => {}
        GraphNode::Thunk if r.is_shared_cell() => out.push(r.thunk_value_raw()),
        GraphNode::Task => {
            out.push(r.task_result_raw());
            out.push(r.cell_fun_atomic().load(Ordering::Acquire));
        }
        GraphNode::Promise => {
            out.push(r.cell_val_atomic().load(Ordering::Relaxed));
            out.push(r.cell_fun_raw_relaxed());
        }
        GraphNode::Ref | GraphNode::Thunk => {
            out.push(r.local_cell_val().get());
            out.push(r.local_cell_fun().get());
        }
        GraphNode::External | GraphNode::Leaf => {}
    }
}

/// Drain objects whose final reference has been released, including work added by finalizers.
#[inline(always)]
fn release_ctor_children(fields: &[Ref<'_>], mut on_dead: impl FnMut(O)) {
    for &c in fields {
        let raw = c.0;
        check_live(raw, "release of a field");
        watch(raw, "release as a field");
        if let Some(h) = c.header() && release_ref(h) {
            on_dead(raw);
        }
    }
}

struct Releases {
    pending: Vec<O>,
    draining: bool,
}

thread_local! {
    static RELEASES: std::cell::RefCell<Releases> = const {
        std::cell::RefCell::new(Releases { pending: Vec::new(), draining: false })
    };
}

#[cold]
#[inline(never)]
fn spill_release(c: O) {
    RELEASES.with(|cell| cell.borrow_mut().pending.push(c));
}

#[cold]
#[inline(never)]
fn spill_all(o: O, extra: &[O]) {
    RELEASES.with(|cell| {
        let pending = &mut cell.borrow_mut().pending;
        if !extra.is_empty() {
            pending.extend_from_slice(extra);
        }
        pending.push(o);
    });
}

/// # Safety
/// The final reference to heap object `o` has just been released; no other references to `o` remain.
#[inline(never)]
unsafe fn destroy(o: O) {
    // Constructors, strings, scalar arrays, closures, and arrays have no finalizer: drain them on an uninitialized
    // stack buffer local to `with_free` unless an object with a finalizer/cell protocol is reached or the buffer spills.
    let needs_drain = with_free(|free| {
        let mut o = o;
        let mut stack = [std::mem::MaybeUninit::<O>::uninit(); 64];
        let mut len: usize = 0;
        let mut spilled = false;
        // SAFETY: `o` and every dead child pushed onto `stack` or spilled to `RELEASES` have zero remaining
        // references; `stack[..len]` is initialized; `with_free` ends before any finalizer in `RELEASES` runs.
        unsafe {
            loop {
                debug_assert!(!is_scalar(o) && !o.is_null());
                let h = &*o;
                let tag = h.tag;
                let size = h.heap_size() as usize;
                let mut next: O = std::ptr::null_mut();
                let free_sz = if tag <= MAX_CTOR_TAG {
                    let n = h.other as usize;
                    if n != 0 {
                        let fields = std::slice::from_raw_parts((o as *const Ref<'_>).add(1), n);
                        release_ctor_children(fields, |c| {
                            if next.is_null() {
                                next = c;
                            } else if len < 64 {
                                stack[len].write(c);
                                len += 1;
                            } else {
                                spilled = true;
                                spill_release(c);
                            }
                        });
                    }
                    if size > 0 && size <= SMALL {
                        #[cfg(not(any(feature = "rc-check", feature = "heap-check")))]
                        {
                            let c = (size + 7) >> 3;
                            *(o as *mut *mut u8) = free.heads[c];
                            free.heads[c] = o as *mut u8;
                            if !next.is_null() {
                                o = next;
                                continue;
                            }
                            if len > 0 {
                                len -= 1;
                                o = stack[len].assume_init();
                                continue;
                            }
                            return spilled;
                        }
                        #[cfg(any(feature = "rc-check", feature = "heap-check"))]
                        Some(size)
                    } else {
                        let r = Ref(o, std::marker::PhantomData::<(&Obj, fn() -> Any)>);
                        Some(r.cell_size())
                    }
                } else if tag == ARRAY {
                    let ah = &*(o as *const ArrayHeader);
                    let n = ah.size;
                    let cap = ah.capacity;
                    if n != 0 {
                        let elems = std::slice::from_raw_parts((o as *const Ref<'_>).add(3), n);
                        release_ctor_children(elems, |c| {
                            if next.is_null() {
                                next = c;
                            } else if len < 64 {
                                stack[len].write(c);
                                len += 1;
                            } else {
                                spilled = true;
                                spill_release(c);
                            }
                        });
                    }
                    Some(24 + 8 * cap)
                } else if tag == CLOSURE {
                    let ch = &*(o as *const ClosureHeader);
                    let n = ch.fixed as usize;
                    if n != 0 {
                        let elems = std::slice::from_raw_parts((o as *const Ref<'_>).add(3), n);
                        release_ctor_children(elems, |c| {
                            if next.is_null() {
                                next = c;
                            } else if len < 64 {
                                stack[len].write(c);
                                len += 1;
                            } else {
                                spilled = true;
                                spill_release(c);
                            }
                        });
                    }
                    Some(24 + 8 * n)
                } else if tag == STRING {
                    let sh = &*(o as *const StringHeader);
                    Some(align8(32 + sh.capacity))
                } else if tag == SCALAR_ARRAY {
                    let ah = &*(o as *const ArrayHeader);
                    Some(align8(24 + ((h.other & !LINEAR_MARK) as usize) * ah.capacity))
                } else if tag == EXTERNAL && h.other == EXTERNAL_FIELDS {
                    Some(align8(size))
                } else {
                    None
                };
                if let Some(sz) = free_sz {
                    #[cfg(not(any(feature = "rc-check", feature = "heap-check")))]
                    if sz <= SMALL {
                        let c = (sz + 7) >> 3;
                        *(o as *mut *mut u8) = free.heads[c];
                        free.heads[c] = o as *mut u8;
                    } else {
                        raw_free(o, sz, Some(free));
                    }
                    #[cfg(any(feature = "rc-check", feature = "heap-check"))]
                    raw_free(o, sz, Some(free));
                    if !next.is_null() {
                        o = next;
                        continue;
                    }
                    if len > 0 {
                        len -= 1;
                        o = stack[len].assume_init();
                        continue;
                    }
                    return spilled;
                }
                let extra = std::slice::from_raw_parts(stack.as_ptr() as *const O, len);
                spill_all(o, extra);
                return true;
            }
        }
    });
    if !needs_drain {
        return;
    }
    drain_releases();
}

#[cold]
#[inline(never)]
fn drain_releases() {
    RELEASES.with(|cell| {
        {
            let mut releases = cell.borrow_mut();
            if releases.draining || releases.pending.is_empty() {
                return;
            }
            releases.draining = true;
        }
        // SAFETY: every object in `RELEASES.pending` has zero remaining references; `with_free` and `RefCell` borrows
        // always end before `free_cell(fin)` (which may run an external finalizer that reenters `destroy`).
        unsafe {
            loop {
                let mut stack = [std::mem::MaybeUninit::<O>::uninit(); 64];
                let mut len = {
                    let mut releases = cell.borrow_mut();
                    let take = releases.pending.len().min(64);
                    let split = releases.pending.len() - take;
                    for (i, &p) in releases.pending[split..].iter().enumerate() {
                        stack[i].write(p);
                    }
                    releases.pending.truncate(split);
                    take
                };
                if len == 0 {
                    cell.borrow_mut().draining = false;
                    return;
                }
                let fin: Option<O> = with_free(|free| {
                    len -= 1;
                    let mut o = stack[len].assume_init();
                    loop {
                        let h = &*o;
                        let tag = h.tag;
                        let size = h.heap_size() as usize;
                        let mut next: O = std::ptr::null_mut();
                        let free_sz = if tag <= MAX_CTOR_TAG {
                            let n = h.other as usize;
                            if n != 0 {
                                let fields = std::slice::from_raw_parts((o as *const Ref<'_>).add(1), n);
                                release_ctor_children(fields, |c| {
                                    if next.is_null() {
                                        next = c;
                                    } else if len < 64 {
                                        stack[len].write(c);
                                        len += 1;
                                    } else {
                                        cell.borrow_mut().pending.push(c);
                                    }
                                });
                            }
                            if size > 0 {
                                Some(size)
                            } else {
                                Some(Ref(o, std::marker::PhantomData::<(&Obj, fn() -> Any)>).cell_size())
                            }
                        } else if tag == ARRAY {
                            let ah = &*(o as *const ArrayHeader);
                            let n = ah.size;
                            let cap = ah.capacity;
                            if n != 0 {
                                let elems = std::slice::from_raw_parts((o as *const Ref<'_>).add(3), n);
                                release_ctor_children(elems, |c| {
                                    if next.is_null() { next = c; }
                                    else if len < 64 { stack[len].write(c); len += 1; }
                                    else { cell.borrow_mut().pending.push(c); }
                                });
                            }
                            Some(24 + 8 * cap)
                        } else if tag == CLOSURE {
                            let ch = &*(o as *const ClosureHeader);
                            let n = ch.fixed as usize;
                            if n != 0 {
                                let elems = std::slice::from_raw_parts((o as *const Ref<'_>).add(3), n);
                                release_ctor_children(elems, |c| {
                                    if next.is_null() { next = c; }
                                    else if len < 64 { stack[len].write(c); len += 1; }
                                    else { cell.borrow_mut().pending.push(c); }
                                });
                            }
                            Some(24 + 8 * n)
                        } else if tag == STRING {
                            let sh = &*(o as *const StringHeader);
                            Some(align8(32 + sh.capacity))
                        } else if tag == SCALAR_ARRAY {
                            let ah = &*(o as *const ArrayHeader);
                            Some(align8(24 + ((h.other & !LINEAR_MARK) as usize) * ah.capacity))
                        } else if tag == EXTERNAL && h.other == EXTERNAL_FIELDS {
                            Some(align8(size))
                        } else {
                            None
                        };
                        if let Some(sz) = free_sz {
                            #[cfg(not(any(feature = "rc-check", feature = "heap-check")))]
                            if sz <= SMALL {
                                let c = (sz + 7) >> 3;
                                *(o as *mut *mut u8) = free.heads[c];
                                free.heads[c] = o as *mut u8;
                            } else {
                                raw_free(o, sz, Some(free));
                            }
                            #[cfg(any(feature = "rc-check", feature = "heap-check"))]
                            raw_free(o, sz, Some(free));
                            if !next.is_null() { o = next; continue; }
                            if len > 0 { len -= 1; o = stack[len].assume_init(); continue; }
                            return None;
                        }
                        if len > 0 {
                            let extra = std::slice::from_raw_parts(stack.as_ptr() as *const O, len);
                            cell.borrow_mut().pending.extend_from_slice(extra);
                        }
                        return Some(o);
                    }
                });
                if let Some(o) = fin {
                    release_children(o, &mut cell.borrow_mut().pending);
                    // External finalizers may call dec. No borrow of the work list spans this call.
                    free_cell(o);
                }
            }
        }
    })
}

/// Release the references `o` holds: those dropping to zero are pushed on `todo` to be freed.
#[inline(always)]
fn release_children(o: O, todo: &mut Vec<O>) {
    #[inline(always)]
    fn rel(c: O, todo: &mut Vec<O>) {
        check_live(c, "release of a field");
        watch(c, "release as a field");
        if !is_scalar(c) && !c.is_null()
            && let Some(h) = Ref(c, std::marker::PhantomData::<(&Obj, fn() -> Any)>).header()
            && release_ref(h)
        {
            todo.push(c);
        }
    }
    let r = Ref(o, std::marker::PhantomData::<(&Obj, fn() -> Any)>);
    match r.graph_node() {
        GraphNode::Compound(fields) => {
            for &c in fields {
                rel(c.0, todo);
            }
        }
        GraphNode::Promise => {
            let task = r.cell_val_atomic().load(Ordering::Relaxed);
            if let Some(observed) = Ref(task, std::marker::PhantomData).task_try_publish(Obj::scalar(0)) {
                DROPPED_PROMISES.with(|d| d.borrow_mut().push(task as usize));
                if observed { crate::tasks::notify_shared_completion(); }
            }
            rel(task, todo);
            rel(r.cell_fun_raw_relaxed(), todo);
        }
        GraphNode::Task => {
            rel(r.task_result_raw(), todo);
            rel(r.cell_fun_atomic().load(Ordering::Acquire), todo);
        }
        GraphNode::Ref | GraphNode::Thunk => {
            rel(r.cell_val_atomic().load(Ordering::Relaxed), todo);
            rel(r.cell_fun_raw_relaxed(), todo);
        }
        GraphNode::External | GraphNode::Leaf => {}
    }
}

thread_local! {
    /// The tasks of promises dropped unresolved (resolved to `none`) since [`take_dropped_promises`], whose dependents
    /// can run. An address is a key only: the task may be gone.
    static DROPPED_PROMISES: std::cell::RefCell<Vec<usize>> = const { std::cell::RefCell::new(Vec::new()) };
}
/// The tasks of promises dropped since the last call.
pub fn take_dropped_promises() -> Vec<usize> {
    DROPPED_PROMISES.with(|d| std::mem::take(&mut *d.borrow_mut()))
}

/// Free the memory of `o` alone (the IR's `del`, and after `destroy` released its children).
///
/// # Safety
/// `o` must be an exclusively owned, non-scalar Lean heap object allocated by this allocator whose references have all
/// ended (or whose children were moved out by `del`); calling `free_cell` frees `o` and runs any `MPZ`/`EXTERNAL`
/// finalizer once.
pub(crate) unsafe fn free_cell(o: O) {
    let r = Ref(o, std::marker::PhantomData::<(&Obj, fn() -> Any)>);
    let h = r.header().expect("freeing a heap object");
    let tag = h.tag;
    let other = h.other;
    let sz = r.cell_size();
    // SAFETY: caller guarantees `o` is exclusively dead; drop any owned Rust payload before returning the cell of `sz` bytes.
    unsafe {
        if tag == MPZ {
            ptr::drop_in_place(&mut (*(o as *mut MpzOurHeader)).value);
        } else if tag == EXTERNAL {
            let (kind, data) = r.external_word().expect("an external");
            if let Some(class) = crate::capi::c_class(kind) {
                (class.finalize)(data as *mut std::ffi::c_void);
            } else if other & EXTERNAL_OWNED != 0 {
                let &(_, finalize) = EXTERNAL_FINALIZERS[kind].get().expect("owned external finalizer");
                finalize(data);
            }
        }
        raw_free(o, sz, None);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// `Ref::cell_size` is the bytes the allocator took for the object: for each kind, what this thread's live
    /// small-object bytes grew by when it was allocated.
    #[test]
    fn mark_mt_and_persistent_traverse_ref_and_thunk_cells() {
        let ref_mt = Obj::new_cell(Obj::string("ref-mt-val"));
        mark_mt(ref_mt.borrow().0);
        assert!(ref_mt.borrow().ref_count() < 0);
        assert!(ref_mt.borrow().read_ref_cell(false).borrow().ref_count() < 0);
        drop(ref_mt);

        let ref_scalar = Obj::new_cell(Obj::scalar(7));
        mark_mt(ref_scalar.borrow().0);
        assert!(ref_scalar.borrow().ref_count() < 0);
        drop(ref_scalar);

        let ref_p = Obj::new_cell(Obj::string("ref-pers-val"));
        mark_persistent(ref_p.borrow().0);
        assert_eq!(ref_p.borrow().ref_count(), 0);
        assert_eq!(ref_p.borrow().read_ref_cell(false).borrow().ref_count(), 0);
    }

    #[test]
    fn task_capture_skips_data_info_and_visits_dynamic_payloads() {
        use crate::views::{CustomInfo, ElabInfo, Info, Name, Syntax};
        let data = Obj::<ElabInfo>::new(Obj::<Name>::anonymous_impl(), Obj::<Syntax>::missing());
        let choice = Obj::<Info>::of_choice_info(data.clone());
        let size = choice.borrow().erase().cell_size();
        choice.borrow().note_task_free_info();
        let thunk = Obj::new_thunk_in(Obj::closure(0, 1), 17);
        let dynamic = Obj::pair(Obj::<Name>::of_str("Test"), thunk.clone());
        let custom = Obj::<Info>::of_custom_info(Obj::<CustomInfo>::new(Obj::<Syntax>::missing(), dynamic.erase()));
        custom.borrow().note_task_free_info();
        let root = Obj::array([choice.clone().erase(), custom.erase()].into_iter());
        root.borrow().mark_task_shared();
        assert!(thunk.borrow().is_task_shared_cell());
        assert!(!data.borrow().erase().header().unwrap().is_visited());
        assert_eq!(choice.borrow().erase().cell_size(), size);
        root.mark_mt();
        assert!(data.borrow().erase().ref_count() < 0);
        assert!(thunk.borrow().is_shared_cell());
    }

    #[test]
    fn task_capture_visits_shared_subgraphs_and_nested_thunks_once() {
        let leaf = Obj::new_thunk_in(Obj::closure(0, 1), 17);
        let mut dag = Obj::ctor(0, [leaf.clone()], 0);
        for _ in 0..64 {
            dag = Obj::ctor(0, [dag.clone(), dag], 0);
        }
        let forced = Obj::new_cell_in(THUNK, dag.clone(), Obj::scalar(0), 17);
        let nested = Obj::new_thunk_in(Obj::closure_of(0, 2, vec![forced.clone()]), 17);
        let root = Obj::array([nested.clone(), dag.clone()].into_iter());
        let refs = dag.borrow().ref_count();
        for _ in 0..2 {
            root.borrow().mark_task_shared();
            for cell in [&leaf, &forced, &nested] {
                assert!(cell.borrow().is_task_shared_cell());
                assert_eq!(cell.borrow().ref_count(), 2);
            }
            assert_eq!(dag.borrow().ref_count(), refs);
        }
    }

    #[test]
    fn task_shared_reference_visits_each_mixed_list_tail_once() {
        let cell = Obj::new_cell_in(REF, Obj::scalar(0), Obj::scalar(0), 23);
        let r = cell.borrow();
        r.mark_task_shared();
        for _ in 0..10_000 {
            let tail = r.read_ref_cell(true);
            if let Some(h) = tail.borrow().header() {
                assert!(!h.visit_children());
                assert!(tail.is_exclusive());
            }
            let t = Obj::new_thunk_in(Obj::closure(0, 1), 23);
            r.set_local_ref(Obj::ctor(1, [t.clone(), tail], 0));
            assert!(t.borrow().is_task_shared_cell());
        }
    }

    #[test]
    fn exclusive_edits_invalidate_task_visits_and_preserve_sizes() {
        for mut root in [Obj::ctor(1, [Obj::scalar(0)], 8), Obj::array([Obj::scalar(0)].into_iter())] {
            let size = root.borrow().cell_size();
            root.borrow().mark_task_shared();
            assert!(root.is_exclusive());
            assert_eq!(root.borrow().cell_size(), size);
            let leaf = Obj::new_thunk_in(Obj::closure(0, 1), 23);
            if root.borrow().tag() == ARRAY { root.array_set(0, leaf.clone()); }
            else { root.set_field(0, leaf.clone()); }
            root.borrow().mark_task_shared();
            assert!(leaf.borrow().is_task_shared_cell());
            root.mark_mt();
            assert_eq!(root.borrow().header().unwrap().cs_sz.load(Ordering::Relaxed) & 1, 0);
            assert!(leaf.borrow().is_shared_cell());
        }
    }

    #[test]
    fn task_capture_walks_deep_thunk_chains_iteratively() {
        let leaf = Obj::new_thunk_in(Obj::closure(0, 1), 11);
        let mut root = leaf.clone();
        for _ in 0..10_000 {
            root = Obj::new_cell_in(THUNK, root, Obj::scalar(0), 11);
        }
        root.borrow().mark_task_shared();
        assert!(leaf.borrow().is_task_shared_cell());
        assert_eq!(leaf.borrow().ref_count(), 2);
    }

    #[test]
    fn captured_reference_keeps_its_context_and_shares_future_values() {
        let cell = Obj::new_cell_in(REF, Obj::scalar(0), Obj::scalar(0), 23);
        let r = cell.borrow();
        r.mark_task_shared();
        assert_eq!(r.cell_context(), 23);
        assert!(r.is_task_shared_cell());
        let leaf = Obj::new_thunk_in(Obj::closure(0, 1), 23);
        r.set_local_ref(leaf.clone());
        assert!(leaf.borrow().is_task_shared_cell());
        r.set_cell_context(ESCAPED_CONTEXT);
        assert_eq!(r.cell_context(), ESCAPED_CONTEXT);
        let next = Obj::new_thunk_in(Obj::closure(0, 1), 24);
        assert!(r.swap_local_ref(next.clone()).borrow().same(leaf.borrow()));
        assert!(next.borrow().is_task_shared_cell());
        drop(r.read_ref_cell(true));
        let restored = Obj::new_thunk_in(Obj::closure(0, 1), 25);
        r.restore_local_ref(restored.clone());
        assert!(restored.borrow().is_task_shared_cell());
    }

    #[test]
    fn discarded_resolution_does_not_share_the_unused_value() {
        let task = Obj::pending_task(Obj::scalar(0), 1);
        let first = Obj::new_thunk_in(Obj::closure(0, 1), 25);
        let second = Obj::new_thunk_in(Obj::closure(0, 1), 25);
        assert!(matches!(task.borrow().task_try_publish_local(first.clone()), TaskLocalPublish::Published));
        assert!(first.borrow().is_task_shared_cell());
        assert!(matches!(task.borrow().task_try_publish_local(second.clone()), TaskLocalPublish::AlreadyResolved));
        assert!(!second.borrow().is_task_shared_cell());
    }

    #[test]
    fn drain_releases_wide_array_with_reentrant_finalizers() {
        use std::rc::Rc;
        use std::cell::Cell;

        struct CountDrop {
            drops: Rc<Cell<usize>>,
            reenter: bool,
        }
        impl Drop for CountDrop {
            fn drop(&mut self) {
                self.drops.set(self.drops.get() + 1);
                if self.reenter {
                    // Re-entrantly trigger another wide spill (> 64 children) inside a finalizer.
                    let inner: Vec<Obj> = (0..90)
                        .map(|i| Obj::ctor(0, [Obj::string(&format!("re-{i}")), Obj::scalar(i)], 0))
                        .collect();
                    drop(Obj::array(inner.into_iter()));
                }
            }
        }

        let drops = Rc::new(Cell::new(0usize));
        let mut elems = Vec::with_capacity(220);
        let mut expected_drops = 0usize;
        for i in 0..220 {
            if i % 17 == 0 {
                expected_drops += 1;
                elems.push(Obj::external_owned(99, CountDrop { drops: Rc::clone(&drops), reenter: i % 34 == 0 }));
            } else if i % 3 == 0 {
                elems.push(Obj::ctor(0, [Obj::string(&format!("elem-{i}")), Obj::ctor(1, [], 0)], 0));
            } else {
                elems.push(Obj::closure_of(i as u32, 2, vec![Obj::ctor(0, [Obj::scalar(i)], 0)]));
            }
        }
        let wide = Obj::array(elems.into_iter());
        drop(wide);
        assert_eq!(drops.get(), expected_drops);
    }

    #[test]
    fn mark_task_shared_handles_dags_empty_compounds_cycles_and_visited_heap_size() {
        // DAG with duplicate children and visited `heap_size` parity.
        let leaf = Obj::new_thunk_in(Obj::closure(0, 1), 27);
        let inner = Obj::ctor(1, [leaf.clone(), leaf.clone()], 5);
        let orig_size = inner.borrow().header().unwrap().size();
        let orig_cell = inner.borrow().cell_size();
        let arr = Obj::array([inner.clone(), inner.clone(), leaf.clone()].into_iter());
        arr.borrow().mark_task_shared();
        assert!(leaf.borrow().is_task_shared_cell());
        assert_eq!(leaf.borrow().cell_context(), ESCAPED_CONTEXT);
        assert!(inner.borrow().header().unwrap().is_visited());
        assert_eq!(inner.borrow().header().unwrap().heap_size(), orig_size);
        assert_eq!(inner.borrow().cell_size(), orig_cell);

        // Empty arrays and 0-capture closures stay unmarked.
        let empty_arr = Obj::array(std::iter::empty::<Obj>());
        let empty_cls = Obj::closure(0, 1);
        empty_arr.borrow().mark_task_shared();
        empty_cls.borrow().mark_task_shared();
        assert!(!empty_arr.borrow().header().unwrap().is_visited());
        assert!(!empty_cls.borrow().header().unwrap().is_visited());

        // Reference cycle carrying a thunk terminates and marks both cells.
        let cyc_thunk = Obj::new_thunk_in(Obj::closure(0, 1), 29);
        let cyc_ref = Obj::new_cell_in(REF, Obj::scalar(0), Obj::scalar(0), 29);
        let pair = Obj::ctor(0, [cyc_ref.clone(), cyc_thunk.clone()], 0);
        cyc_ref.borrow().set_local_ref(pair);
        cyc_ref.borrow().mark_task_shared();
        assert!(cyc_ref.borrow().is_task_shared_cell());
        assert!(cyc_thunk.borrow().is_task_shared_cell());
        cyc_ref.borrow().set_local_ref(Obj::scalar(0));

        // Unmapped address inside a registered immutable range is skipped without dereferencing.
        let base = 0x7000_0000_0000usize;
        register_immutable_range(base, 4096);
        let unmapped = Ref::<Any>(std::ptr::without_provenance_mut(base), std::marker::PhantomData);
        unmapped.mark_task_shared();
        unregister_immutable_range(base, 4096);
    }

    #[test]
    fn cell_size_is_what_the_allocator_took() {
        fn check(kind: &str, make: impl FnOnce() -> Obj) {
            let before = small_object_memory().1;
            let o = make();
            let took = small_object_memory().1 - before;
            assert_eq!(o.borrow().cell_size(), took, "{kind}");
        }
        check("constructor", || Obj::ctor_of(1, [Obj::scalar(1), Obj::scalar(2)].into_iter(), 5));
        check("array", || Obj::array([Obj::scalar(1), Obj::scalar(2), Obj::scalar(3)].into_iter()));
        check("string", || Obj::string("cell size"));
        check("closure", || Obj::closure(0, 3));
        check("scalar array", || Obj::<crate::containers::ByteArray>::empty_with_capacity(10).erase());
        check("ref", || Obj::new_cell(Obj::scalar(0)));
        check("thunk", || Obj::new_thunk_in(Obj::scalar(0), 0));
        check("big number", || Obj::big_int(BigInt::from(1u128 << 100)));
    }

    #[test]
    fn unshared_releases_the_consumed_reference_and_owns_the_copied_fields() {
        let child = Obj::ctor(0, [], 0);
        let parent = Obj::ctor(0, [child.clone()], 0);
        let original = parent.clone();
        let original_addr = original.borrow().addr();
        let copy = parent.unshared();
        assert_eq!(original.borrow().ref_count(), 1);
        assert_eq!(child.borrow().ref_count(), 3);
        assert_ne!(copy.borrow().addr(), original_addr);
        assert!(copy.is_exclusive());
        drop(copy);
        assert_eq!(child.borrow().ref_count(), 2);
        drop(original);
        assert_eq!(child.borrow().ref_count(), 1);
    }

    #[test]
    fn borrowed_constructor_copy_keeps_the_source_count_and_owns_its_fields() {
        let child = Obj::ctor(0, [], 0);
        let parent = Obj::ctor(0, [child.clone()], 0);
        let original_addr = parent.borrow().addr();
        let copy = parent.borrow().copy_ctor();
        assert_eq!(parent.borrow().ref_count(), 1);
        assert_eq!(child.borrow().ref_count(), 3);
        assert_ne!(copy.borrow().addr(), original_addr);
        assert!(copy.is_exclusive());
        drop(copy);
        assert_eq!(child.borrow().ref_count(), 2);
        drop(parent);
        assert_eq!(child.borrow().ref_count(), 1);
    }

    /// # Safety
    /// `cell` must be an exclusively owned small-allocator cell of `bytes` bytes carved from `f`'s chunk size.
    unsafe fn recycle(f: &mut Free, cell: O, bytes: usize) {
        // SAFETY: caller guarantees `cell` is an exclusive 8-byte aligned cell of `bytes` bytes.
        unsafe {
            *(cell as *mut *mut u8) = f.heads[bytes / 8];
            f.heads[bytes / 8] = cell as *mut u8;
        }
    }

    #[cfg(not(feature = "rc-check"))]
    #[test]
    fn a_constructor_releases_fields_and_recycles_its_cell() {
        let shared = Obj::ctor(0, [], 8);
        let leaf = Obj::ctor(1, [], 0);
        // A constructor whose fields outlive it: the shared one loses a reference, the scalar is untouched.
        let direct = Obj::ctor(0, [shared.clone(), Obj::scalar(3)], 0);
        drop(direct);
        assert_eq!(shared.borrow().ref_count(), 1);
        // One whose fields die with it: all three cells go back to their free lists.
        let (shared_cell, leaf_cell) = (shared.borrow().addr(), leaf.borrow().addr());
        let parent = Obj::ctor(0, [shared, leaf], 0);
        let parent_cell = parent.borrow().addr();
        drop(parent);
        // SAFETY: inspecting this thread's small-object free-list heads immediately after dropping `parent`.
        unsafe {
            let heads = small_lists().0;
            assert_eq!(*heads.add(2) as usize, shared_cell);
            assert_eq!(*heads.add(1) as usize, leaf_cell);
            assert_eq!(*heads.add(3) as usize, parent_cell);
        }
    }

    #[test]
    fn aliased_fields_release_each_reference_to_the_child() {
        for n in [2, 7] {
            for keep_child in [false, true] {
                for parent_tag in [0, CLOSURE, ARRAY] {
                    let witness = Obj::ctor(0, [], 0);
                    let child = Obj::closure_of(0, 2, vec![witness.clone()]);
                    let parent = match parent_tag {
                        CLOSURE => Obj::closure_of(0, n + 1, (0..n).map(|_| child.clone()).collect()),
                        ARRAY => Obj::array((0..n).map(|_| child.clone())),
                        _ => Obj::ctor_of(0, (0..n).map(|_| child.clone()), 0),
                    };
                    let kept = if keep_child { Some(child) } else { drop(child); None };
                    drop(parent);
                    if let Some(child) = kept {
                        assert_eq!(child.borrow().ref_count(), 1);
                        assert_eq!(witness.borrow().ref_count(), 2);
                        drop(child);
                    }
                    assert_eq!(witness.borrow().ref_count(), 1);
                    drop(witness);
                }
            }
        }
    }

    #[cfg(not(feature = "rc-check"))]
    #[test]
    fn external_finalizers_release_owned_roots_while_other_children_are_pending() {
        struct Payload(Obj, std::rc::Rc<std::cell::Cell<usize>>);
        impl Drop for Payload {
            fn drop(&mut self) {
                self.1.set(self.1.get() + 1);
            }
        }
        impl crate::containers::ExternalKind for Payload {
            const KIND: usize = 241;
        }
        let count = std::rc::Rc::new(std::cell::Cell::new(0));
        let mut root = Obj::scalar(0);
        for _ in 0..32 {
            let left = Obj::<crate::containers::External<Payload>>::new(Payload(Obj::scalar(0), count.clone())).erase();
            let right = Obj::<crate::containers::External<Payload>>::new(Payload(root, count.clone())).erase();
            root = Obj::ctor(0, [left, right], 0);
        }
        drop(root);
        assert_eq!(count.get(), 64);
    }

    #[cfg(not(feature = "rc-check"))]
    #[test]
    fn cached_names_preserve_layout_uncounted_while_scratch_chunks_are_reclaimed() {
        std::thread::spawn(|| {
            use crate::name::{anonymous, cached_name_num, cached_name_str, eq, hash, mk_num, mk_str};
            assert_eq!(small_object_reserved(), 0);
            let mut saved = Vec::new();
            for i in 0..8192 {
                let text = match i % 3 {
                    0 => format!("cached_{i}"),
                    1 => format!("α_日本語_{i}"),
                    _ => "long".repeat(160),
                };
                let start = heartbeats();
                let cached = cached_name_str(anonymous(), &text);
                // The runtime's own cache is not counted.
                assert_eq!(heartbeats() - start, 0);
                let ordinary = mk_str(Obj::<crate::views::Name>::anonymous_impl(), &text);
                assert!(eq(cached, ordinary.borrow()));
                assert_eq!(hash(cached), hash(ordinary.borrow()));
                assert_eq!(cached.ref_count(), 0);
                let field = cached.erase().field(1);
                assert_eq!(field.ref_count(), 0);
                assert_eq!(field.str().as_bytes(), text.as_bytes());
                assert_eq!(field.tag(), STRING);
                drop(ordinary);
                let start = heartbeats();
                let cached_num = cached_name_num(cached, i);
                assert_eq!(heartbeats() - start, 0);
                let ordinary_num = mk_num(cached.to_owned(), i as u64);
                assert!(eq(cached_num, ordinary_num.borrow()));
                drop(ordinary_num);
                saved.push(cached_num);
            }
            let released = with_free(release_empty_chunks);
            assert!(released > 0);
            assert_eq!(with_free(|f| f.reserved), 0);
            let (reserved, live) = small_object_memory();
            assert!(reserved >= live && live > 8192 * 32);
            for (i, cached) in saved.into_iter().enumerate() {
                assert_eq!(cached.ref_count(), 0);
                assert_eq!(cached.erase().field(1).unbox(), i);
                assert_eq!(cached.erase().field(0).ref_count(), 0);
            }
        }).join().unwrap();
    }

    #[test]
    fn empty_chunks_release_without_moving_live_objects_or_leaving_free_list_links() {
        for chunk_size in [1 << 12, CHUNK] {
            let mut f = Free { chunk_size, ..Free::new() };
            // SAFETY: exercises internal `Free` chunk carving/recycling/reclamation on an isolated test allocator.
            unsafe {
                let live = carve(&mut f, 24);
                *(live as *mut u64) = 0x12345678;
                let base = live as usize & !(chunk_size - 1);
                for _ in 0..(3 * chunk_size / 40 + 30) {
                    let cell = carve(&mut f, 40);
                    recycle(&mut f, cell, 40);
                }
                assert!(f.chunks.len() >= 3);
                let reserved = f.reserved;
                assert_eq!(release_empty_chunks(&mut f), reserved - chunk_size);
                assert_eq!(f.reserved, chunk_size);
                assert_eq!(*(live as *const u64), 0x12345678);
                assert!(f.next.is_null() && f.end.is_null());
                let mut cell = f.heads[5];
                while !cell.is_null() {
                    assert_eq!(cell as usize & !(chunk_size - 1), base);
                    cell = *(cell as *const *mut u8);
                }
                let next = carve(&mut f, 64);
                recycle(&mut f, next, 64);
                recycle(&mut f, live, 24);
                assert_eq!(release_empty_chunks(&mut f), 2 * chunk_size);
                assert_eq!((f.reserved, f.tails), (0, 0));
                assert!(f.chunks.is_empty() && f.heads.iter().all(|h| h.is_null()));
            }
        }
    }

    #[cfg(feature = "heap-check")]
    #[test]
    fn freed_cells_keep_their_marks_through_reuse_and_chunk_release() {
        let make = |i: usize| Obj::ctor_of(0, (0..i % 6).map(Obj::scalar), 8 * (i % 3));
        let mut kept = Vec::new();
        for round in 0..3 {
            for i in 0..20_000 {
                let o = make(i);
                if i % 7 == 0 { kept.push(o); }
            }
            if round == 1 { with_free(release_empty_chunks); }
        }
        drop(kept);
        with_free(release_empty_chunks);
        for i in 0..20_000 { drop(make(i)); }
    }

    #[test]
    fn a_live_current_chunk_preserves_its_unused_tail_and_free_cells() {
        for chunk_size in [1 << 12, CHUNK] {
            let mut f = Free { chunk_size, ..Free::new() };
            // SAFETY: exercises internal `Free` chunk carving/recycling/reclamation on an isolated test allocator.
            unsafe {
                let live = carve(&mut f, 24);
                let cell = carve(&mut f, 16);
                recycle(&mut f, cell, 16);
                let next = f.next;
                assert_eq!(release_empty_chunks(&mut f), 0);
                assert_eq!(f.next, next);
                assert_eq!(f.heads[2], cell as *mut u8);
                recycle(&mut f, live, 24);
                assert_eq!(release_empty_chunks(&mut f), chunk_size);
                assert_eq!((f.reserved, f.tails), (0, 0));
            }
        }
    }

    #[test]
    fn foreign_free_cells_prevent_their_owner_chunk_from_being_reclaimed() {
        for chunk_size in [1 << 12, CHUNK] {
            let (mut owner, mut receiver) = (Free { chunk_size, ..Free::new() }, Free { chunk_size, ..Free::new() });
            // SAFETY: exercises cross-allocator free cells on two isolated test `Free` instances.
            unsafe {
                let foreign = carve(&mut owner, 24);
                let local = carve(&mut owner, 24);
                recycle(&mut owner, local, 24);
                recycle(&mut receiver, foreign, 24);
                let other = carve(&mut receiver, 24);
                recycle(&mut receiver, other, 24);
                assert_eq!(release_empty_chunks(&mut owner), 0);
                assert_eq!(release_empty_chunks(&mut receiver), chunk_size);
                assert_eq!(receiver.heads[3], foreign as *mut u8);
                receiver.heads[3] = *(foreign as *const *mut u8);
                recycle(&mut owner, foreign, 24);
                assert_eq!(release_empty_chunks(&mut owner), chunk_size);
                assert!(owner.heads.iter().chain(receiver.heads.iter()).all(|h| h.is_null()));
            }
        }
    }

    #[test]
    fn mixed_size_reuse_and_reclamation_preserve_live_cells() {
        for chunk_size in [1 << 12, CHUNK] {
            let mut f = Free { chunk_size, ..Free::new() };
            let mut live = Vec::new();
            let mut random = 37u64;
            // SAFETY: exercises randomized carving/recycling/reclamation on an isolated test `Free` instance.
            unsafe {
                for step in 0..40_000u64 {
                    random ^= random << 13;
                    random ^= random >> 7;
                    random ^= random << 17;
                    if !live.is_empty() && random & 3 == 0 {
                        let (cell, bytes, stamp) = live.swap_remove(random as usize % live.len());
                        assert_eq!(*(cell as *const u64), stamp);
                        recycle(&mut f, cell, bytes);
                    } else {
                        let bytes = (random as usize % (SMALL / 8) + 1) * 8;
                        let head = &mut f.heads[bytes / 8];
                        let cell = if head.is_null() { carve(&mut f, bytes) }
                            else {
                                let cell = *head;
                                *head = *(cell as *const *mut u8);
                                cell.cast::<Header>()
                            };
                        *(cell as *mut u64) = step;
                        live.push((cell, bytes, step));
                    }
                    if step % 257 == 0 { release_empty_chunks(&mut f); }
                }
                for (cell, bytes, stamp) in live {
                    assert_eq!(*(cell as *const u64), stamp);
                    recycle(&mut f, cell, bytes);
                }
                let reserved = f.reserved;
                assert_eq!(release_empty_chunks(&mut f), reserved);
                assert_eq!((f.reserved, f.tails), (0, 0));
                assert!(f.chunks.is_empty() && f.heads.iter().all(|h| h.is_null()));
            }
        }
    }

    #[test]
    fn marking_shares_a_graph_and_stops_at_persistent_and_shared_objects() {
        let persistent = Obj::ctor(0, [], 8);
        persistent.mark_persistent();
        // An object already shared, over a child left unshared so that a traversal past it would show.
        let below = Obj::ctor(0, [], 8);
        let shared = Obj::ctor(0, [below], 0);
        shared.borrow().header().unwrap().rc.store(-1, Ordering::Relaxed);
        let plain = Obj::ctor(0, [], 8);
        let root = Obj::ctor(0, [persistent, shared, plain.clone()], 0);
        root.mark_mt();
        let r = root.borrow();
        let (p, s, pl) = (r.field(0), r.field(1), r.field(2));
        assert_eq!((r.ref_count(), pl.ref_count(), p.ref_count(), s.ref_count(), s.field(0).ref_count()), (-1, -2, 0, -1, 1));
        assert!(r.is_mt() && r.is_shared() && !root.is_exclusive());
        let extra = root.clone();
        assert_eq!(root.borrow().ref_count(), -2);
        drop(extra);
        assert_eq!(root.borrow().ref_count(), -1);
        drop(plain);
        assert_eq!(root.borrow().field(2).ref_count(), -1);
        // The last release frees the graph; `below` goes with `shared`.
        drop(root);
    }

    #[test]
    fn marking_a_promise_keeps_its_pending_task_shared() {
        let task = Obj::pending_task(Obj::scalar(0), 1);
        let promise = Obj::new_cell_in(PROMISE, task, Obj::scalar(0), 0);
        let result_task = promise.borrow().promise_task_ref().to_owned();
        result_task.mark_mt();
        assert!(result_task.borrow().task_has_foreign_observer());
        assert!(!result_task.borrow().task_has_shared_resolver());
        promise.mark_mt();
        assert!(result_task.borrow().task_has_shared_resolver());
        assert_eq!((promise.borrow().ref_count(), promise.borrow().promise_task_ref().ref_count()), (-1, -2));
        drop(result_task);
        drop(promise);
    }

    #[test]
    fn pending_task_stays_single_threaded_until_published() {
        let action = Obj::ctor(0, [Obj::string("payload")], 0);
        let task = Obj::pending_task(action.clone(), 1);
        assert_eq!((task.borrow().ref_count(), action.borrow().ref_count()), (1, 2));
        assert!(!task.borrow().task_has_foreign_observer());
        task.mark_mt();
        assert_eq!((task.borrow().ref_count(), action.borrow().ref_count()), (-1, -2));
        assert!(task.borrow().task_has_foreign_observer());
        drop(task);
        drop(action);

        let action2 = Obj::ctor(0, [Obj::string("persistent")], 0);
        let task2 = Obj::pending_task(action2.clone(), 1);
        task2.mark_persistent();
        assert_eq!((task2.borrow().ref_count(), action2.borrow().ref_count()), (0, 0));
        assert!(task2.borrow().task_has_foreign_observer());
    }

    #[test]
    fn reference_payloads_are_retained_through_parallel_updates() {
        use std::sync::Barrier;
        for persistent in [false, true] {
            let reference = Obj::new_cell(Obj::string("first"));
            if persistent { reference.mark_persistent(); } else { reference.mark_mt(); }
            // SAFETY: `reference` holds only string payloads and is shared/persistent before transfer.
            let reader_ref = unsafe { PublishedObj::new(reference.clone()) };
            let start = Barrier::new(2);
            std::thread::scope(|threads| {
                let start_ref = &start;
                threads.spawn(move || {
                    let reader = reader_ref.into_obj();
                    start_ref.wait();
                    for _ in 0..200 {
                        let value = reader.borrow().read_ref_cell(false);
                        assert!(matches!(value.borrow().str(), "first" | "second" | "third"));
                    }
                });
                start.wait();
                for _ in 0..200 {
                    let previous = reference.borrow().read_ref_cell(true);
                    assert!(matches!(previous.borrow().str(), "first" | "third"));
                    reference.borrow().put_shared_ref(Obj::string("second"));
                    let previous = reference.borrow().swap_shared_ref(Obj::string("third"));
                    assert_eq!(previous.borrow().str(), "second");
                }
            });
            if persistent {
                // This fixture owns the cell, and its other reader has left.
                reference.borrow().header().unwrap().rc.store(1, Ordering::Relaxed);
            }
            drop(reference);
        }
    }

    #[test]
    fn a_foreign_free_cell_is_not_subtracted_from_the_receivers_reservation() {
        let value = PublishedObj::pure(Obj::string("freed on another thread")).unwrap();
        std::thread::spawn(move || {
            drop(value);
            assert_eq!(small_object_memory(), (0, 0));
        }).join().unwrap();
    }

    #[test]
    fn marking_a_shared_object_persistent_keeps_its_atomic_count() {
        let shared = Obj::ctor(0, [], 8);
        shared.mark_mt();
        shared.mark_persistent();
        assert_eq!(shared.borrow().ref_count(), -2);
        std::mem::forget(shared);
    }

    #[test]
    fn an_external_entry_carries_only_the_fields_it_owns() {
        let carried = |o: Ref<'_>| {
            let ext = o.external_fields_header().expect("EXTERNAL_FIELDS");
            [ext.tag.load(Ordering::Relaxed), ext.fields[0].load(Ordering::Relaxed) as usize, ext.fields[1].load(Ordering::Relaxed) as usize]
        };
        let child = Obj::ctor(0, [], 8);
        let mut entry = ExternalEntry::new(7, 1, 2);
        entry.set_field(1, child.clone());
        let held = entry.object().to_owned();
        assert_eq!(carried(held.borrow()), [3, 0, child.borrow().addr()]);
        assert!(entry.field_of(held.borrow(), 1).is_some_and(|field| field.same(child.borrow())));
        // A moved object carries its new entry's fields, none yet; the new entry keeps the old one's.
        let mut moved = entry.move_to(8, 2);
        assert_eq!(held.borrow().external_word(), Some((8, 2)));
        assert_eq!(carried(held.borrow()), [3, 0, 0]);
        assert!(moved.field_of(held.borrow(), 1).is_none());
        moved.set_field(0, child.clone());
        assert_eq!(carried(held.borrow()), [3, child.borrow().addr(), 0]);
        assert_eq!(child.borrow().ref_count(), 3);
        // A retired entry keeps its fields while others hold the object, and releases them once it holds it alone.
        moved.retire(99);
        assert_eq!(held.borrow().external_word().map(|(kind, _)| kind), Some(99));
        assert_eq!(carried(held.borrow()), [0, 0, 0]);
        assert_eq!(child.borrow().ref_count(), 3);
        assert!(!moved.is_unused());
        drop(held);
        assert!(moved.is_unused());
        drop(moved);
        assert_eq!(child.borrow().ref_count(), 1);
        // An entry dropped while others hold its object leaves its fields, which borrows may still read.
        let mut kept = ExternalEntry::new(7, 0, 0);
        kept.set_field(0, child.clone());
        let object = kept.object().to_owned();
        drop(kept);
        assert_eq!(child.borrow().ref_count(), 2);
        assert_eq!(carried(object.borrow()), [1, 0, 0]);
    }

    #[test]
    fn a_shared_external_carries_no_fields() {
        let child = Obj::ctor(0, [], 8);
        let o = Obj::external_fields(7, 0, 2);
        let carried = |o: Ref<'_>| {
            let ext = o.external_fields_header().expect("EXTERNAL_FIELDS");
            [ext.tag.load(Ordering::Relaxed), ext.fields[1].load(Ordering::Relaxed) as usize]
        };
        o.borrow().set_external_field_raw(1, child.0);
        assert_eq!(carried(o.borrow()), [3, child.0 as usize]);
        o.mark_mt();
        assert_eq!(carried(o.borrow()), [0, 0]);
        o.borrow().set_external_field_raw(1, child.0);
        assert_eq!(carried(o.borrow()), [0, 0]);
    }

    #[test]
    fn a_sole_reference_is_one_reference_shared_or_not() {
        let o = Obj::ctor(0, [], 8);
        assert!(o.borrow().is_sole_reference());
        let extra = o.clone();
        assert!(!o.borrow().is_sole_reference());
        o.mark_mt();
        assert!(!o.borrow().is_sole_reference());
        drop(extra);
        assert!(o.borrow().is_sole_reference());
        drop(o);
    }

    static FINALIZED: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);

    #[test]
    fn shared_counts_change_atomically_and_any_thread_frees_on_the_last_release() {
        const THREADS: usize = 8;
        const ROUNDS: usize = 100_000;
        struct Counter;
        impl Drop for Counter {
            fn drop(&mut self) {
                FINALIZED.fetch_add(1, std::sync::atomic::Ordering::SeqCst);
            }
        }
        impl crate::containers::ExternalKind for Counter {
            const KIND: usize = 242;
        }
        let payload = Obj::<crate::containers::External<Counter>>::new(Counter).erase();
        let root = Obj::ctor(0, [payload], 0);
        root.mark_mt();
        let workers: Vec<_> = (0..THREADS).map(|_| {
            // SAFETY: `root` holds only `Counter` (no thread-local state) and is marked shared.
            let o = unsafe { PublishedObj::new(root.clone()) };
            std::thread::spawn(move || {
                let o = o.into_obj();
                let copy = o.borrow().copy_ctor();
                assert!(copy.borrow().field(0).same(o.borrow().field(0)));
                drop(copy);
                for _ in 0..ROUNDS {
                    let a = o.clone();
                    let b = o.clone();
                    drop(a);
                    drop(b);
                }
                drop(o);
            })
        }).collect();
        for w in workers { w.join().unwrap(); }
        assert_eq!(root.borrow().ref_count(), -1);
        assert_eq!(FINALIZED.load(std::sync::atomic::Ordering::SeqCst), 0);
        // SAFETY: `root` holds only `Counter` (no thread-local state) and is marked shared.
        let last = unsafe { PublishedObj::new(root) };
        std::thread::spawn(move || drop(last)).join().unwrap();
        assert_eq!(FINALIZED.load(std::sync::atomic::Ordering::SeqCst), 1);
    }

    /// An erased value read or written as what it is not stops with a message naming the access, instead of reading
    /// or writing outside the object.
    #[test]
    fn erased_access_checks_kind_and_bounds() {
        let panics = |f: &dyn Fn()| std::panic::catch_unwind(std::panic::AssertUnwindSafe(f)).is_err();
        let pair = Obj::ctor(1, [Obj::scalar(7), Obj::string("x")], 8);
        let r = pair.borrow();
        assert_eq!(r.object_kind(), ObjKind::Ctor(1));
        assert_eq!(r.field(0).unbox(), 7);
        assert_eq!(r.field(1).str(), "x");
        assert_eq!(r.scalar_field::<u64>(2, 0), 0);
        assert!(panics(&|| { r.field(2); }));
        assert!(panics(&|| { r.field(0).field(0); }));
        assert!(panics(&|| { r.field(0).tag(); }));
        assert!(panics(&|| { r.field(1).field(0); }));
        assert!(panics(&|| { r.str(); }));
        assert!(panics(&|| { r.array_get(0); }));
        assert!(panics(&|| { r.scalar_field::<u64>(2, 1); }));
        assert!(panics(&|| { r.scalar_field::<u64>(1, 0); }));
        let array = Obj::array([Obj::scalar(1)].into_iter());
        assert_eq!(array.borrow().object_kind(), ObjKind::Array);
        assert_eq!(array.borrow().array_get(0).unbox(), 1);
        assert!(panics(&|| { array.borrow().array_get(1); }));
        assert!(panics(&|| { array.borrow().field(0); }));
    }

    /// Writes check exclusivity and bounds, and a replaced field holds a value of its type throughout.
    #[test]
    fn writes_check_exclusivity_and_leave_no_hole() {
        let panics = |f: &mut dyn FnMut()| std::panic::catch_unwind(std::panic::AssertUnwindSafe(f)).is_err();
        let mut pair = Obj::ctor(0, [Obj::string("a"), Obj::scalar(2)], 0);
        let old = pair.replace(0, Obj::string("b"));
        assert_eq!(old.borrow().str(), "a");
        assert_eq!(pair.borrow().field(0).str(), "b");
        pair.update_field(1, |v| Obj::scalar(v.borrow().unbox() + 1));
        assert_eq!(pair.borrow().field(1).unbox(), 3);
        assert!(panics(&mut || { pair.set(2, Obj::scalar(0)); }));
        assert!(panics(&mut || { pair.set_scalar_field::<u8>(2, 0, 1); }));
        let shared = pair.clone();
        assert!(panics(&mut || { pair.set(0, Obj::scalar(0)); }));
        drop(shared);
        let mut array = Obj::array([Obj::scalar(1), Obj::scalar(2)].into_iter());
        assert_eq!(array.array_replace(1, Obj::scalar(5)).borrow().unbox(), 2);
        assert_eq!(array.borrow().array_get(1).unbox(), 5);
        assert!(panics(&mut || { array.array_set(2, Obj::scalar(0)); }));
    }

    #[test]
    fn mark_persistent_and_mt_skip_registered_immutable_ranges_without_deref() {
        let base = 0x5f5f_0000_0000usize;
        register_immutable_range(base, 4096);
        let unmapped: O = std::ptr::without_provenance_mut(base + 0x100);
        // Must short-circuit via range table without dereferencing `unmapped`.
        mark_persistent(unmapped);
        mark_mt(unmapped);
        let entry = Persistent::of(Ref(unmapped, std::marker::PhantomData)).expect("registered image");
        let wrapper = Obj::ctor(0, [entry.to_obj()], 0).persist();
        assert_eq!(wrapper.field(0).addr(), base + 0x100);
        // Direct persistent constructor and array avoid dereferencing `unmapped` too.
        let direct = Persistent::ctor_with_scalars(2, [Persistent::scalar(9), entry], &[1u8, 0xab]);
        assert!(direct.get().is_persistent());
        assert_eq!(direct.get().obj_tag(), 2);
        assert_eq!(direct.get().field(0).unbox(), 9);
        assert_eq!(direct.get().field(1).addr(), base + 0x100);
        assert_eq!(direct.get().scalar_field::<u8>(2, 0), 1);
        assert_eq!(direct.get().scalar_field::<u8>(2, 1), 0xab);
        let empty = Persistent::array(std::iter::empty());
        assert!(empty.get().same(empty_array()));
        let arr = Persistent::array([direct, entry].into_iter());
        assert!(arr.get().is_persistent());
        assert_eq!(arr.get().array_size(), 2);
        assert!(arr.get().array_get(0).same(direct.get()));
        assert_eq!(arr.get().array_get(1).addr(), base + 0x100);
        // Dual-slot SpanLookup handles alternating heap and immutable addresses without deref.
        // Force a TLS cache miss so `span` acquires the `IMMUTABLE_RANGES` read guard and must be
        // dropped before `unregister_immutable_range` takes the write lock.
        IMMUTABLE_SPAN_CACHE.with(|cache| cache.epoch.set(0));
        {
            let mut span = SpanLookup::new();
            let heap_addr = direct.get().addr();
            for _ in 0..4 {
                assert!(!span.is_immutable(heap_addr));
                assert!(span.is_immutable(base + 0x100));
            }
            assert!(span.guard.is_some());
        }
        unregister_immutable_range(base, 4096);
        assert!(!is_in_immutable_range(base + 0x100));
    }
}

impl<'a> Ref<'a> {
    /// Whether the value is a scalar array of `elem`-byte elements.
    #[inline(always)]
    pub fn is_scalar_array_of(self, elem: usize) -> bool {
        self.header().is_some_and(|h| h.tag == SCALAR_ARRAY && (h.other & !LINEAR_MARK) as usize == elem)
    }
}

impl<'a> Ref<'a> {
    /// The value as an array of erased elements, when it is an array.
    #[inline(always)]
    pub fn as_array(self) -> Option<Ref<'a, crate::view::Array<Any>>> {
        (self.object_kind() == ObjKind::Array).then_some(Ref(self.0, std::marker::PhantomData))
    }

    /// The value as an `ST.Ref σ Any`, when it is a mutable cell.
    #[inline(always)]
    pub fn as_any_ref(self) -> Option<Ref<'a, crate::view::StRef<Any>>> {
        (self.object_kind() == ObjKind::Ref).then_some(Ref(self.0, std::marker::PhantomData))
    }

    /// The value as an `ST.Ref σ T`, checking that it is a cell whose current value has shape `T`.
    pub fn as_st_ref<T: crate::verified::Shape>(self) -> Result<Ref<'a, crate::view::StRef<T>>, String> {
        let cell = self.as_any_ref().ok_or_else(|| format!("an ST.Ref: {:?}", self.object_kind()))?;
        cell.get_owned().borrow().downcast::<T>()?;
        Ok(Ref(self.0, std::marker::PhantomData))
    }
}

impl Obj<crate::view::Array<Any>> {
    /// The array as one of `T`s, each element checked to be one in its outermost object ([`Ref::downcast`]): the whole
    /// check when `T`'s shape queues nothing (its contents are scalars: `ByteArray`, `Float`).
    pub fn downcast_elements<T: crate::verified::Shape>(self) -> Result<Obj<crate::view::Array<T>>, String> {
        for e in self.borrow().iter() {
            e.downcast::<T>()?;
        }
        let o = std::mem::ManuallyDrop::new(self);
        Ok(Obj(o.0, std::marker::PhantomData))
    }
}

impl<'a> Ref<'a> {
    /// The value of a big number object (a `Nat` or `Int` too large for a scalar), `None` for another value.
    pub fn big_number(self) -> Option<BigInt> {
        match self.mpz_parts()? {
            MpzRef::Ours(v) => Some(v.clone()),
            MpzRef::Gmp { size, limbs } => {
                let mut digits = Vec::with_capacity(limbs.len() * 2);
                for &l in limbs {
                    digits.push(l as u32);
                    digits.push((l >> 32) as u32);
                }
                let mag = num_bigint::BigUint::from_slice(&digits);
                Some(BigInt::from_biguint(if size < 0 { num_bigint::Sign::Minus } else { num_bigint::Sign::Plus }, mag))
            }
        }
    }

    /// Conservative structural equality of two Lean values up to a bounded recursion depth.
    /// Returns `false` (fail-closed) on mutable cells (`Ref`, `Promise`), unevaluated `Thunk`s,
    /// incomplete `Task`s, non-identical `External` objects, or graphs deeper than the depth bound.
    pub fn structurally_equal(self, other: Ref<'_>) -> bool {
        fn go(a: Ref<'_>, b: Ref<'_>, depth: usize) -> bool {
            if a.same(b) {
                return true;
            }
            if depth == 0 || a.is_scalar() || b.is_scalar() {
                return false;
            }
            let (Some(ha), Some(hb)) = (a.header(), b.header()) else {
                return false;
            };
            if ha.tag != hb.tag {
                return false;
            }
            let next = depth - 1;
            if ha.tag <= MAX_CTOR_TAG {
                let (Some((_, oa, sa)), Some((_, ob, sb))) = (a.ctor_parts(), b.ctor_parts()) else {
                    return false;
                };
                return oa.len() == ob.len()
                    && sa == sb
                    && oa.iter().zip(ob.iter()).all(|(&x, &y)| go(x, y, next));
            }
            match ha.tag {
                ARRAY => {
                    let (Some((_, ea)), Some((_, eb))) = (a.array_parts(), b.array_parts()) else {
                        return false;
                    };
                    ea.len() == eb.len() && ea.iter().zip(eb.iter()).all(|(&x, &y)| go(x, y, next))
                }
                SCALAR_ARRAY => {
                    let (Some((_, ela, ba)), Some((_, elb, bb))) = (a.sarray_parts(), b.sarray_parts()) else {
                        return false;
                    };
                    ela == elb && ba == bb
                }
                STRING => {
                    let (Some((_, sa)), Some((_, sb))) = (a.string_parts(), b.string_parts()) else {
                        return false;
                    };
                    sa == sb
                }
                MPZ => a.big_number().is_some_and(|va| b.big_number().is_some_and(|vb| va == vb)),
                CLOSURE => {
                    let (Some((ca, aa)), Some((cb, ab))) = (a.closure_parts(), b.closure_parts()) else {
                        return false;
                    };
                    ca.fun == cb.fun
                        && ca.arity == cb.arity
                        && aa.len() == ab.len()
                        && aa.iter().zip(ab.iter()).all(|(&x, &y)| go(x, y, next))
                }
                THUNK => match (a.thunk_value_ref(), b.thunk_value_ref()) {
                    (Some(va), Some(vb)) => go(va, vb, next),
                    _ => false,
                },
                TASK => match (a.task_result(), b.task_result()) {
                    (Some(va), Some(vb)) => go(va, vb, next),
                    _ => false,
                },
                _ => false,
            }
        }
        go(self, other, 256)
    }

    /// Feed the value's structure to `h`, the same in any process for equal plain data: constructors, scalars, strings,
    /// numbers, arrays, and the values of evaluated thunks and completed tasks. Returns `false` (the digest is not the
    /// value's) on closures, whose code is numbered per process, mutable cells, external objects, unevaluated thunks,
    /// incomplete tasks, or graphs deeper than the depth bound or larger than the node bound.
    pub fn plain_digest(self, h: &mut blake3::Hasher) -> bool {
        fn go(a: Ref<'_>, h: &mut blake3::Hasher, depth: usize, budget: &mut usize) -> bool {
            if *budget == 0 || depth == 0 {
                return false;
            }
            *budget -= 1;
            if a.is_scalar() {
                h.update(&[0]);
                h.update(&(a.unbox() as u64).to_le_bytes());
                return true;
            }
            let Some(ha) = a.header() else { return false };
            h.update(&[1, ha.tag]);
            let next = depth - 1;
            if ha.tag <= MAX_CTOR_TAG {
                let Some((_, objs, scalars)) = a.ctor_parts() else { return false };
                h.update(&(objs.len() as u64).to_le_bytes());
                h.update(&(scalars.len() as u64).to_le_bytes());
                h.update(scalars);
                return objs.iter().all(|&x| go(x, h, next, budget));
            }
            match ha.tag {
                ARRAY => {
                    let Some((_, elems)) = a.array_parts() else { return false };
                    h.update(&(elems.len() as u64).to_le_bytes());
                    elems.iter().all(|&x| go(x, h, next, budget))
                }
                SCALAR_ARRAY => {
                    let Some((_, elem, bytes)) = a.sarray_parts() else { return false };
                    h.update(&(elem as u64).to_le_bytes());
                    h.update(&(bytes.len() as u64).to_le_bytes());
                    h.update(bytes);
                    true
                }
                STRING => {
                    let Some((_, text)) = a.string_parts() else { return false };
                    h.update(&(text.len() as u64).to_le_bytes());
                    h.update(text.as_bytes());
                    true
                }
                MPZ => {
                    let Some(v) = a.big_number() else { return false };
                    let bytes = v.to_signed_bytes_le();
                    h.update(&(bytes.len() as u64).to_le_bytes());
                    h.update(&bytes);
                    true
                }
                THUNK => a.thunk_value_ref().is_some_and(|v| go(v, h, next, budget)),
                TASK => a.task_result().is_some_and(|v| go(v, h, next, budget)),
                _ => false,
            }
        }
        let mut budget = 1 << 20;
        go(self, h, 256, &mut budget)
    }
    /// Read the whole value of a nonnegative, one-word big number without allocating.
    #[cold]
    pub(crate) fn mpz_to_u64(self) -> Option<u64> {
        match self.mpz_parts().expect("a big number") {
            MpzRef::Ours(v) => v.to_u64(),
            MpzRef::Gmp { size: 0, .. } => Some(0),
            MpzRef::Gmp { size: 1, limbs } => Some(limbs[0]),
            MpzRef::Gmp { .. } => None,
        }
    }
    /// The low 64 bits of a nonnegative big number's value.
    #[cold]
    pub(crate) fn mpz_low_u64(self) -> u64 {
        match self.mpz_parts().expect("a big number") {
            MpzRef::Ours(v) => v.iter_u64_digits().next().unwrap_or(0),
            MpzRef::Gmp { size: 0, .. } => 0,
            MpzRef::Gmp { limbs, .. } => limbs[0],
        }
    }
    /// Whether this container (`ARRAY`, `SCALAR_ARRAY`, or `STRING`) has its linearity mark set.
    #[inline(always)]
    pub(crate) fn linear_mark_set(self) -> bool {
        let Some(h) = self.header() else { panic!("a container"); };
        assert!(matches!(h.tag, ARRAY | SCALAR_ARRAY | STRING), "a container");
        h.other & LINEAR_MARK != 0
    }
    /// A closure's `(fun_id, arity, fixed)` if this value is a closure.
    #[inline(always)]
    pub fn closure_info(self) -> Option<(u32, usize, usize)> {
        self.closure_parts().map(|(ch, _)| (ch.fun as u32, ch.arity as usize, ch.fixed as usize))
    }
}

impl<T> Obj<T> {
    /// Set the linearity mark on an exclusive container (`ARRAY`, `SCALAR_ARRAY`, or `STRING`).
    #[inline(always)]
    pub(crate) fn set_linear_mark_exclusive(&mut self) {
        let h = self.header_mut();
        assert!(matches!(h.tag, ARRAY | SCALAR_ARRAY | STRING), "an exclusive container");
        h.other |= LINEAR_MARK;
    }
}

/// Safe container layout operations for `Array<T>`, `Str`, and `ScalarArray<E>`, keeping all
/// low-level header and payload pointer arithmetic inside `obj.rs`.
impl<'a, T> Ref<'a, crate::view::Array<T>> {
    /// Element `i`, when the array has it, without requiring `T: 'a`.
    #[inline(always)]
    pub(crate) fn array_elem(self, i: usize) -> Option<Ref<'a, T>> {
        self.erase_any().array_parts().expect("an array").1.get(i).map(|&e| Ref(e.0, std::marker::PhantomData))
    }
    /// Borrowed element iterator without requiring `T: 'a`.
    #[inline(always)]
    pub(crate) fn array_elems(self) -> impl DoubleEndedIterator<Item = Ref<'a, T>> + ExactSizeIterator {
        self.erase_any().array_parts().expect("an array").1.iter().map(|&e| Ref(e.0, std::marker::PhantomData))
    }
}

impl<'a, T: 'a> Ref<'a, crate::view::Array<T>> {
    /// The elements, borrowed as long as the array is.
    #[inline(always)]
    pub(crate) fn array_slice(self) -> &'a [Ref<'a, T>] {
        let (_, elems) = self.erase_any().array_parts().expect("an array");
        // SAFETY: `Ref<'a, T>` and `Ref<'a>` are both `#[repr(transparent)]` over `O`, and every element of `Array<T>` is a `T`.
        unsafe { std::slice::from_raw_parts(elems.as_ptr() as *const Ref<'a, T>, elems.len()) }
    }
}

impl<T> Obj<crate::view::Array<T>> {
    /// An empty array with room for `capacity` elements.
    pub(crate) fn array_with_capacity(capacity: usize) -> Self {
        Obj(alloc_array_raw(0, capacity).cast(), std::marker::PhantomData)
    }
    /// `Array.replicate n v`: an array of `n` copies of `v` with a single `inc_n` for the extra `n - 1` references.
    pub(crate) fn array_replicate(n: usize, v: Obj<T>) -> Self {
        if n == 0 {
            return Obj::empty_array();
        }
        let mut a = Self::array_with_capacity(n);
        let raw = v.into_raw_any();
        if n > 1 {
            let mut rem = n - 1;
            while rem > 0 {
                let step = rem.min(i32::MAX as usize) as u32;
                inc_n(raw, step);
                rem -= step as usize;
            }
        }
        let (ah, _, spare) = a.array_parts_mut();
        spare[..n].fill(std::mem::MaybeUninit::new(raw));
        ah.size = n;
        a
    }
    /// The array, exclusive, with room for `extra` more elements. A shared array is copied, reporting nonlinear use.
    #[inline]
    pub(crate) fn array_reserve(mut self, extra: usize) -> Self {
        let r = self.borrow().erase_any();
        let (ah, elems) = r.array_parts().expect("an array");
        let n = ah.size;
        let marked = ah.header.other & LINEAR_MARK != 0;
        if self.is_exclusive() {
            if extra == 0 || ah.capacity >= n + extra {
                return self;
            }
            let mut dst = Self::array_with_capacity((n + extra).max(2 * n + 1));
            {
                let (src_ah, src_init, _) = self.array_parts_mut();
                let (dst_ah, _, dst_spare) = dst.array_parts_mut();
                if marked { dst_ah.header.other |= LINEAR_MARK; }
                dst_spare[..n].write_copy_of_slice(src_init);
                dst_ah.size = n;
                src_ah.size = 0;
            }
            self.erase_any().del();
            dst
        } else {
            if marked {
                report_nonlinear("array marked by `Array.markLinear`");
            }
            let cap = if extra == 0 { n } else { (n + extra).max(2 * n + 1) };
            let mut dst = Self::array_with_capacity(cap);
            {
                let (dst_ah, _, dst_spare) = dst.array_parts_mut();
                if marked { dst_ah.header.other |= LINEAR_MARK; }
                for (slot, &e) in dst_spare[..n].iter_mut().zip(elems) {
                    e.retain_n(1);
                    slot.write(e.0);
                }
                dst_ah.size = n;
            }
            drop(self);
            dst
        }
    }
    /// Exclusive mutable slice of an array's elements.
    #[inline]
    pub(crate) fn array_slice_mut(&mut self) -> &mut [Obj<T>] {
        let a = std::mem::replace(self, Obj::empty_array()).array_reserve(0);
        *self = a;
        let (_, init, _) = self.array_parts_mut();
        // SAFETY: `Obj<T>` is `#[repr(transparent)]` over `O`, and every initialized element of `Array<T>` is an owned `T`.
        unsafe { std::slice::from_raw_parts_mut(init.as_mut_ptr() as *mut Obj<T>, init.len()) }
    }
    /// Replace element `i` with `v` when `i < len`, copying only the other elements if the array is shared
    /// (avoiding a redundant retain+drop on the overwritten element and any temporary `empty_array` swap).
    #[inline]
    pub(crate) fn array_set(mut self, i: usize, v: Obj<T>) -> Self {
        let r = self.borrow().erase_any();
        let (ah, elems) = r.array_parts().expect("an array");
        let n = ah.size;
        if i >= n {
            return self;
        }
        let marked = ah.header.other & LINEAR_MARK != 0;
        if self.is_exclusive() {
            let (_, init, _) = self.array_parts_mut();
            let old = std::mem::replace(&mut init[i], v.into_raw_any());
            drop(Obj::<T>(old, std::marker::PhantomData));
            self
        } else {
            if marked {
                report_nonlinear("array marked by `Array.markLinear`");
            }
            let mut dst = Self::array_with_capacity(n);
            {
                let (dst_ah, _, dst_spare) = dst.array_parts_mut();
                if marked { dst_ah.header.other |= LINEAR_MARK; }
                for (slot, &e) in dst_spare[..i].iter_mut().zip(&elems[..i]) {
                    e.retain_n(1);
                    slot.write(e.0);
                }
                dst_spare[i].write(v.into_raw_any());
                for (slot, &e) in dst_spare[i + 1..n].iter_mut().zip(&elems[i + 1..n]) {
                    e.retain_n(1);
                    slot.write(e.0);
                }
                dst_ah.size = n;
            }
            drop(self);
            dst
        }
    }
    /// Append `v` in place when exclusive.
    pub(crate) fn array_push(self, v: Obj<T>) -> Self {
        let mut a = self.array_reserve(1);
        let (ah, _, spare) = a.array_parts_mut();
        spare[0].write(v.into_raw_any());
        ah.size += 1;
        a
    }
    /// Remove and return the last element, if any.
    pub(crate) fn array_pop_value(self) -> (Self, Option<Obj<T>>) {
        if self.borrow().erase_any().array_size() == 0 {
            return (self, None);
        }
        let mut a = self.array_reserve(0);
        let raw = {
            let (ah, init, _) = a.array_parts_mut();
            let raw = init[ah.size - 1];
            ah.size -= 1;
            raw
        };
        (a, Some(Obj(raw, std::marker::PhantomData)))
    }
    /// Append all elements from borrowed `values`.
    pub(crate) fn array_extend_from(self, values: Ref<'_, crate::view::Array<T>>) -> Self {
        let len = values.array_slice().len();
        if len == 0 {
            return self;
        }
        let aliased = values.0 == self.0;
        let mut a = self.array_reserve(len);
        let (ah, init, spare) = a.array_parts_mut();
        if aliased {
            for (dst, &elem) in spare[..len].iter_mut().zip(init.iter()) {
                inc_n(elem, 1);
                dst.write(elem);
            }
        } else {
            for (dst, &v) in spare[..len].iter_mut().zip(values.array_slice()) {
                dst.write(v.to_owned().into_raw_any());
            }
        }
        ah.size += len;
        a
    }
}

impl Obj<crate::view::Str> {
    /// Ensure a string is exclusive, copying it (and preserving its linearity mark) if shared.
    pub(crate) fn string_unshared(self) -> Self {
        if self.is_exclusive() {
            return self;
        }
        let r = self.borrow().erase();
        let (sh, text) = r.string_parts().expect("a string");
        let marked = sh.header.other & LINEAR_MARK != 0;
        if marked {
            report_nonlinear("string marked by `String.markLinear`");
        }
        let copy = alloc_string_cap(text.as_bytes(), sh.capacity, sh.length);
        drop(self);
        let mut out = Obj(copy, std::marker::PhantomData);
        if marked { out.set_linear_mark_exclusive(); }
        out
    }
    /// Append valid UTF-8 `t` (`n` Unicode scalar values) with room for `reserve` more bytes.
    pub(crate) fn string_append(self, t: &str, n: usize, reserve: usize) -> Self {
        let r = self.borrow().erase();
        let (sh, text) = r.string_parts().expect("a string");
        let required = sh.size + reserve;
        let marked = sh.header.other & LINEAR_MARK != 0;
        let tb = t.as_bytes();
        let (mut target, old) = if self.is_exclusive() && sh.capacity >= required {
            (self, None)
        } else {
            let cap = if self.is_exclusive() { sh.capacity + required } else {
                if marked { report_nonlinear("string marked by `String.markLinear`"); }
                2 * required
            };
            let copy = alloc_string_cap(text.as_bytes(), cap, sh.length);
            let mut out = Obj(copy, std::marker::PhantomData);
            if marked { out.set_linear_mark_exclusive(); }
            (out, Some(self))
        };
        {
            let (sh, buf) = target.string_parts_mut();
            let old_len = sh.size - 1;
            buf[old_len..old_len + tb.len()].write_copy_of_slice(tb);
            buf[old_len + tb.len()].write(0);
            sh.size += tb.len();
            sh.length += n;
        }
        // Keep `old` alive until after copying in case `t` aliases `self`.
        drop(old);
        target
    }
}

impl<'a, E: crate::containers::Elem> Ref<'a, crate::containers::ScalarArray<E>> {
    /// The elements, borrowed as long as the scalar array is.
    #[inline(always)]
    pub(crate) fn sarray_slice(self) -> &'a [E] {
        let (_, elem, bytes) = self.erase().sarray_parts().expect("a scalar array");
        debug_assert_eq!(elem, std::mem::size_of::<E>());
        // SAFETY: payload is 8-byte aligned (`ARRAY_DATA == 24`), `E` is `u8` or `f64`, and `bytes.len() == size * size_of::<E>()`.
        unsafe { std::slice::from_raw_parts(bytes.as_ptr() as *const E, bytes.len() / std::mem::size_of::<E>()) }
    }
}

impl<E: crate::containers::Elem> Obj<crate::containers::ScalarArray<E>> {
    /// Exclusive mutable access to a scalar array's `(header, capacity_slots)`.
    #[inline(always)]
    fn sarray_parts_mut(&mut self) -> (&mut ArrayHeader, &mut [std::mem::MaybeUninit<E>]) {
        assert!(!is_scalar(self.0) && self.is_exclusive(), "mutating a shared or scalar sarray");
        check_live(self.0, "sarray_parts_mut");
        let base = self.0 as *mut u8;
        // SAFETY: `self` is an exclusive `SCALAR_ARRAY` of `E` (`align_of::<E>() <= 8 == ARRAY_DATA`);
        // `ArrayHeader` (`0..24`) and its `capacity` `E` slots (`24..24 + capacity * size_of::<E>()`) are disjoint.
        unsafe {
            let ah = &mut *(base as *mut ArrayHeader);
            assert!(ah.header.tag == SCALAR_ARRAY && (ah.header.other & !LINEAR_MARK) as usize == std::mem::size_of::<E>(), "a scalar array of matching element size");
            let cap = ah.capacity;
            let elems = std::slice::from_raw_parts_mut(
                base.add(layout::ARRAY_DATA as usize) as *mut std::mem::MaybeUninit<E>,
                cap,
            );
            (ah, elems)
        }
    }
    /// Allocate an empty scalar array with capacity `capacity` elements.
    pub(crate) fn sarray_with_capacity(capacity: usize) -> Self {
        Obj(alloc_sarray_raw(std::mem::size_of::<E>(), 0, capacity).cast(), std::marker::PhantomData)
    }
    /// Allocate a scalar array populated with `values`.
    pub(crate) fn sarray_of_slice(values: &[E]) -> Self {
        let mut dst = Self::sarray_with_capacity(values.len());
        let (ah, buf) = dst.sarray_parts_mut();
        buf[..values.len()].write_copy_of_slice(values);
        ah.size = values.len();
        dst
    }
    fn sarray_copy(self, cap: usize) -> Self {
        let r = self.borrow().erase();
        let (ah, _, _) = r.sarray_parts().expect("a scalar array");
        let marked = ah.header.other & LINEAR_MARK != 0;
        if !self.is_exclusive() && marked {
            report_nonlinear("scalar array marked by `markLinear`");
        }
        let elems = self.borrow().sarray_slice();
        let mut dst = Self::sarray_with_capacity(cap.max(elems.len()));
        {
            let (dst_ah, buf) = dst.sarray_parts_mut();
            if marked { dst_ah.header.other |= LINEAR_MARK; }
            buf[..elems.len()].write_copy_of_slice(elems);
            dst_ah.size = elems.len();
        }
        drop(self);
        dst
    }
    /// Ensure exclusive ownership with room for `extra` more elements.
    pub(crate) fn sarray_reserve(self, extra: usize) -> Self {
        let (ah, _, _) = self.borrow().erase().sarray_parts().expect("a scalar array");
        let (n, cap) = (ah.size, ah.capacity);
        if self.is_exclusive() && cap >= n + extra {
            return self;
        }
        let new_cap = if cap >= n + extra { cap } else { (n + extra).max(2 * cap).max(8) };
        self.sarray_copy(new_cap)
    }
    /// Exclusive mutable slice of a scalar array's elements.
    pub(crate) fn sarray_slice_mut(&mut self) -> &mut [E] {
        let placeholder = Obj(bx(0), std::marker::PhantomData);
        let a = std::mem::replace(self, placeholder).sarray_reserve(0);
        *self = a;
        let (ah, buf) = self.sarray_parts_mut();
        let n = ah.size;
        // SAFETY: `buf[..n]` holds `n` initialized elements of `E`.
        unsafe { std::slice::from_raw_parts_mut(buf.as_mut_ptr() as *mut E, n) }
    }
    /// Append `v` in place when exclusive.
    pub(crate) fn sarray_push(self, v: E) -> Self {
        let mut a = self.sarray_reserve(1);
        let (ah, buf) = a.sarray_parts_mut();
        buf[ah.size].write(v);
        ah.size += 1;
        a
    }
    /// Copy `len` elements from `src[src_off..]` to `self[dest_off..]`, growing if needed.
    pub(crate) fn sarray_copy_slice(self, src: Ref<'_, crate::containers::ScalarArray<E>>, src_off: usize, dest_off: usize, len: usize, exact: bool) -> Self {
        let ssz = src.sarray_slice().len();
        if src_off > ssz {
            return self;
        }
        let len = len.min(ssz - src_off);
        let (ah, _, _) = self.borrow().erase().sarray_parts().expect("a scalar array");
        let dsz = ah.size;
        let doff = dest_off.min(dsz);
        let n = dsz.max(doff + len);
        let aliased = src.0 == self.0;
        let mut dst = if ah.capacity < n {
            self.sarray_copy(if exact { n } else { 2 * n })
        } else {
            self.sarray_reserve(0)
        };
        let (dst_ah, buf) = dst.sarray_parts_mut();
        if aliased {
            buf.copy_within(src_off..src_off + len, doff);
        } else {
            buf[doff..doff + len].write_copy_of_slice(&src.sarray_slice()[src_off..src_off + len]);
        }
        dst_ah.size = n;
        dst
    }
}

/// Sound-by-construction typed constructors for core built-in Lean layouts.
impl Obj {
    /// The persistent empty `Array T` literal (`#[]`).
    #[inline(always)]
    pub(crate) fn empty_array<T>() -> Obj<crate::view::Array<T>> {
        let o = Persistent::empty_array().get().to_owned();
        Obj(o.into_raw(), std::marker::PhantomData)
    }
    /// An `Array T` built from `items`.
    pub(crate) fn array_typed<T>(items: impl ExactSizeIterator<Item = Obj<T>>) -> Obj<crate::view::Array<T>> {
        Obj(Obj::array(items.map(Obj::erase_any)).into_raw(), std::marker::PhantomData)
    }
    /// `Option.none`.
    #[inline(always)]
    pub(crate) fn opt_none<T>() -> Obj<crate::view::Opt<T>> {
        Obj(bx(0), std::marker::PhantomData)
    }
    /// `Option.some v`.
    #[inline(always)]
    pub(crate) fn opt_some<T>(v: Obj<T>) -> Obj<crate::view::Opt<T>> {
        Obj(Obj::ctor(1, [v.erase_any()], 0).into_raw(), std::marker::PhantomData)
    }
    /// `Prod.mk a b`.
    #[inline(always)]
    pub(crate) fn pair_typed<A, B>(a: Obj<A>, b: Obj<B>) -> Obj<crate::view::Prod<A, B>> {
        Obj(Obj::ctor(0, [a.erase_any(), b.erase_any()], 0).into_raw(), std::marker::PhantomData)
    }
    /// `List T` from `items`.
    pub(crate) fn list_typed<T>(items: impl DoubleEndedIterator<Item = Obj<T>>) -> Obj<crate::view::List<T>> {
        Obj(Obj::list(items.map(Obj::erase_any)).into_raw(), std::marker::PhantomData)
    }
    /// `List.cons head tail`.
    #[inline(always)]
    pub(crate) fn cons_typed<T>(head: Obj<T>, tail: Obj<crate::view::List<T>>) -> Obj<crate::view::List<T>> {
        Obj(Obj::ctor(1, [head.erase_any(), tail.erase_any()], 0).into_raw(), std::marker::PhantomData)
    }
    /// An unattached `ST.Ref σ T` cell holding `v`.
    pub(crate) fn st_ref_unattached<T>(v: Obj<T>) -> Obj<crate::view::StRef<T>> {
        Obj(Obj::new_cell(v.erase_any()).into_raw(), std::marker::PhantomData)
    }
    /// An `ST.Ref σ T` cell holding `v` in native `context`.
    pub(crate) fn st_ref_in<T>(v: Obj<T>, context: usize) -> Obj<crate::view::StRef<T>> {
        Obj(Obj::new_cell_in(REF, v.erase_any(), Obj::scalar(0), context).into_raw(), std::marker::PhantomData)
    }
    /// An `IO.Promise` cell holding its pending result task in native `context`.
    pub(crate) fn promise_in(task: Obj, context: usize) -> Obj<crate::tasks::Promise> {
        Obj(Obj::new_cell_in(PROMISE, task, Obj::scalar(0), context).into_raw(), std::marker::PhantomData)
    }
}

// Lean's sharing (`ShareCommon`): an object's value as its salient bytes, which sharing compares and hashes.

/// The salient payload bytes past the 8-byte header, excluding unused capacity.
fn salient_body<'a>(r: Ref<'a>) -> &'a [u8] {
    let h = r.header().expect("heap object");
    let size = match h.tag {
        t if t <= MAX_CTOR_TAG => h.size() as usize,
        ARRAY => 24 + 8 * r.array_size(),
        SCALAR_ARRAY => 24 + ((h.other & !LINEAR_MARK) as usize) * r.array_size(),
        STRING => 32 + r.bytes().len() + 1,
        CLOSURE => 24 + 8 * r.closure_parts().expect("closure").0.fixed as usize,
        REF | PROMISE => 16,
        THUNK | TASK | EXTERNAL => 24,
        _ => h.size() as usize,
    };
    // SAFETY: `r` is a live heap object with at least `size` initialized salient bytes.
    unsafe { std::slice::from_raw_parts(r.0.cast::<u8>().add(8), size - 8) }
}

/// Equality of the salient bytes of a non-scalar object. Child objects compare by pointer.
fn share_equal(a: Ref<'_>, b: Ref<'_>) -> bool {
    if a.same(b) {
        return true;
    }
    let (Some(ha), Some(hb)) = (a.header(), b.header()) else {
        return false;
    };
    if ha.tag != hb.tag {
        return false;
    }
    if ha.tag == MPZ {
        return a.big_number() == b.big_number();
    }
    if ha.tag == CLOSURE {
        let (ca, args_a) = a.closure_parts().expect("closure");
        let (cb, args_b) = b.closure_parts().expect("closure");
        return ha.other == hb.other
            && ca.fun == cb.fun
            && ca.arity == cb.arity
            && args_a.len() == args_b.len()
            && args_a.iter().zip(args_b).all(|(x, y)| x.same(*y));
    }
    ha.other == hb.other && salient_body(a) == salient_body(b)
}

fn combine_hash(mut h: u64, mut k: u64) -> u64 {
    const M: u64 = 0xc6a4_a793_5bd1_e995;
    k = k.wrapping_mul(M);
    k ^= k >> 47;
    k ^= M;
    h ^= k;
    h.wrapping_mul(M)
}

fn hash_bytes(bytes: &[u8], seed: u64) -> u64 {
    const M: u64 = 0xc6a4_a793_5bd1_e995;
    let mut h = seed ^ (bytes.len() as u64).wrapping_mul(M);
    let mut chunks = bytes.chunks_exact(8);
    for chunk in &mut chunks {
        let mut k = u64::from_le_bytes(chunk.try_into().expect("eight bytes"));
        k = k.wrapping_mul(M);
        k ^= k >> 47;
        k = k.wrapping_mul(M);
        h ^= k;
        h = h.wrapping_mul(M);
    }
    let rest = chunks.remainder();
    if !rest.is_empty() {
        for (i, &byte) in rest.iter().enumerate() {
            h ^= (byte as u64) << (8 * i);
        }
        h = h.wrapping_mul(M);
    }
    h ^= h >> 47;
    h = h.wrapping_mul(M);
    h ^ (h >> 47)
}

/// Lean's object hash over the salient body; big integers use their numeric low word.
fn share_hash(r: Ref<'_>) -> u64 {
    let Some(h) = r.header() else {
        return r.0 as u64;
    };
    let t = h.tag;
    if t == MPZ {
        let (sign, digits) = r.big_number().expect("a big number").to_u32_digits();
        let low = digits.first().copied().unwrap_or(0);
        let low = if sign == num_bigint::Sign::Minus { low.wrapping_neg() } else { low };
        return combine_hash(t as u64, low as u64);
    }
    let seed = combine_hash(t as u64, h.other as u64) as u32 as u64;
    if t == CLOSURE {
        let (c, args) = r.closure_parts().expect("closure");
        let mut bytes = Vec::with_capacity(16 + 8 * args.len());
        bytes.extend_from_slice(&c.fun.to_le_bytes());
        bytes.extend_from_slice(&c.arity.to_le_bytes());
        bytes.extend_from_slice(&c.fixed.to_le_bytes());
        bytes.extend_from_slice(&[0; 4]);
        for &arg in args {
            bytes.extend_from_slice(&arg.addr().to_le_bytes());
        }
        return hash_bytes(&bytes, seed);
    }
    hash_bytes(salient_body(r), seed)
}

impl<'a> Ref<'a> {
    /// Whether the value equals `other` as Lean's sharing compares objects (`lean_sharecommon_eq`): the same scalar or
    /// object, or objects of the same kind and salient bytes (object fields by pointer), big numbers by value.
    pub fn share_eq(self, other: Ref<'_>) -> bool {
        share_equal(self, other)
    }
    /// The value's hash as Lean's sharing computes it (`lean_sharecommon_hash`), over its salient bytes.
    pub fn share_hash(self) -> u64 {
        share_hash(self)
    }
    /// An exclusive copy of a string, scalar array or big number, with the same salient bytes; a panic for another
    /// value.
    pub fn fresh_copy(self) -> Obj {
        match self.heap_tag() {
            Some(SCALAR_ARRAY) => {
                let (ah, elem, bytes) = self.sarray_parts().expect("a scalar array");
                let mut dst = Obj::<Any>(alloc_sarray_raw(elem, ah.size, ah.size).cast(), std::marker::PhantomData);
                let (_, _, buf) = dst.sarray_parts_mut_bytes();
                buf[..bytes.len()].write_copy_of_slice(bytes);
                dst
            }
            Some(STRING) => Obj(alloc_string_cap(self.bytes(), self.bytes().len() + 1, self.str_char_count()), std::marker::PhantomData),
            Some(MPZ) => Obj::big_int(self.big_number().expect("a big number")),
            _ => misuse("copying a value that is not a string, scalar array or big number", self.0),
        }
    }
}

impl Obj {
    /// The value as a `U`, checked as [`Ref::downcast`] checks it.
    #[inline(always)]
    pub fn downcast<U: crate::verified::Shape>(self) -> Result<Obj<U>, String> {
        self.borrow().downcast::<U>()?;
        Ok(Obj(self.into_raw(), std::marker::PhantomData))
    }
}

impl Ref<'_> {
    /// Whether one reference keeps the value, an object: its holder's. False for a scalar.
    #[inline(always)]
    pub fn is_sole_reference(self) -> bool {
        self.header().is_some_and(|h| {
            let rc = h.rc.load(Ordering::Acquire);
            rc == 1 || rc == -1
        })
    }
}

/// A host table's entry for an `EXTERNAL_FIELDS` object ([`alloc_external_fields`]): a reference to the object and the
/// fields it carries for native code, which the entry owns. The object carries no field but its entry's, and stops
/// carrying them before the entry lets them go, so native code never reads a freed field. A field is borrowed as long as
/// the object ([`ExternalEntry::field_of`]): the entry lets its fields go only once it holds the object's last reference
/// (a host keeps the entries of objects it retired ([`ExternalEntry::retire`]) until then); dropping an entry whose object
/// others hold leaks them. The host rewrites the object's kind and data words while other threads may hold it, with release stores that
/// [`external_kind`] acquires. Six words (handle tables hold one entry per term): the object, its low bit set once it is
/// retired ([`ExternalEntry::retire`]); the fields, 0 for one not set; and the fields of the entry the object had before
/// [`ExternalEntry::move_to`], kept as long as the object's own.
pub struct ExternalEntry {
    object: std::ptr::NonNull<Header>,
    fields: [O; EXTERNAL_FIELD_COUNT],
    prior: Option<Box<[O; EXTERNAL_FIELD_COUNT]>>,
}

const MOVED: usize = 1;
const _: () = assert!(std::mem::size_of::<Option<ExternalEntry>>() == 8 * (2 + EXTERNAL_FIELD_COUNT));

impl ExternalEntry {
    /// A new object of kind word `kind` and data word `data`, standing for a constructor of tag `tag`, with no fields.
    pub fn new(kind: usize, data: usize, tag: usize) -> Self {
        let object = alloc_external_fields(kind, data, tag);
        Self { object: std::ptr::NonNull::new(object).expect("an allocated object"), fields: [std::ptr::null_mut(); EXTERNAL_FIELD_COUNT], prior: None }
    }
    #[inline(always)]
    fn ptr(&self) -> O {
        self.object.as_ptr().map_addr(|a| a & !MOVED)
    }
    #[inline(always)]
    fn carries(&self) -> bool {
        self.object.as_ptr() as usize & MOVED == 0
    }
    fn set_moved(&mut self) {
        let moved = self.object.as_ptr().map_addr(|a| a | MOVED);
        self.object = std::ptr::NonNull::new(moved).expect("a tagged object");
    }
    #[inline(always)]
    pub fn object(&self) -> Ref<'_> {
        Ref(self.ptr(), std::marker::PhantomData)
    }
    /// Whether the entry holds the object's only reference.
    #[inline(always)]
    pub fn is_unused(&self) -> bool {
        self.object().is_sole_reference()
    }
    /// Whether the entry owns any projected fields (current or prior) that borrows might still read.
    #[inline(always)]
    pub fn has_fields(&self) -> bool {
        self.prior.is_some() || self.fields.iter().any(|f| !f.is_null())
    }
    /// Field `i` of `object`, the entry's, once set: borrowed as long as the object.
    #[inline(always)]
    pub fn field_of<'a>(&self, object: Ref<'a>, i: usize) -> Option<Ref<'a>> {
        assert!(object.0 == self.ptr(), "a field of another entry's object");
        let v = *self.fields.get(i)?;
        // The entry keeps `v` while `object` lives (see the type).
        (!v.is_null()).then(|| Ref(v, std::marker::PhantomData))
    }
    /// Own `v` as field `i` (below `EXTERNAL_FIELD_COUNT`, not set yet), which the object carries from now on (unless
    /// it is shared between threads: `set_external_field`).
    pub fn set_field(&mut self, i: usize, v: Obj) {
        self.set_host_field(i, v);
        if self.carries() {
            self.object().set_external_field_raw(i, self.fields[i]);
        }
    }
    /// Keep a projection for borrowing through the host alone. Native code must still
    /// enter the host when observing a field has an effect in the caller's context.
    pub fn set_host_field(&mut self, i: usize, v: Obj) {
        assert!(self.fields[i].is_null(), "setting a field twice");
        self.fields[i] = v.into_raw();
    }
    /// The entry's fields and its prior entry's, which it no longer owns.
    fn release_fields(&mut self) -> [Option<Obj>; 2 * EXTERNAL_FIELD_COUNT] {
        let fields = std::mem::replace(&mut self.fields, [std::ptr::null_mut(); EXTERNAL_FIELD_COUNT]);
        let prior = self.prior.take().map_or([std::ptr::null_mut(); EXTERNAL_FIELD_COUNT], |p| *p);
        let mut all = [std::ptr::null_mut(); 2 * EXTERNAL_FIELD_COUNT];
        all[..EXTERNAL_FIELD_COUNT].copy_from_slice(&fields);
        all[EXTERNAL_FIELD_COUNT..].copy_from_slice(&prior);
        all.map(|f| (!f.is_null()).then(|| Obj(f, std::marker::PhantomData)))
    }
    /// The fields of an unused entry ([`ExternalEntry::is_unused`]), its prior entry's too, which the object stops
    /// carrying.
    pub fn take_fields(&mut self) -> [Option<Obj>; 2 * EXTERNAL_FIELD_COUNT] {
        assert!(self.is_unused(), "taking the fields of an object others hold");
        self.uncarry();
        self.release_fields()
    }
    /// The entry of the object from now on, without fields, its kind and data words `kind` and `data`: it keeps this
    /// entry's fields, which the object no longer carries, as long as its own.
    pub fn move_to(mut self, kind: usize, data: usize) -> ExternalEntry {
        assert!(self.carries() && self.prior.is_none(), "moving a retired or moved object");
        self.uncarry();
        let ext = self.object().external_header().expect("an external");
        ext.data.store(data, Ordering::Relaxed);
        ext.kind.store(kind, Ordering::Release);
        let fields = std::mem::replace(&mut self.fields, [std::ptr::null_mut(); EXTERNAL_FIELD_COUNT]);
        let object = self.object;
        // The new entry takes this one's reference over.
        std::mem::forget(self);
        ExternalEntry { object, fields: [std::ptr::null_mut(); EXTERNAL_FIELD_COUNT], prior: Some(Box::new(fields)) }
    }
    /// Retire the object, when it is still this entry's: it carries nothing from now on, its tag neither, and its kind
    /// word becomes `kind`. The entry keeps its fields, which borrows may still read, until it holds the object's last
    /// reference.
    pub fn retire(&mut self, kind: usize) {
        if self.carries() {
            let obj = self.object();
            if obj.ref_count() >= 0 { obj.clear_external_fields(true); }
            obj.external_header().expect("an external").kind.store(kind, Ordering::Release);
            self.set_moved();
        }
    }
    /// Retire the object when others still hold it; otherwise release its fields and object in one check.
    /// Returns `Some(self)` only when the entry still has holders AND owns projected fields that must be retained.
    #[inline]
    pub fn retire_if_used(mut self, kind: usize) -> Option<Self> {
        if self.is_unused() {
            for f in self.fields {
                if !f.is_null() { drop(Obj::<Any>(f, std::marker::PhantomData)); }
            }
            if let Some(prior) = self.prior.take() {
                for f in *prior {
                    if !f.is_null() { drop(Obj::<Any>(f, std::marker::PhantomData)); }
                }
            }
            let o = self.ptr();
            std::mem::forget(self);
            drop(Obj::<Any>(o, std::marker::PhantomData));
            return None;
        }
        self.retire(kind);
        if !self.is_unused() && self.has_fields() {
            Some(self)
        } else {
            None
        }
    }
    fn uncarry(&mut self) {
        if self.carries() && self.object().ref_count() >= 0 {
            self.object().clear_external_fields(false);
        }
    }
}

impl Drop for ExternalEntry {
    #[inline]
    fn drop(&mut self) {
        if self.is_unused() {
            // Sole reference: no other thread or Lean code holds `self.ptr()`, and freeing it does not read fields.
            for f in self.fields {
                if !f.is_null() { drop(Obj::<Any>(f, std::marker::PhantomData)); }
            }
            if let Some(prior) = self.prior.take() {
                for f in *prior {
                    if !f.is_null() { drop(Obj::<Any>(f, std::marker::PhantomData)); }
                }
            }
        } else {
            self.uncarry();
        }
        // Otherwise the fields stay: borrows of them may last as long as the object, which others hold.
        drop(Obj::<Any>(self.ptr(), std::marker::PhantomData));
    }
}

/// The state of a task: whether it completed, and whether its result was converted ([`Ref::convert_task_result`]) and
/// is stable.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct TaskState {
    pub completed: bool,
    pub converted: bool,
    pub stable: bool,
    pub owner: usize,
}

/// Single-threaded relaxed accessor for a local cell's pointer slot (no atomic RMW on x86-64/aarch64).
#[derive(Clone, Copy)]
struct LocalSlot<'a>(&'a AtomicPtr<Header>);
impl LocalSlot<'_> {
    #[inline(always)]
    fn get(self) -> O { self.0.load(Ordering::Relaxed) }
    #[inline(always)]
    fn set(self, v: O) { self.0.store(v, Ordering::Relaxed); }
    #[inline(always)]
    fn replace(self, v: O) -> O {
        let old = self.0.load(Ordering::Relaxed);
        self.0.store(v, Ordering::Relaxed);
        old
    }
}

impl<'a> Ref<'a> {
    /// Atomic view of a cell's (`REF`, `THUNK`, `TASK`, `PROMISE`) value slot.
    #[inline(always)]
    fn cell_val_atomic(self) -> &'a AtomicPtr<Header> {
        assert!(matches!(self.heap_tag(), Some(REF | THUNK | TASK | PROMISE)), "a cell");
        // SAFETY: `self` is a live cell with at least `CellValHeader` (16 bytes).
        unsafe { &(*(self.0 as *const CellValHeader)).value }
    }
    /// Atomic view of a thunk, task, or 24+/32-byte cell's function/action slot.
    #[inline(always)]
    fn cell_fun_atomic(self) -> &'a AtomicPtr<Header> {
        assert!(matches!(self.heap_tag(), Some(REF | THUNK | TASK | PROMISE)), "a cell with fun slot");
        // SAFETY: `self` is a live 24+/32-byte cell with `CellFunHeader`.
        unsafe { &(*(self.0 as *const CellFunHeader)).fun }
    }
    #[inline(always)]
    fn cell_fun_raw_relaxed(self) -> O {
        let h = self.header().expect("a cell");
        if h.tag == REF && h.size() < 24 { return ptr::null_mut(); }
        self.cell_fun_atomic().load(Ordering::Relaxed)
    }
    /// Single-threaded interior-mutable view of a local cell's value slot.
    #[inline(always)]
    fn local_cell_val(self) -> LocalSlot<'a> {
        assert!(matches!(self.heap_tag(), Some(REF | THUNK)) && !self.is_shared_cell(), "a local cell");
        LocalSlot(self.cell_val_atomic())
    }
    /// Single-threaded interior-mutable view of a local cell's function slot.
    #[inline(always)]
    fn local_cell_fun(self) -> LocalSlot<'a> {
        assert!(matches!(self.heap_tag(), Some(REF | THUNK)) && !self.is_shared_cell(), "a local cell");
        LocalSlot(self.cell_fun_atomic())
    }
    /// Atomic view of a cell's context word, if it has one (`CELL_CONTEXT_MARK`).
    #[inline(always)]
    fn cell_context_atomic(self) -> Option<&'a AtomicUsize> {
        let h = self.header()?;
        assert!(matches!(h.tag, REF | THUNK | TASK | PROMISE), "a cell");
        // SAFETY: `self` is a live 32-byte cell when `other == CELL_CONTEXT_MARK`.
        (h.other == CELL_CONTEXT_MARK).then(|| unsafe { &(*(self.0 as *const CellCtxHeader)).context })
    }
    /// Atomic view of a task's context word, if it has one (`CELL_CONTEXT_MARK`).
    #[inline(always)]
    fn task_context_atomic(self) -> Option<&'a AtomicUsize> {
        assert!(self.heap_tag() == Some(TASK), "a task");
        self.cell_context_atomic()
    }
    #[inline(always)]
    fn task_result_raw(self) -> O {
        let result = self.cell_val_atomic().load(Ordering::Acquire);
        if result == OBSERVED_PENDING_TASK { ptr::null_mut() } else { result }
    }
    #[inline(always)]
    fn thunk_value_raw(self) -> O {
        if self.is_shared_cell() { self.cell_val_atomic().load(Ordering::Acquire) } else { self.local_cell_val().get() }
    }
    /// A mutable cell's value and function (an `ST.Ref`'s or an unevaluated thunk's; either can be empty), owned, when
    /// no other thread shares the cell; `None` for another value.
    pub fn cell_contents(self) -> Option<(Option<Obj>, Option<Obj>)> {
        if !matches!(self.object_kind(), ObjKind::Ref | ObjKind::Thunk) || self.is_shared_cell() { return None; }
        let parts = [self.local_cell_val().get(), self.local_cell_fun().get()];
        let [v, f] = parts.map(|p| (!p.is_null()).then(|| Ref(p, std::marker::PhantomData).to_owned()));
        Some((v, f))
    }
    /// Let the unshared cell escape its context ([`ESCAPED_CONTEXT`]), its value and function `value` and `fun` from
    /// now on (an empty one stays empty).
    pub fn escape_cell(self, value: Option<Obj>, fun: Option<Obj>) {
        assert!(matches!(self.object_kind(), ObjKind::Ref | ObjKind::Thunk) && !self.is_shared_cell(), "an unshared cell");
        self.set_cell_context(ESCAPED_CONTEXT);
        for (slot, new) in [self.local_cell_val(), self.local_cell_fun()].into_iter().zip([value, fun]) {
            let old = slot.replace(new.map_or(std::ptr::null_mut(), Obj::into_raw));
            if !old.is_null() { drop(Obj::<Any>(old, std::marker::PhantomData)); }
        }
    }
    /// Whether this local thunk or reference has crossed a cooperative task boundary.
    #[inline(always)]
    pub fn is_task_shared_cell(self) -> bool {
        match self.cell_context_atomic() {
            Some(c) => c.load(Ordering::Relaxed) & TASK_SHARED_CELL != 0,
            None => self.header().unwrap().cs_sz.load(Ordering::Relaxed) & 1 != 0,
        }
    }
    /// Whether a lazy import created this thunk.
    #[inline(always)]
    pub fn is_imported_thunk(self) -> bool {
        self.cell_context_atomic().is_some_and(|c| c.load(Ordering::Relaxed) & IMPORT_THUNK != 0)
    }
    /// Share a cooperative task's inputs or result. Like Lean's lean_mark_mt,
    /// mark a compound on entry and stop at shared tails, including cycles via
    /// references. Publication to an OS thread is a separate traversal.
    #[inline(always)]
    pub fn mark_task_shared(self) {
        if self.is_scalar() { return; }
        let max = IMMUTABLE_MAX.load(Ordering::Acquire);
        if max == 0 || self.addr() >= max || self.addr() < IMMUTABLE_MIN.load(Ordering::Acquire) {
            if is_task_shared_node_done(self) {
                return;
            }
        }
        self.mark_task_shared_slow();
    }

    #[cold]
    fn mark_task_shared_slow(self) {
        let mut imm = SpanLookup::new();
        if !enter_task_share(self, &mut imm) {
            return;
        }
        let mut todo: smallvec::SmallVec<[Ref<'_>; 32]> = smallvec::SmallVec::new();
        let mut cur = self;
        loop {
            let mut next: Option<Ref<'_>> = None;
            let tag = cur.header().expect("a heap object").tag;
            if tag <= MAX_CTOR_TAG {
                if let Some((_, fields)) = cur.ctor_header_and_fields() {
                    for &c in fields {
                        if enter_task_share(c, &mut imm) {
                            if next.is_none() { next = Some(c); } else { todo.push(c); }
                        }
                    }
                }
            } else if tag == ARRAY {
                if let Some((_, fields)) = cur.array_parts() {
                    for &c in fields {
                        if enter_task_share(c, &mut imm) {
                            if next.is_none() { next = Some(c); } else { todo.push(c); }
                        }
                    }
                }
            } else if tag == CLOSURE {
                if let Some((_, fields)) = cur.closure_parts() {
                    for &c in fields {
                        if enter_task_share(c, &mut imm) {
                            if next.is_none() { next = Some(c); } else { todo.push(c); }
                        }
                    }
                }
            } else if tag == THUNK || tag == REF {
                // The local cell owns both slots throughout this walk. No Lean code
                // runs and no task switches, so neither slot can be taken or replaced.
                for child in [cur.local_cell_val().get(), cur.cell_fun_raw_relaxed()] {
                    if !child.is_null() && !is_scalar(child) {
                        let c = Ref(child, std::marker::PhantomData);
                        if enter_task_share(c, &mut imm) {
                            if next.is_none() { next = Some(c); } else { todo.push(c); }
                        }
                    }
                }
            } else if tag == TASK {
                if let Some(value) = cur.task_result() && enter_task_share(value, &mut imm) {
                    next = Some(value);
                }
            }
            if let Some(n) = next {
                cur = n;
            } else if let Some(p) = todo.pop() {
                cur = p;
            } else {
                return;
            }
        }
    }
    /// Whether this cell is shared across threads or persistent.
    #[inline(always)]
    pub fn is_shared_cell(self) -> bool {
        self.ref_count() <= 0
    }
    /// Read a `REF` cell's value (`ST.Ref.get` or `ST.Ref.take`), handling both local and shared cells.
    #[inline(always)]
    pub fn read_ref_cell(self, take: bool) -> Obj {
        assert!(matches!(self.object_kind(), ObjKind::Ref), "a reference cell");
        if self.is_shared_cell() {
            return self.read_shared_ref_cell(take);
        }
        let slot = self.local_cell_val();
        let value = slot.get();
        assert!(!value.is_null(), "an empty reference");
        if take { slot.set(ptr::null_mut()); } else { inc_n(value, 1); }
        Obj(value, std::marker::PhantomData)
    }
    #[cold]
    fn read_shared_ref_cell(self, take: bool) -> Obj {
        mark_impure();
        let payload = self.cell_val_atomic();
        loop {
            // Taking the cell's reference keeps the object alive until we can duplicate it.
            let value = payload.swap(ptr::null_mut(), Ordering::Acquire);
            if !value.is_null() {
                if !take {
                    inc_n(value, 1);
                    let empty = payload.swap(value, Ordering::Release);
                    assert!(empty.is_null(), "the shared reference is empty until its reader restores it");
                }
                return Obj(value, std::marker::PhantomData);
            }
            std::hint::spin_loop();
        }
    }
    /// Store `value` into an empty shared `REF` cell after `take`.
    pub fn put_shared_ref(self, value: Obj) {
        assert!(matches!(self.object_kind(), ObjKind::Ref), "a reference cell");
        value.mark_mt();
        assert!(self.cell_val_atomic().compare_exchange(ptr::null_mut(), value.into_raw(), Ordering::Release, Ordering::Relaxed).is_ok(),
            "put on a shared reference requires taking its old value");
    }
    /// Atomically replace a full shared `REF` cell's value, transferring the previous reference to the caller.
    pub fn swap_shared_ref(self, value: Obj) -> Obj {
        mark_impure();
        assert!(matches!(self.object_kind(), ObjKind::Ref), "a reference cell");
        let v = value.into_raw();
        mark_mt(v);
        let slot = self.cell_val_atomic();
        let mut previous = slot.load(Ordering::Relaxed);
        let prev = loop {
            if !previous.is_null() {
                match slot.compare_exchange_weak(previous, v, Ordering::AcqRel, Ordering::Relaxed) {
                    Ok(old) => break old,
                    Err(current) => previous = current,
                }
            } else {
                std::hint::spin_loop();
                previous = slot.load(Ordering::Relaxed);
            }
        };
        Obj(prev, std::marker::PhantomData)
    }
    /// Replace a local `REF` cell's value, releasing the previous one if present.
    #[inline(always)]
    pub fn set_local_ref(self, value: Obj) {
        assert!(matches!(self.object_kind(), ObjKind::Ref) && !self.is_shared_cell(), "a local reference cell");
        if self.is_task_shared_cell() { value.borrow().mark_task_shared(); }
        let old = self.local_cell_val().replace(value.into_raw());
        if !old.is_null() { drop(Obj::<Any>(old, std::marker::PhantomData)); }
    }
    /// Replace a full local `REF` cell's value, returning the previous reference.
    #[inline(always)]
    pub fn swap_local_ref(self, value: Obj) -> Obj {
        assert!(matches!(self.object_kind(), ObjKind::Ref) && !self.is_shared_cell(), "a local reference cell");
        if self.is_task_shared_cell() { value.borrow().mark_task_shared(); }
        let previous = self.local_cell_val().replace(value.into_raw());
        assert!(!previous.is_null(), "an empty reference");
        Obj(previous, std::marker::PhantomData)
    }
    /// Move the value out of a local `REF` cell, leaving it empty until [`Ref::restore_local_ref`].
    #[inline(always)]
    pub fn take_local_ref(self) -> Obj {
        assert!(matches!(self.object_kind(), ObjKind::Ref) && !self.is_shared_cell(), "a local reference cell");
        let previous = self.local_cell_val().replace(ptr::null_mut());
        assert!(!previous.is_null(), "an empty reference");
        Obj(previous, std::marker::PhantomData)
    }
    /// Put `value` back into a local `REF` cell emptied by [`Ref::take_local_ref`].
    #[inline(always)]
    pub fn restore_local_ref(self, value: Obj) {
        assert!(matches!(self.object_kind(), ObjKind::Ref) && !self.is_shared_cell(), "a local reference cell");
        if self.is_task_shared_cell() { value.borrow().mark_task_shared(); }
        self.local_cell_val().set(value.into_raw());
    }
    /// Borrow a local `REF` cell's value while its runtime is borrowed.
    #[inline(always)]
    pub fn local_ref_borrow(self) -> Ref<'a> {
        assert!(matches!(self.object_kind(), ObjKind::Ref) && !self.is_shared_cell(), "a shared reference requires an owning read");
        Ref(self.local_cell_val().get(), std::marker::PhantomData)
    }
    /// The address currently stored in a `REF` or `THUNK` cell's value slot (`0` when empty).
    #[inline(always)]
    pub fn cell_value_addr(self) -> usize {
        assert!(matches!(self.object_kind(), ObjKind::Ref | ObjKind::Thunk), "a cell");
        self.cell_val_atomic().load(Ordering::Relaxed) as usize
    }
    /// Read a boxed scalar word stored in a cooperative sync `REF` cell (mutex/condvar state).
    #[inline(always)]
    pub fn read_scalar_cell(self) -> usize {
        assert!(matches!(self.object_kind(), ObjKind::Ref), "a sync cell");
        unbx(self.cell_val_atomic().load(Ordering::Relaxed))
    }
    /// Write a boxed scalar word into a cooperative sync `REF` cell (mutex/condvar state).
    #[inline(always)]
    pub fn write_scalar_cell(self, value: usize) {
        assert!(matches!(self.object_kind(), ObjKind::Ref), "a sync cell");
        self.cell_val_atomic().store(bx(value), Ordering::Relaxed);
    }
    /// Read a thunk's evaluated value, owned, if it has already been forced.
    #[inline(always)]
    pub fn thunk_value_owned(self) -> Option<Obj> {
        assert!(matches!(self.object_kind(), ObjKind::Thunk), "a thunk");
        let v = self.thunk_value_raw();
        (!v.is_null()).then(|| Ref(v, std::marker::PhantomData).to_owned())
    }
    /// Take the closure out of an unforced local thunk, leaving its closure slot as `Unit`.
    #[inline(always)]
    pub fn thunk_take_local_closure(self) -> Obj {
        assert!(matches!(self.object_kind(), ObjKind::Thunk) && !self.is_shared_cell(), "a local thunk");
        Obj(self.local_cell_fun().replace(bx(0)), std::marker::PhantomData)
    }
    /// Store an evaluated local thunk's value and return an owned reference to it.
    #[inline(always)]
    pub fn thunk_set_local_value(self, value: Obj) -> Obj {
        assert!(matches!(self.object_kind(), ObjKind::Thunk) && !self.is_shared_cell(), "a local thunk");
        if self.is_task_shared_cell() { value.borrow().mark_task_shared(); }
        let copy = value.clone();
        self.local_cell_val().set(value.into_raw());
        copy
    }
    /// Atomically claim a shared thunk's closure for evaluation; `None` while another thread is evaluating it.
    pub fn thunk_take_shared_closure(self) -> Option<Obj> {
        assert!(matches!(self.object_kind(), ObjKind::Thunk), "a thunk");
        let f = self.cell_fun_atomic().swap(ptr::null_mut(), Ordering::Acquire);
        (!f.is_null()).then(|| Obj(f, std::marker::PhantomData))
    }
    /// Restore the closure taken from a thunk after an evaluation trap.
    pub fn thunk_restore_closure(self, fun: Obj) {
        assert!(matches!(self.object_kind(), ObjKind::Thunk), "a thunk");
        self.cell_fun_atomic().store(fun.into_raw(), Ordering::Release);
    }
    /// Publish a shared thunk's evaluated value and return an owned reference to it.
    pub fn thunk_publish_shared_value(self, value: Obj) -> Obj {
        assert!(matches!(self.object_kind(), ObjKind::Thunk), "a thunk");
        value.mark_mt();
        let copy = value.clone();
        self.cell_val_atomic().store(value.into_raw(), Ordering::Release);
        copy
    }
    /// The task a promise resolves, owned, when it has one.
    pub fn promise_task(self) -> Option<Obj> {
        mark_impure();
        assert!(matches!(self.object_kind(), ObjKind::Promise), "a promise");
        let t = self.cell_val_atomic().load(Ordering::Relaxed);
        (!t.is_null()).then(|| Ref(t, std::marker::PhantomData).to_owned())
    }
    /// The task a promise resolves, borrowed for as long as the promise lives.
    #[inline(always)]
    pub fn promise_task_ref(self) -> Ref<'a> {
        mark_impure();
        assert!(matches!(self.object_kind(), ObjKind::Promise), "a promise");
        Ref(self.cell_val_atomic().load(Ordering::Relaxed), std::marker::PhantomData)
    }
    /// A task's owning runtime id (`ESCAPED_CONTEXT` if persistent/escaped).
    #[inline(always)]
    pub fn task_owner(self) -> usize {
        self.task_context_atomic().map_or(ESCAPED_CONTEXT, |c| c.load(Ordering::Relaxed) >> TASK_OWNER_SHIFT)
    }
    /// A task's state.
    pub fn task_state(self) -> TaskState {
        assert!(matches!(self.object_kind(), ObjKind::Task), "a task");
        let result = self.task_result_raw();
        let completed = !result.is_null();
        let ctx = self.task_context_atomic();
        let converted = completed && (is_scalar(result) || ctx.is_none_or(|c| c.load(Ordering::Acquire) & CONVERTED_TASK_RESULT != 0));
        let stable = completed && (is_scalar(result) || ctx.is_some_and(|c| c.load(Ordering::Acquire) & STABLE_TASK_RESULT != 0));
        let owner = ctx.map_or(ESCAPED_CONTEXT, |c| c.load(Ordering::Relaxed) >> TASK_OWNER_SHIFT);
        TaskState { completed, converted, stable, owner }
    }
    /// A completed task's result, owned.
    pub fn task_result_owned(self) -> Option<Obj> {
        assert!(matches!(self.object_kind(), ObjKind::Task), "a task");
        let r = self.task_result_raw();
        (!r.is_null()).then(|| Ref(r, std::marker::PhantomData).to_owned())
    }
    /// Whether this task's action slot holds a scalar (including `Unit` or a failure marker).
    #[inline(always)]
    pub fn task_action_scalar(self) -> Option<usize> {
        assert!(matches!(self.object_kind(), ObjKind::Task), "a task");
        let a = self.cell_fun_atomic().load(Ordering::Acquire);
        is_scalar(a).then(|| unbx(a))
    }
    /// An owned handle to this task's current action object.
    pub fn task_action_owned(self) -> Obj {
        assert!(matches!(self.object_kind(), ObjKind::Task), "a task");
        let a = self.cell_fun_atomic().load(Ordering::Acquire);
        Ref(a, std::marker::PhantomData).to_owned()
    }
    /// Atomically replace this task's action with `action`, returning the previous one.
    pub fn task_replace_action(self, action: Obj) -> Obj {
        assert!(matches!(self.object_kind(), ObjKind::Task), "a task");
        let prev = self.cell_fun_atomic().swap(action.into_raw(), Ordering::AcqRel);
        Obj(prev, std::marker::PhantomData)
    }
    /// Publish a scheduled task's result; return whether a foreign scheduler must be woken.
    pub fn task_publish(self, value: Obj) -> bool {
        assert!(matches!(self.object_kind(), ObjKind::Task), "a task");
        let previous = self.cell_val_atomic().swap(value.into_raw(), Ordering::AcqRel);
        assert!(previous.is_null() || previous == OBSERVED_PENDING_TASK, "a task resolves once");
        previous == OBSERVED_PENDING_TASK
    }
    /// Publish a local result only if nobody has observed the pending task.
    pub fn task_try_publish_local(self, value: Obj) -> TaskLocalPublish {
        assert!(matches!(self.object_kind(), ObjKind::Task), "a task");
        let v = value.into_raw();
        let res = self.cell_val_atomic().compare_exchange(ptr::null_mut(), v, Ordering::Release, Ordering::Acquire);
        match res {
            Ok(_) => {
                // Only a successful local resolution shares the result with cooperative tasks.
                // A foreign observer takes the conversion and mark_mt path instead.
                self.task_result().expect("a resolved task").mark_task_shared();
                TaskLocalPublish::Published
            }
            Err(current) if current == OBSERVED_PENDING_TASK => TaskLocalPublish::Observed(Obj(v, std::marker::PhantomData)),
            Err(_) => { drop(Obj::<Any>(v, std::marker::PhantomData)); TaskLocalPublish::AlreadyResolved }
        }
    }
    /// Resolve a promise's result once; return whether a foreign scheduler must be woken, or `None` if resolved.
    pub fn task_try_publish(self, value: Obj) -> Option<bool> {
        assert!(self.heap_tag() == Some(TASK), "a task");
        let v = value.into_raw();
        let slot = self.cell_val_atomic();
        let published = loop {
            let previous = slot.load(Ordering::Acquire);
            if !previous.is_null() && previous != OBSERVED_PENDING_TASK { break None; }
            if slot.compare_exchange(previous, v, Ordering::AcqRel, Ordering::Acquire).is_ok() {
                break Some(previous == OBSERVED_PENDING_TASK);
            }
        };
        if published.is_none() { drop(Obj::<Any>(v, std::marker::PhantomData)); }
        published
    }
    /// Mark a local task's result as converted to a lasting host value.
    pub fn task_mark_result_converted(self) {
        self.task_context_atomic().expect("a local task has a context").fetch_or(CONVERTED_TASK_RESULT, Ordering::Release);
    }
    /// Mark a completed, converted task's result as stable (free of mutable cells and pending inner tasks).
    pub fn task_mark_result_stable(self) {
        if let Some(ctx) = self.task_context_atomic() {
            ctx.fetch_or(STABLE_TASK_RESULT, Ordering::Release);
        }
    }
    /// Mark a pending task as observed by a foreign runtime.
    pub fn task_observe(self) {
        assert!(self.heap_tag() == Some(TASK), "a task");
        let _ = self.cell_val_atomic().compare_exchange(ptr::null_mut(), OBSERVED_PENDING_TASK, Ordering::AcqRel, Ordering::Acquire);
    }
    /// Whether this pending task has been observed by a foreign runtime.
    pub fn task_has_foreign_observer(self) -> bool {
        assert!(self.heap_tag() == Some(TASK), "a task");
        self.cell_val_atomic().load(Ordering::Acquire) == OBSERVED_PENDING_TASK
    }
    /// Mark a promise's pending task as having a resolver (`PROMISE`) marked shared across threads.
    pub fn task_mark_shared_resolver(self) {
        assert!(self.heap_tag() == Some(TASK), "a task");
        if let Some(ctx) = self.task_context_atomic() {
            ctx.fetch_or(SHARED_PROMISE_RESOLVER, Ordering::Release);
        }
    }
    /// Whether this task's promise (`PROMISE`) has been marked shared across threads.
    pub fn task_has_shared_resolver(self) -> bool {
        assert!(self.heap_tag() == Some(TASK), "a task");
        self.task_context_atomic().is_none_or(|c| c.load(Ordering::Acquire) & SHARED_PROMISE_RESOLVER != 0)
    }
    /// Replace the result of the completed, unconverted task of runtime `owner` (its only writer) with its conversion
    /// `value`, stable or not: the result is lent only as owned copies ([`Ref::task_result_owned`]).
    pub fn convert_task_result(self, owner: usize, value: Obj, stable: bool) {
        assert!(self.heap_tag() == Some(TASK), "a task");
        assert_eq!(self.task_owner(), owner, "a task result is converted on its owning runtime");
        assert!(!self.task_state().converted, "a task result is converted once");
        let v = value.into_raw();
        let slot = self.cell_val_atomic();
        let old = slot.load(Ordering::Acquire);
        assert!(!old.is_null() && old != OBSERVED_PENDING_TASK, "a completed task has a result");
        assert!(slot.compare_exchange(old, v, Ordering::AcqRel, Ordering::Acquire).is_ok(), "an unpublished task has one writer");
        let flags = CONVERTED_TASK_RESULT | if stable { STABLE_TASK_RESULT } else { 0 };
        self.task_context_atomic().unwrap().fetch_or(flags, Ordering::Release);
        drop(Obj::<Any>(old, std::marker::PhantomData));
    }
}

/// A new compound object of another's shape (a constructor's tag, size and scalars, an array's size, a closure's
/// function and arity) whose object fields are set one by one ([`Shell::set`]), each a scalar until then: the shell can
/// be shared while it is filled (a cycle through a mutable cell refers to it), and setting a field never releases an
/// object another holder may be reading.
pub struct Shell(Obj);

impl Shell {
    /// A shell of `r`'s shape, a constructor with object fields, an array or a closure.
    #[inline]
    pub fn of(r: Ref<'_>) -> Shell {
        let copy = if let Some((h, objs, scalars)) = r.ctor_parts() {
            let mut copy = Obj::ctor_from_fn(h.tag, objs.len(), scalars.len(), |_| Obj::scalar(0));
            if !scalars.is_empty() {
                let (_, _, dst_scalars) = copy.ctor_parts_mut().expect("fresh exclusive constructor");
                dst_scalars[..scalars.len()].copy_from_slice(scalars);
            }
            copy
        } else if let Some((ah, _)) = r.array_parts() {
            Obj::array((0..ah.size).map(|_| Obj::scalar(0)))
        } else if let Some((ch, _)) = r.closure_parts() {
            Obj::closure_from_fn(ch.fun as u32, ch.arity, ch.fixed, |_| Obj::scalar(0))
        } else {
            misuse(&format!("a shell of {:?}", r.object_kind()), r.0)
        };
        Shell(copy)
    }
    /// A reference to the shell, for holders that refer to it while it is filled.
    #[inline(always)]
    pub fn object(&self) -> Obj {
        self.0.clone()
    }
    /// Set object field `i` (a constructor's, an array element, a closure's argument), a scalar until now, to `v`.
    #[inline(always)]
    pub fn set(&mut self, i: usize, v: Obj) {
        let r = self.0.borrow();
        let o = self.0.0;
        let slot_off = if let Some((_, objs, _)) = r.ctor_parts() {
            assert!(i < objs.len());
            layout::HEADER as usize + 8 * i
        } else if let Some((_, elems)) = r.array_parts() {
            assert!(i < elems.len());
            layout::ARRAY_DATA as usize + 8 * i
        } else if let Some((_, args)) = r.closure_parts() {
            assert!(i < args.len());
            layout::CLOSURE_ARGS as usize + 8 * i
        } else {
            misuse("setting a shell field", o)
        };
        // A shell may be reachable through another partially filled shell.
        if r.header().unwrap().cs_sz.load(Ordering::Relaxed) & 1 != 0 { v.borrow().mark_task_shared(); }
        // SAFETY: field `i` of the shell, within its size, a scalar so far: no object is released.
        unsafe {
            let slot = (o as *mut u8).add(slot_off) as *mut O;
            assert!(is_scalar(*slot), "a shell's field is set once");
            *slot = v.into_raw();
        }
    }
    /// The filled object.
    #[inline(always)]
    pub fn finish(self) -> Obj {
        self.0
    }
}

/// References kept until the holder is dropped: what it holds stays alive as long as it, and so does what that holds
/// through immutable edges (a held object has an owner besides the holder, so no code updates it in place), so both
/// are borrowed for the holder's lifetime. Each object is held once ([`Holder::hold`]).
#[derive(Default)]
pub struct Holder {
    held: std::cell::RefCell<rustc_hash::FxHashMap<usize, Obj>>,
}

impl Holder {
    /// `o`, held from now on (once, however often it is given).
    pub fn hold<'s>(&'s self, o: Ref<'_>) -> Ref<'s> {
        if !o.is_scalar() {
            self.held.borrow_mut().entry(o.0 as usize).or_insert_with(|| o.to_owned());
        }
        Ref(o.0, std::marker::PhantomData)
    }
    /// `o`, which the holder takes over (or drops, when it holds the object already).
    pub fn keep<'s>(&'s self, o: Obj) -> Ref<'s> {
        let r = o.0;
        if !is_scalar(r) {
            self.held.borrow_mut().entry(r as usize).or_insert(o);
        }
        Ref(r, std::marker::PhantomData)
    }
    /// Whether the holder holds `o`.
    pub fn holds(&self, o: Ref<'_>) -> bool {
        self.held.borrow().contains_key(&(o.0 as usize))
    }
    /// The held object at address `addr`, if the holder holds it.
    pub fn get(&self, addr: usize) -> Option<Ref<'_>> {
        self.held.borrow().get(&addr).map(|o| Ref(o.0, std::marker::PhantomData))
    }
    /// Release all held objects into an iterator (for deferred drop outside finalizers).
    pub fn drain_objects(&mut self) -> impl Iterator<Item = Obj> + '_ {
        self.held.get_mut().drain().map(|(_, o)| o)
    }
}

impl Obj {
    /// A new mutable cell (`ST.Ref`) of value `value`.
    pub fn new_cell(value: Obj) -> Obj {
        alloc_cell(REF, Some(value), Some(Obj::scalar(0)), 0, false)
    }
}

impl Ref<'_> {
    /// Set the unshared cell's value to `value` (`ST.Ref.set`); what it held was lent only as owned copies.
    pub fn set_cell(self, value: Obj) {
        self.set_local_ref(value);
    }
    /// A cell's context (`set_cell_context`).
    pub fn cell_context(self) -> usize {
        self.cell_context_atomic().map_or(ESCAPED_CONTEXT, |c| c.load(Ordering::Relaxed) & ESCAPED_CONTEXT)
    }
    /// Set a cell's context to `context`.
    pub fn set_cell_context(self, context: usize) {
        assert!(matches!(self.heap_tag(), Some(REF | THUNK)), "a cell");
        if let Some(c) = self.cell_context_atomic() {
            c.store(context | (c.load(Ordering::Relaxed) & !ESCAPED_CONTEXT), Ordering::Relaxed);
        }
    }
}

/// The types whose values include any external object: a host's handles stand for them ([`ExternalEntry::object_as`]).
pub trait Hosted {}
impl Hosted for crate::views::Expr {}
impl Hosted for crate::views::Level {}

impl ExternalEntry {
    /// The entry's object as a `T`, which it is: an external object.
    #[inline(always)]
    pub fn object_as<T: Hosted>(&self) -> Ref<'_, T> {
        Ref(self.ptr(), std::marker::PhantomData)
    }
}
