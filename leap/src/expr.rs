//! Hash-consed expressions in one store: an immutable base holding the
//! environment's terms (mapped from a snapshot) and a growable local part for
//! the terms made while elaborating, discarded after each declaration.
#![forbid(unsafe_code)]
pub(crate) mod syntax_value;
use crate::level::{self, Level, LevelStore, Levels};
use crate::name::Name;
use bytemuck::{Pod, Zeroable};
use num_bigint::BigUint;
use std::hash::BuildHasher;
use std::sync::{Arc, OnceLock, RwLock};
use std::sync::atomic::{AtomicU32, AtomicU64, AtomicUsize, Ordering};
use crate::shared::WriterIndex;

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Default, PartialOrd, Ord)]
pub struct Expr(pub u32);

/// Exact membership for a traversal of one expression DAG. Nearby node IDs share
/// a word, while sparse IDs from the base, persistent and local stores need no
/// storage for intervening ranges.
#[derive(Default)]
pub(crate) struct VisitedExprs(rustc_hash::FxHashMap<u32, u64>);

impl VisitedExprs {
    #[inline]
    pub(crate) fn insert(&mut self, Expr(id): Expr) -> bool {
        let word = self.0.entry(id >> 6).or_default();
        let mask = 1u64 << (id & 63);
        let fresh = *word & mask == 0;
        *word |= mask;
        fresh
    }

    #[inline]
    pub(crate) fn clear(&mut self) {
        self.0.clear();
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, serde::Serialize, serde::Deserialize)]
pub enum BI {
    Default,
    Implicit,
    StrictImplicit,
    Inst,
}

impl BI {
    pub fn code(self) -> u8 {
        self as u8
    }
    #[inline]
    pub fn of_code(c: u8) -> BI {
        match c {
            0 => BI::Default,
            1 => BI::Implicit,
            2 => BI::StrictImplicit,
            _ => BI::Inst,
        }
    }
    pub fn is_explicit(self) -> bool {
        self == BI::Default
    }
}

/// The view of a node.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum E {
    BVar(u32),
    FVar(u32),
    MVar(u32),
    Sort(Level),
    Const(Name, Levels),
    App(Expr, Expr),
    Lam(Name, BI, Expr, Expr),
    Pi(Name, BI, Expr, Expr),
    /// A let: name, type, value, body, and whether it is non-dependent.
    Let(Name, Expr, Expr, Expr, bool),
    /// A natural number literal that fits in 64 bits.
    Nat(u64),
    /// A larger natural number literal, an index into the store's big numbers.
    BigNat(u32),
    Str(u32),
    Proj(Name, ProjIndex, Expr),
    /// A term annotated with metadata, an index into the store's metadata maps.
    MData(KV, Expr),
}

/// A projection index, inline when it fits in a word and otherwise interned in `Exprs::bignats`.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum ProjIndex {
    Small(u32),
    Big(u32),
}

impl ProjIndex {
    #[inline]
    pub fn small(self) -> Option<u32> {
        match self {
            Self::Small(i) => Some(i),
            Self::Big(_) => None,
        }
    }
}

/// A metadata map: an index into [`Exprs::kvs`], whose entries keep the order they were given in.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct KV(pub u32);

/// Lean's `DataValue`.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub enum KVal {
    Str(Box<str>),
    Bool(bool),
    Name(Name),
    Nat(BigUint),
    Int(num_bigint::BigInt),
    Syntax(Arc<syntax_value::SyntaxValue>),
}

/// The snapshot form of a node. In local storage, an application's unused `c` and `d` cache its head and arity.
#[derive(Clone, Copy, Eq, Pod, Zeroable, Hash, Debug)]
#[repr(C)]
pub struct Node {
    pub tag: u32,
    pub a: u32,
    pub b: u32,
    pub c: u32,
    pub d: u32,
}

impl PartialEq for Node {
    /// Field by field, compared in three words.
    #[inline(always)]
    fn eq(&self, o: &Node) -> bool {
        let w = |n: &Node| (n.tag as u64 | (n.a as u64) << 32, n.b as u64 | (n.c as u64) << 32, n.d);
        w(self) == w(o)
    }
}

pub(crate) const T_BVAR: u32 = 0;
pub(crate) const T_FVAR: u32 = 1;
const T_MVAR: u32 = 2;
pub(crate) const T_SORT: u32 = 3;
pub(crate) const T_CONST: u32 = 4;
pub(crate) const T_APP: u32 = 5;
pub(crate) const T_LAM: u32 = 6;
pub(crate) const T_PI: u32 = 7;
pub(crate) const T_LET: u32 = 8;
const T_NAT: u32 = 9;
const T_BIGNAT: u32 = 10;
const T_STR: u32 = 11;
pub(crate) const T_PROJ: u32 = 12;
pub(crate) const T_MDATA: u32 = 13;

impl Node {
    #[inline]
    fn canonical(mut self) -> Self {
        if self.tag == T_APP { self.c = 0; self.d = 0; }
        self
    }

    #[inline(always)]
    pub fn of(e: E) -> Node {
        let n = |tag, a, b, c, d| Node { tag, a, b, c, d };
        match e {
            E::BVar(i) => n(T_BVAR, i, 0, 0, 0),
            E::FVar(i) => n(T_FVAR, i, 0, 0, 0),
            E::MVar(i) => n(T_MVAR, i, 0, 0, 0),
            E::Sort(l) => n(T_SORT, l.0, 0, 0, 0),
            E::Const(c, us) => n(T_CONST, c.0, us.0, 0, 0),
            E::App(f, a) => n(T_APP, f.0, a.0, 0, 0),
            E::Lam(x, bi, t, b) => n(T_LAM | (bi.code() as u32) << 8, x.0, t.0, b.0, 0),
            E::Pi(x, bi, t, b) => n(T_PI | (bi.code() as u32) << 8, x.0, t.0, b.0, 0),
            E::Let(x, t, v, b, nd) => n(T_LET | (nd as u32) << 8, x.0, t.0, v.0, b.0),
            E::Nat(k) => n(T_NAT, k as u32, (k >> 32) as u32, 0, 0),
            E::BigNat(i) => n(T_BIGNAT, i, 0, 0, 0),
            E::Str(i) => n(T_STR, i, 0, 0, 0),
            E::Proj(s, ProjIndex::Small(i), x) => n(T_PROJ, s.0, i, x.0, 0),
            E::Proj(s, ProjIndex::Big(i), x) => n(T_PROJ, s.0, i, x.0, 1),
            E::MData(kv, x) => n(T_MDATA, kv.0, x.0, 0, 0),
        }
    }
    #[inline]
    pub fn view(&self) -> E { NodeFields::view(self) }
}

/// Read the fields needed by a node operation directly in both representations.
trait NodeFields {
    fn tag(&self) -> u32;
    fn a(&self) -> u32;
    fn b(&self) -> u32;
    fn c(&self) -> u32;
    fn d(&self) -> u32;

    #[inline]
    fn same_term(&self, n: &Node) -> bool {
        self.tag() == n.tag && self.a() == n.a && self.b() == n.b
            && (n.tag == T_APP || (self.c() == n.c && self.d() == n.d))
    }

    #[inline(always)]
    fn same_app(&self, f: u32, a: u32) -> bool {
        self.tag() == T_APP && self.a() == f && self.b() == a
    }

    #[inline(always)]
    fn same_packed(&self, tag_a: u64, b_c: u64, d: u32) -> bool {
        let tag = tag_a as u32;
        self.tag() == tag
            && self.a() == (tag_a >> 32) as u32
            && self.b() == b_c as u32
            && (tag == T_APP || (self.c() == (b_c >> 32) as u32 && self.d() == d))
    }

    #[inline]
    fn application(&self) -> Option<(Expr, Expr)> {
        (self.tag() == T_APP).then(|| (Expr(self.a()), Expr(self.b())))
    }

    #[inline]
    fn view(&self) -> E {
        let bi = || BI::of_code((self.tag() >> 8) as u8);
        match self.tag() & 0xff {
            T_BVAR => E::BVar(self.a()),
            T_FVAR => E::FVar(self.a()),
            T_MVAR => E::MVar(self.a()),
            T_SORT => E::Sort(Level(self.a())),
            T_CONST => E::Const(Name(self.a()), Levels(self.b())),
            T_APP => E::App(Expr(self.a()), Expr(self.b())),
            T_LAM => E::Lam(Name(self.a()), bi(), Expr(self.b()), Expr(self.c())),
            T_PI => E::Pi(Name(self.a()), bi(), Expr(self.b()), Expr(self.c())),
            T_LET => E::Let(Name(self.a()), Expr(self.b()), Expr(self.c()), Expr(self.d()), (self.tag() >> 8) != 0),
            T_NAT => E::Nat(self.a() as u64 | (self.b() as u64) << 32),
            T_BIGNAT => E::BigNat(self.a()),
            T_STR => E::Str(self.a()),
            T_PROJ => {
                let index = if self.d() == 0 { ProjIndex::Small(self.b()) } else { ProjIndex::Big(self.b()) };
                E::Proj(Name(self.a()), index, Expr(self.c()))
            }
            T_MDATA => E::MData(KV(self.a()), Expr(self.b())),
            _ => unreachable!("bad node tag"),
        }
    }
}

impl NodeFields for Node {
    #[inline] fn tag(&self) -> u32 { self.tag }
    #[inline] fn a(&self) -> u32 { self.a }
    #[inline] fn b(&self) -> u32 { self.b }
    #[inline] fn c(&self) -> u32 { self.c }
    #[inline] fn d(&self) -> u32 { self.d }
}

/// Live terms need only a 16-bit tag: the opcode is in the low byte and binder
/// information in the next byte. All child IDs and cached spine fields stay full-width.
#[derive(Clone, Copy)]
#[repr(C, packed(2))]
struct StoredNode {
    tag: u16,
    a: u32,
    b: u32,
    c: u32,
    d: u32,
}

impl StoredNode {
    #[inline]
    fn pack(n: Node) -> Self {
        debug_assert!(u16::try_from(n.tag).is_ok());
        Self { tag: n.tag as u16, a: n.a, b: n.b, c: n.c, d: n.d }
    }

    #[inline]
    fn unpack(self) -> Node {
        Node { tag: u32::from(self.tag), a: self.a, b: self.b, c: self.c, d: self.d }
    }

    /// The hash of the node interned as this one: an application's without its cached spine.
    #[inline]
    fn hash(&self) -> u32 {
        let mut n = self.unpack();
        if n.tag == T_APP { (n.c, n.d) = (0, 0); }
        hash_node(&n)
    }
}

impl NodeFields for StoredNode {
    #[inline] fn tag(&self) -> u32 { u32::from(self.tag) }
    #[inline] fn a(&self) -> u32 { self.a }
    #[inline] fn b(&self) -> u32 { self.b }
    #[inline] fn c(&self) -> u32 { self.c }
    #[inline] fn d(&self) -> u32 { self.d }
}

pub const F_FVAR: u32 = 1;
pub const F_MVAR: u32 = 2;
pub const F_LMVAR: u32 = 4;
pub const F_LPARAM: u32 = 8;
pub const F_LET: u32 = 16;
pub const F_PROJ: u32 = 32;
pub const F_MDATA: u32 = 64;
const F_WIDE_PROJ: u32 = 128;
/// Saturated 24-bit loose bound variable range; sticky under binders so any value below this is exact.
pub const LBR_SATURATED: u32 = 0xff_ffff;

/// Cached data of a node: its hash and `(loose bvar range << 8) | flags`.
#[derive(Clone, Copy, PartialEq, Eq, Pod, Zeroable, Debug, Default)]
#[repr(C)]
pub struct Info {
    pub hash: u32,
    pub data: u32,
}

/// Flags and loose bound variable range used by expression traversals.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct Properties(u32);

impl Properties {
    pub fn lbr(self) -> u32 {
        self.0 >> 8
    }
    pub fn flags(self) -> u32 {
        self.0 & 0xff
    }
}

#[inline(always)]
fn hash_packed(tag_a: u64, b_c: u64, d: u32) -> u32 {
    let mut h: u64 = tag_a.wrapping_mul(0x9E37_79B9_7F4A_7C15);
    h ^= b_c;
    h = h.wrapping_mul(0xBF58_476D_1CE4_E5B9);
    h ^= h >> 31;
    h ^= d as u64;
    h = h.wrapping_mul(0x94D0_49BB_1331_11EB);
    h ^= h >> 29;
    (h >> 32) as u32
}

#[inline(always)]
fn hash_app(f: u32, a: u32) -> u32 {
    hash_packed(u64::from(T_APP) | (u64::from(f) << 32), u64::from(a), 0)
}

pub fn hash_node(n: &Node) -> u32 {
    hash_packed((n.tag as u64) | ((n.a as u64) << 32), (n.b as u64) | ((n.c as u64) << 32), n.d)
}

/// Linear probing over local node indices and hash fingerprints. Empty slots are zero; occupied slots hold
/// the one-based index below the hash bits outside the mask, the smallest power of two minus one that covers the
/// table. A hash's probe starts at its bits under the mask scaled to the table. Full equality resolves collisions.
#[derive(Clone)]
struct LocalTable {
    // One writer fills empty slots. An earlier reader has the same slab
    // and a shorter node slice, so the index check hides later insertions.
    // Publication synchronizes the initialized prefix. Relaxed accesses
    // suffice for slots past that prefix because readers never follow them.
    slots: Arc<[AtomicU32]>,
    len: usize,
    mask: u32,
    /// The number of bits under `mask`.
    bits: u32,
}

impl LocalTable {
    fn new() -> LocalTable {
        LocalTable::with_capacity(1 << 12)
    }
    fn with_capacity(cap: usize) -> LocalTable {
        let bits = cap.next_power_of_two().trailing_zeros();
        LocalTable { slots: (0..cap).map(|_| AtomicU32::new(0)).collect(), len: 0, mask: ((1u64 << bits) - 1) as u32, bits }
    }
    /// The slot where the probe for hash `h` starts.
    #[inline(always)]
    fn home(&self, h: u32) -> usize {
        let len = self.slots.len();
        if len == (self.mask as usize) + 1 {
            (h & self.mask) as usize
        } else {
            ((u64::from(h & self.mask) * len as u64) >> self.bits) as usize
        }
    }
    /// The local index of a node equal to `n`, or the slot where it would go.
    #[inline(always)]
    fn find(&self, h: u32, n: &Node, nodes: &[StoredNode]) -> Result<u32, usize> {
        let fingerprint = h & !self.mask;
        let len = self.slots.len();
        let mask = self.mask as usize;
        if len == mask + 1 {
            let mut i = (h & self.mask) as usize;
            loop {
                let s = self.slots[i].load(Ordering::Relaxed);
                if s == 0 {
                    return Err(i);
                }
                let id = (s ^ fingerprint).wrapping_sub(1) as usize;
                if id < nodes.len() && nodes[id].same_term(n) {
                    return Ok(id as u32);
                }
                i = (i + 1) & mask;
            }
        }
        let mut i = self.home(h);
        loop {
            let s = self.slots[i].load(Ordering::Relaxed);
            if s == 0 {
                return Err(i);
            }
            let id = (s ^ fingerprint).wrapping_sub(1) as usize;
            if id < nodes.len() && nodes[id].same_term(n) {
                return Ok(id as u32);
            }
            i += 1;
            if i == len { i = 0; }
        }
    }
    #[inline(always)]
    fn find_app(&self, h: u32, f: u32, a: u32, nodes: &[StoredNode]) -> Result<u32, usize> {
        let fingerprint = h & !self.mask;
        let len = self.slots.len();
        let mask = self.mask as usize;
        if len == mask + 1 {
            let mut i = (h & self.mask) as usize;
            loop {
                let s = self.slots[i].load(Ordering::Relaxed);
                if s == 0 {
                    return Err(i);
                }
                let id = (s ^ fingerprint).wrapping_sub(1) as usize;
                if id < nodes.len() && nodes[id].same_app(f, a) {
                    return Ok(id as u32);
                }
                i = (i + 1) & mask;
            }
        }
        let mut i = self.home(h);
        loop {
            let s = self.slots[i].load(Ordering::Relaxed);
            if s == 0 {
                return Err(i);
            }
            let id = (s ^ fingerprint).wrapping_sub(1) as usize;
            if id < nodes.len() && nodes[id].same_app(f, a) {
                return Ok(id as u32);
            }
            i += 1;
            if i == len { i = 0; }
        }
    }
    /// Record local index `idx` with hash `h` at the empty `slot` returned by `find`.
    #[inline]
    fn insert(&mut self, slot: usize, h: u32, idx: u32, entries: impl Iterator<Item = (u32, u32)>) {
        // Every slot packs `(idx + 1)` into the low bits covered by `self.mask` and the hash fingerprint above it.
        // When `App` nodes bypass `LocalTable`, `idx` can outgrow `self.mask` before `self.len * 2 > cap`; grow first
        // so `idx + 1` never spills into the fingerprint bits.
        if idx >= self.mask {
            let cap = ((idx as usize) + 2).next_power_of_two().max(self.slots.len() * 2);
            self.rebuild(cap, entries);
            return;
        }
        debug_assert!(idx < self.mask);
        self.slots[slot].store((idx + 1) | (h & !self.mask), Ordering::Relaxed);
        self.len += 1;
        // Large declarations keep the index at most 75% full, and grow it in steps of half its size or a third, so
        // that a declaration of tens of millions of terms commits at most half again the array it needs. The small
        // tables double and retain spare buckets for their frequent unsuccessful probes.
        let cap = self.slots.len();
        if cap < 1 << 25 {
            if self.len * 2 > cap { self.rebuild(if cap < 1 << 24 { cap * 2 } else { Self::step(cap) }, entries); }
        } else if self.len * 4 > cap * 3 {
            self.rebuild(Self::step(cap), entries);
        }
    }
    /// The capacity after `cap` past the doubling sizes: alternately half again a power of two and the next power.
    fn step(cap: usize) -> usize {
        if cap.is_power_of_two() { cap / 2 * 3 } else { cap / 3 * 4 }
    }
    /// Re-insert `(idx, hash)` entries into a table of `cap` slots.
    fn rebuild(&mut self, cap: usize, entries: impl Iterator<Item = (u32, u32)>) {
        if cap == self.slots.len() && let Some(slots) = Arc::get_mut(&mut self.slots) {
            for s in slots { *s.get_mut() = 0; }
            self.len = 0;
        } else {
            // Release the old index before allocating its replacement.
            drop(std::mem::take(&mut self.slots));
            *self = LocalTable::with_capacity(cap);
        }
        let mask = self.mask as usize;
        if cap == mask + 1 {
            for (idx, hash) in entries {
                debug_assert!(idx < self.mask);
                let mut i = (hash & self.mask) as usize;
                while self.slots[i].load(Ordering::Relaxed) != 0 {
                    i = (i + 1) & mask;
                }
                self.slots[i].store((idx + 1) | (hash & !self.mask), Ordering::Relaxed);
                self.len += 1;
            }
        } else {
            for (idx, hash) in entries {
                let mut i = self.home(hash);
                while self.slots[i].load(Ordering::Relaxed) != 0 {
                    i += 1;
                    if i == cap { i = 0; }
                }
                self.slots[i].store((idx + 1) | (hash & !self.mask), Ordering::Relaxed);
                self.len += 1;
            }
        }
    }
}

/// Immutable dependency nodes. All node reads borrow this owner, so releasing the
/// mapping between modules cannot overlap a borrow of its contents.
#[derive(Clone)]
pub struct BaseNodes {
    nodes: crate::name::MapPrefix<Node>,
}

pub(crate) use crate::name::release_mmap_pages;

impl BaseNodes {
    pub fn from_static(nodes: &'static [Node]) -> Self {
        Self { nodes: crate::name::MapPrefix::from_static(nodes) }
    }

    pub(crate) fn from_snapshot(image: Option<memmap2::Mmap>, prefix: Option<usize>) -> Self {
        match image {
            None => Self::from_static(&[]),
            Some(image) => Self { nodes: crate::name::MapPrefix::from_mmap(image, prefix) },
        }
    }

    pub(crate) fn release_pages(&mut self) {
        self.nodes.release_file_pages().expect("release dependency node pages");
    }
}

impl Default for BaseNodes {
    fn default() -> Self { Self::from_static(&[]) }
}

impl std::ops::Deref for BaseNodes {
    type Target = [Node];

    #[inline(always)]
    fn deref(&self) -> &[Node] {
        self.nodes.as_slice()
    }
}

/// The dependency terms and their lookup tables.
#[derive(Default)]
pub struct Base<'a> {
    pub nodes: BaseNodes,
    pub info: &'a [Info],
    pub properties: &'a [u16],
    /// Open-addressing index of `nodes` by hash, with fingerprints above `id + 1`, 0 empty.
    pub table: &'a [u32],
}

/// The first id of the persistent segment of levels, level lists, big numbers and strings: what
/// [`crate::env::Store::persist`] copies there outlives the declaration that made it. Persisted terms have ids
/// from `base + LOCAL_CAP`, after the declaration's own.
pub const PERSIST_BASE: u32 = 1 << 30;
/// The index range reserved for terms local to a declaration or the ingest of an environment.
pub const LOCAL_CAP: usize = 1 << 28;

type Slab<T> = crate::name::Slab<T, LOCAL_CAP>;
type PersistedSlab<T> = crate::name::PersistedSlab<T, LOCAL_CAP>;

const CHUNK_SLOTS: usize = 26;
type Chunks<T> = Arc<[OnceLock<Box<[OnceLock<T>]>>; CHUNK_SLOTS]>;

/// Append-only fixed-address arena allowing `&self` appends without invalidating `&T` references to earlier elements.
pub(crate) struct ChunkedArena<T, const BASE: usize = 64> {
    chunks: Chunks<T>,
    len: AtomicUsize,
}

impl<T, const BASE: usize> Default for ChunkedArena<T, BASE> {
    fn default() -> Self {
        Self::new()
    }
}

impl<T, const BASE: usize> ChunkedArena<T, BASE> {
    pub(crate) fn new() -> Self {
        const { assert!(BASE.is_power_of_two()) };
        Self {
            chunks: Arc::new([const { OnceLock::new() }; CHUNK_SLOTS]),
            len: AtomicUsize::new(0),
        }
    }
    #[inline]
    pub(crate) fn len(&self) -> usize {
        self.len.load(Ordering::Relaxed)
    }
    #[inline]
    fn chunk_pos(idx: usize) -> (usize, usize) {
        let shifted = idx + BASE;
        let c = (usize::BITS - 1 - shifted.leading_zeros()) as usize - BASE.trailing_zeros() as usize;
        let off = shifted - (BASE << c);
        (c, off)
    }
    pub(crate) fn push_shared(&self, val: T) -> usize {
        // Writers issue indices only after initializing the slot. The index
        // is the publication token, with each OnceLock guarding the value.
        let idx = self.len.fetch_add(1, Ordering::Relaxed);
        let (c, off) = Self::chunk_pos(idx);
        let chunk = self.chunks[c].get_or_init(|| {
            let cap = BASE << c;
            (0..cap).map(|_| OnceLock::new()).collect()
        });
        assert!(chunk[off].set(val).is_ok(), "arena slot already initialized");
        idx
    }
    #[inline]
    pub(crate) fn get(&self, idx: usize) -> &T {
        assert!(idx < self.len.load(Ordering::Relaxed), "persisted pool index out of bounds");
        Self::at(&self.chunks, idx)
    }
    #[inline]
    fn at(chunks: &Chunks<T>, idx: usize) -> &T {
        let (c, off) = Self::chunk_pos(idx);
        chunks[c].get().expect("arena chunk")[off].get().expect("arena slot")
    }
}

type LiteralIndex = hashbrown::HashTable<u32>;

/// Local and persistent literals have separate indices. Persisting a local
/// literal shadows its ID in the live store, but an older reader can still
/// find the same local ID in its own version.
#[derive(Clone)]
struct LocalLiterals<T> {
    values: Vec<T>,
    index: OnceLock<LiteralIndex>,
}

#[derive(Clone)]
struct PublishedPool<T> {
    local: Arc<LocalLiterals<T>>,
    limit: usize,
    persisted: Chunks<T>,
    len: usize,
    index: Arc<RwLock<LiteralIndex>>,
}

pub struct Pool<T> {
    local: Arc<LocalLiterals<T>>,
    inherited: Option<Box<PublishedPool<T>>>,
    persisted: ChunkedArena<T>,
    index: WriterIndex<LiteralIndex>,
    /// Whether a new value is added to the persistent segment ([`Exprs::persist_closed`]).
    persists_new: bool,
}

impl<T> Pool<T> {
    pub fn new(local: Vec<T>) -> Self {
        Self {
            local: Arc::new(LocalLiterals { values: local, index: OnceLock::new() }),
            inherited: None, persisted: ChunkedArena::new(), index: WriterIndex::default(), persists_new: false,
        }
    }

    fn publish(&self, limit: usize) -> PublishedPool<T> {
        assert!(self.inherited.is_none() && limit <= self.local.values.len());
        PublishedPool {
            local: self.local.clone(), limit,
            persisted: self.persisted.chunks.clone(), len: self.persisted.len(), index: self.index.publish(),
        }
    }

    /// The number of entries outside the persistent segment.
    pub fn len(&self) -> usize {
        self.inherited.as_ref().map_or(self.local.values.len(), |p| p.limit)
    }

    pub fn iter(&self) -> std::slice::Iter<'_, T> {
        self.local.values[..self.len()].iter()
    }

    fn persisted_base(&self) -> u32 {
        PERSIST_BASE + self.inherited.as_ref().map_or(0, |p| p.len as u32)
    }
}

impl<T: Clone> PublishedPool<T> {
    fn branch(&self) -> Pool<T> {
        Pool {
            local: self.local.clone(), inherited: Some(Box::new(self.clone())),
            persisted: ChunkedArena::new(), index: WriterIndex::default(), persists_new: true,
        }
    }
}

impl<T: Clone + Eq + std::hash::Hash> Pool<T> {
    fn local_id(&self, x: &T, hash: u64) -> Option<u32> {
        let values = &self.local.values;
        if values.is_empty() { return None; }
        let index = self.local.index.get_or_init(|| {
            let mut index = LiteralIndex::with_capacity(values.len());
            for (i, v) in values.iter().enumerate() {
                index.entry(rustc_hash::FxBuildHasher.hash_one(v), |&j| &values[j as usize] == v,
                    |&j| rustc_hash::FxBuildHasher.hash_one(&values[j as usize])).insert(i as u32);
            }
            index
        });
        index.find(hash, |&i| (i as usize) < self.len() && &values[i as usize] == x).copied()
    }

    fn persisted_id(&self, x: &T, hash: u64) -> Option<u32> {
        if let Some(p) = &self.inherited
            && let Some(&i) = p.index.read().unwrap().find(hash, |&i| {
                (i as usize) < p.len && ChunkedArena::<T>::at(&p.persisted, i as usize) == x
            })
        {
            return Some(PERSIST_BASE + i);
        }
        self.index.read(|ix| ix.find(hash, |&i| self.persisted.get(i as usize) == x).copied())
            .map(|i| self.persisted_base() + i)
    }

    /// The index of `x`, added if it is new.
    pub fn intern(&mut self, x: T) -> u32 {
        let hash = rustc_hash::FxBuildHasher.hash_one(&x);
        if let Some(i) = self.persisted_id(&x, hash).or_else(|| self.local_id(&x, hash)) {
            return i;
        }
        if self.persists_new {
            return self.append_persisted(x, hash);
        }
        let local = Arc::make_mut(&mut self.local);
        let id = local.values.len() as u32;
        local.values.push(x);
        if let Some(ix) = local.index.get_mut() {
            ix.insert_unique(hash, id, |&j| rustc_hash::FxBuildHasher.hash_one(&local.values[j as usize]));
        }
        id
    }

    pub fn truncate(&mut self, n: usize) {
        if n >= self.len() { return; }
        assert!(self.inherited.is_none(), "truncating inherited literals");
        let local = Arc::make_mut(&mut self.local);
        if let Some(index) = local.index.get_mut() {
            for (i, x) in local.values.iter().enumerate().skip(n) {
                if let Ok(entry) = index.find_entry(rustc_hash::FxBuildHasher.hash_one(x), |&j| j == i as u32) {
                    entry.remove();
                }
            }
        }
        local.values.truncate(n);
    }

    fn append_persisted(&self, x: T, hash: u64) -> u32 {
        let i = self.persisted.push_shared(x) as u32;
        self.index.write(|ix| {
            ix.insert_unique(hash, i, |&j| rustc_hash::FxBuildHasher.hash_one(self.persisted.get(j as usize)));
        });
        self.persisted_base() + i
    }

    /// Intern `x` into the persistent segment through `&self`.
    pub(crate) fn persist_shared(&self, x: T) -> u32 {
        let hash = rustc_hash::FxBuildHasher.hash_one(&x);
        self.persisted_id(&x, hash).unwrap_or_else(|| self.append_persisted(x, hash))
    }
}

impl<T> std::ops::Index<usize> for Pool<T> {
    type Output = T;
    fn index(&self, i: usize) -> &T {
        if i < PERSIST_BASE as usize {
            return &self.local.values[..self.len()][i];
        }
        if let Some(p) = &self.inherited && i - (PERSIST_BASE as usize) < p.len {
            return ChunkedArena::<T>::at(&p.persisted, i - PERSIST_BASE as usize);
        }
        self.persisted.get(i - self.persisted_base() as usize)
    }
}

impl<'a, T> IntoIterator for &'a Pool<T> {
    type Item = &'a T;
    type IntoIter = std::slice::Iter<'a, T>;
    fn into_iter(self) -> Self::IntoIter { self.iter() }
}

/// The expressions available to a reader at publication. Persistent IDs keep the same meaning
/// while the writer elaborates later declarations.
pub(crate) struct PublishedExpressions {
    base: BaseNodes,
    base_info: &'static [Info],
    base_properties: &'static [u16],
    base_table: &'static [u32],
    base_limits: [u32; 5],
    inherited: ExprPrefix,
    bignats: PublishedPool<BigUint>,
    strs: PublishedPool<Box<str>>,
    kvs: PublishedPool<Box<[(Name, KVal)]>>,
}

/// Two immutable ranges in the writer's slab. The reader fills in the
/// remaining IDs with its private declaration scratch and its own lasting terms.
struct Segment<T: Copy> {
    local: crate::name::MapPrefix<T>,
    persisted: PersistedSlab<T>,
}

impl<T: Copy> Segment<T> {
    fn new(slab: &Slab<T>, checkpoint: usize) -> Self {
        Self { local: slab.publish_prefix(checkpoint), persisted: slab.persisted_prefix() }
    }

    fn get(&self, index: usize) -> Option<&T> {
        if index < LOCAL_CAP {
            self.local.as_slice().get(index)
        } else {
            self.persisted.as_slice().get(index - LOCAL_CAP)
        }
    }

    // A reader resolves a store ID against two immutable ranges and
    // two private ones. Keep that selection out of the owner's inlined
    // expression and property loads.
    #[inline]
    fn read<'a>(&'a self, own: &'a Slab<T>, index: usize) -> &'a T {
        if let Some(item) = self.get(index) {
            item
        } else if index < LOCAL_CAP {
            own.at(index - self.local.as_slice().len())
        } else {
            own.at(index - self.persisted.as_slice().len())
        }
    }
}

struct ExprPrefix {
    nodes: Segment<StoredNode>,
    properties: Segment<u32>,
    checkpoint_index: Option<Arc<LocalTable>>,
    zygote: Option<Arc<RunDirectory>>,
    index: RunDirectory,
}

impl ExprPrefix {
    fn find(&self, base: u32, h: u32, n: &Node) -> Option<Expr> {
        if let Some(index) = &self.checkpoint_index
            && let Ok(i) = index.find(h, n, self.nodes.local.as_slice())
        {
            return Some(Expr(base + i));
        }
        let nodes = self.nodes.persisted.as_slice();
        let i = self.zygote.as_ref().and_then(|z| z.find(h, n, nodes))
            .or_else(|| self.index.find(h, n, nodes))?;
        Some(Expr(base + LOCAL_CAP as u32 + i))
    }
}

#[derive(Default)]
pub(crate) struct ExprBuffers(Option<(Slab<StoredNode>, Slab<u32>)>);

impl Exprs {
    pub(crate) fn into_buffers(self) -> ExprBuffers {
        ExprBuffers(Some((self.nodes, self.properties)))
    }
}

impl PublishedExpressions {
    pub(crate) fn at(&self, expr: Expr) -> Option<(Node, Properties)> {
        let index = expr.0 as usize;
        if let Some(&node) = self.base.get(index) {
            let short = self.base_properties[index];
            let properties = if short == u16::MAX { self.base_info[index].data } else { u32::from(short) };
            return Some((node, Properties(properties)));
        }
        let index = index - self.base.len();
        let node = self.inherited.nodes.get(index)?.unpack();
        let properties = *self.inherited.properties.get(index)?;
        Some((node, Properties(properties)))
    }

    pub(crate) fn branch(self, buffers: ExprBuffers) -> Exprs {
        let base = Base {
            nodes: self.base, info: self.base_info, properties: self.base_properties, table: self.base_table,
        };
        let mut ex = Exprs::from_parts(base, self.bignats.branch(), self.strs.branch(), self.kvs.branch(),
            Some(Box::new(self.inherited)), buffers);
        ex.base_limits = self.base_limits;
        ex.persist_closed();
        ex
    }
}

/// 32-byte inline-key entry for non-`App` interning front cache.
#[derive(Clone, Copy, Default)]
#[repr(C)]
struct FrontEntry {
    tag_a: u64,
    b_c: u64,
    d: u32,
    res: u32,
    epoch: u32,
    _pad: u32,
}

const FRONT_MIN_BITS: u32 = 10;
const APP_TABLE_MIN_BITS: u32 = 11;
const APP_TABLE_CACHE_MIN_BITS: u32 = 14;
const APP_TABLE_MAX_BITS: u32 = 16;

enum NodeRef<'a> {
    Base(&'a Node),
    Stored(&'a StoredNode),
}

pub struct Exprs {
    base_nodes: BaseNodes,
    base_info: &'static [Info],
    base_properties: &'static [u16],
    base_table: &'static [u32],
    base_id_mask: u32,
    nodes: Slab<StoredNode>,
    properties: Slab<u32>,
    local: LocalTable,
    local_hashes: Vec<u32>,
    /// Generation-tagged slots `[f, a, result, gen]` for interning applications, bounded by
    /// `1 << APP_TABLE_MAX_BITS` slots. In exact mode this is the only index of local applications.
    /// Once the largest table passes half full or terms become lasting, spill into `local` and
    /// use the same storage as a two-way cache. A rewind with no checkpoint restores exact mode.
    app_table: Box<[[u32; 4]]>,
    app_table_shift: u32,
    app_table_len: usize,
    app_table_gen: u32,
    app_table_exact: bool,
    /// The index of the persisted terms: all of them, or in a lane those it persisted itself (`zygote_index`).
    pindex: std::cell::RefCell<PersistedIndex>,
    /// The checkpoint does not change across declarations. Build its immutable index
    /// on the first publication and reuse it across all readers.
    checkpoint_index: std::cell::OnceCell<Arc<LocalTable>>,
    prefix: Option<Box<ExprPrefix>>,
    local_start: u32,
    private_persist_start: u32,
    /// In a lane, the index of the terms the zygote had persisted when it forked the lane: read, never written, so
    /// the lane does not copy its pages ([`Exprs::layer_for_lane`]).
    zygote_index: Option<Arc<RunDirectory>>,
    /// Direct-mapped inline-key cache in front of both tables for non-`App` nodes: zero `StoredNode`/`BaseNodes`
    /// reads on hit. Starts at `1 << FRONT_MIN_BITS` entries (8 KiB) and grows fourfold up to `1 << FRONT_BITS` (256 KiB).
    bvar_cache: [u32; 64],
    front: Box<[FrontEntry]>,
    /// The shift of a hash that leaves its front slot: 32 minus the front's bits.
    front_shift: u32,
    front_misses: usize,
    front_gen: u32,
    /// Results of instantiating one bound variable, by body and value (see [`Exprs::inst1_get`]): grown fourfold
    /// whenever it is half full.
    inst1: Box<[[u32; 4]]>,
    inst1_shift: u32,
    inst1_puts: usize,
    inst1_gen: u32,
    pub bignats: Pool<BigUint>,
    pub strs: Pool<Box<str>>,
    /// The metadata maps (of the environment's terms, the compiler's `borrowed` annotations).
    pub kvs: Pool<Box<[(Name, KVal)]>>,
    base_len: u32,
    /// All non-base IDs on the owner address its slab directly. A reader
    /// splits both segments between the published prefix and its private
    /// suffix, so its direct interval is empty.
    direct_start: u32,
    /// Counts of the names, levels, level lists, big numbers and strings the
    /// base can mention: a node mentioning a later one is not in the base.
    pub base_limits: [u32; 5],
    checkpoint: (usize, usize, usize, usize),
    /// The persisted terms the current declaration has counted as made: those it persisted and those it used by
    /// interning. Its first use of any other persisted term (made by an earlier declaration, the zygote, a module the
    /// lane elaborated before, or by decoding an imported constant) counts as making it, as it would have made the
    /// term had it not been persisted: what a declaration counts does not depend on what its process did before
    /// (ideas/heartbeats.md, rule 6).
    owned: Vec<u64>,
    /// The words of `owned` with a bit set, to clear.
    owned_words: Vec<u32>,
    /// Whether a closed node (no free variable or metavariable, all its parts lasting) is made in the persistent
    /// segment ([`Exprs::persist_closed`]).
    closed_persisted: bool,
    /// Whether `local` may contain a closed term (made before `persist_closed` or before the checkpoint).
    local_has_closed: bool,
}

impl Exprs {
    /// The structure census's bytes of a stored node: the node and its properties.
    pub fn census_node_bytes() -> usize { std::mem::size_of::<StoredNode>() + 4 }

    pub fn new(base: Base<'static>, bignats: Vec<BigUint>, strs: Vec<Box<str>>, kvs: Vec<Box<[(Name, KVal)]>>) -> Exprs {
        Exprs::from_parts(base, Pool::new(bignats), Pool::new(strs), Pool::new(kvs), None, ExprBuffers::default())
    }

    fn from_parts(base: Base<'static>, bignats: Pool<BigUint>, strs: Pool<Box<str>>, kvs: Pool<Box<[(Name, KVal)]>>, prefix: Option<Box<ExprPrefix>>, buffers: ExprBuffers) -> Exprs {
        assert_eq!(base.nodes.len(), base.info.len(), "a base with a node count unlike its info count");
        assert_eq!(base.nodes.len(), base.properties.len());
        let base_len = u32::try_from(base.nodes.len()).expect("the base fits in an expression ID");
        let first_persisted = base_len.checked_add(LOCAL_CAP as u32).expect("space for local expression IDs");
        // Keep the rest of the expression ID space available. The reservation and backing file are sparse.
        let local_start = base_len + prefix.as_ref().map_or(0, |p| p.nodes.local.as_slice().len() as u32);
        let private_persist_start = first_persisted + prefix.as_ref().map_or(0, |p| p.nodes.persisted.as_slice().len() as u32);
        let persistent_capacity = (EXPR_ID_END - private_persist_start) as usize;
        assert!(persistent_capacity > 0, "space for persistent expression IDs");
        let (nodes, properties) = match buffers.0 {
            Some((nodes, properties)) => (nodes.recycle(persistent_capacity), properties.recycle(persistent_capacity)),
            None => (Slab::new(persistent_capacity), Slab::new(persistent_capacity)),
        };
        let mut e = Exprs {
            base_nodes: base.nodes,
            direct_start: if prefix.is_some() { EXPR_ID_END } else { base_len },
            base_info: base.info,
            base_properties: base.properties,
            base_table: base.table,
            base_id_mask: index_mask(base_len),
            nodes,
            properties,
            local: LocalTable::new(),
            local_hashes: Vec::new(),
            app_table: vec![[0; 4]; 1 << APP_TABLE_MIN_BITS].into_boxed_slice(),
            app_table_shift: 32 - APP_TABLE_MIN_BITS,
            app_table_len: 0,
            app_table_gen: 1,
            app_table_exact: true,
            pindex: Default::default(),
            checkpoint_index: Default::default(),
            prefix, local_start, private_persist_start,
            zygote_index: None,
            bvar_cache: [u32::MAX; 64],
            front: vec![FrontEntry::default(); 1 << FRONT_MIN_BITS].into_boxed_slice(),
            front_shift: 32 - FRONT_MIN_BITS,
            front_misses: 0,
            front_gen: 1,
            inst1: vec![[0; 4]; 1 << CACHE_MIN_BITS].into_boxed_slice(),
            inst1_shift: 64 - CACHE_MIN_BITS,
            inst1_puts: 0,
            inst1_gen: 1,
            bignats, strs, kvs,
            base_len,
            base_limits: [u32::MAX; 5],
            checkpoint: (0, 0, 0, 0),
            owned: Vec::new(),
            owned_words: Vec::new(),
            closed_persisted: false,
            local_has_closed: false,
        };
        e.checkpoint = (0, e.bignats.len(), e.strs.len(), e.kvs.len());
        e
    }
    #[inline(always)]
    fn lookup(&self, e: Expr) -> NodeRef<'_> {
        if let Some(index) = e.0.checked_sub(self.direct_start) {
            NodeRef::Stored(self.nodes.at(index as usize))
        } else if let Some(node) = self.base_nodes.get(e.0 as usize) {
            NodeRef::Base(node)
        } else {
            NodeRef::Stored(self.branch_node(e))
        }
    }

    #[inline(never)]
    fn branch_node(&self, e: Expr) -> &StoredNode {
        self.prefix.as_ref().unwrap().nodes.read(&self.nodes, (e.0 - self.base_len) as usize)
    }

    #[inline(always)]
    pub fn node(&self, e: Expr) -> Node {
        match self.lookup(e) {
            NodeRef::Base(n) => *n,
            NodeRef::Stored(n) => n.unpack(),
        }
    }
    #[inline(always)]
    pub fn get(&self, e: Expr) -> E {
        match self.lookup(e) {
            NodeRef::Base(n) => n.view(),
            NodeRef::Stored(n) => n.view(),
        }
    }
    #[inline]
    pub(crate) fn app_children(&self, e: Expr) -> Option<(Expr, Expr)> {
        match self.lookup(e) {
            NodeRef::Base(n) => n.application(),
            NodeRef::Stored(n) => n.application(),
        }
    }
    #[inline]
    pub(crate) fn const_name(&self, e: Expr) -> Option<Name> {
        match self.lookup(e) {
            NodeRef::Base(n) => (n.tag == T_CONST).then(|| Name(n.a)),
            NodeRef::Stored(n) => (u32::from(n.tag) == T_CONST).then(|| Name(n.a)),
        }
    }
    #[inline(always)]
    pub fn properties(&self, e: Expr) -> Properties {
        if let Some(index) = e.0.checked_sub(self.direct_start) {
            Properties(*self.properties.at(index as usize))
        } else if let Some(&short) = self.base_properties.get(e.0 as usize)
            && short != u16::MAX
        {
            Properties(u32::from(short))
        } else {
            self.other_properties(e)
        }
    }

    #[inline(never)]
    fn other_properties(&self, e: Expr) -> Properties {
        if let Some(info) = self.base_info.get(e.0 as usize) {
            Properties(info.data)
        } else {
            let prefix = self.prefix.as_ref().unwrap();
            Properties(*prefix.properties.read(&self.properties, (e.0 - self.base_len) as usize))
        }
    }
    /// The instantiation of `e`'s loose bound variable 0 by `v` made earlier in the declaration, if remembered, as the
    /// same `let` and β-redexes are reduced again and again. The memo is exact (linear probing), so that whether a
    /// traversal runs depends on the declaration's terms alone, not on term numbering or earlier declarations
    /// (ideas/heartbeats.md, rule 6); a probe is a traversal's visit of the root.
    #[inline]
    pub fn inst1_get(&self, e: Expr, v: Expr) -> Option<Expr> {
        crate::units::unit(crate::units::Path::Traverse);
        let mask = self.inst1.len() - 1;
        let mut i = self.inst1_slot(e, v);
        loop {
            let [a, b, r, g] = self.inst1[i];
            if g != self.inst1_gen {
                return None;
            }
            if a == e.0 && b == v.0 {
                return Some(Expr(r));
            }
            i = (i + 1) & mask;
        }
    }
    #[inline]
    pub fn inst1_put(&mut self, e: Expr, v: Expr, r: Expr) {
        // At most half full: a miss scans few slots.
        if (self.inst1_puts + 1) * 2 > self.inst1.len() {
            self.grow_inst1();
        }
        if self.inst1_insert([e.0, v.0, r.0]) {
            self.inst1_puts += 1;
        }
    }
    /// Whether the entry was new.
    #[inline]
    fn inst1_insert(&mut self, [e, v, r]: [u32; 3]) -> bool {
        let mask = self.inst1.len() - 1;
        let mut i = self.inst1_slot(Expr(e), Expr(v));
        loop {
            let [a, b, _, g] = self.inst1[i];
            if g != self.inst1_gen || (a == e && b == v) {
                self.inst1[i] = [e, v, r, self.inst1_gen];
                return g != self.inst1_gen;
            }
            i = (i + 1) & mask;
        }
    }
    #[inline(never)]
    fn grow_inst1(&mut self) {
        let bits = 64 - self.inst1_shift;
        let bits = bits + if bits < CACHE_KEEP_BITS { 2 } else { 1 };
        let old = std::mem::replace(&mut self.inst1, vec![[0; 4]; 1 << bits].into_boxed_slice());
        self.inst1_shift = 64 - bits;
        let generation = self.inst1_gen;
        self.inst1_gen = 1;
        for [a, b, r, g] in old.iter().copied() {
            if g == generation {
                self.inst1_insert([a, b, r]);
            }
        }
    }
    #[inline]
    fn inst1_slot(&self, e: Expr, v: Expr) -> usize {
        ((e.0 as u64 | (v.0 as u64) << 32).wrapping_mul(0x9E37_79B9_7F4A_7C15) >> self.inst1_shift) as usize
    }
    /// Cache an application's head and argument count in its otherwise unused fields.
    #[inline]
    fn cache_spine(&self, mut n: Node) -> Node {
        if n.tag == T_APP {
            let (h, k) = self.app_head(Expr(n.a));
            n.c = h.0;
            n.d = k + 1;
        }
        n
    }
    /// The head of `e` and its number of arguments.
    #[inline(always)]
    pub fn app_head(&self, e: Expr) -> (Expr, u32) {
        match self.lookup(e) {
            NodeRef::Stored(n) if u32::from(n.tag) == T_APP => (Expr(n.c), n.d),
            NodeRef::Stored(_) => (e, 0),
            NodeRef::Base(n) => self.base_app_head(e, n),
        }
    }

    // Children of a dependency node stay in the same segment.
    #[inline(never)]
    fn base_app_head<'a>(&'a self, mut e: Expr, mut n: &'a Node) -> (Expr, u32) {
        let mut k = 0;
        while let Some((f, _)) = n.application() {
            e = f;
            n = &self.base_nodes[f.0 as usize];
            k += 1;
        }
        (e, k)
    }

    pub(crate) fn publish(&self) -> PublishedExpressions {
        assert!(self.prefix.is_none(), "only the command owner publishes expressions");
        let (checkpoint, b, s, k) = self.checkpoint;
        let checkpoint_index = (checkpoint != 0).then(|| self.checkpoint_index.get_or_init(|| {
            let mut table = LocalTable::new();
            table.rebuild(((checkpoint + 1) * 2).next_power_of_two(),
                self.local_hashes[..checkpoint].iter().enumerate().map(|(i, &h)| (i as u32, h)));
            Arc::new(table)
        }).clone());
        PublishedExpressions {
            base: self.base_nodes.clone(), base_info: self.base_info, base_properties: self.base_properties,
            base_table: self.base_table, base_limits: self.base_limits,
            inherited: ExprPrefix {
                nodes: Segment::new(&self.nodes, checkpoint),
                properties: Segment::new(&self.properties, checkpoint),
                checkpoint_index, zygote: self.zygote_index.clone(), index: self.pindex.borrow().runs.clone(),
            },
            bignats: self.bignats.publish(b), strs: self.strs.publish(s), kvs: self.kvs.publish(k),
        }
    }

    /// The number of terms in the persistent segment.
    pub fn persisted_len(&self) -> usize {
        (self.private_persist_start - self.persist_start()) as usize + self.nodes.plen()
    }
    /// Whether `e` outlives the declaration: it is in the environment, made before the checkpoint, or persisted.
    pub fn is_lasting(&self, e: Expr) -> bool {
        e.0 < self.local_start + self.checkpoint.0 as u32 || e.0 >= self.persist_start()
    }
    /// Whether an ID still names the same term on the next command. A reader
    /// keeps its own persistent segment only until it returns this version.
    #[inline]
    pub(crate) fn is_stable(&self, e: Expr) -> bool {
        if self.prefix.is_some() {
            e.0 < self.local_start || (e.0 >= self.persist_start() && e.0 < self.private_persist_start)
        } else {
            self.is_lasting(e)
        }
    }

    /// Whether `e` was made before the checkpoint (by the environment or before the declarations).
    pub fn is_before_checkpoint(&self, e: Expr) -> bool {
        e.0 < self.local_start + self.checkpoint.0 as u32
    }
    pub fn len(&self) -> usize {
        self.local_start as usize + self.nodes.len()
    }
    /// The size of the base's table.
    pub fn base_table_len(&self) -> usize {
        self.base_table.len()
    }
    fn local_segments(&self) -> impl Iterator<Item = (&[StoredNode], &[u32])> {
        self.prefix.as_ref().map(|p| (p.nodes.local.as_slice(), p.properties.local.as_slice()))
            .into_iter().chain(std::iter::once((self.nodes.local(), self.properties.local())))
    }

    /// Write canonical snapshot nodes in id order, excluding application spine caches.
    pub fn write_nodes(&self, out: &mut impl std::io::Write) -> std::io::Result<()> {
        out.write_all(bytemuck::cast_slice(&self.base_nodes))?;
        let mut buffer = Vec::with_capacity(4096);
        for chunk in self.local_segments().flat_map(|(nodes, _)| nodes.chunks(4096)) {
            buffer.clear();
            buffer.extend(chunk.iter().map(|n| n.unpack().canonical()));
            out.write_all(bytemuck::cast_slice(&buffer))?;
        }
        Ok(())
    }
    /// Write the base's info followed by the local hashes and properties in term-ID order.
    pub fn write_info(&self, out: &mut impl std::io::Write) -> std::io::Result<()> {
        out.write_all(bytemuck::cast_slice(self.base_info))?;
        let mut buffer = Vec::with_capacity(4096);
        for (nodes, properties) in self.local_segments().flat_map(|(nodes, props)| nodes.chunks(4096).zip(props.chunks(4096))) {
            buffer.clear();
            buffer.extend(nodes.iter().zip(properties).map(|(node, &data)| Info { hash: node.hash(), data }));
            out.write_all(bytemuck::cast_slice(&buffer))?;
        }
        Ok(())
    }
    /// The hashes of the local terms, in ID order.
    pub fn local_hashes(&self) -> impl Iterator<Item = u32> + '_ {
        self.local_segments().flat_map(|(nodes, _)| nodes.iter().map(StoredNode::hash))
    }
    pub fn snapshot_table(&self) -> Vec<u32> {
        let hashes = self.base_info.iter().map(|info| info.hash).chain(self.local_hashes());
        build_table(self.len(), hashes)
    }
    pub fn local_len(&self) -> usize {
        (self.local_start - self.base_len) as usize + self.nodes.len()
    }
    pub fn is_base(&self, e: Expr) -> bool {
        e.0 < self.base_len
    }
    pub(crate) fn is_persisted(&self, e: Expr) -> bool {
        e.0 >= self.persist_start()
    }
    #[inline]
    pub fn lbr(&self, e: Expr) -> u32 {
        self.properties(e).lbr()
    }
    #[inline]
    pub fn flags(&self, e: Expr) -> u32 {
        self.properties(e).flags()
    }
    pub fn has_wide_projection(&self, e: Expr) -> bool {
        self.flags(e) & F_WIDE_PROJ != 0
    }
    pub fn has_fvar(&self, e: Expr) -> bool {
        self.flags(e) & F_FVAR != 0
    }
    pub fn has_mvar(&self, e: Expr) -> bool {
        self.flags(e) & F_MVAR != 0
    }
    pub fn has_lmvar(&self, e: Expr) -> bool {
        self.flags(e) & F_LMVAR != 0
    }
    pub fn has_any_mvar(&self, e: Expr) -> bool {
        self.flags(e) & (F_MVAR | F_LMVAR) != 0
    }
    pub fn has_lparam(&self, e: Expr) -> bool {
        self.flags(e) & F_LPARAM != 0
    }
    pub fn closed(&self, e: Expr) -> bool {
        self.lbr(e) == 0
    }

    /// The cached data of a node from its children's.
    fn compute_properties(&self, lv: &LevelStore, n: &Node) -> u32 {
        let lflags = |f: u8| {
            (if f & level::HAS_MVAR != 0 { F_LMVAR } else { 0 }) | (if f & level::HAS_PARAM != 0 { F_LPARAM } else { 0 })
        };
        let under = |r: u32| if r >= LBR_SATURATED { LBR_SATURATED } else { r.saturating_sub(1) };
        let (lbr, flags) = match n.view() {
            E::BVar(i) => (i.saturating_add(1), 0),
            E::FVar(_) => (0, F_FVAR),
            E::MVar(_) => (0, F_MVAR),
            E::Sort(l) => (0, lflags(lv.flags(l))),
            E::Const(_, us) => (0, lflags(lv.list_flags(us))),
            E::App(f, a) => {
                let (x, y) = (self.properties(f), self.properties(a));
                (x.lbr().max(y.lbr()), x.flags() | y.flags())
            }
            E::Lam(_, _, t, b) | E::Pi(_, _, t, b) => {
                let (x, y) = (self.properties(t), self.properties(b));
                (x.lbr().max(under(y.lbr())), x.flags() | y.flags())
            }
            E::Let(_, t, v, b, _) => {
                let (x, y, z) = (self.properties(t), self.properties(v), self.properties(b));
                (x.lbr().max(y.lbr()).max(under(z.lbr())), x.flags() | y.flags() | z.flags() | F_LET)
            }
            E::Nat(_) | E::BigNat(_) | E::Str(_) => (0, 0),
            E::Proj(_, index, x) => {
                let x = self.properties(x);
                let index_flags = if matches!(index, ProjIndex::Big(_)) { F_WIDE_PROJ } else { 0 };
                (x.lbr(), x.flags() | F_PROJ | index_flags)
            }
            E::MData(_, x) => {
                let x = self.properties(x);
                (x.lbr(), x.flags() | F_MDATA)
            }
        };
        (lbr.min(LBR_SATURATED) << 8) | flags
    }

    fn base_find(&self, n: &Node, h: u32) -> Option<Expr> {
        let t = self.base_table;
        if t.is_empty() {
            return None;
        }
        let mask = t.len() - 1;
        let fingerprint = h & !self.base_id_mask;
        let mut i = h as usize & mask;
        loop {
            let s = t[i];
            if s == 0 {
                return None;
            }
            // A different fingerprint decodes beyond the base, so the node's bound check rejects it.
            let id = (s ^ fingerprint).wrapping_sub(1) as usize;
            if id < self.base_nodes.len() && self.base_nodes[id] == *n {
                return Some(Expr(id as u32));
            }
            i = (i + 1) & mask;
        }
    }

    fn base_find_app(&self, f: u32, a: u32, h: u32) -> Option<Expr> {
        let t = self.base_table;
        if t.is_empty() {
            return None;
        }
        let mask = t.len() - 1;
        let fingerprint = h & !self.base_id_mask;
        let mut i = h as usize & mask;
        loop {
            let s = t[i];
            if s == 0 {
                return None;
            }
            let id = (s ^ fingerprint).wrapping_sub(1) as usize;
            if id < self.base_nodes.len() && self.base_nodes[id].same_app(f, a) {
                return Some(Expr(id as u32));
            }
            i = (i + 1) & mask;
        }
    }

    /// A node with a private child cannot occur in the published index,
    /// even if the child has been persisted by this reader.
    fn may_be_inherited(&self, lv: &LevelStore, n: &Node) -> bool {
        let shared = |x| self.is_stable(Expr(x));
        match n.tag & 0xff {
            T_SORT => lv.is_stable(crate::level::Level(n.a)),
            T_CONST => lv.list_is_stable(crate::level::Levels(n.b)),
            T_APP => shared(n.a) && shared(n.b),
            T_LAM | T_PI => shared(n.b) && shared(n.c),
            T_LET => shared(n.b) && shared(n.c) && shared(n.d),
            T_PROJ => shared(n.c),
            T_MDATA => shared(n.b),
            _ => true,
        }
    }

    /// Whether `n` can be a node of the base (all its parts are).
    #[inline]
    fn may_be_base(&self, n: &Node) -> bool {
        let b = self.base_len;
        let [names, levels, lists, nats, strs] = self.base_limits;
        match n.tag & 0xff {
            T_BVAR | T_NAT => true,
            T_FVAR | T_MVAR => false,
            T_SORT => n.a < levels,
            T_CONST => n.a < names && n.b < lists,
            T_APP => n.a < b && n.b < b,
            T_LAM | T_PI => n.a < names && n.b < b && n.c < b,
            T_LET => n.a < names && n.b < b && n.c < b && n.d < b,
            T_BIGNAT => n.a < nats,
            T_STR => n.a < strs,
            T_PROJ => n.a < names && n.c < b && (n.d == 0 || n.b < nats),
            T_MDATA => false,
            _ => true,
        }
    }

    /// Look up a free variable node without interning it (free variables are always local).
    #[inline]
    pub fn find_fvar(&self, id: u32) -> Option<Expr> {
        let n = Node::of(E::FVar(id));
        let (tag_a, b_c) = (u64::from(n.tag) | (u64::from(n.a) << 32), u64::from(n.b) | (u64::from(n.c) << 32));
        let h = hash_packed(tag_a, b_c, n.d);
        let entry = self.front[(h >> self.front_shift) as usize];
        if entry.epoch == self.front_gen && entry.tag_a == tag_a && entry.b_c == b_c && entry.d == n.d {
            return Some(Expr(entry.res));
        }
        self.local.find(h, &n, self.nodes.local()).ok().map(|idx| Expr(self.local_start + idx))
            .or_else(|| self.prefix.as_ref()?.find(self.base_len, h, &n))
    }

    /// The id the next local node would receive.
    #[inline]
    pub fn next_local_id(&self) -> u32 {
        self.local_start + self.nodes.len() as u32
    }

    #[inline(always)]
    fn clear_app_table(&mut self, exact: bool) {
        self.app_table_len = 0;
        self.app_table_exact = exact;
        self.app_table_gen = self.app_table_gen.wrapping_add(1);
        if self.app_table_gen == 0 {
            self.app_table.fill([0; 4]);
            self.app_table_gen = 1;
        }
    }

    #[inline(never)]
    fn spill_app_table(&mut self) {
        if !self.app_table_exact {
            return;
        }
        let count = self.nodes.len();
        if count > 0 {
            let cap = (count * 2).next_power_of_two().max(self.local.slots.len()).max(1 << 12);
            self.local.rebuild(cap, self.local_hashes.iter().enumerate().map(|(i, &h)| (i as u32, h)));
        }
        if self.app_table.len() < (1 << APP_TABLE_CACHE_MIN_BITS) {
            self.app_table = vec![[0; 4]; 1 << APP_TABLE_CACHE_MIN_BITS].into_boxed_slice();
            self.app_table_shift = 32 - APP_TABLE_CACHE_MIN_BITS;
        }
        self.clear_app_table(false);
    }

    #[inline(never)]
    fn grow_or_spill_app_table(&mut self) {
        let cur_bits = 32 - self.app_table_shift;
        if cur_bits >= APP_TABLE_MAX_BITS {
            self.spill_app_table();
            return;
        }
        let next_bits = (cur_bits + 2).min(APP_TABLE_MAX_BITS);
        let next_shift = 32 - next_bits;
        let mask = (1usize << next_bits) - 1;
        let mut next = vec![[0u32; 4]; 1 << next_bits].into_boxed_slice();
        let old_gen = self.app_table_gen;
        for entry in self.app_table.iter().copied() {
            if entry[3] == old_gen {
                let h = hash_app(entry[0], entry[1]);
                let mut i = (h >> next_shift) as usize;
                while next[i][3] == 1 {
                    i = (i + 1) & mask;
                }
                next[i] = [entry[0], entry[1], entry[2], 1];
            }
        }
        self.app_table = next;
        self.app_table_shift = next_shift;
        self.app_table_gen = 1;
    }

    /// Fast path for `E::App(f, a)` interning: probes an inline `[f, a, result, gen]` open-addressed table with
    /// zero `StoredNode` slab reads on hit.
    #[inline]
    fn intern_app_fast(&mut self, lv: &LevelStore, f: Expr, a: Expr) -> Expr {
        let h = hash_app(f.0, a.0);
        let slot = self.app_table[(h >> self.app_table_shift) as usize];
        if slot[3] == self.app_table_gen && slot[0] == f.0 && slot[1] == a.0 {
            return Expr(slot[2]);
        }
        self.intern_app_miss(lv, f, a, h)
    }

    #[inline(never)]
    fn intern_app_miss(&mut self, lv: &LevelStore, f: Expr, a: Expr, h: u32) -> Expr {
        let g = self.app_table_gen;
        let mut i = (h >> self.app_table_shift) as usize;
        if self.app_table_exact {
            let mask = self.app_table.len() - 1;
            if self.app_table[i][3] == g {
                loop {
                    i = (i + 1) & mask;
                    let s = self.app_table[i];
                    if s[3] != g {
                        break;
                    }
                    if s[0] == f.0 && s[1] == a.0 {
                        return Expr(s[2]);
                    }
                }
            }
            let e = self.intern_slow(lv, Node { tag: T_APP, a: f.0, b: a.0, c: 0, d: 0 }, h);
            self.app_table[i] = [f.0, a.0, e.0, g];
            self.app_table_len += 1;
            if 2 * self.app_table_len > self.app_table.len() {
                self.grow_or_spill_app_table();
            }
            return e;
        }
        // Spilled mode: 2-way set-associative cache sharing `app_table` pairs `[base, base | 1]`.
        let base = i & !1;
        let alt = base | 1;
        let other = if i == base { alt } else { base };
        let s = self.app_table[other];
        if s[3] == g && s[0] == f.0 && s[1] == a.0 {
            return Expr(s[2]);
        }
        let e = self.intern_slow(lv, Node { tag: T_APP, a: f.0, b: a.0, c: 0, d: 0 }, h);
        let g2 = self.app_table_gen;
        let prev = self.app_table[i];
        self.app_table[other] = prev;
        self.app_table[i] = [f.0, a.0, e.0, g2];
        e
    }

    fn intern_persisted_app(&mut self, f: Expr, a: Expr, h: u32) -> Option<Expr> {
        let n = Node { tag: T_APP, a: f.0, b: a.0, c: 0, d: 0 };
        if f.0 < self.base_len && a.0 < self.base_len
            && let Some(e) = self.base_find_app(f.0, a.0, h)
        {
            return Some(e);
        }
        if let Some(e) = self.lasting_local(&n, h) {
            return Some(e);
        }
        if let Some(z) = &self.zygote_index
            && let Some(idx) = z.find_app(h, f.0, a.0, self.nodes.persisted())
        {
            return Some(Expr(self.private_persist_start + idx));
        }
        let slot = match self.pindex.get_mut().runs.find_or_slot_app(h, f.0, a.0, self.nodes.persisted()) {
            Ok(idx) => return Some(Expr(self.private_persist_start + idx)),
            Err(slot) => slot,
        };
        let plen = self.nodes.plen();
        if plen == self.nodes.persistent_capacity() {
            return None;
        }
        let (x, y) = (self.properties(f), self.properties(a));
        let properties = (x.lbr().max(y.lbr()).min(0xff_ffff) << 8) | (x.flags() | y.flags());
        let (head, k) = self.app_head(f);
        let idx = plen as u32;
        self.nodes.persist(StoredNode { tag: T_APP as u16, a: f.0, b: a.0, c: head.0, d: k + 1 });
        self.properties.persist(properties);
        self.pindex.get_mut().insert(slot, h, idx, self.nodes.persisted());
        Some(Expr(self.private_persist_start + idx))
    }

    #[inline(always)]
    pub fn intern(&mut self, lv: &LevelStore, n: Node) -> Expr {
        crate::units::unit(crate::units::Path::Store);
        if n.tag == T_APP {
            return self.intern_app_fast(lv, Expr(n.a), Expr(n.b));
        }
        self.intern_regs(lv, u64::from(n.tag) | (u64::from(n.a) << 32), u64::from(n.b) | (u64::from(n.c) << 32), n.d)
    }

    #[inline]
    fn intern_regs(&mut self, lv: &LevelStore, tag_a: u64, b_c: u64, d: u32) -> Expr {
        if tag_a as u32 == T_BVAR {
            let idx = (tag_a >> 32) as usize;
            if idx < 64 {
                let cached = self.bvar_cache[idx];
                if cached != u32::MAX {
                    return Expr(cached);
                }
                let h = hash_packed(tag_a, b_c, d);
                let e = self.intern_non_app(lv, Node { tag: T_BVAR, a: idx as u32, b: 0, c: 0, d: 0 }, h);
                self.bvar_cache[idx] = e.0;
                return e;
            }
        }
        let h = hash_packed(tag_a, b_c, d);
        let entry = self.front[(h >> self.front_shift) as usize];
        // The front holds only the terms the declaration interned or made (it is emptied at each checkpoint and rewind,
        // and decoding an imported constant does not fill it), so a persisted term found there is the declaration's
        // already (`note_persisted_use`).
        if entry.epoch == self.front_gen && entry.tag_a == tag_a && entry.b_c == b_c && entry.d == d {
            return Expr(entry.res);
        }
        let n = Node { tag: tag_a as u32, a: (tag_a >> 32) as u32, b: b_c as u32, c: (b_c >> 32) as u32, d };
        let e = self.intern_non_app(lv, n, h);
        self.front_misses += 1;
        if self.front_misses > self.front.len() && self.front.len() < FRONT_SIZE {
            self.grow_front();
        }
        self.front[(h >> self.front_shift) as usize] = FrontEntry { tag_a, b_c, d, res: e.0, epoch: self.front_gen, _pad: 0 };
        e
    }

    /// Whether the current declaration counted persisted term `idx` as made, marking it so.
    #[inline(always)]
    fn own(&mut self, idx: usize) -> bool {
        let (word, bit) = (idx / 64, 1u64 << (idx % 64));
        if word >= self.owned.len() {
            self.owned.resize((word + 1).next_power_of_two(), 0);
        }
        let w = self.owned[word];
        if w == 0 {
            self.owned_words.push(word as u32);
        }
        self.owned[word] = w | bit;
        w & bit != 0
    }

    /// A persisted term found by interning: the current declaration's first use of one it did not make counts as
    /// making it.
    #[inline(always)]
    fn note_persisted_use(&mut self, idx: usize) {
        if !self.own(idx) {
            crate::units::unit(crate::units::Path::Store);
        }
    }

    /// The current declaration persisted `e`, a term it made (and counted) or found persisted: its later uses of it
    /// are not first uses.
    pub(crate) fn note_persisted_by_declaration(&mut self, e: Expr) {
        if e.0 >= self.persist_start() {
            self.own((e.0 - self.persist_start()) as usize);
        }
    }

    #[inline(always)]
    fn clear_front(&mut self) {
        self.bvar_cache.fill(u32::MAX);
        self.front_misses = 0;
        self.front_gen = self.front_gen.wrapping_add(1);
        if self.front_gen == 0 {
            self.front.fill(FrontEntry::default());
            self.front_gen = 1;
        }
    }

    #[inline(never)]
    fn grow_front(&mut self) {
        let bits = (32 - self.front_shift + 2).min(FRONT_BITS);
        self.front = vec![FrontEntry::default(); 1 << bits].into_boxed_slice();
        self.front_shift = 32 - bits;
        self.front_misses = 0;
        self.front_gen = 1;
    }

    #[inline(never)]
    fn intern_non_app(&mut self, lv: &LevelStore, n: Node, h: u32) -> Expr {
        self.intern_slow(lv, n, h)
    }

    // Keep application misses in the caller so an exact-table miss on an open term
    // can append its node directly, without passing a full Node or probing the local index.
    #[inline(always)]
    fn intern_slow(&mut self, lv: &LevelStore, n: Node, h: u32) -> Expr {
        enum Insert {
            LocalApp(usize),
            LocalAppExact,
            PersistedApp(usize),
            Local(usize),
            Persisted(usize),
        }
        let persist_start = self.persist_start();
        if let Some(p) = &self.prefix && self.may_be_inherited(lv, &n)
            && let Some(e) = p.find(self.base_len, h, &n) {
            if e.0 >= persist_start {
                self.note_persisted_use((e.0 - persist_start) as usize);
            }
            return e;
        }
        let insert = if n.tag == T_APP {
            let (f, a) = (Expr(n.a), Expr(n.b));
            let ck = self.local_start + self.checkpoint.0 as u32;
            let closed = (f.0 < ck || f.0 >= persist_start) && (a.0 < ck || a.0 >= persist_start);
            if !closed {
                if self.app_table_exact {
                    Insert::LocalAppExact
                } else {
                    match self.local.find_app(h, f.0, a.0, self.nodes.local()) {
                        Ok(idx) => return Expr(self.local_start + idx),
                        Err(slot) => Insert::LocalApp(slot),
                    }
                }
            } else {
                if f.0 < self.base_len && a.0 < self.base_len
                    && let Some(e) = self.base_find_app(f.0, a.0, h)
                {
                    return e;
                }
                if self.closed_persisted {
                    let pslot = if self.nodes.plen() > 0 {
                        let persisted = self.nodes.persisted();
                        if let Some(idx) = self.zygote_index.as_ref().and_then(|z| z.find_app(h, f.0, a.0, persisted)) {
                            self.note_persisted_use((self.private_persist_start - persist_start + idx) as usize);
                            return Expr(self.private_persist_start + idx);
                        }
                        let probe = self.pindex.get_mut().runs.find_or_slot_app(h, f.0, a.0, persisted);
                        match probe {
                            Ok(idx) => {
                                self.note_persisted_use((self.private_persist_start - persist_start + idx) as usize);
                                return Expr(self.private_persist_start + idx);
                            }
                            Err(slot) => slot,
                        }
                    } else {
                        self.pindex.get_mut().runs.open.table.home(h)
                    };
                    if !self.app_table_exact && self.local_has_closed
                        && let Ok(idx) = self.local.find_app(h, f.0, a.0, self.nodes.local())
                    {
                        return Expr(self.local_start + idx);
                    }
                    Insert::PersistedApp(pslot)
                } else {
                    if self.nodes.plen() > 0 && let Some(idx) = self.persisted_find_app_mut(h, f.0, a.0) {
                        self.note_persisted_use((self.private_persist_start - persist_start + idx) as usize);
                        return Expr(self.private_persist_start + idx);
                    }
                    if self.app_table_exact {
                        Insert::LocalAppExact
                    } else {
                        match self.local.find_app(h, f.0, a.0, self.nodes.local()) {
                            Ok(idx) => return Expr(self.local_start + idx),
                            Err(slot) => Insert::LocalApp(slot),
                        }
                    }
                }
            }
        } else {
            let closed = self.is_closed(lv, &n);
            if !closed {
                match self.local.find(h, &n, self.nodes.local()) {
                    Ok(idx) => return Expr(self.local_start + idx),
                    Err(slot) => Insert::Local(slot),
                }
            } else {
                if self.may_be_base(&n)
                    && let Some(e) = self.base_find(&n, h)
                {
                    return e;
                }
                if self.closed_persisted {
                    let pslot = if self.nodes.plen() > 0 {
                        let persisted = self.nodes.persisted();
                        if let Some(idx) = self.zygote_index.as_ref().and_then(|z| z.find(h, &n, persisted)) {
                            self.note_persisted_use((self.private_persist_start - persist_start + idx) as usize);
                            return Expr(self.private_persist_start + idx);
                        }
                        let probe = self.pindex.get_mut().runs.find_or_slot(h, &n, persisted);
                        match probe {
                            Ok(idx) => {
                                self.note_persisted_use((self.private_persist_start - persist_start + idx) as usize);
                                return Expr(self.private_persist_start + idx);
                            }
                            Err(slot) => slot,
                        }
                    } else {
                        self.pindex.get_mut().runs.open.table.home(h)
                    };
                    if self.local_has_closed
                        && let Ok(idx) = self.local.find(h, &n, self.nodes.local())
                    {
                        return Expr(self.local_start + idx);
                    }
                    Insert::Persisted(pslot)
                } else {
                    if self.nodes.plen() > 0 && let Some(idx) = self.persisted_find_mut(h, &n) {
                        self.note_persisted_use((self.private_persist_start - persist_start + idx) as usize);
                        return Expr(self.private_persist_start + idx);
                    }
                    match self.local.find(h, &n, self.nodes.local()) {
                        Ok(idx) => return Expr(self.local_start + idx),
                        Err(slot) => Insert::Local(slot),
                    }
                }
            }
        };
        crate::units::unit(crate::units::Path::Store);
        if !matches!(insert, Insert::Persisted(_) | Insert::PersistedApp(_)) {
            assert!(self.next_local_id() < persist_start, "local expression space exhausted");
        }
        match insert {
            Insert::LocalAppExact => {
                if !self.closed_persisted {
                    self.local_has_closed = true;
                }
                let (f, a) = (Expr(n.a), Expr(n.b));
                let (x, y) = (self.properties(f), self.properties(a));
                let properties = (x.lbr().max(y.lbr()).min(0xff_ffff) << 8) | (x.flags() | y.flags());
                let (head, k) = self.app_head(f);
                let packed = StoredNode { tag: T_APP as u16, a: f.0, b: a.0, c: head.0, d: k + 1 };
                let idx = self.nodes.len() as u32;
                self.nodes.push(packed);
                self.properties.push(properties);
                self.local_hashes.push(h);
                debug_assert_eq!(self.nodes.local()[idx as usize].hash(), h, "a stored term's hash is its interned node's");
                Expr(self.local_start + idx)
            }
            Insert::LocalApp(slot) => {
                if !self.closed_persisted {
                    self.local_has_closed = true;
                }
                let (f, a) = (Expr(n.a), Expr(n.b));
                let (x, y) = (self.properties(f), self.properties(a));
                let properties = (x.lbr().max(y.lbr()).min(0xff_ffff) << 8) | (x.flags() | y.flags());
                let (head, k) = self.app_head(f);
                let packed = StoredNode { tag: T_APP as u16, a: f.0, b: a.0, c: head.0, d: k + 1 };
                let idx = self.nodes.len() as u32;
                self.nodes.push(packed);
                self.properties.push(properties);
                self.local_hashes.push(h);
                debug_assert_eq!(self.nodes.local()[idx as usize].hash(), h, "a stored term's hash is its interned node's");
                self.local.insert(slot, h, idx, self.local_hashes.iter().enumerate().map(|(i, &hh)| (i as u32, hh)));
                Expr(self.local_start + idx)
            }
            Insert::PersistedApp(slot) => {
                let plen = self.nodes.plen();
                assert!(plen < self.nodes.persistent_capacity(), "persistent expr segment full");
                let (f, a) = (Expr(n.a), Expr(n.b));
                let (x, y) = (self.properties(f), self.properties(a));
                let properties = (x.lbr().max(y.lbr()).min(0xff_ffff) << 8) | (x.flags() | y.flags());
                let (head, k) = self.app_head(f);
                let idx = plen as u32;
                self.nodes.persist(StoredNode { tag: T_APP as u16, a: f.0, b: a.0, c: head.0, d: k + 1 });
                self.properties.persist(properties);
                self.pindex.get_mut().insert(slot, h, idx, self.nodes.persisted());
                let e = Expr(self.private_persist_start + idx);
                self.note_persisted_by_declaration(e);
                e
            }
            Insert::Local(slot) => {
                if !self.closed_persisted {
                    self.local_has_closed = true;
                }
                let properties = self.compute_properties(lv, &n);
                let idx = self.nodes.len() as u32;
                self.nodes.push(StoredNode::pack(self.cache_spine(n)));
                self.properties.push(properties);
                self.local_hashes.push(h);
                debug_assert_eq!(self.nodes.local()[idx as usize].hash(), h, "a stored term's hash is its interned node's");
                let exact = self.app_table_exact;
                let local_nodes = self.nodes.local();
                self.local.insert(
                    slot,
                    h,
                    idx,
                    self.local_hashes
                        .iter()
                        .enumerate()
                        .filter(|&(i, _)| !exact || local_nodes[i].tag != T_APP as u16)
                        .map(|(i, &hh)| (i as u32, hh)),
                );
                Expr(self.local_start + idx)
            }
            Insert::Persisted(slot) => {
                let plen = self.nodes.plen();
                assert!(plen < self.nodes.persistent_capacity(), "persistent expr segment full");
                let properties = self.compute_properties(lv, &n);
                let idx = plen as u32;
                self.nodes.persist(StoredNode::pack(self.cache_spine(n)));
                self.properties.persist(properties);
                self.pindex.get_mut().insert(slot, h, idx, self.nodes.persisted());
                let e = Expr(self.private_persist_start + idx);
                self.note_persisted_by_declaration(e);
                e
            }
        }
    }
    /// Whether a child of `n` is a term of the current declaration (so `n` is not persisted).
    #[inline]
    fn has_local_child(&self, n: &Node) -> bool {
        let local = |x: u32| x >= self.local_start && x < self.persist_start();
        match n.tag & 0xff {
            T_APP => local(n.a) || local(n.b),
            T_LAM | T_PI => local(n.b) || local(n.c),
            T_LET => local(n.b) || local(n.c) || local(n.d),
            T_PROJ => local(n.c),
            T_MDATA => (n.a as usize >= self.checkpoint.3 && n.a < PERSIST_BASE) || local(n.b),
            _ => false,
        }
    }

    /// Whether `n` is closed: no free variable or metavariable, and its children, levels, literals and metadata all
    /// outlive the declaration.
    fn is_closed(&self, lv: &LevelStore, n: &Node) -> bool {
        let expr = |x: u32| x < self.local_start + self.checkpoint.0 as u32 || x >= self.persist_start();
        let pooled = |i: u32, at: usize| i >= PERSIST_BASE || (i as usize) < at;
        match n.tag & 0xff {
            T_FVAR | T_MVAR => false,
            T_SORT => lv.is_lasting(crate::level::Level(n.a)),
            T_CONST => lv.list_is_lasting(crate::level::Levels(n.b)),
            T_APP => expr(n.a) && expr(n.b),
            T_LAM | T_PI => expr(n.b) && expr(n.c),
            T_LET => expr(n.b) && expr(n.c) && expr(n.d),
            T_BIGNAT => pooled(n.a, self.checkpoint.1),
            T_STR => pooled(n.a, self.checkpoint.2),
            T_PROJ => expr(n.c) && (n.d == 0 || pooled(n.b, self.checkpoint.1)),
            T_MDATA => pooled(n.a, self.checkpoint.3) && expr(n.b),
            _ => true,
        }
    }
    /// From now on, a closed node, big number, string and metadata map is made in the persistent segment, so that the
    /// declaration's terms hold no copy of one: decoding a constant into the persistent segment mid-declaration
    /// (`Env::at`) or persisting an auxiliary declaration's terms (`Store::persist`) finds the declaration's node, and
    /// equal terms keep one id.
    pub fn persist_closed(&mut self) {
        if self.nodes.len() > 0 && self.app_table_exact {
            self.spill_app_table();
        }
        if self.nodes.len() > self.checkpoint.0
            || self.bignats.len() > self.checkpoint.1
            || self.strs.len() > self.checkpoint.2
            || self.kvs.len() > self.checkpoint.3
        {
            self.local_has_closed = true;
        }
        self.closed_persisted = true;
        self.bignats.persists_new = true;
        self.strs.persists_new = true;
        self.kvs.persists_new = true;
    }

    /// The persisted node equal to `n`, whose children are all lasting, added if missing; `None` when the
    /// segment is full.
    pub(crate) fn intern_persisted(&mut self, lv: &LevelStore, n: Node) -> Option<Expr> {
        let h = hash_node(&n);
        if self.may_be_base(&n)
            && let Some(e) = self.base_find(&n, h)
        {
            return Some(e);
        }
        if let Some(e) = self.lasting_local(&n, h) {
            return Some(e);
        }
        if let Some(z) = &self.zygote_index
            && let Some(idx) = z.find(h, &n, self.nodes.persisted())
        {
            return Some(Expr(self.private_persist_start + idx));
        }
        let slot = match self.pindex.get_mut().runs.find_or_slot(h, &n, self.nodes.persisted()) {
            Ok(idx) => return Some(Expr(self.private_persist_start + idx)),
            Err(slot) => slot,
        };
        let plen = self.nodes.plen();
        if plen == self.nodes.persistent_capacity() {
            return None;
        }
        let properties = self.compute_properties(lv, &n);
        let idx = plen as u32;
        self.nodes.persist(StoredNode::pack(self.cache_spine(n)));
        self.properties.persist(properties);
        self.pindex.get_mut().insert(slot, h, idx, self.nodes.persisted());
        let e = Expr(self.private_persist_start + idx);
        // A local copy may sit in the front cache: from now on interning finds the persisted one.
        if n.tag == T_APP {
            let g = self.app_table_gen;
            if self.app_table_exact {
                let mask = self.app_table.len() - 1;
                let mut i = (h >> self.app_table_shift) as usize;
                loop {
                    let s = &mut self.app_table[i];
                    if s[3] != g {
                        break;
                    }
                    if s[0] == n.a && s[1] == n.b {
                        s[2] = e.0;
                        break;
                    }
                    i = (i + 1) & mask;
                }
            } else {
                let base = ((h >> self.app_table_shift) as usize) & !1;
                for idx in [base, base | 1] {
                    let s = &mut self.app_table[idx];
                    if s[3] == g && s[0] == n.a && s[1] == n.b {
                        s[3] = 0;
                    }
                }
            }
        } else {
            if n.tag == T_BVAR && (n.a as usize) < 64 {
                self.bvar_cache[n.a as usize] = e.0;
            }
            let tag_a = u64::from(n.tag) | (u64::from(n.a) << 32);
            let b_c = u64::from(n.b) | (u64::from(n.c) << 32);
            self.front[(h >> self.front_shift) as usize] = FrontEntry { tag_a, b_c, d: n.d, res: e.0, epoch: self.front_gen, _pad: 0 };
        }
        Some(e)
    }
    /// The local node equal to `n` (hash `h`) made before the checkpoint, which outlives the declarations. With closed
    /// nodes persisted, no node made since is equal to a node being persisted.
    fn lasting_local(&self, n: &Node, h: u32) -> Option<Expr> {
        if let Some(p) = &self.prefix && let Some(e) = p.find(self.base_len, h, n) {
            return Some(e);
        }
        if self.checkpoint.0 == 0 {
            return None;
        }
        let idx = self.local.find(h, n, self.nodes.local()).ok()?;
        debug_assert!(!self.closed_persisted || (idx as usize) < self.checkpoint.0, "a persisted node equal to a node of the declaration");
        ((idx as usize) < self.checkpoint.0).then_some(Expr(self.local_start + idx))
    }
    /// Intern a lasting node into the persistent segment through `&self`, for lazy constant decoding.
    pub(crate) fn intern_persisted_shared(&self, lv: &LevelStore, n: Node) -> Option<Expr> {
        let h = hash_node(&n);
        if self.may_be_base(&n)
            && let Some(e) = self.base_find(&n, h)
        {
            return Some(e);
        }
        if let Some(e) = self.lasting_local(&n, h) {
            return Some(e);
        }
        if let Some(z) = &self.zygote_index
            && let Some(idx) = z.find(h, &n, self.nodes.persisted())
        {
            return Some(Expr(self.private_persist_start + idx));
        }
        let slot = match self.pindex.borrow().runs.find_or_slot(h, &n, self.nodes.persisted()) {
            Ok(idx) => return Some(Expr(self.private_persist_start + idx)),
            Err(slot) => slot,
        };
        let plen = self.nodes.plen();
        if plen == self.nodes.persistent_capacity() {
            return None;
        }
        let properties = self.compute_properties(lv, &n);
        let idx = plen as u32;
        self.nodes.persist_shared(StoredNode::pack(self.cache_spine(n)));
        self.properties.persist_shared(properties);
        self.pindex.borrow_mut().insert(slot, h, idx, self.nodes.persisted());
        Some(Expr(self.private_persist_start + idx))
    }
    /// The position in the persistent segment of the persisted term equal to `n` (hash `h`): the zygote's, then this
    /// process's own.
    #[inline]
    fn persisted_find_mut(&mut self, h: u32, n: &Node) -> Option<u32> {
        let persisted = self.nodes.persisted();
        self.zygote_index.as_ref().and_then(|z| z.find(h, n, persisted)).or_else(|| self.pindex.get_mut().runs.find(h, n, persisted))
    }
    #[inline]
    fn persisted_find_app_mut(&mut self, h: u32, f: u32, a: u32) -> Option<u32> {
        let persisted = self.nodes.persisted();
        self.zygote_index.as_ref().and_then(|z| z.find_app(h, f, a, persisted)).or_else(|| self.pindex.get_mut().runs.find_app(h, f, a, persisted))
    }
    /// In a lane just forked from the zygote: the persisted index becomes a read-only layer under a fresh one for the
    /// terms the lane persists, so that the lane's interning writes no page of the zygote's index.
    pub(crate) fn layer_for_lane(&mut self) {
        assert!(self.zygote_index.is_none(), "a lane forked from a lane");
        let own = PersistedIndex::new(self.nodes.plen());
        let zygote = self.pindex.replace(own);
        self.zygote_index = Some(Arc::new(zygote.runs));
    }
    /// The id of the first persisted term.
    #[inline]
    pub(crate) fn persist_start(&self) -> u32 {
        self.base_len + LOCAL_CAP as u32
    }
    /// Intern the exact index. Wide indices share the natural literal pool.
    pub fn proj_index(&mut self, index: BigUint) -> ProjIndex {
        match u32::try_from(&index) {
            Ok(i) => ProjIndex::Small(i),
            Err(_) => ProjIndex::Big(self.bignats.intern(index)),
        }
    }

    pub fn proj_index_value(&self, index: ProjIndex) -> std::borrow::Cow<'_, BigUint> {
        match index {
            ProjIndex::Small(i) => std::borrow::Cow::Owned(i.into()),
            ProjIndex::Big(i) => std::borrow::Cow::Borrowed(&self.bignats[i as usize]),
        }
    }

    pub(crate) fn persist_proj_index(&mut self, index: ProjIndex) -> ProjIndex {
        match index {
            ProjIndex::Small(_) => index,
            ProjIndex::Big(i) => ProjIndex::Big(self.persist_bignat(i)),
        }
    }

    pub fn proj_index_hash(&self, index: ProjIndex) -> u64 {
        match index {
            ProjIndex::Small(i) => u64::from(i),
            ProjIndex::Big(i) => rustc_hash::FxBuildHasher.hash_one(&self.bignats[i as usize]),
        }
    }

    pub fn proj_index_cmp(&self, left: ProjIndex, right: ProjIndex) -> std::cmp::Ordering {
        use std::cmp::Ordering;
        match (left, right) {
            (ProjIndex::Small(i), ProjIndex::Small(j)) => i.cmp(&j),
            (ProjIndex::Small(_), ProjIndex::Big(_)) => Ordering::Less,
            (ProjIndex::Big(_), ProjIndex::Small(_)) => Ordering::Greater,
            (ProjIndex::Big(i), ProjIndex::Big(j)) => self.bignats[i as usize].cmp(&self.bignats[j as usize]),
        }
    }

    pub fn proj_index_eq(&self, left: ProjIndex, right: ProjIndex) -> bool {
        left == right || match (left, right) {
            (ProjIndex::Big(i), ProjIndex::Big(j)) => self.bignats[i as usize] == self.bignats[j as usize],
            _ => false,
        }
    }

    pub(crate) fn persist_bignat(&mut self, i: u32) -> u32 {
        if i >= PERSIST_BASE || (i as usize) < self.checkpoint.1 {
            return i;
        }
        let v = self.bignats[i as usize].clone();
        self.bignats.persist_shared(v)
    }
    pub(crate) fn persist_str(&mut self, i: u32) -> u32 {
        if i >= PERSIST_BASE || (i as usize) < self.checkpoint.2 {
            return i;
        }
        let v = self.strs[i as usize].clone();
        self.strs.persist_shared(v)
    }
    pub(crate) fn persist_kv(&mut self, kv: KV) -> KV {
        if kv.0 >= PERSIST_BASE || (kv.0 as usize) < self.checkpoint.3 {
            return kv;
        }
        let v = self.kvs[kv.0 as usize].clone();
        KV(self.kvs.persist_shared(v))
    }

    /// The first term id made after the checkpoint, and the numbers of big numbers and strings at it.
    #[inline(always)]
    pub fn base_len(&self) -> u32 { self.base_len }
    pub fn checkpoint_lens(&self) -> (u32, u32, u32) {
        (self.local_start + self.checkpoint.0 as u32, self.checkpoint.1 as u32, self.checkpoint.2 as u32)
    }
    pub fn set_checkpoint(&mut self) {
        if self.nodes.len() > 0 && self.app_table_exact {
            self.spill_app_table();
        }
        self.checkpoint_index.take();
        self.checkpoint = (self.nodes.len(), self.bignats.len(), self.strs.len(), self.kvs.len());
        self.local_has_closed = self.checkpoint.0 > 0;
        self.clear_front();
        self.clear_app_table(self.checkpoint.0 == 0);
    }
    /// Forget the terms made since the checkpoint, and the first uses of persisted ones.
    pub fn rewind(&mut self) {
        for w in self.owned_words.drain(..) {
            self.owned[w as usize] = 0;
        }
        let (n, b, s, k) = self.checkpoint;
        self.local_has_closed = n > 0;
        self.nodes.truncate(n);
        self.properties.truncate(n);
        self.local_hashes.truncate(n);
        // Keep the table's size unless it is far larger than what remains needs.
        let min_cap = if n == 0 { 1 << 12 } else { 1 << 14 };
        let cap = ((self.nodes.len() + 1) * 4).next_power_of_two().max(min_cap);
        let cap = if self.local.slots.len() > 4 * cap { cap } else { self.local.slots.len() };
        if self.local.len != 0 || cap != self.local.slots.len() {
            self.local.rebuild(cap, self.local_hashes.iter().enumerate().map(|(i, &hh)| (i as u32, hh)));
        }
        self.clear_front();
        self.clear_app_table(self.checkpoint.0 == 0);
        // Instantiations never cross a rewind. Retain ordinary tables but let a
        // large declaration return its buckets before the next one starts.
        self.inst1_puts = 0;
        if self.inst1.len() > 1 << CACHE_KEEP_BITS {
            self.inst1 = vec![[0; 4]; 1 << CACHE_MIN_BITS].into_boxed_slice();
            self.inst1_shift = 64 - CACHE_MIN_BITS;
        }
        self.inst1_gen = self.inst1_gen.wrapping_add(1);
        if self.inst1_gen == 0 {
            self.inst1.fill([0; 4]);
            self.inst1_gen = 1;
        }
        self.bignats.truncate(b);
        self.strs.truncate(s);
        self.kvs.truncate(k);
    }

    pub(crate) fn release_file_pages(&mut self) {
        self.base_nodes.release_pages();
    }

    /// Return unused local term pages at a module or kernel-request boundary, keeping live and persisted terms.
    pub fn release_unused_pages(&mut self) {
        self.nodes.release_unused();
        self.properties.release_unused();
        if self.local_hashes.capacity() > (self.local_hashes.len() * 4).max(1 << 18) {
            self.local_hashes.shrink_to_fit();
        }
        if self.owned.capacity() > 1 << 14 && self.owned_words.is_empty() {
            self.owned = Vec::new();
        }
    }
}

fn index_mask(len: u32) -> u32 { u32::MAX >> len.leading_zeros().min(31) }

/// Encode hash fingerprints in the index's spare ID bits, keeping its size and probe order.
pub(crate) fn encode_index(raw: &[u32], info: &[Info]) -> Vec<u32> {
    let id_mask = index_mask(u32::try_from(info.len()).expect("dependency term count fits in an ID"));
    raw.iter().map(|&s| {
        if s == 0 { 0 }
        else { s | (info[s as usize - 1].hash & !id_mask) }
    }).collect()
}

const FRONT_BITS: u32 = 13;
/// The bits of a new store's front and `inst1` caches.
const CACHE_MIN_BITS: u32 = 10;
const CACHE_KEEP_BITS: u32 = 16;
/// The terms an open run of a [`PersistedIndex`] takes before it closes, and its filter, in bits of the hash.
const OPEN_RUN: usize = 1 << 18;
const OPEN_BITS: u32 = 22;
/// The open run's filter starts at these bits and grows fourfold, up to [`OPEN_BITS`], to keep sixteen bits a term.
const OPEN_MIN_BITS: u32 = 12;
/// The filter in front of all of an index's runs, in bits of the hash.
const INDEX_BITS: u32 = 26;

/// An index of the persisted terms from position `from` of the persistent segment, as runs over consecutive ranges of
/// positions, the last open. Only the open run is written: it closes once it holds [`OPEN_RUN`] terms, and the closed
/// runs of about one size merge into a run built in fresh memory, so that no page of a closed run is written again. A
/// process forked from this one (a lane, from the zygote) then keeps sharing those pages while this one grows the
/// index, instead of keeping the old copy of every page an insert writes.
struct PersistedIndex {
    runs: RunDirectory,
    /// Only the writer needs the hashes for growing the open run.
    open_hashes: Vec<u32>,
}

impl Default for PersistedIndex {
    fn default() -> Self { Self::new(0) }
}

/// The writer and all readers probe the same tables and negative filters.
/// Growing a table or merging runs installs a fresh directory entry. Older
/// readers retain the original table with their own limit on node IDs.
#[derive(Clone)]
struct RunDirectory {
    /// Allocated on the first close. A single-module lane rarely needs it.
    filter: RunFilter,
    closed: Vec<Arc<Run>>,
    open: Run,
}

/// A filter has one writer. Publication makes all earlier bits visible.
/// Setting more bits can only add false positives for older readers.
#[derive(Clone, Default)]
struct RunFilter(Arc<[AtomicU64]>);

impl RunFilter {
    #[inline]
    fn may_hold(&self, h: u32, shift: u32) -> bool {
        let b = (h >> shift) as usize;
        self.0.get(b >> 6).is_some_and(|w| w.load(Ordering::Relaxed) & (1 << (b & 63)) != 0)
    }

    #[inline]
    fn note(&mut self, h: u32, shift: u32) {
        if self.0.is_empty() {
            self.0 = (0..(1usize << (32 - shift - 6))).map(|_| AtomicU64::new(0)).collect();
        }
        let b = (h >> shift) as usize;
        let w = &self.0[b >> 6];
        w.store(w.load(Ordering::Relaxed) | (1 << (b & 63)), Ordering::Relaxed);
    }
}

impl RunDirectory {
    /// The position in the persistent segment of a term of this index equal to `n` (hash `h`).
    #[inline]
    fn find(&self, h: u32, n: &Node, persisted: &[StoredNode]) -> Option<u32> {
        if !self.closed.is_empty() && self.filter.may_hold(h, 32 - INDEX_BITS)
            && let Some(i) = self.closed.iter().find_map(|run| run.find(h, n, persisted))
        {
            return Some(i);
        }
        self.open.find(h, n, persisted)
    }
    #[inline]
    fn find_app(&self, h: u32, f: u32, a: u32, persisted: &[StoredNode]) -> Option<u32> {
        if !self.closed.is_empty() && self.filter.may_hold(h, 32 - INDEX_BITS)
            && let Some(i) = self.closed.iter().find_map(|run| run.find_app(h, f, a, persisted))
        {
            return Some(i);
        }
        self.open.find_app(h, f, a, persisted)
    }
    /// The position of a term of the closed runs equal to `n`, else the open run's, else the slot where the open run
    /// takes it.
    #[inline]
    fn find_or_slot(&self, h: u32, n: &Node, persisted: &[StoredNode]) -> Result<u32, usize> {
        if !self.closed.is_empty() && self.filter.may_hold(h, 32 - INDEX_BITS)
            && let Some(i) = self.closed.iter().find_map(|run| run.find(h, n, persisted))
        {
            return Ok(i);
        }
        let from = self.open.from;
        self.open.table.find(h, n, &persisted[from..]).map(|i| i + from as u32)
    }
    #[inline]
    fn find_or_slot_app(&self, h: u32, f: u32, a: u32, persisted: &[StoredNode]) -> Result<u32, usize> {
        if !self.closed.is_empty() && self.filter.may_hold(h, 32 - INDEX_BITS)
            && let Some(i) = self.closed.iter().find_map(|run| run.find_app(h, f, a, persisted))
        {
            return Ok(i);
        }
        let from = self.open.from;
        self.open.table.find_app(h, f, a, &persisted[from..]).map(|i| i + from as u32)
    }
}

impl PersistedIndex {
    fn new(from: usize) -> Self {
        Self {
            runs: RunDirectory { filter: RunFilter::default(), closed: Vec::new(), open: Run::new(from, OPEN_MIN_BITS) },
            open_hashes: Vec::new(),
        }
    }

    /// Take the term just persisted at `idx` (hash `h`) into the open run at `slot`, closing the run once it is full.
    fn insert(&mut self, slot: usize, h: u32, idx: u32, persisted: &[StoredNode]) {
        let from = self.runs.open.from;
        debug_assert_eq!(self.open_hashes.len(), (idx as usize) - from);
        self.open_hashes.push(h);
        self.runs.open.table.insert(slot, h, idx - from as u32, self.open_hashes.iter().enumerate().map(|(i, &hh)| (i as u32, hh)));
        self.runs.open.note(h);
        let filter_bits = 32 - self.runs.open.shift;
        if self.runs.open.table.len * 16 > 1 << filter_bits && filter_bits < OPEN_BITS {
            let mut grown = Run::new(from, (filter_bits + 2).min(OPEN_BITS));
            for &hh in &self.open_hashes { grown.note(hh); }
            self.runs.open.filter = grown.filter;
            self.runs.open.shift = grown.shift;
        }
        if self.runs.open.table.len < OPEN_RUN { return; }
        for &hh in &self.open_hashes {
            self.runs.filter.note(hh, 32 - INDEX_BITS);
        }
        self.open_hashes.clear();
        let next = Run::new(persisted.len(), OPEN_MIN_BITS);
        self.runs.closed.push(Arc::new(std::mem::replace(&mut self.runs.open, next)));
        // As a binary counter: two runs of one size become one of twice it, so a run holds a power of two of
        // `OPEN_RUN` terms and there are at most as many runs as the bits of the count.
        while let [.., a, b] = self.runs.closed.as_slice() && a.table.len <= b.table.len {
            let merged = Run::build(a.from, b.from + b.table.len, persisted);
            self.runs.closed.truncate(self.runs.closed.len() - 2);
            self.runs.closed.push(Arc::new(merged));
        }
    }
}

/// The terms at positions from `from` of the persistent segment that a run of a [`PersistedIndex`] holds: hash slots
/// (positions relative to `from`) and a one-bit filter of their hashes, which most lookups of other terms stop at, empty
/// until the run's first term.
#[derive(Clone)]
struct Run {
    from: usize,
    table: LocalTable,
    filter: RunFilter,
    shift: u32,
}

impl Run {
    fn new(from: usize, bits: u32) -> Run {
        Run { from, table: LocalTable::new(), filter: RunFilter::default(), shift: 32 - bits }
    }
    /// The closed run of the terms at positions `from..to`, its table two-thirds full and its filter of eight bits per
    /// term.
    fn build(from: usize, to: usize, persisted: &[StoredNode]) -> Run {
        let n = to - from;
        let bits = (n * 8).next_power_of_two().trailing_zeros().clamp(12, 30);
        let mut run = Run::new(from, bits);
        let hashes: Vec<u32> = persisted[from..to].iter().map(|node| hash_node(&node.unpack().canonical())).collect();
        run.table.rebuild((n + n / 2).max(1 << 12), hashes.iter().enumerate().map(|(i, &h)| (i as u32, h)));
        for &h in &hashes { run.note(h); }
        run
    }
    #[inline]
    fn note(&mut self, h: u32) {
        self.filter.note(h, self.shift);
    }
    /// The position in the persistent segment of a term of this run equal to `n` (hash `h`).
    #[inline]
    fn find(&self, h: u32, n: &Node, persisted: &[StoredNode]) -> Option<u32> {
        if !self.filter.may_hold(h, self.shift) { return None; }
        self.table.find(h, n, persisted.get(self.from..)?).ok().map(|i| i + self.from as u32)
    }
    #[inline]
    fn find_app(&self, h: u32, f: u32, a: u32, persisted: &[StoredNode]) -> Option<u32> {
        if !self.filter.may_hold(h, self.shift) { return None; }
        self.table.find_app(h, f, a, persisted.get(self.from..)?).ok().map(|i| i + self.from as u32)
    }
}
const FRONT_SIZE: usize = 1 << FRONT_BITS;
/// The end of the expression id space.
const EXPR_ID_END: u32 = u32::MAX;

/// Build the open-addressing table from term hashes in ID order.
pub fn build_table(len: usize, hashes: impl Iterator<Item = u32>) -> Vec<u32> {
    let mut t = vec![0u32; table_cap(len)];
    for (id, hash) in hashes.enumerate() {
        table_insert(&mut t, id as u32, hash);
    }
    t
}

/// The size of the table of `len` nodes.
pub fn table_cap(len: usize) -> usize {
    // Large immutable dependency indexes use their fingerprints to reject collisions before touching
    // nodes. Keep them below three-quarter occupancy without reserving another large array early.
    let slots = if len >= 1 << 24 { len.div_ceil(3) * 4 } else { len * 2 };
    slots.next_power_of_two().max(16)
}

/// Add node `id`, whose hash is `hash`, to a table built by inserting ids in order.
pub fn table_insert(t: &mut [u32], id: u32, hash: u32) {
    let mask = t.len() - 1;
    let mut i = hash as usize & mask;
    while t[i] != 0 {
        i = (i + 1) & mask;
    }
    t[i] = id + 1;
}

/// Undo `table_insert` of the last id inserted: the table is then the one built without it.
pub fn table_remove_last(t: &mut [u32], id: u32, hash: u32) {
    let mask = t.len() - 1;
    let mut i = hash as usize & mask;
    while t[i] != id + 1 {
        i = (i + 1) & mask;
    }
    t[i] = 0;
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn expression_visits_are_exact_across_sparse_ids_and_table_growth() {
        let mut visited = VisitedExprs::default();
        let mut expected = rustc_hash::FxHashSet::default();
        let ids = [0, 1, 31, 32, 63, 64, u32::MAX, u32::MAX - 1, 1 << 31].into_iter()
            .chain(0..4096)
            .chain((0..4096u32).map(|i| i.wrapping_mul(0x1020_0040)));
        for id in ids.clone().chain(ids.rev()) {
            assert_eq!(visited.insert(Expr(id)), expected.insert(id), "expression {id}");
        }
    }

    #[test]
    fn literal_pool_indexes_values_without_cloning_and_preserves_persisted_shadows() {
        struct Value(u32, std::rc::Rc<std::cell::Cell<usize>>);
        impl Clone for Value {
            fn clone(&self) -> Self { self.1.set(self.1.get() + 1); Self(self.0, self.1.clone()) }
        }
        impl PartialEq for Value { fn eq(&self, other: &Self) -> bool { self.0 == other.0 } }
        impl Eq for Value {}
        impl std::hash::Hash for Value {
            fn hash<H: std::hash::Hasher>(&self, state: &mut H) { state.write_u32(0); }
        }
        let clones = std::rc::Rc::new(std::cell::Cell::new(0));
        let value = |n| Value(n, clones.clone());
        let mut initial: Vec<_> = (0..512).map(value).collect();
        initial.push(value(12));
        let mut pool = Pool::new(initial);
        assert_eq!(pool.intern(value(12)), 512);
        assert_eq!(pool.persist_shared(value(12)), PERSIST_BASE);
        assert_eq!(pool.intern(value(1000)), 513);
        pool.truncate(512);
        assert_eq!(pool.intern(value(12)), PERSIST_BASE);
        assert_eq!(pool.intern(value(1000)), 512);
        assert_eq!(pool.persist_shared(value(1000)), PERSIST_BASE + 1);
        pool.truncate(512);
        assert_eq!(pool.intern(value(1000)), PERSIST_BASE + 1);
        assert_eq!(pool.persist_shared(value(12)), PERSIST_BASE);
        assert_eq!(pool[PERSIST_BASE as usize].0, 12);
        assert_eq!(pool[(PERSIST_BASE + 1) as usize].0, 1000);
        for n in 2000..2500 { assert_eq!(pool.intern(value(n)), 512 + n - 2000); }
        pool.truncate(512);
        assert_eq!(pool.intern(value(2300)), 512);
        assert_eq!(pool.persist_shared(value(2300)), PERSIST_BASE + 2);
        pool.truncate(512);
        assert_eq!(pool.intern(value(2300)), PERSIST_BASE + 2);
        let mut cold = Pool::new((0..10).map(value).collect());
        cold.truncate(3);
        assert_eq!(cold.intern(value(8)), 3);
        assert_eq!(clones.get(), 0);
    }

    #[test]
    fn dependency_fingerprints_preserve_collisions_empty_slots_and_missing_nodes() {
        let nodes: Vec<_> = (0..3072).map(|n| Node::of(E::Nat(n))).collect();
        let infos: Vec<_> = (0..nodes.len()).map(|i| Info {
            hash: [0, u32::MAX, 0x4000_0000, 0x8000_0000][i % 4], data: 0,
        }).collect();
        let nodes = Vec::leak(nodes);
        let infos = Vec::leak(infos);
        for capacity in [table_cap(nodes.len()), 4096] {
            let mut raw = vec![0; capacity];
            for (i, info) in infos.iter().enumerate() { table_insert(&mut raw, i as u32, info.hash); }
            let encoded = encode_index(&raw, infos);
            assert_eq!(raw.len(), encoded.len());
            for (&s, &e) in raw.iter().zip(&encoded) { assert_eq!(s == 0, e == 0); }
            let ex = Exprs::new(Base { nodes: BaseNodes::from_static(nodes), info: infos, properties: Vec::leak(vec![0; infos.len()]), table: Vec::leak(encoded) }, Vec::new(), Vec::new(), Vec::new());
            for (i, n) in nodes.iter().enumerate() {
                assert_eq!(ex.base_find(n, infos[i].hash), Some(Expr(i as u32)));
                assert_eq!(ex.base_find(&Node::of(E::Nat(i as u64 + nodes.len() as u64)), infos[i].hash), None);
            }
        }
        for len in [1, 2, 255, 256, 1 << 26, 1 << 28, u32::MAX] {
            let mask = index_mask(len);
            for s in [1, len] {
                for h in [0u32, u32::MAX, 0x1234_5678] {
                    let encoded = s | (h & !mask);
                    assert_eq!(encoded & mask, s);
                }
            }
        }
    }

    #[test]
    fn application_spines_share_node_storage_and_preserve_canonical_snapshot_bytes() {
        let lv = LevelStore::new();
        let nodes = Box::leak(vec![Node::of(E::Nat(7)), Node::of(E::App(Expr(0), Expr(0)))].into_boxed_slice());
        let infos = Box::leak(vec![Info::default(); nodes.len()].into_boxed_slice());
        let mut ex = Exprs::new(Base { nodes: BaseNodes::from_static(nodes), info: infos, properties: &[0, 0], table: &[] }, Vec::new(), Vec::new(), Vec::new());
        assert_eq!(ex.app_head(Expr(1)), (Expr(0), 1));
        let kept = ex.intern(&lv, Node::of(E::App(Expr(1), Expr(0))));
        assert_eq!(ex.app_head(kept), (Expr(0), 2));
        ex.set_checkpoint();
        let mut expected = nodes.to_vec();
        expected.push(Node::of(ex.get(kept)));
        let mut e = kept;
        for k in 3..8192 {
            let n = Node::of(E::App(e, Expr(0)));
            expected.push(n);
            e = ex.intern(&lv, n);
            assert_eq!(ex.app_head(e), (Expr(0), k));
            assert_eq!(ex.get(e), n.view());
        }
        let mut bytes = Vec::new();
        ex.write_nodes(&mut bytes).unwrap();
        assert_eq!(bytes, bytemuck::cast_slice::<Node, u8>(&expected));
        for (i, n) in expected.iter().enumerate().skip(nodes.len()) {
            assert_eq!(ex.intern(&lv, *n), Expr(i as u32));
        }
        ex.rewind();
        ex.release_unused_pages();
        assert_eq!(ex.app_head(kept), (Expr(0), 2));
        assert_eq!(ex.intern(&lv, Node::of(E::App(Expr(1), Expr(0)))), kept);
        let persisted = ex.intern_persisted(&lv, Node::of(E::App(Expr(1), Expr(0)))).unwrap();
        assert_eq!(ex.app_head(persisted), (Expr(0), 2));
        assert_eq!(ex.intern(&lv, Node::of(E::App(Expr(1), Expr(0)))), persisted);
        let next = ex.intern_persisted(&lv, Node::of(E::App(persisted, Expr(0)))).unwrap();
        ex.rewind();
        assert_eq!(ex.app_head(next), (Expr(0), 3));
        assert_eq!(ex.intern_persisted(&lv, Node::of(E::App(persisted, Expr(0)))), Some(next));
    }

    #[test]
    fn the_persisted_index_finds_every_term_across_closed_and_merged_runs() {
        let mut st = crate::env::Store::empty();
        let n = 5 * OPEN_RUN as u32 + 17;
        let first: Vec<_> = (0..n).map(|i| st.ex.intern_persisted(&st.lv, Node::of(E::BVar(i))).unwrap()).collect();
        // Five closed runs became one of four and one of one; the sixth is open.
        let sizes: Vec<usize> = st.ex.pindex.borrow().runs.closed.iter().map(|run| run.table.len).collect();
        assert_eq!(sizes, [4 * OPEN_RUN, OPEN_RUN]);
        assert_eq!(st.ex.pindex.borrow().runs.open.table.len, 17);
        for (i, &e) in first.iter().enumerate() {
            assert_eq!(st.ex.intern_persisted(&st.lv, Node::of(E::BVar(i as u32))), Some(e));
        }
        // A lane's terms go to an index of its own over the zygote's, which it only reads.
        st.ex.layer_for_lane();
        let own: Vec<_> = (n..n + 2 * OPEN_RUN as u32).map(|i| st.ex.intern_persisted(&st.lv, Node::of(E::BVar(i))).unwrap()).collect();
        assert_eq!(st.ex.zygote_index.as_ref().unwrap().closed.len(), 2);
        for (i, &e) in first.iter().chain(&own).enumerate() {
            assert_eq!(st.ex.intern_persisted(&st.lv, Node::of(E::BVar(i as u32))), Some(e));
        }
        assert_eq!(st.ex.nodes.plen(), (n + 2 * OPEN_RUN as u32) as usize);
    }

    #[test]
    fn application_table_reuses_storage_without_reusing_rewound_terms() {
        let mut st = crate::env::Store::empty();
        let f = st.fvar(1);
        let mut t = f;
        let mut spine = Vec::new();
        for _ in 0..1 << (APP_TABLE_MAX_BITS - 1) {
            let next = st.app(t, f);
            spine.push((t, next));
            t = next;
        }
        assert!(st.ex.app_table_exact);
        let slots = st.ex.app_table.as_ptr();
        let last = st.app(t, f);
        assert!(!st.ex.app_table_exact);
        assert_eq!(st.ex.app_table.as_ptr(), slots);
        for &(parent, child) in spine.iter().rev() {
            assert_eq!(st.app(parent, f), child);
        }
        assert_eq!(st.app(t, f), last);

        st.ex.rewind();
        assert!(st.ex.app_table_exact);
        assert_eq!(st.ex.app_table.as_ptr(), slots);
        let x = st.fvar(2);
        let y = st.fvar(3);
        assert_eq!((x, y), spine[0]);
        let xx = st.app(x, x);
        assert_ne!(xx, y);
        assert_eq!(st.get(xx), E::App(x, x));

        st.set_checkpoint();
        assert!(!st.ex.app_table_exact);
        let fresh = st.fvar(4);
        let prior = st.app(fresh, xx);
        st.ex.rewind();
        assert_eq!(st.app(x, x), xx);
        let other = st.fvar(5);
        let z = st.fvar(6);
        assert_eq!((fresh, prior), (other, z));
        let after = st.app(other, xx);
        assert_ne!(after, z);
        assert_eq!(st.get(after), E::App(other, xx));
    }

    #[test]
    fn application_table_wrap_discards_generation_one() {
        let mut st = crate::env::Store::empty();
        let x = st.fvar(1);
        let xx = st.app(x, x);
        assert_eq!(st.ex.app_table_gen, 1);
        st.ex.app_table_gen = u32::MAX;
        st.ex.rewind();
        let y = st.fvar(2);
        let z = st.fvar(3);
        assert_eq!((y, z), (x, xx));
        assert_eq!(st.ex.app_table_gen, 1);
        assert_ne!(st.app(y, y), z);

        let b = st.bvar(0);
        let bb = st.app(b, b);
        let kept = st.persist(bb).unwrap();
        st.ex.rewind();
        let b = st.bvar(0);
        assert_eq!(st.app(b, b), kept);
    }

    #[test]
    fn persisted_applications_keep_large_bound_variable_ranges_across_index_growth() {
        let mut st = crate::env::Store::empty();
        let variable = st.bvar(1024);
        let proof = st.app(variable, variable);
        let persisted = st.persist(proof).unwrap();
        for literal in 0..8192 {
            let term = st.nat_lit(literal);
            st.persist(term).unwrap();
        }
        st.ex.rewind();
        st.ex.release_unused_pages();
        assert_eq!(st.ex.lbr(persisted), 1025);
        let variable = st.bvar(1024);
        assert_eq!(st.app(variable, variable), persisted);
        assert_eq!(st.ex.app_head(persisted), (variable, 1));
    }

    #[test]
    fn stored_terms_preserve_tag_flags_and_all_payload_bits() {
        assert_eq!(std::mem::size_of::<StoredNode>(), 18);
        let n = Node::of(E::Let(Name(u32::MAX), Expr(17), Expr(91), Expr(u32::MAX), true));
        assert_eq!(StoredNode::pack(n).unpack(), n);
        let n = Node::of(E::Lam(Name(4), BI::Inst, Expr(3), Expr(u32::MAX)));
        assert_eq!(StoredNode::pack(n).unpack(), n);
        let n = Node { tag: T_APP, a: 5, b: 7, c: u32::MAX, d: u32::MAX };
        assert_eq!(StoredNode::pack(n).unpack(), n);
    }

    #[test]
    fn local_table_resolves_fingerprint_collisions_through_growth_and_rebuild() {
        let mut table = LocalTable::new();
        let mut nodes = Vec::new();
        let mut infos = Vec::new();
        for i in 0..32768 {
            let n = Node::of(E::Nat(i));
            // The first chain collides even in the full hash, including the zero fingerprint.
            let h = if i < 64 { 0 } else { hash_node(&n) };
            let slot = table.find(h, &n, &nodes).unwrap_err();
            nodes.push(StoredNode::pack(n));
            infos.push(Info { hash: h, data: 0 });
            table.insert(slot, h, i as u32, infos.iter().enumerate().map(|(j, info)| (j as u32, info.hash)));
        }
        for _ in 0..2 {
            for (i, (n, info)) in nodes.iter().zip(&infos).enumerate() {
                assert_eq!(table.find(info.hash, &n.unpack(), &nodes), Ok(i as u32));
            }
            assert!(table.find(0, &Node::of(E::Nat(u64::MAX)), &nodes).is_err());
            // Through half again a power of two and back.
            table.rebuild(LocalTable::step(table.slots.len()), infos.iter().enumerate().map(|(j, info)| (j as u32, info.hash)));
        }
    }

    #[test]
    fn owner_and_reader_follow_an_application_across_every_segment() {
        let mut st = crate::env::Store::empty();
        let name = st.names.of("Example.f");
        let empty = st.lv.list(&[]);
        let nodes = [E::Const(name, empty), E::BVar(1023), E::App(Expr(0), Expr(1))].map(Node::of);
        let full = 1024 << 8;
        let infos = nodes.iter().enumerate().map(|(i, n)| Info {
            hash: hash_node(n), data: if i == 0 { 0 } else { full },
        }).collect::<Vec<_>>();
        let table = build_table(nodes.len(), infos.iter().map(|i| i.hash));
        st.ex = Exprs::new(Base {
            nodes: BaseNodes::from_static(Box::leak(Box::new(nodes))), info: infos.leak(),
            properties: &[0, u16::MAX, u16::MAX], table: table.leak(),
        }, Vec::new(), Vec::new(), Vec::new());
        let checkpoint = st.app(Expr(2), Expr(0));
        st.set_checkpoint();
        let persisted = st.app(checkpoint, Expr(1));
        assert!(st.ex.is_persisted(persisted));
        let mut reader = st.publish().branch(Default::default());
        for store in [&mut st, &mut reader] {
            let tail = store.fvar(7);
            let spine = store.app(persisted, tail);
            assert!(store.is_app_of(spine, name, 4));
            assert!(!store.is_app_of(spine, name, 3));
            assert_eq!(store.app_arg_rev(spine, 0), tail);
            assert_eq!(store.app_arg(spine, 1), Expr(0));
            assert_eq!(store.app_arg(spine, 0), Expr(1));
            assert_eq!(store.ex.lbr(spine), 1024);
            assert!(store.ex.has_fvar(spine));
            assert!(!store.ex.has_fvar(persisted));
            assert_eq!(store.ex.lbr(Expr(2)), 1024);
            assert_eq!(store.app_head(Expr(2)), (Expr(0), 1));
        }
    }

    #[test]
    fn a_store_version_keeps_one_identity_for_terms_and_literals() {
        let mut st = crate::env::Store::empty();
        let name = st.names.of("Example.x");
        let u = st.lv.param(name);
        let head = st.cnst(name, &[u]);
        let source = st.ex.strs.intern("checkpoint".into());
        let a = st.mk(E::Str(source));
        let f = st.app(head, a);
        st.set_checkpoint();
        let wide = BigUint::from(1u32) << 90usize;
        let index = st.ex.proj_index(wide.clone());
        let proj = st.mk(E::Proj(name, index, f));
        let kv = st.kv(&[(name, KVal::Bool(true))]);
        let annotated = st.mk(E::MData(kv, proj));
        let text = st.ex.strs.intern("published".into());
        let value = st.mk(E::Str(text));
        let app = st.app(f, value);
        let ptr = st.ex.strs[text as usize].as_ptr() as usize;
        let NodeRef::Stored(node) = st.ex.lookup(app) else { panic!() };
        let node = node as *const _ as usize;
        let scratch = st.fvar(45);
        st.add_fvar_alias(46, 45);
        let published = st.publish();
        let terms = st.ex.publish();
        assert_eq!(terms.at(f).unwrap().0.view(), E::App(head, a));
        assert!(terms.at(scratch).is_none());
        drop(terms);
        let later = st.ex.strs.intern("only in owner".into());
        let owner = st.mk(E::Str(later));
        let old = std::thread::spawn(move || {
            let mut reader = published.branch(Default::default());
            assert_eq!(reader.fvar_root(46), 46);
            assert_eq!(reader.ex.find_fvar(45), None);
            let NodeRef::Stored(shared) = reader.ex.lookup(app) else { panic!() };
            assert_eq!(shared as *const _ as usize, node);
            assert_eq!(reader.ex.strs[text as usize].as_ptr() as usize, ptr);
            assert_eq!(reader.names.of("Example.x"), name);
            assert_eq!(reader.lv.param(name), u);
            assert_eq!(reader.cnst(name, &[u]), head);
            assert_eq!(reader.ex.strs.intern("checkpoint".into()), source);
            assert_eq!(reader.mk(E::Str(source)), a);
            assert_eq!(reader.app(head, a), f);
            assert_eq!(reader.ex.proj_index(wide), index);
            assert_eq!(reader.mk(E::Proj(name, index, f)), proj);
            assert_eq!(reader.kv(&[(name, KVal::Bool(true))]), kv);
            assert_eq!(reader.mk(E::MData(kv, proj)), annotated);
            assert_eq!(reader.ex.strs.intern("published".into()), text);
            assert_eq!(reader.app(f, value), app);
            assert_eq!(reader.ex.app_head(app), (head, 2));
            assert_eq!(reader.ex.intern_persisted_shared(&reader.lv, Node::of(E::App(f, value))), Some(app));
            let new = reader.ex.strs.intern("only in reader".into());
            assert_eq!(new, later);
            assert_eq!(reader.mk(E::Str(new)), owner);
            let private = reader.mvar(2);
            assert_eq!(private, scratch);
            let open = reader.app(app, private);
            assert!(reader.ex.has_mvar(open));
            reader.ex.rewind();
            assert_eq!(reader.fvar(6), scratch);
            assert_eq!(reader.get(scratch), E::FVar(6));
            assert_eq!(reader.get(owner), E::Str(new));
            assert_eq!(&*reader.ex.strs[new as usize], "only in reader");
            assert_eq!(reader.ex.strs.intern("only in owner".into()), new + 1);
            assert_eq!(reader.app(f, value), app);
        });
        assert_eq!(st.get(scratch), E::FVar(45));
        assert_eq!(&*st.ex.strs[later as usize], "only in owner");
        drop(st);
        old.join().unwrap();
    }

    #[test]
    fn a_store_version_sees_exactly_its_prefix_across_index_merges() {
        let mut st = crate::env::Store::empty();
        st.set_checkpoint();
        let known = st.nat_lit(9);
        let published = st.publish();
        let first = st.nat_lit(10);
        let last = (2 * OPEN_RUN + 30) as u64;
        for i in 11..=last { st.nat_lit(i); }
        let mut reader = published.branch(Default::default());
        assert_eq!(reader.nat_lit(9), known);
        assert_eq!(reader.nat_lit(last), first);
        assert_eq!(reader.nat_lit(10), Expr(first.0 + 1));
        assert_eq!(st.get(first), E::Nat(10));
        assert_eq!(reader.get(first), E::Nat(last));
    }

    #[test]
    fn published_run_filters_follow_their_own_directory_through_a_merge() {
        let mut st = crate::env::Store::empty();
        let initial = OPEN_RUN as u32 + 17;
        let known: Vec<_> = (0..initial).map(|i| st.ex.intern_persisted(&st.lv, Node::of(E::BVar(i))).unwrap()).collect();
        let directory = st.ex.pindex.borrow().runs.clone();
        let later: Vec<_> = (initial..2 * OPEN_RUN as u32 + 1)
            .map(|i| st.ex.intern_persisted(&st.lv, Node::of(E::BVar(i))).unwrap()).collect();
        let current = st.ex.pindex.borrow();
        assert!(Arc::ptr_eq(&directory.filter.0, &current.runs.filter.0));
        let nodes = st.ex.nodes.persisted();
        for (i, _) in known.iter().chain(&later).enumerate() {
            let node = Node::of(E::BVar(i as u32));
            let h = hash_node(&node);
            assert_eq!(directory.find(h, &node, &nodes[..known.len()]), (i < known.len()).then_some(i as u32));
            assert_eq!(current.runs.find(h, &node, nodes), Some(i as u32));
        }
    }

    #[test]
    fn published_expressions_exclude_local_and_later_ids() {
        let mut store = crate::env::Store::empty();
        let scratch = store.bvar(12);
        let before = store.persist(scratch).unwrap();
        let expected = store.ex.node(before);
        let view = store.ex.publish();
        let later = store.bvar(29);
        let later = store.persist(later).unwrap();
        drop(store);
        std::thread::spawn(move || {
            let (node, info) = view.at(before).unwrap();
            assert_eq!(node, expected);
            assert_eq!(info.lbr(), 13);
            assert!(view.at(scratch).is_none());
            assert!(view.at(later).is_none());
        }).join().unwrap();
    }

    #[test]
    fn wide_projection_index_survives_persistence_and_substitution() {
        let mut st = crate::env::Store::empty();
        let structure = st.names.of("P");
        let body = st.bvar(0);
        let wide = BigUint::from(1u32) << 80usize;
        let index = st.ex.proj_index(wide.clone());
        let e = st.mk(E::Proj(structure, index, body));
        assert_ne!(e, st.proj(structure, 0, body));
        assert_ne!(e, st.proj(structure, u32::MAX, body));

        let persisted = st.persist(e).unwrap();
        st.ex.rewind();
        let operand = st.nat_lit(7);
        let substituted = st.instantiate1(persisted, operand);
        let E::Proj(s, index, argument) = st.get(substituted) else { panic!("expected projection") };
        assert_eq!(s, structure);
        assert_eq!(argument, operand);
        assert_eq!(*st.ex.proj_index_value(index), wide);
        assert_eq!(index, st.ex.proj_index(wide));
    }

    #[test]
    fn large_instantiations_survive_growth_and_leave_with_the_declaration() {
        let mut st = crate::env::Store::empty();
        let ex = &mut st.ex;
        for i in 0..=1 << CACHE_KEEP_BITS {
            ex.inst1_put(Expr(i), Expr(1), Expr(i + 2));
        }
        assert!(ex.inst1.len() > 1 << CACHE_KEEP_BITS);
        for i in 0..=1 << CACHE_KEEP_BITS {
            assert_eq!(ex.inst1_get(Expr(i), Expr(1)), Some(Expr(i + 2)));
        }
        ex.rewind();
        assert_eq!(ex.inst1.len(), 1 << CACHE_MIN_BITS);
        assert_eq!(ex.inst1_get(Expr(0), Expr(1)), None);
        ex.inst1_put(Expr(0), Expr(1), Expr(3));
        assert_eq!(ex.inst1_get(Expr(0), Expr(1)), Some(Expr(3)));
    }

    #[test]
    fn exact_app_table_grows_local_table_before_non_app_index_overflows_mask() {
        let mut st = crate::env::Store::empty();
        let f = st.mk(E::FVar(1));
        let mut cur = f;
        for _ in 0..5000 {
            cur = st.app(cur, f);
        }
        let late_fvar = st.mk(E::FVar(694));
        assert_eq!(st.mk(E::FVar(694)), late_fvar);
        assert_eq!(st.ex.find_fvar(694), Some(late_fvar));
        let late_lam = st.mk(E::Lam(Name(1), BI::Default, f, late_fvar));
        assert_eq!(st.mk(E::Lam(Name(1), BI::Default, f, late_fvar)), late_lam);
        assert_eq!(st.app(cur, late_fvar), st.app(cur, late_fvar));
    }
}
