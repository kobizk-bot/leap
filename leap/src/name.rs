//! Interned hierarchical names. The names of a snapshot are a memory-mapped base with prebuilt hash tables
//! (see [`Names::save`]); names made later are kept in maps above it.
mod set;
pub use set::NameSet;

use hashbrown::HashTable;
use std::hash::BuildHasher;
use std::path::Path;
use std::sync::{Arc, RwLock};
use crate::shared::WriterIndex;

pub(crate) use leap_sys::mmap::{MapPrefix, MapVec, PersistedSlab, PublishedStrTable, Slab, StrTable, release_mmap_pages};

/// A name: an index into [`Names`]; 0 is the anonymous name.
#[repr(transparent)]
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug, Default, serde::Serialize, serde::Deserialize, bytemuck::Pod, bytemuck::Zeroable)]
pub struct Name(pub u32);

impl Name {
    pub const ANON: Name = Name(0);
    pub fn is_anon(self) -> bool {
        self.0 == 0
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Part {
    Str(u32),
    Num(u64),
}

/// A base name as stored: its prefix, whether its last component is a number, and the number or symbol.
#[repr(C)]
#[derive(Clone, Copy, bytemuck::Pod, bytemuck::Zeroable)]
struct BNode {
    pre: u32,
    num: u32,
    val: u64,
}

impl BNode {
    fn part(self) -> Part {
        if self.num != 0 { Part::Num(self.val) } else { Part::Str(self.val as u32) }
    }

    fn matches(self, pre: Name, p: Part) -> bool {
        self.pre == pre.0 && self.part() == p
    }
}

/// Backing for a snapshot's hash table: either leaked static mapping (`map_base`/`map_prefix`)
/// or an owned `Mmap` that unmaps cleanly on drop (`open_base`).
#[derive(Clone)]
enum TableSlice {
    Static(&'static [u32]),
    Mapped(Arc<memmap2::Mmap>),
}

impl Default for TableSlice {
    fn default() -> Self {
        Self::Static(&[])
    }
}

impl TableSlice {
    #[inline(always)]
    fn as_slice(&self) -> &[u32] {
        match self {
            Self::Static(s) => s,
            Self::Mapped(m) => bytemuck::cast_slice(m),
        }
    }
}

/// The hash tables of a snapshot's names and symbols, mapped from its files: open addressing over one more than
/// each id (0 for an empty slot); the anonymous name is not in its table.
#[derive(Clone, Default)]
struct Base {
    name_table: TableSlice,
    sym_table: TableSlice,
    names: usize,
    symbols: usize,
}

/// A reader's view of the names and their symbol bytes at one elaboration boundary.
#[derive(Clone)]
pub(crate) struct PublishedNames {
    nodes: MapPrefix<BNode>,
    depth: MapPrefix<u32>,
    syms: PublishedStrTable,
    symbols: usize,
    base: Base,
    zygote_map: Arc<HashTable<Name>>,
    zygote_str_map: Arc<HashTable<u32>>,
    map: Arc<RwLock<HashTable<Name>>>,
    str_map: Arc<RwLock<HashTable<u32>>>,
}

pub(crate) enum NameComponent<'a> {
    Str(&'a str),
    Num(u64),
}

/// A reader can keep spellings and hashes only across extensions
/// of the same immutable name prefix. Private IDs expire with the job.
#[derive(Default)]
pub(crate) struct NameBuffers {
    owner: std::sync::Weak<RwLock<HashTable<Name>>>,
    prefix_len: usize,
    of_map: crate::shared::LaneMap<Box<str>, Name>,
    hashes: LeanHashPages,
    nodes: MapVec<BNode>,
    depth: MapVec<u32>,
    syms: StrTable,
}

impl Names {
    pub(crate) fn into_buffers(mut self) -> NameBuffers {
        self.nodes.truncate(0);
        self.depth.truncate(0);
        self.syms.truncate(0);
        let owner = Arc::downgrade(&self.prefix.as_ref().expect("reader name prefix").map);
        let mut hashes = self.lean_hashes.into_inner();
        hashes.truncate(self.first_name);
        NameBuffers {
            owner, prefix_len: self.first_name, of_map: self.of_map, hashes,
            nodes: self.nodes, depth: self.depth, syms: self.syms,
        }
    }
}

impl PublishedNames {
    /// All ids up to this boundary are identical in both runtimes. Later
    /// interning happens in a private suffix, even if the owner kept growing.
    pub(crate) fn branch(self, buffers: NameBuffers) -> Names {
        let (of_map, hashes) = if buffers.prefix_len <= self.nodes.as_slice().len()
            && buffers.owner.ptr_eq(&Arc::downgrade(&self.map)) {
            (buffers.of_map, buffers.hashes)
        } else {
            Default::default()
        };
        Names {
            base: self.base.clone(),
            zygote_map: self.zygote_map.clone(),
            zygote_str_map: self.zygote_str_map.clone(),
            first_name: self.nodes.as_slice().len(),
            first_symbol: self.symbols,
            prefix: Some(Box::new(self)),
            nodes: buffers.nodes,
            depth: buffers.depth,
            syms: buffers.syms,
            map: Default::default(),
            str_map: Default::default(),
            of_map,
            zygote_lean_hashes: Default::default(),
            lean_hashes: std::cell::RefCell::new(hashes),
        }
    }

    pub(crate) fn component(&self, name: Name) -> Option<(Name, NameComponent<'_>)> {
        if name.is_anon() { return None; }
        let node = *self.nodes.as_slice().get(name.0 as usize)?;
        let part = match node.part() {
            Part::Str(id) => NameComponent::Str(self.syms.get(id)),
            Part::Num(value) => NameComponent::Num(value),
        };
        Some((Name(node.pre), part))
    }
}

#[derive(Default)]
pub struct Names {
    base: Base,
    prefix: Option<Box<PublishedNames>>,
    first_name: usize,
    first_symbol: usize,
    /// Names interned here, with ids starting at `first_name`.
    nodes: MapVec<BNode>,
    /// Number of components of each name.
    depth: MapVec<u32>,
    /// Names after the base, and in a lane those after the zygote's (`zygote_map`).
    map: WriterIndex<HashTable<Name>>,
    /// In a lane, the names after the base the zygote had when it forked the lane: read, never written, so the lane
    /// does not copy the zygote's pages of the table ([`Names::layer_for_lane`]).
    zygote_map: Arc<HashTable<Name>>,
    /// Symbol bytes and offsets from `first_symbol` onward.
    syms: StrTable,
    /// Symbols after the base, and in a lane those after the zygote's (`zygote_str_map`).
    str_map: WriterIndex<HashTable<u32>>,
    /// In a lane, the zygote's symbols after the base, read only.
    zygote_str_map: Arc<HashTable<u32>>,
    /// The names `of` made, by their dotted strings, layered for lanes.
    of_map: crate::shared::LaneMap<Box<str>, Name>,
    /// Lean computed hashes for the immutable names whose hash has been read (layered for lanes).
    zygote_lean_hashes: LeanHashPages,
    lean_hashes: std::cell::RefCell<LeanHashPages>,
}

const LEAN_HASH_PAGE_SHIFT: usize = 10;
const LEAN_HASH_PAGE_LEN: usize = 1 << LEAN_HASH_PAGE_SHIFT;
const LEAN_HASH_PAGE_MASK: usize = LEAN_HASH_PAGE_LEN - 1;

/// Paged direct-indexed cache of non-zero Lean `Name.hash` values (`0` = uncached).
#[derive(Default)]
struct LeanHashPages {
    pages: Vec<Option<Box<[u64; LEAN_HASH_PAGE_LEN]>>>,
}

impl LeanHashPages {
    fn truncate(&mut self, len: usize) {
        self.pages.truncate(len.div_ceil(LEAN_HASH_PAGE_LEN));
        let offset = len & LEAN_HASH_PAGE_MASK;
        if offset != 0 && let Some(Some(page)) = self.pages.get_mut(len >> LEAN_HASH_PAGE_SHIFT) {
            page[offset..].fill(0);
        }
    }

    #[inline(always)]
    fn get(&self, id: u32) -> u64 {
        let idx = id as usize;
        let page = idx >> LEAN_HASH_PAGE_SHIFT;
        match self.pages.get(page).and_then(|p| p.as_deref()) {
            Some(p) => p[idx & LEAN_HASH_PAGE_MASK],
            None => 0,
        }
    }

    #[inline(always)]
    fn set(&mut self, id: u32, h: u64) {
        if h == 0 {
            return;
        }
        let idx = id as usize;
        let page = idx >> LEAN_HASH_PAGE_SHIFT;
        if page >= self.pages.len() {
            self.pages.resize_with(page + 1, || None);
        }
        let slot = self.pages[page].get_or_insert_with(|| Box::new([0u64; LEAN_HASH_PAGE_LEN]));
        slot[idx & LEAN_HASH_PAGE_MASK] = h;
    }
}

fn part_hash(pre: Name, p: Part) -> u64 {
    let (num, val) = match p {
        Part::Str(s) => (0u64, s as u64),
        Part::Num(k) => (1, k),
    };
    ((pre.0 as u64) << 1 | num).wrapping_mul(0x9E37_79B9_7F4A_7C15) ^ val.wrapping_mul(0xC2B2_AE3D_27D4_EB4F)
}
fn str_hash(s: &str) -> u64 {
    // FNV-1a: fixed, as the tables are written to disk.
    let mut h: u64 = 0xcbf2_9ce4_8422_2325;
    for &b in s.as_bytes() {
        h = (h ^ b as u64).wrapping_mul(0x0100_0000_01b3);
    }
    h
}
fn slot(h: u64, len: usize) -> usize {
    (h.wrapping_mul(0x9E37_79B9_7F4A_7C15) >> 32) as usize & (len - 1)
}

#[repr(align(64))]
struct AlignedEmpty([u8; 64]);
static ALIGNED_EMPTY: AlignedEmpty = AlignedEmpty([0; 64]);

fn map(path: &Path) -> &'static [u8] {
    let f = std::fs::File::open(path).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
    if f.metadata().unwrap_or_else(|e| panic!("{}: {e}", path.display())).len() == 0 {
        return &ALIGNED_EMPTY.0[..0];
    }
    let m = crate::artifact::map_immutable(&f).expect("mmap");
    m.advise(memmap2::Advice::Random).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
    let m: &'static memmap2::Mmap = Box::leak(Box::new(m));
    &m[..]
}

impl Names {
    /// The structure census's bytes of an entry: its node and its depth.
    pub fn census_entry_bytes() -> usize { std::mem::size_of::<BNode>() + 4 }

    pub fn new() -> Self {
        let mut n = Names::default();
        n.nodes.push(BNode { pre: 0, num: 1, val: 0 });
        n.depth.push(0);
        n
    }
    pub fn len(&self) -> usize {
        self.first_name + self.nodes.len()
    }
    #[inline(always)]
    fn node(&self, n: Name) -> BNode {
        let i = n.0 as usize;
        // An inherited ID wraps past the local slice. The same bounds
        // check selects the table and validates the local index.
        self.nodes.as_slice().get(i.wrapping_sub(self.first_name)).copied()
            .unwrap_or_else(|| self.prefix.as_ref().unwrap().nodes.as_slice()[i])
    }
    /// Names interned beyond a published prefix are private to that read.
    #[inline]
    pub(crate) fn is_reader(&self) -> bool { self.prefix.is_some() }

    #[inline]
    pub(crate) fn is_stable(&self, n: Name) -> bool {
        self.prefix.is_none() || (n.0 as usize) < self.first_name
    }

    pub fn base_len(&self) -> usize {
        self.base.names
    }
    /// In a lane just forked from the zygote: the name and symbol tables the zygote filled become read-only layers
    /// under fresh ones the lane adds to, so that its interning writes no page it shares with the zygote.
    pub(crate) fn layer_for_lane(&mut self) {
        assert!(self.zygote_map.is_empty() && self.zygote_str_map.is_empty(), "a lane forked from a lane");
        assert!(self.prefix.is_none());
        self.zygote_map = Arc::new(self.map.replace_unpublished(Default::default()));
        self.zygote_str_map = Arc::new(self.str_map.replace_unpublished(Default::default()));
        self.of_map.layer_for_lane();
        self.zygote_lean_hashes = std::mem::take(self.lean_hashes.get_mut());
    }
    pub(crate) fn publish(&self) -> PublishedNames {
        assert!(self.prefix.is_none(), "only the command runtime publishes name versions");
        PublishedNames {
            nodes: self.nodes.publish_prefix(self.nodes.len()),
            depth: self.depth.publish_prefix(self.depth.len()),
            syms: self.syms.publish_prefix(),
            symbols: self.syms.len(),
            base: self.base.clone(),
            zygote_map: self.zygote_map.clone(),
            zygote_str_map: self.zygote_str_map.clone(),
            map: self.map.publish(),
            str_map: self.str_map.publish(),
        }
    }

    /// Lean's cached `Name.hash`, including the hashes of the prefix's components.
    pub fn lean_hash(&self, n: Name) -> u64 {
        fn compute(names: &Names, hashes: &mut LeanHashPages, n: Name) -> u64 {
            if n.is_anon() { return 1723; }
            let zh = names.zygote_lean_hashes.get(n.0);
            if zh != 0 { return zh; }
            let lh = hashes.get(n.0);
            if lh != 0 { return lh; }
            let prefix = compute(names, hashes, names.prefix(n));
            let component = match names.part(n) {
                Part::Str(s) => lean_rt::name::string_hash(names.sym_str(s).as_bytes()),
                Part::Num(v) => v,
            };
            let h = lean_rt::name::mix_hash(prefix, component);
            hashes.set(n.0, h);
            h
        }
        if n.is_anon() { return 1723; }
        let zh = self.zygote_lean_hashes.get(n.0);
        if zh != 0 { return zh; }
        compute(self, &mut self.lean_hashes.borrow_mut(), n)
    }
    /// The base's symbol `s`.
    fn base_sym(&self, s: &str) -> Option<u32> {
        let t = self.base.sym_table.as_slice();
        if t.is_empty() {
            return None;
        }
        let mut i = slot(str_hash(s), t.len());
        loop {
            if t[i] == 0 {
                return None;
            }
            let id = t[i] - 1;
            if self.sym_str(id) == s {
                return Some(id);
            }
            i = (i + 1) & (t.len() - 1);
        }
    }
    /// The base's name `pre.p`.
    fn base_find(&self, pre: Name, p: Part, hash: u64) -> Option<Name> {
        let t = self.base.name_table.as_slice();
        if pre.0 as usize >= self.base.names || matches!(p, Part::Str(s) if s as usize >= self.base.symbols) {
            return None;
        }
        let mut i = slot(hash, t.len());
        loop {
            if t[i] == 0 {
                return None;
            }
            let id = Name(t[i] - 1);
            if self.node(id).matches(pre, p) {
                return Some(id);
            }
            i = (i + 1) & (t.len() - 1);
        }
    }
    #[inline]
    fn inherited_symbol(&self, s: &str, hash: u64) -> Option<u32> {
        let same = |&id: &u32| self.sym_str(id) == s;
        self.zygote_str_map.find(hash, same).copied().or_else(|| {
            let prefix = self.prefix.as_ref()?;
            prefix.str_map.read().unwrap().find(hash, |id| (*id as usize) < self.first_symbol && same(id)).copied()
        })
    }

    pub fn find_sym(&self, s: &str) -> Option<u32> {
        if let Some(id) = self.base_sym(s) { return Some(id); }
        let hash = rustc_hash::FxBuildHasher.hash_one(s);
        self.inherited_symbol(s, hash).or_else(|| self.str_map.read(|map| {
            map.find(hash, |&id| self.sym_str(id) == s).copied()
        }))
    }
    pub fn sym(&mut self, s: &str) -> u32 {
        self.sym_shared(s)
    }
    pub(crate) fn sym_shared(&self, s: &str) -> u32 {
        if let Some(id) = self.base_sym(s) { return id; }
        let hash = rustc_hash::FxBuildHasher.hash_one(s);
        if let Some(id) = self.inherited_symbol(s, hash) { return id; }
        self.str_map.write(|map| {
            let entry = map.entry(hash, |&id| self.sym_str(id) == s, |&id| rustc_hash::FxBuildHasher.hash_one(self.sym_str(id)));
            *entry.or_insert_with(|| self.first_symbol as u32 + self.syms.push(s)).get()
        })
    }
    #[inline(always)]
    pub fn sym_str(&self, i: u32) -> &str {
        if (i as usize) < self.first_symbol {
            self.prefix.as_ref().unwrap().syms.get(i)
        } else {
            self.syms.get(i - self.first_symbol as u32)
        }
    }
    #[inline]
    fn inherited_name(&self, pre: Name, p: Part, hash: u64) -> Option<Name> {
        let same = |&id: &Name| self.node(id).matches(pre, p);
        self.zygote_map.find(hash, same).copied().or_else(|| {
            let prefix = self.prefix.as_ref()?;
            if !self.is_stable(pre) || matches!(p, Part::Str(s) if (s as usize) >= self.first_symbol) {
                return None;
            }
            prefix.map.read().unwrap().find(hash, |id| (id.0 as usize) < self.first_name && same(id)).copied()
        })
    }
    pub fn mk(&mut self, pre: Name, p: Part) -> Name {
        self.mk_shared(pre, p)
    }
    pub(crate) fn mk_shared(&self, pre: Name, p: Part) -> Name {
        let hash = part_hash(pre, p);
        if let Some(n) = self.base_find(pre, p, hash) { return n; }
        if let Some(n) = self.inherited_name(pre, p, hash) { return n; }
        self.map.write(|map| {
            let entry = map.entry(hash, |&id| self.node(id).matches(pre, p), |&id| {
                let node = self.node(id);
                part_hash(Name(node.pre), node.part())
            });
            *entry.or_insert_with(|| {
                let name = Name(self.len() as u32);
                let (num, val) = match p {
                    Part::Str(s) => (0, s as u64),
                    Part::Num(k) => (1, k),
                };
                self.nodes.push_shared(BNode { pre: pre.0, num, val });
                self.depth.push_shared(self.num_parts(pre) as u32 + 1);
                name
            }).get()
        })
    }
    pub(crate) fn str_shared(&self, pre: Name, s: &str) -> Name {
        let i = self.sym_shared(s);
        self.mk_shared(pre, Part::Str(i))
    }
    pub(crate) fn num_shared(&self, pre: Name, k: u64) -> Name {
        self.mk_shared(pre, Part::Num(k))
    }
    pub fn find(&self, pre: Name, p: Part) -> Option<Name> {
        self.find_part(pre, p, part_hash(pre, p))
    }
    fn find_part(&self, pre: Name, p: Part, hash: u64) -> Option<Name> {
        self.base_find(pre, p, hash)
            .or_else(|| self.inherited_name(pre, p, hash))
            .or_else(|| self.map.read(|map| map.find(hash, |&id| self.node(id).matches(pre, p)).copied()))
    }
    pub fn find_str(&self, pre: Name, s: &str) -> Option<Name> {
        self.find(pre, Part::Str(self.find_sym(s)?))
    }
    pub fn str(&mut self, pre: Name, s: &str) -> Name {
        let i = self.sym(s);
        self.mk(pre, Part::Str(i))
    }
    pub fn num(&mut self, pre: Name, k: u64) -> Name {
        self.mk(pre, Part::Num(k))
    }
    /// The name with the given dot-separated components (no escaping).
    pub fn of(&mut self, s: &str) -> Name {
        if let Some(&n) = self.of_map.get(s) {
            return n;
        }
        let mut n = Name::ANON;
        for c in s.split('.') {
            n = self.str(n, c);
        }
        if self.is_stable(n) { self.of_map.insert(s.into(), n); }
        n
    }
    #[inline]
    pub fn prefix(&self, n: Name) -> Name {
        Name(self.node(n).pre)
    }
    #[inline]
    pub fn part(&self, n: Name) -> Part {
        self.node(n).part()
    }
    /// The last component as a string, if it is one.
    pub fn last_str(&self, n: Name) -> Option<&str> {
        if n.is_anon() {
            return None;
        }
        match self.part(n) {
            Part::Str(s) => Some(self.sym_str(s)),
            Part::Num(_) => None,
        }
    }
    pub fn parts(&self, mut n: Name) -> Vec<Part> {
        let mut v = Vec::new();
        while !n.is_anon() {
            v.push(self.part(n));
            n = self.prefix(n);
        }
        v.reverse();
        v
    }
    pub fn num_parts(&self, n: Name) -> usize {
        let i = n.0 as usize;
        self.depth.as_slice().get(i.wrapping_sub(self.first_name)).copied()
            .unwrap_or_else(|| self.prefix.as_ref().unwrap().depth.as_slice()[i]) as usize
    }
    pub fn root(&self, mut n: Name) -> Name {
        while !n.is_anon() && !self.prefix(n).is_anon() {
            n = self.prefix(n);
        }
        n
    }
    /// Lean's `Name.appendCore`: the components of `b` after those of `a`.
    pub fn append(&mut self, a: Name, b: Name) -> Name {
        if a.is_anon() {
            return b;
        }
        if b.is_anon() {
            return a;
        }
        let pre = self.prefix(b);
        let p = self.part(b);
        let pre = self.append(a, pre);
        self.mk(pre, p)
    }
    /// For a name with macro scopes (`has_macro_scopes`), split it into `(base, has_scope_suffix)` matching
    /// Lean's `extractMacroScopes` + `MacroScopesView.review`: `None` without macro scopes; `Some((base, true))`
    /// when `_@` is present and there is at least one numeric scope after `_hyg`; `Some((base, false))` when
    /// `extractMacroScopes` yields empty scopes (no numeric scope after `_hyg`, or missing `_@`, whose default
    /// view has `name = Name::ANON`), so `review` emits no scope suffix.
    fn split_macro_scopes(&self, n: Name) -> Option<(Name, bool)> {
        if !self.has_macro_scopes(n) {
            return None;
        }
        let mut tail = n;
        let mut has_nums = false;
        while !tail.is_anon() && matches!(self.part(tail), Part::Num(_)) {
            has_nums = true;
            tail = self.prefix(tail);
        }
        let mut m = self.prefix(tail);
        while !m.is_anon() {
            if let Part::Str(s) = self.part(m)
                && self.sym_str(s) == "_@"
            {
                return Some((self.prefix(m), has_nums));
            }
            m = self.prefix(m);
        }
        Some((Name::ANON, false))
    }
    /// Lean's `Name.append`: append the base names and carry the macro scopes to the end.
    pub fn append_scoped(&mut self, a: Name, b: Name) -> Name {
        match (self.split_macro_scopes(a), self.split_macro_scopes(b)) {
            (Some(_), Some(_)) => Name::ANON,
            (Some((a_base, keep)), None) => {
                let scopes = keep.then(|| self.strip_prefix(a_base, a).unwrap_or(Name::ANON));
                let base = self.append(a_base, b);
                self.append(base, scopes.unwrap_or(Name::ANON))
            }
            (None, Some((b_base, keep))) => {
                let scopes = keep.then(|| self.strip_prefix(b_base, b).unwrap_or(Name::ANON));
                let base = self.append(a, b_base);
                self.append(base, scopes.unwrap_or(Name::ANON))
            }
            (None, None) => self.append(a, b),
        }
    }
    /// Append an atomic string component, propagating the namespace's macro scopes.
    pub fn str_scoped(&mut self, namespace: Name, suffix: &str) -> Name {
        if !self.has_macro_scopes(namespace) { return self.str(namespace, suffix); }
        let component = self.str(Name::ANON, suffix);
        self.append_scoped(namespace, component)
    }
    /// Look up an existing suffixed name, carrying the namespace's macro scopes to the end.
    pub fn find_str_scoped(&self, namespace: Name, suffix: &str) -> Option<Name> {
        let (base, keep) = self.split_macro_scopes(namespace).unwrap_or((namespace, false));
        let mut name = self.find_str(base, suffix)?;
        if keep {
            let mut scope = Vec::new();
            let mut n = namespace;
            while n != base {
                scope.push(self.part(n));
                n = self.prefix(n);
            }
            for part in scope.into_iter().rev() { name = self.find(name, part)?; }
        }
        Some(name)
    }
    pub fn is_prefix_of(&self, p: Name, mut n: Name) -> bool {
        let (lp, mut ln) = (self.num_parts(p), self.num_parts(n));
        while ln > lp {
            n = self.prefix(n);
            ln -= 1;
        }
        n == p
    }
    /// `n` with prefix `p` removed, if `p` is a prefix.
    pub fn strip_prefix(&mut self, p: Name, n: Name) -> Option<Name> {
        if n == p {
            return Some(Name::ANON);
        }
        if n.is_anon() {
            return None;
        }
        let pre = self.prefix(n);
        let part = self.part(n);
        let r = self.strip_prefix(p, pre)?;
        Some(self.mk(r, part))
    }
    /// Lean's `Name.appendAfter`: `n`'s last string component extended by `suffix`, in the name before its macro
    /// scopes when it has some (`modifyBase`).
    pub fn append_after(&mut self, n: Name, suffix: &str) -> Name {
        let mut tail = n;
        while !tail.is_anon() && matches!(self.part(tail), Part::Num(_)) {
            tail = self.prefix(tail);
        }
        let mut base = n;
        if self.last_str(tail) == Some("_hyg") {
            let mut p = self.prefix(tail);
            while !p.is_anon() {
                if self.last_str(p) == Some("_@") {
                    base = self.prefix(p);
                    break;
                }
                p = self.prefix(p);
            }
        }
        let out = match self.last_str(base) {
            Some(s) => self.str(self.prefix(base), &format!("{s}{suffix}")),
            None => self.str(base, suffix),
        };
        // `MacroScopesView.review` emits a suffix only when there are numeric scopes.
        if base == n || tail == n {
            return out;
        }
        let scopes = self.strip_prefix(base, n).expect("macro scope prefix");
        self.append(out, scopes)
    }
    /// Lean's `Name.hasMacroScopes`: the last string component, after any numerals, is the `_hyg` marker.
    pub fn has_macro_scopes(&self, mut n: Name) -> bool {
        while !n.is_anon() {
            match self.part(n) {
                Part::Str(s) => return self.sym_str(s) == "_hyg",
                Part::Num(_) => n = self.prefix(n),
            }
        }
        false
    }
    /// Lean's `Name.eraseMacroScopes`: for a name with macro scopes, the components before its last `_@`.
    pub fn erase_macro_scopes(&self, n: Name) -> Name {
        if !self.has_macro_scopes(n) {
            return n;
        }
        let mut m = n;
        while !m.is_anon() {
            if let Part::Str(s) = self.part(m)
                && self.sym_str(s) == "_@"
            {
                return self.prefix(m);
            }
            m = self.prefix(m);
        }
        Name::ANON
    }
    /// Whether some component starts with `_` (Lean's `isInternal`).
    pub fn is_internal(&self, mut n: Name) -> bool {
        while !n.is_anon() {
            if let Part::Str(s) = self.part(n)
                && self.sym_str(s).starts_with('_')
            {
                return true;
            }
            n = self.prefix(n);
        }
        false
    }
    pub fn is_private(&self, n: Name) -> bool {
        let r = self.root(n);
        self.last_str(r) == Some("_private")
    }
    pub fn display(&self, n: Name) -> String {
        if n.is_anon() {
            return "[anonymous]".into();
        }
        let mut s = String::new();
        for (i, p) in self.parts(n).into_iter().enumerate() {
            if i > 0 {
                s.push('.');
            }
            match p {
                Part::Str(x) => s.push_str(self.sym_str(x)),
                Part::Num(k) => s.push_str(&k.to_string()),
            }
        }
        s
    }

    /// The number of symbols.
    pub fn sym_count(&self) -> usize {
        self.first_symbol + self.syms.len()
    }
    /// The hash tables of every name and symbol, as `map_base` reads them.
    fn tables(&self) -> (Vec<u32>, Vec<u32>) {
        let n = self.len();
        let nsyms = self.sym_count() as u32;
        let mut name_table = vec![0u32; (2 * n).next_power_of_two()];
        for i in 1..n as u32 {
            let mut j = slot(part_hash(self.prefix(Name(i)), self.part(Name(i))), name_table.len());
            while name_table[j] != 0 {
                j = (j + 1) & (name_table.len() - 1);
            }
            name_table[j] = i + 1;
        }
        let mut sym_table = vec![0u32; (2 * nsyms as usize).max(2).next_power_of_two()];
        for i in 0..nsyms {
            let mut j = slot(str_hash(self.sym_str(i)), sym_table.len());
            while sym_table[j] != 0 {
                j = (j + 1) & (sym_table.len() - 1);
            }
            sym_table[j] = i + 1;
        }
        (name_table, sym_table)
    }
    /// Write every name and symbol to `dir` as a base for `map_base`, with its hash tables.
    pub fn save(&self, dir: &Path) -> std::io::Result<()> {
        assert!(self.prefix.is_none(), "only the command runtime writes a name snapshot");
        let (name_table, sym_table) = self.tables();
        let write = |f: &str, b: &[u8]| crate::env::replace(&dir.join(f), b);
        write("name_nodes.bin", bytemuck::cast_slice(self.nodes.as_slice()))?;
        write("name_depth.bin", bytemuck::cast_slice(self.depth.as_slice()))?;
        write("sym_end.bin", bytemuck::cast_slice(self.syms.ends()))?;
        write("sym_bytes.bin", self.syms.bytes())?;
        write("name_table.bin", bytemuck::cast_slice(&name_table))?;
        write("sym_table.bin", bytemuck::cast_slice(&sym_table))
    }
    /// The first `names` names and `syms` symbols that `save` wrote to `dir`, mapped, with hash tables of their own.
    pub fn map_prefix(dir: &Path, names: usize, syms: usize) -> Names {
        let mut n = Names {
            nodes: MapVec::of_file(&dir.join("name_nodes.bin")),
            depth: MapVec::of_file(&dir.join("name_depth.bin")),
            syms: StrTable::of_files(&dir.join("sym_bytes.bin"), &dir.join("sym_end.bin")),
            ..Default::default()
        };
        assert!(names <= n.nodes.len() && syms <= n.syms.len(), "a prefix beyond the snapshot's names");
        n.nodes.truncate(names);
        n.depth.truncate(names);
        n.syms.truncate(syms);
        let (name_table, sym_table) = n.tables();
        n.base = Base {
            name_table: TableSlice::Static(Vec::leak(name_table)),
            sym_table: TableSlice::Static(Vec::leak(sym_table)),
            names,
            symbols: syms,
        };
        n
    }
    /// The names `save` wrote to `dir`, mapped (leaking hash table mmaps for process-lifetime snapshots).
    pub fn map_base(dir: &Path) -> Names {
        let nodes = MapVec::of_file(&dir.join("name_nodes.bin"));
        let syms = StrTable::of_files(&dir.join("sym_bytes.bin"), &dir.join("sym_end.bin"));
        let base = Base {
            name_table: TableSlice::Static(bytemuck::cast_slice(map(&dir.join("name_table.bin")))),
            sym_table: TableSlice::Static(bytemuck::cast_slice(map(&dir.join("sym_table.bin")))),
            names: nodes.len(),
            symbols: syms.len(),
        };
        Names {
            base,
            nodes,
            depth: MapVec::of_file(&dir.join("name_depth.bin")),
            syms,
            ..Default::default()
        }
    }
    /// Like [`Self::map_base`], but owns its hash-table mappings so dropping the returned [`Names`]
    /// unmaps every file cleanly. Validates node/depth/symbol/hash-table invariants and returns `None`
    /// if any required file is missing or malformed.
    pub fn try_open_base(dir: &Path) -> Option<Names> {
        let map_table = |path: std::path::PathBuf| -> Option<TableSlice> {
            let f = std::fs::File::open(&path).ok()?;
            let len = f.metadata().ok()?.len();
            if len == 0 {
                return Some(TableSlice::Static(&[]));
            }
            if len % 4 != 0 || !(len / 4).is_power_of_two() {
                return None;
            }
            let m = crate::artifact::map_immutable(&f).ok()?;
            if m.len() as u64 != len {
                return None;
            }
            let _ = m.advise(memmap2::Advice::Random);
            Some(TableSlice::Mapped(Arc::new(m)))
        };
        let nodes = MapVec::<BNode>::try_of_file(&dir.join("name_nodes.bin"))?;
        let depth = MapVec::<u32>::try_of_file(&dir.join("name_depth.bin"))?;
        let syms = StrTable::try_of_files(&dir.join("sym_bytes.bin"), &dir.join("sym_end.bin"))?;
        if nodes.is_empty() || nodes.len() != depth.len() {
            return None;
        }
        let nodes_s = nodes.as_slice();
        let depth_s = depth.as_slice();
        if nodes_s[0].pre != 0 || nodes_s[0].num != 1 || nodes_s[0].val != 0 || depth_s[0] != 0 {
            return None;
        }
        let n_syms = syms.len();
        for i in 1..nodes_s.len() {
            let node = nodes_s[i];
            let pre = node.pre as usize;
            if pre >= i {
                return None;
            }
            if node.num == 0 {
                if node.val > u32::MAX as u64 || (node.val as usize) >= n_syms {
                    return None;
                }
            }
            if depth_s[pre].checked_add(1) != Some(depth_s[i]) {
                return None;
            }
        }
        let name_table = map_table(dir.join("name_table.bin"))?;
        let sym_table = map_table(dir.join("sym_table.bin"))?;
        // Validate open-addressing tables: non-empty when populated, at least one empty (0) slot so
        // linear probing always terminates, exact occupancy, and lookup completeness for every base
        // name and symbol so suffix interning can never split name identity.
        let nt = name_table.as_slice();
        if nodes_s.len() > 1 {
            if nt.is_empty() {
                return None;
            }
            let mut occupied = 0usize;
            for &entry in nt {
                if entry != 0 {
                    let id = (entry - 1) as usize;
                    if id == 0 || id >= nodes_s.len() {
                        return None;
                    }
                    occupied += 1;
                }
            }
            if occupied != nodes_s.len() - 1 || occupied == nt.len() {
                return None;
            }
            let mask = nt.len() - 1;
            for id in 1..nodes_s.len() {
                let node = nodes_s[id];
                let mut j = slot(part_hash(Name(node.pre), node.part()), nt.len());
                let want = (id as u32) + 1;
                loop {
                    let entry = nt[j];
                    if entry == 0 {
                        return None;
                    }
                    if entry == want {
                        break;
                    }
                    j = (j + 1) & mask;
                }
            }
        } else if nt.iter().any(|&e| e != 0) {
            return None;
        }
        let st = sym_table.as_slice();
        if n_syms > 0 {
            if st.is_empty() {
                return None;
            }
            let mut occupied = 0usize;
            for &entry in st {
                if entry != 0 {
                    if (entry - 1) as usize >= n_syms {
                        return None;
                    }
                    occupied += 1;
                }
            }
            if occupied != n_syms || occupied == st.len() {
                return None;
            }
            let mask = st.len() - 1;
            for id in 0..n_syms {
                let mut j = slot(str_hash(syms.get(id as u32)), st.len());
                let want = (id as u32) + 1;
                loop {
                    let entry = st[j];
                    if entry == 0 {
                        return None;
                    }
                    if entry == want {
                        break;
                    }
                    j = (j + 1) & mask;
                }
            }
        } else if st.iter().any(|&e| e != 0) {
            return None;
        }
        let base = Base {
            name_table,
            sym_table,
            names: nodes_s.len(),
            symbols: n_syms,
        };
        Some(Names { base, nodes, depth, syms, ..Default::default() })
    }

    /// Content fingerprint of the first `count` interned names (`0..count`), independent of any
    /// additional symbols/names interned afterwards.
    pub(crate) fn prefix_fingerprint(&self, count: usize) -> Option<[u8; 32]> {
        if count > self.len() {
            return None;
        }
        let mut h = blake3::Hasher::new();
        h.update(b"LEAP-NAMES-PREFIX-V1");
        h.update(&(count as u64).to_le_bytes());
        for i in 0..count {
            let node = self.node(Name(i as u32));
            h.update(&node.pre.to_le_bytes());
            if node.num == 0 {
                h.update(&[0u8]);
                if i > 0 {
                    let s = self.sym_str(node.val as u32).as_bytes();
                    h.update(&(s.len() as u64).to_le_bytes());
                    h.update(s);
                }
            } else {
                h.update(&[1u8]);
                h.update(&node.val.to_le_bytes());
            }
        }
        Some(*h.finalize().as_bytes())
    }
}

/// Interned names appended after a shared snapshot, in their allocation order.
#[derive(serde::Serialize, serde::Deserialize)]
pub(crate) struct NameDelta(Vec<(Name, Component)>);

#[derive(serde::Serialize, serde::Deserialize)]
enum Component { Str(String), Num(u64) }

impl NameDelta {
    pub(crate) fn capture(names: &Names, first: usize) -> Self {
        Self::capture_range(names, first, names.len())
    }

    pub(crate) fn capture_range(names: &Names, first: usize, end: usize) -> Self {
        Self((first..end).map(|i| {
            let n = Name(i as u32);
            (names.prefix(n), match names.part(n) {
                Part::Str(s) => Component::Str(names.sym_str(s).to_string()), Part::Num(k) => Component::Num(k),
            })
        }).collect())
    }

    pub(crate) fn restore(self, names: &mut Names) {
        let first = names.len();
        for (i, (prefix, part)) in self.0.into_iter().enumerate() {
            let n = match part { Component::Str(s) => names.str(prefix, &s), Component::Num(k) => names.num(prefix, k) };
            assert_eq!(n.0 as usize, first + i, "cached name table");
        }
    }

    pub(crate) fn len(&self) -> usize {
        self.0.len()
    }

    /// Whether [`Self::restore`] into `names` gives each entry the next id: every prefix earlier than its entry, no two
    /// entries alike and none of a prefix `names` has already holding a name `names` has.
    pub(crate) fn fits(&self, names: &Names) -> bool {
        let first = names.len();
        let mut seen = rustc_hash::FxHashSet::default();
        self.prefixes_valid(first) && self.0.iter().all(|(prefix, part)| {
            let key = (prefix.0, match part { Component::Str(s) => (0u8, s.as_str(), 0u64), Component::Num(k) => (1, "", *k) });
            seen.insert(key) && ((prefix.0 as usize) >= first || match part {
                Component::Str(s) => names.find_str(*prefix, s).is_none(),
                Component::Num(k) => names.find(*prefix, Part::Num(*k)).is_none(),
            })
        })
    }

    /// Validate that every entry's prefix lies strictly before its own original id (`orig_first + i`),
    /// so [`Self::remap_from`] cannot fail mid-interning.
    pub(crate) fn prefixes_valid(&self, orig_first: usize) -> bool {
        self.0.iter().enumerate().all(|(i, (prefix, _))| (prefix.0 as usize) < orig_first + i)
    }

    /// Intern a `NameDelta` captured at `orig_first` into `names`, where ids `0..base_env_names` are identical
    /// to the original table and ids `base_env_names..orig_first` map through `mid_remap`.
    /// Returns the remapped [`Name`] for each original id `orig_first + i`.
    pub(crate) fn remap_from(
        self,
        orig_first: usize,
        base_env_names: usize,
        mid_remap: &[Name],
        names: &mut Names,
    ) -> Option<Vec<Name>> {
        if orig_first != base_env_names + mid_remap.len() || !self.prefixes_valid(orig_first) {
            return None;
        }
        let mut out = Vec::with_capacity(self.0.len());
        for (prefix, part) in self.0 {
            let pid = prefix.0 as usize;
            let mapped_pre = if pid < base_env_names {
                prefix
            } else if pid < orig_first {
                mid_remap[pid - base_env_names]
            } else {
                out[pid - orig_first]
            };
            let n = match part {
                Component::Str(s) => names.str(mapped_pre, &s),
                Component::Num(k) => names.num(mapped_pre, k),
            };
            out.push(n);
        }
        Some(out)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn lean_hash_matches_runtime_computed_fields_across_name_extensions() {
        use lean_rt::name::{anonymous, hash, mk_num, mk_str};
        let mut names = Names::new();
        let mut prefix = Name::ANON;
        let mut object = anonymous().to_owned();
        for i in 0..64u64 {
            let prefix_hash = names.lean_hash(prefix);
            if i % 3 == 0 {
                prefix = names.mk(prefix, Part::Num(i));
                object = mk_num(object, i);
            } else {
                let text = format!("α_component_{i}");
                let sym = names.sym(&text);
                prefix = names.mk(prefix, Part::Str(sym));
                object = mk_str(object, &text);
            }
            assert_eq!(names.lean_hash(prefix), hash(object.borrow()));
            assert_eq!(names.lean_hash(names.prefix(prefix)), prefix_hash);
            assert_eq!(names.lean_hash(prefix), hash(object.borrow()));
            let sibling = names.str(prefix, "sibling");
            let sibling_object = mk_str(object.clone(), "sibling");
            assert_eq!(names.lean_hash(sibling), hash(sibling_object.borrow()));
        }
        assert_eq!(names.lean_hash(Name::ANON), 1723);
    }

    #[test]
    fn macro_scopes_are_only_at_a_names_end() {
        let mut names = Names::new();
        let scopes = names.of("pos.Ok.some._@.M._hyg");
        let scoped = names.num(scopes, 85);
        let tag = names.str(scoped, "isFalse");
        let nested = names.of("x._@.M._hygCtx._hyg._@.N._hyg");
        let nested = names.num(nested, 3);
        assert!(names.has_macro_scopes(scoped));
        assert_eq!(names.erase_macro_scopes(scoped), names.of("pos.Ok.some"));
        assert!(!names.has_macro_scopes(tag));
        assert_eq!(names.erase_macro_scopes(tag), tag);
        assert_eq!(names.erase_macro_scopes(nested), names.of("x._@.M._hygCtx._hyg"));

        // Malformed `_hyg` without `_@` (or without trailing numeric scopes) drops the suffix in
        // `append_scoped` / `str_scoped` / `find_str_scoped`, matching Lean's `Name.append`.
        let bare = names.of("x._hyg");
        let bare = names.num(bare, 3);
        let b = names.of("b");
        assert_eq!(names.append_scoped(bare, b), b);
        assert_eq!(names.str_scoped(bare, "b"), b);
        assert_eq!(names.find_str_scoped(bare, "b"), Some(b));
        let empty_scopes = names.of("x._@.M._hyg");
        let xb = names.of("x.b");
        assert_eq!(names.append_scoped(empty_scopes, b), xb);
        assert_eq!(names.find_str_scoped(empty_scopes, "b"), Some(xb));
    }

    #[test]
    fn mapped_names_and_prefixes_intern_identically_with_appended_components() {
        let dir = std::env::temp_dir().join(format!("leap-names-{}", std::process::id()));
        std::fs::create_dir(&dir).unwrap();
        let mut names = Names::new();
        let a = names.of("Base.child");
        let count = names.len();
        let symbols = names.syms.len();
        names.of("Future.only");
        names.save(&dir).unwrap();
        for mut mapped in [Names::map_base(&dir), Names::map_prefix(&dir, count, symbols)] {
            assert_eq!(mapped.of("Base.child"), a);
            let extension = mapped.of("Added.child");
            let numbered = mapped.num(extension, 73);
            assert_eq!(mapped.append(Name::ANON, numbered), numbered);
            assert_eq!(mapped.append(extension, Name::ANON), extension);
            let tail = mapped.of("Tail.more");
            let appended = mapped.append(extension, tail);
            assert_eq!(mapped.display(appended), "Added.child.Tail.more");
            for name in [a, extension, numbered, appended] {
                assert_eq!(mapped.mk(mapped.prefix(name), mapped.part(name)), name);
                assert_eq!(mapped.find(mapped.prefix(name), mapped.part(name)), Some(name));
            }
            let first = mapped.len();
            assert_eq!(mapped.append(extension, tail), appended);
            assert_eq!(mapped.len(), first);
        }
        std::fs::remove_dir_all(dir).unwrap();
    }

    #[test]
    fn try_open_base_and_name_delta_remap_match_full_table() {
        let dir = std::env::temp_dir().join(format!("leap-name-open-base-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();

        // Build base table + save.
        let mut base = Names::new();
        let a = base.of("Base.Alpha");
        let b = base.num(a, 7);
        let c = base.of("Base.Beta.Gamma");
        let base_env_names = base.len();
        base.save(&dir).unwrap();

        // Simulate base snapshot load -> mid_delta (module names) -> export_delta (parser names).
        let mut base_loaded = Names::try_open_base(&dir).expect("open base");
        assert_eq!(base_loaded.len(), base_env_names);
        let m1 = base_loaded.of("ModOnly.One");
        let m2 = base_loaded.of("ModOnly.Two");
        let mid_delta = NameDelta::capture(&base_loaded, base_env_names);
        let orig_first = base_loaded.len();
        let e1 = base_loaded.str(m1, "ParserDecl");
        let e2 = base_loaded.num(e1, 3);
        let e3 = base_loaded.str(b, "OnBase");
        let export_delta = NameDelta::capture(&base_loaded, orig_first);

        // Now build extended table: base + workspace names inserted BEFORE mid/export names.
        let mut ext = Names::try_open_base(&dir).expect("open base for extend");
        let ws1 = ext.of("Workspace.NewMod");
        let ws2 = ext.str(c, "WsSub");
        assert!(ws1.0 as usize >= base_env_names && ws2.0 as usize >= base_env_names);
        // Save extended table and reopen to verify owned mmaps + resave parity.
        let dir2 = dir.join("ext");
        std::fs::create_dir_all(&dir2).unwrap();
        ext.save(&dir2).unwrap();
        let mut ext_reloaded = Names::try_open_base(&dir2).expect("reopen ext");
        assert_eq!(ext_reloaded.display(a), "Base.Alpha");
        assert_eq!(ext_reloaded.display(b), "Base.Alpha.7");
        assert_eq!(ext_reloaded.display(ws1), "Workspace.NewMod");
        assert_eq!(ext_reloaded.display(ws2), "Base.Beta.Gamma.WsSub");

        // Remap mid_delta and export_delta into ext_reloaded.
        let mid_remap = mid_delta.remap_from(base_env_names, base_env_names, &[], &mut ext_reloaded).unwrap();
        let exp_remap = export_delta.remap_from(orig_first, base_env_names, &mid_remap, &mut ext_reloaded).unwrap();
        let resolve = |old: Name| -> Name {
            let id = old.0 as usize;
            if id < base_env_names {
                old
            } else if id < orig_first {
                mid_remap[id - base_env_names]
            } else {
                exp_remap[id - orig_first]
            }
        };
        assert_eq!(ext_reloaded.display(resolve(m1)), "ModOnly.One");
        assert_eq!(ext_reloaded.display(resolve(m2)), "ModOnly.Two");
        assert_eq!(ext_reloaded.display(resolve(e1)), "ModOnly.One.ParserDecl");
        assert_eq!(ext_reloaded.display(resolve(e2)), "ModOnly.One.ParserDecl.3");
        assert_eq!(ext_reloaded.display(resolve(e3)), "Base.Alpha.7.OnBase");

        // Out-of-bounds prefix fails cleanly without panicking.
        let bad = NameDelta(vec![(Name(99999), Component::Str("x".into()))]);
        assert!(!bad.prefixes_valid(base_env_names));
        assert!(bad.remap_from(base_env_names, base_env_names, &[], &mut ext_reloaded).is_none());

        // Prefix fingerprint of base matches prefix of extended table, and differs when components differ.
        assert_eq!(base_loaded.prefix_fingerprint(base_env_names), ext_reloaded.prefix_fingerprint(base_env_names));
        let mut alt = Names::new();
        let _ = alt.of("Base.Different");
        let _ = alt.num(Name(1), 7);
        let _ = alt.of("Base.Beta.Gamma");
        assert_eq!(alt.len(), base_env_names);
        assert_ne!(alt.prefix_fingerprint(base_env_names), base_loaded.prefix_fingerprint(base_env_names));

        // Malformed files in try_open_base must return None instead of panicking.
        let bad_utf8 = dir.join("bad-utf8");
        std::fs::create_dir_all(&bad_utf8).unwrap();
        base.save(&bad_utf8).unwrap();
        std::fs::write(bad_utf8.join("sym_bytes.bin"), vec![0xffu8; std::fs::metadata(bad_utf8.join("sym_bytes.bin")).unwrap().len() as usize]).unwrap();
        assert!(Names::try_open_base(&bad_utf8).is_none());

        let bad_full_ht = dir.join("bad-full-ht");
        std::fs::create_dir_all(&bad_full_ht).unwrap();
        base.save(&bad_full_ht).unwrap();
        let nt_len = std::fs::metadata(bad_full_ht.join("name_table.bin")).unwrap().len() as usize / 4;
        let full_nt = vec![2u32; nt_len];
        std::fs::write(bad_full_ht.join("name_table.bin"), bytemuck::cast_slice(&full_nt)).unwrap();
        assert!(Names::try_open_base(&bad_full_ht).is_none());

        let bad_oob_ht = dir.join("bad-oob-ht");
        std::fs::create_dir_all(&bad_oob_ht).unwrap();
        base.save(&bad_oob_ht).unwrap();
        let mut st_bad = vec![0u32; std::fs::metadata(bad_oob_ht.join("sym_table.bin")).unwrap().len() as usize / 4];
        st_bad[0] = 999_999;
        std::fs::write(bad_oob_ht.join("sym_table.bin"), bytemuck::cast_slice(&st_bad)).unwrap();
        assert!(Names::try_open_base(&bad_oob_ht).is_none());

        // All-zero name_table or sym_table for populated tables must fail lookup completeness.
        let bad_zero_nt = dir.join("bad-zero-nt");
        std::fs::create_dir_all(&bad_zero_nt).unwrap();
        base.save(&bad_zero_nt).unwrap();
        let zero_nt = vec![0u32; std::fs::metadata(bad_zero_nt.join("name_table.bin")).unwrap().len() as usize / 4];
        std::fs::write(bad_zero_nt.join("name_table.bin"), bytemuck::cast_slice(&zero_nt)).unwrap();
        assert!(Names::try_open_base(&bad_zero_nt).is_none());

        let bad_zero_st = dir.join("bad-zero-st");
        std::fs::create_dir_all(&bad_zero_st).unwrap();
        base.save(&bad_zero_st).unwrap();
        let zero_st = vec![0u32; std::fs::metadata(bad_zero_st.join("sym_table.bin")).unwrap().len() as usize / 4];
        std::fs::write(bad_zero_st.join("sym_table.bin"), bytemuck::cast_slice(&zero_st)).unwrap();
        assert!(Names::try_open_base(&bad_zero_st).is_none());

        // Unreferenced trailing symbol bytes must fail validation.
        let bad_trail = dir.join("bad-trail");
        std::fs::create_dir_all(&bad_trail).unwrap();
        base.save(&bad_trail).unwrap();
        let mut sb = std::fs::read(bad_trail.join("sym_bytes.bin")).unwrap();
        sb.extend_from_slice(b"junk");
        std::fs::write(bad_trail.join("sym_bytes.bin"), &sb).unwrap();
        assert!(Names::try_open_base(&bad_trail).is_none());

        let _ = std::fs::remove_dir_all(&dir);
    }
}

#[cfg(test)]
mod publication_tests {
    use super::*;

    #[test]
    fn a_name_version_shares_spelling_and_keeps_private_interning_local() {
        let mut names = Names::new();
        let base = names.of("Base.Name");
        names.layer_for_lane();
        let first = names.of("First.item");
        let shared = names.publish();
        let expected = names.prefix_fingerprint(names.len());
        let addr = names.sym_str(names.find_sym("item").unwrap()).as_ptr() as usize;
        let second = names.of("Second.later");
        let later = names.publish();
        let work = std::thread::spawn(move || {
            let mut reader = shared.branch(Default::default());
            assert_eq!(reader.prefix_fingerprint(reader.len()), expected);
            assert_eq!(reader.of("Base.Name"), base);
            assert_eq!(reader.find_str(reader.prefix(first), "item"), Some(first));
            assert_eq!(reader.sym_str(reader.find_sym("item").unwrap()).as_ptr() as usize, addr);
            assert_eq!(reader.of("First.item"), first);
            assert_eq!(reader.find_sym("later"), None);
            let private = reader.of("Worker.scratch");
            assert_eq!(private, second);
            assert_eq!(reader.display(private), "Worker.scratch");
            let nested = reader.num_shared(first, 9);
            assert_eq!(reader.num_parts(nested), 3);
            assert_eq!(reader.num(first, 9), nested);
            for i in 0..8000 { reader.num(private, i); }
            assert_eq!(reader.find_str(Name::ANON, "Second"), None);
            assert_eq!(later.branch(Default::default()).of("Second.later"), second);
        });
        for i in 0..8000 { names.num(second, i); }
        assert_eq!(names.find_sym("scratch"), None);
        drop(names);
        work.join().unwrap();
    }

    #[test]
    fn a_reader_keeps_hashes_and_spellings_only_for_the_same_name_prefix() {
        let mut owner = Names::new();
        let base = owner.of("base");
        let earlier = owner.publish();
        let mut reader = owner.publish().branch(Default::default());
        let hash = reader.lean_hash(base);
        let private = reader.of("private");
        let private_hash = reader.lean_hash(private);
        let buffers = reader.into_buffers();
        let added = owner.of("added");
        assert_eq!(private, added);
        let mut reader = owner.publish().branch(buffers);
        assert_eq!(reader.lean_hash(base), hash);
        assert_ne!(reader.of("private"), added);
        assert_eq!(reader.of("added"), added);
        assert_eq!(reader.lean_hash(added), owner.lean_hash(added));
        assert_ne!(reader.lean_hash(added), private_hash);

        let mut reader = earlier.branch(reader.into_buffers());
        assert_eq!(reader.of("different"), added);
        assert_ne!(reader.of("added"), added);
        reader.of("base");
        reader.lean_hash(base);
        let mut other = Names::new();
        assert_eq!(other.of("other"), base);
        let mut reader = other.publish().branch(reader.into_buffers());
        assert_eq!(reader.lean_hash(base), other.lean_hash(base));
        assert_ne!(reader.of("base"), base);
    }

    #[test]
    fn published_names_keep_their_spelling_and_exclude_later_names() {
        let mut names = Names::new();
        let prefix = names.str(Name::ANON, "Compiler");
        let old = names.num(prefix, 12);
        let published = names.publish();
        let new = names.str(old, "later");
        drop(names);
        std::thread::spawn(move || {
            assert!(matches!(published.component(old), Some((p, NameComponent::Num(12))) if p == prefix));
            assert!(matches!(published.component(prefix), Some((Name::ANON, NameComponent::Str("Compiler")))));
            assert!(published.component(new).is_none());
        }).join().unwrap();
    }

    #[test]
    fn persisted_slab_prefix_is_stable_across_append_and_release() {
        const LOCAL_CAP: usize = crate::expr::LOCAL_CAP;
        let mut slab = Slab::<u64, LOCAL_CAP>::new(2);
        slab.persist(17);
        let prefix = slab.persisted_prefix();
        let ready = std::sync::Barrier::new(2);
        std::thread::scope(|scope| {
            let ready_ref = &ready;
            let read = scope.spawn(move || {
                ready_ref.wait();
                assert_eq!(prefix.as_slice(), &[17]);
            });
            slab.persist(29);
            assert_eq!(slab.persisted(), &[17, 29]);
            drop(slab);
            ready.wait();
            read.join().unwrap();
        });
    }
}

/// A name as the JSON array of its components (stock's exports write names so).
pub fn name_json(names: &Names, n: Name) -> serde_json::Value {
    let mut parts = Vec::new();
    let mut cur = n;
    while cur != Name::ANON {
        parts.push(match names.part(cur) {
            Part::Str(s) => serde_json::Value::String(names.sym_str(s).to_string()),
            Part::Num(k) => serde_json::json!(k),
        });
        cur = names.prefix(cur);
    }
    parts.reverse();
    serde_json::Value::Array(parts)
}
