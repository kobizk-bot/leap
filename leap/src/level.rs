//! Interned universe levels and level lists.
#![forbid(unsafe_code)]
use crate::name::{MapPrefix, MapVec, Name, Names, Part};
use rustc_hash::FxHashMap;
use crate::shared::WriterIndex;
use std::sync::{Arc, RwLock};

const LEVEL_FRONT_BITS: u32 = 10;
const LEVEL_LIST_FRONT_BITS: u32 = 10;

#[derive(Clone, Copy, Default)]
struct LevelListFront {
    l0: u32,
    l1: u32,
    res: u32,
    epoch: u64,
}

#[derive(Clone, Copy)]
struct LevelFront {
    node: LNode,
    level: Level,
    epoch: u64,
}

impl Default for LevelFront {
    fn default() -> Self {
        Self { node: LNode::Zero, level: Level(0), epoch: 0 }
    }
}

/// The order of universe metavariables `Level.normLt` sorts by: Lean compares their names.
pub type MVarLt<'a> = &'a dyn Fn(u32, u32) -> bool;

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Default, PartialOrd, Ord)]
pub struct Level(pub u32);

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum LNode {
    Zero,
    Succ(Level),
    Max(Level, Level),
    IMax(Level, Level),
    Param(Name),
    MVar(u32),
}

/// An interned list of levels; 0 is the empty list.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Default)]
pub struct Levels(pub u32);

pub const HAS_MVAR: u8 = 1;
pub const HAS_PARAM: u8 = 2;

type LevelVec<T> = MapVec<T, { u32::MAX as usize + 1 }>;

#[derive(Clone)]
struct LevelPrefix {
    nodes: MapPrefix<LNode>,
    flags: MapPrefix<u8>,
    lists: MapPrefix<(u32, u32)>,
    list_data: MapPrefix<Level>,
    list_flags: MapPrefix<u8>,
}

impl LevelPrefix {
    fn level(&self, index: usize) -> Option<(LNode, u8)> {
        Some((*self.nodes.as_slice().get(index)?, self.flags.as_slice()[index]))
    }

    fn list(&self, index: usize) -> Option<(&[Level], u8)> {
        let (start, len) = *self.lists.as_slice().get(index)?;
        Some((&self.list_data.as_slice()[start as usize..(start + len) as usize], self.list_flags.as_slice()[index]))
    }
}

/// Lasting levels and lists at the command boundary. Readers consult the
/// shared indices only for ids in these two immutable segments.
#[derive(Clone)]
pub(crate) struct PublishedLevels {
    base: LevelPrefix,
    persisted: LevelPrefix,
    map: Arc<RwLock<hashbrown::HashTable<Level>>>,
    list_map: Arc<RwLock<hashbrown::HashTable<Levels>>>,
}

/// A reader owns the reservations and front caches across jobs. There
/// must be no live entries or references into the previous environment.
pub(crate) struct LevelBuffers(LevelStore);

impl Default for LevelBuffers {
    fn default() -> Self { Self(LevelStore::empty()) }
}

impl LevelStore {
    pub(crate) fn into_buffers(mut self) -> LevelBuffers {
        self.prefix = None;
        self.nodes.truncate(0);
        self.flags.truncate(0);
        self.lists.truncate(0);
        self.list_data.truncate(0);
        self.list_flags.truncate(0);
        self.pnodes.truncate(0);
        self.pflags.truncate(0);
        self.plists.truncate(0);
        self.plist_data.truncate(0);
        self.plist_flags.truncate(0);
        self.map.write(|map| map.clear());
        self.list_map.write(|map| map.clear());
        self.invalidate_front();
        self.invalidate_list_front();
        self.base = (0, 0, 0);
        LevelBuffers(self)
    }
}

impl PublishedLevels {
    pub(crate) fn branch(self, LevelBuffers(mut store): LevelBuffers) -> LevelStore {
        store.first = (self.base.nodes.as_slice().len(), self.base.lists.as_slice().len());
        store.pfirst = (self.persisted.nodes.as_slice().len(), self.persisted.lists.as_slice().len());
        store.prefix = Some(Box::new(self));
        store.persist_closed();
        store
    }

    pub(crate) fn level(&self, level: Level) -> Option<(LNode, u8)> {
        if level.0 < PERSIST_BASE {
            self.base.level(level.0 as usize)
        } else {
            self.persisted.level((level.0 - PERSIST_BASE) as usize)
        }
    }

    pub(crate) fn list(&self, levels: Levels) -> Option<(&[Level], u8)> {
        if levels.0 < PERSIST_BASE {
            self.base.list(levels.0 as usize)
        } else {
            self.persisted.list((levels.0 - PERSIST_BASE) as usize)
        }
    }
}

pub struct LevelStore {
    prefix: Option<Box<PublishedLevels>>,
    /// First private node and list in each segment. Checkpoint lengths
    /// inside the store are relative to the beginning of the private suffix.
    first: (usize, usize),
    pfirst: (usize, usize),
    nodes: LevelVec<LNode>,
    flags: LevelVec<u8>,
    map: WriterIndex<hashbrown::HashTable<Level>>,
    front: Box<[LevelFront]>,
    front_epoch: std::cell::Cell<u64>,
    lists: LevelVec<(u32, u32)>,
    list_data: LevelVec<Level>,
    list_flags: LevelVec<u8>,
    list_map: WriterIndex<hashbrown::HashTable<Levels>>,
    list_front: Box<[LevelListFront]>,
    list_front_epoch: std::cell::Cell<u64>,
    /// Checkpoint for per-declaration truncation.
    base: (usize, usize, usize),
    /// The persistent segment, with ids from `PERSIST_BASE`, kept across declarations.
    pnodes: LevelVec<LNode>,
    pflags: LevelVec<u8>,
    plists: LevelVec<(u32, u32)>,
    plist_data: LevelVec<Level>,
    plist_flags: LevelVec<u8>,
    /// Whether a level without metavariables, and a list of lasting levels, are made in the persistent segment
    /// ([`LevelStore::persist_closed`]).
    closed_persisted: bool,
}

const PERSIST_BASE: u32 = crate::expr::PERSIST_BASE;

impl Default for LevelStore {
    fn default() -> Self {
        Self::new()
    }
}

impl LevelStore {
    pub const ZERO: Level = Level(0);
    fn empty() -> Self {
        LevelStore {
            prefix: None,
            first: (0, 0),
            pfirst: (0, 0),
            nodes: LevelVec::default(),
            flags: LevelVec::default(),
            map: Default::default(),
            front: vec![LevelFront::default(); 1 << LEVEL_FRONT_BITS].into_boxed_slice(),
            front_epoch: std::cell::Cell::new(1),
            lists: LevelVec::default(),
            list_data: LevelVec::default(),
            list_flags: LevelVec::default(),
            list_map: Default::default(),
            list_front: vec![LevelListFront::default(); 1 << LEVEL_LIST_FRONT_BITS].into_boxed_slice(),
            list_front_epoch: std::cell::Cell::new(1),
            base: (0, 0, 0),
            pnodes: LevelVec::default(),
            pflags: LevelVec::default(),
            plists: LevelVec::default(),
            plist_data: LevelVec::default(),
            plist_flags: LevelVec::default(),
            closed_persisted: false,
        }
    }
    pub fn new() -> Self {
        let mut s = Self::empty();
        s.lists.push((0, 0));
        s.list_flags.push(0);
        s.mk(LNode::Zero);
        s.list_map.write(|map| { map.insert_unique(Self::hash_levels(&[]), Levels(0), |_| Self::hash_levels(&[])); });
        s.checkpoint();
        s
    }
    #[inline(always)]
    fn hash_lnode(n: LNode) -> u64 {
        let (tag, a, b) = match n {
            LNode::Zero => (0u64, 0u64, 0u64),
            LNode::Succ(x) => (1, x.0 as u64, 0),
            LNode::Max(x, y) => (2, x.0 as u64, y.0 as u64),
            LNode::IMax(x, y) => (3, x.0 as u64, y.0 as u64),
            LNode::Param(x) => (4, x.0 as u64, 0),
            LNode::MVar(x) => (5, x as u64, 0),
        };
        let mut h = (tag | (a << 32)).wrapping_mul(0x9E37_79B9_7F4A_7C15);
        h ^= b;
        h = h.wrapping_mul(0xBF58_476D_1CE4_E5B9);
        h ^ (h >> 31)
    }

    #[inline(always)]
    fn invalidate_front(&self) {
        self.front_epoch.set(self.front_epoch.get() + 1);
    }

    #[inline]
    fn invalidate_list_front(&self) {
        self.list_front_epoch.set(self.list_front_epoch.get() + 1);
    }

    #[inline]
    pub fn mk(&mut self, n: LNode) -> Level {
        let h = Self::hash_lnode(n);
        let slot = (h >> (64 - LEVEL_FRONT_BITS)) as usize;
        let ep = self.front_epoch.get();
        let f = self.front[slot];
        if f.epoch == ep && f.node == n {
            return f.level;
        }
        let l = self.mk_slow(n, h);
        self.front[slot] = LevelFront { node: n, level: l, epoch: self.front_epoch.get() };
        l
    }

    #[inline(never)]
    fn mk_slow(&mut self, n: LNode, h: u64) -> Level {
        if let Some(l) = self.find_level(h, n) { return l; }
        let flags = self.node_flags(n);
        if self.closed_persisted && flags & HAS_MVAR == 0 {
            return self.intern_persisted_shared(n).expect("persistent level segment full");
        }
        assert!(self.len() < PERSIST_BASE as usize, "local level segment full");
        let l = Level(self.len() as u32);
        self.nodes.push(n);
        self.flags.push(flags);
        self.map.write(|map| { map.insert_unique(h, l, |&id| Self::hash_lnode(self.get(id))); });
        l
    }
    fn find_level(&self, h: u64, n: LNode) -> Option<Level> {
        self.map.read(|map| map.find(h, |&id| self.get(id) == n).copied()).or_else(|| {
            let prefix = self.prefix.as_ref()?;
            prefix.map.read().unwrap().find(h, |&id| prefix.level(id).is_some_and(|(node, _)| node == n)).copied()
        })
    }
    fn node_flags(&self, n: LNode) -> u8 {
        match n {
            LNode::Zero => 0,
            LNode::Succ(a) => self.flags(a),
            LNode::Max(a, b) | LNode::IMax(a, b) => self.flags(a) | self.flags(b),
            LNode::Param(_) => HAS_PARAM,
            LNode::MVar(_) => HAS_MVAR,
        }
    }
    /// Lean's `Level.hash` (its `Level.Data`'s low 32 bits). A metavariable's is of its native id, since native level
    /// metavariables have no Lean name.
    pub fn lean_hash(&self, names: &Names, l: Level) -> u64 {
        use lean_rt::name::mix_hash;
        let h = match self.get(l) {
            LNode::Zero => 2221,
            LNode::MVar(i) => mix_hash(2237, mix_hash(0, i as u64)),
            LNode::Param(n) => mix_hash(2239, names.lean_hash(n)),
            LNode::Succ(a) => mix_hash(2243, self.lean_hash(names, a)),
            LNode::Max(a, b) => mix_hash(2251, mix_hash(self.lean_hash(names, a), self.lean_hash(names, b))),
            LNode::IMax(a, b) => mix_hash(2267, mix_hash(self.lean_hash(names, a), self.lean_hash(names, b))),
        };
        h as u32 as u64
    }
    #[inline]
    pub fn get(&self, l: Level) -> LNode {
        let i = l.0 as usize;
        self.nodes.as_slice().get(i.wrapping_sub(self.first.0)).copied()
            .unwrap_or_else(|| self.nonlocal_level(l))
    }
    #[inline]
    pub fn flags(&self, l: Level) -> u8 {
        let i = l.0 as usize;
        self.flags.as_slice().get(i.wrapping_sub(self.first.0)).copied()
            .unwrap_or_else(|| self.nonlocal_flags(l))
    }
    // Keep node and flag loads independent in the persistent segment too.
    // An inherited ID wraps past the private slice and selects the published prefix.
    #[inline(never)]
    fn nonlocal_level(&self, l: Level) -> LNode {
        let i = (l.0 as usize).wrapping_sub(PERSIST_BASE as usize + self.pfirst.0);
        self.pnodes.as_slice().get(i).copied()
            .unwrap_or_else(|| self.prefix.as_ref().unwrap().level(l).unwrap().0)
    }
    #[inline(never)]
    fn nonlocal_flags(&self, l: Level) -> u8 {
        let i = (l.0 as usize).wrapping_sub(PERSIST_BASE as usize + self.pfirst.0);
        self.pflags.as_slice().get(i).copied()
            .unwrap_or_else(|| self.prefix.as_ref().unwrap().level(l).unwrap().1)
    }
    /// Whether `l` outlives the declaration: made before the checkpoint, or persisted.
    pub fn is_lasting(&self, l: Level) -> bool {
        (l.0 as usize) < self.first.0 + self.base.0 || l.0 >= PERSIST_BASE
    }
    /// `l` copied into the persistent segment (its subterms first); `None` when the segment is full.
    /// Levels with metavariables are per-declaration and must not be persisted.
    pub fn persist(&mut self, l: Level) -> Option<Level> {
        assert!(!self.has_mvar(l), "persisting a level with metavariables");
        if self.is_lasting(l) {
            return Some(l);
        }
        let n = match self.get(l) {
            LNode::Succ(a) => LNode::Succ(self.persist(a)?),
            LNode::Max(a, b) => LNode::Max(self.persist(a)?, self.persist(b)?),
            LNode::IMax(a, b) => LNode::IMax(self.persist(a)?, self.persist(b)?),
            n => n,
        };
        self.intern_persisted_shared(n)
    }
    /// Intern a lasting level node (all children lasting, no mvars) into the persistent segment through `&self`.
    pub(crate) fn intern_persisted_shared(&self, n: LNode) -> Option<Level> {
        let h = Self::hash_lnode(n);
        if let Some(p) = self.find_level(h, n) && self.is_lasting(p) {
            return Some(p);
        }
        let p = Level(PERSIST_BASE.checked_add(u32::try_from(self.persisted_len().0).ok()?)?);
        let f = self.node_flags(n);
        self.pnodes.push_shared(n);
        self.pflags.push_shared(f);
        self.map.write(|map| {
            if let Some(slot) = map.find_mut(h, |&id| self.get(id) == n) {
                *slot = p;
            } else {
                map.insert_unique(h, p, |&id| Self::hash_lnode(self.get(id)));
            }
        });
        self.invalidate_front();
        Some(p)
    }
    /// Only the published prefix has stable IDs between reads on the same worker.
    #[inline]
    pub(crate) fn is_stable(&self, l: Level) -> bool {
        if self.prefix.is_none() { return self.is_lasting(l); }
        (l.0 as usize) < self.first.0 || (l.0.wrapping_sub(PERSIST_BASE) as usize) < self.pfirst.0
    }

    #[inline]
    pub(crate) fn list_is_stable(&self, ls: Levels) -> bool {
        if self.prefix.is_none() { return self.list_is_lasting(ls); }
        (ls.0 as usize) < self.first.1 || (ls.0.wrapping_sub(PERSIST_BASE) as usize) < self.pfirst.1
    }

    /// Whether `ls` outlives the declaration, as `is_lasting`.
    pub fn list_is_lasting(&self, ls: Levels) -> bool {
        (ls.0 as usize) < self.first.1 + self.base.1 || ls.0 >= PERSIST_BASE
    }
    #[inline]
    fn hash_levels(ls: &[Level]) -> u64 {
        use std::hash::BuildHasher;
        rustc_hash::FxBuildHasher.hash_one(ls)
    }
    fn find_list(&self, h: u64, ls: &[Level]) -> Option<Levels> {
        self.list_map.read(|map| map.find(h, |&id| self.list_get(id) == ls).copied()).or_else(|| {
            let prefix = self.prefix.as_ref()?;
            prefix.list_map.read().unwrap().find(h, |&id| prefix.list(id).is_some_and(|(list, _)| list == ls)).copied()
        })
    }
    /// A level list copied into the persistent segment, as `persist`.
    pub fn persist_list(&mut self, ls: Levels) -> Option<Levels> {
        if self.list_is_lasting(ls) {
            return Some(ls);
        }
        let v: Vec<Level> = self.list_get(ls).to_vec();
        let mut pv = Vec::with_capacity(v.len());
        for l in v {
            pv.push(self.persist(l)?);
        }
        self.intern_list_persisted_shared(&pv)
    }
    /// Intern a lasting level list into the persistent segment through `&self`.
    pub(crate) fn intern_list_persisted_shared(&self, ls: &[Level]) -> Option<Levels> {
        if ls.is_empty() {
            return Some(Levels(0));
        }
        let h = Self::hash_levels(ls);
        if let Some(p) = self.find_list(h, ls) && self.list_is_lasting(p) { return Some(p); }
        let id = Levels(PERSIST_BASE.checked_add(u32::try_from(self.persisted_len().1).ok()?)?);
        let start = u32::try_from(self.plist_data.len()).ok()?;
        let len = u32::try_from(ls.len()).ok()?;
        start.checked_add(len)?;
        self.plist_data.extend_from_slice_shared(ls);
        self.plists.push_shared((start, len));
        let f = ls.iter().fold(0, |f, &l| f | self.flags(l));
        self.plist_flags.push_shared(f);
        self.list_map.write(|map| {
            match map.entry(h, |&k| self.list_get(k) == ls, |&k| Self::hash_levels(self.list_get(k))) {
                hashbrown::hash_table::Entry::Occupied(mut e) => { *e.get_mut() = id; self.invalidate_list_front(); }
                hashbrown::hash_table::Entry::Vacant(e) => { e.insert(id); }
            }
        });
        Some(id)
    }
    pub(crate) fn publish(&self) -> PublishedLevels {
        assert!(self.prefix.is_none(), "only the command runtime publishes level versions");
        let (nodes, lists, data) = self.base;
        PublishedLevels {
            map: self.map.publish(),
            list_map: self.list_map.publish(),
            base: LevelPrefix {
                nodes: self.nodes.publish_prefix(nodes), flags: self.flags.publish_prefix(nodes),
                lists: self.lists.publish_prefix(lists), list_data: self.list_data.publish_prefix(data),
                list_flags: self.list_flags.publish_prefix(lists),
            },
            persisted: LevelPrefix {
                nodes: self.pnodes.publish_prefix(self.pnodes.len()),
                flags: self.pflags.publish_prefix(self.pflags.len()),
                lists: self.plists.publish_prefix(self.plists.len()),
                list_data: self.plist_data.publish_prefix(self.plist_data.len()),
                list_flags: self.plist_flags.publish_prefix(self.plist_flags.len()),
            },
        }
    }

    /// The numbers of persisted levels and level lists.
    pub fn persisted_len(&self) -> (usize, usize) {
        (self.pfirst.0 + self.pnodes.len(), self.pfirst.1 + self.plists.len())
    }
    pub fn has_mvar(&self, l: Level) -> bool {
        self.flags(l) & HAS_MVAR != 0
    }
    pub fn has_param(&self, l: Level) -> bool {
        self.flags(l) & HAS_PARAM != 0
    }
    pub fn len(&self) -> usize {
        self.first.0 + self.nodes.len()
    }
    pub fn succ(&mut self, l: Level) -> Level {
        self.mk(LNode::Succ(l))
    }
    pub fn param(&mut self, n: Name) -> Level {
        self.mk(LNode::Param(n))
    }
    pub fn mvar(&mut self, i: u32) -> Level {
        self.mk(LNode::MVar(i))
    }
    pub fn one(&mut self) -> Level {
        self.succ(Self::ZERO)
    }
    pub fn of_nat(&mut self, k: u64) -> Level {
        let mut l = Self::ZERO;
        for _ in 0..k {
            l = self.succ(l);
        }
        l
    }
    pub fn add_offset(&mut self, mut l: Level, k: u64) -> Level {
        for _ in 0..k {
            l = self.succ(l);
        }
        l
    }
    pub fn max_raw(&mut self, a: Level, b: Level) -> Level {
        self.mk(LNode::Max(a, b))
    }
    pub fn imax_raw(&mut self, a: Level, b: Level) -> Level {
        self.mk(LNode::IMax(a, b))
    }
    /// The offset view: `l = base + k`.
    pub fn offset(&self, mut l: Level) -> (Level, u64) {
        let mut k = 0;
        while let LNode::Succ(a) = self.get(l) {
            l = a;
            k += 1;
        }
        (l, k)
    }
    pub fn is_zero(&self, l: Level) -> bool {
        l == Self::ZERO
    }
    pub fn is_always_zero(&self, l: Level) -> bool {
        match self.get(l) {
            LNode::Zero => true,
            LNode::Max(a, b) => self.is_always_zero(a) && self.is_always_zero(b),
            LNode::IMax(_, b) => self.is_always_zero(b),
            _ => false,
        }
    }
    pub fn is_never_zero(&self, l: Level) -> bool {
        match self.get(l) {
            LNode::Zero | LNode::Param(_) | LNode::MVar(_) => false,
            LNode::Succ(_) => true,
            LNode::Max(a, b) => self.is_never_zero(a) || self.is_never_zero(b),
            LNode::IMax(_, b) => self.is_never_zero(b),
        }
    }
    pub fn to_nat(&self, l: Level) -> Option<u64> {
        let (b, k) = self.offset(l);
        (b == Self::ZERO).then_some(k)
    }
    /// `max` with Lean's cheap simplifications (`mkLevelMax'`).
    pub fn max(&mut self, u: Level, v: Level) -> Level {
        // `v ≤ u` syntactically: `v` explicit with at most `u`'s offset, or a component of `u = max u₁ u₂`.
        let subsumes = |s: &Self, u: Level, v: Level| -> bool {
            if s.to_nat(v).is_some() && s.offset(u).1 >= s.offset(v).1 {
                return true;
            }
            matches!(s.get(u), LNode::Max(a, b) if s.same_level(a, v) || s.same_level(b, v))
        };
        if self.same_level(u, v) {
            return u;
        }
        if self.is_zero(u) {
            return v;
        }
        if self.is_zero(v) {
            return u;
        }
        if subsumes(self, u, v) {
            return u;
        }
        if subsumes(self, v, u) {
            return v;
        }
        let ((ub, uk), (vb, vk)) = (self.offset(u), self.offset(v));
        if self.same_level(ub, vb) {
            return if uk >= vk { u } else { v };
        }
        self.max_raw(u, v)
    }
    /// `max` as the C++ `mk_max` builds it, which `instantiateMVars` rebuilds levels with: unlike `mkLevelMax'`, it
    /// keeps `max 1 (u+1)` (an explicit level is dropped only beside another explicit one), and drops a level only
    /// beside a `max` that has it as an argument.
    pub fn max_core(&mut self, u: Level, v: Level) -> Level {
        if let (Some(a), Some(b)) = (self.to_nat(u), self.to_nat(v)) {
            return if a >= b { u } else { v };
        }
        if self.same_level(u, v) || self.is_zero(v) {
            return u;
        }
        if self.is_zero(u) {
            return v;
        }
        if matches!(self.get(v), LNode::Max(a, b) if self.same_level(a, u) || self.same_level(b, u)) {
            return v;
        }
        if matches!(self.get(u), LNode::Max(a, b) if self.same_level(a, v) || self.same_level(b, v)) {
            return u;
        }
        let ((ub, uk), (vb, vk)) = (self.offset(u), self.offset(v));
        if self.same_level(ub, vb) {
            return if uk > vk { u } else { v };
        }
        self.max_raw(u, v)
    }
    /// `imax` as the C++ `mk_imax` builds it (with `max_core`): `imax 0 u` and `imax 1 u` are `u`.
    pub fn imax_core(&mut self, u: Level, v: Level) -> Level {
        if self.is_never_zero(v) {
            self.max_core(u, v)
        } else if self.is_zero(v) || self.is_zero(u) || self.to_nat(u) == Some(1) {
            v
        } else if self.same_level(u, v) {
            u
        } else {
            self.imax_raw(u, v)
        }
    }
    pub fn imax(&mut self, u: Level, v: Level) -> Level {
        if self.is_never_zero(v) {
            self.max(u, v)
        } else if self.is_zero(v) || self.is_zero(u) {
            v
        } else if self.same_level(u, v) {
            u
        } else {
            self.imax_raw(u, v)
        }
    }
    #[inline]
    pub fn list(&mut self, ls: &[Level]) -> Levels {
        if ls.is_empty() {
            return Levels(0);
        }
        if ls.len() <= 2 {
            let l0 = ls[0].0;
            let l1 = if ls.len() == 2 { ls[1].0 } else { u32::MAX };
            let slot = ((u64::from(l0) | (u64::from(l1) << 32)).wrapping_mul(0x9E37_79B9_7F4A_7C15) >> (64 - LEVEL_LIST_FRONT_BITS)) as usize;
            let ep = self.list_front_epoch.get();
            let f = self.list_front[slot];
            if f.epoch == ep && f.l0 == l0 && f.l1 == l1 {
                return Levels(f.res);
            }
            let id = self.list_slow(ls);
            self.list_front[slot] = LevelListFront { l0, l1, res: id.0, epoch: self.list_front_epoch.get() };
            return id;
        }
        self.list_slow(ls)
    }

    #[inline(never)]
    fn list_slow(&mut self, ls: &[Level]) -> Levels {
        let h = Self::hash_levels(ls);
        if let Some(l) = self.find_list(h, ls) { return l; }
        if self.closed_persisted && ls.iter().all(|&l| self.is_lasting(l)) {
            return self.intern_list_persisted_shared(ls).expect("persistent level list segment full");
        }
        assert!(self.list_len() < PERSIST_BASE as usize, "local level list segment full");
        let id = Levels(self.list_len() as u32);
        let start = self.list_data.len() as u32;
        self.list_data.extend_from_slice(ls);
        self.lists.push((start, ls.len() as u32));
        let f = ls.iter().fold(0, |f, &l| f | self.flags(l));
        self.list_flags.push(f);
        self.list_map.write(|map| { map.insert_unique(h, id, |&k| Self::hash_levels(self.list_get(k))); });
        id
    }
    /// Structural equality across local and persistent level nodes.
    pub fn same_level(&self, a: Level, b: Level) -> bool {
        if a == b {
            return true;
        }
        match (self.get(a), self.get(b)) {
            (LNode::Succ(x), LNode::Succ(y)) => self.same_level(x, y),
            (LNode::Max(x, y), LNode::Max(u, v)) | (LNode::IMax(x, y), LNode::IMax(u, v)) => self.same_level(x, u) && self.same_level(y, v),
            (x, y) => x == y,
        }
    }
    pub fn same_levels(&self, a: Levels, b: Levels) -> bool {
        if a == b {
            return true;
        }
        let (a, b) = (self.list_get(a), self.list_get(b));
        a.len() == b.len() && a.iter().zip(b).all(|(&u, &v)| self.same_level(u, v))
    }

    #[inline]
    pub fn list_get(&self, l: Levels) -> &[Level] {
        let i = (l.0 as usize).wrapping_sub(self.first.1);
        if let Some(&(s, n)) = self.lists.as_slice().get(i) {
            &self.list_data.as_slice()[s as usize..(s + n) as usize]
        } else {
            self.nonlocal_list(l)
        }
    }
    #[inline]
    pub fn list_flags(&self, l: Levels) -> u8 {
        let i = (l.0 as usize).wrapping_sub(self.first.1);
        self.list_flags.as_slice().get(i).copied().unwrap_or_else(|| self.nonlocal_list_flags(l))
    }
    #[inline(never)]
    fn nonlocal_list(&self, l: Levels) -> &[Level] {
        let i = (l.0 as usize).wrapping_sub(PERSIST_BASE as usize + self.pfirst.1);
        if let Some(&(s, n)) = self.plists.as_slice().get(i) {
            &self.plist_data.as_slice()[s as usize..(s + n) as usize]
        } else {
            self.prefix.as_ref().unwrap().list(l).unwrap().0
        }
    }
    #[inline(never)]
    fn nonlocal_list_flags(&self, l: Levels) -> u8 {
        let i = (l.0 as usize).wrapping_sub(PERSIST_BASE as usize + self.pfirst.1);
        self.plist_flags.as_slice().get(i).copied()
            .unwrap_or_else(|| self.prefix.as_ref().unwrap().list(l).unwrap().1)
    }
    pub fn list_len(&self) -> usize {
        self.first.1 + self.lists.len()
    }
    /// `l` with every metavariable replaced by `p`.
    pub fn replace_mvars(&mut self, l: Level, p: Level) -> Level {
        if !self.has_mvar(l) {
            return l;
        }
        match self.get(l) {
            LNode::MVar(_) => p,
            LNode::Succ(a) => {
                let a = self.replace_mvars(a, p);
                self.succ(a)
            }
            LNode::Max(a, b) => {
                let (a, b) = (self.replace_mvars(a, p), self.replace_mvars(b, p));
                self.max_raw(a, b)
            }
            LNode::IMax(a, b) => {
                let (a, b) = (self.replace_mvars(a, p), self.replace_mvars(b, p));
                self.imax_raw(a, b)
            }
            _ => l,
        }
    }
    /// Substitute parameters.
    pub fn instantiate(&mut self, l: Level, ps: &[Name], us: &[Level]) -> Level {
        if !self.has_param(l) {
            return l;
        }
        match self.get(l) {
            LNode::Param(n) => match ps.iter().position(|p| *p == n) {
                Some(i) => us[i],
                None => l,
            },
            LNode::Succ(a) => {
                let a = self.instantiate(a, ps, us);
                self.succ(a)
            }
            LNode::Max(a, b) => {
                let a = self.instantiate(a, ps, us);
                let b = self.instantiate(b, ps, us);
                self.max(a, b)
            }
            LNode::IMax(a, b) => {
                let a = self.instantiate(a, ps, us);
                let b = self.instantiate(b, ps, us);
                self.imax(a, b)
            }
            _ => l,
        }
    }
    /// The number of levels and of level lists at the checkpoint.
    pub fn checkpoint_lens(&self) -> (u32, u32) {
        ((self.first.0 + self.base.0) as u32, (self.first.1 + self.base.1) as u32)
    }
    pub fn checkpoint(&mut self) {
        self.base = (self.nodes.len(), self.lists.len(), self.list_data.len());
    }
    /// From now on, a level without metavariables and a list of lasting levels are made in the persistent segment, so
    /// that none has a copy of the declaration's: a declaration's term and a persisted one never name the same level
    /// by two ids.
    pub fn persist_closed(&mut self) {
        self.closed_persisted = true;
    }
    /// Forget levels and lists made since the checkpoint.
    pub fn rewind(&mut self) {
        let (n, l, d) = self.base;
        if n < self.nodes.len() {
            // Entries now naming a persisted copy stay.
            self.map.write(|map| {
                for i in n..self.nodes.len() {
                    let h = Self::hash_lnode(self.nodes[i]);
                    if let Ok(entry) = map.find_entry(h, |&id| id == Level((self.first.0 + i) as u32)) {
                        entry.remove();
                    }
                }
            });
            self.nodes.truncate(n);
            self.flags.truncate(n);
            self.invalidate_front();
        }
        if l < self.lists.len() {
            self.list_map.write(|list_map| {
                let data = self.list_data.as_slice();
                for i in l..self.lists.len() {
                    let (s, k) = self.lists[i];
                    let key = &data[s as usize..(s + k) as usize];
                    let h = Self::hash_levels(key);
                    if let Ok(entry) = list_map.find_entry(h, |&id| id == Levels((self.first.1 + i) as u32)) {
                        entry.remove();
                    }
                }
            });
            self.lists.truncate(l);
            self.list_flags.truncate(l);
            self.list_data.truncate(d);
            self.invalidate_list_front();
        }
    }

    // Normalization, after Lean's `Level.normalize`.

    fn ctor_rank(&self, l: Level) -> u8 {
        match self.get(l) {
            LNode::Zero => 0,
            LNode::Param(_) => 1,
            LNode::MVar(_) => 2,
            LNode::Succ(_) => 3,
            LNode::Max(..) => 4,
            LNode::IMax(..) => 5,
        }
    }
    /// Lean's `Level.normLt`: the total order on levels that normalization sorts by.
    pub fn norm_lt(&self, names: &Names, mvar_lt: MVarLt, l1: Level, l2: Level) -> bool {
        self.norm_lt_aux(names, mvar_lt, l1, 0, l2, 0)
    }
    fn norm_lt_aux(&self, names: &Names, mvar_lt: MVarLt, l1: Level, k1: u64, l2: Level, k2: u64) -> bool {
        match (self.get(l1), self.get(l2)) {
            (LNode::Succ(a), _) => self.norm_lt_aux(names, mvar_lt, a, k1 + 1, l2, k2),
            (_, LNode::Succ(b)) => self.norm_lt_aux(names, mvar_lt, l1, k1, b, k2 + 1),
            (LNode::Max(a1, a2), LNode::Max(b1, b2)) | (LNode::IMax(a1, a2), LNode::IMax(b1, b2)) => {
                if self.same_level(l1, l2) {
                    k1 < k2
                } else if !self.same_level(a1, b1) {
                    self.norm_lt_aux(names, mvar_lt, a1, 0, b1, 0)
                } else {
                    self.norm_lt_aux(names, mvar_lt, a2, 0, b2, 0)
                }
            }
            (LNode::Param(n1), LNode::Param(n2)) => {
                if n1 == n2 {
                    k1 < k2
                } else {
                    name_lt(names, n1, n2)
                }
            }
            (LNode::MVar(a), LNode::MVar(b)) => {
                if a == b {
                    k1 < k2
                } else {
                    mvar_lt(a, b)
                }
            }
            _ => {
                if self.same_level(l1, l2) {
                    k1 < k2
                } else {
                    self.ctor_rank(l1) < self.ctor_rank(l2)
                }
            }
        }
    }
    fn max_args(&mut self, names: &Names, mvar_lt: MVarLt, l: Level, normalized: bool, out: &mut Vec<Level>) {
        match self.get(l) {
            LNode::Max(a, b) => {
                self.max_args(names, mvar_lt, a, normalized, out);
                self.max_args(names, mvar_lt, b, normalized, out);
            }
            _ if !normalized => {
                let n = self.normalize(names, mvar_lt, l);
                self.max_args(names, mvar_lt, n, true, out);
            }
            _ => out.push(l),
        }
    }
    fn acc_max(&mut self, result: Level, prev: Level, k: u64) -> Level {
        let p = self.add_offset(prev, k);
        if self.is_zero(result) { p } else { self.max_raw(result, p) }
    }
    /// Lean's `Level.normalize`, with `mvar_lt` Lean's order of metavariable names (`normLt`'s).
    pub fn normalize(&mut self, names: &Names, mvar_lt: MVarLt, l: Level) -> Level {
        let (u, k) = self.offset(l);
        match self.get(u) {
            LNode::Zero | LNode::Param(_) | LNode::MVar(_) => l,
            LNode::Max(a, b) => {
                let mut lvls = Vec::new();
                self.max_args(names, mvar_lt, a, false, &mut lvls);
                self.max_args(names, mvar_lt, b, false, &mut lvls);
                // Stable insertion sort with normLt.
                for i in 1..lvls.len() {
                    let mut j = i;
                    while j > 0 && self.norm_lt_aux(names, mvar_lt, lvls[j], 0, lvls[j - 1], 0) {
                        lvls.swap(j, j - 1);
                        j -= 1;
                    }
                }
                let mut first_non_explicit = 0;
                while first_non_explicit < lvls.len() && self.offset(lvls[first_non_explicit]).0 == Self::ZERO {
                    first_non_explicit += 1;
                }
                let subsumed = first_non_explicit != 0 && {
                    let max = self.offset(lvls[first_non_explicit - 1]).1;
                    lvls[first_non_explicit..].iter().any(|&l| self.offset(l).1 >= max)
                };
                let i = if subsumed { first_non_explicit } else { first_non_explicit.saturating_sub(1) };
                let (mut prev, mut prev_k) = self.offset(lvls[i]);
                let mut result = Self::ZERO;
                for &lvl in &lvls[i + 1..] {
                    let (curr, curr_k) = self.offset(lvl);
                    if !self.same_level(curr, prev) {
                        result = self.acc_max(result, prev, k + prev_k);
                    }
                    prev = curr;
                    prev_k = curr_k;
                }
                self.acc_max(result, prev, k + prev_k)
            }
            LNode::IMax(a, b) => {
                if self.is_never_zero(b) {
                    let m = self.max_raw(a, b);
                    let n = self.normalize(names, mvar_lt, m);
                    self.add_offset(n, k)
                } else {
                    let a = self.normalize(names, mvar_lt, a);
                    let b = self.normalize(names, mvar_lt, b);
                    let r = if b == Self::ZERO {
                        Self::ZERO
                    } else if a == Self::ZERO || self.to_nat(a) == Some(1) {
                        b
                    } else if self.same_level(a, b) {
                        a
                    } else {
                        self.imax_raw(a, b)
                    };
                    self.add_offset(r, k)
                }
            }
            LNode::Succ(_) => unreachable!(),
        }
    }
    /// Lean's `Level.isEquiv`; any order of metavariables normalizes both sides alike.
    pub fn is_equiv(&mut self, names: &Names, a: Level, b: Level) -> bool {
        if self.same_level(a, b) {
            return true;
        }
        let a = self.normalize(names, &|x, y| x < y, a);
        let b = self.normalize(names, &|x, y| x < y, b);
        self.same_level(a, b)
    }
    /// `u ≥ v` for all parameter values (Lean's incomplete `Level.geq`).
    pub fn geq(&mut self, names: &Names, u: Level, v: Level) -> bool {
        let u = self.normalize(names, &|x, y| x < y, u);
        let v = self.normalize(names, &|x, y| x < y, v);
        self.geq_go(u, v)
    }
    fn geq_go(&self, u: Level, v: Level) -> bool {
        if self.same_level(u, v) {
            return true;
        }
        let k = || match self.get(v) {
            LNode::IMax(v1, v2) => self.geq_go(u, v1) && self.geq_go(u, v2),
            _ => {
                let (vb, vk) = self.offset(v);
                let (ub, uk) = self.offset(u);
                (self.same_level(ub, vb) || vb == Self::ZERO) && uk >= vk
            }
        };
        match (self.get(u), self.get(v)) {
            (_, LNode::Zero) => true,
            (_, LNode::Max(v1, v2)) => self.geq_go(u, v1) && self.geq_go(u, v2),
            (LNode::Max(u1, u2), _) => self.geq_go(u1, v) || self.geq_go(u2, v) || k(),
            (LNode::IMax(_, u2), _) => self.geq_go(u2, v),
            (LNode::Succ(a), LNode::Succ(b)) => self.geq_go(a, b),
            _ => k(),
        }
    }
    pub fn display(&self, names: &Names, l: Level) -> String {
        let (b, k) = self.offset(l);
        let base = match self.get(b) {
            LNode::Zero => return k.to_string(),
            LNode::Param(n) => names.display(n),
            LNode::MVar(i) => format!("?u{i}"),
            LNode::Max(x, y) => format!("(max {} {})", self.display(names, x), self.display(names, y)),
            LNode::IMax(x, y) => format!("(imax {} {})", self.display(names, x), self.display(names, y)),
            LNode::Succ(_) => unreachable!(),
        };
        if k == 0 { base } else { format!("{base}+{k}") }
    }
}

/// Lean's `Name.lt`.
pub fn name_lt(names: &Names, a: Name, b: Name) -> bool {
    name_cmp(names, a, b) == std::cmp::Ordering::Less
}

/// C++ `name::cmp` (`Expr.lt` / `Level.lt`): component-wise from the root, a numeral before a string, a prefix first.
pub fn name_cmp_root(names: &Names, a: Name, b: Name) -> std::cmp::Ordering {
    use std::cmp::Ordering;
    if a == b {
        return Ordering::Equal;
    }
    let collect = |mut n: Name| -> smallvec::SmallVec<[Part; 8]> {
        let mut out = smallvec::SmallVec::new();
        while !n.is_anon() {
            out.push(names.part(n));
            n = names.prefix(n);
        }
        out
    };
    let (x, y) = (collect(a), collect(b));
    for (p, q) in x.iter().rev().zip(y.iter().rev()) {
        let ord = match (*p, *q) {
            (Part::Num(i), Part::Num(j)) => i.cmp(&j),
            (Part::Num(_), Part::Str(_)) => Ordering::Less,
            (Part::Str(_), Part::Num(_)) => Ordering::Greater,
            (Part::Str(i), Part::Str(j)) => names.sym_str(i).cmp(names.sym_str(j)),
        };
        if ord != Ordering::Equal {
            return ord;
        }
    }
    x.len().cmp(&y.len())
}

pub fn name_lt_root(names: &Names, a: Name, b: Name) -> bool {
    name_cmp_root(names, a, b) == std::cmp::Ordering::Less
}

/// Lean's `Name.cmp`: a numeric last component before a string one; otherwise the prefixes first (a shorter name
/// is smaller), then the last components.
pub fn name_cmp(names: &Names, a: Name, b: Name) -> std::cmp::Ordering {
    use std::cmp::Ordering;
    if a == b {
        return Ordering::Equal;
    }
    match (a.is_anon(), b.is_anon()) {
        (true, _) => return Ordering::Less,
        (_, true) => return Ordering::Greater,
        _ => {}
    }
    match (names.part(a), names.part(b)) {
        (Part::Num(i), Part::Num(j)) => name_cmp(names, names.prefix(a), names.prefix(b)).then(i.cmp(&j)),
        (Part::Num(_), Part::Str(_)) => Ordering::Less,
        (Part::Str(_), Part::Num(_)) => Ordering::Greater,
        (Part::Str(i), Part::Str(j)) => name_cmp(names, names.prefix(a), names.prefix(b)).then_with(|| names.sym_str(i).cmp(names.sym_str(j))),
    }
}

#[cfg(test)]
mod publication_tests {
    use super::*;

    #[test]
    fn a_level_branch_interns_against_its_own_prefix_and_rewinds_its_scratch() {
        let mut owner = LevelStore::new();
        let base = owner.param(Name(1));
        let base_list = owner.list(&[base]);
        owner.checkpoint();
        owner.persist_closed();
        let u = owner.succ(base);
        let us = owner.list(&[base, u]);
        assert_eq!(owner.get(u), LNode::Succ(base));
        assert_eq!(owner.flags(u), HAS_PARAM);
        assert_eq!(owner.list_flags(us), HAS_PARAM);
        let addr = owner.list_get(us).as_ptr() as usize;
        let published = owner.publish();
        let later = owner.param(Name(2));
        let later_list = owner.list(&[later]);
        let reader = std::thread::spawn(move || {
            let mut reader = published.branch(Default::default());
            assert_eq!(reader.mk(LNode::Zero), Level::default());
            assert_eq!(reader.param(Name(1)), base);
            assert_eq!(reader.list(&[base]), base_list);
            assert_eq!(reader.succ(base), u);
            assert_eq!(reader.get(u), LNode::Succ(base));
            assert_eq!(reader.flags(u), HAS_PARAM);
            assert_eq!(reader.list(&[base, u]), us);
            assert_eq!(reader.list_get(us).as_ptr() as usize, addr);
            assert_eq!(reader.list_flags(us), HAS_PARAM);
            let private = reader.param(Name(3));
            assert_eq!(private, later);
            assert_eq!(reader.list(&[private]), later_list);
            assert_ne!(reader.param(Name(2)), private);
            let local = reader.mk(LNode::MVar(0));
            let list = reader.list(&[u, local]);
            assert!(!reader.is_lasting(local) && !reader.list_is_lasting(list));
            reader.rewind();
            assert_eq!(reader.mk(LNode::MVar(1)), local);
            assert_eq!(reader.list(&[local]), list);
            assert_eq!(reader.get(private), LNode::Param(Name(3)));
            assert_eq!(reader.list_get(later_list), &[private]);
            assert_eq!(reader.flags(private), HAS_PARAM);
            assert_eq!(reader.list_flags(later_list), HAS_PARAM);
            assert_eq!(reader.flags(local), HAS_MVAR);
            assert_eq!(reader.list_flags(list), HAS_MVAR);
        });
        for i in 3..5000 { owner.param(Name(i)); }
        assert_eq!(owner.get(later), LNode::Param(Name(2)));
        drop(owner);
        reader.join().unwrap();
    }

    #[test]
    fn published_levels_survive_rewind_and_exclude_later_levels() {
        let mut store = LevelStore::new();
        let checkpoint = store.mk(LNode::Param(Name(8)));
        store.checkpoint();
        let scratch = store.mk(LNode::Succ(checkpoint));
        let persisted = store.persist(scratch).unwrap();
        let list = store.list(&[persisted]);
        let list = store.persist_list(list).unwrap();
        let view = store.publish();
        store.rewind();
        let later = store.mk(LNode::Param(Name(9)));
        store.checkpoint();
        drop(store);
        std::thread::spawn(move || {
            assert_eq!(view.level(checkpoint), Some((LNode::Param(Name(8)), HAS_PARAM)));
            assert_eq!(view.level(persisted), Some((LNode::Succ(checkpoint), HAS_PARAM)));
            assert_eq!(view.list(list), Some((&[persisted][..], HAS_PARAM)));
            assert!(view.level(scratch).is_none());
            assert!(view.level(later).is_none());
        }).join().unwrap();
    }

    #[test]
    fn name_cmp_root_matches_cpp_component_order() {
        use std::cmp::Ordering;
        let mut names = crate::name::Names::new();
        let a_b_val = names.of("A.B.val");
        let l_len = names.of("L.len");
        let a_b = names.of("A.B");
        assert_eq!(name_cmp_root(&names, a_b_val, l_len), Ordering::Less);
        assert_eq!(name_cmp_root(&names, l_len, a_b_val), Ordering::Greater);
        assert_eq!(name_cmp_root(&names, a_b, a_b_val), Ordering::Less);
        assert_eq!(name_cmp_root(&names, a_b_val, a_b_val), Ordering::Equal);
    }
}
