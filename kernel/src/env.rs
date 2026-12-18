use crate::storage::{Base, Map, StableHash, mix};
use crate::term::*;
use num_bigint::BigUint;
use num_traits::ToPrimitive;
use crate::verified_exclusive::arc_exclusive_mut;
use std::sync::Arc;
#[derive(Clone, Debug)]
pub struct Rule {
    pub ctor: Name,
    pub nfields: usize,
    pub rhs: Expr,
}
#[derive(Clone, Copy, Debug)]
pub enum Hints {
    Opaque,
    Abbrev,
    Regular(u32),
}
#[derive(Clone, Debug)]
pub enum Kind {
    Axiom,
    Definition {
        value: Expr,
        hints: Hints,
    },
    Opaque,
    Inductive {
        params: usize,
        indices: usize,
        ctors: Vec<Name>,
        recursive: bool,
        reflexive: bool,
        nested: usize,
        all: Vec<Name>,
        /// The level of the former's result sort, as its block's former check found it.
        result: Level,
        /// The level of the former's index sorts (their maximum, `0` without indices), as its block's former check found it.
        index: Level,
    },
    Constructor {
        induct: Name,
        params: usize,
        fields: usize,
    },
    Recursor {
        params: usize,
        indices: usize,
        motives: usize,
        minors: usize,
        rules: Vec<Rule>,
        k: bool,
        induct: Name,
    },
    Quot(String),
}
/// Source data erased or normalized by the evaluator, retained for exact redeclaration checks.
#[derive(Clone, Debug)]
pub(crate) enum Identity {
    Body {
        value: Expr,
        theorem: bool,
    },
    /// A theorem's structural value fingerprint.
    Theorem {
        fingerprint: u128,
    },
    Inductive {
        params: usize,
        indices: usize,
        ctors: Vec<Name>,
        all: Vec<Name>,
        nested: usize,
        recursive: bool,
        reflexive: bool,
        unsafe_: bool,
    },
    Constructor {
        induct: Name,
        params: usize,
        fields: usize,
        unsafe_: bool,
    },
}
#[derive(Clone, Debug)]
pub struct Decl {
    pub name: Name,
    pub params: Vec<Name>,
    pub ty: Expr,
    pub kind: Kind,
    pub unsafe_: bool,
    pub partial: bool,
    pub(crate) identity: Option<Arc<Identity>>,
}
#[derive(Clone, Debug, Hash, PartialEq, Eq)]
pub enum NameKey {
    Root,
    Str(Name, Arc<str>),
    Num(Name, BigUint),
}
/// Compact per-name metadata cached on checking snapshots for O(1) class,
/// delta-rank, and structure queries without hashing or dereferencing `Arc<Decl>`.
#[derive(Clone, Copy, Default)]
pub(crate) struct DeclMeta {
    /// 0=Opaque, 1=Definition, 2=Recursor, 3=Constructor, 4=Inductive,
    /// 5=QuotLift, 6=QuotInd, 7=QuotMk.
    pub(crate) class: u8,
    /// bit 0: declared; bit 1: nonrec_structure; bits 2..4: hints kind (0=opaque, 1=regular, 2=abbrev).
    pub(crate) flags: u8,
    pub(crate) height: u32,
}

/// Snapshot-bound dense declaration and metadata tables, for the maps as they were built from: every write to either
/// map drops them.
pub(crate) struct CheckingCache {
    pub(crate) dense_decls: Option<Vec<Option<Arc<Decl>>>>,
    pub(crate) decl_meta: Option<Vec<DeclMeta>>,
}

/// The leases of a checking snapshot: of its name arenas, and its holds on the two maps under their labels, which the
/// environment counts until they are retired.
#[must_use]
pub(crate) struct SnapshotLease {
    names: crate::verified_arena::ArenaLease,
    name_keys: crate::verified_arena::ArenaLease,
    decls: u64,
    name_map: u64,
}

/// Compact open-addressed `(hash32, name + 1)` interning table used in one-shot CLI mode
/// instead of `Map<NameKey, Name>`, indexing directly into `Environment::name_keys`.
#[derive(Clone)]
struct CompactNameIntern {
    slots: Vec<(u32, u32)>,
    len: usize,
}
impl CompactNameIntern {
    fn with_capacity(est: usize) -> Self {
        let cap = est.saturating_mul(2).next_power_of_two().max(256);
        let mut table = Self { slots: vec![(0, 0); cap], len: 0 };
        table.insert_raw(0, 0);
        table
    }
    #[inline(always)]
    fn hash_str(pre: Name, s: &str) -> u32 {
        use std::hash::BuildHasher;
        let h = rustc_hash::FxBuildHasher.hash_one((1u8, pre, s));
        ((h >> 32) ^ h) as u32
    }
    #[inline(always)]
    fn hash_num(pre: Name, n: &BigUint) -> u32 {
        use std::hash::BuildHasher;
        let h = rustc_hash::FxBuildHasher.hash_one((2u8, pre, n));
        ((h >> 32) ^ h) as u32
    }
    #[inline(always)]
    fn insert_raw(&mut self, h: u32, name: Name) {
        if (self.len + 1) * 4 >= self.slots.len() * 3 {
            self.grow();
        }
        let mask = self.slots.len() - 1;
        let mut i = (h as usize) & mask;
        while self.slots[i].1 != 0 {
            i = (i + 1) & mask;
        }
        self.slots[i] = (h, name + 1);
        self.len += 1;
    }
    #[cold]
    #[inline(never)]
    fn grow(&mut self) {
        let new_cap = (self.slots.len() * 2).max(256);
        let mut new_slots = vec![(0u32, 0u32); new_cap];
        let mask = new_cap - 1;
        for &(h, np1) in &self.slots {
            if np1 != 0 {
                let mut i = (h as usize) & mask;
                while new_slots[i].1 != 0 {
                    i = (i + 1) & mask;
                }
                new_slots[i] = (h, np1);
            }
        }
        self.slots = new_slots;
    }
}

/// The declarations as a nested generation found them, held under their label until restored or discarded.
#[must_use]
pub(crate) struct SavedDecls {
    /// `Some` when another holder already shared `decls` at save time; `None` when the owner's map was
    /// exclusive and records nested writes in its undo log (`Map::begin`/`rollback`/`commit`).
    map: Option<Arc<Map<Name, Arc<Decl>>>>,
    label: u64,
}

#[derive(Default)]
pub(crate) struct Environment {
    decls: Arc<Map<Name, Arc<Decl>>>,
    names: crate::arena::Arena<Arc<str>>,
    name_map: Arc<Map<Arc<str>, Name>>,
    name_keys: crate::arena::Arena<NameKey>,
    pub(crate) name_intern: Map<NameKey, Name>,
    compact_name_intern: Option<CompactNameIntern>,
    pub(crate) checking_cache: Option<Arc<CheckingCache>>,
    /// The holders of `decls`' allocations and its current label.
    decls_ledger: MapLedger,
    /// The holders of `name_map`'s allocations and its current label.
    names_ledger: MapLedger,
    /// The last label given to a map of this environment.
    last_label: u64,
    /// Open undo-backed [`SavedDecls`] frames on `decls`.
    saved_decls_undo: usize,
    /// The names of the rows written while a record is read ([`Environment::log_writes`]), none otherwise.
    written: Option<Vec<Name>>,
}

/// One map's current label and the holders of its allocations by label: the families an environment issued that
/// share the map as it was under that label. A label with no holder has no entry.
#[derive(Default)]
struct MapLedger {
    label: u64,
    holders: Vec<(u64, usize)>,
}

impl MapLedger {
    /// Whether a family holds the map's current allocation.
    fn held(&self) -> bool {
        self.entry(self.label).is_some()
    }
    /// The position of `label`'s entry.
    fn entry(&self, label: u64) -> Option<usize> {
        let mut i = 0;
        while i < self.holders.len() {
            if self.holders[i].0 == label {
                return Some(i);
            }
            i += 1;
        }
        None
    }
    /// A holder of the current allocation: its label.
    fn hold(&mut self) -> u64 {
        let label = self.label;
        match self.entry(label) {
            Some(i) => self.holders[i].1 = self.holders[i].1.checked_add(1).expect("map holders exhausted"),
            None => self.holders.push((label, 1)),
        }
        label
    }
    /// Release a holder of the allocation under `label`.
    fn release(&mut self, label: u64) {
        let i = self.entry(label).expect("a holder of this map");
        self.holders[i].1 -= 1;
        if self.holders[i].1 == 0 {
            self.holders.swap_remove(i);
        }
    }
}
/// The checking metadata `(class, flags, height)` of a declaration of kind `kind` (`DeclMeta`).
fn classify_decl_meta(kind: &Kind) -> (u8, u8, u32) {
    match kind {
        Kind::Definition { hints, .. } => match *hints {
            Hints::Abbrev => (1, 1 | (2 << 2), 0),
            Hints::Opaque => (1, 1, 0),
            Hints::Regular(h) => (1, 1 | (1 << 2), h),
        },
        Kind::Recursor { .. } => (2, 1, 0),
        Kind::Constructor { .. } => (3, 1, 0),
        Kind::Inductive { indices, ctors, recursive, .. } => {
            if *indices == 0 && !*recursive && ctors.len() == 1 {
                (4, 1 | 2, 0)
            } else {
                (4, 1, 0)
            }
        }
        Kind::Quot(kind) => {
            let s = kind.as_str();
            if s == "lift" { (5, 1, 0) }
            else if s == "ind" { (6, 1, 0) }
            else if s == "ctor" { (7, 1, 0) }
            else { (0, 1, 0) }
        }
        _ => (0, 1, 0),
    }
}

impl Environment {
    #[inline(always)]
    pub(crate) fn checking_cache(&self) -> Option<&CheckingCache> {
        self.checking_cache.as_deref()
    }
    /// Whether `decls` has a live holder or an open undo-backed [`SavedDecls`] frame.
    fn decls_held(&self) -> bool {
        self.decls_ledger.held() || self.saved_decls_undo > 0
    }
    pub(crate) fn begin_transaction(&mut self) -> crate::check::Result<usize> {
        assert!(self.compact_name_intern.is_none(), "compact name interner is one-shot CLI only");
        self.checking_cache = None;
        if self.decls_held() || self.names_ledger.held() {
            return Err("checkpoint requires exclusive environment maps".into());
        }
        assert!(
            self.names.freeze() && self.name_keys.freeze(),
            "cannot freeze names"
        );
        arc_exclusive_mut(&mut self.decls).begin();
        arc_exclusive_mut(&mut self.name_map).begin();
        self.name_intern.begin();
        Ok(self.names.len())
    }
    pub(crate) fn commit_transaction(&mut self) {
        assert!(!self.decls_held(), "shared transaction environment");
        arc_exclusive_mut(&mut self.decls).commit();
        assert!(!self.names_ledger.held(), "shared transaction names");
        arc_exclusive_mut(&mut self.name_map).commit();
        self.name_intern.commit();
    }
    pub(crate) fn rollback_transaction(&mut self, names: usize) {
        self.checking_cache = None;
        assert!(!self.decls_held(), "shared transaction environment");
        self.decls_ledger.label = fresh_label(&mut self.last_label);
        arc_exclusive_mut(&mut self.decls).rollback();
        assert!(!self.names_ledger.held(), "shared transaction names");
        self.names_ledger.label = fresh_label(&mut self.last_label);
        arc_exclusive_mut(&mut self.name_map).rollback();
        self.name_intern.rollback();
        assert!(
            self.names.freeze() && self.name_keys.freeze(),
            "cannot freeze names"
        );
        assert!(
            self.names.truncate(names) && self.name_keys.truncate(names),
            "cannot rewind names"
        );
    }
    /// The declarations by name.
    pub(crate) fn decls(&self) -> &Map<Name, Arc<Decl>> {
        &self.decls
    }
    /// The display text of each name.
    pub(crate) fn names(&self) -> &crate::arena::Arena<Arc<str>> {
        &self.names
    }
    /// The name each display text spells.
    pub(crate) fn name_map(&self) -> &Map<Arc<str>, Name> {
        &self.name_map
    }
    /// The structural key of each name.
    pub(crate) fn name_keys(&self) -> &crate::arena::Arena<NameKey> {
        &self.name_keys
    }
    /// One pass of the decoded-page trim over this environment's tables: each table goes to `budget`'s visitor, the
    /// maps as the allocations they are, without a write.
    pub(crate) fn trim_pass(&mut self, budget: &mut crate::parse::pages::Budget) {
        budget.visit(&mut self.names);
        budget.visit(&mut self.name_keys);
        budget.visit(&mut self.name_map);
        budget.visit(&mut self.name_intern);
        budget.visit(&mut self.decls);
    }
    /// Whether `freeze_tables` would refuse: a family holds a map, an undo-backed save is open, or the name arenas are forked.
    pub(crate) fn held(&self) -> bool {
        self.decls_held() || self.names_ledger.held() || self.names.leased() || self.name_keys.leased()
    }
    /// The tables a frozen base keeps (`snapshot::freeze`): the name arenas sealed and shared, the maps as they are.
    /// `None` when an arena is forked, an undo-backed save is open, or a family holds a map: the environment is not quiescent.
    #[allow(clippy::type_complexity)]
    pub(crate) fn freeze_tables(
        &mut self,
    ) -> Option<(Base<Arc<str>>, Base<NameKey>, Map<Arc<str>, Name>, Map<NameKey, Name>, Map<Name, Arc<Decl>>)> {
        assert!(self.compact_name_intern.is_none(), "compact name interner is one-shot CLI only");
        if self.decls_held() || self.names_ledger.held() {
            return None;
        }
        let names = self.names.seal_shared()?;
        let name_keys = self.name_keys.seal_shared()?;
        Some((names, name_keys, (*self.name_map).clone(), self.name_intern.clone(), (*self.decls).clone()))
    }
    /// An environment of tables loaded from a snapshot image: a fresh owner, which no family holds.
    pub(crate) fn from_loaded(
        names: crate::arena::Arena<Arc<str>>,
        name_keys: crate::arena::Arena<NameKey>,
        name_map: Map<Arc<str>, Name>,
        name_intern: Map<NameKey, Name>,
        decls: Map<Name, Arc<Decl>>,
    ) -> Self {
        Self { names, name_keys, name_map: Arc::new(name_map), name_intern, decls: Arc::new(decls), ..Self::default() }
    }
    pub(crate) fn new() -> Self {
        let mut e = Self::default();
        e.names.push(Arc::from(""));
        e.name_keys.push(NameKey::Root);
        e.name_intern.insert(NameKey::Root, 0);
        e.name_map_mut().insert(Arc::from(""), 0);
        e
    }
    /// Switch a fresh one-shot CLI environment to the compact `(hash32, Name + 1)` interner.
    pub(crate) fn enable_compact_name_intern(&mut self, names_est: usize) {
        if self.names.len() == 1 && self.decls.len() == 0 && self.compact_name_intern.is_none() {
            self.name_intern = Map::default();
            self.compact_name_intern = Some(CompactNameIntern::with_capacity(names_est));
        }
    }
    /// Pre-size name and declaration tables for a fresh export of `nodes` expressions.
    pub(crate) fn reserve_for_export(&mut self, nodes: usize, track_all_displays: bool) {
        if self.names.len() > 1 || self.decls.len() > 0 {
            return;
        }
        // Mathlib has ~1 name per 25 expressions and ~1 declaration per 148 expressions.
        let names_est = (nodes / 24).max(64);
        let decls_est = (nodes / 128).max(64);
        self.names.reserve(names_est);
        self.name_keys.reserve(names_est);
        if track_all_displays {
            self.name_intern.reserve(names_est);
            self.name_map_mut().reserve(names_est);
        } else {
            self.enable_compact_name_intern(names_est);
        }
        self.decls_mut().reserve(decls_est);
    }

    /// Immutable checker view. Structural name records are shared through
    /// the same append-only arena as expressions. Only the parser interns names.
    ///
    /// The snapshot shares the name arenas' bases, which this environment counts until `retire_snapshot` takes the
    /// lease back, once the snapshot and every clone of it are gone.
    pub(crate) fn snapshot_for_checking(&mut self) -> (Arc<Self>, SnapshotLease) {
        assert!(self.names.freeze(), "cannot freeze displayed names");
        assert!(self.name_keys.freeze(), "cannot freeze structural names");
        let checking_cache = Some(self.checking_tables());
        let decls = Arc::clone(&self.decls);
        let name_map = Arc::clone(&self.name_map);
        let (names, names_lease) = self.names.fork_leased();
        let (name_keys, name_keys_lease) = self.name_keys.fork_leased();
        let snapshot = Self {
            decls,
            names,
            name_map,
            name_keys,
            name_intern: Map::default(),
            compact_name_intern: None,
            checking_cache,
            decls_ledger: MapLedger { label: self.decls_ledger.label, holders: Vec::new() },
            names_ledger: MapLedger { label: self.names_ledger.label, holders: Vec::new() },
            last_label: self.last_label,
            saved_decls_undo: 0,
            written: None,
        };
        let lease = SnapshotLease {
            names: names_lease,
            name_keys: name_keys_lease,
            decls: self.decls_ledger.hold(),
            name_map: self.names_ledger.hold(),
        };
        (Arc::new(snapshot), lease)
    }
    /// The dense declaration and metadata tables of the maps as they are now.
    fn checking_tables(&self) -> Arc<CheckingCache> {
        let (dense_decls, decl_meta) = if self.decls.is_local_only() {
            let n_names = self.names.len();
            let mut dense = vec![None; n_names];
            let mut meta = vec![DeclMeta::default(); n_names];
            let mut rows = self.decls.local_entries();
            while let Some((&name, decl)) = rows.next() {
                let idx = name as usize;
                if idx < n_names {
                    let (class, flags, height) = classify_decl_meta(&decl.kind);
                    meta[idx] = DeclMeta {
                        class,
                        flags,
                        height,
                    };
                    dense[idx] = Some(Arc::clone(decl));
                }
            }
            (Some(dense), Some(meta))
        } else {
            (None, None)
        };
        Arc::new(CheckingCache {
            dense_decls,
            decl_meta,
        })
    }
    /// Retire a snapshot whose holders are all gone.
    pub(crate) fn retire_snapshot(&mut self, lease: SnapshotLease) {
        self.names.retire(lease.names);
        self.name_keys.retire(lease.name_keys);
        self.decls_ledger.release(lease.decls);
        self.names_ledger.release(lease.name_map);
    }
    pub(crate) fn name(&mut self, s: &str) -> Name {
        if let Some(&n) = self.name_map.get(s) {
            return n;
        }
        let bytes = s.as_bytes();
        let mut n = 0;
        let mut start = 0;
        let mut i = 0;
        while i <= bytes.len() {
            if i == bytes.len() || bytes[i] == b'.' {
                if i > start {
                    n = self.str_name(n, &s[start..i]);
                }
                start = i + 1;
            }
            i += 1;
        }
        n
    }
    pub(crate) fn str_name(&mut self, pre: Name, part: &str) -> Name {
        let mut buf = String::new();
        self.str_name_in(pre, part, &mut buf, true)
    }
    pub(crate) fn str_name_in(&mut self, pre: Name, part: &str, buf: &mut String, track_all_displays: bool) -> Name {
        if let Some(compact) = self.compact_name_intern.as_mut() {
            let h = CompactNameIntern::hash_str(pre, part);
            let mask = compact.slots.len() - 1;
            let mut i = (h as usize) & mask;
            let tail = self.name_keys.unfrozen_tail();
            loop {
                let (sh, np1) = compact.slots[i];
                if np1 == 0 {
                    break;
                }
                if sh == h {
                    let idx = (np1 - 1) as usize;
                    let k = if idx < tail.len() { &tail[idx] } else { &self.name_keys[idx] };
                    if let NameKey::Str(kpre, kstr) = k
                        && *kpre == pre
                        && kstr.as_ref() == part
                    {
                        return np1 - 1;
                    }
                }
                i = (i + 1) & mask;
            }
            let n = Name::try_from(self.names.len()).expect("name arena exhausted its index type");
            assert!(n < u32::MAX, "name arena length overflow");
            if (compact.len + 1) * 4 >= compact.slots.len() * 3 {
                compact.insert_raw(h, n);
            } else {
                compact.slots[i] = (h, n + 1);
                compact.len += 1;
            }
            let part_arc: Arc<str> = Arc::from(part);
            let display = format_str_display(&self.names, pre, &part_arc, buf);
            return self.record_new_name(n, NameKey::Str(pre, part_arc), display, track_all_displays);
        }
        self.intern_name_in(NameKey::Str(pre, part.into()), buf, track_all_displays)
    }
    pub(crate) fn num_name(&mut self, pre: Name, num: BigUint) -> Name {
        let mut buf = String::new();
        self.num_name_in(pre, num, &mut buf, true)
    }
    pub(crate) fn num_name_in(&mut self, pre: Name, num: BigUint, buf: &mut String, track_all_displays: bool) -> Name {
        if let Some(compact) = self.compact_name_intern.as_mut() {
            let h = CompactNameIntern::hash_num(pre, &num);
            let mask = compact.slots.len() - 1;
            let mut i = (h as usize) & mask;
            let tail = self.name_keys.unfrozen_tail();
            loop {
                let (sh, np1) = compact.slots[i];
                if np1 == 0 {
                    break;
                }
                if sh == h {
                    let idx = (np1 - 1) as usize;
                    let k = if idx < tail.len() { &tail[idx] } else { &self.name_keys[idx] };
                    if let NameKey::Num(kpre, knum) = k
                        && *kpre == pre
                        && knum == &num
                    {
                        return np1 - 1;
                    }
                }
                i = (i + 1) & mask;
            }
            let n = Name::try_from(self.names.len()).expect("name arena exhausted its index type");
            assert!(n < u32::MAX, "name arena length overflow");
            if (compact.len + 1) * 4 >= compact.slots.len() * 3 {
                compact.insert_raw(h, n);
            } else {
                compact.slots[i] = (h, n + 1);
                compact.len += 1;
            }
            let display = format_num_display(&self.names, pre, &num, buf);
            return self.record_new_name(n, NameKey::Num(pre, num), display, track_all_displays);
        }
        self.intern_name_in(NameKey::Num(pre, num), buf, track_all_displays)
    }
    /// The structural form of `n`: its prefix and last component.
    pub(crate) fn name_key(&self, n: Name) -> &NameKey {
        &self.name_keys[n as usize]
    }
    #[inline]
    fn record_new_name(&mut self, n: Name, key: NameKey, display: Arc<str>, track_all_displays: bool) -> Name {
        self.name_keys.push(key);
        self.checking_cache = None;
        // A display string names the first structural name interned with it: `«»` quoting does not escape `«` and `»`
        // inside a part, so two names can share a display, and a later one never takes over a spelling.
        // In one-shot CLI mode (`!track_all_displays`), only strings the kernel resolves by spelling are tracked in
        // `name_map`; `self.names` still holds every display string for diagnostics and metadata checks.
        if track_all_displays || crate::synthetic::is_tracked_display(display.as_ref()) {
            self.names.push(Arc::clone(&display));
            if !self.names_ledger.held() {
                if let Some(map) = Arc::get_mut(&mut self.name_map) {
                    if map.insert_if_absent(display, n) {
                        self.names_ledger.label = fresh_label(&mut self.last_label);
                    }
                } else if !self.name_map.contains_key(&display) {
                    self.name_map_mut().insert(display, n);
                }
            } else if !self.name_map.contains_key(&display) {
                self.name_map_mut().insert(display, n);
            }
        } else {
            self.names.push(display);
        }
        n
    }
    fn intern_name_in(&mut self, key: NameKey, buf: &mut String, track_all_displays: bool) -> Name {
        let n = Name::try_from(self.names.len()).expect("name arena exhausted its index type");
        let entry = match self.name_intern.entry(key) {
            crate::storage::Entry::Occupied(found) => return found,
            crate::storage::Entry::Vacant(entry) => entry,
        };
        let (key, entry) = entry.with_key();
        let display: Arc<str> = match &key {
            NameKey::Root => return 0,
            NameKey::Str(pre, part) => format_str_display(&self.names, *pre, part, buf),
            NameKey::Num(pre, i) => format_num_display(&self.names, *pre, i, buf),
        };
        assert!(n as usize != usize::MAX, "name arena length overflow");
        entry.insert(n);
        self.record_new_name(n, key, display, track_all_displays)
    }
    pub(crate) fn replace_prefix(&mut self, n: Name, old: Name, new: Name) -> Option<Name> {
        if n == old {
            return Some(new);
        }
        match self.name_keys[n as usize].clone() {
            NameKey::Root => None,
            NameKey::Str(pre, s) => {
                let pre = self.replace_prefix(pre, old, new)?;
                Some(self.str_name(pre, &s))
            }
            NameKey::Num(pre, i) => {
                let pre = self.replace_prefix(pre, old, new)?;
                Some(self.num_name(pre, i))
            }
        }
    }
    /// Lean's `Name.appendAfter` extends the base of a macro-scoped name.
    pub(crate) fn append_after(&mut self, n: Name, suffix: &str) -> Name {
        let mut tail = n;
        while let NameKey::Num(pre, _) = self.name_key(tail) {
            tail = *pre;
        }
        let mut base = n;
        if let NameKey::Str(pre, s) = self.name_key(tail)
            && s.as_ref() == "_hyg"
        {
            let mut p = *pre;
            loop {
                match self.name_key(p) {
                    NameKey::Str(pre, s) if s.as_ref() == "_@" => {
                        base = *pre;
                        break;
                    }
                    NameKey::Str(pre, _) | NameKey::Num(pre, _) => p = *pre,
                    NameKey::Root => break,
                }
            }
        }
        let out = match self.name_key(base).clone() {
            NameKey::Str(pre, s) => {
                let mut text = String::with_capacity(s.len() + suffix.len());
                text.push_str(&s);
                text.push_str(suffix);
                self.str_name(pre, &text)
            }
            _ => self.str_name(base, suffix),
        };
        if base == n || tail == n {
            return out;
        }
        self.replace_prefix(n, base, out).expect("macro scope prefix")
    }
    /// The installed family whose block generates a recursor named `n`: `I` for `I.rec`, and for `I.rec_k` the
    /// block's first family `I` when `k` is at most its number of nested auxiliaries. The name belongs to that
    /// block's package also when an export omits the recursor, so [`Environment::taken`] counts it.
    pub(crate) fn recursor_family(&self, n: Name) -> Option<Name> {
        let NameKey::Str(family, part) = &self.name_keys[n as usize] else {
            return None;
        };
        let bytes = part.as_bytes();
        if bytes.len() < 3 || bytes[0] != b'r' || bytes[1] != b'e' || bytes[2] != b'c' {
            return None;
        }
        let slot = if bytes.len() == 3 {
            0
        } else {
            if bytes[3] != b'_' || bytes.len() == 4 || bytes[4] == b'0' {
                return None;
            }
            let mut val = 0usize;
            let mut bi = 4;
            while bi < bytes.len() {
                let b = bytes[bi];
                if !b.is_ascii_digit() {
                    return None;
                }
                val = val.checked_mul(10)?.checked_add((b - b'0') as usize)?;
                bi += 1;
            }
            val
        };
        let Kind::Inductive { all, nested, .. } = &self.decls.get(family)?.kind else {
            return None;
        };
        (slot == 0 || (all.first() == Some(family) && slot <= *nested)).then_some(*family)
    }
    /// Whether a fresh declaration cannot have name `n`: a declaration has it, or it is a generated recursor name
    /// of an installed block ([`Environment::recursor_family`]).
    pub(crate) fn taken(&self, n: Name) -> bool {
        self.decls.contains_key(&n) || self.recursor_family(n).is_some()
    }
    pub(crate) fn has_root(&self, mut n: Name, root: &str) -> bool {
        loop {
            match &self.name_keys[n as usize] {
                NameKey::Str(0, s) => return s.as_ref() == root,
                NameKey::Str(pre, _) | NameKey::Num(pre, _) => n = *pre,
                NameKey::Root => return false,
            }
        }
    }
    #[inline(always)]
    pub(crate) fn get_opt(&self, n: Name) -> Option<&Decl> {
        if let Some(dense) = self.checking_cache().and_then(|c| c.dense_decls.as_deref()) {
            return dense.get(n as usize).and_then(|d| d.as_deref());
        }
        self.decls.get(&n).map(Arc::as_ref)
    }
    #[inline(always)]
    pub(crate) fn get(&self, n: Name) -> crate::check::Result<&Decl> {
        self.get_opt(n).ok_or_else(|| self.unknown_constant(n))
    }
    #[inline(always)]
    pub(crate) fn contains_decl(&self, n: Name) -> bool {
        if let Some(meta) = self.checking_cache().and_then(|c| c.decl_meta.as_deref()) {
            return meta.get(n as usize).is_some_and(|m| m.flags & 1 != 0);
        }
        self.decls.contains_key(&n)
    }
    pub(crate) fn unknown_constant(&self, n: Name) -> crate::error::Error {
        let message = match self.names.try_get(n as usize) {
            Some(name) => format!("unknown constant {name}"),
            None => format!("unknown constant handle {n}"),
        };
        crate::error::Error::structured(crate::error::KernelException::UnknownConstant { name: n }, message)
    }
    pub(crate) fn insert(&mut self, d: Decl) -> crate::check::Result<()> {
        self.insert_arc(Arc::new(d))
    }
    pub(crate) fn insert_arc(&mut self, d: Arc<Decl>) -> crate::check::Result<()> {
        if d.name == 0 {
            return Err("a declaration cannot have the anonymous name".into());
        }
        if !self.decls_held() && self.written.is_none() {
            let name = d.name;
            if let Some(decls) = Arc::get_mut(&mut self.decls) {
                if !decls.insert_if_absent(name, d) {
                    return Err(crate::error::Error::structured(
                        crate::error::KernelException::AlreadyDeclared { name },
                        format!("duplicate declaration {}", self.names[name as usize]),
                    ));
                }
                self.checking_cache = None;
                self.decls_ledger.label = fresh_label(&mut self.last_label);
                return Ok(());
            }
        }
        if self.decls.contains_key(&d.name) {
            return Err(crate::error::Error::structured(crate::error::KernelException::AlreadyDeclared { name: d.name }, format!("duplicate declaration {}", self.names[d.name as usize])));
        }
        self.checking_cache = None;
        self.put(d);
        Ok(())
    }
    /// Write row `d`, new or in place of the row of its name.
    pub(crate) fn put(&mut self, d: Arc<Decl>) {
        if let Some(written) = &mut self.written {
            written.push(d.name);
        }
        self.decls_mut().insert(d.name, d);
    }
    /// Note the names of the rows written from now on, until [`Environment::take_writes`].
    pub(crate) fn log_writes(&mut self) {
        assert!(self.written.replace(Vec::new()).is_none(), "nested write logs");
    }
    /// The names of the rows written since [`Environment::log_writes`], which stops noting them.
    pub(crate) fn take_writes(&mut self) -> Vec<Name> {
        self.written.take().expect("a write log")
    }
    /// Release the ingest-only name interning table once no more names will be
    /// interned into this environment (used by one-shot CLI checking before workers start).
    pub(crate) fn drop_intern_for_checking(&mut self) {
        self.name_intern = Map::default();
        self.compact_name_intern = None;
    }
    pub(crate) fn replace_view_declaration(&mut self, d: Arc<Decl>) {
        self.checking_cache = None;
        assert!(!self.decls_held(), "shared module environment");
        self.decls_ledger.label = fresh_label(&mut self.last_label);
        arc_exclusive_mut(&mut self.decls).insert(d.name, d);
    }
    /// The declarations for a write: under a fresh label, so the checking cache and the holders of the map as it was
    /// keep to it; when a holder still shares the allocation, the write goes to a copy.
    pub(crate) fn decls_mut(&mut self) -> &mut Map<Name, Arc<Decl>> {
        self.checking_cache = None;
        self.decls_ledger.label = fresh_label(&mut self.last_label);
        Arc::make_mut(&mut self.decls)
    }
    /// The display-name map for a write, as `decls_mut`.
    pub(crate) fn name_map_mut(&mut self) -> &mut Map<Arc<str>, Name> {
        self.checking_cache = None;
        self.names_ledger.label = fresh_label(&mut self.last_label);
        Arc::make_mut(&mut self.name_map)
    }
    /// The declarations as they are, kept while a nested generation writes its own (`restore_decls`, `discard_decls`).
    pub(crate) fn save_decls(&mut self) -> SavedDecls {
        if let Some(decls) = Arc::get_mut(&mut self.decls) {
            decls.begin();
            self.saved_decls_undo += 1;
            SavedDecls { map: None, label: self.decls_ledger.label }
        } else {
            let label = self.decls_ledger.hold();
            SavedDecls { map: Some(Arc::clone(&self.decls)), label }
        }
    }
    /// Make the saved declarations current again, under their own label, and release the save.
    pub(crate) fn restore_decls(&mut self, saved: SavedDecls) {
        let SavedDecls { map, label } = saved;
        self.checking_cache = None;
        match map {
            Some(map) => {
                self.decls = map;
                self.decls_ledger.label = label;
                self.decls_ledger.release(label);
            }
            None => {
                assert!(self.saved_decls_undo > 0, "unmatched restore_decls");
                self.saved_decls_undo -= 1;
                Arc::make_mut(&mut self.decls).rollback();
                self.decls_ledger.label = label;
            }
        }
    }
    /// Release a save, keeping the declarations as they are now.
    pub(crate) fn discard_decls(&mut self, saved: SavedDecls) {
        let SavedDecls { map, label } = saved;
        match map {
            Some(map) => {
                drop(map);
                self.decls_ledger.release(label);
            }
            None => {
                assert!(self.saved_decls_undo > 0, "unmatched discard_decls");
                self.saved_decls_undo -= 1;
                Arc::make_mut(&mut self.decls).commit();
            }
        }
    }
}

/// Format the display text of a string-component name.
#[inline]
fn format_str_display(names: &crate::arena::Arena<Arc<str>>, pre: Name, part: &Arc<str>, buf: &mut String) -> Arc<str> {
    if pre == 0 {
        if needs_escape(part) {
            buf.clear();
            buf.push('«');
            buf.push_str(part);
            buf.push('»');
            Arc::from(buf.as_str())
        } else {
            Arc::clone(part)
        }
    } else {
        let prefix = &names[pre as usize];
        buf.clear();
        buf.push_str(prefix);
        buf.push('.');
        if needs_escape(part) {
            buf.push('«');
            buf.push_str(part);
            buf.push('»');
        } else {
            buf.push_str(part);
        }
        Arc::from(buf.as_str())
    }
}

/// Format the display text of a numeric-component name.
#[inline]
fn format_num_display(names: &crate::arena::Arena<Arc<str>>, pre: Name, i: &BigUint, buf: &mut String) -> Arc<str> {
    buf.clear();
    if pre != 0 {
        buf.push_str(&names[pre as usize]);
        buf.push('.');
    }
    buf.push('#');
    push_big_decimal(buf, i);
    Arc::from(buf.as_str())
}

/// Append the canonical decimal digits of a 64-bit unsigned integer.
pub(crate) fn push_decimal(text: &mut String, n: u64) {
    if n >= 10 {
        push_decimal(text, n / 10);
    }
    push_digit(text, (n % 10) as usize);
}

/// Append the canonical decimal digits of an arbitrary-size name component.
fn push_big_decimal(text: &mut String, n: &BigUint) {
    if let Some(small) = n.to_u64() {
        push_decimal(text, small);
        return;
    }
    let mut n = n.clone();
    let mut digits = Vec::new();
    let ten = BigUint::from(10u32);
    while n >= ten {
        let digit = (n.clone() % ten.clone()).to_u32().unwrap() as u8;
        digits.push(digit);
        n = n / ten.clone();
    }
    push_digit(text, n.to_u32().unwrap() as usize);
    push_reversed_digits(text, digits);
}

fn push_reversed_digits(text: &mut String, digits: Vec<u8>) {
    for digit in digits.into_iter().rev() {
        push_digit(text, digit as usize);
    }
}

fn push_digit(text: &mut String, digit: usize) {
    text.push_str(&"0123456789"[digit..digit + 1]);
}

/// Whether a name component is displayed between « and »: when it is empty,
/// starts with `#`, or contains `.`, `«` or `»`. UTF-8 encodes « as C2 AB and
/// » as C2 BB, and C2 starts a character wherever it occurs.
fn needs_escape(part: &str) -> bool {
    let b = part.as_bytes();
    if b.is_empty() || b[0] == b'#' {
        return true;
    }
    let mut i = 0;
    while i < b.len() {
        if b[i] == b'.'
            || (b[i] == 0xC2 && i + 1 < b.len() && (b[i + 1] == 0xAB || b[i + 1] == 0xBB))
        {
            return true;
        }
        i += 1;
    }
    false
}

/// A label not given before by the environment whose last label is `last`.
fn fresh_label(last: &mut u64) -> u64 {
    *last = last.checked_add(1).expect("map labels exhausted");
    *last
}

impl StableHash for NameKey {
    fn stable_hash(&self) -> u32 {
        let mut h = match self {
            Self::Root => return 0,
            Self::Str(pre, _) => mix(1, *pre as u64),
            Self::Num(pre, _) => mix(2, *pre as u64),
        };
        match self {
            Self::Str(_, s) => {
                for &b in s.as_bytes() {
                    h = mix(h, b as u64);
                }
            }
            Self::Num(_, n) => {
                for word in n.to_u32_digits() {
                    h = mix(h, word as u64);
                }
            }
            Self::Root => unreachable!(),
        }
        (h >> 32) as u32
    }
}

#[cfg(test)]
include!("../tests/unit/env.rs");
