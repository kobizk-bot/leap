//! The environment: constants with their kernel data, the store holding
//! their terms, and the snapshot that maps it from disk.
#![forbid(unsafe_code)]
use crate::expr::{self, Base, Expr, Exprs, Info, KVal, Node};
use crate::level::{LNode, Level, LevelStore, Levels};
use crate::name::{MapPrefix, MapVec, Name, Names};
use num_bigint::BigUint;
use std::path::Path;
use std::sync::{Arc, OnceLock};
mod index;

/// The environment in which an inductive declaration installs the kernel's generated nested recursors.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum NestedRecursors {
    Elaborator,
    Kernel,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Hints {
    Opaque,
    Abbrev,
    Regular(u32),
}

#[derive(Clone, Debug)]
pub struct RecRule {
    pub ctor: Name,
    pub nfields: u32,
    pub rhs: Expr,
}

/// The mutual block of a definition, theorem or opaque constant (Lean's `all`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Block {
    /// The constant alone: `all = [name]`.
    Alone,
    /// The names of the block in order, the constant's among them; more than one.
    Mutual(Vec<Name>),
}

impl Block {
    /// The block `all` of the constant `name`.
    pub fn of(name: Name, all: Vec<Name>) -> Block {
        if all.len() == 1 && all[0] == name { Block::Alone } else { Block::Mutual(all) }
    }
}

/// The proof of a theorem. An artifact node or a pending installation
/// can have different expression IDs in different readers' stores.
#[derive(Clone, Copy, Debug)]
pub enum LazyExpr {
    Ready(Expr),
    Mapped { module: u32, node: u32 },
    Pending(usize),
}

/// A proof is relative to the store prefix at its signature. Completion
/// never publishes an expression ID allocated after that prefix.
#[derive(Clone, Default)]
pub(crate) struct Proof(Arc<OnceLock<Attempt>>);

pub(crate) struct ProofValue {
    pub(crate) value: crate::branch_terms::BranchTerms,
    pub(crate) nested: Option<Arc<crate::branch_terms::BranchDeclarations>>,
}

/// The owner can resume an effectful body using its original command
/// version. Readers already in flight must leave before the write, so
/// they only wait for the attempt and discard their speculative results.
enum Attempt {
    Complete(Option<ProofValue>),
    Owner(OnceLock<Option<ProofValue>>),
}

pub(crate) struct ProofWriter(Proof);

impl Proof {
    pub(crate) fn channel() -> (Self, ProofWriter) {
        let proof = Self::default();
        (proof.clone(), ProofWriter(proof))
    }

    fn attempt(&self) -> &Attempt {
        self.0.get().unwrap_or_else(|| lean_rt::interp::wait_for_command(|| self.0.wait()))
    }

    pub(crate) fn needs_owner(&self) -> bool {
        matches!(self.attempt(), Attempt::Owner(value) if value.get().is_none())
    }

    pub(crate) fn finish_on_owner(&self, value: Option<ProofValue>) {
        let Attempt::Owner(cell) = self.attempt() else { unreachable!("proof already completed") };
        assert!(cell.set(value).is_ok(), "one owner per task");
    }

    /// Only a mutable command boundary can resume work. An immutable
    /// probe sees the completed branch, never an unfinished owner's
    /// value. Speculative readers leave on interruption before the owner
    /// writes the cell and discard all observations of this attempt.
    fn result(&self) -> Option<&ProofValue> {
        match self.attempt() {
            Attempt::Complete(value) => value.as_ref(),
            Attempt::Owner(cell) => cell.get().and_then(Option::as_ref),
        }
    }

    fn abandoned(&self) -> bool {
        match self.0.get() {
            Some(Attempt::Complete(value)) => value.is_none(),
            Some(Attempt::Owner(cell)) => cell.get().is_some_and(Option::is_none),
            None => false,
        }
    }
}

impl ProofWriter {
    pub(crate) fn finish(self, value: Option<ProofValue>) {
        assert!(self.0.0.set(Attempt::Complete(value)).is_ok(), "one completion per proof");
    }

    pub(crate) fn request_owner(self) {
        assert!(self.0.0.set(Attempt::Owner(OnceLock::new())).is_ok(), "one attempt per proof");
    }
}

impl Drop for ProofWriter {
    fn drop(&mut self) {
        // Cancellation and a disconnected worker release every waiter.
        let _ = self.0.0.set(Attempt::Complete(None));
    }
}

/// Full declaration lookups can expose a matcher or auxiliary lemma
/// before the command has reached the front of the kernel queue.
struct NestedConstant {
    constant: Const,
    exported: crate::modules::Exported,
    axiom: OnceLock<Box<Const>>,
}

impl NestedConstant {
    fn get(&self, public: bool) -> Option<&Const> {
        use crate::modules::Exported;
        match (public, self.exported) {
            (true, Exported::Absent) => None,
            (true, Exported::Axiom) => Some(self.axiom.get_or_init(|| Box::new(self.constant.exported_axiom()))),
            _ => Some(&self.constant),
        }
    }
}

#[derive(Default)]
struct ProofView {
    nested: OnceLock<Vec<NestedConstant>>,
    realizations: OnceLock<Vec<NestedConstant>>,
}

struct PendingTheorem {
    signature: Const,
    proof: Proof,
}

type PendingTheorems = im::HashMap<usize, Arc<PendingTheorem>, rustc_hash::FxBuildHasher>;

impl From<Expr> for LazyExpr {
    #[inline]
    fn from(e: Expr) -> Self { Self::Ready(e) }
}

impl LazyExpr {
    #[inline]
    pub fn ready(e: Expr) -> Self { Self::Ready(e) }
    #[inline]
    pub fn lazy(module: u32, node: u32) -> Self { Self::Mapped { module, node } }

    #[inline]
    pub fn get_ready(&self) -> Option<Expr> {
        match *self {
            Self::Ready(e) => Some(e),
            Self::Mapped { .. } | Self::Pending(_) => None,
        }
    }

    #[inline]
    pub fn expect_ready(&self) -> Expr {
        self.get_ready().expect("expected an eager theorem proof")
    }

    #[inline]
    pub fn source(&self) -> Option<(u32, u32)> {
        match *self {
            Self::Ready(_) | Self::Pending(_) => None,
            Self::Mapped { module, node } => Some((module, node)),
        }
    }

    /// Identity for caching without forcing lazy proof decoding.
    #[inline]
    pub fn identity(&self) -> (u32, u32) {
        match *self {
            Self::Ready(e) => (e.0, u32::MAX),
            Self::Pending(i) => (u32::MAX, u32::try_from(i).expect("constant index")),
            Self::Mapped { module, node } => (module, node),
        }
    }
}

#[derive(Clone, Debug)]
pub enum Kind {
    Axiom,
    /// `partial`: Lean's `DefinitionSafety.partial` (the constant is then not `unsafe_`).
    Def { value: Expr, hints: Hints, all: Block, partial: bool },
    Thm { value: LazyExpr, all: Block },
    Opaque { value: Expr, all: Block },
    /// 0 type, 1 ctor, 2 lift, 3 ind
    Quot(u8),
    Induct { nparams: u32, nindices: u32, all: Vec<Name>, ctors: Vec<Name>, is_rec: bool, reflexive: bool, nnested: u32 },
    Ctor { induct: Name, cidx: u32, nparams: u32, nfields: u32 },
    Rec { all: Vec<Name>, nparams: u32, nindices: u32, nmotives: u32, nminors: u32, rules: Vec<RecRule>, k: bool },
}

impl Kind {
    pub const AXIOM: u8 = 0;
    pub const DEFINITION: u8 = 1;
    pub const THEOREM: u8 = 2;
    pub const OPAQUE: u8 = 3;
    pub const QUOT: u8 = 4;
    pub const INDUCT: u8 = 5;
    pub const CTOR: u8 = 6;
    pub const RECURSOR: u8 = 7;
    /// The kind's tag in an artifact's constant record: 0 axiom, 1 definition, 2 theorem, 3 opaque, 4 quotient,
    /// 5 inductive, 6 constructor, 7 recursor.
    pub fn tag(&self) -> u8 {
        match self {
            Kind::Axiom => 0,
            Kind::Def { .. } => 1,
            Kind::Thm { .. } => 2,
            Kind::Opaque { .. } => 3,
            Kind::Quot(_) => 4,
            Kind::Induct { .. } => 5,
            Kind::Ctor { .. } => 6,
            Kind::Rec { .. } => 7,
        }
    }
}

#[derive(Clone, Debug)]
pub struct Const {
    pub name: Name,
    pub lparams: Vec<Name>,
    pub ty: Expr,
    pub kind: Kind,
    pub unsafe_: bool,
}

impl Const {
    /// Whether this constant carries a value (definition, theorem, or opaque), without forcing lazy proof decoding.
    #[inline]
    pub fn has_value(&self) -> bool {
        matches!(self.kind, Kind::Def { .. } | Kind::Thm { .. } | Kind::Opaque { .. })
    }
    /// The value stored directly in the constant. Artifact-backed theorems
    /// carry a source instead and resolve through [`Env::thm_value`].
    #[inline]
    pub fn eager_value(&self) -> Option<Expr> {
        match &self.kind {
            Kind::Def { value, .. } | Kind::Opaque { value, .. } => Some(*value),
            Kind::Thm { value, .. } => value.get_ready(),
            _ => None,
        }
    }
    /// The value of an eager constant. Use [`Env::value`] for imported theorems.
    #[inline]
    pub fn ready_value(&self) -> Option<Expr> {
        match &self.kind {
            Kind::Def { value, .. } | Kind::Opaque { value, .. } => Some(*value),
            Kind::Thm { value, .. } => Some(value.expect_ready()),
            _ => None,
        }
    }
    /// Value identity for version/cache keys without forcing lazy proof decoding.
    #[inline]
    pub fn value_identity(&self) -> Option<(u32, u32)> {
        match &self.kind {
            Kind::Def { value, .. } | Kind::Opaque { value, .. } => Some((value.0, u32::MAX)),
            Kind::Thm { value, .. } => Some(value.identity()),
            _ => None,
        }
    }
    /// Lean's `ConstantInfo.all`.
    pub fn all(&self) -> &[Name] {
        match &self.kind {
            Kind::Def { all: Block::Mutual(all), .. } | Kind::Thm { all: Block::Mutual(all), .. } | Kind::Opaque { all: Block::Mutual(all), .. } => all,
            Kind::Induct { all, .. } => all,
            _ => std::slice::from_ref(&self.name),
        }
    }
    pub fn height(&self) -> u32 {
        match self.kind {
            Kind::Def { hints: Hints::Regular(h), .. } => h,
            Kind::Def { hints: Hints::Abbrev, .. } => u32::MAX,
            _ => 0,
        }
    }

    /// The axiom view of a declaration whose value is hidden by `Lean.addDeclCore`.
    #[inline]
    pub(crate) fn exported_axiom_unsafe(&self) -> bool {
        match self.kind {
            Kind::Thm { .. } => false,
            Kind::Def { partial, .. } => self.unsafe_ || partial,
            _ => self.unsafe_,
        }
    }

    pub(crate) fn exported_axiom(&self) -> Self {
        Self { name: self.name, lparams: self.lparams.clone(), ty: self.ty, kind: Kind::Axiom, unsafe_: self.exported_axiom_unsafe() }
    }
}

/// Lower bounds on expression IDs mentioning a Lean free variable in this store.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct FVarBounds {
    /// The original declaration or any alias, for abstraction and replacement.
    pub any: u32,
    /// Only the aliases need translation in the original declaration's context.
    pub aliases: u32,
}

/// Terms, levels and names, shared by the whole elaborator.
pub struct Store {
    pub names: Names,
    pub lv: LevelStore,
    pub ex: Exprs,
    /// Reusable traversal caches.
    pub pool: MapPool,
    /// Free variables that stand for an older one (the root): Lean declared the same ID again with another type
    /// (`replaceLocalDeclDefEq`), so abstracting either abstracts both.
    pub fvar_alias: rustc_hash::FxHashMap<u32, u32>,
    /// Roots with at least one alias, and their bounds in this expression store.
    pub aliased_roots: rustc_hash::FxHashMap<u32, FVarBounds>,
    /// Monotonic version incremented whenever `aliased_roots` gains a key or lowers an entry's bound.
    pub fvar_alias_ver: u64,
    /// Context caches can skip new roots absent from the context. A zero root invalidates all contexts.
    pub aliased_root_events: Vec<(u64, u32)>,
}

/// Lasting names, universe levels and terms of one command. A reader starts
/// with these exact IDs, empty traversal caches and no declaration-local aliases.
pub(crate) struct PublishedStore {
    names: crate::name::PublishedNames,
    levels: crate::level::PublishedLevels,
    expressions: crate::expr::PublishedExpressions,
}

/// Reserved space for one reader's private suffix, independent of any prefix.
#[derive(Default)]
pub(crate) struct ReaderBuffers {
    names: crate::name::NameBuffers,
    levels: crate::level::LevelBuffers,
    expressions: crate::expr::ExprBuffers,
}

impl PublishedStore {
    pub(crate) fn branch(self, buffers: ReaderBuffers) -> Store {
        Store::from_parts(self.names.branch(buffers.names), self.levels.branch(buffers.levels),
            self.expressions.branch(buffers.expressions))
    }
}

impl Store {
    pub(crate) fn into_buffers(self) -> ReaderBuffers {
        ReaderBuffers {
            names: self.names.into_buffers(),
            levels: self.lv.into_buffers(),
            expressions: self.ex.into_buffers(),
        }
    }
}

impl Store {
    pub(crate) fn publish(&self) -> PublishedStore {
        PublishedStore {
            names: self.names.publish(), levels: self.lv.publish(), expressions: self.ex.publish(),
        }
    }

    fn from_parts(names: Names, lv: LevelStore, ex: Exprs) -> Self {
        Self {
            names, lv, ex, pool: MapPool::default(), fvar_alias: Default::default(), aliased_roots: Default::default(),
            fvar_alias_ver: 0, aliased_root_events: Vec::new(),
        }
    }

    /// Mark the terms and levels made so far as lasting (the declarations' are made after, and `rewind` forgets
    /// them), and make every closed term and level from now on in the persistent segment
    /// ([`Exprs::persist_closed`], [`LevelStore::persist_closed`]).
    pub fn set_checkpoint(&mut self) {
        self.lv.checkpoint();
        self.ex.set_checkpoint();
        self.lv.persist_closed();
        self.ex.persist_closed();
    }
    /// The free variable `x` stands for (itself unless it is an alias).
    #[inline]
    pub fn fvar_root(&self, x: u32) -> u32 {
        self.fvar_alias.get(&x).copied().unwrap_or(x)
    }
    #[inline]
    pub fn same_fvar(&self, x: u32, y: u32) -> bool {
        x == y || !self.fvar_alias.is_empty() && self.fvar_root(x) == self.fvar_root(y)
    }

    /// Record that `alias` stands for `root` and maintain `aliased_roots`.
    pub fn add_fvar_alias(&mut self, alias: u32, root: u32) {
        self.fvar_alias.insert(alias, root);
        let next = self.ex.next_local_id();
        let e_root = self.ex.find_fvar(root).map_or(next, |e| e.0);
        let e_alias = self.ex.find_fvar(alias).map_or(next, |e| e.0);
        let bounds = FVarBounds { any: e_root.min(e_alias), aliases: e_alias };
        let ev_root = match self.aliased_roots.entry(root) {
            std::collections::hash_map::Entry::Vacant(v) => {
                v.insert(bounds);
                if root <= alias { root } else { 0 }
            }
            std::collections::hash_map::Entry::Occupied(mut o) => {
                let old = *o.get();
                let new = FVarBounds { any: old.any.min(bounds.any), aliases: old.aliases.min(bounds.aliases) };
                if old == new {
                    return;
                }
                // A context with a replacement declaration can omit the root itself.
                *o.get_mut() = new;
                0
            }
        };
        self.fvar_alias_ver = self.fvar_alias_ver.wrapping_add(1);
        self.aliased_root_events.push((self.fvar_alias_ver, ev_root));
    }
    /// Clear all free-variable aliases and their root bounds.
    pub fn clear_fvar_aliases(&mut self) {
        if !self.fvar_alias.is_empty() {
            crate::shared::clear_map(&mut self.fvar_alias);
            crate::shared::clear_map(&mut self.aliased_roots);
            self.aliased_root_events.clear();
            self.fvar_alias_ver = self.fvar_alias_ver.wrapping_add(1);
        }
    }
    /// A lower bound on `Expr.0` for any node structurally containing `x` or an alias of `x`.
    /// Returns `u32::MAX` when no existing node can contain `x` (or any alias of it).
    #[inline]
    pub fn fvar_lower_bound(&self, x: u32) -> u32 {
        if x == u32::MAX {
            return u32::MAX;
        }
        if !self.fvar_alias.is_empty() {
            let root = self.fvar_root(x);
            if let Some(bounds) = self.aliased_roots.get(&root) {
                return bounds.any;
            }
        }
        self.ex.find_fvar(x).map_or(u32::MAX, |e| e.0)
    }
    /// The position in `xs` of the last free variable `x` is or stands for.
    #[inline]
    pub fn fvar_pos(&self, xs: &[u32], x: u32) -> Option<usize> {
        if self.fvar_alias.is_empty() {
            return xs.iter().rposition(|&y| y == x);
        }
        let r = self.fvar_root(x);
        xs.iter().rposition(|&y| self.fvar_root(y) == r)
    }
    /// A store with no names, levels or terms beyond the ones every store has.
    pub fn empty() -> Store {
        let ex = crate::expr::Exprs::new(crate::expr::Base::default(), Vec::new(), Vec::new(), Vec::new());
        Self::from_parts(Names::new(), LevelStore::new(), ex)
    }
}

/// Traversal caches handed out to term traversals, so that each traversal neither allocates nor clears one.
#[derive(Default)]
pub struct MapPool {
    free: Vec<Box<TCache>>,
}

impl MapPool {
    pub fn take(&mut self) -> Box<TCache> {
        let mut c = self.free.pop().unwrap_or_else(TCache::new);
        c.begin();
        c
    }
    pub fn give(&mut self, c: Box<TCache>) {
        if c.slots.len() <= 1 << TCACHE_KEEP_BITS {
            self.free.push(c);
        }
    }
}

/// The bits of the largest traversal cache the pool keeps for reuse, so that one large traversal does not hold its
/// memory afterwards.
const TCACHE_KEEP_BITS: u32 = 14;
/// The bits of a new traversal cache, as large as most traversals need, so that it seldom grows; it grows twofold.
const TCACHE_MIN_BITS: u32 = 10;

/// A memo from a term and a caller-supplied key to a term, by linear probing. The key identifies the binder offset
/// during a traversal or the receiving context during free-variable translation. A generation invalidates old
/// entries. The memo is exact: it keeps every entry of the current traversal, so that what a traversal visits, and
/// the units it counts, depend on the term alone, not on term numbering or earlier traversals (ideas/heartbeats.md,
/// rule 6). It grows when a key's probe runs past [`TCACHE_PROBE`] slots.
pub struct TCache {
    slots: Box<[(u64, u32, u32)]>,
    shift: u32,
    generation: u32,
    /// Level lists already substituted in this traversal (universe instantiation).
    pub lists: Vec<(u32, u32)>,
}

/// The slots a key's probe may take before a small (< 256 KiB) cache grows.
const TCACHE_PROBE_SMALL: usize = 8;
/// At `bits = 14..=15` (256-512 KiB, the pool retention ceiling), allow 16 sequential linear probes so
/// mid-size traversals stay cache-friendly and pooled. At `bits >= 16` (1 MiB+), switch to triangular
/// probing (`i + 1, + 2, + 3, ...`) up to 64 probes so large caches fill cleanly without primary-clustering
/// blowups.
const TCACHE_MED_SHIFT: u32 = 64 - 14;
const TCACHE_PROBE_MED: usize = 16;
const TCACHE_LARGE_SHIFT: u32 = 64 - 16;
const TCACHE_PROBE_LARGE: usize = 64;

impl TCache {
    fn new() -> Box<TCache> {
        Box::new(TCache { slots: vec![(0, 0, 0); 1 << TCACHE_MIN_BITS].into_boxed_slice(), shift: 64 - TCACHE_MIN_BITS, generation: 0, lists: Vec::new() })
    }
    fn begin(&mut self) {
        self.lists.clear();
        self.generation = self.generation.wrapping_add(1);
        if self.generation == 0 {
            self.slots.fill((0, 0, 0));
            self.generation = 1;
        }
    }
    #[inline]
    fn slot(&self, key: u64) -> usize {
        (key.wrapping_mul(0x9E37_79B9_7F4A_7C15) >> self.shift) as usize
    }
    #[inline]
    pub fn get(&self, e: Expr, off: u32) -> Option<Expr> {
        crate::units::unit(crate::units::Path::Traverse);
        let key = (e.0 as u64) | (off as u64) << 32;
        let i = self.slot(key);
        let (k, v, g) = self.slots[i];
        if g != self.generation {
            return None;
        }
        if k == key {
            return Some(Expr(v));
        }
        self.get_after(i, key)
    }
    /// [`TCache::get`] past a first slot that holds another key, within the probe's reach, where `put` places keys.
    /// Probe limit for small and medium (`bits < 16`) linear-probing tables.
    #[inline]
    fn linear_probe_limit(&self) -> usize {
        if self.shift <= TCACHE_MED_SHIFT {
            TCACHE_PROBE_MED
        } else {
            TCACHE_PROBE_SMALL
        }
    }
    #[inline(never)]
    fn get_after(&self, mut i: usize, key: u64) -> Option<Expr> {
        let mask = self.slots.len() - 1;
        if self.shift <= TCACHE_LARGE_SHIFT {
            for p in 1..TCACHE_PROBE_LARGE {
                i = (i + p) & mask;
                let (k, v, g) = self.slots[i];
                if g != self.generation {
                    return None;
                }
                if k == key {
                    return Some(Expr(v));
                }
            }
        } else {
            for _ in 1..self.linear_probe_limit() {
                i = (i + 1) & mask;
                let (k, v, g) = self.slots[i];
                if g != self.generation {
                    return None;
                }
                if k == key {
                    return Some(Expr(v));
                }
            }
        }
        None
    }
    #[inline]
    pub fn put(&mut self, e: Expr, off: u32, r: Expr) {
        let key = (e.0 as u64) | (off as u64) << 32;
        let i = self.slot(key);
        let (k, _, g) = self.slots[i];
        if g != self.generation || k == key {
            self.slots[i] = (key, r.0, self.generation);
        } else {
            self.put_after(i, key, r.0);
        }
    }
    /// [`TCache::put`] past a first slot that holds another key: the next free slot within the probe's reach, else
    /// the cache grows.
    #[inline(never)]
    fn put_after(&mut self, mut i: usize, key: u64, v: u32) {
        let mask = self.slots.len() - 1;
        if self.shift <= TCACHE_LARGE_SHIFT {
            for p in 1..TCACHE_PROBE_LARGE {
                i = (i + p) & mask;
                let (k, _, g) = self.slots[i];
                if g != self.generation || k == key {
                    self.slots[i] = (key, v, self.generation);
                    return;
                }
            }
        } else {
            for _ in 1..self.linear_probe_limit() {
                i = (i + 1) & mask;
                let (k, _, g) = self.slots[i];
                if g != self.generation || k == key {
                    self.slots[i] = (key, v, self.generation);
                    return;
                }
            }
        }
        self.grow();
        let i = self.slot(key);
        let (k, _, g) = self.slots[i];
        if g != self.generation || k == key {
            self.slots[i] = (key, v, self.generation);
        } else {
            self.put_after(i, key, v);
        }
    }
    #[inline(never)]
    fn grow(&mut self) {
        let bits = 64 - self.shift + 1;
        let old = std::mem::replace(&mut self.slots, vec![(0, 0, 0); 1 << bits].into_boxed_slice());
        self.shift = 64 - bits;
        let generation = self.generation;
        self.generation = 1;
        for (k, v, g) in old.iter().copied() {
            if g == generation {
                self.put(Expr(k as u32), (k >> 32) as u32, Expr(v));
            }
        }
    }
}

/// A function defined by well-founded recursion as Lean's `WF.EqnInfo` records it, for its equation lemmas: the
/// definition after `cleanPreDef` (`ty`, `value`, with recursive calls to the clique's functions), the clique, the
/// non-recursive definition, and the fixed parameters (their number, each function's map from its parameters to
/// them, the dependencies among them); with the module that defined it.
#[derive(Clone, Debug)]
pub struct WfEqnInfo {
    pub lparams: Vec<Name>,
    pub ty: Expr,
    pub value: Expr,
    pub decl_names: Vec<Name>,
    pub non_rec: Name,
    pub num_fixed: u32,
    pub perms: Vec<Vec<Option<u32>>>,
    pub rev_deps: Vec<Vec<Vec<u32>>>,
    pub module: u32,
}

/// The pre-definition registered by `Structural.eqnInfoExt`, before smart unfolding removes unused lets.
#[derive(Clone, Debug)]
pub struct StructuralEqnInfo {
    pub lparams: Vec<Name>,
    pub ty: Expr,
    pub value: Expr,
    pub decl_names: Vec<Name>,
    pub rec_arg_pos: u32,
    pub num_fixed: u32,
    pub perms: Vec<Vec<Option<u32>>>,
    pub rev_deps: Vec<Vec<Vec<u32>>>,
    pub module: u32,
}

/// The constant records of the snapshot in `dir`, after its format word.
fn const_records(dir: &Path) -> &'static [u8] {
    let path = dir.join("consts.bin");
    let bytes = map(&path);
    let format = bytes.get(..4).map(|w| u32::from_le_bytes(w.try_into().unwrap()));
    assert!(format == Some(crate::info::CONSTS_FORMAT), "{} has constant records of another layout than this elaborator's; rebuild the snapshot (build-env from a fresh directory)", path.display());
    &bytes[4..]
}

#[derive(Clone, Copy)]
struct LazyImportedMeta {
    name: Name,
    mod_idx: u32,
    const_idx: u32,
    lparams: u32,
}

const IMPORTED_DECODED_CHUNK: usize = 256;

struct MappedLazyImported {
    map: memmap2::Mmap,
    offset: usize,
    len: usize,
}

impl MappedLazyImported {
    #[inline]
    fn get(&self, i: usize) -> LazyImportedMeta {
        let off = self.offset + i * 16;
        let b = &self.map[off..off + 16];
        LazyImportedMeta {
            name: Name(u32::from_le_bytes([b[0], b[1], b[2], b[3]])),
            mod_idx: u32::from_le_bytes([b[4], b[5], b[6], b[7]]),
            const_idx: u32::from_le_bytes([b[8], b[9], b[10], b[11]]),
            lparams: u32::from_le_bytes([b[12], b[13], b[14], b[15]]),
        }
    }

    #[inline]
    fn name_at(&self, i: usize) -> Name {
        let off = self.offset + i * 16;
        let b = &self.map[off..off + 4];
        Name(u32::from_le_bytes([b[0], b[1], b[2], b[3]]))
    }

    #[inline]
    fn lparam_count(&self, i: usize) -> usize {
        let off = self.offset + i * 16 + 12;
        let b = &self.map[off..off + 4];
        u32::from_le_bytes([b[0], b[1], b[2], b[3]]) as usize
    }
}

/// Snapshot declarations retain their wire representation (or lazy artifact handle) until a caller needs their kernel data.
#[derive(Default)]
struct ImportedConstants {
    bytes: &'static [u8],
    starts: Vec<usize>,
    lazy: Option<MappedLazyImported>,
    decoded: Box<[std::sync::OnceLock<Box<[std::sync::OnceLock<Box<Const>>]>>]>,
}

impl ImportedConstants {
    fn alloc_decoded(len: usize) -> Box<[std::sync::OnceLock<Box<[std::sync::OnceLock<Box<Const>>]>>]> {
        let chunks = len.div_ceil(IMPORTED_DECODED_CHUNK);
        (0..chunks).map(|_| std::sync::OnceLock::new()).collect()
    }

    fn read(bytes: &'static [u8]) -> Self {
        let mut starts = Vec::new();
        let mut r = R(bytes, 0);
        while !r.done() {
            starts.push(r.1);
            read_const::<false>(&mut r);
        }
        let decoded = Self::alloc_decoded(starts.len());
        Self { bytes, starts, lazy: None, decoded }
    }

    fn from_lazy_mmap(map: memmap2::Mmap, offset: usize, len: usize) -> Self {
        let decoded = Self::alloc_decoded(len);
        Self { bytes: &[], starts: Vec::new(), lazy: Some(MappedLazyImported { map, offset, len }), decoded }
    }

    #[inline]
    fn len(&self) -> usize {
        match &self.lazy {
            Some(l) => l.len,
            None => self.starts.len(),
        }
    }

    #[inline]
    fn decoded_slot(&self, i: usize) -> &std::sync::OnceLock<Box<Const>> {
        let chunk_idx = i / IMPORTED_DECODED_CHUNK;
        let chunk = self.decoded[chunk_idx].get_or_init(|| {
            let remaining = self.len() - chunk_idx * IMPORTED_DECODED_CHUNK;
            let chunk_len = remaining.min(IMPORTED_DECODED_CHUNK);
            (0..chunk_len).map(|_| std::sync::OnceLock::new()).collect()
        });
        &chunk[i % IMPORTED_DECODED_CHUNK]
    }

    fn decoded_count(&self) -> usize {
        self.decoded
            .iter()
            .filter_map(|c| c.get())
            .flat_map(|c| c.iter())
            .filter(|cell| cell.get().is_some())
            .count()
    }

    #[inline]
    fn name_at(&self, i: usize) -> Name {
        match &self.lazy {
            Some(l) => l.name_at(i),
            None => Name(R(self.bytes, self.starts[i]).u32()),
        }
    }

    fn get(&self, i: usize) -> &Const {
        self.decoded_slot(i).get_or_init(|| {
            assert!(self.lazy.is_none(), "eager access to undecoded lazy dependency constant {i}");
            Box::new(read_const::<true>(&mut R(self.bytes, self.starts[i])))
        })
    }

    #[inline]
    fn get_if_decoded(&self, i: usize) -> Option<&Const> {
        self.decoded[i / IMPORTED_DECODED_CHUNK]
            .get()
            .and_then(|c| c[i % IMPORTED_DECODED_CHUNK].get())
            .map(|b| &**b)
    }

    #[cold]
    #[inline(never)]
    fn decode_value(&self, i: usize, mapped: &[Arc<MappedModule>], st: &Store, lane_memos: &LaneMemos) -> Const {
        match &self.lazy {
            Some(l) => {
                let meta = l.get(i);
                mapped[meta.mod_idx as usize].decode_const(meta.mod_idx, meta.const_idx, st, lane_memos)
            }
            None => read_const::<true>(&mut R(self.bytes, self.starts[i])),
        }
    }

    #[inline]
    fn lparam_count(&self, i: usize) -> usize {
        match &self.lazy {
            Some(l) => l.lparam_count(i),
            None => R(self.bytes, self.starts[i] + 4).u32() as usize,
        }
    }
}

/// The constant index's writes that take it from revision `from` to revision `to`: each name with the value written and
/// the value it replaces, in order. The revision log only grows, so the writes of a pair of revisions never change.
#[derive(Clone)]
pub(crate) struct Walk {
    from: usize,
    to: usize,
    steps: std::rc::Rc<[(Name, u32, u32)]>,
}

const ZYGOTE_CONST_BASE: usize = 0x5c00_0000_0000;
const ZYGOTE_CONST_CAP: usize = 16 << 30;

static ZYGOTE_CONST_ARENA: OnceLock<std::sync::Mutex<Result<lean_rt::region::RegionArena, ()>>> = OnceLock::new();

fn zygote_const_append(file: &std::fs::File, offset: usize, len: usize) -> Option<&'static [u8]> {
    if crate::build::recovery::in_lane()
        || !crate::elab::lean_meta::is_multi_module_build()
        || crate::elab::lean_meta::region_packs_off()
    {
        return None;
    }
    let mu = ZYGOTE_CONST_ARENA.get_or_init(|| {
        let dir = crate::elab::lean_meta::cache_dir().join("region-packs");
        std::sync::Mutex::new(lean_rt::region::RegionArena::open_bytes(&dir, ZYGOTE_CONST_BASE, ZYGOTE_CONST_CAP)
            .map_err(|e| eprintln!("zygote constant pack: not opened, each process maps the build's constants itself: {e}")))
    });
    let mut guard = mu.lock().ok()?;
    let Ok(arena) = guard.as_mut() else { return None };
    arena.append_bytes(file, offset, len).unwrap_or_else(|e| {
        eprintln!("zygote constant pack: a section not appended, each process maps it itself: {e}");
        None
    })
}

/// Prevent a forked worker that did not inherit an open constant pack arena from creating a
/// fresh per-worker unlinked pack file; an inherited arena already refuses child appends by
/// owner PID in [`lean_rt::region::RegionArena::append_bytes`].
pub(crate) fn after_fork() {
    let _ = ZYGOTE_CONST_ARENA.set(std::sync::Mutex::new(Err(())));
}

fn zygote_const_used_range() -> Option<lean_rt::region::RegionRange> {
    let mu = ZYGOTE_CONST_ARENA.get()?;
    let guard = mu.lock().ok()?;
    let Ok(arena) = guard.as_ref() else { return None };
    arena.used_range()
}

enum MappedSlice {
    Mmap { mmap: memmap2::Mmap, prefix: usize, len: usize },
    Arena(&'static [u8]),
}

impl MappedSlice {
    #[inline]
    fn data(&self) -> &[u8] {
        match self {
            Self::Mmap { mmap, prefix, len } => &mmap[*prefix..*prefix + *len],
            Self::Arena(bytes) => bytes,
        }
    }

    fn release_pages(&self) {
        match self {
            Self::Mmap { mmap, .. } => { let _ = crate::expr::release_mmap_pages(mmap); }
            Self::Arena(bytes) => lean_rt::region::release_arena_slice(bytes),
        }
    }
}

fn map_const_slice(file: &std::fs::File, offset: usize, len: usize) -> std::io::Result<MappedSlice> {
    assert!(len > 0, "empty constants section");
    if let Some(bytes) = zygote_const_append(file, offset, len) {
        return Ok(MappedSlice::Arena(bytes));
    }
    let (mmap, prefix) = crate::artifact::map_immutable_range(file, offset, len)?;
    let _ = mmap.advise(memmap2::Advice::Random);
    Ok(MappedSlice::Mmap { mmap, prefix, len })
}

/// A module's `Section::Constants` as mapped: whole, or a partial artifact's prefix up to its first theorem-proof node
/// (`build::partial`), with the layout its bytes were checked against.
struct MappedConstants {
    slice: MappedSlice,
    layout: crate::build::const_section::ConstSectionLayout,
    partial: bool,
}

/// Process-wide table interning artifact hashes to compact `u32` ids for [`MappedModule`] and lazy expression roots.
struct ArtifactTable {
    hashes: Vec<crate::artifact::Hash>,
    by_hash: rustc_hash::FxHashMap<crate::artifact::Hash, u32>,
}

fn artifact_table() -> &'static std::sync::Mutex<ArtifactTable> {
    static TABLE: OnceLock<std::sync::Mutex<ArtifactTable>> = OnceLock::new();
    TABLE.get_or_init(|| std::sync::Mutex::new(ArtifactTable { hashes: Vec::new(), by_hash: Default::default() }))
}

fn intern_artifact(hash: crate::artifact::Hash) -> u32 {
    let mut t = artifact_table().lock().expect("artifact table");
    if let Some(&id) = t.by_hash.get(&hash) {
        return id;
    }
    let id = u32::try_from(t.hashes.len()).expect("artifact table overflow");
    t.hashes.push(hash);
    t.by_hash.insert(hash, id);
    id
}

pub(crate) fn artifact_hash(id: u32) -> crate::artifact::Hash {
    artifact_table().lock().expect("artifact table").hashes[id as usize]
}

/// Count distinct lanes that had to map each inherited constant section themselves.
/// A lane reports at most once per module. Charge one page per miss towards copying
/// the section into the shared arena, and require reuse even for a single page.
#[derive(Default)]
pub(crate) struct ConstantDemand(Vec<usize>);

impl ConstantDemand {
    fn record(&mut self, module: usize, bytes: usize) -> bool {
        if module >= self.0.len() { self.0.resize(module + 1, 0); }
        let count = &mut self.0[module];
        *count += 1;
        *count == bytes.div_ceil(4096).max(2)
    }

    /// The report is only a hint. Match it against the parent's own artifact before
    /// opening anything and leave the normal lazy read in charge of any cache error.
    pub(crate) fn absorb(&mut self, env: &Env, misses: Vec<(u32, crate::artifact::Hash)>) {
        if misses.is_empty() || crate::elab::lean_meta::region_packs_off() { return; }
        for (index, hash) in misses {
            if index as usize >= env.mapped_len() { continue; }
            let m = env.mapped_module(index);
            if m.artifact != hash || m.mapped.get().is_some() || !self.record(index as usize, m.len) { continue; }
            if let Ok(section) = map_constants(&m.path, m.offset, m.len, &m.artifact)
                && matches!(section.slice, MappedSlice::Arena(_))
            {
                let _ = m.mapped.set(section);
            }
        }
    }
}
/// Per-runtime decoding tables, indexed by mapped module position.
type LaneMemos = std::cell::RefCell<rustc_hash::FxHashMap<u32, Box<crate::build::const_section::DecodeMemo>>>;

/// A mapped artifact's shared `Section::Constants`. Each runtime decodes
/// its rows into its own store, with the same IDs for the inherited prefix.
pub struct MappedModule {
    /// The artifact's file, and where its `Section::Constants` lies in it.
    path: std::path::PathBuf,
    offset: usize,
    len: usize,
    /// The section, mapped on first access.
    mapped: OnceLock<MappedConstants>,
    /// The section of the artifact completed, mapped when a partial artifact's theorem proof is first read: kept for
    /// the module's life, as the mapping of the prefix is.
    completed: OnceLock<MappedConstants>,
    /// The hash naming the artifact the section is part of.
    artifact: crate::artifact::Hash,
    /// Compact process-wide id for `artifact` (shared with lazy expression roots).
    artifact_id: u32,
}

/// Map `Section::Constants` (`offset..offset+len`) of the artifact `artifact` at `path` with `MADV_RANDOM`, so that
/// sparse lookups do not read ahead into unused constants or theorem proofs: the bytes the file has of it, which a
/// partial artifact's record admits ending at its first theorem-proof node, and its layout checked against them.
/// A file that is neither, shorter with no record of its cut (one removed meanwhile), is refused: a mapping past a file's
/// end reads zeros or faults.
fn map_constants(path: &Path, offset: usize, len: usize, artifact: &crate::artifact::Hash) -> Result<MappedConstants, String> {
    let fail = |e: String| format!("{}: the constants section of the dependency artifact: {e}", path.display());
    let file = std::fs::File::open(path).map_err(|e| fail(e.to_string()))?;
    let file_len = file.metadata().map_err(|e| fail(e.to_string()))?.len() as usize;
    let end = offset.checked_add(len).ok_or_else(|| fail("past memory".into()))?;
    let partial = end > file_len;
    if partial && !(file_len > offset && crate::artifact::recorded_cut(artifact).map_err(fail)? == Some(file_len)) {
        return Err(fail(format!("{file_len} bytes, which end before the section's {end} and are no partial artifact's prefix")));
    }
    let readable = if partial { file_len - offset } else { len };
    let slice = map_const_slice(&file, offset, readable).map_err(|e| fail(e.to_string()))?;
    let parsed = if partial {
        crate::build::const_section::ConstSectionLayout::parse_prefix(slice.data(), len)
    } else {
        crate::build::const_section::ConstSectionLayout::parse(slice.data())
    };
    let layout = parsed.map_err(fail)?;
    Ok(MappedConstants { slice, layout, partial })
}

/// End the process on `cause`, a cache failure of the artifact `artifact` (`build::partial::fatal`).
fn constants_failure(artifact: &crate::artifact::Hash, theorem: Option<String>, cause: String) -> ! {
    crate::build::partial::fatal(&crate::build::partial::CacheError { artifact: *artifact, module: None, theorem, cause })
}

impl MappedModule {
    /// Defer opening and mapping `Section::Constants` at `path[offset..offset+len]` until the first constant, proof,
    /// `wf`, or `structural` lookup in this module (holds zero file descriptors and zero mappings when unused).
    pub fn deferred(path: std::path::PathBuf, offset: usize, len: usize, artifact: crate::artifact::Hash) -> Self {
        Self {
            path,
            offset,
            len,
            mapped: OnceLock::new(),
            completed: OnceLock::new(),
            artifact,
            artifact_id: intern_artifact(artifact),
        }
    }

    fn mapped(&self) -> &MappedConstants {
        self.mapped.get_or_init(|| map_constants(&self.path, self.offset, self.len, &self.artifact)
            .unwrap_or_else(|cause| constants_failure(&self.artifact, None, cause)))
    }

    /// Release clean mapped `Section::Constants` pages from this process's page tables (`MADV_DONTNEED`).
    pub(crate) fn release_pages(&self) {
        self.release_pages_filtered(false);
    }

    fn release_pages_filtered(&self, skip_arena: bool) {
        for m in [self.mapped.get(), self.completed.get()].into_iter().flatten() {
            if skip_arena && matches!(m.slice, MappedSlice::Arena(_)) {
                continue;
            }
            m.slice.release_pages();
        }
    }

    /// The section as mapped: a partial artifact's has its types, definitions and every table, but no theorem proofs
    /// ([`MappedModule::section_with`]).
    pub(crate) fn section(&self) -> crate::build::const_section::ConstSection<'_> {
        let m = self.mapped();
        crate::build::const_section::ConstSection::from_layout(m.slice.data(), m.layout)
    }

    /// The section with node `node`: a partial artifact's prefix has the nodes before its theorems' proofs, the
    /// artifact completed the rest ([`crate::build::partial::complete`]), which a failure to complete ends the process
    /// on, naming the theorem whose proof `node` is in (`st` decodes its name).
    fn section_with(&self, node: u32, st: &Store) -> crate::build::const_section::ConstSection<'_> {
        let m = self.mapped();
        if !m.partial || (node as usize) < m.layout.non_proof_nodes() {
            return self.section();
        }
        let c = self.completed.get_or_init(|| {
            let theorem = || {
                let sec = self.section();
                sec.theorem_with_proof(node).map(|i| {
                    let mut memo = crate::build::const_section::DecodeMemo::default();
                    let name = sec.decode_decl_name(sec.const_name_and_lparams(i).0, &mut crate::build::const_section::SharedStoreSink { st }, &mut memo);
                    st.names.display(name)
                })
            };
            let path = crate::build::partial::whole(&self.path, &self.artifact).unwrap_or_else(|mut e| {
                e.theorem = theorem();
                crate::build::partial::fatal(&e)
            });
            // The file whole, or, its record removed meanwhile, a prefix no record admits: a cache failure.
            match map_constants(&path, self.offset, self.len, &self.artifact) {
                Ok(c) if !c.partial => c,
                Ok(_) => constants_failure(&self.artifact, theorem(), format!("{}: still partial after its completion", path.display())),
                Err(cause) => constants_failure(&self.artifact, theorem(), cause),
            }
        });
        crate::build::const_section::ConstSection::from_layout(c.slice.data(), c.layout)
    }

    fn kind_tag(&self, const_idx: u32) -> u8 {
        self.section().kind_tag(const_idx as usize)
    }

    /// The hash naming the artifact the section is part of.
    pub fn artifact(&self) -> &crate::artifact::Hash {
        &self.artifact
    }

    /// Compact process-wide id for [`MappedModule::artifact`].
    #[inline]
    pub fn artifact_id(&self) -> u32 {
        self.artifact_id
    }

    #[inline]
    fn with_memo<R>(
        &self,
        mod_idx: u32,
        lane_memos: &LaneMemos,
        f: impl FnOnce(&mut crate::build::const_section::DecodeMemo) -> R,
    ) -> R {
        let mut map = lane_memos.borrow_mut();
        f(map.entry(mod_idx).or_default())
    }

    /// Constant `const_idx` with its definition's or opaque's value left to its node, and unless `typed` its type too
    /// ([`crate::build::const_section::ConstSection::decode_const_shell`]): nothing of it is kept here.
    fn decode_const_shell(&self, mod_idx: u32, const_idx: u32, typed: bool, st: &Store, lane_memos: &LaneMemos) -> (Const, Option<u32>) {
        let sec = self.section();
        self.with_memo(mod_idx, lane_memos, |memo| {
            let mut sink = crate::build::const_section::SharedStoreSink { st };
            sec.decode_const_shell(const_idx as usize, Some(mod_idx), typed, &mut sink, memo)
        })
    }

    /// Constant `const_idx` without decoding its type or definition/opaque value, returning their artifact node ids.
    fn decode_lazy_shell(&self, mod_idx: u32, const_idx: u32, st: &Store, lane_memos: &LaneMemos) -> (Const, u32, Option<u32>) {
        let sec = self.section();
        self.with_memo(mod_idx, lane_memos, |memo| {
            let mut sink = crate::build::const_section::SharedStoreSink { st };
            sec.decode_lazy_shell(const_idx as usize, Some(mod_idx), &mut sink, memo)
        })
    }

    fn decode_const(&self, mod_idx: u32, const_idx: u32, st: &Store, lane_memos: &LaneMemos) -> Const {
        let sec = self.section();
        self.with_memo(mod_idx, lane_memos, |memo| {
            let mut sink = crate::build::const_section::SharedStoreSink { st };
            sec.decode_const(const_idx as usize, Some(mod_idx), &mut sink, memo)
        })
    }

    fn decode_expr(&self, mod_idx: u32, node_idx: u32, st: &Store, lane_memos: &LaneMemos) -> Expr {
        let sec = self.section_with(node_idx, st);
        self.with_memo(mod_idx, lane_memos, |memo| {
            let mut sink = crate::build::const_section::SharedStoreSink { st };
            sec.decode_expr(node_idx, &mut sink, memo)
        })
    }

    fn decode_wf(&self, mod_idx: u32, wf_idx: u32, module: u32, st: &Store, lane_memos: &LaneMemos) -> WfEqnInfo {
        let sec = self.section();
        self.with_memo(mod_idx, lane_memos, |memo| {
            let mut sink = crate::build::const_section::SharedStoreSink { st };
            sec.decode_wf(wf_idx as usize, module, &mut sink, memo).1
        })
    }

    fn decode_structural(&self, mod_idx: u32, struct_idx: u32, module: u32, st: &Store, lane_memos: &LaneMemos) -> StructuralEqnInfo {
        let sec = self.section();
        self.with_memo(mod_idx, lane_memos, |memo| {
            let mut sink = crate::build::const_section::SharedStoreSink { st };
            sec.decode_structural(struct_idx as usize, module, &mut sink, memo).1
        })
    }
}

/// A lazy artifact-backed `WfEqnInfo`, decoded on first lookup in a lane.
#[derive(Clone, Debug)]
pub struct LazyWf {
    source: (u32, u32, u32),
    decoded: OnceLock<Box<WfEqnInfo>>,
}

/// A lazy artifact-backed `StructuralEqnInfo`, decoded on first lookup in a lane.
#[derive(Clone, Debug)]
pub struct LazyStructural {
    source: (u32, u32, u32),
    decoded: OnceLock<Box<StructuralEqnInfo>>,
}

const CONSTANT_CHUNK: usize = 256;

#[derive(Clone, Default)]
struct ConstantPrefix {
    chunks: Arc<Vec<OnceLock<Arc<[OnceLock<Box<Const>>]>>>>,
    len: usize,
}

impl ConstantPrefix {
    fn alloc_chunk() -> Arc<[OnceLock<Box<Const>>]> {
        (0..CONSTANT_CHUNK).map(|_| OnceLock::new()).collect::<Vec<_>>().into()
    }
    #[inline]
    fn get_slot(&self, index: usize) -> Option<&OnceLock<Box<Const>>> {
        assert!(index < self.len, "constant outside the published prefix");
        let chunk = self.chunks[index / CONSTANT_CHUNK].get()?;
        Some(&chunk[index % CONSTANT_CHUNK])
    }
    #[inline]
    fn slot(&self, index: usize) -> &OnceLock<Box<Const>> {
        assert!(index < self.len, "constant outside the published prefix");
        let chunk = self.chunks[index / CONSTANT_CHUNK].get_or_init(Self::alloc_chunk);
        &chunk[index % CONSTANT_CHUNK]
    }
    #[inline]
    fn at(&self, index: usize) -> &Const {
        self.get_slot(index).and_then(|s| s.get()).expect("published constant")
    }
}

const LOCAL_META_MOD_MASK: u32 = 0x00FF_FFFF;
const LOCAL_META_EAGER_MOD: u32 = LOCAL_META_MOD_MASK;
const LOCAL_META_WIDE_LPARAMS: u32 = 0xFF;

#[derive(Clone, Copy)]
struct LocalMeta {
    name: Name,
    /// `const_idx` when lazy; `0` when eager.
    const_idx: u32,
    /// Low 24 bits: `mapped_mod_idx` (`LOCAL_META_EAGER_MOD` when eager).
    /// High 8 bits: `lparams` (`LOCAL_META_WIDE_LPARAMS` when escaped to `wide_lparams`).
    mod_and_lparams: u32,
}

impl LocalMeta {
    #[inline]
    fn new(name: Name, mod_idx: u32, const_idx: u32, lparams: u32) -> (Self, bool) {
        assert!(mod_idx <= LOCAL_META_MOD_MASK, "mapped module index {mod_idx} exceeds 24-bit LocalMeta limit");
        let wide = lparams >= LOCAL_META_WIDE_LPARAMS;
        let lp = if wide { LOCAL_META_WIDE_LPARAMS } else { lparams };
        (Self { name, const_idx, mod_and_lparams: mod_idx | (lp << 24) }, wide)
    }

    #[inline]
    fn source(self) -> (u32, u32) {
        let mod_idx = self.mod_and_lparams & LOCAL_META_MOD_MASK;
        (if mod_idx == LOCAL_META_EAGER_MOD { u32::MAX } else { mod_idx }, self.const_idx)
    }

    #[inline]
    fn inline_lparams(self) -> u32 {
        self.mod_and_lparams >> 24
    }
}

/// An append-only journal shared at a command boundary. A reader can
/// append a private suffix and use the same positions for inherited rows.
struct Journal<T: Copy> {
    prefix: Option<MapPrefix<T>>,
    local: MapVec<T>,
}

impl<T: Copy> Default for Journal<T> {
    fn default() -> Self { Self { prefix: None, local: MapVec::default() } }
}

impl<T: Copy> Journal<T> {
    fn branch(prefix: MapPrefix<T>) -> Self {
        Self { prefix: Some(prefix), local: MapVec::default() }
    }

    fn publish(&self) -> MapPrefix<T> {
        assert!(self.prefix.is_none(), "only the command owner publishes a journal");
        self.local.publish_prefix(self.local.len())
    }

    #[inline]
    fn start(&self) -> usize {
        self.prefix.as_ref().map_or(0, |p| p.as_slice().len())
    }

    fn len(&self) -> usize { self.start() + self.local.len() }

    fn push(&mut self, row: T) { self.local.push(row); }
}

impl<T: Copy> std::ops::Index<usize> for Journal<T> {
    type Output = T;
    #[inline]
    fn index(&self, mut i: usize) -> &T {
        if let Some(prefix) = &self.prefix {
            if let Some(row) = prefix.as_slice().get(i) { return row; }
            i -= prefix.as_slice().len();
        }
        &self.local[i]
    }
}

struct PublishedLocal {
    pending: PendingTheorems,
    constants: ConstantPrefix,
    meta: MapPrefix<LocalMeta>,
    wide_lparams: crate::shared::Shared<rustc_hash::FxHashMap<usize, u32>>,
}

#[derive(Default)]
struct LocalConstants {
    pending: PendingTheorems,
    // These terms have been interned in this store. An older version on
    // another runtime decodes the same relative packet in its own store.
    views: rustc_hash::FxHashMap<usize, ProofView>,
    inherited: ConstantPrefix,
    own: ConstantPrefix,
    meta: Journal<LocalMeta>,
    wide_lparams: crate::shared::Shared<rustc_hash::FxHashMap<usize, u32>>,
}

impl LocalConstants {
    fn publish(&self) -> PublishedLocal {
        PublishedLocal { pending: self.pending.clone(), constants: self.own.clone(), meta: self.meta.publish(), wide_lparams: self.wide_lparams.clone() }
    }

    fn branch(view: PublishedLocal) -> Self {
        Self {
            views: view.pending.keys().map(|&i| (i, ProofView::default())).collect(),
            pending: view.pending, inherited: view.constants, own: ConstantPrefix::default(),
            meta: Journal::branch(view.meta), wide_lparams: view.wide_lparams,
        }
    }

    fn reserve_slot(&mut self) -> usize {
        let index = self.own.len;
        if index % CONSTANT_CHUNK == 0 {
            Arc::make_mut(&mut self.own.chunks).push(OnceLock::new());
        }
        self.own.len += 1;
        self.inherited.len + index
    }

    #[inline]
    fn push_meta(&mut self, index: usize, name: Name, mod_idx: u32, const_idx: u32, lparams: u32) {
        let (meta, wide) = LocalMeta::new(name, mod_idx, const_idx, lparams);
        if wide { self.wide_lparams.insert(index, lparams); }
        debug_assert_eq!(index, self.meta.len());
        self.meta.push(meta);
    }

    #[inline]
    fn meta_at(&self, index: usize) -> LocalMeta { self.meta[index] }

    fn own_slot(&self, index: usize) -> &OnceLock<Box<Const>> {
        self.own.slot(index - self.inherited.len)
    }

    fn push(&mut self, constant: Const, proof: Option<Proof>) {
        let name = constant.name;
        let lparams = constant.lparams.len() as u32;
        let index = self.reserve_slot();
        self.push_meta(index, name, LOCAL_META_EAGER_MOD, 0, lparams);
        if let Some(proof) = proof {
            self.views.insert(index, ProofView::default());
            self.pending.insert(index, Arc::new(PendingTheorem { signature: constant, proof }));
        } else {
            self.own_slot(index).set(Box::new(constant)).expect("a new constant position");
        }
    }

    fn push_lazy(&mut self, name: Name, source: (u32, u32), lparams: u32) {
        assert!(source.0 < LOCAL_META_EAGER_MOD, "lazy mapped module index {} exceeds 24-bit LocalMeta limit", source.0);
        let index = self.reserve_slot();
        self.push_meta(index, name, source.0, source.1, lparams);
    }

    #[inline]
    fn len(&self) -> usize { self.inherited.len + self.own.len }

    #[inline]
    fn name_at(&self, index: usize) -> Name { self.meta_at(index).name }

    #[inline]
    fn lparam_count(&self, index: usize) -> usize {
        let lp = self.meta_at(index).inline_lparams();
        if lp == LOCAL_META_WIDE_LPARAMS {
            self.wide_lparams[&index] as usize
        } else {
            lp as usize
        }
    }

    #[inline]
    fn get_if_decoded(&self, index: usize) -> Option<&Const> {
        // An older version must keep its own view even after the owner
        // fills the slot with a term outside the older store prefix.
        if !self.pending.is_empty() && let Some(p) = self.pending.get(&index) {
            return Some(&p.signature);
        }
        let slot = if index < self.inherited.len {
            self.inherited.get_slot(index)
        } else {
            self.own.get_slot(index - self.inherited.len)
        };
        slot?.get().map(Box::as_ref)
    }

    #[cold]
    #[inline(never)]
    fn decode_value(&self, index: usize, mapped: &[Arc<MappedModule>], st: &Store, lane_memos: &LaneMemos) -> Const {
        let (mod_idx, const_idx) = self.meta_at(index).source();
        assert!(mod_idx != u32::MAX, "uninitialized eager constant slot {index}");
        mapped[mod_idx as usize].decode_const(mod_idx, const_idx, st, lane_memos)
    }

}

impl FromIterator<Const> for LocalConstants {
    fn from_iter<T: IntoIterator<Item = Const>>(constants: T) -> Self {
        let mut out = Self::default();
        for constant in constants { out.push(constant, None); }
        out
    }
}

#[derive(Clone, Copy, bytemuck::Pod, bytemuck::Zeroable)]
#[repr(C)]
struct ConstantRevision {
    parent: u32,
    depth: u32,
    name: Name,
    old: u32,
    value: u32,
}

enum IndexBase {
    File(std::fs::File),
    Constants(usize),
}

/// Declaration records and name visibility at one environment boundary.
pub(crate) struct PublishedConstants {
    tables: ConstantTables,
    local: PublishedLocal,
    base: Arc<IndexBase>,
    revisions: MapPrefix<ConstantRevision>,
    revision: usize,
}

/// The reader's name index replays the writer's changes from the same initial snapshot.
pub(crate) struct ConstantReader {
    base: Arc<IndexBase>,
    index: MapVec<u32>,
    revisions: MapPrefix<ConstantRevision>,
    revision: usize,
}

impl ConstantReader {
    pub(crate) fn select(&mut self, view: &PublishedConstants) {
        assert!(Arc::ptr_eq(&self.base, &view.base), "a constant reader belongs to one environment");
        if view.revisions.as_slice().len() > self.revisions.as_slice().len() {
            self.revisions = view.revisions.clone();
        }
        let walk = constant_walk(self.revisions.as_slice(), self.revision, view.revision);
        for &(name, value, _) in walk.steps.iter() {
            Self::write(&mut self.index, name, value);
        }
        self.revision = view.revision;
    }

    fn write(index: &mut MapVec<u32>, name: Name, value: u32) {
        let position = name.0 as usize;
        while index.len() <= position { index.push(u32::MAX); }
        index.set(position, value);
    }
}

impl PublishedConstants {
    /// Only the selected name index is mutable at checkout. Reuse its
    /// file-backed mapping and walk the difference between adjacent versions.
    pub(crate) fn branch(self, cursor: &mut Option<ConstantReader>) -> Env {
        let reader = match cursor.take() {
            Some(mut r) if Arc::ptr_eq(&r.base, &self.base) => {
                r.select(&self);
                r
            }
            _ => self.reader(),
        };
        let mut env = Env::from_parts(self.tables, LocalConstants::branch(self.local),
            reader.index, self.base, Journal::branch(self.revisions), self.revision);
        env.private_decodes();
        env
    }

    fn reader(&self) -> ConstantReader {
        let index = match self.base.as_ref() {
            IndexBase::File(file) => MapVec::from_file(file),
            IndexBase::Constants(count) => {
                let mut index = MapVec::default();
                for position in 0..*count {
                    ConstantReader::write(&mut index, self.local.constants.at(position).name, position as u32);
                }
                index
            }
        };
        let mut reader = ConstantReader {
            base: self.base.clone(), index, revisions: self.revisions.clone(), revision: 0,
        };
        reader.select(self);
        reader
    }

}

/// Append-only per-lane side cache for lazily decoded entries, avoiding writes into inherited zygote
/// `AtomicPtr`/`OnceLock` pages after `fork()`.
struct LaneCache<K, V> {
    entries: crate::expr::ChunkedArena<V, 8>,
    map: std::cell::RefCell<rustc_hash::FxHashMap<K, usize>>,
}

impl<K: Eq + std::hash::Hash, V> LaneCache<K, V> {
    fn new() -> Self { Self { entries: crate::expr::ChunkedArena::new(), map: Default::default() } }

    #[inline]
    fn get(&self, key: &K) -> Option<&V> {
        let slot = *self.map.borrow().get(key)?;
        Some(self.entries.get(slot))
    }

    fn get_or_init(&self, key: K, init: impl FnOnce() -> V) -> &V {
        if let Some(v) = self.get(&key) {
            return v;
        }
        let val = init();
        if let Some(v) = self.get(&key) {
            return v;
        }
        let slot = self.entries.push_shared(val);
        self.map.borrow_mut().insert(key, slot);
        self.entries.get(slot)
    }
}

/// Two-level sparse pointer table (512 slots / 4 KiB per touched block) for per-lane lazy constant decoding:
/// O(1) array lookup without hashing, and zero writes into inherited zygote slot pages after `fork()`.
struct LaneSlotCache<V> {
    pages: Box<[std::cell::OnceCell<Box<[std::cell::OnceCell<Box<V>>; 512]>>]>,
    overflow: LaneCache<usize, V>,
    /// The slots filled.
    filled: std::cell::Cell<usize>,
}

impl<V> LaneSlotCache<V> {
    fn with_len(len: usize) -> Self {
        let page_count = len.div_ceil(512);
        Self {
            pages: (0..page_count).map(|_| std::cell::OnceCell::new()).collect(),
            overflow: LaneCache::new(),
            filled: std::cell::Cell::new(0),
        }
    }

    #[inline]
    fn get(&self, i: usize) -> Option<&V> {
        if let Some(page) = self.pages.get(i >> 9) {
            return page.get()?[i & 511].get().map(|b| &**b);
        }
        self.get_overflow(i)
    }

    #[cold]
    #[inline(never)]
    fn get_overflow(&self, i: usize) -> Option<&V> {
        self.overflow.get(&i)
    }

    #[cold]
    #[inline(never)]
    fn get_or_init(&self, i: usize, init: impl FnOnce() -> V) -> &V {
        if let Some(v) = self.get(i) {
            return v;
        }
        if let Some(page_cell) = self.pages.get(i >> 9) {
            // Compute before populating the slot so recursive lookups during `init` are safe.
            let val = Box::new(init());
            let page = page_cell.get_or_init(|| Box::new([const { std::cell::OnceCell::new() }; 512]));
            let slot = &page[i & 511];
            if slot.set(val).is_ok() {
                self.filled.set(self.filled.get() + 1);
            }
            return slot.get().unwrap();
        }
        let before = self.overflow.entries.len();
        let v = self.overflow.get_or_init(i, init);
        if self.overflow.entries.len() > before {
            self.filled.set(self.filled.get() + 1);
        }
        v
    }
}

/// The command's installation metadata. Lazy rows refer to mapped bytes.
/// Decoded cells for later reads live in the runtime's private side caches.
#[derive(Clone, Default)]
pub struct ConstantTables {
    imported: Arc<ImportedConstants>,
    /// Mapped artifact `Section::Constants` backing lazy constants, `wf`, `structural`, and theorem proofs.
    mapped: crate::shared::Shared<Vec<Arc<MappedModule>>>,
    /// The functions defined by well-founded recursion, outside the constant index.
    pub wf: crate::shared::Shared<rustc_hash::FxHashMap<Name, WfEqnInfo>>,
    pub structural: crate::shared::Shared<rustc_hash::FxHashMap<Name, StructuralEqnInfo>>,
    /// Lazy artifact-backed `wf` and `structural` entries, decoded on first lookup.
    pub wf_lazy: crate::shared::Shared<rustc_hash::FxHashMap<Name, LazyWf>>,
    pub structural_lazy: crate::shared::Shared<rustc_hash::FxHashMap<Name, LazyStructural>>,
    /// Every constant of a name that modules outside each other's import closures both define (Lean allows that),
    /// in the order they were added; the index has the one the current module sees.
    repeated: crate::shared::Shared<rustc_hash::FxHashMap<Name, Vec<u32>>>,
    /// Local installations kept by the kernel but absent from the declaring module's elaboration environment.
    kernel_only: crate::shared::Shared<rustc_hash::FxHashSet<usize>>,
    /// Local installations of asynchronous theorems whose signature was committed and whose `commitConst` was never
    /// reached: the elaborator has their signature, Lean's `find?` its fallback constant, the kernel nothing.
    commit_abandoned: crate::shared::Shared<rustc_hash::FxHashSet<usize>>,
}

pub struct Env {
    pub tables: ConstantTables,
    /// The immutable version selected on checkout. Returning the index first
    /// rolls back every private change to this position.
    reader_revision: usize,
    consts: LocalConstants,
    /// The constant of each name id, `u32::MAX` for names without one: the snapshot's, mapped, then those
    /// [`Env::push`] adds.
    index: MapVec<u32>,
    index_base: Arc<IndexBase>,
    /// Per-lane side caches enabled after `fork()` so lazy decodes never CoW inherited zygote slot arrays.
    lane_decoded: Option<LaneSlotCache<Const>>,
    lane_memos: LaneMemos,
    lane_wf: Option<LaneCache<Name, WfEqnInfo>>,
    lane_structural: Option<LaneCache<Name, StructuralEqnInfo>>,
    revisions: Journal<ConstantRevision>,
    revision: usize,
    /// The latest walk [`Env::enter`] took, which the next entry with the same revisions takes again.
    last_walk: Option<Walk>,
}

impl Env {
    /// The structure census's decoded constants: in the imported table (the zygote's, which a lane inherits), among
    /// the local constants, and in the lane's own cache; and the bytes of one.
    /// Drop per-module constant decode memos (e.g. after single-module parser startup).
    pub fn clear_decode_memos(&self) {
        self.lane_memos.borrow_mut().clear();
    }

    pub fn census_decoded(&self) -> ([usize; 3], usize) {
        let imported = self.tables.imported.decoded_count();
        let local = [&self.consts.inherited, &self.consts.own].into_iter().map(|slots| {
            slots.chunks.iter().flat_map(|c| c.get().into_iter().flat_map(|c| c.iter())).take(slots.len)
                .filter(|c| c.get().is_some()).count()
        }).sum();
        let lane = self.lane_decoded.as_ref().map_or(0, |l| l.filled.get());
        ([imported, local, lane], std::mem::size_of::<Const>())
    }

    pub fn new(consts: Vec<Const>) -> Env {
        let len = consts.iter().map(|c| c.name.0 as usize + 1).max().unwrap_or(0);
        let mut index = crate::name::MapVec::default();
        for _ in 0..len {
            index.push(u32::MAX);
        }
        let mut repeated: rustc_hash::FxHashMap<Name, Vec<u32>> = Default::default();
        for (i, c) in consts.iter().enumerate() {
            let old = index[c.name.0 as usize];
            if old != u32::MAX {
                repeated.entry(c.name).or_insert_with(|| vec![old]).push(i as u32);
            }
            index.set(c.name.0 as usize, i as u32);
        }
        let index_base = Arc::new(IndexBase::Constants(consts.len()));
        Self::from_parts(ConstantTables { repeated: repeated.into(), ..Default::default() },
            consts.into_iter().collect(), index, index_base, Journal::default(), 0)
    }

    fn from_parts(tables: ConstantTables, consts: LocalConstants, index: MapVec<u32>, index_base: Arc<IndexBase>,
        revisions: Journal<ConstantRevision>, revision: usize) -> Self {
        Self {
            tables, consts, index, index_base, revisions, revision, reader_revision: revision, last_walk: None,
            lane_decoded: None, lane_memos: Default::default(), lane_wf: None, lane_structural: None,
        }
    }

    /// Enable per-lane side caches for lazy decoding after `fork()` so lanes do not CoW inherited zygote slot arrays.
    pub fn layer_for_lane(&mut self) {
        // The child needs an empty memo table. Freeing the inherited buckets would write
        // allocator links into the parent's pages, copying them into every forked lane.
        // Leave those allocations shared until the child exits.
        std::mem::forget(std::mem::take(&mut self.lane_memos));
        self.private_decodes();
    }

    fn private_decodes(&mut self) {
        self.lane_decoded = Some(LaneSlotCache::with_len(self.len()));
        self.lane_wf = Some(LaneCache::new());
        self.lane_structural = Some(LaneCache::new());
    }

    pub(crate) fn add_mapped_module(&mut self, module: MappedModule) -> u32 {
        let idx = u32::try_from(self.tables.mapped.len()).expect("mapped module count fits in u32");
        self.tables.mapped.push(Arc::new(module));
        idx
    }

    pub(crate) fn mapped_count(&self) -> usize {
        self.tables.mapped.len()
    }

    pub(crate) fn decode_mapped_const(&self, mod_idx: u32, const_idx: u32, st: &Store) -> Const {
        self.tables.mapped[mod_idx as usize].decode_const(mod_idx, const_idx, st, &self.lane_memos)
    }

    pub(crate) fn push_lazy_wf(&mut self, name: Name, mapped_mod: u32, wf_idx: u32, module: u32) {
        self.tables.wf_lazy.insert(name, LazyWf { source: (mapped_mod, wf_idx, module), decoded: OnceLock::new() });
    }

    pub(crate) fn push_lazy_structural(&mut self, name: Name, mapped_mod: u32, struct_idx: u32, module: u32) {
        self.tables.structural_lazy.insert(name, LazyStructural { source: (mapped_mod, struct_idx, module), decoded: OnceLock::new() });
    }

    pub fn wf_get(&self, st: &Store, name: Name) -> Option<&WfEqnInfo> {
        if let Some(w) = self.tables.wf.get(&name) {
            return Some(w);
        }
        let lazy = self.tables.wf_lazy.get(&name)?;
        if let Some(w) = lazy.decoded.get() {
            return Some(w);
        }
        if let Some(lane) = &self.lane_wf {
            let (m, idx, module) = lazy.source;
            return Some(lane.get_or_init(name, || self.tables.mapped[m as usize].decode_wf(m, idx, module, st, &self.lane_memos)));
        }
        Some(lazy.decoded.get_or_init(|| {
            let (m, idx, module) = lazy.source;
            Box::new(self.tables.mapped[m as usize].decode_wf(m, idx, module, st, &self.lane_memos))
        }))
    }

    pub fn structural_get(&self, st: &Store, name: Name) -> Option<&StructuralEqnInfo> {
        if let Some(s) = self.tables.structural.get(&name) {
            return Some(s);
        }
        let lazy = self.tables.structural_lazy.get(&name)?;
        if let Some(s) = lazy.decoded.get() {
            return Some(s);
        }
        if let Some(lane) = &self.lane_structural {
            let (m, idx, module) = lazy.source;
            return Some(lane.get_or_init(name, || self.tables.mapped[m as usize].decode_structural(m, idx, module, st, &self.lane_memos)));
        }
        Some(lazy.decoded.get_or_init(|| {
            let (m, idx, module) = lazy.source;
            Box::new(self.tables.mapped[m as usize].decode_structural(m, idx, module, st, &self.lane_memos))
        }))
    }

    /// Register a lazy artifact-backed constant without decoding its terms.
    pub(crate) fn push_lazy(&mut self, name: Name, source: (u32, u32), lparams: u32) -> usize {
        let (i, n) = (self.len(), name.0 as usize);
        while self.index.len() <= n {
            self.index.push(u32::MAX);
        }
        assert!(self.index[n] == u32::MAX, "a second constant of one name");
        self.revise(name, i as u32);
        self.consts.push_lazy(name, source, lparams);
        i
    }

    /// Register a lazy artifact-backed constant whose name already exists outside the current import closure.
    pub(crate) fn push_repeated_lazy(&mut self, name: Name, source: (u32, u32), lparams: u32) -> usize {
        let i = self.len();
        let old = self.index_of(name).expect("a constant of the name") as u32;
        self.tables.repeated.entry(name).or_insert_with(|| vec![old]).push(i as u32);
        self.revise(name, i as u32);
        self.consts.push_lazy(name, source, lparams);
        i
    }

    /// Number of universe parameters of `n`, without decoding `n`'s constant or terms.
    #[inline]
    pub fn lparam_count(&self, n: Name) -> Option<usize> {
        let i = self.index_of(n)?;
        let count = self.tables.imported.len();
        Some(if i < count { self.tables.imported.lparam_count(i) } else { self.consts.lparam_count(i - count) })
    }

    /// Resolve a proof term, decoding a mapped artifact on first access.
    /// A declaration whose interrupted proof still needs the owner has
    /// only a signature. Mutable callers demand the body before this read.
    #[inline]
    pub fn thm_value(&self, st: &Store, value: &LazyExpr) -> Option<Expr> {
        match *value {
            LazyExpr::Ready(e) => Some(e),
            LazyExpr::Mapped { module, node } => Some(self.decode_lazy_expr(st, module, node)),
            LazyExpr::Pending(i) => self.proof_value(st, i, true),
        }
    }

    #[cold]
    fn proof_value(&self, st: &Store, i: usize, projection: bool) -> Option<Expr> {
        let Some(p) = self.consts.pending.get(&(i - self.imported_len())) else {
            return self.at_eager(i).ready_value();
        };
        if let Some(terms) = p.proof.result() {
            if projection && let Some(nested) = &terms.nested {
                self.read_realizations(st, i, &nested.realizations);
            }
            return Some(terms.value.read(st).exprs[0]);
        }
        if !st.names.is_reader() && p.proof.needs_owner() { return None; }
        // An abandoned branch keeps the signature for elaboration. The
        // kernel never sees the fallback, as for an inline proof failure.
        use crate::build::const_section::{InternSink, SharedStoreSink};
        use crate::expr::E;
        let mut sink = SharedStoreSink { st };
        let sorry = sink.intern_name_str(Name::ANON, "sorryAx");
        let bool_ = sink.intern_name_str(Name::ANON, "Bool");
        let tt = sink.intern_name_str(bool_, "true");
        let zero = sink.intern_level_list(&[LevelStore::ZERO]);
        let nil = sink.intern_level_list(&[]);
        let sorry = sink.intern_node(Node::of(E::Const(sorry, zero)));
        let tt = sink.intern_node(Node::of(E::Const(tt, nil)));
        let f = sink.intern_node(Node::of(E::App(sorry, p.signature.ty)));
        Some(sink.intern_node(Node::of(E::App(f, tt))))
    }

    /// An early kernel request reads the very same value the driver
    /// installs, while the signature remains visible on the main branch.
    pub(crate) fn completed_theorem(&self, st: &Store, i: usize) -> Option<Const> {
        let mut c = self.pending_theorem(i)?.clone();
        let Kind::Thm { value: proof, .. } = &mut c.kind else { unreachable!() };
        *proof = self.proof_value(st, i, false)?.into();
        Some(c)
    }

    /// Finalize the one slot allocated by the signature. Versions which
    /// already hold it keep their own relative view of the same proof.
    pub(crate) fn complete_proof(&mut self, st: &Store, i: usize) -> bool {
        let local = i - self.imported_len();
        let c = self.completed_theorem(st, i).expect("only completed proofs enter the kernel queue");
        let pending = self.consts.pending.remove(&local).expect("pending theorem");
        self.consts.views.remove(&local);
        self.consts.own_slot(local).set(Box::new(c)).expect("one completion per signature");
        let committed = !pending.proof.abandoned();
        if !committed { self.mark_commit_abandoned(i); }
        committed
    }

    pub(crate) fn lazy_constants(&self, st: &Store, module: u32, root: u32) -> Vec<Name> {
        let m = &self.tables.mapped[module as usize];
        let section = m.section_with(root, st);
        m.with_memo(module, &self.lane_memos, |memo| {
            section.used_constants(root, &mut crate::build::const_section::SharedStoreSink { st }, memo)
        })
    }

    /// Decode an expression node from a mapped module artifact into the persistent segment of `st`.
    #[cold]
    #[inline(never)]
    pub(crate) fn decode_lazy_expr(&self, st: &Store, mod_idx: u32, node_idx: u32) -> Expr {
        self.tables.mapped[mod_idx as usize].decode_expr(mod_idx, node_idx, st, &self.lane_memos)
    }

    /// The value of `c`, decoding a lazy theorem proof on demand if needed.
    #[inline]
    pub fn value(&self, st: &Store, c: &Const) -> Option<Expr> {
        match &c.kind {
            Kind::Def { value, .. } | Kind::Opaque { value, .. } => Some(*value),
            Kind::Thm { value, .. } => self.thm_value(st, value),
            _ => None,
        }
    }

    pub(crate) fn mark_kernel_only(&mut self, i: usize) {
        self.tables.kernel_only.insert(i);
    }

    pub(crate) fn is_kernel_only(&self, i: usize) -> bool {
        self.has_kernel_only() && self.tables.kernel_only.contains(&i)
    }

    pub(crate) fn has_kernel_only(&self) -> bool {
        !self.tables.kernel_only.is_empty()
    }
    pub(crate) fn mark_commit_abandoned(&mut self, i: usize) {
        self.tables.commit_abandoned.insert(i);
    }

    pub(crate) fn is_commit_abandoned(&self, i: usize) -> bool {
        (!self.tables.commit_abandoned.is_empty() && self.tables.commit_abandoned.contains(&i))
            || self.pending_signature(i).is_some_and(|p| p.proof.abandoned())
    }

    fn pending_signature(&self, i: usize) -> Option<&PendingTheorem> {
        if self.consts.pending.is_empty() { return None; }
        self.consts.pending.get(&i.checked_sub(self.imported_len())?).map(AsRef::as_ref)
    }

    pub(crate) fn has_pending_theorems(&self) -> bool { !self.consts.pending.is_empty() }
    pub(crate) fn pending_theorem(&self, i: usize) -> Option<&Const> {
        self.pending_signature(i).map(|p| &p.signature)
    }

    #[inline(always)]
    pub(crate) fn kernel_only_len(&self) -> usize {
        self.tables.kernel_only.len()
    }

    /// A declaration read on another branch can mention realizations
    /// outside its prefix. Keep their lookup view with that installation
    /// until the module owner commits them in source order.
    fn read_realizations(&self, st: &Store, i: usize, packet: &crate::branch_terms::BranchRealizations) {
        use crate::build::const_section::{ConstSection, DecodeMemo, SharedStoreSink};
        if packet.constants.is_empty() { return; }
        self.consts.views[&(i - self.imported_len())].realizations.get_or_init(|| {
            let sec = ConstSection::parse(&packet.constants).expect("a proof's declaration section");
            let mut memo = DecodeMemo::default();
            let mut sink = SharedStoreSink { st };
            packet.exports.iter().enumerate().map(|(i, &exported)| NestedConstant {
                constant: sec.decode_const(i, None, &mut sink, &mut memo), exported, axiom: OnceLock::new(),
            }).collect()
        });
    }

    pub(crate) fn proof_realization(
        &self, name: Name, public: bool, installation: impl Fn(Name) -> Option<u32>,
    ) -> Option<(Name, usize, &Const)> {
        self.consts.pending.iter().filter_map(|(&local, p)| {
            let realized = self.consts.views[&local].realizations.get()?;
            if installation(p.signature.name) != Some((local + self.imported_len()) as u32) { return None; }
            let c = realized.iter().find(|c| c.constant.name == name)?.get(public)?;
            Some((p.signature.name, local + self.imported_len(), c))
        }).min_by_key(|&(_, i, _)| i)
    }

    pub(crate) fn proof_declarations(&self, i: usize) -> Option<Arc<crate::branch_terms::BranchDeclarations>> {
        let p = self.pending_signature(i)?;
        p.proof.result()?.nested.clone()
    }

    /// Lean's AsyncConsts.findRec? follows only branches whose user
    /// prefix can contain the requested name, including private helpers
    /// of public theorems. A lookup never forces an unrelated proof.
    pub(crate) fn proof_parent(
        &self, st: &Store, name: Name, installation: impl Fn(Name) -> Option<u32>,
    ) -> Option<(Name, usize)> {
        if self.consts.pending.is_empty() || name == Name::ANON { return None; }
        let names = &st.names;
        // privateToUserName drops only the private module prefix.
        // Macro scopes remain part of the name in the normalized trie.
        let user = |n| {
            let mut parts = names.parts(n);
            if names.is_private(n)
                && let Some(i) = parts.iter().position(|p| matches!(p, crate::name::Part::Num(_)))
                && parts[i] == crate::name::Part::Num(0)
            {
                parts.drain(..=i);
            }
            parts
        };
        let private = names.is_private(name);
        let mut query = None;
        let (parent, i, _, exact) = self.consts.pending.iter().filter_map(|(&local, p)| {
            let parent = p.signature.name;
            let i = local + self.imported_len();
            if installation(parent) != Some(i as u32) { return None; }
            if !private && !names.is_private(parent) {
                return names.is_prefix_of(parent, name).then(|| (parent, i, names.num_parts(parent), parent == name));
            }
            let prefix = user(parent);
            let query = query.get_or_insert_with(|| user(name));
            query.starts_with(&prefix).then_some((parent, i, prefix.len(), prefix.len() == query.len()))
        }).max_by_key(|&(_, _, len, _)| len)?;
        // A privacy-only difference blocks recursion, including into a
        // shorter prefix that would otherwise also be a candidate.
        (!exact).then_some((parent, i))
    }

    pub(crate) fn nested_constant(&self, st: &Store, index: usize, n: Name, public: bool) -> Option<&Const> {
        let local = index - self.imported_len();
        let pending = self.consts.pending.get(&local)?;
        let packet = pending.proof.result()?.nested.as_ref()?;
        let declarations = self.consts.views[&local].nested.get_or_init(|| {
            let roots = packet.terms.read(st);
            packet.entries.iter().map(|d| NestedConstant {
                constant: d.constant(&roots), exported: d.exported, axiom: OnceLock::new(),
            }).collect()
        });
        declarations.iter().find(|c| c.constant.name == n)?.get(public)
    }

    /// Add a constant, after the environment's; its terms must outlive the declaration (persisted). Its
    /// position among the constants is returned.
    pub fn push(&mut self, c: Const) -> usize { self.push_with_proof(c, None) }

    pub(crate) fn push_with_proof(&mut self, c: Const, proof: Option<Proof>) -> usize {
        let (i, n) = (self.len(), c.name.0 as usize);
        while self.index.len() <= n {
            self.index.push(u32::MAX);
        }
        assert!(self.index[n] == u32::MAX, "a second constant of one name");
        self.revise(c.name, i as u32);
        self.consts.push(c, proof);
        i
    }
    /// Add a constant whose name a constant the current module does not see already has: both are kept, and the
    /// index has the new one ([`Env::point`] selects another).
    pub fn push_repeated(&mut self, c: Const) -> usize { self.push_repeated_with_proof(c, None) }

    pub(crate) fn push_repeated_with_proof(&mut self, c: Const, proof: Option<Proof>) -> usize {
        let i = self.len();
        let old = self.index_of(c.name).expect("a constant of the name") as u32;
        self.tables.repeated.entry(c.name).or_insert_with(|| vec![old]).push(i as u32);
        self.revise(c.name, i as u32);
        self.consts.push(c, proof);
        i
    }
    /// How many constants the snapshot has (the dependencies', the kernel's base).
    pub fn imported_len(&self) -> usize {
        self.tables.imported.len()
    }
    /// Whether more than one constant has name `n`.
    pub fn is_repeated(&self, n: Name) -> bool {
        self.tables.repeated.contains_key(&n)
    }
    /// The positions of the constants named `n` when more than one constant has it.
    pub fn copies(&self, n: Name) -> Option<&[u32]> {
        self.tables.repeated.get(&n).map(Vec::as_slice)
    }
    /// The names more than one constant has, with those constants' positions.
    pub fn repeated(&self) -> impl Iterator<Item = (Name, &[u32])> {
        self.tables.repeated.iter().map(|(&n, is)| (n, is.as_slice()))
    }
    /// The constants of name `n` that `keep` keeps stay the ones the name has besides the indexed one (`repeated`).
    pub fn unlist(&mut self, n: Name, keep: impl Fn(usize) -> bool) {
        if let Some(is) = self.tables.repeated.get_mut(&n) {
            is.retain(|&i| keep(i as usize));
            if is.len() < 2 { self.tables.repeated.remove(&n); }
        }
    }
    /// Make the `i`-th constant the one of its name.
    pub fn point(&mut self, i: usize) {
        let n = self.name_at(i);
        if self.index_of(n) != Some(i) {
            self.revise(n, i as u32);
        }
    }
    pub fn len(&self) -> usize {
        self.tables.imported.len() + self.consts.len()
    }
    #[inline]
    pub fn at(&self, st: &Store, i: usize) -> &Const {
        let count = self.tables.imported.len();
        if i < count {
            if let Some(c) = self.tables.imported.get_if_decoded(i) { return c; }
            if let Some(lane) = &self.lane_decoded && let Some(c) = lane.get(i) { return c; }
            self.decode_imported_at(st, i)
        } else {
            let local = i - count;
            if let Some(c) = self.consts.get_if_decoded(local) { return c; }
            if let Some(lane) = &self.lane_decoded && let Some(c) = lane.get(i) { return c; }
            self.decode_local_at(st, i, local)
        }
    }
    #[cold]
    #[inline(never)]
    fn decode_imported_at(&self, st: &Store, i: usize) -> &Const {
        let decode = || self.tables.imported.decode_value(i, &self.tables.mapped, st, &self.lane_memos);
        match &self.lane_decoded {
            Some(lane) => lane.get_or_init(i, decode),
            None => self.tables.imported.decoded_slot(i).get_or_init(|| Box::new(decode())),
        }
    }
    #[cold]
    #[inline(never)]
    fn decode_local_at(&self, st: &Store, i: usize, local: usize) -> &Const {
        let decode = || self.consts.decode_value(local, &self.tables.mapped, st, &self.lane_memos);
        match &self.lane_decoded {
            Some(lane) => lane.get_or_init(i, decode),
            None => self.consts.own_slot(local).get_or_init(|| Box::new(decode())),
        }
    }
    /// Read an already-materialized constant (snapshot or current-module declaration) without a `Store`.
    #[inline]
    pub(crate) fn at_eager(&self, i: usize) -> &Const {
        let count = self.tables.imported.len();
        if i < count {
            if let Some(c) = self.tables.imported.get_if_decoded(i) { return c; }
            if let Some(lane) = &self.lane_decoded && let Some(c) = lane.get(i) { return c; }
            self.tables.imported.get(i)
        } else {
            if let Some(c) = self.consts.get_if_decoded(i - count) { return c; }
            if let Some(lane) = &self.lane_decoded && let Some(c) = lane.get(i) { return c; }
            panic!("eager access to undecoded local constant {i}")
        }
    }
    #[inline]
    pub(crate) fn get_eager(&self, n: Name) -> Option<&Const> {
        let i = self.index_of(n)?;
        Some(self.at_eager(i))
    }
    #[inline]
    pub(crate) fn get_indexed_eager(&self, n: Name) -> Option<(usize, &Const)> {
        let i = self.index_of(n)?;
        Some((i, self.at_eager(i)))
    }
    pub fn name_at(&self, i: usize) -> Name {
        let count = self.tables.imported.len();
        if i < count { self.tables.imported.name_at(i) } else { self.consts.name_at(i - count) }
    }
    pub(crate) fn publish(&mut self) -> PublishedConstants {
        // Once the store branches, every subsequent lazy decode must use its
        // own runtime's IDs. Cells already filled are safe to inherit.
        if self.lane_decoded.is_none() { self.private_decodes(); }
        let revisions = self.revisions.publish();
        PublishedConstants { tables: self.tables.clone(), local: self.consts.publish(),
            base: self.index_base.clone(), revisions, revision: self.revision }
    }

    /// Discard the private suffix before parking the cursor for the next command.
    pub(crate) fn into_reader(mut self) -> ConstantReader {
        self.select(self.reader_revision);
        ConstantReader {
            base: self.index_base, index: self.index, revision: self.reader_revision,
            revisions: self.revisions.prefix.expect("reader journal"),
        }
    }

    /// The constants from the `i`-th on, in the order they were added.
    pub fn since<'a>(&'a self, st: &'a Store, i: usize) -> impl ExactSizeIterator<Item = &'a Const> {
        assert!(i <= self.len());
        (i..self.len()).map(move |j| self.at(st, j))
    }
    /// The names of constants from the `i`-th on, without decoding lazy constants.
    pub fn names_since(&self, i: usize) -> impl ExactSizeIterator<Item = Name> + '_ {
        assert!(i <= self.len());
        (i..self.len()).map(move |j| self.name_at(j))
    }
    /// Drop the constant named `n` from the index: `get` no longer finds it, and a constant of its name may be added.
    pub fn forget(&mut self, n: Name) {
        self.revise(n, u32::MAX);
    }
    fn revise(&mut self, n: Name, value: u32) {
        let old = self.index.as_slice().get(n.0 as usize).copied().unwrap_or(u32::MAX);
        let parent = u32::try_from(self.revision).expect("constant revision count fits in u32");
        let depth = u32::try_from(constant_depth(&self.revisions, self.revision) + 1)
            .expect("constant revision depth fits in u32");
        self.revisions.push(ConstantRevision { parent, depth, name: n, old, value });
        self.revision = self.revisions.len();
        ConstantReader::write(&mut self.index, n, value);
    }
    /// The constant index's persistent branch. Constants themselves remain immutable in the store.
    pub(crate) fn revision(&self) -> usize { self.revision }
    /// Names whose selected installation may have left since `previous`. Appending a new name keeps
    /// every earlier installation selected.
    pub(crate) fn unselected_since(&self, mut previous: usize) -> Vec<Name> {
        let mut current = self.revision;
        let revisions = &self.revisions;
        let mut names = Vec::new();
        while previous != current {
            if constant_depth(revisions, previous) >= constant_depth(revisions, current) {
                let ConstantRevision { parent, name, value, .. } = revisions[previous - 1];
                if value != u32::MAX {
                    names.push(name);
                }
                previous = parent as usize;
            } else {
                let ConstantRevision { parent, name, old, .. } = revisions[current - 1];
                if old != u32::MAX {
                    names.push(name);
                }
                current = parent as usize;
            }
        }
        names
    }

    /// Select an earlier branch, retaining both branches for declaration-time realization environments.
    pub(crate) fn select(&mut self, mut target: usize) {
        let mut forward = Vec::new();
        let revisions = &self.revisions;
        while self.revision != target {
            if constant_depth(revisions, self.revision) >= constant_depth(revisions, target) {
                let ConstantRevision { parent, name, old, .. } = revisions[self.revision - 1];
                ConstantReader::write(&mut self.index, name, old);
                self.revision = parent as usize;
            } else {
                forward.push(target);
                target = revisions[target - 1].parent as usize;
            }
        }
        for v in forward.into_iter().rev() {
            let ConstantRevision { name, value, .. } = revisions[v - 1];
            ConstantReader::write(&mut self.index, name, value);
            self.revision = v;
        }
    }
    /// Select revision `target` for a computation that [`Env::leave`]s it again, sharing the walk with the latest
    /// entry between the same revisions.
    pub(crate) fn enter(&mut self, target: usize) -> Walk {
        let walk = match &self.last_walk {
            Some(w) if w.from == self.revision && w.to == target => w.clone(),
            _ => {
                let w = self.walk(target);
                self.last_walk = Some(w.clone());
                w
            }
        };
        for &(n, value, _) in walk.steps.iter() {
            ConstantReader::write(&mut self.index, n, value);
        }
        self.revision = target;
        walk
    }
    /// Return from the revision `walk` entered, and the revisions made on top of it, to the one it was entered from.
    pub(crate) fn leave(&mut self, walk: &Walk) {
        self.select(walk.to);
        for &(n, _, old) in walk.steps.iter().rev() {
            ConstantReader::write(&mut self.index, n, old);
        }
        self.revision = walk.from;
    }
    /// The writes `select(target)` makes from the current revision.
    fn walk(&self, target: usize) -> Walk {
        constant_walk(&self.revisions, self.revision, target)
    }
    #[inline]
    pub fn get(&self, st: &Store, n: Name) -> Option<&Const> {
        self.get_indexed(st, n).map(|(_, c)| c)
    }
    /// Entries decoded or added privately by a reader use that read's term IDs.
    pub(crate) fn stable_slot(&self, i: usize) -> bool {
        self.revisions.prefix.is_none() ||
            (i < self.tables.imported.len() + self.consts.inherited.len &&
                self.pending_signature(i).is_none() &&
                !self.lane_decoded.as_ref().is_some_and(|lane| lane.get(i).is_some()))
    }

    /// The mapped `(module, row)` of constant `i`'s artifact record while it is not decoded, where reading it decodes
    /// nothing this environment keeps; `None` once it is decoded, and for a constant without an artifact record.
    pub(crate) fn unmaterialized_source(&self, i: usize) -> Option<(u32, u32)> {
        if let Some(lane) = &self.lane_decoded && lane.get(i).is_some() { return None; }
        let count = self.tables.imported.len();
        if i < count {
            if self.tables.imported.get_if_decoded(i).is_some() { return None; }
            let meta = self.tables.imported.lazy.as_ref()?.get(i);
            Some((meta.mod_idx, meta.const_idx))
        } else {
            let local = i - count;
            if self.consts.get_if_decoded(local).is_some() { return None; }
            let (mod_idx, const_idx) = self.consts.meta_at(local).source();
            (mod_idx != u32::MAX).then_some((mod_idx, const_idx))
        }
    }
    /// The mapped module `m`'s constants section.
    pub(crate) fn mapped_module(&self, m: u32) -> &MappedModule {
        &self.tables.mapped[m as usize]
    }
    /// Only decodes of inherited modules can benefit later forks. An arena hit
    /// already uses the zygote's mapping and needs no report.
    pub(crate) fn lane_constant_misses(&self, inherited: usize) -> Vec<(u32, crate::artifact::Hash)> {
        self.lane_memos.borrow().keys().filter_map(|&index| {
            if index as usize >= inherited { return None; }
            let module = self.mapped_module(index);
            matches!(module.mapped.get()?.slice, MappedSlice::Mmap { .. }).then_some((index, module.artifact))
        }).collect()
    }

    /// The number of mapped modules.
    pub(crate) fn mapped_len(&self) -> usize {
        self.tables.mapped.len()
    }
    /// Release clean file-backed `Section::Constants` pages across all mapped modules from this process's page tables.
    pub(crate) fn release_mapped_pages(&self) {
        let swept_arena = if let Some(range) = zygote_const_used_range() {
            range.release_pages();
            true
        } else {
            false
        };
        for m in &self.tables.mapped {
            m.release_pages_filtered(swept_arena);
        }
    }
    /// The constant at mapped `(module, row)` without its type or value, with its value's node, decoded for one read and
    /// kept nowhere ([`crate::build::const_section::ConstSection::decode_const_shell`]).
    pub(crate) fn decode_shell(&self, st: &Store, (m, row): (u32, u32)) -> (Const, Option<u32>) {
        self.tables.mapped[m as usize].decode_const_shell(m, row, false, st, &self.lane_memos)
    }
    /// [`Env::decode_shell`] returning both the undecoded type's artifact node and the optional value node.
    pub(crate) fn decode_lazy_shell(&self, st: &Store, (m, row): (u32, u32)) -> (Const, u32, Option<u32>) {
        self.tables.mapped[m as usize].decode_lazy_shell(m, row, st, &self.lane_memos)
    }
    /// [`Env::decode_shell`] with the type decoded (into `st`'s persistent segment): only the value left to its node.
    #[allow(dead_code)]
    pub(crate) fn decode_typed_shell(&self, st: &Store, (m, row): (u32, u32)) -> (Const, Option<u32>) {
        self.tables.mapped[m as usize].decode_const_shell(m, row, true, st, &self.lane_memos)
    }
    /// Constant `i`'s kind ([`Kind::tag`]): its decoded form's, else its artifact record's, which it does not decode.
    pub(crate) fn kind_tag(&self, st: &Store, i: usize) -> u8 {
        match self.unmaterialized_source(i) {
            Some((m, row)) => self.tables.mapped[m as usize].kind_tag(row),
            None => self.at(st, i).kind.tag(),
        }
    }
    /// The constant named `n` with its position among the environment's constants.
    #[inline]
    pub fn get_indexed(&self, st: &Store, n: Name) -> Option<(usize, &Const)> {
        let i = self.index_of(n)?;
        Some((i, self.at(st, i)))
    }
    #[inline]
    pub fn index_of(&self, n: Name) -> Option<usize> {
        let i = *self.index.as_slice().get(n.0 as usize)?;
        (i != u32::MAX).then_some(i as usize)
    }
    #[inline]
    pub fn contains(&self, n: Name) -> bool {
        self.index_of(n).is_some()
    }
}

fn constant_depth(revisions: &(impl std::ops::Index<usize, Output = ConstantRevision> + ?Sized), revision: usize) -> usize {
    if revision == 0 { 0 } else { revisions[revision - 1].depth as usize }
}

fn constant_walk(revisions: &(impl std::ops::Index<usize, Output = ConstantRevision> + ?Sized), from: usize, to: usize) -> Walk {
    let (mut at, mut target) = (from, to);
    let (mut back, mut forward) = (Vec::new(), Vec::new());
    while at != target {
        if constant_depth(revisions, at) >= constant_depth(revisions, target) {
            let ConstantRevision { parent, name, old, value, .. } = revisions[at - 1];
            back.push((name, old, value));
            at = parent as usize;
        } else {
            let ConstantRevision { parent, name, old, value, .. } = revisions[target - 1];
            forward.push((name, value, old));
            target = parent as usize;
        }
    }
    back.extend(forward.into_iter().rev());
    Walk { from, to, steps: back.into() }
}

// Snapshot format: little-endian u32 streams.

/// The metadata maps `env.bin` ends with.
fn read_kvs(r: &mut R<'_>) -> Vec<Box<[(Name, KVal)]>> {
    (0..r.u32())
        .map(|_| {
            (0..r.u32())
                .map(|_| {
                    let k = Name(r.u32());
                    let v = match r.u32() {
                        0 => KVal::Str(std::str::from_utf8(r.bytes()).expect("UTF-8").into()),
                        1 => KVal::Bool(r.u32() != 0),
                        2 => KVal::Name(Name(r.u32())),
                        3 => KVal::Nat(BigUint::from_bytes_le(r.bytes())),
                        4 => KVal::Int(num_bigint::BigInt::from_signed_bytes_le(r.bytes())),
                        5 => KVal::Syntax(bincode::deserialize(r.bytes()).expect("snapshot syntax")),
                        _ => panic!("unknown metadata value"),
                    };
                    (k, v)
                })
                .collect()
        })
        .collect()
}

struct W(Vec<u8>);
impl W {
    fn u32(&mut self, x: u32) {
        self.0.extend_from_slice(&x.to_le_bytes());
    }
    fn bytes(&mut self, b: &[u8]) {
        self.u32(b.len() as u32);
        self.0.extend_from_slice(b);
    }
    fn names(&mut self, ns: &[Name]) {
        self.u32(ns.len() as u32);
        for n in ns {
            self.u32(n.0);
        }
    }
    /// A block's names, none for a constant alone.
    fn block(&mut self, b: &Block) {
        match b {
            Block::Alone => self.u32(0),
            Block::Mutual(all) => self.names(all),
        }
    }
}

struct R<'a>(&'a [u8], usize);
impl R<'_> {
    fn u32(&mut self) -> u32 {
        let x = u32::from_le_bytes(self.0[self.1..self.1 + 4].try_into().unwrap());
        self.1 += 4;
        x
    }
    fn bytes(&mut self) -> &[u8] {
        let n = self.u32() as usize;
        let b = &self.0[self.1..self.1 + n];
        self.1 += n;
        b
    }
    fn names(&mut self) -> Vec<Name> {
        let n = self.u32();
        (0..n).map(|_| Name(self.u32())).collect()
    }
    fn done(&self) -> bool {
        self.1 >= self.0.len()
    }
}

/// The snapshot's structural pre-definitions and fixed-parameter correspondence.
fn write_structural(dir: &Path, infos: &rustc_hash::FxHashMap<Name, StructuralEqnInfo>) -> std::io::Result<()> {
    let mut w = W(Vec::new());
    let mut entries: Vec<_> = infos.iter().collect();
    entries.sort_by_key(|(n, _)| n.0);
    w.u32(entries.len() as u32);
    for (n, x) in entries {
        w.u32(n.0);
        w.u32(x.module);
        w.names(&x.lparams);
        w.u32(x.ty.0);
        w.u32(x.value.0);
        w.names(&x.decl_names);
        w.u32(x.rec_arg_pos);
        w.u32(x.num_fixed);
        w.u32(x.perms.len() as u32);
        for perm in &x.perms {
            w.u32(perm.len() as u32);
            for k in perm { w.u32(k.map_or(0, |k| k + 1)); }
        }
        w.u32(x.rev_deps.len() as u32);
        for deps in &x.rev_deps {
            w.u32(deps.len() as u32);
            for dep in deps {
                w.u32(dep.len() as u32);
                for &k in dep { w.u32(k); }
            }
        }
    }
    replace(&dir.join("structural.bin"), &w.0)
}

pub fn read_structural(dir: &Path) -> Option<rustc_hash::FxHashMap<Name, StructuralEqnInfo>> {
    let data = std::fs::read(dir.join("structural.bin")).ok()?;
    let mut r = R(&data, 0);
    let mut infos = rustc_hash::FxHashMap::default();
    for _ in 0..r.u32() {
        let n = Name(r.u32());
        let module = r.u32();
        let lparams = r.names();
        let (ty, value) = (Expr(r.u32()), Expr(r.u32()));
        let decl_names = r.names();
        let (rec_arg_pos, num_fixed) = (r.u32(), r.u32());
        let perms = (0..r.u32()).map(|_| (0..r.u32()).map(|_| r.u32().checked_sub(1)).collect()).collect();
        let rev_deps = (0..r.u32()).map(|_| (0..r.u32()).map(|_| (0..r.u32()).map(|_| r.u32()).collect()).collect()).collect();
        infos.insert(n, StructuralEqnInfo { lparams, ty, value, decl_names, rec_arg_pos, num_fixed, perms, rev_deps, module });
    }
    Some(infos)
}

/// `wf.bin`: the snapshot's [`WfEqnInfo`]s, each its function's name and module, then its fields.
fn write_wf(dir: &Path, wf: &rustc_hash::FxHashMap<Name, WfEqnInfo>) -> std::io::Result<()> {
    let mut w = W(Vec::new());
    let mut es: Vec<(&Name, &WfEqnInfo)> = wf.iter().collect();
    es.sort_by_key(|(n, _)| n.0);
    w.u32(es.len() as u32);
    for (n, x) in es {
        w.u32(n.0);
        w.u32(x.module);
        w.names(&x.lparams);
        w.u32(x.ty.0);
        w.u32(x.value.0);
        w.names(&x.decl_names);
        w.u32(x.non_rec.0);
        w.u32(x.num_fixed);
        w.u32(x.perms.len() as u32);
        for p in &x.perms {
            w.u32(p.len() as u32);
            for k in p {
                w.u32(k.map_or(0, |k| k + 1));
            }
        }
        w.u32(x.rev_deps.len() as u32);
        for ds in &x.rev_deps {
            w.u32(ds.len() as u32);
            for d in ds {
                w.u32(d.len() as u32);
                for &k in d {
                    w.u32(k);
                }
            }
        }
    }
    replace(&dir.join("wf.bin"), &w.0)
}

/// The snapshot's [`WfEqnInfo`]s (`wf.bin`), none if it has no such file.
pub fn read_wf(dir: &Path) -> Option<rustc_hash::FxHashMap<Name, WfEqnInfo>> {
    let data = std::fs::read(dir.join("wf.bin")).ok()?;
    let mut r = R(&data, 0);
    let mut out = rustc_hash::FxHashMap::default();
    for _ in 0..r.u32() {
        let n = Name(r.u32());
        let module = r.u32();
        let lparams = r.names();
        let (ty, value) = (Expr(r.u32()), Expr(r.u32()));
        let decl_names = r.names();
        let (non_rec, num_fixed) = (Name(r.u32()), r.u32());
        let perms = (0..r.u32()).map(|_| (0..r.u32()).map(|_| r.u32().checked_sub(1)).collect()).collect();
        let rev_deps = (0..r.u32()).map(|_| (0..r.u32()).map(|_| (0..r.u32()).map(|_| r.u32()).collect()).collect()).collect();
        out.insert(n, WfEqnInfo { lparams, ty, value, decl_names, non_rec, num_fixed, perms, rev_deps, module });
    }
    Some(out)
}

/// Write the snapshot to `dir`, whose terms mention the first `env_names` names; its stamp, which data built
/// against its name table records (see `load`).
/// A module of the environment as `build-env` ingested it: the hash of its export, and the numbers of names, symbols,
/// levels, level lists, terms, big numbers, strings and constants after it.
#[repr(C)]
#[derive(Clone, Copy, bytemuck::Pod, bytemuck::Zeroable)]
pub struct ModuleRec {
    pub hash: u64,
    pub bounds: [u32; 8],
}

/// The constants of the snapshot in `dir` that several modules have (`dups.bin`), as (module, constant) for each
/// module after the first.
pub fn read_dups(dir: &Path) -> Vec<[u32; 2]> {
    match std::fs::read(dir.join("dups.bin")) {
        Ok(b) => b.chunks_exact(8).map(bytemuck::pod_read_unaligned).collect(),
        Err(_) => Vec::new(),
    }
}

/// The modules the snapshot in `dir` was built from (`modules.bin`), none if it records none.
pub fn read_modules(dir: &Path) -> Vec<ModuleRec> {
    match std::fs::read(dir.join("modules.bin")) {
        Ok(b) => b.chunks_exact(size_of::<ModuleRec>()).map(bytemuck::pod_read_unaligned).collect(),
        Err(_) => Vec::new(),
    }
}

/// The snapshot state after the modules whose last record has `bounds`: the snapshot in `dir` up to them, with hash
/// tables of their own, and their constants.
pub fn load_prefix(dir: &Path, bounds: &[u32; 8]) -> (Store, Vec<Const>) {
    let [names, syms, levels, lists, nodes, nbig, nstr, nconsts] = bounds.map(|x| x as usize);
    let data = std::fs::read(dir.join("env.bin")).expect("env.bin");
    let mut r = R(&data, 0);
    r.u32();
    let mut lv = LevelStore::new();
    for i in 0..r.u32() as usize {
        let (t, a, b) = (r.u32(), r.u32(), r.u32());
        if i + 1 < levels {
            lv.mk(match t {
                0 => LNode::Succ(Level(a)),
                1 => LNode::Max(Level(a), Level(b)),
                2 => LNode::IMax(Level(a), Level(b)),
                _ => LNode::Param(Name(a)),
            });
        }
    }
    for i in 0..r.u32() as usize {
        let ls: Vec<Level> = (0..r.u32()).map(|_| Level(r.u32())).collect();
        if i + 1 < lists {
            lv.list(&ls);
        }
    }
    let mut bignats: Vec<BigUint> = (0..r.u32()).map(|_| BigUint::from_bytes_le(r.bytes())).collect();
    let mut lit_strs: Vec<Box<str>> = (0..r.u32()).map(|_| std::str::from_utf8(r.bytes()).unwrap().into()).collect();
    let kvs = read_kvs(&mut r);
    bignats.truncate(nbig);
    lit_strs.truncate(nstr);
    assert!(lv.len() == levels && lv.list_len() == lists && bignats.len() == nbig && lit_strs.len() == nstr, "a prefix beyond the snapshot");
    let mut ex = load_exprs(dir, Some(nodes), bignats, lit_strs, kvs);
    ex.base_limits = [names as u32, levels as u32, lists as u32, nbig as u32, nstr as u32];
    let mut r = R(const_records(dir), 0);
    let consts = (0..nconsts).map(|_| read_const::<true>(&mut r)).collect();
    (Store::from_parts(Names::map_prefix(dir, names, syms), lv, ex), consts)
}

/// The term table of the snapshot in `dir` as it was after its first `nodes` terms: its table, from which the later
/// terms are removed, last first. The table keeps its size.
pub fn prefix_table(dir: &Path, nodes: usize) -> Vec<u32> {
    let path = dir.join("table.bin");
    let mut f = std::fs::File::open(&path).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
    let mut t = vec![0u32; f.metadata().expect("table.bin").len() as usize / 4];
    std::io::Read::read_exact(&mut f, bytemuck::cast_slice_mut(&mut t)).expect("table.bin");
    let info: &[Info] = bytemuck::cast_slice(map(&dir.join("info.bin")));
    for id in (nodes..info.len()).rev() {
        expr::table_remove_last(&mut t, id as u32, info[id].hash);
    }
    t
}

/// Sparse exports assembled from individual modules may have no common writer identity.
pub(crate) fn export_format(dir: &Path) -> std::io::Result<Option<Vec<u8>>> {
    match std::fs::read(dir.join("export-format")) {
        Ok(bytes) => Ok(Some(bytes)),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(None),
        Err(e) => Err(e),
    }
}

/// Write the snapshot of `st` and `env`, built from the module exports in `export` that `modules` records, to `dir`,
/// with the export's module list and imports. Its `modules.bin` is removed first and written last, so that only a
/// complete snapshot records its modules.
pub fn save(dir: &Path, st: &Store, env: &Env, env_names: u32, export: &Path, modules: &[ModuleRec], table: &[u32], dups: &[[u32; 2]]) -> std::io::Result<u64> {
    std::fs::create_dir_all(dir)?;
    for file in ["modules.bin", "export-format"] {
        match std::fs::remove_file(dir.join(file)) {
            Err(e) if e.kind() != std::io::ErrorKind::NotFound => return Err(e),
            _ => {}
        }
    }
    let stamp = save_names(dir, &st.names)?;
    let mut w = W(Vec::new());
    w.u32(env_names);
    // Levels and level lists.
    w.u32(st.lv.len() as u32 - 1);
    for i in 1..st.lv.len() {
        match st.lv.get(Level(i as u32)) {
            LNode::Zero => unreachable!(),
            LNode::Succ(a) => {
                w.u32(0);
                w.u32(a.0);
                w.u32(0);
            }
            LNode::Max(a, b) => {
                w.u32(1);
                w.u32(a.0);
                w.u32(b.0);
            }
            LNode::IMax(a, b) => {
                w.u32(2);
                w.u32(a.0);
                w.u32(b.0);
            }
            LNode::Param(n) => {
                w.u32(3);
                w.u32(n.0);
                w.u32(0);
            }
            LNode::MVar(_) => unreachable!(),
        }
    }
    w.u32(st.lv.list_len() as u32 - 1);
    for i in 1..st.lv.list_len() {
        let ls = st.lv.list_get(Levels(i as u32));
        w.u32(ls.len() as u32);
        for l in ls {
            w.u32(l.0);
        }
    }
    // Literals.
    w.u32(st.ex.bignats.len() as u32);
    for n in &st.ex.bignats {
        w.bytes(&n.to_bytes_le());
    }
    w.u32(st.ex.strs.len() as u32);
    for s in &st.ex.strs {
        w.bytes(s.as_bytes());
    }
    // Metadata maps.
    w.u32(st.ex.kvs.len() as u32);
    for kv in &st.ex.kvs {
        w.u32(kv.len() as u32);
        for (k, v) in kv.iter() {
            w.u32(k.0);
            match v {
                KVal::Str(s) => { w.u32(0); w.bytes(s.as_bytes()) }
                KVal::Bool(b) => { w.u32(1); w.u32(*b as u32) }
                KVal::Name(n) => { w.u32(2); w.u32(n.0) }
                KVal::Nat(n) => { w.u32(3); w.bytes(&n.to_bytes_le()) }
                KVal::Int(i) => { w.u32(4); w.bytes(&i.to_signed_bytes_le()) }
                KVal::Syntax(s) => { w.u32(5); w.bytes(&bincode::serialize(s).expect("serialize syntax")) }
            }
        }
    }
    replace(&dir.join("env.bin"), &w.0)?;
    // Constants and the constant of each name.
    let mut w = W(Vec::new());
    for c in env.since(st, env.tables.imported.len()) {
        write_const(&mut w, env, st, c);
    }
    replace_parts(&dir.join("consts.bin"), &[&crate::info::CONSTS_FORMAT.to_le_bytes(), env.tables.imported.bytes, &w.0])?;
    replace(&dir.join("const_index.bin"), bytemuck::cast_slice(env.index.as_slice()))?;

    // Expression nodes, infos and their index.
    replace_with(&dir.join("nodes.bin"), |out| st.ex.write_nodes(out))?;
    replace_with(&dir.join("info.bin"), |out| st.ex.write_info(out))?;
    replace(&dir.join("table.bin"), bytemuck::cast_slice(table))?;
    for f in ["modules.txt", "imports.txt", "visibility.jsonl"] {
        replace(&dir.join(f), &std::fs::read(export.join(f))?)?;
    }
    replace(&dir.join("dups.bin"), bytemuck::cast_slice(dups))?;
    replace(&dir.join("modules.bin"), bytemuck::cast_slice(modules))?;
    write_wf(dir, &env.tables.wf)?;
    write_structural(dir, &env.tables.structural)?;
    if let Some(format) = export_format(export)? {
        replace(&dir.join("export-format"), &format)?;
    }
    Ok(stamp)
}

/// Write `bytes` to `path` as a new file renamed over the old one: snapshot files are never modified in place, so
/// that processes which mapped the old file keep reading it.
pub(crate) fn replace(path: &Path, bytes: &[u8]) -> std::io::Result<()> {
    replace_parts(path, &[bytes])
}

/// `replace` with the concatenation of `parts`.
pub(crate) fn replace_parts(path: &Path, parts: &[&[u8]]) -> std::io::Result<()> {
    replace_with(path, |out| {
        for p in parts { std::io::Write::write_all(out, p)?; }
        Ok(())
    })
}

pub(crate) fn replace_with<T>(path: &Path, write: impl FnOnce(&mut std::fs::File) -> std::io::Result<T>) -> std::io::Result<T> {
    static SERIAL: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
    let mut tmp = path.as_os_str().to_owned();
    tmp.push(format!(".{}.{}.new", std::process::id(), SERIAL.fetch_add(1, std::sync::atomic::Ordering::Relaxed)));
    let result = (|| {
        let mut f = std::fs::OpenOptions::new().read(true).write(true).create_new(true).open(&tmp)?;
        let value = write(&mut f)?;
        // A cache file whose rename survives a reboot must contain the complete payload.
        f.sync_data()?;
        drop(f);
        std::fs::rename(&tmp, path)?;
        Ok(value)
    })();
    if result.is_err() {
        let _ = std::fs::remove_file(&tmp);
    }
    result
}

/// Whether `tmp` is a temporary of `replace_with` (`NAME.PID.SERIAL.new`) whose process has exited, so that no rename
/// will publish it.
fn abandoned(tmp: &Path) -> bool {
    let Some(name) = tmp.file_name().and_then(|n| n.to_str()) else { return false };
    let mut parts = name.rsplitn(4, '.');
    let (Some("new"), Some(serial), Some(pid), Some(_)) = (parts.next(), parts.next(), parts.next(), parts.next()) else { return false };
    let (Ok(_), Ok(pid)) = (serial.parse::<u64>(), pid.parse::<u32>()) else { return false };
    pid > 0 && Path::new("/proc").is_dir() && !Path::new(&format!("/proc/{pid}")).exists()
}

#[repr(align(64))]
struct AlignedEmpty([u8; 64]);
static ALIGNED_EMPTY: AlignedEmpty = AlignedEmpty([0; 64]);

fn snapshot_mapping(path: &Path) -> Option<memmap2::Mmap> {
    let f = std::fs::File::open(path).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
    if f.metadata().unwrap_or_else(|e| panic!("{}: {e}", path.display())).len() == 0 {
        return None;
    }
    let m = crate::artifact::map_immutable(&f).expect("mmap");
    // Lookups read a snapshot's tables scattered over them: readahead around each fault would read most of each file.
    m.advise(memmap2::Advice::Random).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
    Some(m)
}

pub(crate) fn map(path: &Path) -> &'static [u8] {
    snapshot_mapping(path).map_or(&ALIGNED_EMPTY.0[..0], |map| &Box::leak(Box::new(map))[..])
}

fn load_exprs(dir: &Path, prefix: Option<usize>, bignats: Vec<BigUint>, strs: Vec<Box<str>>, kvs: Vec<Box<[(Name, KVal)]>>) -> Exprs {
    let nodes = expr::BaseNodes::from_snapshot(snapshot_mapping(&dir.join("nodes.bin")), prefix);
    let (info, table, properties) = index::load(dir, nodes.len());
    Exprs::new(Base { nodes, info, table, properties }, bignats, strs, kvs)
}

/// Write the name table of the snapshot in `dir` with a new stamp, which it returns.
pub fn save_names(dir: &Path, names: &Names) -> std::io::Result<u64> {
    names.save(dir)?;
    let t = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).expect("clock");
    let stamp = (t.as_nanos() as u64) ^ (std::process::id() as u64) << 48;
    replace(&dir.join("stamp.bin"), &stamp.to_le_bytes())?;
    Ok(stamp)
}

/// The names the terms of the snapshot in `dir` mention, without those its elaboration data added.
pub fn env_names(dir: &Path) -> Names {
    let data = std::fs::read(dir.join("env.bin")).expect("env.bin");
    let n = R(&data, 0).u32();
    let all = Names::map_base(dir);
    let mut names = Names::new();
    for i in 1..n {
        let part = match all.part(Name(i)) {
            crate::name::Part::Str(s) => crate::name::Part::Str(names.sym(all.sym_str(s))),
            p => p,
        };
        let m = names.mk(all.prefix(Name(i)), part);
        assert_eq!(m, Name(i), "names of the environment in order");
    }
    names
}

const LAZY_DEPS_FILE: &str = "lazy_deps.bin";
const LAZY_DEPS_MAGIC: &[u8; 8] = b"LDEPS002";

/// Inputs for [`save_lazy_deps`]: a dependency snapshot backed directly by `.oleap` `Section::Constants`
/// without materializing `nodes.bin`, `info.bin`, `table.bin`, `consts.bin`, or a term index.
pub struct LazyDepsSpec<'a> {
    pub fallback_artifacts_dir: &'a Path,
    pub modules: &'a [([u8; 32], u64, u64)],
    /// `(name, mapped_mod_idx, const_idx, lparams)` in build order, including independent copies.
    pub consts: &'a [(Name, u32, u32, u32)],
    /// `(name, mapped_mod_idx, wf_idx, module_idx)`.
    pub wf_lazy: &'a [(Name, u32, u32, u32)],
    /// `(name, mapped_mod_idx, struct_idx, module_idx)`.
    pub structural_lazy: &'a [(Name, u32, u32, u32)],
    pub const_index: &'a [u32],
    pub module_recs: &'a [ModuleRec],
    /// Pairs of successive constant indices for each repeated name.
    pub repeated: &'a [[u32; 2]],
    pub modules_txt: &'a str,
    pub imports_txt: &'a str,
    pub visibility_jsonl: &'a str,
    pub export_format: &'a str,
}

/// Write a lazy dependency snapshot to `dir`, backed by `.oleap` `Section::Constants` rather than eager node/constant tables.
pub fn save_lazy_deps(dir: &Path, names: &Names, env_names: u32, spec: &LazyDepsSpec<'_>) -> std::io::Result<u64> {
    std::fs::create_dir_all(dir)?;
    let stamp = save_names(dir, names)?;
    // Minimal env.bin: env_names plus zero levels, level lists, bignats, strs, kvs.
    let mut env_w = W(Vec::with_capacity(24));
    env_w.u32(env_names);
    for _ in 0..5 { env_w.u32(0); }
    replace(&dir.join("env.bin"), &env_w.0)?;
    // Empty base term tables: `load_exprs` yields 0 base nodes and skips building `~/.cache/leap/term-index`.
    for empty in ["nodes.bin", "info.bin", "table.bin"] {
        replace(&dir.join(empty), &[])?;
    }
    replace(&dir.join("const_index.bin"), bytemuck::cast_slice(spec.const_index))?;
    replace(&dir.join("modules.bin"), bytemuck::cast_slice(spec.module_recs))?;
    replace(&dir.join("dups.bin"), &[])?;
    replace(&dir.join("modules.txt"), spec.modules_txt.as_bytes())?;
    replace(&dir.join("imports.txt"), spec.imports_txt.as_bytes())?;
    replace(&dir.join("visibility.jsonl"), spec.visibility_jsonl.as_bytes())?;
    replace(&dir.join("export-format"), spec.export_format.as_bytes())?;
    write_wf(dir, &Default::default())?;
    write_structural(dir, &Default::default())?;
    let mut w = W(Vec::new());
    w.0.extend_from_slice(LAZY_DEPS_MAGIC);
    let fallback = relative(spec.fallback_artifacts_dir, dir);
    w.bytes(fallback.to_str().expect("UTF-8 artifacts directory").as_bytes());
    w.u32(u32::try_from(spec.modules.len()).expect("module count fits in u32"));
    for &(hash, offset, len) in spec.modules {
        w.0.extend_from_slice(&hash);
        w.0.extend_from_slice(&offset.to_le_bytes());
        w.0.extend_from_slice(&len.to_le_bytes());
    }
    w.u32(u32::try_from(spec.consts.len()).expect("constant count fits in u32"));
    for &(name, mod_idx, const_idx, lparams) in spec.consts {
        w.u32(name.0);
        w.u32(mod_idx);
        w.u32(const_idx);
        w.u32(lparams);
    }
    w.u32(u32::try_from(spec.wf_lazy.len()).expect("wf count fits in u32"));
    for &(name, mod_idx, wf_idx, module) in spec.wf_lazy {
        w.u32(name.0);
        w.u32(mod_idx);
        w.u32(wf_idx);
        w.u32(module);
    }
    w.u32(u32::try_from(spec.structural_lazy.len()).expect("structural count fits in u32"));
    for &(name, mod_idx, struct_idx, module) in spec.structural_lazy {
        w.u32(name.0);
        w.u32(mod_idx);
        w.u32(struct_idx);
        w.u32(module);
    }
    w.u32(spec.repeated.len().try_into().expect("repeated declarations fit in u32"));
    for &[prev, next] in spec.repeated {
        w.u32(prev);
        w.u32(next);
    }
    replace(&dir.join(LAZY_DEPS_FILE), &w.0)?;
    Ok(stamp)
}

/// `path` relative to the directory `from`, both existing: what `from.join` of it is, through the directories as they
/// are on disk.
fn relative(path: &Path, from: &Path) -> std::path::PathBuf {
    let real = |p: &Path| std::fs::canonicalize(p).unwrap_or_else(|e| panic!("{}: {e}", p.display()));
    let (path, from) = (real(path), real(from));
    let (path, from): (Vec<_>, Vec<_>) = (path.components().collect(), from.components().collect());
    let common = path.iter().zip(&from).take_while(|(a, b)| a == b).count();
    from[common..].iter().map(|_| std::path::Component::ParentDir).chain(path[common..].iter().copied()).collect()
}

/// Raw decoded tables from a lazy dependency snapshot directory, used to extend a base snapshot
/// with additional workspace modules without re-reading base `.oleap` artifacts.
pub struct RawLazyDeps {
    pub env_names: u32,
    pub stamp: u64,
    pub modules: Vec<(crate::artifact::Hash, u64, u64)>,
    pub consts: Vec<(Name, u32, u32, u32)>,
    pub wf_map: rustc_hash::FxHashMap<Name, (u32, u32, u32)>,
    pub structural_map: rustc_hash::FxHashMap<Name, (u32, u32, u32)>,
    pub repeated: Vec<[u32; 2]>,
    pub const_index: Vec<u32>,
    pub module_recs: Vec<ModuleRec>,
}

/// Fallibly read and cross-verify the raw lazy-deps tables of a published snapshot directory `dir`
/// against `expected_modules` (`(artifact_hash, const_section_offset, const_section_len)` in build order).
/// Returns `None` if `dir` is not a lazy snapshot or any file is missing, truncated, or inconsistent.
pub fn try_read_lazy_deps_raw(dir: &Path, expected_modules: &[(crate::artifact::Hash, u64, u64)]) -> Option<RawLazyDeps> {
    let env_bytes = std::fs::read(dir.join("env.bin")).ok()?;
    if env_bytes.len() != 24 {
        return None;
    }
    let env_names = u32::from_le_bytes(env_bytes[0..4].try_into().ok()?);
    // Lazy snapshots write zero levels, level lists, bignats, strs, and kvs.
    if env_names == 0 || env_bytes[4..24].iter().any(|&b| b != 0) {
        return None;
    }
    let stamp_bytes = std::fs::read(dir.join("stamp.bin")).ok()?;
    let stamp = u64::from_le_bytes(stamp_bytes.try_into().ok()?);
    let const_index_bytes = std::fs::read(dir.join("const_index.bin")).ok()?;
    if const_index_bytes.len() % 4 != 0 || const_index_bytes.len() / 4 > env_names as usize {
        return None;
    }
    let mut const_index = vec![0u32; const_index_bytes.len() / 4];
    bytemuck::cast_slice_mut::<u32, u8>(&mut const_index).copy_from_slice(&const_index_bytes);

    let mod_recs_bytes = std::fs::read(dir.join("modules.bin")).ok()?;
    let rec_sz = std::mem::size_of::<ModuleRec>();
    if mod_recs_bytes.len() % rec_sz != 0 || mod_recs_bytes.len() / rec_sz != expected_modules.len() {
        return None;
    }
    let mut module_recs = vec![ModuleRec { hash: 0, bounds: [0; 8] }; mod_recs_bytes.len() / rec_sz];
    bytemuck::cast_slice_mut::<ModuleRec, u8>(&mut module_recs).copy_from_slice(&mod_recs_bytes);

    let data = std::fs::read(dir.join(LAZY_DEPS_FILE)).ok()?;
    if data.len() < 8 || &data[..8] != LAZY_DEPS_MAGIC {
        return None;
    }
    let mut pos = 8usize;
    let take = |pos: &mut usize, n: usize| -> Option<&[u8]> {
        let end = pos.checked_add(n)?;
        let slice = data.get(*pos..end)?;
        *pos = end;
        Some(slice)
    };
    let take_u32 = |pos: &mut usize| -> Option<u32> {
        Some(u32::from_le_bytes(take(pos, 4)?.try_into().ok()?))
    };
    let take_u64 = |pos: &mut usize| -> Option<u64> {
        Some(u64::from_le_bytes(take(pos, 8)?.try_into().ok()?))
    };
    let check_fit = |pos: usize, count: usize, elem_bytes: usize| -> Option<()> {
        let need = count.checked_mul(elem_bytes)?;
        (need <= data.len().saturating_sub(pos)).then_some(())
    };
    let fb_len = take_u32(&mut pos)? as usize;
    let _ = std::str::from_utf8(take(&mut pos, fb_len)?).ok()?;
    let n_mods = take_u32(&mut pos)? as usize;
    if n_mods != expected_modules.len() {
        return None;
    }
    check_fit(pos, n_mods, 48)?;
    let mut modules = Vec::with_capacity(n_mods);
    for &(expected_hash, expected_off, expected_len) in expected_modules {
        let hash: crate::artifact::Hash = take(&mut pos, 32)?.try_into().ok()?;
        let offset = take_u64(&mut pos)?;
        let len = take_u64(&mut pos)?;
        if hash != expected_hash
            || offset != expected_off
            || len != expected_len
            || offset.checked_add(len).is_none()
            || usize::try_from(offset).is_err()
            || usize::try_from(len).is_err()
        {
            return None;
        }
        modules.push((hash, offset, len));
    }
    let n_consts = take_u32(&mut pos)? as usize;
    check_fit(pos, n_consts, 16)?;
    let mut consts = Vec::with_capacity(n_consts);
    for _ in 0..n_consts {
        let name = Name(take_u32(&mut pos)?);
        let mod_idx = take_u32(&mut pos)?;
        let const_idx = take_u32(&mut pos)?;
        let lparams = take_u32(&mut pos)?;
        if name.0 >= env_names || (mod_idx as usize) >= n_mods {
            return None;
        }
        consts.push((name, mod_idx, const_idx, lparams));
    }
    let n_wf = take_u32(&mut pos)? as usize;
    check_fit(pos, n_wf, 16)?;
    let mut wf_map = rustc_hash::FxHashMap::with_capacity_and_hasher(n_wf, Default::default());
    let mut wf_seen = rustc_hash::FxHashSet::with_capacity_and_hasher(n_wf, Default::default());
    for _ in 0..n_wf {
        let name = Name(take_u32(&mut pos)?);
        let mod_idx = take_u32(&mut pos)?;
        let wf_idx = take_u32(&mut pos)?;
        let owner = take_u32(&mut pos)?;
        if name.0 >= env_names
            || (mod_idx as usize) >= n_mods
            || owner != mod_idx
            || !wf_seen.insert((mod_idx, wf_idx))
            || wf_map.insert(name, (mod_idx, wf_idx, owner)).is_some()
        {
            return None;
        }
    }
    let n_struct = take_u32(&mut pos)? as usize;
    check_fit(pos, n_struct, 16)?;
    let mut structural_map = rustc_hash::FxHashMap::with_capacity_and_hasher(n_struct, Default::default());
    let mut struct_seen = rustc_hash::FxHashSet::with_capacity_and_hasher(n_struct, Default::default());
    for _ in 0..n_struct {
        let name = Name(take_u32(&mut pos)?);
        let mod_idx = take_u32(&mut pos)?;
        let struct_idx = take_u32(&mut pos)?;
        let owner = take_u32(&mut pos)?;
        if name.0 >= env_names
            || (mod_idx as usize) >= n_mods
            || owner != mod_idx
            || !struct_seen.insert((mod_idx, struct_idx))
            || structural_map.insert(name, (mod_idx, struct_idx, owner)).is_some()
        {
            return None;
        }
    }
    let n_rep = take_u32(&mut pos)? as usize;
    check_fit(pos, n_rep, 8)?;
    let mut repeated = Vec::with_capacity(n_rep);
    for _ in 0..n_rep {
        let prev = take_u32(&mut pos)?;
        let next = take_u32(&mut pos)?;
        if prev >= next || (next as usize) >= n_consts {
            return None;
        }
        repeated.push([prev, next]);
    }
    if pos != data.len() {
        return None;
    }

    // Validate module boundaries (`module_recs`) and per-module constant ownership/ordering.
    let mut mod_start = 0usize;
    for (k, rec) in module_recs.iter().enumerate() {
        if rec.bounds[..7].iter().any(|&b| b != 0) {
            return None;
        }
        let mod_end = rec.bounds[7] as usize;
        if mod_end < mod_start || mod_end > n_consts {
            return None;
        }
        for (local_i, &(_, mod_idx, const_idx, _)) in consts[mod_start..mod_end].iter().enumerate() {
            if mod_idx as usize != k || const_idx as usize != local_i {
                return None;
            }
        }
        mod_start = mod_end;
    }
    if mod_start != n_consts {
        return None;
    }

    // Cross-verify `const_index` and `repeated` exactly against `consts` in one linear pass so
    // corrupt or swapped constant-index rows cannot survive into a newly sealed snapshot.
    let expected_ci_len = consts.iter().map(|&(n, ..)| n.0 as usize + 1).max().unwrap_or(0);
    if const_index.len() != expected_ci_len {
        return None;
    }
    let mut expected_ci = vec![u32::MAX; expected_ci_len];
    let mut rep_cursor = 0usize;
    for (idx, &(name, ..)) in consts.iter().enumerate() {
        let slot = &mut expected_ci[name.0 as usize];
        let prev = *slot;
        if prev != u32::MAX {
            if repeated.get(rep_cursor) != Some(&[prev, idx as u32]) {
                return None;
            }
            rep_cursor += 1;
        }
        *slot = idx as u32;
    }
    if rep_cursor != repeated.len() || expected_ci != const_index {
        return None;
    }

    Some(RawLazyDeps {
        env_names,
        stamp,
        modules,
        consts,
        wf_map,
        structural_map,
        repeated,
        const_index,
        module_recs,
    })
}

fn read_lazy_deps(
    path: &Path,
    artifacts_dir: Option<&Path>,
    repeated: &mut rustc_hash::FxHashMap<Name, Vec<u32>>,
) -> (ImportedConstants, Vec<Arc<MappedModule>>, rustc_hash::FxHashMap<Name, LazyWf>, rustc_hash::FxHashMap<Name, LazyStructural>) {
    let map = snapshot_mapping(path).unwrap_or_else(|| panic!("{}: empty lazy_deps", path.display()));
    let (consts_offset, n_consts, mapped, wf_lazy, structural_lazy) = {
        let data: &[u8] = &map;
        assert!(data.len() >= 8 && &data[..8] == LAZY_DEPS_MAGIC, "{}: bad lazy_deps header", path.display());
        let mut r = R(data, 8);
        let fallback = path.parent().expect("the snapshot's directory")
            .join(std::str::from_utf8(r.bytes()).expect("UTF-8 artifacts dir"));
        let store_dir = artifacts_dir.unwrap_or(&fallback);
        let n_mods = r.u32() as usize;
        let mut mapped = Vec::with_capacity(n_mods);
        for _ in 0..n_mods {
            let mut hash = [0u8; 32];
            hash.copy_from_slice(&r.0[r.1..r.1 + 32]);
            r.1 += 32;
            let offset = u64::from_le_bytes(r.0[r.1..r.1 + 8].try_into().unwrap()) as usize;
            r.1 += 8;
            let len = u64::from_le_bytes(r.0[r.1..r.1 + 8].try_into().unwrap()) as usize;
            r.1 += 8;
            mapped.push(Arc::new(MappedModule::deferred(crate::artifact::path(store_dir, &hash), offset, len, hash)));
        }
        let n_consts = r.u32() as usize;
        let consts_offset = r.1;
        let consts_bytes = n_consts.checked_mul(16).expect("lazy_deps consts size");
        assert!(consts_offset + consts_bytes <= r.0.len(), "{}: truncated lazy_deps consts", path.display());
        r.1 += consts_bytes;
        let n_wf = r.u32() as usize;
        let mut wf_lazy = rustc_hash::FxHashMap::with_capacity_and_hasher(n_wf, Default::default());
        for _ in 0..n_wf {
            let name = Name(r.u32());
            let source = (r.u32(), r.u32(), r.u32());
            wf_lazy.insert(name, LazyWf { source, decoded: OnceLock::new() });
        }
        let n_struct = r.u32() as usize;
        let mut structural_lazy = rustc_hash::FxHashMap::with_capacity_and_hasher(n_struct, Default::default());
        for _ in 0..n_struct {
            let name = Name(r.u32());
            let source = (r.u32(), r.u32(), r.u32());
            structural_lazy.insert(name, LazyStructural { source, decoded: OnceLock::new() });
        }
        for _ in 0..r.u32() {
            let (prev, next) = (r.u32(), r.u32());
            assert!(prev < next && (next as usize) < n_consts);
            let name = Name(R(data, consts_offset + 16 * next as usize).u32());
            repeated.entry(name).or_insert_with(|| vec![prev]).push(next);
        }
        assert!(r.done(), "{}: trailing bytes", path.display());
        (consts_offset, n_consts, mapped, wf_lazy, structural_lazy)
    };
    (ImportedConstants::from_lazy_mmap(map, consts_offset, n_consts), mapped, wf_lazy, structural_lazy)
}

/// The snapshot in `dir` and its stamp.
pub fn load(dir: &Path) -> (Store, Env, u64) {
    load_in(dir, None)
}

/// Like [`load`], resolving lazy `.oleap` dependency artifacts against `artifacts_dir` when present.
pub fn load_in(dir: &Path, artifacts_dir: Option<&Path>) -> (Store, Env, u64) {
    let data = std::fs::read(dir.join("env.bin")).expect("env.bin");
    let mut r = R(&data, 0);
    let env_names = r.u32();
    let names = Names::map_base(dir);
    let mut lv = LevelStore::new();
    let nl = r.u32();
    for _ in 0..nl {
        let (t, a, b) = (r.u32(), r.u32(), r.u32());
        lv.mk(match t {
            0 => LNode::Succ(Level(a)),
            1 => LNode::Max(Level(a), Level(b)),
            2 => LNode::IMax(Level(a), Level(b)),
            _ => LNode::Param(Name(a)),
        });
    }
    let nlists = r.u32();
    for _ in 0..nlists {
        let k = r.u32();
        let ls: Vec<Level> = (0..k).map(|_| Level(r.u32())).collect();
        lv.list(&ls);
    }
    let nb = r.u32();
    let bignats = (0..nb).map(|_| BigUint::from_bytes_le(r.bytes())).collect();
    let ns = r.u32();
    let lit_strs = (0..ns).map(|_| std::str::from_utf8(r.bytes()).unwrap().into()).collect();
    let kvs = read_kvs(&mut r);
    assert!(r.done());
    let mut ex = load_exprs(dir, None, bignats, lit_strs, kvs);
    // What the environment's terms can mention, so that interning probes the environment's table only for nodes
    // that may be there.
    ex.base_limits = [env_names, lv.len() as u32, lv.list_len() as u32, ex.bignats.len() as u32, ex.strs.len() as u32];
    let stamp = u64::from_le_bytes(std::fs::read(dir.join("stamp.bin")).expect("stamp.bin").try_into().expect("stamp"));
    let index_path = dir.join("const_index.bin");
    let index_file = std::fs::File::open(&index_path).unwrap_or_else(|e| panic!("{}: {e}", index_path.display()));
    let index = MapVec::from_file(&index_file);
    let mut repeated = Default::default();
    let lazy_path = dir.join(LAZY_DEPS_FILE);
    let (imported, mapped, wf_lazy, structural_lazy) = if lazy_path.is_file() {
        let (imp, mods, wf, st_lazy) = read_lazy_deps(&lazy_path, artifacts_dir, &mut repeated);
        (Arc::new(imp), mods, wf.into(), st_lazy.into())
    } else {
        (Arc::new(ImportedConstants::read(const_records(dir))), Vec::new(), Default::default(), Default::default())
    };
    let tables = ConstantTables {
        imported, mapped: mapped.into(), wf: read_wf(dir).expect("wf.bin").into(),
        structural: read_structural(dir).expect("structural.bin").into(), wf_lazy, structural_lazy,
        repeated: repeated.into(), ..Default::default()
    };
    let env = Env::from_parts(tables, LocalConstants::default(), index, Arc::new(IndexBase::File(index_file)),
        Journal::default(), 0);
    (Store::from_parts(names, lv, ex), env, stamp)
}

/// Recompute the hashes of a snapshot's nodes and its index (after a change of `hash_node`).
pub fn rehash(dir: &Path) -> std::io::Result<()> {
    let nodes: &[Node] = bytemuck::cast_slice(map(&dir.join("nodes.bin")));
    let old: &[Info] = bytemuck::cast_slice(map(&dir.join("info.bin")));
    let info: Vec<Info> = nodes.iter().zip(old).map(|(n, i)| Info { hash: expr::hash_node(n), data: i.data }).collect();
    let table = expr::build_table(info.len(), info.iter().map(|inf| inf.hash));
    replace(&dir.join("info.bin"), bytemuck::cast_slice(&info))?;
    replace(&dir.join("table.bin"), bytemuck::cast_slice(&table))
}

fn write_const(w: &mut W, env: &Env, st: &Store, c: &Const) {
    w.u32(c.name.0);
    w.names(&c.lparams);
    w.u32(c.ty.0);
    w.u32(c.unsafe_ as u32);
    match &c.kind {
        Kind::Axiom => w.u32(0),
        Kind::Def { value, hints, all, partial } => {
            w.u32(1);
            w.u32(value.0);
            match hints {
                Hints::Opaque => w.u32(0),
                Hints::Abbrev => w.u32(1),
                Hints::Regular(h) => {
                    w.u32(2);
                    w.u32(*h)
                }
            }
            w.u32(*partial as u32);
            w.block(all);
        }
        Kind::Thm { value, all } => {
            w.u32(2);
            w.u32(env.thm_value(st, value).expect("completed theorem in snapshot").0);
            w.block(all);
        }
        Kind::Opaque { value, all } => {
            w.u32(3);
            w.u32(value.0);
            w.block(all);
        }
        Kind::Quot(k) => {
            w.u32(4);
            w.u32(*k as u32);
        }
        Kind::Induct { nparams, nindices, all, ctors, is_rec, reflexive, nnested } => {
            w.u32(5);
            w.u32(*nparams);
            w.u32(*nindices);
            w.names(all);
            w.names(ctors);
            w.u32(*is_rec as u32);
            w.u32(*reflexive as u32);
            w.u32(*nnested);
        }
        Kind::Ctor { induct, cidx, nparams, nfields } => {
            w.u32(6);
            w.u32(induct.0);
            w.u32(*cidx);
            w.u32(*nparams);
            w.u32(*nfields);
        }
        Kind::Rec { all, nparams, nindices, nmotives, nminors, rules, k } => {
            w.u32(7);
            w.names(all);
            w.u32(*nparams);
            w.u32(*nindices);
            w.u32(*nmotives);
            w.u32(*nminors);
            w.u32(*k as u32);
            w.u32(rules.len() as u32);
            for r in rules {
                w.u32(r.ctor.0);
                w.u32(r.nfields);
                w.u32(r.rhs.0);
            }
        }
    }
}

/// Scan and decode share the record layout. Scanning advances over counted arrays without allocating them.
fn record_array<const DECODE: bool, T>(r: &mut R, words: usize, read: impl Fn(&mut R) -> T) -> Vec<T> {
    let count = r.u32() as usize;
    if DECODE { return (0..count).map(|_| read(r)).collect(); }
    r.1 += count * words * 4;
    assert!(r.1 <= r.0.len(), "truncated constant array");
    Vec::new()
}

/// A block as `W::block` writes it.
fn read_block<const DECODE: bool>(r: &mut R, name: Name) -> Block {
    let all = record_array::<DECODE, _>(r, 1, |r| Name(r.u32()));
    if all.is_empty() { Block::Alone } else { Block::of(name, all) }
}

fn read_const<const DECODE: bool>(r: &mut R) -> Const {
    let name = Name(r.u32());
    let lparams = record_array::<DECODE, _>(r, 1, |r| Name(r.u32()));
    let ty = Expr(r.u32());
    let unsafe_ = r.u32() != 0;
    let kind = match r.u32() {
        0 => Kind::Axiom,
        1 => {
            let value = Expr(r.u32());
            let hints = match r.u32() {
                0 => Hints::Opaque,
                1 => Hints::Abbrev,
                _ => Hints::Regular(r.u32()),
            };
            let partial = r.u32() != 0;
            Kind::Def { value, hints, all: read_block::<DECODE>(r, name), partial }
        }
        2 => Kind::Thm { value: LazyExpr::ready(Expr(r.u32())), all: read_block::<DECODE>(r, name) },
        3 => Kind::Opaque { value: Expr(r.u32()), all: read_block::<DECODE>(r, name) },
        4 => Kind::Quot(r.u32() as u8),
        5 => Kind::Induct {
            nparams: r.u32(),
            nindices: r.u32(),
            all: record_array::<DECODE, _>(r, 1, |r| Name(r.u32())),
            ctors: record_array::<DECODE, _>(r, 1, |r| Name(r.u32())),
            is_rec: r.u32() != 0,
            reflexive: r.u32() != 0,
            nnested: r.u32(),
        },
        6 => Kind::Ctor { induct: Name(r.u32()), cidx: r.u32(), nparams: r.u32(), nfields: r.u32() },
        _ => {
            let all = record_array::<DECODE, _>(r, 1, |r| Name(r.u32()));
            let nparams = r.u32();
            let nindices = r.u32();
            let nmotives = r.u32();
            let nminors = r.u32();
            let k = r.u32() != 0;
            let rules = record_array::<DECODE, _>(r, 3, |r| RecRule { ctor: Name(r.u32()), nfields: r.u32(), rhs: Expr(r.u32()) });
            Kind::Rec { all, nparams, nindices, nmotives, nminors, rules, k }
        }
    };
    Const { name, lparams, ty, kind, unsafe_ }
}

/// Retain the metadata carried by module exports throughout the expression.
pub fn strip_unexported_mdata(st: &mut Store, e: Expr) -> Expr {
    st.strip_mdata_if(e, &|st, kv| !st.is_exported_mdata(kv))
}

#[cfg(test)]
mod structural_source_tests {
    use super::*;

    #[test]
    fn recycled_reader_has_no_answers_for_reassigned_private_ids() {
        let mut owner = Store::empty();
        let base = owner.names.of("base");
        owner.set_checkpoint();
        let mut first = owner.publish().branch(Default::default());
        let name = first.names.of("private");
        let u = first.lv.param(name);
        let levels = first.lv.list(&[u]);
        let term = first.cnst_l(name, levels);
        let buffers = first.into_buffers();

        assert_eq!(owner.names.of("published"), name);
        assert_eq!(owner.lv.param(base), u);
        assert_eq!(owner.lv.list(&[u, u]), levels);
        assert_eq!(owner.sort(u), term);
        let mut next = owner.publish().branch(buffers);
        assert_eq!(next.names.display(name), "published");
        assert_ne!(next.names.of("private"), name);
        assert_ne!(next.lv.param(name), u);
        assert_eq!(next.lv.list_get(levels), &[u, u]);
        assert_ne!(next.lv.list(&[u]), levels);
        assert_eq!(next.get(term), expr::E::Sort(u));
        assert_ne!(next.cnst_l(name, levels), term);
    }

    #[test]
    fn proof_prefixes_respect_the_selected_installation_privacy_and_macro_scopes() {
        let mut st = Store::empty();
        let mut env = Env::new(Vec::new());
        let outer = st.names.of("A");
        let inner = st.names.str(outer, "B");
        let private = st.names.of("_private.M");
        let private = st.names.num(private, 0);
        let private = st.names.append(private, inner);
        let child = st.names.str(private, "match_1");
        let scoped = st.names.str(inner, "_@");
        let scoped = st.names.str(scoped, "M");
        let scoped = st.names.str(scoped, "_hyg");
        let scoped = st.names.num(scoped, 3);
        assert_eq!(st.names.erase_macro_scopes(scoped), inner);
        let ty = st.prop();
        let mut writers = Vec::new();
        let [a, b] = [outer, inner].map(|name| {
            let (proof, writer) = Proof::channel();
            writers.push(writer);
            env.push_with_proof(Const {
                name, lparams: Vec::new(), ty, unsafe_: false,
                kind: Kind::Thm { value: LazyExpr::Pending(0), all: Block::Alone },
            }, Some(proof))
        });
        let active = |n| env.index_of(n).map(|i| i as u32);
        assert_eq!(env.proof_parent(&st, scoped, active), Some((inner, b)));
        assert_eq!(env.proof_parent(&st, private, active), None);
        assert_eq!(env.proof_parent(&st, child, active), Some((inner, b)));
        assert_eq!(env.proof_parent(&st, child, |n| (n == outer).then_some(a as u32)), Some((outer, a)));
    }

    #[test]
    fn proof_completion_keeps_the_signature_and_the_readers_store_prefix() {
        let mut st = Store::empty();
        let name = st.names.of("result");
        let ty = st.prop();
        let ty = st.persist(ty).unwrap();
        st.set_checkpoint();
        let mut env = Env::new(Vec::new());
        let before = env.publish();
        let mut worker = st.publish().branch(Default::default());
        let (proof, writer) = Proof::channel();
        let i = env.push_with_proof(Const {
            name, lparams: Vec::new(), ty, unsafe_: false,
            kind: Kind::Thm { value: LazyExpr::Pending(0), all: Block::Alone },
        }, Some(proof));
        assert!(before.branch(&mut None).index_of(name).is_none());
        let revision = env.revision();
        let reader = env.publish().branch(&mut None);
        let mut reader_store = st.publish().branch(Default::default());
        assert_eq!(reader.get(&reader_store, name).unwrap().ty, ty);
        assert!(reader.get(&reader_store, name).unwrap().eager_value().is_none());
        let proof_name = worker.names.of("proof");
        let body = worker.cnst(proof_name, &[]);
        let other_name = reader_store.names.of("another");
        st.names.of("owner");
        writer.finish(Some(ProofValue {
            value: crate::branch_terms::BranchTerms::relative(&worker, &crate::branch_terms::TermRoots {
                exprs: vec![body], ..Default::default()
            }), nested: None,
        }));
        drop(worker);
        assert!(env.complete_proof(&st, i));
        assert_eq!(env.revision(), revision);
        assert_eq!(env.index_of(name), Some(i));
        assert_eq!(env.len(), 1);
        assert!(env.at_eager(i).eager_value().is_some());
        assert!(reader.at_eager(i).eager_value().is_none());
        let read = reader.value(&reader_store, reader.at_eager(i)).unwrap();
        let expr::E::Const(actual, _) = reader_store.get(read) else { panic!("proof term") };
        assert_ne!(actual, other_name);
        assert_eq!(reader_store.names.display(actual), "proof");
    }

    #[test]
    fn an_interrupted_proof_keeps_its_signature_until_the_owner_completes_it() {
        let mut st = Store::empty();
        let name = st.names.of("interrupted");
        let nested = st.names.of("interrupted.helper");
        let ty = st.prop();
        let ty = st.persist(ty).unwrap();
        let mut env = Env::new(Vec::new());
        let (proof, writer) = Proof::channel();
        let i = env.push_with_proof(Const {
            name, lparams: Vec::new(), ty, unsafe_: false,
            kind: Kind::Thm { value: LazyExpr::Pending(0), all: Block::Alone },
        }, Some(proof.clone()));
        writer.request_owner();
        let c = env.get(&st, name).unwrap();
        assert_eq!(c.ty, ty);
        assert!(env.value(&st, c).is_none());
        assert!(env.nested_constant(&st, i, nested, false).is_none());
        assert!(!env.is_commit_abandoned(i));
        proof.finish_on_owner(Some(ProofValue {
            value: crate::branch_terms::BranchTerms::relative(&st, &crate::branch_terms::TermRoots {
                exprs: vec![ty], ..Default::default()
            }), nested: None,
        }));
        assert_eq!(env.value(&st, c), Some(ty));
        assert!(env.complete_proof(&st, i));
        assert_eq!(env.len(), 1);
    }

    #[test]
    fn dropping_a_proof_task_releases_all_signature_readers() {
        let mut st = Store::empty();
        let name = st.names.of("cancelled");
        let ty = st.prop();
        let ty = st.persist(ty).unwrap();
        let mut env = Env::new(Vec::new());
        let (proof, writer) = Proof::channel();
        let i = env.push_with_proof(Const {
            name, lparams: Vec::new(), ty, unsafe_: false,
            kind: Kind::Thm { value: LazyExpr::Pending(0), all: Block::Alone },
        }, Some(proof));
        let reader = env.publish().branch(&mut None);
        drop(writer);
        assert!(reader.is_commit_abandoned(i));
        assert!(!env.complete_proof(&st, i));
        assert!(env.is_commit_abandoned(i));
        assert_eq!(env.at_eager(i).ty, ty);
    }

    #[test]
    fn published_constant_index_switches_between_branches() {
        let declaration = |id| Const {
            name: Name(id), lparams: Vec::new(), ty: Expr(0), kind: Kind::Axiom, unsafe_: false,
        };
        let mut env = Env::new(vec![declaration(1)]);
        let first = env.push(declaration(2));
        let one = env.publish();
        let hidden = env.push(declaration(999));
        let hidden_revision = env.revision();
        env.select(0);
        let second = env.push(declaration(2));
        let third = env.push(declaration(3));
        env.mark_kernel_only(third);
        let two = env.publish();
        env.select(1);
        let again = env.publish();
        drop(env);
        std::thread::spawn(move || {
            let mut cursor = None;
            let mut reader = one.branch(&mut cursor);
            assert_eq!(reader.index_of(Name(1)), Some(0));
            assert_eq!(reader.index_of(Name(2)), Some(first));
            assert_eq!(reader.index_of(Name(3)), None);
            assert!(!reader.has_kernel_only());
            // The reader and the writer can allocate the same slot independently.
            assert_eq!(reader.push(declaration(4)), hidden);
            reader.mark_kernel_only(hidden);
            reader.forget(Name(2));
            cursor = Some(reader.into_reader());

            let mut reader = two.branch(&mut cursor);
            assert_eq!(reader.index_of(Name(2)), Some(second));
            assert_eq!(reader.index_of(Name(3)), Some(third));
            assert_eq!(reader.index_of(Name(4)), None);
            assert!(!reader.is_kernel_only(hidden));
            assert!(reader.is_kernel_only(third));
            // An unselected branch can reference a name beyond the selected index.
            let walk = reader.enter(hidden_revision);
            assert_eq!(reader.index_of(Name(999)), Some(hidden));
            assert_eq!(reader.at_eager(hidden).name, Name(999));
            reader.leave(&walk);
            assert_eq!(reader.index_of(Name(999)), None);
            cursor = Some(reader.into_reader());

            let reader = again.branch(&mut cursor);
            assert_eq!(reader.index_of(Name(2)), Some(first));
            assert_eq!(reader.index_of(Name(3)), None);
        }).join().unwrap();
    }

    #[test]
    fn published_constants_hold_their_prefix_across_growth() {
        let declaration = |id| Const {
            name: Name(id), lparams: Vec::new(), ty: Expr(0), kind: Kind::Axiom, unsafe_: false,
        };
        let mut env = Env::new((1..CONSTANT_CHUNK as u32).map(declaration).collect());
        let view = env.publish();
        env.push(declaration(CONSTANT_CHUNK as u32));
        env.push(declaration(CONSTANT_CHUNK as u32 + 1));
        let st = Store::empty();
        let last = CONSTANT_CHUNK - 2;
        let address = env.at(&st, last) as *const Const as usize;
        drop(env);
        std::thread::spawn(move || {
            let reader = view.branch(&mut None);
            let constant = reader.at_eager(last);
            assert_eq!(constant as *const Const as usize, address);
            assert_eq!(constant.name, Name(last as u32 + 1));
            assert_eq!(reader.len(), last + 1);
        }).join().unwrap();
    }


    #[test]
    fn released_snapshot_pages_still_read_the_open_inode() {
        let dir = std::env::temp_dir().join(format!("leap-release-nodes-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let path = dir.join("nodes.bin");
        let nodes: Vec<_> = (0..4096).map(|i| Node::of(expr::E::Nat(i))).collect();
        replace(&path, bytemuck::cast_slice(&nodes)).unwrap();
        let mut view = expr::BaseNodes::from_snapshot(snapshot_mapping(&path), Some(3500));
        assert_eq!(&*view, &nodes[..3500]);
        replace(&path, &[]).unwrap();
        view.release_pages();
        assert_eq!(&*view, &nodes[..3500]);
        assert!(snapshot_mapping(&path).is_none());
        std::fs::remove_dir_all(dir).unwrap();
    }

    #[test]
    fn mapped_constants_decode_only_the_selected_record() {
        let c = |n, kind| Const { name: Name(n), lparams: vec![Name(10), Name(11)], ty: Expr(13), unsafe_: false, kind };
        let cs = [
            c(1, Kind::Rec { all: vec![Name(5)], nparams: 1, nindices: 2, nmotives: 3, nminors: 4,
                rules: vec![RecRule { ctor: Name(7), nfields: 2, rhs: Expr(8) }], k: true }),
            c(2, Kind::Induct { nparams: 1, nindices: 0, all: vec![Name(5)], ctors: vec![Name(7), Name(8)],
                is_rec: true, reflexive: false, nnested: 2 }),
            c(3, Kind::Def { value: Expr(16), hints: Hints::Regular(9), all: Block::Alone, partial: false }),
            c(4, Kind::Def { value: Expr(17), hints: Hints::Opaque, all: Block::Mutual(vec![Name(4), Name(6)]), partial: true }),
            c(5, Kind::Thm { value: LazyExpr::ready(Expr(18)), all: Block::Mutual(vec![Name(9), Name(5)]) }),
            c(6, Kind::Opaque { value: Expr(19), all: Block::Alone }),
        ];
        let st = Store::empty();
        let env = Env::new(Vec::new());
        let mut wire = W(Vec::new());
        for decl in &cs { write_const(&mut wire, &env, &st, decl); }
        let base = ImportedConstants::read(wire.0.leak());
        assert_eq!(base.starts.len(), cs.len());
        assert_eq!(base.decoded_count(), 0);
        for i in (0..cs.len()).rev() {
            assert!(base.get_if_decoded(i).is_none());
            std::thread::scope(|scope| {
                let reader = scope.spawn(|| base.get(i));
                let decoded = base.get(i);
                assert!(std::ptr::eq(reader.join().unwrap(), decoded));
            });
            let mut encoded = W(Vec::new());
            write_const(&mut encoded, &env, &st, base.get(i));
            let end = base.starts.get(i + 1).copied().unwrap_or(base.bytes.len());
            assert_eq!(encoded.0, &base.bytes[base.starts[i]..end]);
            assert!(std::ptr::eq(base.get(i), base.get(i)));
            assert_eq!(base.get(i).all(), cs[i].all());
        }
        let at = |n: u32| cs.iter().position(|c| c.name == Name(n)).unwrap();
        assert!(matches!(base.get(at(4)).kind, Kind::Def { partial: true, .. }));
        assert_eq!(base.get(at(3)).all(), &[Name(3)]);
    }

    #[test]
    fn structural_equation_source_survives_snapshot_transport() {
        let mut st = Store::empty();
        let n = st.names.of("source");
        let ty = st.prop();
        let info = StructuralEqnInfo { lparams: vec![n], ty, value: ty, decl_names: vec![n],
            rec_arg_pos: 2, num_fixed: 1, perms: vec![vec![Some(0), None]],
            rev_deps: vec![vec![vec![1], vec![]]], module: 17 };
        let nonce = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().as_nanos();
        let dir = std::env::temp_dir().join(format!("leap-structural-{}-{nonce}", std::process::id()));
        std::fs::create_dir(&dir).unwrap();
        write_structural(&dir, &rustc_hash::FxHashMap::from_iter([(n, info.clone())])).unwrap();
        let actual = read_structural(&dir).unwrap().remove(&n).unwrap();
        std::fs::remove_dir_all(dir).unwrap();
        assert_eq!(actual.lparams, info.lparams);
        assert_eq!(actual.ty, info.ty);
        assert_eq!(actual.value, info.value);
        assert_eq!(actual.decl_names, info.decl_names);
        assert_eq!(actual.rec_arg_pos, info.rec_arg_pos);
        assert_eq!(actual.num_fixed, info.num_fixed);
        assert_eq!(actual.perms, info.perms);
        assert_eq!(actual.rev_deps, info.rev_deps);
        assert_eq!(actual.module, info.module);
    }

    #[test]
    fn an_entered_revision_is_left_as_select_leaves_it() {
        let c = |n: u32| Const { name: Name(n), lparams: Vec::new(), ty: expr::Expr(0), kind: Kind::Axiom, unsafe_: false };
        let mut env = Env::new(Vec::new());
        for n in 1..4 { env.push(c(n)); }
        let frozen = env.revision();
        env.forget(Name(2));
        for n in 4..7 { env.push(c(n)); }
        let index = |env: &Env| (0..8).map(|n| env.index_of(Name(n))).collect::<Vec<_>>();
        let module = (env.revision(), index(&env));
        let mut expected = Env::new(Vec::new());
        for n in 1..4 { expected.push(c(n)); }
        for _ in 0..2 {
            let walk = env.enter(frozen);
            assert_eq!(env.revision(), frozen);
            assert_eq!(index(&env), index(&expected));
            env.push(c(7));
            env.forget(Name(1));
            env.leave(&walk);
            assert_eq!((env.revision(), index(&env)), module);
        }
    }

    #[test]
    fn lazy_snapshot_keeps_independent_proofs_in_import_order() {
        let mut st = Store::empty();
        let name = st.names.of("sharedProof");
        let proofs = [st.names.of("firstProof"), st.names.of("secondProof")];
        let nonce = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().as_nanos();
        let root = std::env::temp_dir().join(format!("leap-proof-order-{}-{nonce}", std::process::id()));
        let store = root.join("artifacts");
        let mut modules = Vec::new();
        for (module, proof) in ["First", "Second"].into_iter().zip(proofs) {
            let c = Const { name, lparams: vec![], ty: st.prop(), unsafe_: false,
                kind: Kind::Thm { value: st.cnst(proof, &[]).into(), all: Block::Alone } };
            let bytes = crate::build::const_section::write(&st, &[&c], &Env::new(vec![]));
            let header = crate::artifact::Header {
                module: module.into(), origin: crate::artifact::Origin::Built, base: [0; 32], direct: vec![],
            };
            let section = crate::artifact::Section::Constants;
            let hash = crate::artifact::store(&store, &header, &[], &[(section, &bytes)]).unwrap();
            let art = crate::artifact::Artifact::open(&store, &hash).unwrap();
            let (off, len, _) = art.place(section).unwrap();
            modules.push((hash, off as u64, len as u64));
        }
        let mut index = vec![u32::MAX; name.0 as usize + 1];
        index[name.0 as usize] = 1;
        let snap = root.join("snap");
        save_lazy_deps(&snap, &st.names, st.names.len() as u32, &LazyDepsSpec {
            fallback_artifacts_dir: &store, modules: &modules,
            consts: &[(name, 0, 0, 0), (name, 1, 0, 0)],
            wf_lazy: &[], structural_lazy: &[], const_index: &index,
            module_recs: &[1, 2].map(|n| ModuleRec { hash: 0, bounds: [0, 0, 0, 0, 0, 0, 0, n] }),
            repeated: &[[0, 1]], modules_txt: "First\nSecond\n", imports_txt: "\n\n",
            visibility_jsonl: &"{\"module\":false}\n".repeat(2), export_format: "leap-artifact-test\n",
        }).unwrap();
        // The snapshot finds its artifacts relative to itself, wherever the two move together.
        let root = { let moved = root.with_extension("moved"); std::fs::rename(&root, &moved).unwrap(); moved };
        let snap = root.join("snap");
        let (mut st, env, _) = load_in(&snap, None);
        let mut modules = crate::modules::Modules::load(&snap, &mut st.names, &env);
        let mut meta = crate::meta::Meta::new(st, env, crate::info::Info::default());
        let ab = meta.st.names.of("Forward");
        let ba = meta.st.names.of("Backward");
        modules.add_module(ab, &[(0, true, false, false), (1, true, false, false)], false);
        modules.add_module(ba, &[(1, true, false, false), (0, true, false, false)], false);
        meta.modules = Some(modules);
        for (module, expected) in [(ab, proofs[1]), (ba, proofs[0]), (ab, proofs[1])] {
            meta.enter_module(module);
            let c = meta.env.get(&meta.st, name).unwrap();
            let proof = meta.env.value(&meta.st, c).unwrap();
            assert_eq!(meta.st.ex.get(proof), expr::E::Const(expected, Levels(0)));
        }
        std::fs::remove_dir_all(root).unwrap();
    }

    #[test]
    fn constant_demand_promotes_once_after_reuse_covers_the_section() {
        let mut demand = ConstantDemand::default();
        assert!(!demand.record(3, 10));
        assert!(!demand.record(1, 8193));
        assert!(demand.record(3, 10));
        assert!(!demand.record(3, 10));
        assert!(!demand.record(1, 8193));
        assert!(demand.record(1, 8193));
        assert!(!demand.record(1, 8193));
    }

    #[test]
    fn lazy_deps_snapshot_decodes_constants_and_proofs_on_demand() {
        let mut st = Store::empty();
        let u = st.names.of("u");
        let a_name = st.names.of("LazyDeps.A");
        let thm_name = st.names.of("LazyDeps.thm");
        let wf_name = st.names.of("LazyDeps.f");
        let prop = st.prop();
        let proof = st.cnst(a_name, &[]);
        let ax = Const { name: a_name, lparams: vec![u], ty: prop, kind: Kind::Axiom, unsafe_: false };
        let thm = Const { name: thm_name, lparams: vec![], ty: prop, kind: Kind::Thm { value: proof.into(), all: Block::Alone }, unsafe_: false };
        let wf = WfEqnInfo {
            lparams: vec![], ty: prop, value: proof, decl_names: vec![a_name],
            non_rec: wf_name, num_fixed: 1, perms: vec![vec![Some(0)]], rev_deps: vec![vec![vec![]]], module: 0,
        };
        let mut env = Env::new(vec![ax, thm]);
        env.tables.wf.insert(a_name, wf.clone());
        let cs: Vec<&Const> = (0..env.len()).map(|i| env.at(&st, i)).collect();
        let const_bytes = crate::build::const_section::write(&st, &cs, &env);
        assert_eq!(crate::build::const_section::ConstSection::parse(&const_bytes).unwrap().wf_count(), 1);

        let nonce = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().as_nanos();
        let root = std::env::temp_dir().join(format!("leap-lazy-deps-{}-{nonce}", std::process::id()));
        let store_dir = root.join("artifacts");
        let snap_dir = root.join("snap");
        let header = crate::artifact::Header {
            module: "LazyDeps".into(), origin: crate::artifact::Origin::Built, base: [0; 32], direct: vec![],
        };
        let hash = crate::artifact::store(&store_dir, &header, &[], &[(crate::artifact::Section::Constants, &const_bytes)]).unwrap();
        let art = crate::artifact::Artifact::open(&store_dir, &hash).unwrap();
        let (off, len, _) = art.place(crate::artifact::Section::Constants).unwrap();
        drop(art);

        let max_n = a_name.0.max(thm_name.0) as usize + 1;
        let mut const_index = vec![u32::MAX; max_n];
        const_index[a_name.0 as usize] = 0;
        const_index[thm_name.0 as usize] = 1;
        let spec = LazyDepsSpec {
            fallback_artifacts_dir: &store_dir,
            modules: &[(hash, off as u64, len as u64)],
            consts: &[(a_name, 0, 0, 1), (thm_name, 0, 1, 0)],
            wf_lazy: &[(a_name, 0, 0, 0)],
            structural_lazy: &[],
            const_index: &const_index,
            module_recs: &[ModuleRec { hash: 0, bounds: [0, 0, 0, 0, 0, 0, 0, 2] }],
            repeated: &[],
            modules_txt: "LazyDeps\n",
            imports_txt: "\n",
            visibility_jsonl: "{\"module\":false,\"absent\":[],\"axioms\":[]}\n",
            export_format: "leap-artifact-test\n",
        };
        save_lazy_deps(&snap_dir, &st.names, st.names.len() as u32, &spec).unwrap();
        assert_eq!(std::fs::metadata(snap_dir.join("nodes.bin")).unwrap().len(), 0);
        assert!(!snap_dir.join("consts.bin").exists());

        let (st2, env2, _) = load_in(&snap_dir, Some(&store_dir));
        assert_eq!(env2.imported_len(), 2);
        assert_eq!(env2.len(), 2);
        assert_eq!(env2.lparam_count(a_name), Some(1));
        assert_eq!(env2.lparam_count(thm_name), Some(0));
        // `Meta::contains` checks constant presence without decoding lazy `Section::Constants` payloads.
        let m2 = crate::meta::Meta::new(st2, env2, crate::info::Info::default());
        assert!(m2.contains(a_name));
        assert!(m2.env.tables.imported.get_if_decoded(0).is_none(), "Meta::contains must not decode lazy constants");
        assert!(!m2.contains(wf_name));
        let (mut st2, mut env2) = (m2.st, m2.env);
        st2.set_checkpoint();
        // Theorem decodes without materializing its proof; `thm_value` materializes it on demand.
        let c_thm = env2.get(&st2, thm_name).unwrap();
        assert!(c_thm.eager_value().is_none(), "lazy theorem proof must stay unmaterialized until read");
        let shell = c_thm as *const Const as usize;
        let store = st2.publish();
        let constants = env2.publish();
        let c_thm = env2.get(&st2, thm_name).unwrap();
        let materialized = env2.value(&st2, c_thm).unwrap();
        std::thread::spawn(move || {
            let mut st = store.branch(Default::default());
            let reader = constants.branch(&mut None);
            let c = reader.get(&st, thm_name).unwrap();
            assert_eq!(c as *const Const as usize, shell);
            let scratch = st.nat_lit(999);
            let proof = reader.value(&st, c).unwrap();
            assert_ne!(scratch, proof);
            assert_ne!(proof, materialized);
            assert_eq!(st.ex.get(proof), expr::E::Const(a_name, Levels(0)));
            assert_eq!(reader.wf_get(&st, a_name).unwrap().non_rec, wf_name);
            assert!(reader.tables.wf_lazy[&a_name].decoded.get().is_none());
        }).join().unwrap();
        assert_eq!(st2.ex.get(materialized), expr::E::Const(a_name, Levels(0)));
        let (module, node) = c_thm.value_identity().unwrap();
        assert_eq!(env2.lane_memos.borrow()[&module].exprs.get(&node), Some(&materialized));
        assert_eq!(env2.value(&st2, c_thm), Some(materialized));
        assert!(c_thm.eager_value().is_none(), "shared constant keeps the artifact source");
        let wf2 = env2.wf_get(&st2, a_name).unwrap();
        assert_eq!(wf2.num_fixed, 1);
        assert_eq!(wf2.non_rec, wf_name);

        // In a forked lane (`layer_for_lane`), lazy decodes go to the per-lane side cache without writing
        // into the inherited `AtomicPtr`/`OnceLock` slot arrays.
        let (st3, mut env3, _) = load_in(&snap_dir, Some(&store_dir));
        assert_eq!(env3.decode_mapped_const(0, 0, &st3).name, a_name);
        assert!(env3.lane_memos.borrow().contains_key(&0));
        env3.layer_for_lane();
        assert!(env3.lane_memos.borrow().is_empty());
        assert!(env3.lane_constant_misses(1).is_empty());
        let c_a = env3.get(&st3, a_name).unwrap();
        assert!(env3.lane_constant_misses(0).is_empty());
        assert_eq!(env3.lane_constant_misses(1), vec![(0, hash)]);
        assert_eq!(c_a.name, a_name);
        assert!(env3.tables.imported.get_if_decoded(0).is_none(), "lane decode must not write inherited OnceLock");
        assert!(std::ptr::eq(c_a, env3.get(&st3, a_name).unwrap()));
        let wf3 = env3.wf_get(&st3, a_name).unwrap();
        assert_eq!(wf3.non_rec, wf_name);
        assert!(env3.tables.wf_lazy.get(&a_name).unwrap().decoded.get().is_none(), "lane wf decode must not write inherited OnceLock");
        std::fs::remove_dir_all(root).unwrap();
    }

    #[test]
    fn tcache_grows_twofold_and_preserves_entries() {
        let mut cache = TCache::new();
        cache.begin();
        assert_eq!(cache.slots.len(), 1 << TCACHE_MIN_BITS);
        let n = 1 << (TCACHE_MIN_BITS + 1);
        for i in 0..n {
            cache.put(Expr(i as u32), i as u32, Expr((i + 1) as u32));
        }
        // Twofold growth (not fourfold) keeps capacity proportional to entries inserted.
        assert!(cache.slots.len() <= (1 << (TCACHE_MIN_BITS + 3)), "unexpectedly large TCache: {}", cache.slots.len());
        for i in 0..n {
            assert_eq!(cache.get(Expr(i as u32), i as u32), Some(Expr((i + 1) as u32)));
        }
        cache.begin();
        assert_eq!(cache.get(Expr(0), 0), None);
    }

    #[test]
    fn tcache_triangular_probing_preserves_entries_across_growth_and_updates() {
        let mut cache = TCache::new();
        cache.begin();
        // Fill past 1 << 14 (medium linear-probing threshold) and 1 << 16 (triangular-probing threshold) across multiple offsets.
        let n = 60_000u32;
        for i in 0..n {
            let off = i % 37;
            cache.put(Expr(i), off, Expr(i + 1));
        }
        // Overwrite a subset and verify exact values.
        for i in (0..n).step_by(7) {
            let off = i % 37;
            cache.put(Expr(i), off, Expr(i + 100));
        }
        assert!(cache.slots.len() <= (1 << 17), "60k entries should fit in <= 131072 slots, got {}", cache.slots.len());
        for i in 0..n {
            let off = i % 37;
            let expected = if i % 7 == 0 { Expr(i + 100) } else { Expr(i + 1) };
            assert_eq!(cache.get(Expr(i), off), Some(expected));
            assert_eq!(cache.get(Expr(i), off + 1), None);
        }
        // Generation invalidation drops all entries without reallocating.
        let cap = cache.slots.len();
        cache.begin();
        assert_eq!(cache.slots.len(), cap);
        assert_eq!(cache.get(Expr(0), 0), None);
        cache.put(Expr(0), 0, Expr(42));
        assert_eq!(cache.get(Expr(0), 0), Some(Expr(42)));
    }

    #[test]
    fn local_meta_is_12_bytes_and_shares_wide_lparams_across_a_boundary() {
        const ROWS: usize = 4096;
        assert_eq!(std::mem::size_of::<LocalMeta>(), 12);
        let mut lc = LocalConstants::default();
        for i in 0..(ROWS + 17) {
            let lparams = if i == 3 { 0 } else if i == 5 { 254 } else if i == 7 { 255 } else if i == 9 { 1024 } else { (i % 12) as u32 };
            lc.push_lazy(Name(i as u32 + 1), ((i % 999) as u32, i as u32), lparams);
        }
        assert_eq!(lc.len(), ROWS + 17);
        let reader = LocalConstants::branch(lc.publish());
        assert_eq!(reader.lparam_count(9), 1024);
        assert!(std::ptr::eq(&reader.meta[ROWS], &lc.meta[ROWS]));
        assert_eq!(lc.name_at(0), Name(1));
        assert_eq!(lc.lparam_count(3), 0);
        assert_eq!(lc.lparam_count(5), 254);
        assert_eq!(lc.lparam_count(7), 255);
        assert_eq!(lc.lparam_count(9), 1024);
        assert_eq!(lc.meta_at(ROWS + 16).source(), (((ROWS + 16) % 999) as u32, (ROWS + 16) as u32));
        lc.push(Const {
            name: Name(999_999),
            lparams: (0..300).map(|k| Name(k)).collect(),
            ty: Expr(0),
            kind: Kind::Axiom,
            unsafe_: false,
        }, None);
        let eager_idx = lc.len() - 1;
        assert_eq!(reader.len(), eager_idx);
        assert_eq!(lc.name_at(eager_idx), Name(999_999));
        assert_eq!(lc.lparam_count(eager_idx), 300);
        assert_eq!(lc.meta_at(eager_idx).source(), (u32::MAX, 0));
    }
}

#[cfg(test)]
mod lazy_deps_raw_tests {
    use super::*;

    #[test]
    fn try_read_lazy_deps_raw_rejects_swapped_const_index_bad_bounds_and_huge_counts() {
        let dir = std::env::temp_dir().join(format!("leap-lazy-raw-val-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        let snap = dir.join("snap");
        let arts = dir.join("arts");
        std::fs::create_dir_all(&snap).unwrap();
        std::fs::create_dir_all(&arts).unwrap();

        let mut names = Names::new();
        let na = names.of("A");
        let nb = names.of("B");
        let env_names = names.len() as u32;
        let h0 = [0x11u8; 32];
        let h1 = [0x22u8; 32];
        let modules = [(h0, 16u64, 64u64), (h1, 16u64, 64u64)];
        let consts = [(na, 0u32, 0u32, 0u32), (nb, 1, 0, 0), (na, 1, 1, 0)];
        let mut const_index = vec![u32::MAX; env_names as usize];
        const_index[na.0 as usize] = 2;
        const_index[nb.0 as usize] = 1;
        let max_ci = consts.iter().map(|&(n, ..)| n.0 as usize + 1).max().unwrap();
        const_index.truncate(max_ci);
        let module_recs = [
            ModuleRec { hash: 0, bounds: [0, 0, 0, 0, 0, 0, 0, 1] },
            ModuleRec { hash: 0, bounds: [0, 0, 0, 0, 0, 0, 0, 3] },
        ];
        let repeated = [[0u32, 2u32]];
        let spec = LazyDepsSpec {
            fallback_artifacts_dir: &arts,
            modules: &modules,
            consts: &consts,
            wf_lazy: &[(na, 0, 0, 0)],
            structural_lazy: &[(nb, 1, 0, 1)],
            const_index: &const_index,
            module_recs: &module_recs,
            repeated: &repeated,
            modules_txt: "M0\nM1\n",
            imports_txt: "\n0\n",
            visibility_jsonl: "{\"module\":false}\n{\"module\":false}\n",
            export_format: "test\n",
        };
        save_lazy_deps(&snap, &names, env_names, &spec).unwrap();

        // Valid snapshot succeeds.
        assert!(try_read_lazy_deps_raw(&snap, &modules).is_some());
        // Wrong module hashes or shifted artifact offset/len fail.
        assert!(try_read_lazy_deps_raw(&snap, &[(h1, 16, 64), (h0, 16, 64)]).is_none());
        assert!(try_read_lazy_deps_raw(&snap, &[(h0, 24, 64), (h1, 16, 64)]).is_none());
        assert!(try_read_lazy_deps_raw(&snap, &[(h0, 16, 128), (h1, 16, 64)]).is_none());

        // Same-size swapped const_index pointing A at B must fail.
        let mut swapped = const_index.clone();
        swapped[na.0 as usize] = 1;
        swapped[nb.0 as usize] = 2;
        std::fs::write(snap.join("const_index.bin"), bytemuck::cast_slice(&swapped)).unwrap();
        assert!(try_read_lazy_deps_raw(&snap, &modules).is_none());
        std::fs::write(snap.join("const_index.bin"), bytemuck::cast_slice(&const_index)).unwrap();
        assert!(try_read_lazy_deps_raw(&snap, &modules).is_some());

        // Huge n_consts count exceeding remaining bytes must fail cleanly without OOM/panic.
        let orig_ld = std::fs::read(snap.join(LAZY_DEPS_FILE)).unwrap();
        let mut bad_ld = orig_ld.clone();
        let fb_len = u32::from_le_bytes(bad_ld[8..12].try_into().unwrap()) as usize;
        let nc_off = 12 + fb_len + 4 + 2 * 48;
        bad_ld[nc_off..nc_off + 4].copy_from_slice(&0x7fff_ffffu32.to_le_bytes());
        std::fs::write(snap.join(LAZY_DEPS_FILE), &bad_ld).unwrap();
        assert!(try_read_lazy_deps_raw(&snap, &modules).is_none());
        std::fs::write(snap.join(LAZY_DEPS_FILE), &orig_ld).unwrap();

        let _ = std::fs::remove_dir_all(&dir);
    }
}
