//! Lean's metavariable and local contexts, kept by Lean code as Lean objects, and the engine's.
//!
//! Lean code reads and updates `MetavarContext` and `LocalContext` through their fields, often in code the
//! compiler specialized, so they stay Lean's objects. The engine is brought in line with them at each engine
//! call ([`sync`]): the persistent hash maps of the context Lean holds are compared with those of the last
//! context synchronized, skipping shared subtrees, and what Lean added (metavariables, assignments, universe
//! metavariables, depth) is added to the engine. Contexts synchronized before are versions with an engine
//! point, so that a context Lean restores (`saveState`/`restore`, `observing?`) restores the engine: the contexts
//! from the frame's base to the current one, and the others Lean code still holds, which it can restore at any time.
//! What the engine adds during a call is written back as Lean's `MetavarContext` updates would make it
//! ([`write_back`]).
#![forbid(unsafe_code)]
use crate::elab::lean_meta::lend::Lend as _;
use super::MetaHost;
use super::handles::{expr, fvar_name, mvar_name, to_expr};
use super::phm::Keys as _;
use super::syntax::native_name_ref;
use crate::core::Core;
use crate::expr::{E, Expr};
use crate::level::LNode;
use crate::meta::{Ctx, MKind};
use std::{cell::RefCell, rc::Rc};
use lean_rt::interp::{R, Rt, Trap, trap};
use lean_rt::name::{NameKey, NameRef, NameSet};
use lean_rt::obj::*;
use lean_rt::view::{Array, Nat, Opt, StRef};
use lean_rt::views::{LocalDeclView, PersistentArray, PersistentArrayNode, PersistentArrayNodeMut, PersistentArrayNodeView, PhmNode};
use lean_rt::views as lean;
use rustc_hash::{FxHashMap, FxHashSet};

/// `MetavarContext`'s fields.
pub(super) mod mctx {
    pub const LDECLS: usize = 4;
    pub const DECLS: usize = 5;
    pub const LASSIGNMENT: usize = 7;
    pub const EASSIGNMENT: usize = 8;
    pub const DASSIGNMENT: usize = 9;
}

const IDSET_PAGE_WORDS: usize = 16;
const IDSET_PAGE_BITS: usize = IDSET_PAGE_WORDS * 64;

/// A set of native (universe) metavariable IDs, as persistent non-atomic pages of 16 `u64` words (1,024 IDs per
/// page): a version's copy clones one `Rc` in O(1), and writes copy only the touched 128-byte page. The pages start
/// at the lowest one it covers (`base`): a set made for a context of a long run holds no pages for IDs below its own.
#[derive(Clone, Default)]
pub struct IdSet {
    words: Rc<Vec<Rc<[u64; IDSET_PAGE_WORDS]>>>,
    base: usize,
    len: usize,
}

impl IdSet {
    #[inline]
    pub fn len(&self) -> usize {
        self.len
    }

    #[inline]
    pub fn contains(&self, id: &u32) -> bool {
        let p = *id as usize / IDSET_PAGE_BITS;
        if p < self.base { return false; }
        self.words.get(p - self.base).is_some_and(|page| {
            let w = (*id as usize / 64) & (IDSET_PAGE_WORDS - 1);
            page[w] & (1u64 << (*id & 63)) != 0
        })
    }

    /// The position of page `p` in `words`, which then covers it: an empty set starts at it, and a lower or higher
    /// page extends the range with shared zero pages.
    fn cover(&mut self, p: usize) -> usize {
        let pages = Rc::make_mut(&mut self.words);
        if pages.is_empty() {
            self.base = p;
            pages.push(Rc::new([0u64; IDSET_PAGE_WORDS]));
            return 0;
        }
        if p < self.base {
            let add = self.base - p;
            let zero = Rc::new([0u64; IDSET_PAGE_WORDS]);
            pages.splice(0..0, std::iter::repeat_n(zero, add));
            self.base = p;
            return 0;
        }
        let k = p - self.base;
        if pages.len() <= k {
            let zero = Rc::new([0u64; IDSET_PAGE_WORDS]);
            pages.resize(k + 1, zero);
        }
        k
    }

    /// Add `id`; whether the set lacked it.
    pub fn insert(&mut self, id: u32) -> bool {
        let p = id as usize / IDSET_PAGE_BITS;
        let w = (id as usize / 64) & (IDSET_PAGE_WORDS - 1);
        let bit = 1u64 << (id & 63);
        if p >= self.base && let Some(page) = self.words.get(p - self.base) && page[w] & bit != 0 {
            return false;
        }
        let k = self.cover(p);
        let pages = Rc::make_mut(&mut self.words);
        Rc::make_mut(&mut pages[k])[w] |= bit;
        self.len += 1;
        true
    }

    /// Remove `id`; whether the set had it.
    pub fn remove(&mut self, id: &u32) -> bool {
        let p = *id as usize / IDSET_PAGE_BITS;
        if p < self.base { return false; }
        let w = (*id as usize / 64) & (IDSET_PAGE_WORDS - 1);
        let bit = 1u64 << (*id & 63);
        let k = p - self.base;
        let Some(page) = self.words.get(k) else { return false };
        if page[w] & bit == 0 { return false; }
        let pages = Rc::make_mut(&mut self.words);
        Rc::make_mut(&mut pages[k])[w] &= !bit;
        self.len -= 1;
        true
    }

    /// The IDs in ascending order.
    pub fn iter(&self) -> impl Iterator<Item = u32> + '_ {
        let base = self.base;
        self.words.iter().enumerate().flat_map(move |(p, page)| {
            page.iter().enumerate().flat_map(move |(w, &word)| {
                let mut rest = word;
                let word_base = ((base + p) * IDSET_PAGE_WORDS + w) as u32 * 64;
                std::iter::from_fn(move || {
                    if rest == 0 { return None; }
                    let bit = rest.trailing_zeros();
                    rest &= rest - 1;
                    Some(word_base + bit)
                })
            })
        })
    }
}

/// A metavariable context synchronized with the engine.
pub struct Version<P> {
    /// The Lean context, retained while this version can be restored.
    pub obj: Option<Obj<lean::MetavarContext>>,
    pub point: Option<P>,
    /// When it was synchronized, in the order of `Sync::seq`.
    pub(super) seq: u64,
    /// The engine's metavariables below `mvars` it may declare, those it declares without an assignment, and
    /// its depth.
    pub mvars: usize,
    pub open: IdSet,
    /// The universe metavariables in the Lean context and its unassigned subset.
    pub lmvars: IdSet,
    pub lopen: IdSet,
    pub depth: usize,
    /// The engine's metavariables below `mvars` that Lean's context declares. Those below `mvars` it lacks are
    /// skipped: none of Lean's terms reached them when it was written (`Version::skipped`).
    pub declared: IdSet,
    /// The names it has seen (`Handles::renamed`).
    pub renamed: super::handles::Renames,
    /// True when this version imported a pre-floor context above an active floor, so `obj`'s
    /// address aliases a pre-floor version and must not enter `held` or escape a callback.
    clamped: bool,
    /// An open variable may already have a native assignment at `point`. The trail
    /// after the point alone cannot tell the next write-back which ones to publish.
    scan_open: bool,
}

impl<P: Clone> Version<P> {
    pub(super) fn context(&self) -> Ref<'_, lean::MetavarContext> {
        self.obj.as_ref().expect("a live synchronized context").borrow()
    }

    fn addr(&self) -> usize { self.context().addr() }

    /// Whether the version skips the engine's metavariable `j` (`declared`).
    fn skipped(&self, j: u32) -> bool {
        skipped(self.mvars, &self.declared, j)
    }

    /// The start of the assignment delta, or a request to check all open variables.
    fn write_point(&self) -> Option<&P> {
        if self.scan_open { None } else { self.point.as_ref() }
    }

    /// The version with a reference of its own to its context.
    fn retained(&self) -> Self {
        Version { obj: self.obj.clone(), point: self.point.clone(), seq: self.seq, mvars: self.mvars, open: self.open.clone(),
            lmvars: self.lmvars.clone(), lopen: self.lopen.clone(), depth: self.depth,
            declared: self.declared.clone(), renamed: self.renamed.clone(), clamped: self.clamped, scan_open: self.scan_open }
    }

    /// Give a clamped version a fresh `MetavarContext` identity before it escapes its callback.
    fn unclamped(mut self) -> Self {
        if self.clamped {
            if let Some(o) = &self.obj {
                self.obj = Some(o.borrow().copy_ctor());
            }
            self.clamped = false;
        }
        self
    }
}

/// Synchronization and compression record a new restore point without writing back
/// the caller's native assignments. Carry the need to scan across those points.
fn pending_writes<C: Core>(rt: &Rt<MetaHost<C>>, v: &Version<C::Point>) -> bool {
    let m = &rt.host.elab_ref().m;
    (v.open.len() != 0 || v.lopen.len() != 0)
        && rt.host.sync.scanned_revision != Some(m.assignment_revision())
        && !v.write_point().is_some_and(|p| m.assignments_unchanged(p))
}

/// Whether a version with `mvars` and `declared` skips the engine's metavariable `j`: one below `mvars` that its
/// context does not declare.
fn skipped(mvars: usize, declared: &IdSet, j: u32) -> bool {
    (j as usize) < mvars && !declared.contains(&j)
}

/// Contexts left by simp callbacks, ordered by depth. A rewrite attempt restores the context from before its
/// `withNewMCtxDepth`, so inner callbacks must leave the preceding outer context available.
struct Chain<P> {
    entries: Vec<CallbackVersion<P>>,
}

struct CallbackVersion<P> {
    version: Version<P>,
    undone: crate::meta::UndoneBelow,
    scope: Option<u64>,
}

impl<P> Default for Chain<P> {
    fn default() -> Self {
        Chain { entries: Vec::new() }
    }
}

impl<P> Chain<P> {
    fn push(&mut self, entry: CallbackVersion<P>) {
        while self.entries.last().is_some_and(|e| e.version.depth >= entry.version.depth) {
            self.entries.pop();
        }
        self.entries.push(entry);
    }

    /// A live ancestor of the engine's state. Distinct rewrite attempts can share a depth and trail position.
    fn newest<C: Core<Point = P>>(&mut self, m: &C) -> Option<&Version<P>> {
        let depth = m.mctx_depth() as usize;
        while let Some(entry) = self.entries.last() {
            let v = &entry.version;
            if v.depth <= depth && entry.scope.is_none_or(|id| m.has_native_mctx_scope(id))
                && v.point.as_ref().is_some_and(|p| m.grew_since(C::point_saved(p), &entry.undone))
            {
                break;
            }
            self.entries.pop();
        }
        self.entries.last().map(|e| &e.version)
    }
}

/// The contexts of a simp run or nested step. Its entry context stays live while callbacks add versions above it.
struct RunContext<P> {
    env: usize,
    base: usize,
    entry: Obj<lean::MetavarContext>,
    chain: Chain<P>,
    locals: Option<CallbackLocals>,
}

/// Only the local declarations are shared by callbacks. The argument and any
/// metavariables it exposes still belong to the individual call.
struct CallbackLocals {
    ctx: Ctx,
    revision: u64,
    source: u64,
    scope: Option<u64>,
    depth: u32,
    level_floor: u32,
    /// Keeps the projected version live in Sync. None if no local type or value mentions a metavariable.
    projection: Option<Obj<lean::MetavarContext>>,
}

/// Floor owned by an active native-to-Lean call: no restore, release or collection may go below
/// `index`, and no held version with `seq < watermark` may be restored while the call is active.
#[derive(Clone, Copy)]
struct CallFloor {
    index: usize,
    watermark: u64,
}

/// The enclosing native depth, level floor and floor-stack depth across a Lean callback.
pub(super) struct CallbackCheckpoint {
    depth: usize,
    native_depth: u32,
    native_level_floor: u32,
    seq: u64,
    floor_len: usize,
    caller_levels: LevelInputs,
}

/// A compressed `MetavarContext` built by `compress_unsynced` from a tracked context without
/// rolling back the engine. Retained only while Lean still holds `out`; if `sync_go` or `base_of`
/// later sees `out` (or a Lean-side extension of `out`), it restores `base`'s version and replays
/// the compressed reassignments onto the engine.
#[derive(Clone)]
struct CompressedAlias {
    seq: u64,
    out: Obj<lean::MetavarContext>,
    base: Obj<lean::MetavarContext>,
    exprs: Vec<(Obj<lean::Name>, Obj<lean::Expr>)>,
    levels: Vec<(Obj<lean::Name>, Obj<lean::Level>)>,
}

/// The synchronized contexts of a suspended Lean caller.
pub(super) struct FrameVersions<P> {
    inputs: LevelInputs,
    importing: Option<IdSet>,
    versions: Vec<Version<P>>,
    version_by_addr: FxHashMap<usize, smallvec::SmallVec<[usize; 1]>>,
    live_versions: Vec<usize>,
    held: FxHashMap<usize, Version<P>>,
    compressed: FxHashMap<usize, CompressedAlias>,
    level_extensions: FxHashMap<u64, LevelExtension>,
    depth: usize,
    base_floor: usize,
    base_watermark: u64,
    floors: Vec<CallFloor>,
}

/// Projections of local contexts for one command. Both directions own Lean objects:
/// the reverse index uses their addresses as keys, and prefixes share their declarations.
#[derive(Default)]
pub(super) struct LocalContexts {
    /// Last declaration matched by identity for each free variable. Its type and value
    /// retain term handles, so keep it only as long as the command's context projections.
    matched: FxHashMap<u32, Obj<lean::LocalDecl>>,
    /// Lean local contexts of engine contexts, and back by address (each holding its context, so that its `decls`
    /// slots, and so their addresses, stay its own).
    lctx_of: FxHashMap<u32, Obj<lean::LocalContext>>,
    ctx_of: FxHashMap<usize, (Obj<lean::LocalContext>, Ctx)>,
    /// The Lean local contexts of `ctx_of` by the address of their last `decls` slot.
    by_last_slot: FxHashMap<usize, Vec<usize>>,
    /// The variables engine contexts give IDs with several declarations: `(reset_gen, log_len, mapped)`.
    alternatives: FxHashMap<u32, (u64, usize, std::rc::Rc<Vec<(NameKey, u32)>>)>,
    /// Converted context prefixes, shared by their predecessor and immutable declaration ID.
    converted: Vec<Converted>,
    converted_step: FxHashMap<(Option<usize>, u32, crate::name::Name, crate::expr::BI), usize>,
    converted_ctx: FxHashMap<u32, Option<usize>>,
    insts_of: FxHashMap<u32, Obj<Array<lean::LocalInstance>>>,
    /// `ctx_of.len()` and `matched.len()` after the last mid-command sweep.
    collected_at: usize,
    matched_collected_at: usize,
}

/// Universe inputs of one native call. Conversions request declarations in first-use
/// order until write-back. A nested frame has its own requests, even when it borrows
/// its caller's metavariable context.
#[derive(Default)]
struct LevelInputs {
    ids: Vec<u32>,
    seen: FxHashSet<u32>,
}

impl LevelInputs {
    fn clear(&mut self) {
        self.ids.clear();
        self.seen.clear();
    }
}

pub struct Sync<C: Core> {
    inputs: LevelInputs,
    /// During synchronization, conversions read the incoming declarations.
    importing: Option<IdSet>,
    /// The last two-argument application of three plain, monomorphic constants. Its nodes own the key objects.
    pub(super) application: Option<([usize; 3], Obj<lean::Expr>)>,
    pub(super) postponed_cache: Option<(Obj, Vec<crate::meta::Postponed>)>,
    /// The contexts from the frame's base to the current one, in the order they were synchronized.
    /// Mutations must go through the version-index helpers (`push_version`, `remove_version`,
    /// `truncate_versions_drop`, `release_above`, `collect_versions`, `clear`) to keep
    /// `version_by_addr` and `live_versions` in sync.
    pub versions: Vec<Version<C::Point>>,
    /// Live `versions` indices by Lean `MetavarContext` address (ascending order; `.last()` matches `rposition`).
    version_by_addr: FxHashMap<usize, smallvec::SmallVec<[usize; 1]>>,
    /// Sorted indices into `versions` whose `obj` is `Some`.
    live_versions: Vec<usize>,
    /// The synchronized contexts off that path that Lean code still holds, by address.
    held: FxHashMap<usize, Version<C::Point>>,
    /// Unsynced path-compressed copies of tracked contexts, keyed by the compressed context's address.
    compressed: FxHashMap<usize, CompressedAlias>,
    /// Monotonic sequence number for `compressed` entries (newest-first search in `base_of`).
    alias_seq: u64,
    /// Next `compressed.len()` threshold at which entries unreferenced outside `compressed` are
    /// pruned. `DirectInstCache` also holds cached `out_mctx` objects (up to 8 slots × 2,048
    /// results), so live entries remain bounded by the cache's capacity plus contexts Lean holds.
    compressed_prune_at: usize,
    /// The native simp runs whose Lean callbacks run, innermost last.
    runs: Vec<RunContext<C::Point>>,
    /// The next version's `seq`.
    seq: u64,
    until_collection: usize,
    /// No declared, unassigned metavariable gained an assignment at this native revision.
    pub(super) scanned_revision: Option<u64>,
    /// The synchronized metavariable context depth (the engine's `restore` keeps the depth).
    pub depth: usize,
    expr_indices: DeclarationIndices,
    level_indices: DeclarationIndices,
    locals: LocalContexts,
    /// Context whose alternative bindings are currently installed in `Handles::fvar_of`: `(ctx, alts_gen, map_gen)`.
    active_ctx_alts: Option<(u32, u64, u64)>,
    /// Alternative mapping currently installed in `Handles::fvar_of`: `(mapped_rc, map_gen)`.
    active_rc_alts: Option<(std::rc::Rc<Vec<(NameKey, u32)>>, u64)>,
    /// IR functions building Lean's objects.
    pub f: Fns,
    /// The contexts a native simp tactic's callback frames left, which the next continues (`callback_context`).
    callbacks: Chain<C::Point>,
    /// By version (`Version::seq`), the universe metavariables the last write-back from it added ([`LevelExtension`]).
    level_extensions: FxHashMap<u64, LevelExtension>,
    /// The frame's entry floor (`0` or the projected entry version from `initial`) and its held-version seq watermark.
    base_floor: usize,
    base_watermark: u64,
    /// Floors owned by active in-frame native-to-Lean calls, innermost last.
    floors: Vec<CallFloor>,
}

/// A cached projection of a version's universe maps. Reuse requires the exact
/// ordered inputs as well as unchanged declarations and assignments. A later
/// callback can request a different subset of the same live universes.
struct LevelExtension {
    /// The addresses of the version's universe maps (`lDecls`, `lAssignment`) it extends.
    base: (usize, usize),
    l_decls: Obj<lean::PersistentHashMap<lean::LevelMVarId, Any>>,
    l_assignment: Obj<lean::PersistentHashMap<lean::LevelMVarId, lean::Level>>,
    lmvars: IdSet,
    lopen: IdSet,
    requested: usize,
    lcounter: usize,
    /// The universe metavariables it declares beyond the version's, with their depths.
    declared: Vec<(u32, u32)>,
    /// The assignments it wrote.
    assigned: Vec<(u32, crate::level::Level)>,
}

/// The addresses of context `m`'s universe maps (`lDecls`, `lAssignment`).
fn level_maps(m: Ref<lean::MetavarContext>) -> (usize, usize) {
    (m.l_decls().addr(), m.l_assignment().addr())
}

/// Lean gives a metavariable the index its context's counter has when it declares it
/// (`MetavarContext.addExprMVarDecl`), and the counter goes back with the context; Lean code tells the metavariables
/// a step made by their indices against the counter before it (`filterOldMVars`). Both a frame's base and its
/// write-back number native metavariables in creation order, past indices reserved by nested projections. A
/// declaration that a restore undid takes the index before the counter without moving it. Declarations already
/// numbered by a projection or imported from Lean keep their indices without advancing the counter again.
#[derive(Clone, Default)]
struct DeclarationIndices {
    /// The index of each native ID, `NO_INDEX` for one that has none. Tasks share these indices with the
    /// expressions they return, so restoring a task's context reuses the ID in its native expressions.
    by_id: Rc<RefCell<IdIndices>>,
    /// An isolated context's indices (`isolate`): it reads its caller's `by_id` and numbers the declarations that has
    /// no index here, so that the caller's numbering stays as if the isolated context had not run.
    own: Option<Rc<RefCell<OwnIndices>>>,
    /// Every native ID below has an index.
    reserved: usize,
    /// One past the largest index seen or reserved in the running task.
    next: usize,
    /// The numbering the last context isolated in this one gave its unreserved declarations.
    memo: IsolatedMemo,
}

const NO_INDEX: usize = usize::MAX;

/// `DeclarationIndices::by_id`, with the number of writes to it.
#[derive(Default)]
struct IdIndices {
    ids: Vec<usize>,
    writes: u64,
}

/// The numbering a context isolated in a caller gives the caller's declarations past its `reserved`, kept for the next
/// context it isolates (`DeclarationIndices::isolated`): it depends on the caller's `reserved`, `next`, `by_id` and own
/// layer (`key`) and on which declarations are undone, so the next one keeps it below the lowest ID whose undone status
/// changed since (`Undone::low_since`) and numbers on from there. A context is isolated for each message (a trace's
/// every node), and a long search between them makes declarations without reserving them.
#[derive(Default)]
struct IsolatedMemo(Option<MemoNumbering>);

struct MemoNumbering {
    /// The caller's `reserved` and `next`, the writes to its `by_id` and own layer, and the undone IDs' history its
    /// epoch counts in.
    key: (usize, usize, u64, u64, u64),
    /// The undone IDs' epoch it is numbered at.
    epoch: u64,
    /// The numbering, dense from the caller's `reserved`: the isolated contexts' layer under their own.
    layer: Rc<RefCell<OwnIndices>>,
    /// The counter after each ID of the numbering.
    counters: Vec<usize>,
}

/// A copy of the indices does not isolate contexts in the original's place.
impl Clone for IsolatedMemo {
    fn clone(&self) -> Self { IsolatedMemo(None) }
}

/// The index Lean's counter gives a declaration: one undone takes the index before `counter` and leaves it, a live
/// one the counter or `next` past it, and moves the counter past that.
fn number(counter: &mut usize, next: usize, undone: bool) -> usize {
    if undone {
        counter.saturating_sub(1)
    } else {
        let index = (*counter).max(next);
        *counter = index + 1;
        index
    }
}

/// An isolated context's own indices, layered on those of the isolated context it runs in (`parent`, read and not
/// copied: the parent is suspended while it runs): dense from `base`, its caller's `reserved` when it was isolated,
/// where it numbers the declarations its caller has not, and the few below that it sets itself. A context is isolated
/// for each message (a trace's every node), so making one costs no copy of its caller's numbering.
#[derive(Default)]
struct OwnIndices {
    parent: Option<Rc<RefCell<OwnIndices>>>,
    base: usize,
    dense: Vec<usize>,
    below: rustc_hash::FxHashMap<u32, usize>,
    /// The number of writes to it.
    writes: u64,
}

impl OwnIndices {
    fn get(&self, id: u32) -> Option<usize> {
        let index = match (id as usize).checked_sub(self.base) {
            Some(k) => self.dense.get(k).copied(),
            None => self.below.get(&id).copied(),
        };
        match index.filter(|&index| index != NO_INDEX) {
            Some(index) => Some(index),
            None => self.parent.as_ref().and_then(|parent| parent.borrow().get(id)),
        }
    }

    fn insert(&mut self, id: u32, index: usize) {
        self.writes += 1;
        match (id as usize).checked_sub(self.base) {
            Some(k) => {
                if self.dense.len() <= k { self.dense.resize(k + 1, NO_INDEX); }
                self.dense[k] = index;
            }
            None => { self.below.insert(id, index); }
        }
    }
}

impl DeclarationIndices {
    fn get(&self, id: u32) -> Option<usize> {
        if let Some(own) = &self.own && let Some(index) = own.borrow().get(id) { return Some(index); }
        self.by_id.borrow().ids.get(id as usize).copied().filter(|&index| index != NO_INDEX)
    }

    /// The indices of a context isolated in this one when `count` declarations exist, `undone` of them undone: this
    /// one's, which it reads, and its own past them, those up to `count` numbered as its `reserve` numbers them
    /// (through the memo) and reserved.
    fn isolated(&mut self, count: usize, undone: &crate::meta::Undone) -> Self {
        let layer = |parent: Option<Rc<RefCell<OwnIndices>>>, base: usize| Some(Rc::new(RefCell::new(OwnIndices { parent, base, ..Default::default() })));
        if count <= self.reserved {
            self.memo.0 = None;
            return DeclarationIndices { by_id: self.by_id.clone(), own: layer(self.own.clone(), self.reserved), reserved: self.reserved, next: self.next, memo: Default::default() };
        }
        let key = (self.reserved, self.next, self.by_id.borrow().writes, self.own.as_ref().map_or(0, |own| own.borrow().writes), undone.history());
        let mut memo = match self.memo.0.take() {
            // A layer an isolated context still holds stays as it is.
            Some(mut memo) if memo.key == key && Rc::strong_count(&memo.layer) == 1 => {
                let changed = undone.low_since(memo.epoch).map_or(usize::MAX, |low| (low as usize).saturating_sub(self.reserved));
                let keep = changed.min(count - self.reserved).min(memo.counters.len());
                memo.counters.truncate(keep);
                memo.layer.borrow_mut().dense.truncate(keep);
                memo
            }
            _ => MemoNumbering { key, epoch: 0, layer: layer(self.own.clone(), self.reserved).expect("a layer"), counters: Vec::new() },
        };
        memo.epoch = undone.epoch();
        {
            let by_id = self.by_id.borrow();
            let mut own = memo.layer.borrow_mut();
            let mut counter = memo.counters.last().copied().unwrap_or(self.next);
            for id in self.reserved + memo.counters.len()..count {
                if !(by_id.ids.get(id).is_some_and(|&index| index != NO_INDEX) || own.get(id as u32).is_some()) {
                    let index = number(&mut counter, self.next, undone.contains(id as u32));
                    own.insert(id as u32, index);
                }
                memo.counters.push(counter);
            }
        }
        let counter = memo.counters.last().copied().unwrap_or(self.next);
        let isolated = DeclarationIndices {
            by_id: self.by_id.clone(), own: layer(Some(memo.layer.clone()), count), reserved: count, next: self.next.max(counter), memo: Default::default(),
        };
        self.memo.0 = Some(memo);
        isolated
    }

    /// Number new native declarations in creation order and return the context's updated counter. Live declarations
    /// follow indices already reserved by nested projections, whose counters may be ahead of the caller's. An undone
    /// declaration takes the index before the context's counter and leaves it unchanged.
    fn starting_at(base: usize) -> Self {
        Self {
            by_id: Default::default(),
            own: (base > 0).then(|| Rc::new(RefCell::new(OwnIndices { parent: None, base, ..Default::default() }))),
            reserved: base,
            next: 0,
            memo: Default::default(),
        }
    }

    fn reserve(&mut self, count: usize, mut counter: usize, undone: impl Fn(u32) -> bool) -> usize {
        let from = self.reserved.min(count);
        if from == count {
            self.next = self.next.max(counter);
            return counter;
        }
        match &self.own {
            None => {
                let mut by_id = self.by_id.borrow_mut();
                by_id.writes += 1;
                if by_id.ids.len() < count { by_id.ids.resize(count, NO_INDEX); }
                for id in from..count {
                    if by_id.ids[id] != NO_INDEX { continue; }
                    by_id.ids[id] = number(&mut counter, self.next, undone(id as u32));
                }
            }
            Some(own) => {
                let by_id = self.by_id.borrow();
                let mut own = own.borrow_mut();
                for id in from..count {
                    if by_id.ids.get(id).is_some_and(|&index| index != NO_INDEX) || own.get(id as u32).is_some() { continue; }
                    let index = number(&mut counter, self.next, undone(id as u32));
                    own.insert(id as u32, index);
                }
            }
        }
        self.reserved = self.reserved.max(count);
        self.next = self.next.max(counter);
        counter
    }

    fn set(&mut self, id: u32, index: usize) {
        match &self.own {
            None => {
                let id = id as usize;
                let mut by_id = self.by_id.borrow_mut();
                by_id.writes += 1;
                if by_id.ids.len() <= id { by_id.ids.resize(id + 1, NO_INDEX); }
                by_id.ids[id] = index;
            }
            Some(own) => { own.borrow_mut().insert(id, index); }
        }
        self.next = self.next.max(index + 1);
    }

    /// The index of native metavariable `id` declared in a context whose counter is `counter`, which moves past it.
    fn declare(&mut self, id: u32, counter: &mut usize) -> usize {
        let index = self.get(id).expect("a native metavariable numbered when its step was written back");
        *counter = (*counter).max(index + 1);
        index
    }
}

/// A converted persistent context prefix.
struct Converted {
    lctx: Obj<lean::LocalContext>,
}

#[derive(Default, Clone, Copy)]
pub struct Fns {
    pub add_mvar_decl: u32,
    pub assign: u32,
    pub mk_local_decl: u32,
    pub mk_let_decl: u32,
    pub mk_aux_decl: u32,
    pub lctx_empty: u32,
    /// The empty `MetavarContext` (`default`), persistent: a base version is made without running Lean code, also in
    /// a switch between tasks.
    pub mctx_empty: Option<Ref<'static, lean::MetavarContext>>,
    pub phm_insert: u32,
    pub add_lmvar_decl: u32,
    pub assign_level: u32,
    pub beq_mvar: u32,
    pub hash_mvar: u32,
}

impl Fns {
    /// An owned reference to the persistent empty metavariable context.
    fn empty_mctx(self) -> Obj<lean::MetavarContext> {
        self.mctx_empty.expect("the empty metavariable context is initialized").to_owned()
    }
}

impl<C: Core> Sync<C> {
    /// Whether `m` is already the currently synchronized top `MetavarContext`, or a small
    /// monotonic declaration extension of it (normal forward tactic execution). Sibling or
    /// disjoint large contexts (e.g. Aesop proof extraction) return `false` so pure
    /// `instantiateMVars` queries read `m` directly without thrashing `versions`.
    pub(super) fn cheap_instantiate_sync(&self, m: Ref<'_, lean::MetavarContext>) -> bool {
        const IMPORT_LIMIT: usize = 64;
        let Some(last) = self.versions.last() else { return false };
        if last.addr() == m.addr() { return true; }
        let base = last.context();
        if base.decls().same(m.decls()) { return true; }
        if m.mvar_counter().small().is_some_and(|n| n < IMPORT_LIMIT) { return true; }
        if let (Some(a), Some(b)) = (base.mvar_counter().small(), m.mvar_counter().small())
            && b.saturating_sub(a) >= IMPORT_LIMIT
        {
            return false;
        }
        super::phm::phm_extension(base.decls(), m.decls(), &|x, y| x.eq(y), &|_| false, IMPORT_LIMIT, &mut 0)
    }

    /// Whether `addr` is tracked in `versions`, `held`, or `compressed`.
    pub(super) fn tracks_or_aliased(&self, addr: usize) -> bool {
        self.compressed.contains_key(&addr)
            || self.held.contains_key(&addr)
            || self.find_version_by_addr(addr).is_some()
    }
    /// A one-off reduction can cost more to synchronize than to run in Lean. Keep the
    /// engine for small contexts, saved versions and small extensions of its current
    /// declarations. This only predicts cost. Entry still synchronizes assignments.
    pub(super) fn cheap_whnf_sync(&self, m: Ref<'_, lean::MetavarContext>) -> bool {
        const IMPORT_LIMIT: usize = 128;
        if m.mvar_counter().small().is_some_and(|n| n < IMPORT_LIMIT) { return true; }
        let Some(last) = self.versions.last() else { return false };
        let base = last.context();
        if base.decls().same(m.decls()) || self.held.contains_key(&m.addr())
            || self.versions.iter().rev().skip(1).any(|v| v.obj.as_ref().is_some_and(|o| o.borrow().same(m)))
        {
            return true;
        }
        if let (Some(a), Some(b)) = (base.mvar_counter().small(), m.mvar_counter().small())
            && b.saturating_sub(a) >= IMPORT_LIMIT
        {
            return false;
        }
        super::phm::phm_extension(base.decls(), m.decls(), &|x, y| x.eq(y), &|_| false, IMPORT_LIMIT, &mut 0)
    }

    pub(super) fn memory_counts(&self) -> serde_json::Value {
        serde_json::json!({"versions": self.versions.len(), "heldVersions": self.held.len(), "localContexts": self.locals.lctx_of.len(),
            "convertedContexts": self.locals.converted.len(), "contextSteps": self.locals.converted_step.len(), "instanceArrays": self.locals.insts_of.len()})
    }
    pub fn new(f: Fns) -> Self {
        Sync {
            versions: Vec::new(),
            version_by_addr: FxHashMap::default(),
            live_versions: Vec::new(),
            held: FxHashMap::default(),
            compressed: FxHashMap::default(),
            alias_seq: 0,
            compressed_prune_at: 64,
            runs: Vec::new(),
            seq: 0,
            until_collection: 0,
            scanned_revision: None,
            depth: 0,
            expr_indices: Default::default(),
            level_indices: Default::default(),
            locals: LocalContexts::default(),
            active_ctx_alts: None,
            active_rc_alts: None,
            f,
            callbacks: Chain::default(),
            inputs: LevelInputs::default(),
            importing: None,
            application: None,
            postponed_cache: None,
            level_extensions: FxHashMap::default(),
            base_floor: 0,
            base_watermark: 0,
            floors: Vec::new(),
        }
    }

    pub(super) fn level_declared(&self, id: u32) -> bool {
        self.importing.as_ref().or_else(|| self.versions.last().map(|v| &v.lmvars)).is_some_and(|ids| ids.contains(&id))
    }

    pub(super) fn has_level_context(&self) -> bool {
        self.importing.is_some() || !self.versions.is_empty()
    }

    pub(super) fn expose_level(&mut self, id: u32) {
        if self.inputs.seen.insert(id) {
            self.inputs.ids.push(id);
        }
    }

    /// A fresh `Sync` for an isolated realization scope whose native mvar/lmvar IDs start at `(mvars, lmvars)`.
    pub(super) fn for_isolated_scope(f: Fns, mvars: usize, lmvars: usize) -> Self {
        let mut sync = Self::new(f);
        sync.expr_indices = DeclarationIndices::starting_at(mvars);
        sync.level_indices = DeclarationIndices::starting_at(lmvars);
        sync
    }
    /// The synchronization of a task starts with its creator's versions and their name bindings.
    /// Input conversions and pending declarations are local to the task.
    pub(super) fn fork(&self) -> Self {
        let mut s = Sync::new(self.f);
        let fork = |v: &Version<C::Point>| {
            let obj = if v.clamped { v.obj.as_ref().map(|o| o.borrow().copy_ctor()) } else { v.obj.clone() };
            Version { obj, point: v.point.clone(), seq: v.seq, mvars: v.mvars, open: v.open.clone(), lmvars: v.lmvars.clone(),
                lopen: v.lopen.clone(), depth: v.depth, declared: v.declared.clone(), renamed: v.renamed.clone(), clamped: false, scan_open: v.scan_open }
        };
        s.versions = self.versions.iter().map(fork).collect();
        s.rebuild_version_index();
        s.held = self.held.iter().map(|(&k, v)| (k, fork(v))).collect();
        let clamped_addrs: FxHashSet<usize> = self.versions.iter()
            .filter(|v| v.clamped)
            .filter_map(|v| v.obj.as_ref().map(|o| o.borrow().addr()))
            .collect();
        s.compressed = self.compressed.iter()
            .filter(|(_, a)| !clamped_addrs.contains(&a.base.borrow().addr()))
            .map(|(&k, v)| (k, v.clone()))
            .collect();
        s.alias_seq = self.alias_seq;
        s.compressed_prune_at = (s.compressed.len() * 2).max(64);
        s.seq = self.seq;
        s.until_collection = self.until_collection;
        s.depth = self.depth;
        s.expr_indices = self.expr_indices.clone();
        s.level_indices = self.level_indices.clone();
        s
    }

    /// A nested command builds local contexts independently. Keep the caller's
    /// projections for resumption without retaining those of completed commands.
    pub(super) fn suspend_command(&mut self) -> (FrameVersions<C::Point>, LocalContexts) {
        (self.suspend(), std::mem::take(&mut self.locals))
    }

    fn install_command(&mut self, (versions, locals): (FrameVersions<C::Point>, LocalContexts)) {
        self.install_frame(versions);
        self.locals = locals;
    }

    pub(super) fn suspend(&mut self) -> FrameVersions<C::Point> {
        self.scanned_revision = None;
        self.application = None;
        self.postponed_cache = None;
        FrameVersions {
            inputs: std::mem::take(&mut self.inputs),
            importing: self.importing.take(),
            versions: std::mem::take(&mut self.versions),
            version_by_addr: std::mem::take(&mut self.version_by_addr),
            live_versions: std::mem::take(&mut self.live_versions),
            held: std::mem::take(&mut self.held),
            compressed: std::mem::take(&mut self.compressed),
            level_extensions: std::mem::take(&mut self.level_extensions),
            depth: std::mem::take(&mut self.depth),
            base_floor: std::mem::take(&mut self.base_floor),
            base_watermark: std::mem::take(&mut self.base_watermark),
            floors: std::mem::take(&mut self.floors),
        }
    }

    fn install_frame(&mut self, caller: FrameVersions<C::Point>) {
        self.clear();
        self.inputs = caller.inputs;
        self.importing = caller.importing;
        self.versions = caller.versions;
        self.version_by_addr = caller.version_by_addr;
        self.live_versions = caller.live_versions;
        self.held = caller.held;
        self.compressed = caller.compressed;
        self.compressed_prune_at = (self.compressed.len() * 2).max(64);
        self.level_extensions = caller.level_extensions;
        self.depth = caller.depth;
        self.base_floor = caller.base_floor;
        self.base_watermark = caller.base_watermark;
        self.floors = caller.floors;
        // A nested frame scanned its own open metavariables. Recheck the caller's assignments.
        self.scanned_revision = None;
    }

    /// The reverse context map holds each Lean context it maps, which keeps its `decls` slots, and so their addresses,
    /// its own.
    fn cache_context(&mut self, lctx: Ref<'_, lean::LocalContext>, ctx: Ctx) {
        let address = lctx.addr();
        if self.locals.ctx_of.insert(address, (lctx.to_owned(), ctx)).is_some() { return; }
        if let Some(last) = pa_last(lctx.decls()) && !last.is_scalar() {
            self.locals.by_last_slot.entry(last.addr()).or_default().push(address);
        }
    }

    /// The longest prefix of Lean's `decls` slots `slots` that are the slots of a converted Lean context: its length
    /// and engine context.
    fn converted_prefix(&self, slots: &[Ref<'_, Opt<lean::LocalDecl>>]) -> Option<(usize, Ctx)> {
        for k in (1..=slots.len()).rev() {
            let Some(ls) = self.locals.by_last_slot.get(&slots[k - 1].addr()) else { continue };
            if let Some(l) = ls.iter().rev().find(|l| pa_is(self.locals.ctx_of[l].0.borrow().decls(), &slots[..k])) {
                return Some((k, self.locals.ctx_of[l].1));
            }
        }
        None
    }
    /// The active floor index and held-version sequence watermark.
    fn floor(&self) -> (usize, u64) {
        match self.floors.last() {
            Some(&f) => (f.index, f.watermark),
            None => (self.base_floor, self.base_watermark),
        }
    }

    /// Drop every version.
    pub(super) fn clear(&mut self) {
        self.inputs.clear();
        self.importing = None;
        self.application = None;
        self.postponed_cache = None;
        self.versions.clear();
        self.version_by_addr.clear();
        self.live_versions.clear();
        self.held.clear();
        self.compressed.clear();
        self.compressed_prune_at = 64;
        self.level_extensions.clear();
        self.base_floor = 0;
        self.base_watermark = 0;
        self.floors.clear();
    }

    fn index_version(&mut self, idx: usize, addr: usize) {
        self.version_by_addr.entry(addr).or_default().push(idx);
        self.live_versions.push(idx);
    }

    fn unindex_addr_map(
        version_by_addr: &mut FxHashMap<usize, smallvec::SmallVec<[usize; 1]>>,
        addr: usize,
        idx: usize,
    ) {
        if let Some(idxs) = version_by_addr.get_mut(&addr) {
            if let Some(pos) = idxs.iter().rposition(|&i| i == idx) {
                idxs.remove(pos);
            }
            if idxs.is_empty() {
                version_by_addr.remove(&addr);
            }
        }
    }

    fn unindex_addr(&mut self, addr: usize, idx: usize) {
        Self::unindex_addr_map(&mut self.version_by_addr, addr, idx);
    }

    fn rebuild_version_index(&mut self) {
        self.version_by_addr.clear();
        self.live_versions.clear();
        for (i, v) in self.versions.iter().enumerate() {
            if let Some(o) = &v.obj {
                self.version_by_addr.entry(o.borrow().addr()).or_default().push(i);
                self.live_versions.push(i);
            }
        }
    }

    fn push_version(&mut self, v: Version<C::Point>) {
        let idx = self.versions.len();
        let addr = v.obj.as_ref().map(|o| o.borrow().addr());
        self.versions.push(v);
        if let Some(addr) = addr {
            self.index_version(idx, addr);
        }
    }

    /// Remove `versions[idx]` and rebuild the index; only called from `callback_context`
    /// (at most once per callback frame, where `versions` is small).
    fn remove_version(&mut self, idx: usize) {
        self.versions.remove(idx);
        self.rebuild_version_index();
    }

    fn truncate_versions_drop(&mut self, n: usize) {
        while self.live_versions.last().is_some_and(|&idx| idx >= n) {
            let idx = self.live_versions.pop().unwrap();
            if let Some(o) = &self.versions[idx].obj {
                let addr = o.borrow().addr();
                self.unindex_addr(addr, idx);
            }
        }
        self.versions.truncate(n);
    }

    fn find_version_by_addr(&self, addr: usize) -> Option<usize> {
        self.version_by_addr.get(&addr).and_then(|idxs| idxs.last().copied())
    }

    /// Leave the versions after the first `n`: those Lean code still holds stay restorable.
    fn release_above(&mut self, n: usize) {
        assert!(self.floors.last().is_none_or(|f| n > f.index), "cannot release an active call floor");
        self.scanned_revision = None;
        while self.live_versions.last().is_some_and(|&idx| idx >= n) {
            self.live_versions.pop();
        }
        for (offset, v) in self.versions.drain(n..).enumerate() {
            let idx = n + offset;
            if let Some(o) = &v.obj {
                let addr = o.borrow().addr();
                Self::unindex_addr_map(&mut self.version_by_addr, addr, idx);
                if !v.clamped && held(o.borrow().erase()) {
                    let other = self.held.insert(addr, v);
                    debug_assert!(other.is_none(), "a context is one version");
                } else {
                    self.level_extensions.remove(&v.seq);
                }
            } else {
                self.level_extensions.remove(&v.seq);
            }
        }
    }

    /// A callback's cache and its Lean state cell may each be the last reader of
    /// a retired projection. Release its save point as soon as both let go.
    fn release_held(&mut self, addr: usize) {
        if let Some(v) = self.held.get(&addr) && !held(v.context().erase()) {
            self.level_extensions.remove(&v.seq);
            self.held.remove(&addr);
        }
    }

    fn release_projection(&mut self, i: usize) {
        if let Some(p) = self.runs[i].locals.take().and_then(|l| l.projection) {
            let addr = p.borrow().addr();
            drop(p);
            self.release_held(addr);
        }
    }

    /// Put the context a callback left back on the path. The engine already extends it.
    fn continue_version(&mut self, v: Version<C::Point>) -> bool {
        let v = v.unclamped();
        if self.versions.last().is_some_and(|last| last.addr() == v.addr()) {
            return false;
        }
        if self.held.get(&v.addr()).is_some_and(|h| h.seq == v.seq) {
            self.held.remove(&v.addr());
        }
        self.push_version(v);
        self.scanned_revision = None;
        true
    }

    fn record(&mut self, mut version: Version<C::Point>) {
        debug_assert!(version.declared.iter().all(|j| (j as usize) < version.mvars), "a version declares only metavariables below its count");
        version.seq = self.seq;
        self.seq += 1;
        self.push_version(version);
        if self.until_collection == 0 {
            self.collect_versions();
            self.until_collection = self.versions.len().max(4096);
        }
        self.until_collection -= 1;
    }

    /// Keep the base, current context, active call floors, and contexts Lean can still restore.
    fn collect_versions(&mut self) {
        self.compressed.retain(|_, a| held(a.out.borrow().erase()));
        self.compressed_prune_at = (self.compressed.len() * 2).max(64);
        let last = self.versions.len().saturating_sub(1);
        let base_floor = self.base_floor;
        let floors = &self.floors;
        let mut dead: smallvec::SmallVec<[(usize, usize); 16]> = smallvec::SmallVec::new();
        for &idx in &self.live_versions {
            if idx == 0 || idx >= last || idx == base_floor || floors.iter().any(|f| f.index == idx) { continue; }
            let v = &mut self.versions[idx];
            let Some(o) = v.obj.as_ref() else { continue };
            if held(o.borrow().erase()) { continue; }
            let addr = o.borrow().addr();
            self.level_extensions.remove(&v.seq);
            v.obj = None;
            v.point = None;
            v.open = IdSet::default();
            v.lmvars = IdSet::default();
            v.lopen = IdSet::default();
            v.declared = IdSet::default();
            dead.push((addr, idx));
        }
        if !dead.is_empty() {
            for (addr, idx) in dead {
                self.unindex_addr(addr, idx);
            }
            self.live_versions.retain(|&idx| self.versions[idx].obj.is_some());
        }
        let extensions = &mut self.level_extensions;
        self.held.retain(|_, v| {
            let kept = held(v.context().erase());
            if !kept { extensions.remove(&v.seq); }
            kept
        });
    }

    /// Sweep unreferenced Lean-side local-context caches once they have doubled since the last sweep.
    fn maybe_collect_locals(&mut self) {
        let threshold = self.locals.collected_at.saturating_mul(2).max(4096);
        let matched_threshold = self.locals.matched_collected_at.saturating_mul(2).max(16384);
        if self.locals.ctx_of.len() >= threshold || self.locals.matched.len() >= matched_threshold {
            self.collect_locals();
        }
    }

    /// Release unreferenced Lean `LocalContext` entries from `ctx_of` / `by_last_slot` and unreferenced
    /// `LocalDecl` values from `matched` when nothing outside those maps (nor `lctx_of` / `converted`)
    /// holds them. Direct address lookups in `ctx_of` and pointer-identity matches on `matched` values
    /// cannot miss once sole-referenced (a dropped `by_last_slot` prefix falls back to ordinary
    /// conversion), while engine-keyed caches (`lctx_of`, `converted`, `insts_of`) stay hot.
    fn collect_locals(&mut self) {
        // Drop unreferenced metavariable contexts first so dead `MetavarDecl.lctx` fields release their references.
        self.collect_versions();
        self.locals.ctx_of.retain(|_, (l, _)| !l.borrow().erase().is_sole_reference());
        let ctx_of = &self.locals.ctx_of;
        self.locals.by_last_slot.retain(|_, addrs| {
            addrs.retain(|a| ctx_of.contains_key(a));
            !addrs.is_empty()
        });
        // Sweep `matched` last so declarations freed by dropping dead `ctx_of` entries above are reclaimed too.
        self.locals.matched.retain(|_, d| !d.borrow().erase().is_sole_reference());

        fn shrink_map<K: Eq + std::hash::Hash, V>(m: &mut FxHashMap<K, V>) {
            let floor = m.len().max(1024);
            if m.capacity() > floor.saturating_mul(4) {
                m.shrink_to(floor);
            }
        }
        shrink_map(&mut self.locals.ctx_of);
        shrink_map(&mut self.locals.by_last_slot);
        shrink_map(&mut self.locals.matched);

        self.locals.collected_at = self.locals.ctx_of.len();
        self.locals.matched_collected_at = self.locals.matched.len();
    }

    /// Forget everything of the declaration.
    pub fn end_declaration(&mut self) {
        debug_assert!(self.runs.is_empty(), "a native simp run's callback context outlives its run");
        debug_assert!(self.floors.is_empty(), "an active callback floor outlives its declaration");
        self.expr_indices = Default::default();
        self.level_indices = Default::default();
        self.scanned_revision = None;
        self.until_collection = 0;
        self.clear();
        crate::shared::clear_vec(&mut self.versions);
        crate::shared::clear_map(&mut self.held);
        crate::shared::clear_map(&mut self.compressed);
        crate::shared::clear_vec(&mut self.inputs.ids);
        crate::shared::clear_set(&mut self.inputs.seen);
        crate::shared::clear_map(&mut self.locals.matched);
        crate::shared::clear_map(&mut self.locals.lctx_of);
        crate::shared::clear_vec(&mut self.locals.converted);
        crate::shared::clear_map(&mut self.locals.converted_step);
        crate::shared::clear_map(&mut self.locals.converted_ctx);
        crate::shared::clear_map(&mut self.locals.insts_of);
        crate::shared::clear_map(&mut self.locals.ctx_of);
        crate::shared::clear_map(&mut self.locals.by_last_slot);
        crate::shared::clear_map(&mut self.locals.alternatives);
        self.locals.collected_at = 0;
        self.locals.matched_collected_at = 0;
        self.active_ctx_alts = None;
        self.active_rc_alts = None;
        self.callbacks.entries.clear();
    }
}

/// A natural number read through a view, as a machine integer, or the trap `message` when it is too large.
fn nat_of<T: TryFrom<u64>>(n: Ref<'_, lean_rt::view::Nat>, message: &str) -> R<T> {
    n.to_machine().ok_or_else(|| lean_rt::interp::Trap(message.into()))
}

/// Whether Lean code holds the context `obj` besides the version's reference.
pub(super) fn held(obj: Ref<'_>) -> bool {
    !obj.is_scalar() && !obj.is_sole_reference()
}

fn kind_byte(k: MKind) -> u64 {
    match k {
        MKind::Natural => 0,
        MKind::Synthetic => 1,
        MKind::SyntheticOpaque => 2,
    }
}
fn kind_of(b: u8) -> MKind {
    match b {
        0 => MKind::Natural,
        1 => MKind::Synthetic,
        _ => MKind::SyntheticOpaque,
    }
}

fn append_local<C: Core>(
    rt: &mut Rt<MetaHost<C>>, l: Obj<lean::LocalContext>, x: u32, name: crate::name::Name, local_bi: crate::expr::BI,
) -> R<Obj<lean::LocalContext>> {
    let d = rt.elab().m.fdecl(x).clone();
    let id = fvar_name(&mut rt.host, x);
    let un = super::syntax::lean_name_owned(&mut rt.host, name);
    let ty = super::handles::term(&mut rt.host, d.ty);
    let bi = match local_bi {
        crate::expr::BI::Default => 0,
        crate::expr::BI::Implicit => 1,
        crate::expr::BI::StrictImplicit => 2,
        crate::expr::BI::Inst => 3,
    };
    // A recursive declaration's own local (`withAuxDecl`): `LocalDeclKind.auxDecl`, with its full name.
    Ok(match (d.val, d.kind) {
        (None, crate::meta::LocalKind::AuxDecl(Some(full))) => {
            let full = super::syntax::lean_name_owned(&mut rt.host, full);
            lean_rt::calls::lctx_mk_aux_decl(rt, l, id, un, ty, full)?
        }
        (None, kind) => lctx_mk_local_decl(l, id, un, ty, bi, kind.lean_index() as u8),
        (Some(v), kind) => {
            let v = super::handles::term(&mut rt.host, v);
            lctx_mk_let_decl(l, id, un, ty, v, d.nondep, kind.lean_index() as u8)
        }
    })
}

fn local_instance<C: Core>(rt: &mut Rt<MetaHost<C>>, x: u32) -> Option<Obj<lean::LocalInstance>> {
    let cls = rt.elab().m.fdecl(x).inst_class?;
    let fv = rt.elab().m.st().fvar(x);
    Some(Obj::<lean::LocalInstance>::new(super::syntax::lean_name_owned(&mut rt.host, cls), super::handles::term(&mut rt.host, fv)))
}

/// A reduction can import just the variables its argument reaches. Preserve the
/// caller's complete reader for printing, extending it by the telescope that
/// was open at the throw. A separate native context has its own declarations.
pub(super) fn diagnostic_reader<C: Core>(
    rt: &mut Rt<MetaHost<C>>, caller: Ref<'_, lean::MetaContext>, entry: Ctx, local: Ctx,
) -> R<Obj<lean::MetaContext>> {
    if local == entry {
        return Ok(caller.to_owned());
    }
    let mut ctx = caller.to_owned().into_mut();
    let mut suffix = Vec::new();
    let mut c = local;
    while c != entry {
        let Some((parent, x)) = rt.elab().m.ctx_tail(c) else {
            ctx.set_lctx(lean_lctx(rt, local)?);
            ctx.set_local_instances(lean_insts(rt, local)?);
            return Ok(ctx.into_obj());
        };
        suffix.push((c, x));
        c = parent;
    }
    let mut lctx = caller.lctx().to_owned();
    for &(c, x) in suffix.iter().rev() {
        let name = rt.elab().m.local_name(c, x);
        let bi = rt.elab().m.local_bi(c, x);
        lctx = append_local(rt, lctx, x, name, bi)?;
    }
    let mut insts = caller.local_instances().to_owned();
    let instances = rt.elab().m.ctx_insts(local);
    let added = instances.iter().position(|&x| rt.elab().m.local_index(entry, x).is_some()).unwrap_or(instances.len());
    for &x in instances[..added].iter().rev() {
        if let Some(inst) = local_instance(rt, x) {
            insts = insts.push(inst);
        }
    }
    ctx.set_lctx(lctx);
    ctx.set_local_instances(insts);
    Ok(ctx.into_obj())
}

/// The Lean `LocalContext` of engine context `c`, owned independently of the cache.
pub fn lean_lctx<C: Core>(rt: &mut Rt<MetaHost<C>>, c: Ctx) -> R<Obj<lean::LocalContext>> {
    if let Some(l) = rt.host.sync.locals.lctx_of.get(&c.0) {
        return Ok(l.clone());
    }
    let mut suffix = Vec::new();
    let mut prefix = c;
    while !rt.host.sync.locals.converted_ctx.contains_key(&prefix.0) {
        let Some((prev, x)) = rt.elab().m.ctx_tail(prefix) else { break; };
        suffix.push((prefix, x));
        prefix = prev;
    }
    let mut prev = rt.host.sync.locals.converted_ctx.get(&prefix.0).copied().flatten();
    let mut l = match prev {
        Some(e) => rt.host.sync.locals.converted[e].lctx.clone(),
        None => rt.host.empty_lctx.get_or_insert_with(lctx_empty_obj).clone(),
    };
    for (ctx, x) in suffix.into_iter().rev() {
        // The variable's user name in this context (`LocalDecl.userName`).
        let name = rt.elab().m.local_name(ctx, x);
        // And its binder info in this context (`LocalDecl.binderInfo`).
        let local_bi = rt.elab().m.local_bi(ctx, x);
        if let Some(&e) = rt.host.sync.locals.converted_step.get(&(prev, x, name, local_bi)) {
            l = rt.host.sync.locals.converted[e].lctx.clone();
            prev = Some(e);
            rt.host.sync.locals.converted_ctx.insert(ctx.0, prev);
            continue;
        }
        l = append_local(rt, l, x, name, local_bi)?;
        let e = rt.host.sync.locals.converted.len();
        rt.host.sync.locals.converted.push(Converted { lctx: l.clone() });
        rt.host.sync.locals.converted_step.insert((prev, x, name, local_bi), e);
        prev = Some(e);
        rt.host.sync.locals.converted_ctx.insert(ctx.0, prev);
    }
    rt.host.sync.locals.lctx_of.insert(c.0, l.clone());
    if !rt.elab().m.is_custom_inst_ctx(c) {
        rt.host.sync.cache_context(l.borrow(), c);
    }
    Ok(l)
}

/// The Lean `LocalInstances` of engine context `c`, with its own reference.
pub fn lean_insts<C: Core>(rt: &mut Rt<MetaHost<C>>, c: Ctx) -> R<Obj<Array<lean::LocalInstance>>> {
    if let Some(a) = rt.host.sync.locals.insts_of.get(&c.0) {
        return Ok(a.clone());
    }
    let mut xs = rt.elab().m.ctx_insts(c);
    xs.reverse();
    let mut v = Vec::new();
    for x in xs {
        if let Some(inst) = local_instance(rt, x) {
            v.push(inst);
        }
    }
    let a = Obj::<Array<lean::LocalInstance>>::array_of(v.into_iter());
    rt.host.sync.locals.insts_of.insert(c.0, a.clone());
    Ok(a)
}

const PA_INIT_SHIFT: usize = 5;
const PA_BRANCHING: usize = 32;

/// An empty `Lean.PersistentArray`, matching `PersistentArray.empty`.
pub(super) fn pa_empty<T>() -> Obj<PersistentArray<T>> {
    Obj::<PersistentArray<T>>::new(
        Obj::<PersistentArrayNode<T>>::node(Obj::empty()),
        Obj::empty(),
        Obj::small(0),
        PA_INIT_SHIFT,
        Obj::small(0),
    )
}

fn pa_mk_new_path<T>(shift: usize, a: Obj<Array<T>>) -> Obj<PersistentArrayNode<T>> {
    if shift == 0 {
        Obj::<PersistentArrayNode<T>>::leaf(a)
    } else {
        let child = pa_mk_new_path(shift - PA_INIT_SHIFT, a);
        Obj::<PersistentArrayNode<T>>::node(Obj::array_of([child].into_iter()))
    }
}

fn pa_insert_new_leaf<T>(
    root: Obj<PersistentArrayNode<T>>, i: usize, shift: usize, a: Obj<Array<T>>,
) -> Obj<PersistentArrayNode<T>> {
    match root.into_mut() {
        PersistentArrayNodeMut::Node(mut n) => {
            if i < PA_BRANCHING {
                n.update_cs(|cs| cs.push(Obj::<PersistentArrayNode<T>>::leaf(a)));
            } else {
                let j = i >> shift;
                let rem = i & ((1usize << shift) - 1);
                let next_shift = shift - PA_INIT_SHIFT;
                n.update_cs(|mut cs| {
                    if j < cs.borrow().len() {
                        cs.update(j, |c| pa_insert_new_leaf(c, rem, next_shift, a));
                        cs
                    } else {
                        cs.push(pa_mk_new_path(next_shift, a))
                    }
                });
            }
            n.into_obj()
        }
        PersistentArrayNodeMut::Leaf(l) => l.into_obj(),
    }
}

/// `PersistentArray.push`, preserving Lean's exact radix-32 tree shape and tail invariants.
pub(super) fn pa_push<T>(pa: Obj<PersistentArray<T>>, a: Obj<T>) -> Obj<PersistentArray<T>> {
    let old_size = pa.borrow().size().to_machine::<usize>().expect("PersistentArray size");
    let new_size = old_size + 1;
    let mut pa = pa.into_mut();
    let mut tail = pa.replace_tail(Obj::empty());
    tail = tail.push(a);
    pa.set_size(Obj::small(new_size));
    if tail.borrow().len() < PA_BRANCHING || old_size >= (usize::MAX / 8) {
        pa.set_tail(tail);
        return pa.into_obj();
    }
    let shift = pa.get().shift();
    let cap = 1usize.checked_shl((shift + PA_INIT_SHIFT) as u32).unwrap_or(usize::MAX);
    if new_size <= cap {
        pa.update_root(|root| pa_insert_new_leaf(root, new_size - 1, shift, tail));
        pa.set_tail(Obj::empty());
        pa.set_tail_off(Obj::small(new_size));
    } else {
        let old_root = pa.replace_root(Obj::<PersistentArrayNode<T>>::node(Obj::empty()));
        let new_branch = pa_mk_new_path(shift, tail);
        pa.set_root(Obj::<PersistentArrayNode<T>>::node(Obj::array_of([old_root, new_branch].into_iter())));
        pa.set_tail(Obj::empty());
        pa.set_shift(shift + PA_INIT_SHIFT);
        pa.set_tail_off(Obj::small(new_size));
    }
    pa.into_obj()
}

/// `Array.toPArray'` directly from a `Vec`, avoiding per-element pushes when `< 32` elements.
pub(super) fn pa_from_vec<T>(xs: Vec<Obj<T>>) -> Obj<PersistentArray<T>> {
    let n = xs.len();
    if n < PA_BRANCHING {
        return Obj::<PersistentArray<T>>::new(
            Obj::<PersistentArrayNode<T>>::node(Obj::empty()),
            Obj::array_of(xs.into_iter()),
            Obj::small(n),
            PA_INIT_SHIFT,
            Obj::small(0),
        );
    }
    let mut pa = pa_empty();
    for x in xs {
        pa = pa_push(pa, x);
    }
    pa
}

/// `PersistentArray.map` over a borrowed array, sharing unchanged subtrees by pointer identity.
pub(super) fn pa_map_ref<T, E>(
    pa: Ref<'_, PersistentArray<T>>,
    f: &mut impl FnMut(Ref<'_, T>) -> Result<Obj<T>, E>,
) -> Result<Obj<PersistentArray<T>>, E> {
    fn map_array<T, E>(
        a: Ref<'_, Array<T>>,
        f: &mut impl FnMut(Ref<'_, T>) -> Result<Obj<T>, E>,
    ) -> Result<Option<Obj<Array<T>>>, E> {
        let len = a.len();
        if len == 0 {
            return Ok(None);
        }
        let mut out: Option<Vec<Obj<T>>> = None;
        for (i, elem) in a.iter().enumerate() {
            let mapped = f(elem)?;
            if let Some(ref mut v) = out {
                v.push(mapped);
            } else if !mapped.borrow().same(elem) {
                let mut v = Vec::with_capacity(len);
                for prev in a.iter().take(i) {
                    v.push(prev.to_owned());
                }
                v.push(mapped);
                out = Some(v);
            }
        }
        Ok(out.map(|v| Obj::array_of(v.into_iter())))
    }
    fn map_node<T, E>(
        n: Ref<'_, PersistentArrayNode<T>>,
        f: &mut impl FnMut(Ref<'_, T>) -> Result<Obj<T>, E>,
    ) -> Result<Option<Obj<PersistentArrayNode<T>>>, E> {
        match n.view() {
            PersistentArrayNodeView::Leaf(l) => Ok(map_array(l.vs(), f)?.map(Obj::<PersistentArrayNode<T>>::leaf)),
            PersistentArrayNodeView::Node(inner) => {
                let cs = inner.cs();
                let len = cs.len();
                if len == 0 {
                    return Ok(None);
                }
                let mut out: Option<Vec<Obj<PersistentArrayNode<T>>>> = None;
                for (i, c) in cs.iter().enumerate() {
                    let mapped = map_node(c, f)?;
                    if let Some(ref mut v) = out {
                        v.push(mapped.unwrap_or_else(|| c.to_owned()));
                    } else if let Some(new_c) = mapped {
                        let mut v = Vec::with_capacity(len);
                        for prev in cs.iter().take(i) {
                            v.push(prev.to_owned());
                        }
                        v.push(new_c);
                        out = Some(v);
                    }
                }
                Ok(out.map(|v| Obj::<PersistentArrayNode<T>>::node(Obj::array_of(v.into_iter()))))
            }
        }
    }
    let new_root = map_node(pa.root(), f)?;
    let new_tail = map_array(pa.tail(), f)?;
    if new_root.is_none() && new_tail.is_none() {
        return Ok(pa.to_owned());
    }
    Ok(Obj::<PersistentArray<T>>::new(
        new_root.unwrap_or_else(|| pa.root().to_owned()),
        new_tail.unwrap_or_else(|| pa.tail().to_owned()),
        pa.size().to_owned(),
        pa.shift(),
        pa.tail_off().to_owned(),
    ))
}

struct FVarKeys;
impl super::phm::Keys<lean::FVarId> for FVarKeys {
    type Error = std::convert::Infallible;
    fn hash(&mut self, key: Ref<lean::FVarId>) -> Result<u64, Self::Error> {
        Ok(lean_rt::name::mix_hash(0, key.hash()))
    }
    fn equal(&mut self, a: Ref<lean::FVarId>, b: Ref<lean::FVarId>) -> Result<bool, Self::Error> {
        Ok(lean_rt::name::eq(a, b))
    }
}

/// Insert `(id, val)` into a `PersistentHashMap MVarId V`.
pub(super) fn mvar_phm_insert<V>(
    map: Obj<lean::PersistentHashMap<lean::MVarId, V>>, id: Obj<lean::MVarId>, val: Obj<V>,
) -> Obj<lean::PersistentHashMap<lean::MVarId, V>> {
    insert_map(map, IdKeys, id, val)
}

/// An empty `Lean.LocalContext`.
pub(super) fn lctx_empty_obj() -> Obj<lean::LocalContext> {
    let entries = Obj::array_of((0..32).map(|_| Obj::<lean::PhmEntry<lean::FVarId, lean::LocalDecl, PhmNode<lean::FVarId, lean::LocalDecl>>>::null()));
    let map = Obj::<PhmNode<lean::FVarId, lean::LocalDecl>>::entries(entries);
    Obj::<lean::LocalContext>::new(map, pa_empty(), Obj::<lean::TreeImpl<lean::FVarId, lean::Name>>::leaf())
}

/// Append a `LocalDecl` (whose index already equals `lctx.decls.size`) to `lctx`.
pub(super) fn lctx_add_decl(
    lctx: Obj<lean::LocalContext>, fvar_id: Obj<lean::FVarId>, decl: Obj<lean::LocalDecl>,
) -> Obj<lean::LocalContext> {
    let slot = Obj::some(decl.clone());
    lctx_push_slot(lctx, fvar_id, decl, slot)
}

/// Extend a second branch with the same declaration and array slot as the first.
pub(super) fn lctx_reuse_slot(lctx: Obj<lean::LocalContext>, slot: Obj<Opt<lean::LocalDecl>>) -> Obj<lean::LocalContext> {
    let decl = slot.borrow().get().expect("a converted declaration").to_owned();
    let id = decl_parts(decl.borrow()).id.to_owned();
    lctx_push_slot(lctx, id, decl, slot)
}

fn lctx_push_slot(
    lctx: Obj<lean::LocalContext>, fvar_id: Obj<lean::FVarId>, decl: Obj<lean::LocalDecl>, slot: Obj<Opt<lean::LocalDecl>>,
) -> Obj<lean::LocalContext> {
    let hash = lean_rt::name::mix_hash(0, fvar_id.borrow().hash());
    let mut lctx = lctx.into_mut();
    lctx.update_fvar_id_to_decl(|map| {
        let Ok(map) = super::phm::phm_insert(&mut FVarKeys, map, hash, 1, fvar_id, decl);
        map
    });
    lctx.update_decls(|decls| pa_push(decls, slot));
    lctx.into_obj()
}

/// `Lean.LocalContext.mkLocalDecl` in Rust.
pub(super) fn lctx_mk_local_decl(
    lctx: Obj<lean::LocalContext>, fvar_id: Obj<lean::FVarId>, user_name: Obj<lean::Name>, ty: Obj<lean::Expr>, bi: u8, kind: u8,
) -> Obj<lean::LocalContext> {
    let idx = lctx.borrow().decls().size().to_owned();
    let decl = Obj::<lean::LocalDecl>::cdecl(idx, fvar_id.clone(), user_name, ty, bi, kind);
    lctx_add_decl(lctx, fvar_id, decl)
}

/// `Lean.LocalContext.mkLetDecl` in Rust.
pub(super) fn lctx_mk_let_decl(
    lctx: Obj<lean::LocalContext>, fvar_id: Obj<lean::FVarId>, user_name: Obj<lean::Name>, ty: Obj<lean::Expr>, value: Obj<lean::Expr>, nondep: bool, kind: u8,
) -> Obj<lean::LocalContext> {
    let idx = lctx.borrow().decls().size().to_owned();
    let decl = Obj::<lean::LocalDecl>::ldecl(idx, fvar_id.clone(), user_name, ty, value, nondep, kind);
    lctx_add_decl(lctx, fvar_id, decl)
}

/// The elements of a `PersistentArray`, in order.
pub(super) fn pa_elems<'a, T>(pa: Ref<'a, PersistentArray<T>>, out: &mut Vec<Ref<'a, T>>) {
    fn node<'a, T>(n: Ref<'a, PersistentArrayNode<T>>, out: &mut Vec<Ref<'a, T>>) {
        match n.view() {
            PersistentArrayNodeView::Node(n) => n.cs().iter().for_each(|c| node(c, out)),
            PersistentArrayNodeView::Leaf(n) => out.extend(n.vs().iter()),
        }
    }
    node(pa.root(), out);
    out.extend(pa.tail().iter());
}

/// The last element of a `PersistentArray`.
pub(super) fn pa_last<T>(pa: Ref<'_, PersistentArray<T>>) -> Option<Ref<'_, T>> {
    if let Some(x) = pa.tail().iter().next_back() {
        return Some(x);
    }
    let mut n = pa.root();
    loop {
        match n.view() {
            PersistentArrayNodeView::Node(c) => n = c.cs().iter().next_back()?,
            PersistentArrayNodeView::Leaf(l) => return l.vs().iter().next_back(),
        }
    }
}

/// Whether the elements of a `PersistentArray` are `xs`, by address.
fn pa_is<T>(pa: Ref<'_, PersistentArray<T>>, xs: &[Ref<'_, T>]) -> bool {
    fn node<T>(n: Ref<'_, PersistentArrayNode<T>>, xs: &[Ref<'_, T>], i: &mut usize) -> bool {
        match n.view() {
            PersistentArrayNodeView::Node(n) => n.cs().iter().all(|c| node(c, xs, i)),
            PersistentArrayNodeView::Leaf(n) => n.vs().iter().all(|x| {
                let ok = xs.get(*i).is_some_and(|y| y.same(x));
                *i += 1;
                ok
            }),
        }
    }
    if pa.size().small() != Some(xs.len()) { return false; }
    let mut i = 0;
    node(pa.root(), xs, &mut i) && pa.tail().iter().all(|x| { let ok = xs.get(i).is_some_and(|y| y.same(x)); i += 1; ok })
}

/// A Lean local declaration's fields.
struct DeclParts<'a> {
    id: Ref<'a, lean::Name>,
    user_name: Ref<'a, lean::Name>,
    ty: Ref<'a, lean::Expr>,
    val: Option<Ref<'a, lean::Expr>>,
    /// The binder info: a let variable's is the default.
    bi: crate::expr::BI,
    nondep: bool,
    kind: u8,
}

fn decl_parts(d: Ref<'_, lean::LocalDecl>) -> DeclParts<'_> {
    match d.view() {
        LocalDeclView::Cdecl(d) => DeclParts {
            id: d.fvar_id(), user_name: d.user_name(), ty: d.type_(), val: None,
            bi: match d.bi() {
                0 => crate::expr::BI::Default,
                1 => crate::expr::BI::Implicit,
                2 => crate::expr::BI::StrictImplicit,
                _ => crate::expr::BI::Inst,
            },
            nondep: false, kind: d.kind(),
        },
        LocalDeclView::Ldecl(d) => DeclParts {
            id: d.fvar_id(), user_name: d.user_name(), ty: d.type_(), val: Some(d.value()),
            bi: crate::expr::BI::Default, nondep: d.nondep(), kind: d.kind(),
        },
    }
}

/// The `LocalDeclKind` of Lean's local declaration `d` of local context `l`, an auxiliary declaration's with the full
/// name `l` maps it to (`auxDeclToFullName`).
fn local_kind<C: Core>(rt: &mut Rt<MetaHost<C>>, l: Ref<'_, lean::LocalContext>, d: &DeclParts<'_>) -> R<crate::meta::LocalKind> {
    use crate::meta::LocalKind;
    match d.kind {
        0 => Ok(LocalKind::Default),
        1 => Ok(LocalKind::ImplDetail),
        _ => {
            let ds = lean_rt::calls::aux_decls(rt, l)?;
            // An `FVarId`, a structure of one field, is its `Name`.
            let full = ds.borrow().iter().find(|p| p.fst().eq(d.id)).map(|p| p.snd());
            Ok(LocalKind::AuxDecl(full.map(|n| native_name_ref(&mut rt.host, n))))
        }
    }
}

/// A reducible whnf can run under the declarations it reads, including the
/// caller's instances and all dependencies of their types and let values.
/// An assignment can introduce further dependencies, so keep the full context
/// in the presence of metavariables. Never cache a slice as the whole context.
pub(super) fn whnf_ctx<'a, C: Core>(
    rt: &mut Rt<MetaHost<C>>, ctx: Ref<'a, lean::MetaContext>, root: Ref<'a, lean::Expr>,
) -> R<Ctx> {
    let l = ctx.lctx();
    if rt.host.sync.locals.ctx_of.contains_key(&l.addr()) || l.decls().size().small() == Some(0) {
        return to_ctx_typed(rt, l);
    }
    let mut todo = vec![root];
    todo.extend(ctx.local_instances().iter().map(|inst| inst.fvar()));
    let mut seen = FxHashSet::default();
    let mut decls = FxHashMap::default();
    while let Some(e) = todo.pop() {
        let flags = super::handles::expr_flags(rt, e.erase())? >> 40;
        if flags & 6 != 0 { return to_ctx_typed(rt, l); }
        if flags & 1 == 0 || !seen.insert(e.addr()) { continue; }
        let v = e.view(rt)?;
        if let lean::ExprView::Fvar(f) = v {
            let Some(d) = super::phm::id_value(l.fvar_id_to_decl(), f.fvar_id(rt)?) else {
                return to_ctx_typed(rt, l);
            };
            let index = match d.view() {
                LocalDeclView::Cdecl(c) => c.index_(),
                LocalDeclView::Ldecl(c) => c.index_(),
            };
            let Some(index) = index.small() else { return to_ctx_typed(rt, l) };
            if decls.insert(index, d).is_none() {
                let parts = decl_parts(d);
                todo.push(parts.ty);
                todo.extend(parts.val);
            }
        } else {
            todo.extend(super::terms::queries::children(rt, v)?);
        }
    }
    let mut decls: Vec<_> = decls.into_iter().collect();
    decls.sort_unstable_by_key(|&(i, _)| i);
    let c = convert_ctx(rt, l, &decls.into_iter().map(|(_, d)| d).collect::<Vec<_>>())?;
    rt.host.sync.maybe_collect_locals();
    Ok(c)
}

/// The engine context of a Lean `LocalContext`: its variables in Lean's order, those Lean added becoming the
/// engine's. A context whose declarations extend those of a converted one extends its engine context, and one that
/// starts with a subsequence of an engine context shares that context's nodes.
pub fn to_ctx<C: Core>(rt: &mut Rt<MetaHost<C>>, l: Ref<'_>) -> R<Ctx> {
    if let Some(&(_, c)) = rt.host.sync.locals.ctx_of.get(&l.addr()) {
        name_alternatives(rt, c);
        return Ok(c);
    }
    let l: Ref<'_, lean::LocalContext> = l.downcast().map_err(Trap)?;
    to_ctx_typed(rt, l)
}
pub fn to_ctx_typed<C: Core>(rt: &mut Rt<MetaHost<C>>, l: Ref<'_, lean::LocalContext>) -> R<Ctx> {
    if let Some(&(_, c)) = rt.host.sync.locals.ctx_of.get(&l.addr()) {
        name_alternatives(rt, c);
        return Ok(c);
    }
    let mut slots = Vec::new();
    pa_elems(l.decls(), &mut slots);
    let c = match rt.host.sync.converted_prefix(&slots) {
        // Lean's contexts are persistent: one that extends a converted context shares its declarations.
        Some((k, base)) => {
            name_alternatives(rt, base);
            extend_ctx(rt, l, base, &slot_decls(&slots[k..]))?
        }
        None => convert_ctx(rt, l, &slot_decls(&slots))?,
    };
    rt.host.sync.cache_context(l, c);
    rt.host.sync.maybe_collect_locals();
    Ok(c)
}
/// An ID with several declarations names the one of engine context `c`.
fn name_alternatives<C: Core>(rt: &mut Rt<MetaHost<C>>, c: Ctx) {
    if rt.host.hs.fvar_alts().is_empty() {
        return;
    }
    let alts_gen = rt.host.hs.alts_generation();
    let map_gen = rt.host.hs.fvar_map_gen();
    if rt.host.sync.active_ctx_alts == Some((c.0, alts_gen, map_gen)) {
        return;
    }
    let reset_gen = rt.host.hs.alts_reset_gen();
    let log_len = rt.host.hs.fvar_alts_log().len();
    let mapped_rc: std::rc::Rc<Vec<(NameKey, u32)>> = match rt.host.sync.locals.alternatives.get(&c.0) {
        Some((rg, seen, rc)) if *rg == reset_gen && *seen == log_len => rc.clone(),
        Some((rg, seen, rc)) if *rg == reset_gen && log_len.saturating_sub(*seen) <= rt.host.hs.fvar_alts().len() => {
            let seen = *seen;
            let mut rc = rc.clone();
            let m = &rt.host.elab_ref().m;
            let log = rt.host.hs.fvar_alts_log();
            for (id, x) in &log[seen..log_len] {
                if m.ctx_contains(c, *x) && !rc.iter().any(|(k, _)| k == id) {
                    std::rc::Rc::make_mut(&mut rc).push((id.clone(), *x));
                }
            }
            rt.host.sync.locals.alternatives.insert(c.0, (reset_gen, log_len, rc.clone()));
            rc
        }
        _ => {
            let m = &rt.host.elab_ref().m;
            let inherited = m.ctx_tail(c).and_then(|(prev, tip_x)| {
                let (rg, seen, prev_rc) = rt.host.sync.locals.alternatives.get(&prev.0)?;
                if *rg != reset_gen || *seen != log_len {
                    return None;
                }
                let mut rc = prev_rc.clone();
                if let Some(id) = rt.host.hs.fvar_name.get(&tip_x)
                    && let Some(xs) = rt.host.hs.fvar_alts().get(id)
                {
                    if let Some((_, existing_x)) = rc.iter().find(|(k, _)| k == id) {
                        // Keep whichever of existing_x / tip_x appears first in `xs` (oldest first).
                        let pos_ex = xs.iter().position(|&y| y == *existing_x);
                        let pos_tip = xs.iter().position(|&y| y == tip_x);
                        if let (Some(pe), Some(pt)) = (pos_ex, pos_tip) && pt < pe {
                            let vec = std::rc::Rc::make_mut(&mut rc);
                            if let Some(entry) = vec.iter_mut().find(|(k, _)| k == id) {
                                entry.1 = tip_x;
                            }
                        }
                    } else {
                        std::rc::Rc::make_mut(&mut rc).push((id.clone(), tip_x));
                    }
                }
                Some(rc)
            });
            let rc = match inherited {
                Some(rc) => rc,
                None => {
                    let alts = rt.host.hs.fvar_alts();
                    let mapped: Vec<(NameKey, u32)> = if alts.len() <= m.ctx_len(c) as usize {
                        alts.iter().filter_map(|(k, xs)| xs.iter().find(|&&x| m.ctx_contains(c, x)).map(|&x| (k.clone(), x))).collect()
                    } else {
                        let have = m.ctx_fvars(c);
                        let here: FxHashSet<u32> = have.iter().copied().collect();
                        let mut ids = NameSet::default();
                        have.iter().filter_map(|x| {
                            let id = rt.host.hs.fvar_name.get(x)?;
                            let y = *alts.get(id)?.iter().find(|y| here.contains(y))?;
                            ids.insert(id.clone()).then(|| (id.clone(), y))
                        }).collect()
                    };
                    std::rc::Rc::new(mapped)
                }
            };
            rt.host.sync.locals.alternatives.insert(c.0, (reset_gen, log_len, rc.clone()));
            rc
        }
    };
    let MetaHost { sync, hs, .. } = &mut rt.host;
    if sync.active_rc_alts.as_ref().is_some_and(|(rc, mg)| *mg == hs.fvar_map_gen() && std::rc::Rc::ptr_eq(rc, &mapped_rc)) {
        sync.active_ctx_alts = Some((c.0, alts_gen, hs.fvar_map_gen()));
        return;
    }
    for (id, x) in mapped_rc.iter() {
        if hs.fvar_of.get(id) != Some(x) {
            hs.map_fvar(id.clone(), *x);
        }
    }
    let final_map_gen = hs.fvar_map_gen();
    sync.active_rc_alts = Some((mapped_rc, final_map_gen));
    sync.active_ctx_alts = Some((c.0, alts_gen, final_map_gen));
}

/// The local declarations of `decls` slots, in order.
fn slot_decls<'a>(slots: &[Ref<'a, Opt<lean::LocalDecl>>]) -> Vec<Ref<'a, lean::LocalDecl>> {
    slots.iter().filter_map(|d| d.get()).collect()
}

/// The engine context of Lean's local declarations `decls` of local context `l`, converted from none.
fn convert_ctx<C: Core>(rt: &mut Rt<MetaHost<C>>, l: Ref<'_, lean::LocalContext>, decls: &[Ref<'_, lean::LocalDecl>]) -> R<Ctx> {
    let mut known = Vec::new();
    for &d in decls {
        let Some(x) = known_decl(rt, l, Ctx(0), d)? else { break };
        known.push(x);
        // After the first ID with multiple declarations, its dependents
        // need the resolved prefix to determine which declaration they use.
        let st = rt.host.elab_ref().m.st_ref();
        if !st.aliased_roots.is_empty() && st.aliased_roots.contains_key(&st.fvar_root(x)) {
            break;
        }
    }
    let i = known.len();
    // Lean's user names of the known variables in this context (`LocalDecl.userName`; `MVarId.rename` changes one
    // context's).
    let names: Vec<crate::name::Name> = decls[..i].iter()
        .map(|&d| native_name_ref(&mut rt.host, decl_parts(d).user_name)).collect();
    // And their binder infos (`LocalDecl.binderInfo`, which Lean code changes per context: `setBinderInfosD`).
    let bis: Vec<crate::expr::BI> = decls[..i].iter().map(|&d| decl_parts(d).bi).collect();
    let mut c = match known.last() {
        None => Ctx(0),
        Some(&last) => {
            let home = rt.elab().m.fdecl(last).home;
            let have = rt.elab().m.ctx_fvars(home);
            if have == known {
                home
            } else {
                // `known` must be a subsequence of the home context's variables.
                let mut k = 0;
                let mut drop = Vec::new();
                for &x in &have {
                    if k < known.len() && known[k] == x { k += 1 } else { drop.push(x) }
                }
                if k < known.len() {
                    // Variables of different engine contexts, or in another order: a context of their own.
                    Ctx(0)
                } else {
                    rt.elab().m.ctx_erase(home, &drop)
                }
            }
        }
    };
    let named: Vec<(u32, crate::name::Name)> = known.iter().copied().zip(names.iter().copied()).collect();
    let rebinds = known.iter().zip(&bis).any(|(&x, &bi)| rt.elab().m.local_bi(c, x) != bi);
    if rebinds || rt.elab().m.is_custom_inst_ctx(c) || rt.elab().m.ctx_named(c) != named {
        // Another order, other engine contexts, filtered-instance contexts, or variables Lean code renamed or rebound: a context of their own.
        c = Ctx(0);
        for (&(x, n), &bi) in named.iter().zip(&bis) {
            c = rt.elab().m.ctx_push_bi(c, x, n, bi);
        }
    }
    extend_ctx(rt, l, c, &decls[i..])
}

/// Engine context `c` extended by Lean's local declarations `decls` of local context `l`: a known variable is the next
/// of its home context when that extends `c` under the same user name and binder info, and those Lean added become
/// the engine's.
fn extend_ctx<C: Core>(rt: &mut Rt<MetaHost<C>>, l: Ref<'_, lean::LocalContext>, mut c: Ctx, decls: &[Ref<'_, lean::LocalDecl>]) -> R<Ctx> {
    if decls.is_empty() {
        return Ok(c);
    }
    let saved = rt.elab().m.lctx();
    for &d in decls {
        let parts = decl_parts(d);
        let id = parts.id;
        if let Some(x) = known_decl(rt, l, c, d)? {
            let n = native_name_ref(&mut rt.host, parts.user_name);
            let bi = parts.bi;
            let m = &mut rt.elab().m;
            let home = m.fdecl(x).home;
            c = if !m.is_custom_inst_ctx(home) && m.ctx_tail(home) == Some((c, x)) && m.local_name(home, x) == n && m.local_bi(home, x) == bi {
                home
            } else {
                m.ctx_push_bi(c, x, n, bi)
            };
            continue;
        }
        rt.elab().m.set_lctx(c);
        let un = native_name_ref(&mut rt.host, parts.user_name);
        let ty = to_expr_in(rt, c, parts.ty.erase())?;
        let (bi, nondep) = (parts.bi, parts.nondep);
        let val = match parts.val {
            Some(v) => Some(to_expr_in(rt, c, v.erase())?),
            None => None,
        };
        // A variable Lean's terms mentioned before a context declared it gets its declaration here.
        if let Some(&x) = rt.host.hs.fvar_of.get(&NameRef(id))
            && rt.elab().m.fdecl(x).home == crate::meta::UNDECLARED
        {
            let kind = local_kind(rt, l, &parts)?;
            rt.elab().m.declare_fvar(x, un, ty, val, bi, nondep, kind);
            rt.host.sync.locals.matched.insert(x, d.to_owned());
            c = rt.elab().m.lctx();
            continue;
        }
        let kind = local_kind(rt, l, &parts)?;
        let fv = rt.elab().m.push_lean_local(un, ty, val, bi, nondep, kind);
        let x = rt.elab().m.fvar_id(fv);
        let key = NameKey::of(id);
        rt.host.hs.fvar_name.insert(x, key.clone());
        // Lean replaced the declaration of a known ID (`replaceLocalDeclDefEq`): both stay, each in its contexts.
        if let Some(old) = rt.host.hs.map_fvar(key.clone(), x) {
            rt.host.hs.add_fvar_alt(key, old, x);
            let st = rt.elab().m.st();
            let root = st.fvar_root(old);
            st.add_fvar_alias(x, root);
        }
        rt.host.sync.locals.matched.insert(x, d.to_owned());
        c = rt.elab().m.lctx();
    }
    rt.elab().m.set_lctx(saved);
    Ok(c)
}

/// The engine's free variable for Lean's local declaration `d` of local context `l`: one of its ID with the same
/// kind, let opacity, type and value, which the ID names from now on.
fn known_decl<C: Core>(
    rt: &mut Rt<MetaHost<C>>, l: Ref<'_, lean::LocalContext>, c: Ctx, d: Ref<'_, lean::LocalDecl>,
) -> R<Option<u32>> {
    let id = decl_parts(d).id;
    let key = NameRef(id);
    let Some(&x) = rt.host.hs.fvar_of.get(&key) else { return Ok(None) };
    if same_decl(rt, l, c, x, d)? {
        return Ok(Some(x));
    }
    // Check alternative declarations for the same ID newest first. Conversions only append to them.
    let n = rt.host.hs.fvar_alts().get(&key).map_or(0, |xs| xs.len());
    for i in 1..=n {
        let y = rt.host.hs.fvar_alts()[&key][n - i];
        if y != x && same_decl(rt, l, c, y, d)? {
            rt.host.hs.map_fvar(NameKey::of(id), y);
            return Ok(Some(y));
        }
    }
    Ok(None)
}

/// Whether the engine's free variable `x` has the kind, let opacity, type and value of Lean's local declaration `d` of local
/// context `l`.
fn same_decl<C: Core>(
    rt: &mut Rt<MetaHost<C>>, l: Ref<'_, lean::LocalContext>, c: Ctx, x: u32, d: Ref<'_, lean::LocalDecl>,
) -> R<bool> {
    if rt.host.sync.locals.matched.get(&x).is_some_and(|o| o.borrow().same(d)) {
        // A shared Lean declaration can mention an earlier FVarId whose type,
        // value or let opacity differs between the two contexts.
        let m = &mut rt.elab().m;
        if c.0 == 0 || m.st_ref().fvar_alias.is_empty() { return Ok(true); }
        let (ty, val) = (m.fdecl(x).ty, m.fdecl(x).val);
        return Ok(m.fvars_in_context(c, ty) == ty && val.is_none_or(|v| m.fvars_in_context(c, v) == v));
    }
    let parts = decl_parts(d);
    let ty = to_expr_in(rt, c, parts.ty.erase())?;
    let val = match parts.val { None => None, Some(v) => Some(to_expr_in(rt, c, v.erase())?) };
    let kind = local_kind(rt, l, &parts)?;
    // A Lean declaration retains the expressions it was made with, including any
    // metavariables. A solution in one context may be absent from another.
    let native = rt.host.elab_ref().m.fdecl(x);
    let same = (native.kind, native.nondep, native.ty, native.val) == (kind, parts.nondep, ty, val);
    if same { rt.host.sync.locals.matched.insert(x, d.to_owned()); }
    Ok(same)
}


/// A diagnostic projects the native variables its terms reach. Sibling trace nodes often
/// describe the same declarations, including their assignments at the point of the trace.
/// Only one emission shares these projections, while the caller's indices and names are live.
#[derive(Default)]
pub(super) struct TraceProjection(Option<RetainedProjection>);

struct RetainedProjection {
    variables: crate::meta::projection::Metavariables,
    counters: (usize, usize),
    recursive: Rc<Vec<(u32, crate::name::Name)>>,
    context: Obj<lean::MetavarContext>,
}

impl TraceProjection {
    pub(super) fn capture<C: Core>(
        &mut self, rt: &mut Rt<MetaHost<C>>, variables: crate::meta::projection::Metavariables,
    ) -> R<Obj<lean::MetavarContext>> {
        let counters = projection_counters(rt);
        let recursive = &rt.elab().aux_rec_decls;
        if let Some(old) = &self.0 && old.counters == counters
            && Rc::ptr_eq(&old.recursive, recursive) && old.variables == variables
        {
            return Ok(old.context.clone());
        }
        let recursive = recursive.clone();
        let base = with_counters(rt.host.sync.f.empty_mctx(), counters.0, counters.1);
        let context = extend_captured_context(rt, base, &variables)?;
        let context = super::env::retain_value(rt, context.borrow())?;
        self.0 = Some(RetainedProjection { variables, counters, recursive, context: context.clone() });
        Ok(context)
    }
}

pub(super) fn extend_captured_context<C: Core>(rt: &mut Rt<MetaHost<C>>, m: Obj<lean::MetavarContext>, ctx: &crate::meta::projection::Metavariables) -> R<Obj<lean::MetavarContext>> {
    let mut m = with_depth(m, ctx.depth, ctx.level_assign_depth);
    let (mut counter, mut lcounter) = (
        nat_of(m.borrow().mvar_counter(), "metavariable index out of range")?,
        nat_of(m.borrow().lmvar_counter(), "metavariable index out of range")?,
    );
    for &(i, depth, value) in &ctx.levels {
        let id = super::handles::level_name(&mut rt.host, i);
        m = project_level_decl(m, id.borrow(), depth, || rt.host.sync.level_indices.declare(i, &mut lcounter));
        if let Some(v) = value {
            let value = super::handles::level(&mut rt.host, v);
            m = assign_level(m, id.borrow(), value);
        }
    }
    for (i, decl, value, delayed) in &ctx.exprs {
        if decl.declared() {
            let index = rt.host.sync.expr_indices.declare(*i, &mut counter);
            m = add_captured_decl(rt, m, *i, decl, index)?;
        } else {
            let id = mvar_name(&mut rt.host, *i);
            m = erase_captured_decl(m, id.borrow());
        }
        if let Some(d) = delayed {
            m = add_delayed_value(rt, m, *i, d)?;
        }
        if let Some(v) = value {
            let id = mvar_name(&mut rt.host, *i);
            let value = super::boundary::lean_expr(&mut rt.host, *v);
            m = assign_expr(m, id.borrow(), value);
        }
    }
    Ok(with_counters(m, counter, lcounter))
}

/// The counters of a frame's base context: every native metavariable made so far has its index.
fn projection_counters<C: Core>(rt: &mut Rt<MetaHost<C>>) -> (usize, usize) {
    let (el, sync) = rt.host.elab_and_sync();
    (
        sync.expr_indices.reserve(el.m.num_mvars(), sync.expr_indices.next, |i| el.m.undone_mvar(i)),
        sync.level_indices.reserve(el.m.num_lmvars(), sync.level_indices.next, |i| el.m.undone_lmvar(i)),
    )
}

/// Finish numbering the retained declarations, then switch the counters without changing their indices.
pub(super) fn replace_projection_counters<C: Core>(rt: &mut Rt<MetaHost<C>>, counters: (usize, usize)) -> (usize, usize) {
    let previous = projection_counters(rt);
    rt.host.sync.expr_indices.next = counters.0;
    rt.host.sync.level_indices.next = counters.1;
    previous
}

/// An empty projection at the native depth, with the next indices available to Lean.
fn empty_context<C: Core>(rt: &mut Rt<MetaHost<C>>) -> R<Obj<lean::MetavarContext>> {
    let (exprs, levels) = projection_counters(rt);
    let empty = rt.host.sync.f.empty_mctx();
    let engine = &rt.elab().m;
    Ok(with_depth(with_counters(empty, exprs, levels), engine.mctx_depth(), engine.level_floor()))
}

/// A diagnostic can run MetaM in a captured context, or just project a
/// universe without switching versions. Its level requests belong to it.
pub(super) fn with_diagnostic_context<C: Core, T>(
    rt: &mut Rt<MetaHost<C>>, base: Ref<'_, lean::MetavarContext>, f: impl FnOnce(&mut Rt<MetaHost<C>>) -> R<T>,
) -> R<T> {
    let lctx = rt.elab().m.lctx();
    let inputs = std::mem::take(&mut rt.host.sync.inputs);
    let result = f(rt);
    let restored = sync(rt, base);
    rt.host.sync.inputs = inputs;
    rt.elab().m.set_lctx(lctx);
    restored?;
    result
}

/// Run an independent Lean MetaM without letting its context restores undo the suspended caller's work.
pub(super) fn isolated<C: Core, T>(rt: &mut Rt<MetaHost<C>>, f: impl FnOnce(&mut Rt<MetaHost<C>>) -> R<T>) -> R<T> {
    isolate(rt, super::handles::Handles::swap_context, f)
}

/// `isolated` for Lean code run in the live declaration (formatting a message as it is made): its own metavariable
/// state, the live local context's variable handles kept, which its terms name.
pub(super) fn isolated_metavariables<C: Core, T>(rt: &mut Rt<MetaHost<C>>, f: impl FnOnce(&mut Rt<MetaHost<C>>) -> R<T>) -> R<T> {
    isolate(rt, super::handles::Handles::swap_metavariable_context, f)
}

fn isolate<C: Core, T>(rt: &mut Rt<MetaHost<C>>, swap: fn(&mut super::handles::Handles, &mut super::handles::Handles), f: impl FnOnce(&mut Rt<MetaHost<C>>) -> R<T>) -> R<T> {
    let el = rt.elab();
    let (saved, lctx, depth, floor) = (el.m.save(), el.m.lctx(), el.m.mctx_depth(), el.m.level_floor());
    let pending = el.pending.clone();
    let pending_diagnostics = std::mem::take(&mut el.pending_diagnostics);
    let mut names = super::handles::Handles::default();
    swap(&mut rt.host.hs, &mut names);
    let mut fresh = Sync::new(rt.host.sync.f);
    // The native metavariables keep their indices: the isolated context numbers only those its caller has not.
    let (el, sync) = rt.host.elab_and_sync();
    let (exprs, levels) = el.m.undone_ids();
    fresh.expr_indices = sync.expr_indices.isolated(el.m.num_mvars(), exprs);
    fresh.level_indices = sync.level_indices.isolated(el.m.num_lmvars(), levels);
    let outer = std::mem::replace(&mut rt.host.sync, fresh);
    let result = initial(rt, &[]).and_then(|base| { drop(base); f(rt) });
    super::messages::freeze(rt);
    rt.host.sync.end_declaration();
    rt.host.sync = outer;
    swap(&mut rt.host.hs, &mut names);
    names.end_declaration();
    let el = rt.elab();
    el.m.restore(saved);
    el.m.set_mctx_depth(depth);
    el.m.set_level_floor(floor);
    el.m.set_lctx(lctx);
    el.pending = pending;
    el.pending_diagnostics = pending_diagnostics;
    result
}

/// The context version `top` (owned) left, for the next callback that continues it: with what of the metavariables
/// of its state has been undone now.
fn chain_entry<C: Core>(rt: &Rt<MetaHost<C>>, top: Version<C::Point>) -> Option<CallbackVersion<C::Point>> {
    match &top.point {
        Some(p) => {
            let m = &rt.host.elab_ref().m;
            let undone = m.undone_below(C::point_saved(p));
            Some(CallbackVersion { version: top, undone, scope: m.native_mctx_scope() })
        }
        None => None,
    }
}

/// Conversions made with a different context must expose the current bindings
/// again. Pending inputs already held by this caller stay with its frame.
fn resume_inputs<C: Core>(rt: &mut Rt<MetaHost<C>>) {
    forget_level_inputs(&mut rt.host);
    rt.host.hs.invalidate_level_inputs();
}

pub(super) fn resume<C: Core>(rt: &mut Rt<MetaHost<C>>, caller: FrameVersions<C::Point>) {
    rt.host.sync.install_frame(caller);
    resume_inputs(rt);
}

pub(super) fn resume_command<C: Core>(rt: &mut Rt<MetaHost<C>>, caller: (FrameVersions<C::Point>, LocalContexts)) {
    rt.host.sync.install_command(caller);
    resume_inputs(rt);
}

/// End a native simp callback's frame, its last version the context the next callback continues (`callback_context`),
/// and go back to the caller's frame (`resume`). The contexts Lean code still holds are dropped with the frame's
/// other versions, as a frame of their own would drop them.
pub(super) fn stash_callback<C: Core>(rt: &mut Rt<MetaHost<C>>, caller: FrameVersions<C::Point>) {
    let sync = &mut rt.host.sync;
    assert!(sync.floors.is_empty(), "a callback floor outlives its callback frame");
    let mut versions = std::mem::take(&mut sync.versions);
    sync.version_by_addr.clear();
    sync.live_versions.clear();
    sync.held.clear();
    sync.level_extensions.clear();
    sync.base_floor = 0;
    sync.base_watermark = 0;
    sync.floors.clear();
    let top = if versions.len() > 1 { versions.pop().map(Version::unclamped) } else { None };
    drop(versions);
    if let Some(entry) = top.and_then(|top| chain_entry(rt, top)) {
        rt.host.sync.callbacks.push(entry);
    }
    resume(rt, caller);
}

/// The context `m` (owned), the top version, at the engine's depth when that is deeper: a context of its own as
/// `MetavarContext.incDepth` makes it (Lean code in a rewrite attempt's `withNewMCtxDepth`), a version with the engine's
/// save point now, and the synchronized depth. The top version stays at its depth, which the callbacks after the
/// attempt continue. Also returns the synchronized depth before, which the caller's frame goes back to when the
/// callback ends.
fn at_engine_depth<C: Core>(rt: &mut Rt<MetaHost<C>>, m: Obj<lean::MetavarContext>) -> R<(Obj<lean::MetavarContext>, usize)> {
    let before = rt.host.sync.depth;
    let depth = rt.elab().m.mctx_depth() as usize;
    let current: u32 = nat_of(m.borrow().depth(), "metavariable depth out of range")?;
    let current = current as usize;
    if current >= depth {
        rt.host.sync.depth = depth;
        return Ok((m, before));
    }
    let mut c = m.borrow().copy_ctor().into_mut();
    drop(m);
    c.set_depth(Obj::<lean_rt::view::Nat>::of_u64(depth as u64));
    c.set_level_assign_depth(Obj::<lean_rt::view::Nat>::of_u64(rt.elab().m.level_floor() as u64));
    let c = c.into_obj();
    record_now(rt, c.borrow())?;
    // The native caller has already raised the engine's depth.
    rt.host.sync.depth = depth;
    Ok((c, before))
}

/// The metavariable context of a native simp callback's frame: the newest a callback left that the engine still
/// extends at a depth no deeper than its own (`Chain::newest`), continued, else `initial`'s. Continued, the frame's base
/// is now (a context Lean makes from nothing goes back to this callback's start), with the context's counters, and the
/// context is that one with what the engine added since that the roots reach, at the engine's depth
/// (`at_engine_depth`), as a version of its own. The continued context is no version of the frame: Lean code that kept
/// it gives it as a context made from nothing, as with a frame of its own.
pub fn callback_context<C: Core>(rt: &mut Rt<MetaHost<C>>, roots: &[Expr]) -> R<Obj<lean::MetavarContext>> {
    debug_assert!(rt.host.sync.versions.is_empty(), "a callback's frame starts in a suspended caller's");
    let (el, sync) = rt.host.elab_and_sync();
    let Some(last) = sync.callbacks.newest(&el.m) else { return initial(rt, roots) };
    let last_ctx = last.context();
    let (exprs, levels) = (
        nat_of(last_ctx.mvar_counter(), "metavariable index out of range")?,
        nat_of(last_ctx.lmvar_counter(), "metavariable index out of range")?,
    );
    let last = last.retained();
    let depth = last.depth;
    let empty = rt.host.sync.f.empty_mctx();
    let mut base = with_counters(empty, exprs, levels).into_mut();
    base.set_depth(Obj::<lean_rt::view::Nat>::of_u64(depth as u64));
    base.set_level_assign_depth(last.context().level_assign_depth().to_owned());
    let base = base.into_obj();
    let point = rt.elab().m.point();
    let n = rt.elab().m.num_mvars();
    let obj = last.context().to_owned();
    begin_level_scope(rt);
    let renamed = rt.host.hs.renames();
    let sync = &mut rt.host.sync;
    sync.depth = depth;
    sync.record(Version { obj: Some(base), point: Some(point), seq: 0, mvars: n, open: IdSet::default(), lmvars: IdSet::default(),
        lopen: IdSet::default(), depth, declared: IdSet::default(), renamed, clamped: false, scan_open: false });
    rt.host.sync.push_version(last);
    rt.host.sync.scanned_revision = None;
    let r = hand_over(rt, obj, roots)?;
    rt.host.sync.remove_version(1);
    // The frame's synchronized depth ends with it (`stash_callback`).
    Ok(at_engine_depth(rt, r)?.0)
}

/// A native step that Lean code called (`Simp.Methods.discharge?` from a simproc) runs in its caller's context, the
/// top version: stock threads one metavariable context through the caller, the step and the Lean callbacks the step
/// makes. The step's native simp callbacks continue that context, as a callback continues the last one's
/// (`callback_context`): it is the newest of the callback frames' contexts. Returns its `seq`, which the contexts the
/// step's callbacks leave come after (`callback_context_after`).
pub(super) fn continue_caller_in_callbacks<C: Core>(rt: &mut Rt<MetaHost<C>>) -> u64 {
    let top = rt.host.sync.versions.last().expect("the caller's frame").retained();
    let seq = top.seq;
    if let Some(entry) = chain_entry(rt, top) {
        rt.host.sync.callbacks.push(entry);
    }
    seq
}

/// After a step that `continue_caller_in_callbacks` started (the caller's frame cut back to its versions at the
/// call): the newest context the step's callbacks left (after `caller`, the caller's `seq`) that the engine still
/// extends, made the caller's frame's top version. The step's write-back adds to it what the engine did since, so the
/// caller gets what the callbacks' Lean code declared and assigned and has not dropped itself. `None` when no callback
/// left one: the caller's context at the call is the one to add to.
pub(super) fn callback_context_after<C: Core>(rt: &mut Rt<MetaHost<C>>, caller: u64) -> Option<Obj<lean::MetavarContext>> {
    let (el, sync) = rt.host.elab_and_sync();
    let last = sync.callbacks.newest(&el.m).filter(|v| v.seq > caller)?.retained();
    let m = last.context().to_owned();
    if sync.continue_version(last) {
        resume_inputs(rt);
    }
    Some(m)
}

/// Start a simp run or a nested step of a run. Its callbacks start above the current versions.
pub(super) fn run_entered<C: Core>(rt: &mut Rt<MetaHost<C>>, env: usize) {
    let sync = &mut rt.host.sync;
    let base = sync.versions.len();
    let entry = sync.versions.last().expect("the simp run's entry context").context().to_owned();
    sync.runs.push(RunContext { env, base, entry, chain: Chain::default(), locals: None });
}

fn run_index<C: Core>(rt: &Rt<MetaHost<C>>, env: usize) -> usize {
    rt.host.sync.runs.iter().rposition(|r| r.env == env).expect("a native simp run's callback context")
}

/// The context run `env` goes on from, its frame cut back to the versions its callbacks start above (owned): the
/// newest a callback left that the engine still extends at a depth no deeper than its own (`Chain::newest`), a version
/// of the frame again (Lean code may restore it); else the context the callbacks start above.
fn run_continued<C: Core>(rt: &mut Rt<MetaHost<C>>, i: usize) -> Obj<lean::MetavarContext> {
    let base = rt.host.sync.runs[i].base;
    truncate(rt, base);
    let (el, sync) = rt.host.elab_and_sync();
    let next = sync.runs[i].chain.newest(&el.m).map(|v| v.retained());
    match next {
        Some(last) => {
            let obj = last.context().to_owned();
            if sync.continue_version(last) {
                resume_inputs(rt);
            }
            obj
        }
        None => sync.runs[i].entry.clone(),
    }
}

/// A Lean reader can inspect any local type or let value, including ones
/// its argument reaches only through a free variable.
pub(super) fn local_roots(m: &impl Core, mut c: Ctx, mut add: impl FnMut(Expr)) {
    while let Some((prev, x)) = m.ctx_tail(c) {
        let d = m.fdecl(x);
        for term in std::iter::once(d.ty).chain(d.val) {
            if m.st_ref().ex.has_any_mvar(term) { add(term); }
        }
        c = prev;
    }
}

/// Project the local context separately from the callback argument so that
/// following the same declarations need not rebuild their assignments. A
/// projection belongs to this run's source version and exact engine state.
fn callback_locals<C: Core>(rt: &mut Rt<MetaHost<C>>, i: usize, m: Obj<lean::MetavarContext>) -> R<Obj<lean::MetavarContext>> {
    let rebound = rt.host.hs.has_rebound_names();
    let (el, sync) = rt.host.elab_and_sync();
    let ctx = el.m.lctx();
    let depth = el.m.mctx_depth();
    let level_floor = el.m.level_floor();
    if ctx.0 == 0 {
        sync.release_projection(i);
        return Ok(with_depth(m, depth, level_floor));
    }
    let revision = el.m.st_ref().fvar_alias_ver;
    let top = sync.versions.last().expect("the callback's source");
    let source = top.seq;
    let scope = el.m.native_mctx_scope();
    if let Some(last) = &sync.runs[i].locals && last.ctx == ctx && last.revision == revision {
        let Some(p) = &last.projection else { return Ok(with_depth(m, depth, level_floor)) };
        if !rebound && last.source == source && last.scope == scope && last.depth == depth && last.level_floor == level_floor {
            // run_continued left the projection either on top or in the held versions.
            // Move it back without copying the sets of declared and assigned variables.
            let addr = p.borrow().addr();
            let current = addr == top.addr();
            let v = if current { Some(top) } else { sync.held.get(&addr) };
            if v.and_then(|v| v.point.as_ref()).is_some_and(|point| el.m.at_point(point)) {
                if current { return Ok(m); }
                let v = sync.held.remove(&addr).expect("a held projection");
                let r = v.context().to_owned();
                sync.push_version(v);
                sync.scanned_revision = None;
                return Ok(r);
            }
        }
    }
    sync.release_projection(i);
    let mut terms = Vec::new();
    local_roots(&el.m, ctx, |term| terms.push(term));
    // Raise the object before writing, but keep the source's save point until
    // write_back has found assignments made since the run's entry.
    let m = with_depth(m, depth, level_floor);
    let r = if terms.is_empty() { m } else { write_back(rt, m, &terms)? };
    if terms.is_empty() || !rebound {
        let projection = (!terms.is_empty()).then(|| r.clone());
        rt.host.sync.runs[i].locals = Some(CallbackLocals { ctx, revision, source, scope, depth, level_floor, projection });
    }
    Ok(r)
}

/// Write the callback argument on top of the local declarations at the engine's
/// depth. Only synchronize the depth for the duration of this callback.
pub(super) fn run_callback_context<C: Core>(rt: &mut Rt<MetaHost<C>>, env: usize, roots: &[Expr]) -> R<(Obj<lean::MetavarContext>, CallbackCheckpoint)> {
    let native_depth = rt.elab().m.mctx_depth();
    let native_level_floor = rt.elab().m.level_floor();
    let i = run_index(rt, env);
    // Arguments and local projections are private to the callback. Its caller
    // may already have converted an input that is due on its own return.
    let caller_levels = std::mem::take(&mut rt.host.sync.inputs);
    resume_inputs(rt);
    let m = run_continued(rt, i);
    let r = match callback_locals(rt, i, m).and_then(|m| write_back(rt, m, roots)) {
        Ok(r) => r,
        Err(e) => {
            rt.host.sync.inputs = caller_levels;
            resume_inputs(rt);
            return Err(e);
        }
    };
    let sync = &mut rt.host.sync;
    let floor_index = sync.versions.len() - 1;
    let top = &sync.versions[floor_index];
    debug_assert_eq!(top.addr(), r.borrow().addr());
    let seq = top.seq;
    let top_depth = top.depth;
    let floor_len = sync.floors.len();
    let watermark = sync.seq;
    sync.floors.push(CallFloor { index: floor_index, watermark });
    let entry = CallbackCheckpoint { depth: sync.depth, native_depth, native_level_floor, seq, floor_len, caller_levels };
    sync.depth = top_depth;
    Ok((r, entry))
}

/// Resume the enclosing depth and retain changes to the callback's Lean context for later callbacks.
pub(super) fn run_callback_left<C: Core>(rt: &mut Rt<MetaHost<C>>, env: usize, entry: CallbackCheckpoint, synced: bool) {
    rt.host.sync.inputs = entry.caller_levels;
    resume_inputs(rt);
    rt.host.sync.floors.truncate(entry.floor_len);
    rt.elab().m.set_mctx_depth(entry.native_depth);
    rt.elab().m.set_level_floor(entry.native_level_floor);
    rt.host.sync.depth = entry.depth;
    let top = rt.host.sync.versions.last().expect("the callback's context");
    // Metavariables projected for the callback's arguments are local to that call. An unchanged context
    // has no Lean state to carry to the next callback.
    if synced && top.seq != entry.seq && let Some(version) = chain_entry(rt, top.retained().unclamped()) {
        let i = run_index(rt, env);
        rt.host.sync.runs[i].chain.push(version);
    }
}

/// Run `env` ends: the context its caller's write-back adds to (owned), as `run_continued`.
pub(super) fn run_left<C: Core>(rt: &mut Rt<MetaHost<C>>, env: usize) -> Obj<lean::MetavarContext> {
    let i = run_index(rt, env);
    rt.host.sync.release_projection(i);
    let m = run_continued(rt, i);
    rt.host.sync.runs.remove(i);
    m
}

/// A callback frame of its own ends with run `env` (a native simp tactic's callback, `native_callback`), which
/// `stash_callback` continues.
pub(super) fn run_dropped<C: Core>(rt: &mut Rt<MetaHost<C>>, env: usize) {
    let i = run_index(rt, env);
    rt.host.sync.release_projection(i);
    rt.host.sync.runs.remove(i);
}

/// The engine's metavariable state as a Lean `MetavarContext`, made the first version.
pub fn initial<C: Core>(rt: &mut Rt<MetaHost<C>>, roots: &[Expr]) -> R<Obj<lean::MetavarContext>> {
    let was_empty = rt.host.sync.versions.is_empty();
    let m = record_base(rt)?;
    let r = write_back(rt, m, roots)?;
    if was_empty {
        let sync = &mut rt.host.sync;
        sync.base_floor = sync.versions.len() - 1;
        sync.base_watermark = sync.seq;
    }
    Ok(r)
}

/// A cached conversion can refer to an earlier binding of a universe name, or
/// skip exposing a level that is absent from the current context. Keep the
/// native-to-Lean projections and invalidate the reverse conversions together.
fn forget_level_inputs<C: Core>(h: &mut MetaHost<C>) {
    h.sync.postponed_cache = None;
    let locals = &mut h.sync.locals;
    locals.ctx_of.clear();
    locals.by_last_slot.clear();
    locals.matched.clear();
}

pub(super) fn bind_level<C: Core>(h: &mut MetaHost<C>, name: NameKey, i: u32) {
    let retired = h.hs.retired_lmvar(name.name());
    let previous = h.hs.bind_lean_mvar(name, i, true);
    if previous.or(retired).is_some_and(|old| old != i) {
        forget_level_inputs(h);
    }
}

fn begin_level_scope<C: Core>(rt: &mut Rt<MetaHost<C>>) {
    rt.host.sync.inputs.clear();
    resume_inputs(rt);
}

/// Record the engine's current state as a base version: an empty Lean context that the engine's metavariables are
/// not in. Returns that context (owned).
pub(super) fn record_base<C: Core>(rt: &mut Rt<MetaHost<C>>) -> R<Obj<lean::MetavarContext>> {
    // Each saved base has an identity of its own, even at depth zero with both counters zero.
    let m = empty_context(rt)?.into_mut().into_obj();
    let depth: u32 = nat_of(m.borrow().depth(), "metavariable depth out of range")?;
    let depth = depth as usize;
    rt.host.sync.depth = depth;
    let n = rt.elab().m.num_mvars();
    let point = rt.elab().m.point();
    // A version that declares nothing: the write-back adds what Lean's terms reach.
    begin_level_scope(rt);
    let retained = m.clone();
    let renamed = rt.host.hs.renames();
    rt.host.sync.record(Version { obj: Some(retained), point: Some(point), seq: 0, mvars: n, open: IdSet::default(), lmvars: IdSet::default(), lopen: IdSet::default(), depth, declared: IdSet::default(), renamed, clamped: false, scan_open: false });
    rt.host.sync.scanned_revision = None;
    Ok(m)
}

/// The engine's metavariables Lean code reaches from `roots` and from the values of `fresh` (new assignments):
/// through occurrences, assignments, types, local contexts and delayed assignments.
fn reachable<C: Core>(rt: &mut Rt<MetaHost<C>>, roots: &[Expr], fresh: &[u32]) -> (FxHashSet<u32>, FxHashSet<u32>) {
    let version = rt.host.sync.versions.last().expect("synchronized context");
    let (known, declared) = (version.mvars, version.declared.clone());
    crate::meta::projection::reachable(&mut rt.elab().m, roots.to_vec(), fresh, |j| {
        j as usize >= known || skipped(known, &declared, j)
    })
}

/// Add to `m` (consumed) the engine's universe metavariables Lean code has seen (those with Lean names) since
/// the version, and the assignments of those it declares without one.
/// `MVarId` and `LMVarId` keys: the name, hashed as their derived `Hashable` (`mixHash 0 (hash name)`).
struct IdKeys;
impl super::phm::Keys<lean::Name> for IdKeys {
    type Error = std::convert::Infallible;
    fn hash(&mut self, key: Ref<lean::Name>) -> Result<u64, Self::Error> { Ok(lean_rt::name::mix_hash(0, lean_rt::name::hash(key))) }
    fn equal(&mut self, a: Ref<lean::Name>, b: Ref<lean::Name>) -> Result<bool, Self::Error> { Ok(lean_rt::name::eq(a, b)) }
}

/// `Name` keys (`userNames`).
struct NameKeys;
impl super::phm::Keys<lean::Name> for NameKeys {
    type Error = std::convert::Infallible;
    fn hash(&mut self, key: Ref<lean::Name>) -> Result<u64, Self::Error> { Ok(lean_rt::name::hash(key)) }
    fn equal(&mut self, a: Ref<lean::Name>, b: Ref<lean::Name>) -> Result<bool, Self::Error> { Ok(lean_rt::name::eq(a, b)) }
}

fn insert_map<K, V, S: super::phm::Keys<K, Error = std::convert::Infallible>>(
    map: Obj<lean::PersistentHashMap<K, V>>, mut keys: S, key: Obj<K>, value: Obj<V>,
) -> Obj<lean::PersistentHashMap<K, V>> {
    let hash = keys.hash(key.borrow()).unwrap();
    super::phm::phm_insert(&mut keys, map, hash, 1, key, value).unwrap()
}

/// Declare `id` (borrowed) in `m` (owned) by `decl`.
pub(super) fn add_decl_of(m: Obj<lean::MetavarContext>, id: Ref<'_, lean::Name>, decl: Obj<lean::MetavarDecl>) -> Obj<lean::MetavarContext> {
    let mut m = m.into_mut();
    m.update_decls(|map| insert_map(map, IdKeys, id.to_owned(), decl));
    m.into_obj()
}

/// Assign universe metavariable `id` (borrowed) in `m` (owned).
pub(super) fn assign_level(m: Obj<lean::MetavarContext>, id: Ref<'_, lean::Name>, value: Obj<lean::Level>) -> Obj<lean::MetavarContext> {
    let mut m = m.into_mut();
    m.update_l_assignment(|map| insert_map(map, IdKeys, id.to_owned(), value));
    m.into_obj()
}

/// Assign metavariable `id` (borrowed) in `m` (owned).
pub(super) fn assign_expr(m: Obj<lean::MetavarContext>, id: Ref<'_, lean::Name>, value: Obj<lean::Expr>) -> Obj<lean::MetavarContext> {
    let mut m = m.into_mut();
    m.update_e_assignment(|map| insert_map(map, IdKeys, id.to_owned(), value));
    m.into_obj()
}

/// Delay-assign metavariable `id` (borrowed) in `m` (owned).
pub(super) fn assign_delayed(m: Obj<lean::MetavarContext>, id: Ref<'_, lean::Name>, value: Obj<lean::DelayedMetavarAssignment>) -> Obj<lean::MetavarContext> {
    let mut m = m.into_mut();
    m.update_d_assignment(|map| insert_map(map, IdKeys, id.to_owned(), value));
    m.into_obj()
}

/// Erase the binding of `id` (borrowed) from `field` of `m` (owned).
pub(super) fn erase_field(m: Obj<lean::MetavarContext>, field: usize, id: Ref<'_, lean::Name>) -> Obj<lean::MetavarContext> {
    let mut m = m.into_mut();
    let hash = IdKeys.hash(id).unwrap();
    match field {
        mctx::LDECLS => { m.update_l_decls(|map| super::phm::phm_erase(&mut IdKeys, map, hash, id).unwrap()); }
        mctx::DECLS => { m.update_decls(|map| super::phm::phm_erase(&mut IdKeys, map, hash, id).unwrap()); }
        mctx::LASSIGNMENT => { m.update_l_assignment(|map| super::phm::phm_erase(&mut IdKeys, map, hash, id).unwrap()); }
        mctx::EASSIGNMENT => { m.update_e_assignment(|map| super::phm::phm_erase(&mut IdKeys, map, hash, id).unwrap()); }
        mctx::DASSIGNMENT => { m.update_d_assignment(|map| super::phm::phm_erase(&mut IdKeys, map, hash, id).unwrap()); }
        _ => panic!("a metavariable map field"),
    }
    m.into_obj()
}

/// Remove a projected declaration without disturbing a different goal that
/// has taken its user name, or either of its independent assignment maps.
fn erase_captured_decl(m: Obj<lean::MetavarContext>, id: Ref<'_, lean::Name>) -> Obj<lean::MetavarContext> {
    let Some(decl) = super::phm::id_value(m.borrow().decls(), id) else { return m };
    let name = decl.user_name();
    let m = if !name.is_scalar() && super::phm::name_value(m.borrow().user_names(), name).is_some_and(|v| v.eq(id)) {
        let name = name.to_owned();
        let hash = NameKeys.hash(name.borrow()).unwrap();
        let mut m = m.into_mut();
        m.update_user_names(|map| super::phm::phm_erase(&mut NameKeys, map, hash, name.borrow()).unwrap());
        m.into_obj()
    } else { m };
    erase_field(m, mctx::DECLS, id)
}

pub(super) fn add_user_name(m: Obj<lean::MetavarContext>, user_name: Obj<lean::Name>, id: Ref<'_, lean::Name>) -> Obj<lean::MetavarContext> {
    let mut m = m.into_mut();
    m.update_user_names(|map| insert_map(map, NameKeys, user_name, id.to_owned()));
    m.into_obj()
}

/// Use the user-name table of `source` in `m` (owned).
pub(super) fn with_user_names(m: Obj<lean::MetavarContext>, source: Ref<'_, lean::MetavarContext>) -> Obj<lean::MetavarContext> {
    let mut m = m.into_mut();
    m.set_user_names(source.user_names().to_owned());
    m.into_obj()
}

/// Replace `field` of `m` (owned) with that of `source` (used to reset a map before rebuilding it unshared).
pub(super) fn with_map_field(m: Obj<lean::MetavarContext>, field: usize, source: Ref<'_, lean::MetavarContext>) -> Obj<lean::MetavarContext> {
    let mut m = m.into_mut();
    match field {
        mctx::EASSIGNMENT => m.set_e_assignment(source.e_assignment().to_owned()),
        mctx::DASSIGNMENT => m.set_d_assignment(source.d_assignment().to_owned()),
        mctx::LASSIGNMENT => m.set_l_assignment(source.l_assignment().to_owned()),
        _ => panic!("a metavariable map field"),
    }
    m.into_obj()
}

pub(super) fn with_depth(m: Obj<lean::MetavarContext>, depth: u32, floor: u32) -> Obj<lean::MetavarContext> {
    if m.borrow().depth().to_machine::<u32>() == Some(depth)
        && m.borrow().level_assign_depth().to_machine::<u32>() == Some(floor) { return m; }
    let mut m = m.into_mut();
    m.set_depth(Obj::<lean_rt::view::Nat>::of_u64(depth as u64));
    m.set_level_assign_depth(Obj::<lean_rt::view::Nat>::of_u64(floor as u64));
    m.into_obj()
}

/// An assignment can survive the removal of its declaration. Only a declared
/// universe has an index in the projected Lean context.
pub(super) fn project_level_decl(m: Obj<lean::MetavarContext>, id: Ref<'_, lean::Name>, depth: u32, index: impl FnOnce() -> usize) -> Obj<lean::MetavarContext> {
    if depth == u32::MAX { erase_field(m, mctx::LDECLS, id) } else { add_level_decl(m, id, depth, index()) }
}

/// Insert the level declaration of `id` (borrowed) into `m` (owned) at its original depth and index.
pub(super) fn add_level_decl(m: Obj<lean::MetavarContext>, id: Ref<'_, lean::Name>, depth: u32, index: usize) -> Obj<lean::MetavarContext> {
    let mut m = m.into_mut();
    let decl = Obj::ctor(0, [Obj::<lean_rt::view::Nat>::of_u64(depth as u64).erase(), Obj::<lean_rt::view::Nat>::of_u64(index as u64).erase()], 0);
    m.update_l_decls(|map| insert_map(map, IdKeys, id.to_owned(), decl));
    m.into_obj()
}

/// Insert the expression declaration at its original depth and index. Consumes the context and
/// declaration fields, borrowing only the metavariable ID.
/// `MetavarDecl.numScopeArgs` of Lean declaration `d`: how many arguments of the metavariable's applications come
/// from `elimMVarDeps`, which `isDefEqMVarSelf`'s constant approximation needs.
fn num_scope_args(d: Ref<'_, lean::MetavarDecl>) -> R<u32> {
    small(d.num_scope_args(), "metavariable scope argument count out of range")
}

/// Natural number `n`, which `message` names when it is out of `T`'s range.
fn small<T: TryFrom<u64>>(n: Ref<'_, Nat>, message: &str) -> R<T> {
    n.to_machine().ok_or_else(|| Trap(message.into()))
}

/// Declare `id` (borrowed) in `m` (owned) by `decl`, its user name in the user-name table.
pub(super) fn add_expr_decl(m: Obj<lean::MetavarContext>, id: Ref<'_, lean::Name>, decl: Obj<lean::MetavarDecl>) -> Obj<lean::MetavarContext> {
    let name = decl.borrow().user_name();
    let for_table = (!name.is_scalar()).then(|| name.to_owned());
    let m = add_decl_of(m, id, decl);
    match for_table {
        Some(name) => add_user_name(m, name, id),
        None => m,
    }
}

/// `MetavarDecl` of its parts.
#[allow(clippy::too_many_arguments)]
pub(super) fn expr_decl(user_name: Obj<lean::Name>, lctx: Obj<lean::LocalContext>, insts: Obj<lean_rt::view::Array<lean::LocalInstance>>,
    ty: Obj<lean::Expr>, kind: u8, num_scope_args: usize, depth: u32, index: usize) -> Obj<lean::MetavarDecl> {
    let nat = |n: usize| Obj::<lean_rt::view::Nat>::small(n);
    Obj::<lean::MetavarDecl>::new(user_name, lctx, ty, nat(depth as usize), insts, kind, nat(num_scope_args), nat(index))
}

/// Declare requested universes in first-use order and follow their assignments,
/// including any new dependencies those assignments expose.
fn add_levels<C: Core>(rt: &mut Rt<MetaHost<C>>, m: Obj<lean::MetavarContext>, v: (IdSet, IdSet, usize), mut check: Vec<u32>, counter: &mut usize,
    written: &mut LevelWrites) -> R<(Obj<lean::MetavarContext>, IdSet, IdSet)> {
    let (mut m, (mut lmvars, mut lopen, mut cursor)) = (m, v);
    loop {
        while cursor < rt.host.sync.inputs.ids.len() {
            // The input can predate a nested call that rebound its name.
            let requested = rt.host.sync.inputs.ids[cursor];
            let i = super::handles::visible_level_id(&mut rt.host, requested);
            cursor += 1;
            let depth = rt.elab().m.lmvar_depth(i);
            if depth == u32::MAX {
                continue;
            }
            if lmvars.insert(i) {
                let index = rt.host.sync.level_indices.declare(i, counter);
                let name = super::handles::level_name(&mut rt.host, i);
                m = add_level_decl(m, name.borrow(), depth, index);
                written.declared.push((i, depth));
                lopen.insert(i);
                check.push(i);
            }
        }
        if check.is_empty() {
            return Ok((m, lmvars, lopen));
        }
        for i in std::mem::take(&mut check) {
            if let Some(l) = rt.elab().m.lassignment(i) {
                let name = super::handles::level_name(&mut rt.host, i);
                super::handles::expose_level(&mut rt.host, l);
                let v = super::handles::level(&mut rt.host, l);
                m = assign_level(m, name.borrow(), v);
                written.assigned.push((i, l));
                lopen.remove(&i);
            }
        }
    }
}

/// The universe declarations and assignments [`add_levels`] writes.
#[derive(Default)]
struct LevelWrites {
    declared: Vec<(u32, u32)>,
    assigned: Vec<(u32, crate::level::Level)>,
}

/// Start a write-back from version `seq`'s context `m` (consumed), whose universe maps are the version's (`v` its
/// universe metavariables, `fresh` its open ones assigned since), from the universe metavariables the last write-back
/// from the version added ([`LevelExtension`]), when the engine still has what it wrote.
fn continue_levels<C: Core>(rt: &mut Rt<MetaHost<C>>, seq: u64, m: Obj<lean::MetavarContext>, v: (IdSet, IdSet, usize), fresh: Vec<u32>,
    counter: &mut usize, written: &mut LevelWrites) -> (Obj<lean::MetavarContext>, (IdSet, IdSet, usize), Vec<u32>) {
    let base = level_maps(m.borrow());
    let (el, sync) = rt.host.elab_and_sync();
    let Some(x) = sync.level_extensions.get(&seq) else { return (m, v, fresh) };
    let holds = x.base == base && x.requested == sync.inputs.ids.len()
        && x.declared.iter().take(x.requested).map(|&(i, _)| i).eq(sync.inputs.ids.iter().copied())
        && x.assigned.iter().all(|&(i, l)| el.m.lassignment(i) == Some(l))
        && x.declared.iter().all(|&(i, d)| el.m.lmvar_depth(i) == d);
    if !holds { return (m, v, fresh) }
    // Its open universe metavariables the engine has assigned since are written now.
    let fresh: Vec<u32> = x.lopen.iter().filter(|&i| el.m.lassignment(i).is_some()).collect();
    *counter = (*counter).max(x.lcounter);
    written.declared.extend_from_slice(&x.declared);
    written.assigned.extend_from_slice(&x.assigned);
    let mut m = m.into_mut();
    m.set_l_decls(x.l_decls.clone());
    m.set_l_assignment(x.l_assignment.clone());
    ((m.into_obj()), (x.lmvars.clone(), x.lopen.clone(), x.requested), fresh)
}

/// Add engine metavariable `i`'s delayed assignment to `m` (consumed): `{ fvars, mvarIdPending }`.
fn add_delayed<C: Core>(rt: &mut Rt<MetaHost<C>>, m: Obj<lean::MetavarContext>, i: u32) -> R<Obj<lean::MetavarContext>> {
    let d = rt.elab().m.delayed(i).unwrap().clone();
    add_delayed_value(rt, m, i, &d)
}

fn add_delayed_value<C: Core>(rt: &mut Rt<MetaHost<C>>, m: Obj<lean::MetavarContext>, i: u32, d: &crate::meta::Delayed) -> R<Obj<lean::MetavarContext>> {
    let xs: Vec<_> = d.fvars.iter().map(|&x| {
        let e = rt.elab().m.st().fvar(x);
        super::boundary::lean_expr(&mut rt.host, e)
    }).collect();
    let pending = mvar_name(&mut rt.host, d.pending);
    let name = mvar_name(&mut rt.host, i);
    let da = Obj::<lean::DelayedMetavarAssignment>::new(Obj::array_of(xs.into_iter()), pending);
    Ok(assign_delayed(m, name.borrow(), da))
}

/// Add engine metavariable `i`'s declaration to `m` (consumed) at `index`.
fn add_decl<C: Core>(rt: &mut Rt<MetaHost<C>>, m: Obj<lean::MetavarContext>, i: u32, index: usize) -> R<Obj<lean::MetavarContext>> {
    let d = rt.elab().m.mdecl(i).clone();
    add_captured_decl(rt, m, i, &d, index)
}

fn add_captured_decl<C: Core>(rt: &mut Rt<MetaHost<C>>, m: Obj<lean::MetavarContext>, i: u32, d: &crate::meta::MVarDecl, index: usize) -> R<Obj<lean::MetavarContext>> {
    let name = mvar_name(&mut rt.host, i);
    let un = super::syntax::lean_name_owned(&mut rt.host, d.user_name);
    let lctx = lean_lctx(rt, d.lctx)?;
    let insts = lean_insts(rt, d.lctx)?;
    let ty = super::boundary::lean_expr(&mut rt.host, d.ty);
    let decl = expr_decl(un, lctx, insts, ty, kind_byte(d.kind) as u8, d.num_scope_args as usize, d.depth, index);
    Ok(add_expr_decl(m, name.borrow(), decl))
}

/// The entries of map `new` that map `old` lacks or maps to another value (keys are names, with `old`'s value, held:
/// its version may be restored before the entry is read); `removed` when `old` has keys `new` lacks.
fn phm_added_ext<'m, V>(old: Ref<'_, PhmNode<lean::Name, V>>, new: Ref<'m, PhmNode<lean::Name, V>>, out: &mut Vec<Change<'m, V>>) -> bool {
    let mut changes = Vec::new();
    if !super::phm::phm_diff_ext(Some(old), new, &|x, y| x.eq(y), &mut changes) {
        return false;
    }
    out.extend(changes.into_iter().map(|(k, v, o)| (k, v, o.map(Ref::to_owned))));
    true
}

/// Whether metavariable declaration `d` of engine metavariable `j` declares one of another type: a context
/// that starts over from an earlier one can reuse both a name and its declaration index.
fn retyped<C: Core>(rt: &mut Rt<MetaHost<C>>, j: u32, old: Ref<'_, lean::MetavarDecl>, d: Ref<'_, lean::MetavarDecl>, moved: &FxHashMap<Expr, Expr>) -> R<bool> {
    if old.type_().same(d.type_()) {
        return Ok(false);
    }
    let ctx = rt.elab().m.mdecl(j).lctx;
    let ty = to_expr_moved(rt, ctx, d.type_().erase(), moved)?;
    let m = &mut rt.elab().m;
    let a = m.mdecl(j).ty;
    let (a, b) = (m.instantiate_mvars(a), m.instantiate_mvars(ty));
    Ok(a != b)
}

/// Both Lean constructors and native term handles use the declarations of `ctx`.
fn to_expr_in<C: Core>(rt: &mut Rt<MetaHost<C>>, ctx: Ctx, o: Ref<'_>) -> R<Expr> {
    let e = to_expr(&mut rt.host, o)?;
    Ok(rt.elab().m.fvars_in_context(ctx, e))
}

/// The store term of `o` with the metavariables `moved` maps replaced: terms made through a name before this
/// synchronization gave it a metavariable of its own.
fn to_expr_moved<C: Core>(rt: &mut Rt<MetaHost<C>>, ctx: Ctx, o: Ref<'_>, moved: &FxHashMap<Expr, Expr>) -> R<Expr> {
    let e = to_expr_in(rt, ctx, o)?;
    if moved.is_empty() {
        return Ok(e);
    }
    Ok(rt.elab().m.st().replace(e, &mut |st, sub, _| match st.get(sub) {
        E::MVar(_) => moved.get(&sub).copied(),
        _ => None,
    }))
}

/// Field `i` of `o`, a natural number.
fn nat_field(o: Ref<'_>, i: usize) -> R<Ref<'_, Nat>> {
    o.field(i).downcast::<Nat>().map_err(Trap)
}

fn meta_depth(n: Ref<'_, Nat>) -> R<u32> {
    small(n, "metavariable depth out of range")
}

fn meta_index(n: Ref<'_, Nat>) -> R<usize> {
    small(n, "metavariable index out of range")
}

/// Put the engine at the synchronized depth `d`.
fn set_depth<C: Core>(rt: &mut Rt<MetaHost<C>>, d: usize) {
    let d = u32::try_from(d).expect("metavariable depth out of range");
    rt.elab().m.set_mctx_depth(d);
    rt.host.sync.depth = d as usize;
}

/// Restore a version's engine state, depth and names, including after an interrupted synchronization.
/// The later versions leave the path.
pub fn restore_version<C: Core>(rt: &mut Rt<MetaHost<C>>, i: usize) {
    rt.host.sync.release_above(i + 1);
    enter_version(rt, i);
}

/// Return to the frame's base as its Lean code ends, dropping the other versions.
pub fn restore_base<C: Core>(rt: &mut Rt<MetaHost<C>>) {
    let sync = &mut rt.host.sync;
    assert!(sync.floors.is_empty(), "cannot restore frame base while a callback floor is active");
    sync.base_floor = 0;
    sync.base_watermark = 0;
    sync.truncate_versions_drop(1);
    sync.held.clear();
    enter_version(rt, 0);
}

/// Restore a held version, which becomes the current one: the versions after those synchronized before it leave the
/// path.
fn restore_held<C: Core>(rt: &mut Rt<MetaHost<C>>, v: Version<C::Point>) {
    let sync = &mut rt.host.sync;
    let keep = sync.versions.partition_point(|w| w.seq < v.seq);
    assert!(sync.floors.last().is_none_or(|f| keep > f.index), "held restore cannot go below an active call floor");
    sync.release_above(keep);
    sync.push_version(v);
    let i = sync.versions.len() - 1;
    enter_version(rt, i);
}

/// Bring the engine, the depth and the names to version `i`, the last of the path.
/// `MetavarContext` restores (`Meta.setMCtx`, `Meta.SavedState.restore`, `base_of`) do not touch
/// `Term.State`: native term state follows Lean's `Term.State` versions in `boundary::TermStates`.
fn enter_version<C: Core>(rt: &mut Rt<MetaHost<C>>, i: usize) {
    let v = &rt.host.sync.versions[i];
    let floor = v.context().level_assign_depth().to_machine::<u32>().expect("a synchronized level depth");
    let (point, depth, renamed) = (v.point.clone().expect("a live synchronized context"), v.depth, v.renamed.clone());
    if rt.elab().m.goto_point(&point) {
        // The trail holds its state again: a point on it restores it without replaying.
        let point = rt.elab().m.point();
        rt.host.sync.versions[i].point = Some(point);
    }
    set_depth(rt, depth);
    rt.elab().m.set_level_floor(floor);
    rt.host.hs.rename_to(&renamed);
    // A restored Lean context includes its own declarations, never pending
    // projections from the branch we just left.
    begin_level_scope(rt);
    rt.host.sync.scanned_revision = None;
}

/// The metavariable context and postponed constraints are separate fields of Meta.State.
fn with_postponed<C: Core, T>(rt: &mut Rt<MetaHost<C>>, f: impl FnOnce(&mut Rt<MetaHost<C>>) -> T) -> T {
    let postponed = rt.elab().m.replace_postponed_levels(Vec::new());
    let r = f(rt);
    rt.elab().m.replace_postponed_levels(postponed);
    r
}

/// What a metavariable context adds to a version's: the entries of its maps the version lacks or maps otherwise.
/// An entry a metavariable context adds to a version's: its name, its value and the version's value, if any.
type Change<'m, V> = (Ref<'m, lean::Name>, Ref<'m, V>, Option<Obj<V>>);

struct Added<'m> {
    decls: Vec<Change<'m, lean::MetavarDecl>>,
    assigns: Vec<Change<'m, lean::Expr>>,
    delayed: Vec<Change<'m, lean::DelayedMetavarAssignment>>,
    /// `{ depth, index }` of a universe metavariable.
    ldecls: Vec<Change<'m, Any>>,
    lassigns: Vec<Change<'m, lean::Level>>,
}

/// Whether all five synchronized maps of `m` are empty.
fn maps_empty(m: Ref<'_, lean::MetavarContext>) -> bool {
    use super::phm::phm_empty as none;
    none(m.decls()) && none(m.e_assignment()) && none(m.d_assignment()) && none(m.l_decls()) && none(m.l_assignment())
}

/// Whether context `m` is a context made from nothing: its counters at zero and its maps empty. Every declaration
/// counts, so a context with a nonzero counter is decided at once, and a non-empty map at its first entry.
fn is_empty(m: Ref<'_, lean::MetavarContext>) -> bool {
    m.mvar_counter().to_machine::<u64>() == Some(0) && m.lmvar_counter().to_machine::<u64>() == Some(0)
        && maps_empty(m)
}

/// Whether any key in `m`'s five maps is already bound to an engine metavariable.
fn names_engine_mctx(hs: &super::handles::Handles, m: Ref<'_, lean::MetavarContext>) -> bool {
    use super::phm::phm_visit;
    let mvars = hs.mvar_bindings();
    let lmvars = hs.lmvar_bindings();
    !phm_visit(m.decls(), &mut |k, _| !mvars.contains_key(&NameRef(k)))
        || !phm_visit(m.l_decls(), &mut |k, _| !lmvars.contains_key(&NameRef(k)))
        || !phm_visit(m.e_assignment(), &mut |k, _| !mvars.contains_key(&NameRef(k)))
        || !phm_visit(m.d_assignment(), &mut |k, _| !mvars.contains_key(&NameRef(k)))
        || !phm_visit(m.l_assignment(), &mut |k, _| !lmvars.contains_key(&NameRef(k)))
}

/// A fresh `MetaM.run'` starts both counters at zero. Erasing declarations preserves them.
/// A reset can be visible in a counter alone when the run allocated variables of just one kind.
fn starts_before(m: Ref<'_, lean::MetavarContext>, base: Ref<'_, lean::MetavarContext>) -> bool {
    use super::phm::phm_visit;
    let exprs = base.mvar_counter().to_machine::<usize>().unwrap_or(usize::MAX);
    let levels = base.lmvar_counter().to_machine::<usize>().unwrap_or(usize::MAX);
    m.mvar_counter().to_machine::<usize>().is_some_and(|n| n < exprs)
        || m.lmvar_counter().to_machine::<usize>().is_some_and(|n| n < levels)
        || (exprs > 0 && !phm_visit(m.decls(), &mut |_, d| d.index_().to_machine::<usize>().is_none_or(|i| i >= exprs)))
        || (levels > 0 && !phm_visit(m.l_decls(), &mut |_, d| {
            nat_field(d, 1).ok().and_then(|n| n.to_machine::<usize>()).is_none_or(|i| i >= levels)
        }))
}

/// With no names at the floor, distinguish a new run from a caller that erased
/// all its declarations. For each kind, a new run either has a zero counter or
/// declares index zero. A sibling's counters say nothing about this branch.
fn starts_at_zero(m: Ref<'_, lean::MetavarContext>) -> bool {
    use super::phm::phm_visit;
    (m.mvar_counter().small() == Some(0) || !phm_visit(m.decls(), &mut |_, d| d.index_().small() != Some(0)))
        && (m.lmvar_counter().small() == Some(0) || !phm_visit(m.l_decls(), &mut |_, d| {
            nat_field(d, 1).ok().and_then(|n| n.small()) != Some(0)
        }))
}

/// What `m` adds to the version context `base`, when `m` extends it: it has every entry `base` has.
fn extension<'m>(base: Ref<'_, lean::MetavarContext>, m: Ref<'m, lean::MetavarContext>) -> Option<Added<'m>> {
    let mut a = Added { decls: Vec::new(), assigns: Vec::new(), delayed: Vec::new(), ldecls: Vec::new(), lassigns: Vec::new() };
    if !phm_added_ext(base.l_assignment(), m.l_assignment(), &mut a.lassigns)
        || !phm_added_ext(base.d_assignment(), m.d_assignment(), &mut a.delayed)
        || !phm_added_ext(base.l_decls(), m.l_decls(), &mut a.ldecls)
        || !phm_added_ext(base.e_assignment(), m.e_assignment(), &mut a.assigns)
        || !phm_added_ext(base.decls(), m.decls(), &mut a.decls)
    {
        return None;
    }
    Some(a)
}

fn phm_added_all<'m, V>(old: Option<Ref<'_, PhmNode<lean::Name, V>>>, new: Ref<'m, PhmNode<lean::Name, V>>, out: &mut Vec<Change<'m, V>>) -> bool {
    let mut raw = Vec::new();
    let mut removed = false;
    super::phm::phm_diff(old, new, &|a, b| a.eq(b), &mut raw, &mut removed);
    out.extend(raw.into_iter().map(|(k, v, o)| (k, v, o.map(|x| x.to_owned()))));
    removed
}

#[derive(Default)]
struct Removed {
    decls: Vec<Obj<lean::Name>>,
    assigns: Vec<Obj<lean::Name>>,
    delayed: Vec<Obj<lean::Name>>,
    ldecls: Vec<Obj<lean::Name>>,
    lassigns: Vec<Obj<lean::Name>>,
}

fn phm_removed_keys<V>(
    old: Ref<'_, PhmNode<lean::Name, V>>,
    new: Ref<'_, PhmNode<lean::Name, V>>,
    out: &mut Vec<Obj<lean::Name>>,
) {
    let mut rev = Vec::new();
    let mut unused = false;
    super::phm::phm_diff(Some(new), old, &|a, b| a.eq(b), &mut rev, &mut unused);
    out.extend(rev.into_iter().filter(|(_, _, in_new)| in_new.is_none()).map(|(k, _, _)| k.to_owned()));
}

/// All entries of `m` that `base` (or empty when `None`) lacks or maps to another object.
fn forward_diff<'m>(base: Option<Ref<'_, lean::MetavarContext>>, m: Ref<'m, lean::MetavarContext>) -> Added<'m> {
    let mut a = Added { decls: Vec::new(), assigns: Vec::new(), delayed: Vec::new(), ldecls: Vec::new(), lassigns: Vec::new() };
    phm_added_all(base.map(|b| b.l_assignment()), m.l_assignment(), &mut a.lassigns);
    phm_added_all(base.map(|b| b.d_assignment()), m.d_assignment(), &mut a.delayed);
    phm_added_all(base.map(|b| b.l_decls()), m.l_decls(), &mut a.ldecls);
    phm_added_all(base.map(|b| b.e_assignment()), m.e_assignment(), &mut a.assigns);
    phm_added_all(base.map(|b| b.decls()), m.decls(), &mut a.decls);
    a
}

/// Bidirectional diff `(base -> m)` across all five maps using `phm_diff` forward and (only when keys
/// were removed) in reverse.
fn full_diff<'m>(base: Ref<'_, lean::MetavarContext>, m: Ref<'m, lean::MetavarContext>) -> (Added<'m>, Removed) {
    let mut a = Added { decls: Vec::new(), assigns: Vec::new(), delayed: Vec::new(), ldecls: Vec::new(), lassigns: Vec::new() };
    let mut r = Removed::default();
    if phm_added_all(Some(base.l_assignment()), m.l_assignment(), &mut a.lassigns) {
        phm_removed_keys(base.l_assignment(), m.l_assignment(), &mut r.lassigns);
    }
    if phm_added_all(Some(base.d_assignment()), m.d_assignment(), &mut a.delayed) {
        phm_removed_keys(base.d_assignment(), m.d_assignment(), &mut r.delayed);
    }
    if phm_added_all(Some(base.l_decls()), m.l_decls(), &mut a.ldecls) {
        phm_removed_keys(base.l_decls(), m.l_decls(), &mut r.ldecls);
    }
    if phm_added_all(Some(base.e_assignment()), m.e_assignment(), &mut a.assigns) {
        phm_removed_keys(base.e_assignment(), m.e_assignment(), &mut r.assigns);
    }
    if phm_added_all(Some(base.decls()), m.decls(), &mut a.decls) {
        phm_removed_keys(base.decls(), m.decls(), &mut r.decls);
    }
    (a, r)
}

impl Added<'_> {
    /// Whether it gives a metavariable the version assigns another value.
    fn reassigns(&self) -> bool {
        self.assigns.iter().any(|c| c.2.is_some()) || self.delayed.iter().any(|c| c.2.is_some()) || self.lassigns.iter().any(|c| c.2.is_some())
    }
}

fn delayed_eq<C: Core>(
    rt: &mut Rt<MetaHost<C>>,
    a: Ref<'_, lean::DelayedMetavarAssignment>,
    b: Ref<'_, lean::DelayedMetavarAssignment>,
) -> R<bool> {
    if a.same(b) {
        return Ok(true);
    }
    if !lean_rt::name::eq(a.mvar_id_pending(), b.mvar_id_pending()) {
        return Ok(false);
    }
    let (fa, fb) = (a.fvars(), b.fvars());
    if fa.len() != fb.len() {
        return Ok(false);
    }
    for (x, y) in fa.iter().zip(fb.iter()) {
        if !super::terms::expr_eq(rt, x, y, true)? {
            return Ok(false);
        }
    }
    Ok(true)
}

/// Whether every reassigned entry in `a` is syntactically equal (including binders) to the version's
/// value. When true, drops those no-op entries from `a` and records `hs.lean_assigned_values` if any
/// rebuilt Lean constructor replaced an external handle.
fn equal_reassignments<C: Core>(rt: &mut Rt<MetaHost<C>>, a: &mut Added<'_>) -> R<bool> {
    let mut saw_lean_expr = false;
    for (_, new, old) in &a.assigns {
        if let Some(old) = old {
            if !super::terms::expr_eq(rt, *new, old.borrow(), true)? {
                return Ok(false);
            }
            saw_lean_expr |= !new.is_external();
        }
    }
    for (_, new, old) in &a.lassigns {
        if let Some(old) = old {
            if !super::terms::level_eq(rt, *new, old.borrow())? {
                return Ok(false);
            }
        }
    }
    for (_, new, old) in &a.delayed {
        if let Some(old) = old {
            if !delayed_eq(rt, *new, old.borrow())? {
                return Ok(false);
            }
        }
    }
    if saw_lean_expr {
        rt.host.hs.lean_assigned_values = true;
    }
    a.assigns.retain(|c| c.2.is_none());
    a.lassigns.retain(|c| c.2.is_none());
    a.delayed.retain(|c| c.2.is_none());
    Ok(true)
}

enum Base<'m> {
    /// `m` monotonically extends `versions[i]` (with equal-value rebuilds already verified and stripped).
    Extend(usize, Added<'m>),
    /// `m` is a detached `MetaM` run made from nothing; keep the active path untouched above it.
    Independent(Added<'m>),
    /// `m` differs from `versions[floor]` by non-equal reassignments, erasures or pre-floor provenance.
    Reconcile(usize, Added<'m>, Removed),
}

/// Whether `base_addr` is restorable at or above the active `(floor, watermark)`.
fn alias_base_restorable<C: Core>(sync: &Sync<C>, base_addr: usize, top: usize, floor: usize, watermark: u64) -> bool {
    sync.versions[top].addr() == base_addr
        || sync.find_version_by_addr(base_addr).is_some_and(|i| i >= floor)
        || sync.held.get(&base_addr).is_some_and(|v| v.seq >= watermark)
}

/// If `addr` is a live `CompressedAlias` whose `base` is at or above `(floor, watermark)`, restore
/// `base`, replay the compressed reassignments onto the engine, and record the compressed context
/// as the new top `Version`.
fn restore_compressed_alias<C: Core>(
    rt: &mut Rt<MetaHost<C>>,
    addr: usize,
    floor: usize,
    watermark: u64,
) -> R<bool> {
    let Some(alias) = rt.host.sync.compressed.get(&addr).cloned() else {
        return Ok(false);
    };
    let top = rt.host.sync.versions.len() - 1;
    let base_addr = alias.base.borrow().addr();
    let restored = if rt.host.sync.versions[top].addr() == base_addr {
        true
    } else if let Some(i) = rt.host.sync.find_version_by_addr(base_addr).filter(|&i| i >= floor) {
        with_postponed(rt, |rt| restore_version(rt, i));
        true
    } else if rt.host.sync.held.get(&base_addr).is_some_and(|v| v.seq >= watermark) {
        let v = rt.host.sync.held.remove(&base_addr).expect("a held version");
        with_postponed(rt, |rt| restore_held(rt, v));
        true
    } else {
        false
    };
    if !restored {
        return Ok(false);
    }
    for (name, new_val) in &alias.exprs {
        if !new_val.borrow().is_external() {
            rt.host.hs.lean_assigned_values = true;
        }
        if let Some(&j) = rt.host.hs.mvar_bindings().get(&NameRef(name.borrow()))
            && rt.elab().m.assignment(j).is_some()
        {
            let ctx = rt.elab().m.mdecl(j).lctx;
            let x = to_expr_in(rt, ctx, new_val.borrow().erase())?;
            if rt.elab().m.assignment(j) != Some(x) {
                rt.elab().m.reassign_pub(j, x);
            }
        }
    }
    for (id, new_lvl) in &alias.levels {
        if let Some(&j) = rt.host.hs.lmvar_bindings().get(&NameRef(id.borrow()))
            && rt.elab().m.lassignment(j).is_some()
        {
            let lv = super::handles::to_level(&mut rt.host, new_lvl.borrow().erase())?;
            if rt.elab().m.lassignment(j) != Some(lv) {
                rt.elab().m.lreassign_pub(j, lv);
            }
        }
    }
    rt.host.sync.compressed.remove(&addr);
    if let Some(last) = rt.host.sync.versions.last() {
        let scan_open = pending_writes(rt, last);
        let open = last.open.clone();
        let lmvars = last.lmvars.clone();
        let lopen = last.lopen.clone();
        let depth = last.depth;
        let declared = last.declared.clone();
        let point = rt.elab().m.point();
        let mvars = rt.elab().m.num_mvars();
        let renamed = rt.host.hs.renames();
        rt.host.sync.record(Version {
            obj: Some(alias.out),
            point: Some(point),
            seq: 0,
            mvars,
            open,
            lmvars,
            lopen,
            depth,
            declared,
            renamed,
            clamped: false,
            scan_open,
        });
        rt.host.sync.scanned_revision = None;
    }
    Ok(true)
}

/// Probe up to `MAX_ALIAS_BASE_PROBES` newest live compressed aliases whose base is at or above
/// `(floor, watermark)` as a base for `m`.
fn probe_compressed_aliases<'m, C: Core>(
    rt: &mut Rt<MetaHost<C>>,
    m: Ref<'m, lean::MetavarContext>,
    top: usize,
    floor: usize,
    watermark: u64,
) -> R<Option<Base<'m>>> {
    const MAX_ALIAS_BASE_PROBES: usize = 16;
    if rt.host.sync.compressed.is_empty() {
        return Ok(None);
    }
    let mut aliases: Vec<(u64, usize)> = rt.host.sync.compressed.iter()
        .filter(|(_, a)| alias_base_restorable(&rt.host.sync, a.base.borrow().addr(), top, floor, watermark))
        .map(|(&k, a)| (a.seq, k))
        .collect();
    aliases.sort_unstable_by(|a, b| b.cmp(a));
    for (_, k) in aliases.into_iter().take(MAX_ALIAS_BASE_PROBES) {
        let alias_out = rt.host.sync.compressed[&k].out.clone();
        let Some(mut a) = extension(alias_out.borrow(), m) else { continue };
        if !a.reassigns() || equal_reassignments(rt, &mut a)? {
            if restore_compressed_alias(rt, k, floor, watermark)? {
                return Ok(Some(Base::Extend(rt.host.sync.versions.len() - 1, a)));
            }
        }
    }
    Ok(None)
}

/// Find the version `m` (borrowed) continues from, bounded below by the active floor `(floor, watermark)`.
/// Restores only versions at or above `floor` (and held versions with `seq >= watermark`).
fn base_of<'m, C: Core>(
    rt: &mut Rt<MetaHost<C>>,
    m: Ref<'m, lean::MetavarContext>,
    top: usize,
    floor: usize,
    watermark: u64,
) -> R<Base<'m>> {
    let floor_maps_empty = maps_empty(rt.host.sync.versions[floor].context());
    let mut sibling = false;
    // Check `versions[top]` first, then probe live compressed aliases before walking any older
    // version `i < top`, so a Lean-side extension of a compressed alias never rolls back past it
    // even when `versions[top]` has no object or is empty.
    if top >= floor {
        if let Some(base) = rt.host.sync.versions[top].obj.as_ref()
            && !(top > floor && is_empty(base.borrow()))
        {
            if let Some(mut a) = extension(base.borrow(), m) {
                if !a.reassigns() || equal_reassignments(rt, &mut a)? {
                    return Ok(Base::Extend(top, a));
                }
                sibling = true;
            }
        }
    }
    if let Some(found) = probe_compressed_aliases(rt, m, top, floor, watermark)? {
        return Ok(found);
    }
    let mut live_pos = rt.host.sync.live_versions.len();
    while live_pos > 0 {
        live_pos -= 1;
        let i = rt.host.sync.live_versions[live_pos];
        if i >= top { continue; }
        if i < floor { break; }
        // Defer a universal match against a map-empty floor when newer versions sit above it,
        // so detached MetaM runs are recognized before rolling back post-floor native state.
        if i == floor && floor_maps_empty && top > floor {
            break;
        }
        let Some(base) = rt.host.sync.versions[i].obj.as_ref() else { continue };
        // Every context extends an empty one: skip detached empty versions above the floor.
        if i > floor && is_empty(base.borrow()) { continue; }
        if let Some(mut a) = extension(base.borrow(), m) {
            if !a.reassigns() || equal_reassignments(rt, &mut a)? {
                return Ok(Base::Extend(i, a));
            }
            sibling = true;
        }
    }
    if sibling {
        let mut held: Vec<(u64, usize)> = rt.host.sync.held.iter()
            .filter(|(_, v)| v.seq >= watermark)
            .map(|(&k, v)| (v.seq, k))
            .collect();
        held.sort_unstable_by(|a, b| b.cmp(a));
        for (_, k) in held {
            let Some(mut a) = extension(rt.host.sync.held[&k].context(), m) else { continue };
            if !a.reassigns() || equal_reassignments(rt, &mut a)? {
                let v = rt.host.sync.held.remove(&k).expect("a held version");
                with_postponed(rt, |rt| restore_held(rt, v));
                return Ok(Base::Extend(rt.host.sync.versions.len() - 1, a));
            }
        }
    }
    // Recognize detached `MetaM` runs (started from `{}`) before matching a map-empty floor or
    // reconciling against `versions[floor]`, preserving newer post-floor state on the active path.
    if (top > floor || !floor_maps_empty) && !names_engine_mctx(&rt.host.hs, m) {
        let detached = if maps_empty(m) {
            is_empty(m)
        } else if floor_maps_empty {
            starts_at_zero(m)
        } else {
            starts_before(m, rt.host.sync.versions[floor].context())
        };
        if detached {
            return Ok(Base::Independent(forward_diff(None, m)));
        }
    }
    if floor_maps_empty && top == floor {
        return Ok(Base::Extend(floor, forward_diff(None, m)));
    }
    if floor < rt.host.sync.versions.len() - 1 {
        with_postponed(rt, |rt| restore_version(rt, floor));
    }
    let (added, removed) = full_diff(rt.host.sync.versions[floor].context(), m);
    Ok(Base::Reconcile(floor, added, removed))
}

/// Lean declaration `d`'s context, type (with the metavariables `moved` maps replaced), user name and kind.
fn declared_as<C: Core>(rt: &mut Rt<MetaHost<C>>, d: Ref<'_, lean::MetavarDecl>, moved: &FxHashMap<Expr, Expr>) -> R<(Ctx, Expr, crate::name::Name, MKind)> {
    let c = to_ctx_typed(rt, d.lctx())?;
    let ty = to_expr_moved(rt, c, d.type_().erase(), moved)?;
    let user_name = native_name_ref(&mut rt.host, d.user_name());
    Ok((c, ty, user_name, kind_of(d.kind())))
}

/// Bring the engine in line with Lean's metavariable context `m` (borrowed).
pub fn sync<C: Core>(rt: &mut Rt<MetaHost<C>>, m: Ref<'_, lean::MetavarContext>) -> R<()> {
    let floor = meta_depth(m.level_assign_depth())?;
    let t = rt.profile.is_some().then(crate::instr::count);
    let previous = rt.host.sync.importing.take();
    let result = sync_go(rt, m);
    rt.host.sync.importing = previous;
    // A failed conversion can cache aliases under the incoming declarations
    // without advancing the version that identifies the current context.
    if result.is_err() { resume_inputs(rt); }
    if let Some(t) = t { rt.host.sync_instr += crate::instr::count() - t; }
    result?;
    rt.elab().m.set_level_floor(floor);
    Ok(())
}

fn sync_go<C: Core>(rt: &mut Rt<MetaHost<C>>, mc: Ref<'_, lean::MetavarContext>) -> R<()> {
    {
        let counter = meta_index(mc.mvar_counter())?;
        let lcounter = meta_index(mc.lmvar_counter())?;
        let sync = &mut rt.host.sync;
        sync.expr_indices.next = sync.expr_indices.next.max(counter);
        sync.level_indices.next = sync.level_indices.next.max(lcounter);
    }
    // Every context Lean code synchronizes extends a version: a native frame's base, or a task's (`switch_task`). A
    // program's own Lean code (its `main` running MetaM, as stock's metadata exporter does) runs outside every native
    // frame: its contexts, made from nothing, extend a base recorded for it as a frame's is.
    if rt.host.sync.versions.is_empty() {
        if !super::running_program() {
            return trap("Lean code synchronized a metavariable context outside any native frame or task");
        }
        drop(record_base(rt)?);
    }
    let top = rt.host.sync.versions.len() - 1;
    let (floor, watermark) = rt.host.sync.floor();
    let addr = mc.addr();
    if rt.host.sync.versions[top].addr() == addr {
        return Ok(());
    }
    if let Some(i) = rt.host.sync.find_version_by_addr(addr).filter(|&i| i >= floor) {
        if rt.trace_frames {
            eprintln!("[sync] restore version {i} of {top}");
        }
        // A context Lean restored at or above the active floor.
        with_postponed(rt, |rt| restore_version(rt, i));
        return Ok(());
    }
    if rt.host.sync.held.get(&addr).is_some_and(|v| v.seq >= watermark) {
        let v = rt.host.sync.held.remove(&addr).expect("a held version");
        if rt.trace_frames {
            eprintln!("[sync] restore a held version ({} others held)", rt.host.sync.held.len());
        }
        // A context Lean held while it went back to an earlier one (created after the active floor).
        with_postponed(rt, |rt| restore_held(rt, v));
        return Ok(());
    }
    if restore_compressed_alias(rt, addr, floor, watermark)? {
        return Ok(());
    }
    let clamped =
        rt.host.sync.versions[..floor].iter().any(|v| v.obj.as_ref().is_some_and(|o| o.borrow().addr() == addr))
        || rt.host.sync.held.contains_key(&addr);
    let (i, independent, added, removed) = match base_of(rt, mc, top, floor, watermark)? {
        Base::Extend(i, added) => (i, false, added, Removed::default()),
        Base::Independent(added) => (0, true, added, Removed::default()),
        Base::Reconcile(i, added, removed) => (i, false, added, removed),
    };
    let Added { decls, ldecls, assigns, delayed, lassigns } = added;
    let depth = meta_depth(mc.depth())? as usize;
    // A declaration's type may mention an earlier metavariable.
    let mut expr_decls = decls.iter().map(|(k, d, old)| Ok((*k, *d, old.as_ref().map(Obj::borrow), meta_index(d.index_())?, meta_depth(d.depth())?)))
        .collect::<R<Vec<_>>>()?;
    expr_decls.sort_by_key(|&(_, _, _, index, _)| index);
    let level_decls = ldecls.iter().map(|(k, d, old)| Ok((*k, meta_index(nat_field(*d, 1)?)?, meta_depth(nat_field(*d, 0)?)?, old.is_some())))
        .collect::<R<Vec<_>>>()?;
    let top = rt.host.sync.versions.len() - 1;
    if !independent && i < top {
        with_postponed(rt, |rt| restore_version(rt, i));
    }
    let scan_open = !independent && pending_writes(rt, &rt.host.sync.versions[i]);
    let (mut open, mut declared, mut lmvars, mut lopen) = if independent {
        begin_level_scope(rt);
        (IdSet::default(), IdSet::default(), IdSet::default(), IdSet::default())
    } else {
        let v = &rt.host.sync.versions[i];
        (v.open.clone(), v.declared.clone(), v.lmvars.clone(), v.lopen.clone())
    };
    set_depth(rt, depth);
    if rt.trace_frames {
        eprintln!("[sync] base {i} of {top}: {} decls, {} assignments, {} universe decls, {} universe assignments, depth {depth}", expr_decls.len(), assigns.len(), level_decls.len(), lassigns.len());
    }
    for key in &removed.lassigns {
        if let Some(&j) = rt.host.hs.lmvar_bindings().get(&NameRef(key.borrow())) {
            rt.elab().m.set_level_assignment(j, None);
            if lmvars.contains(&j) {
                lopen.insert(j);
            }
        }
    }
    for key in &removed.ldecls {
        if let Some(&j) = rt.host.hs.lmvar_bindings().get(&NameRef(key.borrow())) {
            rt.elab().m.redeclare_lmvar(j, u32::MAX);
            lmvars.remove(&j);
            lopen.remove(&j);
        }
    }
    for key in &removed.decls {
        if let Some(&j) = rt.host.hs.mvar_bindings().get(&NameRef(key.borrow())) {
            let diag = native_name_ref(&mut rt.host, key.borrow());
            rt.elab().m.undeclare_mvar(j, diag);
            open.remove(&j);
            declared.remove(&j);
        }
    }
    // Resolve assignment values after the complete level declaration map.
    let mut existing = Vec::new();
    for (key, index, lean_depth, was_declared) in level_decls {
        if let Some(&j) = rt.host.hs.lmvar_bindings().get(&NameRef(key)) {
            let engine = &rt.host.elab_ref().m;
            // A depth change or a reinserted declaration need not change the assignment map.
            // Keep the binding when the assignment belongs to the synchronized context.
            if engine.lmvar_depth(j) == lean_depth || engine.lassignment(j).is_none()
                || (!independent && super::phm::id_value(rt.host.sync.versions[i].context().l_assignment(), key).is_some())
            {
                if engine.lmvar_depth(j) != lean_depth {
                    rt.elab().m.redeclare_lmvar(j, lean_depth);
                }
                // A changed declaration does not replace a hidden native write. Its
                // assignment changes only through the assignment map diff.
                if !was_declared { existing.push((j, key)); }
                rt.host.sync.level_indices.set(j, index);
                lmvars.insert(j);
                continue;
            }
            // A new declaration with this name supersedes the older depth.
            lmvars.remove(&j);
            lopen.remove(&j);
        }
        // A universe metavariable is its name, as an expression metavariable is: a name a restore retired keeps its
        // engine universe metavariable, which the engine's terms made through the name mention, declared anew.
        if let Some(j) = rt.host.hs.retired_lmvar(key)
            && rt.elab().m.lassignment(j).is_none()
        {
            if rt.elab().m.lmvar_depth(j) != lean_depth {
                rt.elab().m.redeclare_lmvar(j, lean_depth);
            }
            let k = NameKey::of(key);
            rt.host.hs.lmvar_name.insert(j, k.clone());
            rt.host.sync.level_indices.set(j, index);
            bind_level(&mut rt.host, k, j);
            lmvars.insert(j);
            lopen.insert(j);
            continue;
        }
        let lean_name = super::syntax::native_name_ref(&mut rt.host, key);
        let order = super::handles::lmvar_order(&mut rt.host, lean_name);
        set_depth(rt, lean_depth as usize);
        let l = rt.elab().m.new_lean_lmvar(order);
        set_depth(rt, depth);
        let j = match rt.elab().m.st_ref().lv.get(l) {
            crate::level::LNode::MVar(j) => j,
            _ => unreachable!(),
        };
        let k = NameKey::of(key);
        rt.host.hs.lmvar_name.insert(j, k.clone());
        rt.host.sync.level_indices.set(j, index);
        bind_level(&mut rt.host, k, j);
        lmvars.insert(j);
        lopen.insert(j);
    }
    // Convert only after all names have their incoming bindings. In particular
    // an independent MetaM can mention one of the caller's universes in a type
    // without declaring it in its own lDecls.
    rt.host.sync.importing = Some(lmvars.clone());
    if rt.host.hs.has_rebound_names() {
        resume_inputs(rt);
    }
    for (j, key) in existing {
        let binding = super::phm::id_value(mc.l_assignment(), key);
        let value = binding.map(|v| super::handles::to_level(&mut rt.host, v.erase())).transpose()?;
        rt.elab().m.set_level_assignment(j, value);
        if value.is_some() { lopen.remove(&j); } else { lopen.insert(j); }
    }
    for (k, v, _) in lassigns {
        let j = rt.host.hs.known_mvar(k, true)
            .unwrap_or_else(|| super::handles::undeclared_lmvar(&mut rt.host, k).0);
        let v = super::handles::to_level(&mut rt.host, v.erase())?;
        if rt.elab().m.lassignment(j) != Some(v) {
            rt.elab().m.lassign_set(j, v);
        }
        lopen.remove(&j);
    }
    // Engine metavariables of names declared anew, and theirs now.
    let mut moved: FxHashMap<Expr, Expr> = FxHashMap::default();
    for (key, d, old, lean_index, mdepth) in expr_decls {
        let before = rt.host.hs.mvar_bindings().get(&NameRef(key)).copied();
        let undeclared = before.is_some_and(|j| !rt.elab().m.mdecl(j).declared());
        if let Some(j) = before
            && let Some(old) = old
            && !undeclared
            && old.index_().same(d.index_())
            && !retyped(rt, j, old, d, &moved)?
        {
            let md = rt.elab().m.mdecl(j).clone();
            let same_ctx = old.lctx().same(d.lctx());
            let ctx = if same_ctx { md.lctx } else { to_ctx_typed(rt, d.lctx())? };
            let ty = if ctx == md.lctx && old.type_().same(d.type_()) {
                md.ty
            } else {
                to_expr_moved(rt, ctx, d.type_().erase(), &moved)?
            };
            let user_name = native_name_ref(&mut rt.host, d.user_name());
            let kind = kind_of(d.kind());
            if (ctx, ty, user_name, kind, mdepth) != (md.lctx, md.ty, md.user_name, md.kind, md.depth) {
                rt.elab().m.redeclare_mvar(j, ty, ctx, kind, mdepth, user_name);
            }
            rt.elab().m.set_num_scope_args(j, num_scope_args(d)?);
            continue;
        }
        // Declared in place: a metavariable Lean's terms mentioned before its declaration reached the engine, one
        // of the engine's names (only the engine makes them; the type Lean has may be the engine's under other
        // assignments, from a context the engine wrote back to before), and the declaration the engine
        // metavariable was made for entering a context again (its `index`; a context Lean restored, as
        // gcongr's `setMCtx`, then extended). A new declaration must enter the write-back set, and any
        // assignment of its name's previous binding stays with that binding. An assignment visible in
        // the base context belongs to this name even if Lean removed its declaration and put it back.
        if let Some(j) = before.filter(|&j| {
            let engine = &rt.host.elab_ref().m;
            let reusable = old.is_some() || (engine.assignment(j).is_none() && engine.delayed(j).is_none());
            let same = undeclared || rt.host.hs.generated_mvar_name(j, key) || rt.host.sync.expr_indices.get(j) == Some(lean_index);
            (reusable && same) || (!independent && assigned_in(rt.host.sync.versions[i].context(), key))
        }) {
            let (c, ty, user_name, kind) = declared_as(rt, d, &moved)?;
            rt.elab().m.redeclare_mvar(j, ty, c, kind, mdepth, user_name);
            rt.elab().m.set_num_scope_args(j, num_scope_args(d)?);
            rt.host.sync.expr_indices.set(j, lean_index);
            if rt.elab().m.assignment(j).is_none() && rt.elab().m.delayed(j).is_none() {
                open.insert(j);
            }
            declared.insert(j);
            continue;
        }
        if before.is_none()
            && let Some(j) = rt.host.hs.retired_mvar(key)
            && rt.elab().m.assignment(j).is_none()
            && rt.elab().m.delayed(j).is_none()
        {
            // A metavariable is its name: Lean's terms that mention the name, and the engine's terms made through
            // it, mean this declaration, so the name keeps its engine metavariable, declared anew where it differs
            // (a restarted name generator declares a name again for another metavariable). Comparing types
            // cannot tell a re-declaration of the same metavariable (Aesop's proof extraction) from another
            // metavariable (universe metavariables, bare-metavariable types), so the name alone decides.
            rt.host.sync.expr_indices.set(j, lean_index);
            let (c, ty, user_name, kind) = declared_as(rt, d, &moved)?;
            let m = &mut rt.elab().m;
            let old = m.mdecl(j).clone();
            if (old.lctx, old.kind, old.depth, old.user_name) != (c, kind, mdepth, user_name) || m.instantiate_mvars(old.ty) != m.instantiate_mvars(ty) {
                m.redeclare_mvar(j, ty, c, kind, mdepth, user_name);
            }
            m.set_num_scope_args(j, num_scope_args(d)?);
            rt.host.hs.bind_lean_mvar(NameKey::of(key), j, false);
            // Lean declares it again, so native assignments must be written back.
            open.insert(j);
            declared.insert(j);
            continue;
        }
        let (c, ty, user_name, kind) = declared_as(rt, d, &moved)?;
        let saved = rt.elab().m.lctx();
        rt.elab().m.set_lctx(c);
        // At the depth Lean declared it (`MetavarDecl.depth`), not the version's: an earlier depth's metavariable
        // that a deeper context first mentions stays assignable at its own depth.
        set_depth(rt, mdepth as usize);
        let mv = rt.elab().m.new_mvar_named(ty, kind, user_name);
        set_depth(rt, depth);
        rt.elab().m.set_lctx(saved);
        let idx = match rt.elab().m.st_ref().get(mv) {
            crate::expr::E::MVar(j) => j,
            _ => unreachable!(),
        };
        rt.elab().m.set_num_scope_args(idx, num_scope_args(d)?);
        let k = NameKey::of(key);
        rt.host.hs.mvar_name.insert(idx, k.clone());
        rt.host.sync.expr_indices.set(idx, lean_index);
        let prev = rt.host.hs.bind_lean_mvar(k, idx, false);
        if let Some(prev) = prev {
            let (a, b) = (rt.elab().m.st().mvar(prev), rt.elab().m.st().mvar(idx));
            moved.insert(a, b);
        }
        // Importing types or assignments can also allocate undeclared placeholders.
        // Only an entry in Lean's declaration map contributes to this set.
        declared.insert(idx);
        open.insert(idx);
    }
    if !moved.is_empty() {
        // Conversions of Lean's terms that mention the names are the earlier metavariables'.
        rt.host.hs.release_volatile_conversions();
    }
    if removed.assigns.is_empty() && removed.delayed.is_empty() {
        for (key, v, _) in assigns {
            let Some(j) = assignment_id(rt, key) else { continue };
            let ctx = rt.elab().m.mdecl(j).lctx;
            rt.host.hs.lean_assigned_values |= !v.is_external();
            let v = to_expr_moved(rt, ctx, v.erase(), &moved)?;
            rt.elab().m.set_assignment(j, v);
            if rt.elab().m.delayed(j).is_some() {
                rt.elab().m.clear_delayed(j);
            }
            open.remove(&j);
        }
        // `DelayedMetavarAssignment { fvars, mvarIdPending }`, for a metavariable without a direct assignment.
        // Lean's `MVarId.assign` inserts into `eAssignment` without erasing `dAssignment`, and `eAssignment` shadows
        // `dAssignment` in instantiation and reduction.
        for (k, v, old) in delayed {
            let Some(j) = assignment_id(rt, k) else { continue };
            if rt.elab().m.assignment(j).is_some() || (old.is_none() && rt.elab().m.delayed(j).is_some()) {
                continue;
            }
            install_delayed(rt, j, v)?;
            open.remove(&j);
        }
    } else {
        // Reconcile final direct + delayed state together for every affected key so erasing a direct
        // assignment unshadows an unchanged delayed entry (and replacements made while shadowed take effect).
        let mut seen: NameSet = NameSet::default();
        let affected = assigns.iter().map(|c| c.0).chain(delayed.iter().map(|c| c.0))
            .chain(removed.assigns.iter().map(Obj::borrow)).chain(removed.delayed.iter().map(Obj::borrow));
        for key in affected {
            if !seen.insert(NameKey::of(key)) { continue; }
            let final_e = super::phm::id_value(mc.e_assignment(), key);
            let final_d = super::phm::id_value(mc.d_assignment(), key);
            let id = if final_e.is_some() || final_d.is_some() {
                assignment_id(rt, key)
            } else {
                rt.host.hs.known_mvar(key, false)
            };
            let Some(j) = id else { continue };
            if let Some(v) = final_e {
                let ctx = rt.elab().m.mdecl(j).lctx;
                rt.host.hs.lean_assigned_values |= !v.is_external();
                let v = to_expr_moved(rt, ctx, v.erase(), &moved)?;
                rt.elab().m.set_assignment_opt(j, Some(v));
                rt.elab().m.clear_delayed(j);
                open.remove(&j);
            } else {
                rt.elab().m.set_assignment_opt(j, None);
                if let Some(dv) = final_d {
                    install_delayed(rt, j, dv)?;
                    open.remove(&j);
                } else {
                    rt.elab().m.clear_delayed(j);
                    if declared.contains(&j) {
                        open.insert(j);
                    } else {
                        open.remove(&j);
                    }
                }
            }
        }
    }
    let point = rt.elab().m.point();
    let mvars = rt.elab().m.num_mvars();
    let renamed = rt.host.hs.renames();
    rt.host.sync.record(Version { obj: Some(mc.to_owned()), point: Some(point), seq: 0, mvars, open, lmvars, lopen, depth, declared, renamed, clamped, scan_open });
    rt.host.sync.scanned_revision = None;
    Ok(())
}

fn assigned_in(mc: Ref<'_, lean::MetavarContext>, key: Ref<'_, lean::Name>) -> bool {
    super::phm::id_value(mc.e_assignment(), key).is_some() || super::phm::id_value(mc.d_assignment(), key).is_some()
}

/// Lean's assignment maps are independent of its declaration map. A name with just a value has
/// the same undeclared binding as one encountered in a term before its declaration.
fn assignment_id<C: Core>(rt: &mut Rt<MetaHost<C>>, key: Ref<'_, lean::Name>) -> Option<u32> {
    if let Some(id) = rt.host.hs.known_mvar(key, false) { return Some(id); }
    if super::info::is_fvar_only_mvar(key) { return None; }
    Some(super::handles::undeclared_mvar(&mut rt.host, key).0)
}

fn install_delayed<C: Core>(rt: &mut Rt<MetaHost<C>>, j: u32, v: Ref<'_, lean::DelayedMetavarAssignment>) -> R<()> {
    let pending = v.mvar_id_pending();
    let p = rt.host.hs.known_mvar(pending, false)
        .unwrap_or_else(|| super::handles::undeclared_mvar(&mut rt.host, pending).0);
    let mut fvars = Vec::new();
    for x in v.fvars().iter() {
        let x = to_expr(&mut rt.host, x.erase())?;
        match rt.elab().m.st_ref().get(x) {
            E::FVar(id) => fvars.push(id),
            _ => return trap("a delayed assignment over a term that is not a free variable"),
        }
    }
    if rt.elab().m.delayed(j).is_none_or(|d| d.pending != p || d.fvars != fvars) {
        rt.elab().m.assign_delayed(j, fvars, p);
    }
    Ok(())
}

/// Take the versions after the first `n` off the path: the engine continues from the `n`-th (a native step that
/// called Lean code may have undone what later ones hold).
pub fn truncate<C: Core>(rt: &mut Rt<MetaHost<C>>, n: usize) {
    let changed = rt.host.sync.versions.len() > n;
    rt.host.sync.release_above(n);
    if changed {
        resume_inputs(rt);
    }
}

/// The metavariable context for Lean code that a native step calls and continues after: `write_back`'s, as a
/// version of its own with the engine's save point now, also when there is nothing to add. A context Lean code
/// then makes from it (or restores to it) brings the engine back to this point; were it an earlier version's
/// object, the engine would go back to that version's save point and lose what the native step did since
/// (assignments Lean code does not reach, which the native step still relies on).
pub fn hand_over<C: Core>(rt: &mut Rt<MetaHost<C>>, m: Obj<lean::MetavarContext>, roots: &[Expr]) -> R<Obj<lean::MetavarContext>> {
    let n0 = rt.host.sync.versions.len();
    let r = write_back(rt, m, roots)?;
    if rt.host.sync.versions.len() > n0 {
        return Ok(r);
    }
    let c = r.borrow().copy_ctor();
    drop(r);
    record_now(rt, c.borrow())?;
    Ok(c)
}

/// Record `c` (borrowed), a context with what the top version declares, as a version with the engine's save point now.
fn record_now<C: Core>(rt: &mut Rt<MetaHost<C>>, c: Ref<lean::MetavarContext>) -> R<()> {
    let top = rt.host.sync.versions.last().expect("synchronized context");
    let (open, lmvars, lopen, declared) = (top.open.clone(), top.lmvars.clone(), top.lopen.clone(), top.declared.clone());
    let depth: u32 = nat_of(c.depth(), "metavariable depth out of range")?;
    let depth = depth as usize;
    let n = rt.elab().m.num_mvars();
    let point = rt.elab().m.point();
    let retained = c.to_owned();
    let renamed = rt.host.hs.renames();
    rt.host.sync.record(Version { obj: Some(retained), point: Some(point), seq: 0, mvars: n, open, lmvars, lopen, depth, declared, renamed, clamped: false, scan_open: false });
    rt.host.sync.scanned_revision = None;
    Ok(())
}

/// `m` (consumed) with the counters `exprs` and `levels`.
pub(super) fn with_counters(m: Obj<lean::MetavarContext>, exprs: usize, levels: usize) -> Obj<lean::MetavarContext> {
    let current = m.borrow();
    if current.mvar_counter().to_machine::<usize>() == Some(exprs)
        && current.lmvar_counter().to_machine::<usize>() == Some(levels) { return m; }
    let mut m = m.into_mut();
    m.set_mvar_counter(Obj::<lean_rt::view::Nat>::of_u64(exprs as u64));
    m.set_lmvar_counter(Obj::<lean_rt::view::Nat>::of_u64(levels as u64));
    m.into_obj()
}

/// Install the context for a callback or its caller. The cell may be the last
/// reader of a callback context the run has already left.
pub(super) fn publish_context<C: Core>(rt: &mut Rt<MetaHost<C>>, state: Ref<'_, StRef<lean::MetaState>>, m: Obj<lean::MetavarContext>) -> R<()> {
    let previous = state.with_value(rt, |st| st.mctx().addr());
    if previous == m.borrow().addr() { return Ok(()); }
    state.modify(rt, |st| {
        let mut st = st.into_mut();
        st.set_mctx(m);
        (st.into_obj(), ())
    })?;
    rt.host.sync.release_held(previous);
    Ok(())
}

/// After an engine call, add what the caller reaches while retaining each declaration's index.
pub fn write_back<C: Core>(rt: &mut Rt<MetaHost<C>>, m: Obj<lean::MetavarContext>, roots: &[Expr]) -> R<Obj<lean::MetavarContext>> {
    let t = rt.profile.is_some().then(crate::instr::count);
    // Fast path: when the engine made no metavariable/level/assignment/depth changes since the synchronized
    // version `m`, and `roots` cannot introduce an undeclared metavariable, `write_back_go` is a no-op.
    {
        let (el, sync) = rt.host.elab_and_sync();
        let nm = el.m.num_mvars();
        let nlm = el.m.num_lmvars();
        if nm <= sync.expr_indices.reserved
            && nlm <= sync.level_indices.reserved
            && let Some(last) = sync.versions.last()
            && !last.clamped
            && !last.scan_open
            && last.addr() == m.borrow().addr()
            && last.mvars == nm
            && last.depth == el.m.mctx_depth() as usize
            && sync.inputs.ids.is_empty()
            && last.point.as_ref().is_some_and(|p| el.m.at_point(p))
            && (roots.is_empty()
                || roots.iter().all(|&e| !el.m.st_ref().ex.has_any_mvar(e))
                || (last.declared.len() == nm && last.lmvars.len() == nlm))
        {
            if let Some(t) = t { rt.host.sync_instr += crate::instr::count() - t; }
            return Ok(m);
        }
    }
    // The native metavariables the step made take their indices after those of the context it ran in and of the last
    // context the engine synchronized (Lean code the step called may have made metavariables since its entry context).
    let (exprs, levels) = { let m = &rt.elab().m; (m.num_mvars(), m.num_lmvars()) };
    let sync = &rt.host.sync;
    let m = if exprs <= sync.expr_indices.reserved && levels <= sync.level_indices.reserved {
        m
    } else {
        let last = sync.versions.last().expect("synchronized context").context();
        let counter = nat_of::<usize>(m.borrow().mvar_counter(), "metavariable index out of range")?.max(nat_of(last.mvar_counter(), "metavariable index out of range")?);
        let lcounter = nat_of::<usize>(m.borrow().lmvar_counter(), "metavariable index out of range")?.max(nat_of(last.lmvar_counter(), "metavariable index out of range")?);
        let (el, sync) = rt.host.elab_and_sync();
        with_counters(m, sync.expr_indices.reserve(exprs, counter, |i| el.m.undone_mvar(i)),
            sync.level_indices.reserve(levels, lcounter, |i| el.m.undone_lmvar(i)))
    };
    let r = write_back_go(rt, m, roots)?;
    rt.host.sync.inputs.clear();
    // A version stands for the full native metavariable state, including metavariables not exported in Lean's
    // `MetavarContext` (e.g. outer tactic metavariables assigned by `synthesizeSyntheticMVarsNoPostponing` inside
    // a custom `term_elab`): if the engine moved away from `last.point` without modifying Lean's exported subset,
    // give the caller a fresh `MetavarContext` wrapper so later syncs do not revert the unexported assignments.
    let (el, sync) = rt.host.elab_and_sync();
    let last = sync.versions.last().expect("synchronized context");
    let changed = last.addr() != r.borrow().addr();
    let meta_changed = !last.point.as_ref().is_some_and(|p| el.m.at_point(p))
        || last.depth != el.m.mctx_depth() as usize
        || last.clamped;
    let r = if changed || meta_changed {
        let new = if changed { r } else { r.borrow().copy_ctor() };
        record_now(rt, new.borrow())?;
        new
    } else {
        r
    };
    if let Some(t) = t { rt.host.sync_instr += crate::instr::count() - t; }
    Ok(r)
}

fn write_back_go<C: Core>(rt: &mut Rt<MetaHost<C>>, m: Obj<lean::MetavarContext>, roots: &[Expr]) -> R<Obj<lean::MetavarContext>> {
    let top = rt.host.sync.versions.len() - 1;
    let revision = rt.elab().m.assignment_revision();
    let scanned = rt.host.sync.scanned_revision == Some(revision);
    let known = rt.host.sync.versions[top].mvars;
    let n = rt.elab().m.num_mvars();
    let assigned_now = |rt: &Rt<MetaHost<C>>, i: u32| {
        let el = rt.host.elab_ref();
        el.m.assignment(i).is_some() || el.m.delayed(i).is_some()
    };
    // The open metavariables assigned since the version: from the engine's trail past the lowest point it went down
    // to since, or by looking at each when they are fewer.
    let since = if scanned { None } else {
        let el = rt.host.elab_ref();
        let v = &rt.host.sync.versions[top];
        v.write_point().and_then(|p| el.m.assigned_since(C::point_saved(p), v.open.len()))
    };
    let mut fresh: Vec<u32> = if scanned { Vec::new() } else if let Some(ids) = since {
        let open = &rt.host.sync.versions[top].open;
        ids.into_iter().filter(|i| open.contains(i)).filter(|&i| assigned_now(rt, i)).collect()
    } else {
        rt.host.sync.versions[top].open.iter().filter(|&i| assigned_now(rt, i)).collect()
    };
    fresh.sort_unstable();
    fresh.dedup();
    // The open universe metavariables assigned since the version, found as the open metavariables are.
    let lfresh: Vec<u32> = if scanned { Vec::new() } else {
        let (v, el) = (&rt.host.sync.versions[top], rt.host.elab_ref());
        let assigned = |i: &u32| el.m.lassignment(*i).is_some();
        match v.write_point().and_then(|p| el.m.lassigned_since(C::point_saved(p), v.lopen.len())) {
            Some(mut ids) => {
                ids.sort_unstable();
                ids.dedup();
                ids.into_iter().filter(|i| v.lopen.contains(i)).filter(assigned).collect()
            }
            None => v.lopen.iter().filter(assigned).collect(),
        }
    };
    let mut levels_new = !rt.host.sync.inputs.ids.is_empty() || !lfresh.is_empty();
    if fresh.is_empty() && !levels_new { rt.host.sync.scanned_revision = Some(revision); }
    if fresh.is_empty() && !levels_new && roots.iter().all(|&e| !rt.elab().m.st_ref().ex.has_any_mvar(e)) {
        return Ok(m);
    }
    let (reach, universe) = reachable(rt, roots, &fresh);
    // Native handles project their fields lazily. Declare universes before Lean can project a level
    // out of the returned term, a metavariable type, or its local context.
    let mut universe: Vec<_> = universe.into_iter().collect();
    universe.sort_unstable();
    for i in universe { super::handles::expose_mvar(&mut rt.host, i); }
    levels_new |= !rt.host.sync.inputs.ids.is_empty();
    // Lean's own metavariables the engine has no declaration of (`meta::UNDECLARED`) keep Lean's.
    let mut decls: Vec<u32> = reach.iter().copied()
        .filter(|&i| i as usize >= known || rt.host.sync.versions[top].skipped(i))
        .collect();
    decls.retain(|&i| rt.elab().m.mdecl(i).declared());
    decls.sort_unstable();
    if decls.is_empty() && fresh.is_empty() && !levels_new {
        return Ok(m);
    }
    let (mut open, lv) = {
        let v = &rt.host.sync.versions[top];
        (v.open.clone(), (v.lmvars.clone(), v.lopen.clone(), 0))
    };
    let mut declared = rt.host.sync.versions[top].declared.clone();
    for i in &decls {
        declared.insert(*i);
    }
    let mut m = m;
    let (mut counter, mut lcounter) = (
        nat_of(m.borrow().mvar_counter(), "metavariable index out of range")?,
        nat_of(m.borrow().lmvar_counter(), "metavariable index out of range")?,
    );
    for &i in &decls {
        let index = rt.host.sync.expr_indices.declare(i, &mut counter);
        m = add_decl(rt, m, i, index)?;
    }
    for &i in &decls {
        open.insert(i);
    }
    let writes: Vec<u32> = fresh.iter().copied().chain(decls.iter().copied().filter(|&i| assigned_now(rt, i))).collect();
    if rt.trace_frames {
        eprintln!("[write] declares {decls:?}, assigns {writes:?}");
    }
    for i in writes {
        open.remove(&i);
        if rt.elab().m.delayed(i).is_some() {
            m = add_delayed(rt, m, i)?;
        }
        if let Some(v) = rt.elab().m.assignment(i) {
            let name = mvar_name(&mut rt.host, i);
            let v = rt.host.hs.conv_rev_expr(v)
                .unwrap_or_else(|| super::boundary::lean_expr(&mut rt.host, v));
            m = assign_expr(m, name.borrow(), v);
        }
    }
    let seq = rt.host.sync.versions[top].seq;
    let base = level_maps(m.borrow());
    let extends_version = !rt.host.hs.has_rebound_names() && level_maps(rt.host.sync.versions[top].context()) == base;
    let requested = rt.host.sync.inputs.ids.len();
    let mut written = LevelWrites::default();
    let (m, lv, lfresh) = if extends_version {
        continue_levels(rt, seq, m, lv, lfresh, &mut lcounter, &mut written)
    } else {
        (m, lv, lfresh)
    };
    let (m, lmvars, lopen) = add_levels(rt, m, lv, lfresh, &mut lcounter, &mut written)?;
    if extends_version && (!written.declared.is_empty() || !written.assigned.is_empty())
        && written.declared.iter().take(requested).map(|&(i, _)| i).eq(rt.host.sync.inputs.ids[..requested].iter().copied())
    {
        let x = LevelExtension { base, l_decls: m.borrow().l_decls().to_owned(), l_assignment: m.borrow().l_assignment().to_owned(),
            lmvars: lmvars.clone(), lopen: lopen.clone(), requested, lcounter, declared: written.declared, assigned: written.assigned };
        rt.host.sync.level_extensions.insert(seq, x);
    }
    let m = with_counters(m, counter, lcounter);
    // A requested input can already be declared or have gone out of scope. An unchanged
    // context still names its original save point. Let write_back give an unexported
    // native change its own wrapper, so restoring the original address rolls it back.
    if rt.host.sync.versions[top].addr() == m.borrow().addr() {
        return Ok(m);
    }
    // A native callback can write into a deeper scope than the source version.
    let depth = meta_depth(m.borrow().depth())? as usize;
    let point = rt.elab().m.point();
    let retained = m.clone();
    let renamed = rt.host.hs.renames();
    rt.host.sync.record(Version { obj: Some(retained), point: Some(point), seq: 0, mvars: n, open, lmvars, lopen, depth, declared, renamed, clamped: false, scan_open: false });
    rt.host.sync.scanned_revision = None;
    Ok(m)
}

/// Apply compressed expression and level assignments directly to an unsynced `MetavarContext`
/// without mutating engine state, keeping the newest normalized value for each metavariable.
/// If `orig` is tracked in `versions`, `held`, or `compressed`, records a `CompressedAlias` so a
/// later `state::sync` on the returned context restores the tracked version (and any unexported
/// native state) in O(1) and replays the compressed reassignments onto the engine.
pub(super) fn compress_unsynced<C: Core>(
    rt: &mut Rt<MetaHost<C>>,
    orig: Ref<'_, lean::MetavarContext>,
    comp: super::terms::Compressed,
) -> Obj<lean::MetavarContext> {
    let mut m = orig.to_owned();
    // Reverse so later pass-2 (delayed-expansion) compressions supersede earlier pass-1 entries
    // for the same metavariable.
    let mut applied_e: Vec<(Obj<lean::Name>, Obj<lean::Expr>)> = Vec::new();
    let mut seen_e: NameSet = NameSet::default();
    for (name, new_val) in comp.exprs.into_iter().rev() {
        if !seen_e.insert(NameKey::of(name.borrow())) {
            continue;
        }
        if super::phm::id_value(m.borrow().e_assignment(), name.borrow()).is_some() {
            m = assign_expr(m, name.borrow(), new_val.clone());
            applied_e.push((name, new_val));
        }
    }
    let mut applied_l: Vec<(Obj<lean::Name>, Obj<lean::Level>)> = Vec::new();
    let mut seen_l: NameSet = NameSet::default();
    for (id, new_lvl) in comp.levels.into_iter().rev() {
        if !seen_l.insert(NameKey::of(id.borrow())) {
            continue;
        }
        if super::phm::id_value(m.borrow().l_assignment(), id.borrow()).is_some() {
            m = assign_level(m, id.borrow(), new_lvl.clone());
            applied_l.push((id, new_lvl));
        }
    }
    if applied_e.is_empty() && applied_l.is_empty() {
        return m;
    }
    let orig_addr = orig.addr();
    let out_addr = m.borrow().addr();
    let prev = rt.host.sync.compressed.get(&orig_addr).cloned();
    let tracked = prev.is_some()
        || rt.host.sync.held.contains_key(&orig_addr)
        || rt.host.sync.find_version_by_addr(orig_addr).is_some();
    if tracked {
        if rt.host.sync.compressed.len() >= rt.host.sync.compressed_prune_at {
            rt.host.sync.compressed.retain(|_, a| held(a.out.borrow().erase()));
            rt.host.sync.compressed_prune_at = (rt.host.sync.compressed.len() * 2).max(64);
        }
        rt.host.sync.alias_seq += 1;
        let seq = rt.host.sync.alias_seq;
        if let Some(prev) = prev {
            let mut exprs = applied_e;
            for (name, val) in prev.exprs {
                if seen_e.insert(NameKey::of(name.borrow())) {
                    exprs.push((name, val));
                }
            }
            let mut levels = applied_l;
            for (id, lvl) in prev.levels {
                if seen_l.insert(NameKey::of(id.borrow())) {
                    levels.push((id, lvl));
                }
            }
            rt.host.sync.compressed.insert(out_addr, CompressedAlias {
                seq,
                out: m.clone(),
                base: prev.base,
                exprs,
                levels,
            });
        } else {
            rt.host.sync.compressed.insert(out_addr, CompressedAlias {
                seq,
                out: m.clone(),
                base: orig.to_owned(),
                exprs: applied_e,
                levels: applied_l,
            });
        }
    }
    m
}

/// Write compressed assignments from `instantiateMVars` / `instantiateLevelMVars` back into `m`
/// (matching Lean's `instantiateExprMVarsImp` / `instantiateLevelMVarsImp`) and record the new
/// version so later restores and diffs distinguish pre- and post-compression contexts.
pub(super) fn record_compression<C: Core>(
    rt: &mut Rt<MetaHost<C>>,
    mut m: Obj<lean::MetavarContext>,
    trail_before: usize,
    comp: super::terms::Compressed,
) -> R<Obj<lean::MetavarContext>> {
    let (expr_reassigned, level_reassigned) = rt.elab().m.reassigned_since(trail_before);
    let mut changed = false;
    let mut seen_e: NameSet = NameSet::default();
    let mut seen_l: NameSet = NameSet::default();
    let mut updated_e: IdSet = IdSet::default();
    let mut updated_l: IdSet = IdSet::default();
    // Reverse so later pass-2 (delayed-expansion) compressions supersede earlier pass-1 entries
    // for the same metavariable, matching `compress_unsynced`.
    for (name, new_val) in comp.exprs.into_iter().rev() {
        if !seen_e.insert(NameKey::of(name.borrow())) {
            continue;
        }
        if super::phm::id_value(m.borrow().e_assignment(), name.borrow()).is_some() {
            m = assign_expr(m, name.borrow(), new_val.clone());
            changed = true;
            if let Some(&j) = rt.host.hs.mvar_bindings().get(&NameRef(name.borrow())) {
                updated_e.insert(j);
                if rt.elab().m.assignment(j).is_some() {
                    let ctx = rt.elab().m.mdecl(j).lctx;
                    let x = to_expr_in(rt, ctx, new_val.borrow().erase())?;
                    if rt.elab().m.assignment(j) != Some(x) {
                        rt.elab().m.reassign_pub(j, x);
                    }
                }
            }
        }
    }
    for (id, new_lvl) in comp.levels.into_iter().rev() {
        if !seen_l.insert(NameKey::of(id.borrow())) {
            continue;
        }
        if super::phm::id_value(m.borrow().l_assignment(), id.borrow()).is_some() {
            m = assign_level(m, id.borrow(), new_lvl.clone());
            changed = true;
            if let Some(&j) = rt.host.hs.lmvar_bindings().get(&NameRef(id.borrow())) {
                updated_l.insert(j);
                if rt.elab().m.lassignment(j).is_some() {
                    let lv = super::handles::to_level(&mut rt.host, new_lvl.borrow().erase())?;
                    if rt.elab().m.lassignment(j) != Some(lv) {
                        rt.elab().m.lreassign_pub(j, lv);
                    }
                }
            }
        }
    }
    for j in expr_reassigned.into_iter().chain(comp.prior_expr_mvars) {
        if !updated_e.insert(j) {
            continue;
        }
        let Some(name) = rt.host.hs.mvar_name.get(&j).map(|n| n.name().to_owned()) else { continue };
        if super::phm::id_value(m.borrow().e_assignment(), name.borrow()).is_none() {
            continue;
        }
        if let Some(v) = rt.elab().m.assignment(j) {
            let v_lean = rt.host.hs.conv_rev_expr(v)
                .unwrap_or_else(|| super::boundary::lean_expr(&mut rt.host, v));
            m = assign_expr(m, name.borrow(), v_lean);
            changed = true;
        }
    }
    for j in level_reassigned.into_iter().chain(comp.prior_level_mvars) {
        if !updated_l.insert(j) {
            continue;
        }
        let Some(name) = rt.host.hs.lmvar_name.get(&j).map(|n| n.name().to_owned()) else { continue };
        if super::phm::id_value(m.borrow().l_assignment(), name.borrow()).is_none() {
            continue;
        }
        if let Some(lv) = rt.elab().m.lassignment(j) {
            let lv_lean = super::handles::level(&mut rt.host, lv);
            m = assign_level(m, name.borrow(), lv_lean);
            changed = true;
        }
    }
    if changed {
        if let Some(top) = rt.host.sync.versions.last() {
            let scan_open = pending_writes(rt, top);
            let open = top.open.clone();
            let lmvars = top.lmvars.clone();
            let lopen = top.lopen.clone();
            let depth = top.depth;
            let declared = top.declared.clone();
            let point = rt.elab().m.point();
            let mvars = rt.elab().m.num_mvars();
            let renamed = rt.host.hs.renames();
            let retained = m.clone();
            rt.host.sync.record(Version {
                obj: Some(retained),
                point: Some(point),
                seq: 0,
                mvars,
                open,
                lmvars,
                lopen,
                depth,
                declared,
                renamed,
                clamped: false,
                scan_open,
            });
            rt.host.sync.scanned_revision = None;
        }
    }
    Ok(m)
}

#[cfg(test)]
#[path = "state_tests.rs"]
mod tests;

#[cfg(test)]
mod prefix_tests {
    use super::*;

    /// The local declarations of Lean's local context `l` (borrowed), in order.
    fn local_decls(l: Ref<'_, lean::LocalContext>) -> Vec<Ref<'_, lean::LocalDecl>> {
        let mut slots = Vec::new();
        pa_elems(l.decls(), &mut slots);
        slot_decls(&slots)
    }

    fn slots(l: Ref<'_, lean::LocalContext>) -> Vec<Ref<'_, Opt<lean::LocalDecl>>> {
        let mut slots = Vec::new();
        pa_elems(l.decls(), &mut slots);
        slots
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn persistent_local_context_prefixes_match_lean() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            super::super::set_imports(&["Lean".into()]);
            let mut layer = super::super::Meta::<Native>::load().expect("meta image");
            let mut elab = crate::elab::Elab::new(Native::new(crate::env::Store::empty(), crate::env::Env::new(Vec::new()), crate::info::Info::default()));
            layer.rt.with_test_elab(&mut elab, |rt| {
                let empty = lean_lctx(rt, Ctx(0)).unwrap();
                assert!(local_decls(empty.borrow()).is_empty());
                let mut xs = Vec::new();
                let mut contexts = Vec::new();
                for i in 0..64 {
                    let ty = rt.elab().m.st.sort(crate::level::Level(0));
                    let name = rt.elab().m.n(&format!("x{i}"));
                    let v = rt.elab().m.push_local_raw(name, ty, None, crate::expr::BI::Default);
                    xs.push(rt.elab().m.fvar_id(v));
                    let c = rt.elab().m.lctx;
                    contexts.push(c);
                    let l = lean_lctx(rt, c).unwrap();
                    let decls = local_decls(l.borrow());
                    assert_eq!(decls.len(), xs.len());
                    for (&d, &x) in decls.iter().zip(&xs) {
                        assert!(decl_parts(d).id.eq(fvar_name(&mut rt.host, x).borrow()));
                    }
                    assert_eq!(to_ctx(rt, l.borrow().erase()).unwrap(), c);
                    assert_eq!(rt.host.sync.locals.converted.len(), xs.len());
                }
                let mut c = Ctx(0);
                for &x in &xs { let n = rt.elab().m.fdecl(x).name; c = rt.elab().m.ctx_push(c, x, n); }
                assert!(lean_lctx(rt, c).unwrap().borrow().same(lean_lctx(rt, *contexts.last().unwrap()).unwrap().borrow()));
                assert_eq!(rt.host.sync.locals.converted.len(), xs.len());
                let c = rt.elab().m.ctx_erase(c, &[xs[20]]);
                let l = lean_lctx(rt, c).unwrap();
                let ds = local_decls(l.borrow());
                assert_eq!(ds.len(), 63);
                let removed = fvar_name(&mut rt.host, xs[20]);
                assert!(!ds.iter().any(|&d| decl_parts(d).id.eq(removed.borrow())));
            });
        }).unwrap().join().unwrap();
    }
    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn lean_extensions_of_converted_contexts_extend_their_engine_contexts() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            super::super::set_imports(&["Lean".into()]);
            let mut layer = super::super::Meta::<Native>::load().expect("meta image");
            let mut elab = crate::elab::Elab::new(Native::new(crate::env::Store::empty(), crate::env::Env::new(Vec::new()), crate::info::Info::default()));
            layer.rt.with_test_elab(&mut elab, |rt| {
                let sort = rt.elab().m.st.sort(crate::level::Level(0));
                for i in 0..40 {
                    let name = rt.elab().m.n(&format!("x{i}"));
                    rt.elab().m.push_local_raw(name, sort, None, crate::expr::BI::Default);
                }
                let c0 = rt.elab().m.lctx;
                let persistent = |s: &str| {
                    let n = Obj::<lean::Name>::of_str(s);
                    n.mark_persistent();
                    n
                };
                // Lean code declares new variables in the converted context, past the persistent array's first tail.
                let mut l = lean_lctx(rt, c0).unwrap();
                let mut ids = Vec::new();
                for i in 0..30 {
                    let id = persistent(&format!("prefixTest.y{i}"));
                    let user = persistent(&format!("y{i}"));
                    ids.push(id.clone());
                    let ty = super::super::handles::term(&mut rt.host, sort);
                    l = lean_rt::calls::lctx_mk_local_decl(rt, l, id, user, ty, 0, 0).unwrap();
                }
                assert_eq!(rt.host.sync.converted_prefix(&slots(l.borrow())), Some((40, c0)));
                let c1 = to_ctx(rt, l.borrow().erase()).unwrap();
                let ys: Vec<u32> = ids.iter().map(|id| rt.host.hs.fvar_of[&NameRef(id.borrow())]).collect();
                let mut c = c1;
                for &y in ys.iter().rev() {
                    let (prev, x) = rt.elab().m.ctx_tail(c).unwrap();
                    assert_eq!(x, y);
                    c = prev;
                }
                assert_eq!(c, c0);
                // One more declaration extends the converted context, not the declarations from none.
                let id = persistent("prefixTest.z");
                let user = persistent("z");
                let ty = super::super::handles::term(&mut rt.host, sort);
                let l2 = lean_rt::calls::lctx_mk_local_decl(rt, l.clone(), id.clone(), user, ty, 0, 0).unwrap();
                assert_eq!(rt.host.sync.converted_prefix(&slots(l2.borrow())), Some((70, c1)));
                let c2 = to_ctx(rt, l2.borrow().erase()).unwrap();
                assert_eq!(rt.elab().m.ctx_tail(c2), Some((c1, rt.host.hs.fvar_of[&NameRef(id.borrow())])));
                // The same declarations in slots of their own are the same variables, converted from none.
                let mut copy = lean_rt::calls::lctx_empty(rt).unwrap();
                let parts: Vec<_> = local_decls(l2.borrow()).into_iter()
                    .map(|d| { let p = decl_parts(d); (p.id.to_owned(), p.user_name.to_owned(), p.ty.to_owned()) }).collect();
                for (id, user, ty) in parts {
                    copy = lean_rt::calls::lctx_mk_local_decl(rt, copy, id, user, ty, 0, 0).unwrap();
                }
                assert_eq!(rt.host.sync.converted_prefix(&slots(copy.borrow())), None);
                let c3 = to_ctx(rt, copy.borrow().erase()).unwrap();
                assert_eq!(rt.elab().m.ctx_fvars(c3), rt.elab().m.ctx_fvars(c2));
                assert_eq!(rt.elab().m.ctx_named(c3), rt.elab().m.ctx_named(c2));
                // A context that renames an earlier declaration keeps the last slot, and only the prefix before it.
                let w = persistent("w");
                let renamed = lean_rt::calls::lctx_set_user_name(rt, l2.clone(), ids[0].clone(), w).unwrap();
                assert_eq!(rt.host.sync.converted_prefix(&slots(renamed.borrow())), Some((40, c0)));
                let c4 = to_ctx(rt, renamed.borrow().erase()).unwrap();
                let named = rt.elab().m.ctx_named(c4);
                assert_eq!(named[40], (ys[0], rt.elab().m.n("w")));
                assert_eq!(rt.elab().m.ctx_fvars(c4), rt.elab().m.ctx_fvars(c2));
                drop((l, l2, copy, renamed));
                rt.host.sync.end_declaration();
                rt.host.hs.end_declaration();
            });
        }).unwrap().join().unwrap();
    }
}

#[cfg(test)]
mod isolated_memo_tests {
    use super::*;
    use crate::core::Core as _;
    use crate::meta::{MKind, Meta};

    fn meta() -> Meta {
        Meta::new(crate::env::Store::empty(), crate::env::Env::new(Vec::new()), crate::info::Info::default())
    }

    fn new_mvars(m: &mut Meta, n: usize) {
        let prop = m.st.prop();
        for _ in 0..n { m.new_mvar(prop, MKind::Natural); }
    }

    /// The indices and counter of a context isolated in `caller` numbered from scratch: a layer of its own over the
    /// caller's `reserved`, reserved up to the metavariables that exist.
    fn from_scratch(caller: &DeclarationIndices, m: &Meta) -> (Vec<Option<usize>>, usize) {
        let own = OwnIndices { parent: caller.own.clone(), base: caller.reserved, ..Default::default() };
        let mut fresh = DeclarationIndices {
            by_id: caller.by_id.clone(), own: Some(Rc::new(RefCell::new(own))), reserved: caller.reserved, next: caller.next, memo: Default::default(),
        };
        let (count, next) = (m.num_mvars(), fresh.next);
        let counter = fresh.reserve(count, next, |i| m.undone_mvar(i));
        ((0..count).map(|i| fresh.get(i as u32)).collect(), counter)
    }

    /// The same through `isolated` and its memo, the isolated context dropped afterwards as `isolate` drops it.
    fn memoized(caller: &mut DeclarationIndices, m: &Meta) -> (Vec<Option<usize>>, usize) {
        let count = m.num_mvars();
        let mut isolated = caller.isolated(count, m.undone_ids().0);
        let next = isolated.next;
        let counter = isolated.reserve(count, next, |i| m.undone_mvar(i));
        ((0..count).map(|i| isolated.get(i as u32)).collect(), counter)
    }

    fn agree(caller: &mut DeclarationIndices, m: &Meta) {
        let scratch = from_scratch(caller, m);
        assert_eq!(memoized(caller, m), scratch);
    }

    /// The memo numbers as an isolated context does from scratch across restores that undo below, at and above its
    /// end, a return to a point that brings undone metavariables back, and the caller's own reservations and writes.
    #[test]
    fn memoized_isolated_numbering_is_the_numbering_from_scratch() {
        let mut m = meta();
        let mut caller = DeclarationIndices::default();
        new_mvars(&mut m, 3);
        caller.reserve(3, 0, |i| m.undone_mvar(i));
        new_mvars(&mut m, 5);
        agree(&mut caller, &m);
        // Above the memo's end: metavariables made and undone past it.
        let above = m.save();
        new_mvars(&mut m, 4);
        m.restore(above);
        new_mvars(&mut m, 2);
        agree(&mut caller, &m);
        // At its end.
        let at = m.save();
        agree(&mut caller, &m);
        new_mvars(&mut m, 3);
        agree(&mut caller, &m);
        m.restore(at);
        agree(&mut caller, &m);
        // Below it, then back to a point that holds the undone ones.
        new_mvars(&mut m, 1);
        let below = m.save();
        new_mvars(&mut m, 2);
        let point = m.point();
        new_mvars(&mut m, 2);
        agree(&mut caller, &m);
        m.restore(below);
        new_mvars(&mut m, 3);
        agree(&mut caller, &m);
        m.goto_point(&point);
        agree(&mut caller, &m);
        // The caller's own index and reservation.
        caller.set(9, 40);
        agree(&mut caller, &m);
        let (count, next) = (m.num_mvars() - 2, caller.next);
        caller.reserve(count, next, |i| m.undone_mvar(i));
        new_mvars(&mut m, 2);
        agree(&mut caller, &m);
        // The engine's undone IDs replaced by a copy, whose epochs count a history of their own.
        let copy = m.undone.0.clone();
        let undo = m.save();
        new_mvars(&mut m, 2);
        m.restore(undo);
        m.undone.0 = copy;
        new_mvars(&mut m, 1);
        agree(&mut caller, &m);
        // A caller that is itself isolated.
        let mut inner = caller.isolated(m.num_mvars(), m.undone_ids().0);
        new_mvars(&mut m, 4);
        agree(&mut inner, &m);
        let undo = m.save();
        new_mvars(&mut m, 2);
        agree(&mut inner, &m);
        m.restore(undo);
        agree(&mut inner, &m);
    }
}

#[cfg(test)]
mod pa_tests {
    #[test]
    fn pa_push_preserves_order_and_structure_across_shifts() {
        let mut pa = super::pa_empty::<lean_rt::view::Nat>();
        let n = 1100usize;
        for i in 0..n {
            pa = super::pa_push(pa, lean_rt::obj::Obj::small(i));
        }
        assert_eq!(pa.borrow().size().small(), Some(n));
        assert_eq!(pa.borrow().shift(), 10);
        assert_eq!(pa.borrow().tail_off().small(), Some(1088));
        assert_eq!(pa.borrow().tail().len(), 12);
        let mut elems = Vec::new();
        super::pa_elems(pa.borrow(), &mut elems);
        assert_eq!(elems.len(), n);
        for (i, e) in elems.into_iter().enumerate() {
            assert_eq!(e.small(), Some(i));
        }
    }

    #[test]
    fn sync_version_index_tracks_record_collect_release_and_suspend() {
        use super::{IdSet, Sync, Version};
        use lean_rt::obj::Obj;

        use super::super::metam::testing::empty_map;
        let mk_mctx = |d: usize| -> Obj<super::lean::MetavarContext> {
            Obj::<super::lean::MetavarContext>::new(
                Obj::small(d), Obj::small(0), Obj::small(0), Obj::small(0),
                empty_map(), empty_map(), empty_map(), empty_map(), empty_map(), empty_map(), empty_map(),
            )
        };
        let mk_ver = |obj: Obj<super::lean::MetavarContext>| -> Version<std::rc::Rc<crate::meta::Point>> {
            Version {
                obj: Some(obj),
                point: None,
                seq: 0,
                mvars: 0,
                open: IdSet::default(),
                lmvars: IdSet::default(),
                lopen: IdSet::default(),
                depth: 0,
                declared: IdSet::default(),
                renamed: Default::default(),
                clamped: false,
                scan_open: false,
            }
        };

        let mut sync: Sync<crate::meta::Meta> = Sync::new(Default::default());
        let o0 = mk_mctx(0);
        let o1 = mk_mctx(1);
        let o2 = mk_mctx(2);
        let o3 = mk_mctx(3);
        let (a0, a1, a2, a3) = (o0.borrow().addr(), o1.borrow().addr(), o2.borrow().addr(), o3.borrow().addr());

        // Hold an extra reference to o1 so collect_versions keeps it, while o2 is unheld and collected.
        let pin1 = o1.clone();
        sync.record(mk_ver(o0));
        sync.record(mk_ver(o1));
        sync.record(mk_ver(o2));
        sync.record(mk_ver(o3));
        assert_eq!(sync.find_version_by_addr(a0), Some(0));
        assert_eq!(sync.find_version_by_addr(a1), Some(1));
        assert_eq!(sync.find_version_by_addr(a2), Some(2));
        assert_eq!(sync.find_version_by_addr(a3), Some(3));
        assert_eq!(sync.live_versions, vec![0, 1, 2, 3]);

        sync.collect_versions();
        assert_eq!(sync.find_version_by_addr(a0), Some(0));
        assert_eq!(sync.find_version_by_addr(a1), Some(1));
        assert_eq!(sync.find_version_by_addr(a2), None);
        assert_eq!(sync.find_version_by_addr(a3), Some(3));
        assert_eq!(sync.live_versions, vec![0, 1, 3]);

        // Duplicate address returns highest index (matching `rposition`), and release_above restores prior index.
        sync.push_version(mk_ver(pin1.clone()));
        assert_eq!(sync.find_version_by_addr(a1), Some(4));
        assert_eq!(sync.live_versions, vec![0, 1, 3, 4]);
        sync.release_above(4);
        assert_eq!(sync.find_version_by_addr(a1), Some(1));
        assert_eq!(sync.live_versions, vec![0, 1, 3]);

        // Suspend and resume preserve indices.
        let frame = sync.suspend();
        assert!(sync.versions.is_empty() && sync.live_versions.is_empty());
        assert_eq!(sync.find_version_by_addr(a1), None);
        sync.install_frame(frame);
        assert_eq!(sync.find_version_by_addr(a1), Some(1));
        assert_eq!(sync.find_version_by_addr(a3), Some(3));
        assert_eq!(sync.live_versions, vec![0, 1, 3]);

        // Truncate drops above index 1.
        sync.truncate_versions_drop(1);
        assert_eq!(sync.find_version_by_addr(a0), Some(0));
        assert_eq!(sync.find_version_by_addr(a1), None);
        assert_eq!(sync.find_version_by_addr(a3), None);
        assert_eq!(sync.live_versions, vec![0]);
        drop(pin1);
    }
}
