//! The checking engine: normalization by evaluation.
//!
//! Terms are evaluated into values: closures over environments, neutral terms
//! (a head with a spine of eliminations), sorts and literals. Beta reduction
//! extends an environment instead of substituting, and a definition stays
//! folded in a neutral's head until conversion or a recursor needs it unfolded
//! (lazy delta). Reduction results are memoised on the values themselves.
//!
//! A bound variable entering scope is a de Bruijn *level* together with its
//! type, so a value's meaning never depends on the context it is used in. This
//! lets every cache live for a whole [`Store`], across many declarations.
//!
//! Beyond the official kernel's algorithm the engine checks the premises the
//! semantic soundness argument needs (`resources/soundness-sketch.md`): at the
//! innermost level of a lambda comparison (and for eta) the two bodies' types
//! are fully inferred and compared, and iota and quotient reduction on families
//! that may be propositions check that the constructor application really
//! inhabits the major premise.
use crate::scope_backend::{PackedKind, PackedMeta};
use crate::table::{Lossy, Probe, Table, pack};
use crate::native::Op;
use crate::{
    env::*,
    error::{Error, KernelException, LocalContext, LocalDeclaration, Presentation},
    term::*,
};
use num_bigint::BigUint;
use num_integer::Integer;
use num_traits::{One, ToPrimitive, Zero};
use rustc_hash::FxHashMap;
use smallvec::SmallVec;
use std::sync::Arc;

/// Zero-sized error marker returned on the hot path; the payload lives in `Engine::failure`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Fail;

pub(crate) type Result<T> = std::result::Result<T, Fail>;

/// Compact error code for read-only environment lookups (`View::lookup`, `View::env_agree`,
/// `Engine::collect_values_slice`), keeping their return values register-sized and `Copy`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum LookupErr {
    LooseBound,
    OutsidePruned,
}

impl LookupErr {
    #[cold]
    fn into_failure(self) -> Failure {
        match self {
            Self::LooseBound => "loose bound variable".into(),
            Self::OutsidePruned => "variable outside its pruned environment".into(),
        }
    }
}

mod diagnostic;
mod env_index;
mod reduction;
mod region;
use diagnostic::{DiagnosticExpr, DiagnosticKind};
use env_index::{EnvIndex, NeuIndex};

/// A verdict failure or immutable codes retained for boundary readback.
pub(crate) enum Failure {
    Error(Error),
    Diagnostic(Box<diagnostic::PendingDiagnostic>),
}

/// Application syntax and value codes retained for an argument mismatch.
struct Mismatch {
    e: Expr,
    a: Expr,
    dom: V,
    at: V,
    fn_type: Ty,
    env: EnvId,
    remaining: usize,
}

impl From<Error> for Failure {
    fn from(e: Error) -> Self {
        Self::Error(e)
    }
}
impl From<String> for Failure {
    fn from(message: String) -> Self {
        Self::Error(message.into())
    }
}
impl From<&str> for Failure {
    fn from(message: &str) -> Self {
        Self::Error(message.into())
    }
}

const NONE: u32 = u32::MAX;
/// Upper bound on indices packed into `EnvNode::link` (the top two bits hold the
/// node kind tag: `00` = cons/root holding `base: EnvId`, `01` = pruned/sparse
/// frame holding `frame_start`, `10` = flat dense frame holding `frame_start`).
const ENV_LINK_LIMIT: u32 = 1u32 << 30;
const ENV_LINK_MASK: u32 = ENV_LINK_LIMIT - 1;
const ENV_PRUNED: u32 = 1u32 << 30;
const ENV_DENSE: u32 = 1u32 << 31;

/// The next index into `Store::envs`, kept strictly below `ENV_LINK_LIMIT` so a
/// cons/root `base` in `EnvNode::link` never collides with the frame tags.
#[inline(always)]
fn env_id(len: usize) -> EnvId {
    match u32::try_from(len) {
        Ok(i) if i < ENV_LINK_LIMIT => EnvId(i),
        _ => panic!("environment store exhausted"),
    }
}

/// The next index into `Store::frame_values`, kept strictly below `ENV_LINK_LIMIT`
/// so a frame start in `EnvNode::link` never collides with the kind tags.
#[inline(always)]
fn frame_id(len: usize) -> u32 {
    match u32::try_from(len) {
        Ok(i) if i < ENV_LINK_LIMIT => i,
        _ => panic!("frame store exhausted"),
    }
}

/// The next index of a store table of `len` entries. Indices stay below the
/// sentinels; a store that outgrows them is exhausted.
fn id(len: usize) -> u32 {
    match u32::try_from(len) {
        Ok(i) if i < STUCK => i,
        _ => panic!("value store exhausted"),
    }
}
const STUCK: u32 = u32::MAX - 1;
/// The sum of two counts of a declaration's arguments (parameters, motives, minors, indices, fields).
fn add_arity(a: usize, b: usize) -> usize {
    a.checked_add(b).expect("declaration arity overflow")
}
/// Nesting limit of the engine's recursion; deeper inputs are declined. A
/// level takes about 800 bytes of stack, so the limit stays well within
/// `parse::STACK_BYTES`; real exports reach about 100,000 levels.
const DEPTH_LIMIT: u32 = 500_000;
/// Conversion steps an argument-by-argument comparison may take before the
/// heads are unfolded instead.
const PROBE_BUDGET: u32 = 2048;
/// Cap on the memoization trail recorded by `conv`.
/// The initial pair is always recorded; long lazy-delta sequences still cache
/// their prefix without growing an unbounded `visited` vector or polluting
/// `equal`/`unequal` with millions of transient pairs.
const CONV_VISITED_LIMIT: usize = 4096;

#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug, Default)]
pub(crate) struct V(u32);
const _: () = assert!(std::mem::size_of::<Result<V>>() == 8);
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Default)]
pub(crate) struct EnvId(u32);
/// A type along a Π telescope: a value, or a term under an environment
/// that is evaluated only when needed.
#[derive(Clone, Copy)]
enum Ty {
    Value(V),
    Term(EnvId, Expr),
}

/// The Π at the front of a type: a Π term under an environment, a Π value
/// with its environment and body, or a lambda's type.
#[derive(Clone, Copy)]
enum Pi {
    Term(EnvId, Expr, Expr),
    Closure(V, EnvId, Expr),
    Value(V),
}

/// An interned universe argument list.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Default)]
pub(crate) struct List(u32);

const ROOT: EnvId = EnvId(0);
/// The number of arguments an application is taken apart into on the stack.
const SPINE: usize = 16;
/// The checking scope of terms whose checks no declaration context affects.
const ANY_SCOPE: u32 = u32::MAX;
/// The `Val::Unused` value.
const UNUSED: V = V(0);

/// Union sorted distinct indices with those of a term under `bound` binders.
fn union_vars(vars: &mut Vec<u32>, body: &[u32], bound: u32) {
    let mut merged = Vec::with_capacity(vars.len() + body.len());
    let (mut i, mut j) = (0, 0);
    while j < body.len() && body[j] < bound {
        j += 1;
    }
    while i < vars.len() || j < body.len() {
        let next;
        if j == body.len() || (i < vars.len() && vars[i] < body[j] - bound) {
            next = vars[i];
            i += 1;
        } else {
            next = body[j] - bound;
            j += 1;
            if i < vars.len() && vars[i] == next {
                i += 1;
            }
        }
        merged.push(next);
    }
    *vars = merged;
}

/// What a constant is, as far as evaluation is concerned.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
enum Class {
    Definition,
    Recursor,
    QuotLift,
    QuotInd,
    QuotMk,
    Constructor,
    Inductive,
    Opaque,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
enum Head {
    /// A bound variable that entered scope at binder depth `.0`, of type `.1`.
    Var(u32, V),
    /// A local of the term-level interface; an index into `Store::locals`.
    Local(u32),
    /// A checked `let` binding carrying its evaluated value `.0` and declared type `.1`.
    Let(V, V),
    /// A stuck projection `s.i` out of structure `n` (whose receiver `s` may be
    /// a neutral or a non-neutral value).
    Proj(Name, u32, V),
    /// A non-function value (`Sort`, `Pi`, `Nat`, `Str`) applied to a non-empty spine.
    Stuck(V),
    Const(Name, List, Class),
}

#[derive(Clone, Copy, Debug)]
enum Val {
    /// A head and a contiguous argument spine (index into `Store::spines`, 0 for empty).
    Neutral(Head, u32),
    Lam(Expr, EnvId, Expr),
    Pi(Expr, EnvId, Expr),
    /// The type of a lambda: a domain value, and the lambda's body term whose
    /// type, inferred on instantiation, is the codomain.
    LamType(V, EnvId, Expr),
    Sort(Level),
    /// A natural number literal; an index into `Store::nats`.
    Nat(u32),
    /// A string literal: its literal term.
    Str(Expr),
    /// Stands for an argument the term it is bound in never mentions; never
    /// looked up, since term masks are exact.
    Unused,
}

/// A value and its cached observations. Only a neutral can reduce, and only
/// a binder has a domain. Its immutable kind determines which cache is in use.
#[derive(Clone, Copy)]
struct Slot {
    val: Val,
    whnf_or_domain: u32,
    /// A neutral's head reduct, `STUCK` if none and `NONE` until known.
    red: u32,
}

impl Slot {
    fn new(val: Val) -> Self {
        Slot {
            val,
            whnf_or_domain: NONE,
            red: NONE,
        }
    }
}

/// Contiguous range in `Store::spine_args` for a neutral's arguments.
#[derive(Clone, Copy)]
struct Spine {
    start: u32,
    len: u32,
}

impl Spine {
    /// One past the spine's last argument in `Store::spine_args`.
    #[inline(always)]
    fn end(self) -> usize {
        self.start.checked_add(self.len).expect("spine end overflow") as usize
    }
}

#[inline]
fn head_hash(head: Head) -> u64 {
    const K: u64 = 0x517c_c1b7_2722_0a95;
    let (a, b) = match head {
        Head::Var(lvl, ty) => (pack(1, lvl), u64::from(ty.0)),
        Head::Local(id) => (pack(2, id), 0),
        Head::Proj(n, i, s) => (pack(3, n), pack(i, s.0)),
        Head::Const(n, l, _) => (pack(4, n), u64::from(l.0)),
        Head::Stuck(f) => (pack(5, f.0), 0),
        Head::Let(v, ty) => (pack(6, v.0), u64::from(ty.0)),
    };
    (a.wrapping_mul(K) ^ b).wrapping_mul(K)
}

#[inline]
fn neu_hash_args(head: Head, args: &[V]) -> u32 {
    const K: u64 = 0x517c_c1b7_2722_0a95;
    let mut h = head_hash(head) ^ u64::from(args.len() as u32);
    for &v in args {
        h = (h.rotate_left(5) ^ u64::from(v.0)).wrapping_mul(K);
    }
    (h >> 32) as u32
}

#[inline]
fn neu_hash_parts(head: Head, prefix: &[V], extra: &[V]) -> u32 {
    const K: u64 = 0x517c_c1b7_2722_0a95;
    let mut h = head_hash(head) ^ u64::from((prefix.len() + extra.len()) as u32);
    for &v in prefix {
        h = (h.rotate_left(5) ^ u64::from(v.0)).wrapping_mul(K);
    }
    for &v in extra {
        h = (h.rotate_left(5) ^ u64::from(v.0)).wrapping_mul(K);
    }
    (h >> 32) as u32
}

#[inline]
fn neu_hash_of(vals: &[Slot], spines: &[Spine], spine_args: &[V], v: V) -> u32 {
    let val = vals[v.0 as usize].val;
    let (head, sp) = match val {
        Val::Neutral(head, sp) => (head, sp),
        _ => unreachable!("neu_hash_of on non-neutral"),
    };
    let s = spines[sp as usize];
    let args = &spine_args[s.start as usize..s.end()];
    neu_hash_args(head, args)
}

#[derive(Clone, Copy)]
struct EnvNode {
    parent: EnvId,
    value: V,
    len: u32,
    /// The universe substitution in force, an index into `Store::substs`.
    subst: u32,
    /// Tagged payload:
    /// - `< ENV_PRUNED` (`00`): cons/root node; value is `base: EnvId` (the
    ///   nearest ancestor frame or root, or `self` for a root).
    /// - `ENV_PRUNED | start` (`01`): pruned/sparse frame starting at `start`
    ///   in `Store::frame_values`.
    /// - `ENV_DENSE | start` (`10`): flat dense frame holding all `len` values
    ///   contiguously starting at `start` in `Store::frame_values`.
    link: u32,
    /// The last pruning of this environment; its presence is the cached mask.
    pruned: EnvId,
    /// The variables below 64 that have values here.
    presence: u64,
}

impl EnvNode {
    #[inline(always)]
    fn is_cons(self) -> bool {
        self.link < ENV_PRUNED
    }

    #[inline(always)]
    fn is_frame(self) -> bool {
        self.link >= ENV_PRUNED
    }

    #[inline(always)]
    fn is_dense(self) -> bool {
        (self.link & ENV_DENSE) != 0
    }

    #[inline(always)]
    fn base_env(self) -> EnvId {
        debug_assert!(self.is_cons());
        EnvId(self.link)
    }

    #[inline(always)]
    fn frame_start(self) -> u32 {
        debug_assert!(self.is_frame());
        self.link & ENV_LINK_MASK
    }
}

const _: () = assert!(std::mem::size_of::<EnvNode>() == 32);

/// Tiny L1-resident direct-mapped overflow cache for `(env, mask) -> pruned`
/// beyond the single inline `EnvNode::pruned` slot (`1024 * 8 B = 8 KiB`).
/// `ROOT` (`EnvId(0)`) is never pruned and acts as the empty-slot sentinel.
const PRUNED_CACHE_BITS: u32 = 10;

#[derive(Clone, Copy, Default)]
struct PrunedSlot {
    env: EnvId,
    pruned: EnvId,
}

#[derive(Clone, Default)]
struct PrunedCache {
    slots: Vec<PrunedSlot>,
}

impl PrunedCache {
    #[inline(always)]
    fn idx(env: EnvId, mask: u64) -> usize {
        const K: u64 = 0x9E37_79B9_7F4A_7C15;
        ((u64::from(env.0).wrapping_mul(K) ^ mask).wrapping_mul(K) >> (64 - PRUNED_CACHE_BITS))
            as usize
    }

    #[inline(always)]
    fn get(&self, env: EnvId, mask: u64, envs: &[EnvNode]) -> Option<EnvId> {
        debug_assert!(env != ROOT);
        if self.slots.is_empty() {
            return None;
        }
        let slot = self.slots[Self::idx(env, mask)];
        if slot.env == env && envs[slot.pruned.0 as usize].presence == mask {
            Some(slot.pruned)
        } else {
            None
        }
    }

    #[inline(always)]
    fn insert(&mut self, env: EnvId, mask: u64, pruned: EnvId) {
        debug_assert!(env != ROOT && pruned != ROOT);
        if self.slots.is_empty() {
            self.alloc();
        }
        let i = Self::idx(env, mask);
        self.slots[i] = PrunedSlot { env, pruned };
    }

    #[cold]
    #[inline(never)]
    fn alloc(&mut self) {
        self.slots = vec![PrunedSlot::default(); 1 << PRUNED_CACHE_BITS];
    }

    fn clear(&mut self) {
        if !self.slots.is_empty() {
            self.slots.fill(PrunedSlot::default());
        }
    }

    fn size(&self) -> usize {
        self.slots.capacity() * std::mem::size_of::<PrunedSlot>()
    }
}

#[inline]
fn binding_hash(parent: EnvId, value: V) -> u32 {
    (pack(parent.0, value.0).wrapping_mul(0x9e37_79b9_7f4a_7c15) >> 32) as u32
}

fn frame_hash(subst: u32, mask: u64, values: &[V]) -> u32 {
    const K: u64 = 0x517c_c1b7_2722_0a95;
    let mut hash = (u64::from(subst) ^ mask.rotate_left(32)).wrapping_mul(K);
    for v in values {
        hash = (hash.rotate_left(5) ^ u64::from(v.0)).wrapping_mul(K);
    }
    (hash >> 32) as u32
}

#[inline]
fn frame_hash_one(subst: u32, mask: u64, value: V) -> u32 {
    const K: u64 = 0x517c_c1b7_2722_0a95;
    let hash = (u64::from(subst) ^ mask.rotate_left(32)).wrapping_mul(K);
    let hash = (hash.rotate_left(5) ^ u64::from(value.0)).wrapping_mul(K);
    (hash >> 32) as u32
}

#[inline]
fn env_frame_hash(envs: &[EnvNode], values: &[V], id: EnvId) -> u32 {
    let f = &envs[id.0 as usize];
    if f.presence.is_power_of_two() {
        frame_hash_one(f.subst, f.presence, f.value)
    } else {
        let old = f.frame_start() as usize;
        let end = old + f.presence.count_ones() as usize;
        frame_hash(f.subst, f.presence, &values[old..end])
    }
}

struct Subst {
    params: Arc<[Name]>,
    levels: List,
    root: EnvId,
}

/// What a constant's type and value say about its applications: bit `i` of
/// `argument_props` when argument `i` is a proof; bit `i` of `absent` when
/// the constant is a definition that unfolds to a function whose value and
/// type never mention argument `i`; bit `k` of `known` when whether an
/// application to `k` arguments is a proof is known, and then bit `k` of
/// `proofs` when it is.
#[derive(Clone, Copy, Default)]
struct Signature {
    argument_props: u64,
    absent: u64,
    known: u64,
    proofs: u64,
}

impl Signature {
    /// The arguments two equally headed applications need not agree on:
    /// proofs are equal by irrelevance, absent arguments by unfolding.
    fn ignorable(&self) -> u64 {
        self.argument_props | self.absent
    }
}

struct LocalInfo {
    index: u32,
    ty: V,
    value: Option<Expr>,
    /// The local as a value.
    head: V,
}

/// Values and every cache over them. A store serves many declarations, also
/// across environment snapshots: its values refer only to terms of the
/// frozen (shared, append-only) term storage, never to terms an engine
/// creates, and to the store's own universe levels. Read-back, which creates
/// terms, is only used by the term-level interface with stores of its own.
pub(crate) struct Store {
    /// The universe levels of values; independent of any term storage, so
    /// that a store can outlive the term snapshots it evaluated.
    u: Universes,
    /// Whether two levels are equivalent, by ordered pair.
    level_eqs: FxHashMap<(Level, Level), bool>,
    /// Levels imported from frozen term storage.
    imported: Table<Level>,
    vals: Vec<Slot>,
    spines: Vec<Spine>,
    spine_args: Vec<V>,
    envs: Vec<EnvNode>,
    /// Captured values in increasing variable order within each pruned frame.
    /// A frame starts at its environment's `frame_start` and has one value per
    /// set bit in that environment's `presence` mask.
    frame_values: Vec<V>,
    /// Frames by a hash of their substitution, mask and values.
    frame_ids: EnvIndex,
    /// L1-resident overflow cache for `(env, mask) -> pruned` beyond `EnvNode::pruned`.
    pruned_cache: PrunedCache,
    /// Sorted exact loose-variable sets, including indices beyond 63.
    exact_vars: FxHashMap<Expr, Vec<u32>>,
    /// Representatives agreeing on the universe substitution and listed variables.
    sparse_envs: FxHashMap<(u32, Vec<(u32, V)>), EnvId>,
    sparse_keys: Table<EnvId>,
    /// Environments in which every index below the length is present.
    complete_envs: Table<()>,
    /// Variable and value vector payloads owned by the sparse-key caches.
    sparse_bytes: usize,
    lists: Vec<Box<[Level]>>,
    /// Heap payload bytes owned by `lists` and `list_ids` boxed slices.
    lists_bytes: usize,
    list1: Table<List>,
    list2: Table<List>,
    list_ids: FxHashMap<Box<[Level]>, List>,
    nats: Vec<Arc<BigUint>>,
    nats_bytes: usize,
    nat_ids: FxHashMap<Arc<BigUint>, V>,
    substs: Vec<Subst>,
    locals: Vec<LocalInfo>,
    /// Interned neutrals (N-ary applications and stuck projections).
    neus: NeuIndex,
    heads: Table<V>,
    vars: Table<V>,
    /// Direct-mapped Pi instantiation cache `(pi_v, arg_v) -> codomain_v`.
    insts: Lossy<16>,
    sorts: Table<V>,
    /// Cached `Val::Sort(0)` (`Prop`) value ID, or `UNUSED` until created.
    prop_val: V,
    extended: EnvIndex,
    subst_ids: Table<u32>,
    /// Locals by local context, index, type and value.
    local_ids: FxHashMap<(u32, u32, Expr, Option<Expr>), V>,
    /// The local context in force: locals of different contexts are
    /// different values, whatever their indices.
    context: u32,
    literals: FxHashMap<Expr, V>,
    subst_levels: Table<Level>,
    subst_lists: Table<List>,
    eval: Table<V>,
    /// The value of each constant or sort term under each universe
    /// substitution.
    consts: Table<V>,
    /// The type and universe arguments of each constant term under each
    /// universe substitution, and the scope it was last checked in (0 for
    /// none).
    const_infer: Table<(V, List, u32)>,
    /// The universe argument list of each constant term.
    const_lists: Table<List>,
    /// The substituted universe argument list of each constant term under each
    /// universe substitution.
    const_subst_lists: Table<List>,
    const_types: FxHashMap<(Name, List), V>,
    unfolded: FxHashMap<(Name, List), V>,
    /// Evaluated recursor rule right-hand sides, by recursor, rule and
    /// universe arguments: the rule's universe parameters are its recursor's.
    rules: FxHashMap<(Name, Expr, u32), V>,
    infer: Table<(V, u32)>,
    types: FxHashMap<V, V>,
    checked: Table<V>,
    props: FxHashMap<V, bool>,
    /// Closedness of immutable value graphs, computed only when queried.
    closed: Vec<Option<bool>>,
    /// Conversion verdicts by ordered pair, for lazy and eager comparison.
    equal: [Table<()>; 2],
    unequal: [Table<()>; 2],
    /// Pairs found structurally different by `congruent`.
    incongruent: [Table<()>; 2],
    scopes: FxHashMap<(Vec<Name>, bool, bool), u32>,
    last_scope: (Vec<Name>, bool, bool, u32),
    native: FxHashMap<Name, bool>,
    signatures: FxHashMap<Name, Signature>,
    /// The context generation of the jobs whose values it holds (`synthetic`).
    generation: Option<u64>,
    /// The engine-known names its native verdicts were checked with (`synthetic::Context::known`).
    verdict_known: Known,
}

impl Default for Store {
    fn default() -> Self {
        let mut store = Self {
            u: Universes::default(),
            level_eqs: Default::default(),
            imported: Default::default(),
            vals: Default::default(),
            spines: Default::default(),
            spine_args: Default::default(),
            envs: Default::default(),
            frame_values: Default::default(),
            frame_ids: Default::default(),
            pruned_cache: Default::default(),
            exact_vars: Default::default(),
            sparse_envs: Default::default(),
            sparse_keys: Default::default(),
            complete_envs: Default::default(),
            sparse_bytes: 0,
            lists: Default::default(),
            lists_bytes: 0,
            list1: Default::default(),
            list2: Default::default(),
            list_ids: Default::default(),
            nats: Default::default(),
            nats_bytes: 0,
            nat_ids: Default::default(),
            substs: Default::default(),
            locals: Default::default(),
            neus: Default::default(),
            heads: Default::default(),
            vars: Default::default(),
            insts: Default::default(),
            sorts: Default::default(),
            prop_val: UNUSED,
            extended: Default::default(),
            subst_ids: Default::default(),
            local_ids: Default::default(),
            context: 0,
            literals: Default::default(),
            subst_levels: Default::default(),
            subst_lists: Default::default(),
            eval: Default::default(),
            consts: Default::default(),
            const_infer: Default::default(),
            const_lists: Default::default(),
            const_subst_lists: Default::default(),
            const_types: Default::default(),
            unfolded: Default::default(),
            rules: Default::default(),
            infer: Default::default(),
            types: Default::default(),
            checked: Default::default(),
            props: Default::default(),
            closed: Default::default(),
            equal: Default::default(),
            unequal: Default::default(),
            incongruent: Default::default(),
            scopes: Default::default(),
            last_scope: (Vec::new(), false, false, 0),
            native: Default::default(),
            signatures: Default::default(),
            generation: None,
            verdict_known: Known::NONE,
        };
        store.init();
        store
    }
}

impl Store {
    /// Start afresh, keeping what is known about constants independently of
    /// any value (relevance signatures and arithmetic authorizations) and the
    /// tables' allocations.
    pub(crate) fn clear(&mut self) {
        let Store {
            u,
            level_eqs,
            imported,
            vals,
            spines,
            spine_args,
            envs,
            frame_values,
            frame_ids,
            pruned_cache,
            exact_vars,
            sparse_envs,
            sparse_keys,
            complete_envs,
            sparse_bytes,
            lists,
            lists_bytes,
            list1,
            list2,
            list_ids,
            nats,
            nats_bytes,
            nat_ids,
            substs,
            locals,
            neus,
            heads,
            vars,
            insts,
            sorts,
            prop_val,
            extended,
            subst_ids,
            local_ids,
            context,
            literals,
            subst_levels,
            subst_lists,
            eval,
            consts,
            const_infer,
            const_lists,
            const_subst_lists,
            const_types,
            unfolded,
            rules,
            infer,
            types,
            checked,
            props,
            closed,
            equal,
            unequal,
            incongruent,
            scopes,
            last_scope,
            native: _,
            signatures: _,
            generation: _,
            verdict_known: _,
        } = self;
        *u = Universes::default();
        level_eqs.clear();
        imported.clear();
        vals.clear();
        spines.clear();
        spine_args.clear();
        envs.clear();
        frame_values.clear();
        frame_ids.clear();
        pruned_cache.clear();
        exact_vars.clear();
        sparse_envs.clear();
        sparse_keys.clear();
        complete_envs.clear();
        *sparse_bytes = 0;
        lists.clear();
        *lists_bytes = 0;
        list1.clear();
        list2.clear();
        list_ids.clear();
        nats.clear();
        *nats_bytes = 0;
        nat_ids.clear();
        substs.clear();
        locals.clear();
        neus.clear();
        heads.clear();
        vars.clear();
        insts.clear();
        sorts.clear();
        *prop_val = UNUSED;
        extended.clear();
        subst_ids.clear();
        local_ids.clear();
        *context = 0;
        literals.clear();
        subst_levels.clear();
        subst_lists.clear();
        eval.clear();
        consts.clear();
        const_infer.clear();
        const_lists.clear();
        const_subst_lists.clear();
        const_types.clear();
        unfolded.clear();
        rules.clear();
        infer.clear();
        types.clear();
        checked.clear();
        props.clear();
        closed.clear();
        equal[0].clear();
        equal[1].clear();
        unequal[0].clear();
        unequal[1].clear();
        incongruent[0].clear();
        incongruent[1].clear();
        scopes.clear();
        last_scope.3 = 0;
        self.init();
    }

    /// After a successful declaration check, only the store holds NbE IDs.
    /// Release their arenas and dependent caches together before IDs are reused.
    /// Signatures and native authorizations refer only to declaration names.
    pub(crate) fn release_values(&mut self) {
        *self = Self {
            native: std::mem::take(&mut self.native),
            signatures: std::mem::take(&mut self.signatures),
            generation: self.generation,
            verdict_known: self.verdict_known,
            ..Self::default()
        };
    }

    /// This store afresh, keeping its native verdicts, which depend only on declarations installed before them: for a
    /// store that serves the checks of the next package.
    pub(crate) fn reset_keeping_verdicts(&mut self) {
        *self = Self { native: std::mem::take(&mut self.native), verdict_known: self.verdict_known, ..Self::default() };
    }

    /// A fresh store holding `verdicts`, checked with the engine-known names `known`.
    pub(crate) fn with_verdicts(known: Known, verdicts: FxHashMap<Name, bool>) -> Self {
        Self { native: verdicts, verdict_known: known, ..Self::default() }
    }
    /// Extract this store's engine-known names and native verdicts, dropping all values and caches.
    pub(crate) fn into_verdicts(self) -> (Known, FxHashMap<Name, bool>) {
        (self.verdict_known, self.native)
    }
    /// The engine-known names its native verdicts were checked with.
    pub(crate) fn verdict_known(&self) -> Known {
        self.verdict_known
    }
    /// Keep its native verdicts for checks that resolve the engine-known names as `known`: only when they were
    /// checked with the same resolution of every one of them, which a verdict's schema check read (`native`).
    pub(crate) fn keep_verdicts_for(&mut self, known: Known) {
        if self.verdict_known != known {
            self.native.clear();
            self.verdict_known = known;
        }
    }
    /// The native verdicts it holds.
    pub(crate) fn recorded_verdicts(&self) -> &FxHashMap<Name, bool> {
        &self.native
    }

    /// The native verdicts, by operation (`native::authorized`).
    pub(crate) fn verdicts(&mut self) -> &mut FxHashMap<Name, bool> {
        &mut self.native
    }

    /// This store for a job of `context`: a fresh store unless its values are of that context generation's jobs. A
    /// fresh store keeps the native verdicts when `context` resolves every engine-known name alike
    /// ([`Store::keep_verdicts_for`]): a verdict depends only on the operations' definitions, which a later generation
    /// keeps (only a rollback, which drops every store, removes declarations, and a mask swaps only partial
    /// definitions, which no check unfolds), and on those names.
    pub(crate) fn for_context(mut self, context: &crate::synthetic::Context) -> Self {
        if self.generation.is_some_and(|g| g != context.generation) {
            self = Self { native: std::mem::take(&mut self.native), verdict_known: self.verdict_known, ..Self::default() };
        }
        self.keep_verdicts_for(context.known());
        self.generation = Some(context.generation);
        self
    }

    /// The entries every store starts with: the unused value, the empty
    /// spine, the root environment and the empty level list.
    fn init(&mut self) {
        self.vals.push(Slot::new(Val::Unused));
        self.spines.push(Spine { start: 0, len: 0 });
        self.envs.push(EnvNode {
            parent: ROOT,
            value: V(0),
            len: 0,
            subst: NONE,
            link: ROOT.0,
            pruned: ROOT,
            presence: 0,
        });
        self.lists.push(Box::new([]));
        self.list_ids.insert(Box::new([]), List(0));
    }

    /// Record what `congruent` found for the pair `key`: equal structure is
    /// conversion; a difference found with budget to spare (`decided`) is
    /// found again.
    fn record_congruence(&mut self, eager: usize, key: u64, equal: bool, decided: bool) {
        if equal {
            self.equal[eager].insert(key, ());
        } else if decided {
            self.incongruent[eager].insert(key, ());
        }
    }

    /// Start a local context whose locals are new values.
    pub(crate) fn new_local_context(&mut self) {
        self.context = self.context.checked_add(1).expect("local context overflow");
        self.insts.clear();
    }

    /// The bytes of heap capacity currently allocated across every value and
    /// cache table of the store (everything released by [`Store::release_values`]).
    pub(crate) fn size(&self) -> usize {
        fn vec<T>(v: &Vec<T>) -> usize {
            v.capacity() * std::mem::size_of::<T>()
        }
        fn map_cap<K, T>(cap: usize) -> usize {
            let buckets = if cap == 0 {
                0
            } else {
                cap.saturating_add(cap / 7).next_power_of_two()
            };
            buckets * (std::mem::size_of::<(K, T)>() + 1)
        }
        fn map<K, T>(m: &FxHashMap<K, T>) -> usize {
            map_cap::<K, T>(m.capacity())
        }
        fn table<T: Copy + Default>(t: &Table<T>) -> usize {
            t.size()
        }
        let Store {
            u,
            level_eqs,
            imported,
            vals,
            spines,
            spine_args,
            envs,
            frame_values,
            frame_ids,
            pruned_cache,
            exact_vars,
            sparse_envs,
            sparse_keys,
            complete_envs,
            sparse_bytes,
            lists,
            lists_bytes,
            list1,
            list2,
            list_ids,
            nats,
            nats_bytes,
            nat_ids,
            substs,
            locals,
            neus,
            heads,
            vars,
            insts,
            sorts,
            prop_val: _,
            extended,
            subst_ids,
            local_ids,
            context: _,
            literals,
            subst_levels,
            subst_lists,
            eval,
            consts,
            const_infer,
            const_lists,
            const_subst_lists,
            const_types,
            unfolded,
            rules,
            infer,
            types,
            checked,
            props,
            closed,
            equal,
            unequal,
            incongruent,
            scopes,
            last_scope,
            // Name-keyed metadata preserved across `release_values()`.
            native: _,
            signatures: _,
            generation: _,
            verdict_known: _,
        } = self;
        let (u_base_cap, u_tail_cap) = u.levels.allocation_counts();
        let (_, um_base_cap, _, um_tail_cap) = u.map.allocation_counts();
        let table_size = (u_base_cap + u_tail_cap) * std::mem::size_of::<crate::term::Univ>()
            + map_cap::<crate::term::Univ, Level>(um_base_cap)
            + map_cap::<crate::term::Univ, Level>(um_tail_cap)
            + map(level_eqs)
            + table(imported)
            + vec(vals)
            + vec(spines)
            + vec(spine_args)
            + vec(envs)
            + vec(frame_values)
            + frame_ids.size()
            + pruned_cache.size()
            + map(exact_vars)
            + map(sparse_envs)
            + table(sparse_keys)
            + table(complete_envs)
            + *sparse_bytes
            + vec(lists)
            + *lists_bytes
            + table(list1)
            + table(list2)
            + map(list_ids)
            + vec(nats)
            + map(nat_ids)
            + vec(substs)
            + vec(locals)
            + neus.size()
            + table(heads)
            + table(vars)
            + insts.size()
            + table(sorts)
            + extended.size()
            + table(subst_ids)
            + map(local_ids)
            + map(literals)
            + table(subst_levels)
            + table(subst_lists)
            + table(eval)
            + table(consts)
            + table(const_infer)
            + table(const_lists)
            + table(const_subst_lists)
            + map(const_types)
            + map(unfolded)
            + map(rules)
            + table(infer)
            + map(types)
            + table(checked)
            + map(props)
            + vec(closed)
            + equal
                .iter()
                .chain(unequal)
                .chain(incongruent)
                .map(table)
                .sum::<usize>()
            + map(scopes)
            + vec(&last_scope.0);
        table_size.saturating_add(*nats_bytes)
    }

    /// The bytes of live entries held across value and cache tables, excluding
    /// `BigUint` limb storage in `nats`. In-check admission thresholds use this
    /// so numeral limb accounting does not alter within-declaration behavior.
    pub(super) fn table_live_size(&self) -> usize {
        fn vec<T>(v: &Vec<T>) -> usize {
            v.len() * std::mem::size_of::<T>()
        }
        fn map<K, T>(m: &FxHashMap<K, T>) -> usize {
            m.len() * (std::mem::size_of::<(K, T)>() + 1)
        }
        fn table<T: Copy + Default>(t: &Table<T>) -> usize {
            t.live_size()
        }
        let Store {
            u,
            level_eqs,
            imported,
            vals,
            spines,
            spine_args,
            envs,
            frame_values,
            frame_ids,
            pruned_cache: _,
            exact_vars,
            sparse_envs,
            sparse_keys,
            complete_envs,
            sparse_bytes,
            lists,
            lists_bytes,
            list1,
            list2,
            list_ids,
            nats,
            nats_bytes: _,
            nat_ids,
            substs,
            locals,
            neus,
            heads,
            vars,
            insts: _,
            sorts,
            prop_val: _,
            extended,
            subst_ids,
            local_ids,
            context: _,
            literals,
            subst_levels,
            subst_lists,
            eval,
            consts,
            const_infer,
            const_lists,
            const_subst_lists,
            const_types,
            unfolded,
            rules,
            infer,
            types,
            checked,
            props,
            closed,
            equal,
            unequal,
            incongruent,
            scopes,
            last_scope: _,
            native: _,
            signatures: _,
            generation: _,
            verdict_known: _,
        } = self;
        let (um_base_len, um_tail_len) = u.map.entry_counts();
        u.levels.len() * std::mem::size_of::<crate::term::Univ>()
            + (um_base_len + um_tail_len) * (std::mem::size_of::<(crate::term::Univ, Level)>() + 1)
            + map(level_eqs)
            + table(imported)
            + vec(vals)
            + vec(spines)
            + vec(spine_args)
            + vec(envs)
            + vec(frame_values)
            + frame_ids.live_size()
            + map(exact_vars)
            + map(sparse_envs)
            + table(sparse_keys)
            + table(complete_envs)
            + *sparse_bytes
            + vec(lists)
            + *lists_bytes
            + table(list1)
            + table(list2)
            + map(list_ids)
            + vec(nats)
            + map(nat_ids)
            + vec(substs)
            + vec(locals)
            + neus.live_size()
            + table(heads)
            + table(vars)
            + table(sorts)
            + extended.live_size()
            + table(subst_ids)
            + map(local_ids)
            + map(literals)
            + table(subst_levels)
            + table(subst_lists)
            + table(eval)
            + table(consts)
            + table(const_infer)
            + table(const_lists)
            + table(const_subst_lists)
            + map(const_types)
            + map(unfolded)
            + map(rules)
            + table(infer)
            + map(types)
            + table(checked)
            + map(props)
            + vec(closed)
            + equal
                .iter()
                .chain(unequal)
                .chain(incongruent)
                .map(table)
                .sum::<usize>()
            + map(scopes)
    }

    /// The bytes of live entries currently held across every value and cache
    /// table of the store, plus estimated `BigUint` limb bytes in `nats`
    /// (drops back to `Store::default().live_size()` after [`Store::clear`]).
    pub(crate) fn live_size(&self) -> usize {
        self.table_live_size().saturating_add(self.nats_bytes)
    }

    #[cfg(any(debug_assertions, test))]
    pub(crate) fn expected_nats_bytes(&self) -> usize {
        self.nats
            .iter()
            .fold(0usize, |acc, n| acc.saturating_add(nat_limb_bytes(n)))
    }
}

mod string_schema;

/// Whether the string literal support names, as `known` resolves them, are declared in `env` with the
/// signatures string literal expansion requires.
pub(crate) fn canonical_string_package(t: &Terms, env: &Environment, known: Known) -> bool {
    string_schema::supported(t, env, known)
}

pub(crate) const EAGER_REDUCE_NAME: &str = "eagerReduce";

/// Names the engine treats specially, resolved once per engine or snapshot.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) struct Known {
    pub(crate) nat: Option<Name>,
    pub(crate) nat_zero: Option<Name>,
    pub(crate) nat_succ: Option<Name>,
    pub(crate) string: Option<Name>,
    pub(crate) string_of_list: Option<Name>,
    pub(crate) char_: Option<Name>,
    pub(crate) char_of_nat: Option<Name>,
    pub(crate) list: Option<Name>,
    pub(crate) list_nil: Option<Name>,
    pub(crate) list_cons: Option<Name>,
    pub(crate) bool_true: Option<Name>,
    pub(crate) bool_false: Option<Name>,
    pub(crate) eager_reduce: Option<Name>,
    pub(crate) and: Option<Name>,
}

impl Known {
    /// No builtin resolved.
    pub(crate) const NONE: Known = Known {
        nat: None, nat_zero: None, nat_succ: None, string: None, string_of_list: None, char_: None, char_of_nat: None,
        list: None, list_nil: None, list_cons: None, bool_true: None, bool_false: None, eager_reduce: None, and: None,
    };
    /// The builtins as a check in `context` resolves them (`synthetic::known`).
    pub(crate) fn new(env: &Environment, context: &crate::synthetic::Context) -> Self {
        crate::synthetic::known(env, context)
    }
    /// The builtins as `name` resolves their spellings.
    pub(crate) fn resolved(name: impl Fn(&str) -> Option<Name>) -> Self {
        Self {
            nat: name("Nat"),
            nat_zero: name("Nat.zero"),
            nat_succ: name("Nat.succ"),
            string: name("String"),
            string_of_list: name("String.ofList"),
            char_: name("Char"),
            char_of_nat: name("Char.ofNat"),
            list: name("List"),
            list_nil: name("List.nil"),
            list_cons: name("List.cons"),
            bool_true: name("Bool.true"),
            bool_false: name("Bool.false"),
            eager_reduce: name(EAGER_REDUCE_NAME),
            and: name("And"),
        }
    }
}

/// Names introduced by native arithmetic and numeral expansion, and the
/// constant occurrences in the expansion of a string literal, as `known` names them.
pub(crate) fn recursor_dependency_names(known: Known) -> (
    [Option<Name>; 5], [Option<Name>; 3], [Option<Name>; 2],
) {
    (
        [known.nat, known.nat_zero, known.nat_succ, known.bool_true, known.bool_false],
        [known.string_of_list, known.list_nil, known.char_],
        [known.list_cons, known.char_of_nat],
    )
}

/// Resolve the dependency slots for natural and string literals.
pub(crate) fn literal_dependency_names(env: &Environment) -> ([Option<Name>; 3], [Option<Name>; 10]) {
    let known = Known::new(env, &crate::synthetic::Context::LIVE);
    (
        [known.nat, known.nat_zero, known.nat_succ],
        [known.string, known.string_of_list, known.char_, known.char_of_nat,
            known.list, known.list_nil, known.list_cons, known.nat, known.nat_zero, known.nat_succ],
    )
}

/// When an engine computes binary Nat operations natively. The verdicts are its store's (`Store::verdicts`), which
/// only the engine's owner records: an engine never checks equation schemas itself, so the engine that checks them
/// is not part of the evaluation it authorizes.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Native {
    /// Never: the engine checking equation schemas (`native`).
    Off,
    /// For the operations the store has a positive verdict for: the checks of inductive types and quotients, whose
    /// owner records the verdicts first (`Input::take_package_store`) or records none.
    Recorded,
    /// As `Recorded`, and an operation without a verdict stops the check, recording it as wanted.
    OnDemand,
}

pub(crate) fn named_reduction(name: &str) -> bool {
    name == EAGER_REDUCE_NAME || Op::of(name).is_some()
}

/// Stock charges one machine word for a scalar and whole 64-bit limbs otherwise.
fn numeral_bytes(n: &BigUint) -> u64 {
    let limbs = n.bits().div_ceil(64);
    if limbs == 0 { 8 } else { limbs * 8 }
}

/// Estimated heap bytes of one resident `BigUint` entry in `Store::nats` (at least 8 bytes, including zero).
pub(super) fn nat_limb_bytes(n: &BigUint) -> usize {
    let bytes = numeral_bytes(n);
    if bytes > usize::MAX as u64 {
        usize::MAX
    } else {
        bytes as usize
    }
}

/// One step of conversion: a verdict, or an equivalent pair to compare next.
enum Step {
    Done(bool),
    Next(V, V),
    Unfolded(V, V),
}

pub(crate) struct Engine<'a> {
    pub t: Terms,
    /// The frozen packed terms, indexed directly; later terms are read through `t`.
    packed: &'a [PackedNode],
    /// The frozen `Let`/`Proj` side payload pairs, indexed directly.
    extra: &'a [[u32; 2]],
    /// Cached per-declaration metadata from `env.checking_cache()`, indexed directly.
    decl_meta: &'a [DeclMeta],
    #[cfg(debug_assertions)]
    frozen_len: usize,
    pub env: &'a Environment,
    /// How spellings resolve for this check: the context of its job or of its package's stage (`Input::context`), or
    /// [`crate::synthetic::Context::LIVE`], which resolves them in `env`, for a query or a quotient.
    pub(crate) context: &'a crate::synthetic::Context,
    s: Store,
    pub(crate) params: Vec<Name>,
    /// The locals of the term-level interface, which `Node::Free` refers to.
    /// Initialized before checking and only extended while checking.
    locals: Vec<(Expr, Option<Expr>)>,
    pub(crate) local_binders: Vec<(u32, Expr)>,
    /// Full inferences without loose binders, keyed by universe root and term.
    local_infer: Table<V>,
    /// Evaluations under the same local-context prefix and universe root.
    local_eval: Table<V>,
    /// The values already assigned to this engine's term-level locals.
    local_values: Vec<Option<V>>,
    scope: u32,
    unsafe_: bool,
    known: Known,
    config: crate::limits::Config,
    /// The schema verdict for this engine's environment and terms.
    string_expansion_supported: Option<bool>,
    /// Conversion may compute Nat arithmetic on terms with variables
    /// (an `eagerReduce` argument is being checked).
    eager: bool,
    /// When binary Nat operations compute natively.
    native: Native,
    /// The operation whose missing verdict stopped this check ([`Native::OnDemand`]).
    wanted: Option<Name>,
    /// Binder depth: every variable in scope has a smaller level.
    d: u32,
    depth: u32,
    depth_limit: u32,
    /// The heartbeats this engine's check may still take (`limits`).
    pub(crate) budget: crate::limits::Budget,
    admission: reduction::Admission,
    in_whnf: bool,
    first_trial_env: u32,
    trial_evals: Vec<reduction::Evaluation>,
    /// Earliest value count at which an unlimited attempt may reclaim a suffix.
    region_at: usize,
    region: Option<Box<region::RegionFrame>>,
    dropped_whnf_fps: FxHashMap<u64, ()>,
    /// Reverse index for substitutions born in a scratch region. An ID
    /// reused after rollback receives its new key before any evacuation.
    region_subst_keys: FxHashMap<u32, u64>,
    closures: FxHashMap<(bool, Expr, EnvId, Expr), V>,
    /// Remaining conversion and reduction steps of the current argument
    /// probe.
    probe: Option<u32>,
    /// Whether the current probe ran out of steps inside a reduction, which
    /// it then abandons with an error.
    aborted: bool,
    /// The failure payload recorded by the most recent `Err(Fail)` return.
    failure: Option<Failure>,
}

/// Shared access to an engine's state, for its read-only operations. The
/// term storage, the store and the locals are borrowed for `'v`; the frozen
/// terms and the environment keep the engine's lifetime `'a`.
#[cold]
#[inline(never)]
fn mask_slow(t: &Terms, e: Expr) -> u64 {
    t.scope.mask_at(e)
}

#[derive(Clone, Copy)]
struct View<'v, 'a: 'v> {
    t: &'v Terms,
    s: &'v Store,
    packed: &'a [PackedNode],
    extra: &'a [[u32; 2]],
    decl_meta: &'a [DeclMeta],
    env: &'a Environment,
    known: &'v Known,
}

impl<'v, 'a> View<'v, 'a> {
    #[inline(always)]
    fn val(self, v: V) -> Val {
        self.s.vals[v.0 as usize].val
    }

    fn levels(self, l: List) -> &'v [Level] {
        &self.s.lists[l.0 as usize]
    }

    #[inline(always)]
    fn decl(self, n: Name) -> Option<&'a Decl> {
        self.env.get_opt(n)
    }

    /// The quotient type former quotient primitive `n`'s signature is over: the head constant of its type under
    /// `binders` binders (`Quot.mk`'s result, under three), or, with `domain`, of the next binder's domain (an
    /// eliminator's major premise).
    fn quot_family(self, n: Name, binders: usize, domain: bool) -> Option<Name> {
        let mut e = self.decl(n)?.ty;
        for _ in 0..binders {
            let p = self.packed(e);
            if p.kind() != PackedKind::Pi {
                return None;
            }
            e = p.binary().1;
        }
        if domain {
            let p = self.packed(e);
            if p.kind() != PackedKind::Pi {
                return None;
            }
            e = p.binary().0;
        }
        loop {
            let p = self.packed(e);
            if p.kind() != PackedKind::App {
                return (p.kind() == PackedKind::Const).then_some(p.unary());
            }
            e = p.binary().0;
        }
    }

    fn name(self, n: Name) -> &'a str {
        &self.env.names()[n as usize]
    }

    fn nat_value(self, v: V) -> Option<&'v BigUint> {
        match self.val(v) {
            Val::Nat(i) => Some(&self.s.nats[i as usize]),
            _ => None,
        }
    }

    #[inline(always)]
    fn class(self, n: Name) -> Class {
        if !self.decl_meta.is_empty() {
            return match self.decl_meta.get(n as usize).map_or(0, |m| m.class) {
                1 => Class::Definition,
                2 => Class::Recursor,
                3 => Class::Constructor,
                4 => Class::Inductive,
                5 => Class::QuotLift,
                6 => Class::QuotInd,
                7 => Class::QuotMk,
                _ => Class::Opaque,
            };
        }
        match self.env.decls().get(&n).map(|d| &d.kind) {
            Some(Kind::Definition { .. }) => Class::Definition,
            Some(Kind::Recursor { .. }) => Class::Recursor,
            Some(Kind::Constructor { .. }) => Class::Constructor,
            Some(Kind::Inductive { .. }) => Class::Inductive,
            Some(Kind::Quot(kind)) => match kind.as_str() {
                "lift" => Class::QuotLift,
                "ind" => Class::QuotInd,
                "ctor" => Class::QuotMk,
                _ => Class::Opaque,
            },
            _ => Class::Opaque,
        }
    }

    fn spine(self, v: V) -> (Head, u32) {
        match self.val(v) {
            Val::Neutral(h, sp) => (h, sp),
            _ => unreachable!("spine of a non-neutral value"),
        }
    }

    #[inline(always)]
    fn spine_len(self, sp: u32) -> u32 {
        self.s.spines[sp as usize].len
    }

    fn identity_levels(self, params: &[Name], levels: List) -> bool {
        let levels = self.levels(levels);
        if params.len() != levels.len() {
            return false;
        }
        for (&p, &l) in params.iter().zip(levels) {
            if !matches!(self.s.u.levels[l as usize], Univ::Param(q) if q == p) {
                return false;
            }
        }
        true
    }

    #[inline(always)]
    fn args(self, sp: u32) -> &'v [V] {
        let s = self.s.spines[sp as usize];
        &self.s.spine_args[s.start as usize..s.end()]
    }

    #[inline(always)]
    fn lookup(self, env: EnvId, mut i: u32) -> std::result::Result<V, LookupErr> {
        let envs = &self.s.envs;
        let mut node = envs[env.0 as usize];
        if i >= node.len {
            return Err(LookupErr::LooseBound);
        }
        if i == 0 && node.is_cons() {
            return Ok(node.value);
        }
        if i >= 4 && node.is_cons() {
            let base = envs[node.base_env().0 as usize];
            let run = node.len - base.len;
            if i >= run {
                i -= run;
                node = base;
            }
        }
        loop {
            if node.is_frame() {
                if node.is_dense() {
                    let start = node.frame_start();
                    return Ok(self.s.frame_values[(start + i) as usize]);
                }
                if i >= 64 {
                    let width = node.len - envs[node.parent.0 as usize].len;
                    if i < width {
                        return Err(LookupErr::OutsidePruned);
                    }
                    i -= width;
                    node = envs[node.parent.0 as usize];
                    continue;
                }
                let bit = 1u64 << i;
                if node.presence & bit == 0 {
                    return Err(LookupErr::OutsidePruned);
                }
                if node.presence == bit {
                    return Ok(node.value);
                }
                let below = node.presence & (bit - 1);
                return Ok(self.s.frame_values[(node.frame_start() + below.count_ones()) as usize]);
            }
            if i == 0 {
                return Ok(node.value);
            }
            i -= 1;
            node = envs[node.parent.0 as usize];
        }
    }

    /// Whether environments `e1` and `e2` (already known to share `subst`)
    /// assign identical values to all variables in `bits`, preserving `lookup`
    /// errors on out-of-bounds or pruned indices.
    #[inline]
    fn env_agree(self, mut e1: EnvId, mut e2: EnvId, mut bits: u64) -> std::result::Result<bool, LookupErr> {
        if e1 == e2 {
            return Ok(true);
        }
        let envs = &self.s.envs;
        let n1 = envs[e1.0 as usize];
        let n2 = envs[e2.0 as usize];
        let needed = 64 - bits.leading_zeros();
        if needed <= n1.len && needed <= n2.len && n1.is_cons() && n2.is_cons() {
            let mut c1 = n1;
            let mut c2 = n2;
            while bits != 0 {
                if bits & 1 != 0 && c1.value != c2.value {
                    return Ok(false);
                }
                bits >>= 1;
                if bits == 0 {
                    return Ok(true);
                }
                e1 = c1.parent;
                e2 = c2.parent;
                if e1 == e2 {
                    return Ok(true);
                }
                c1 = envs[e1.0 as usize];
                c2 = envs[e2.0 as usize];
                if c1.is_frame() || c2.is_frame() {
                    break;
                }
            }
            if bits == 0 {
                return Ok(true);
            }
        }
        while bits != 0 {
            let i = bits.trailing_zeros();
            if self.lookup(e1, i)? != self.lookup(e2, i)? {
                return Ok(false);
            }
            bits &= bits - 1;
        }
        Ok(true)
    }

    #[inline(always)]
    fn packed(self, e: Expr) -> PackedNode {
        match self.packed.get(e as usize) {
            Some(&p) => p,
            None => self.t.scope.packed_ref(e),
        }
    }

    #[inline(always)]
    fn extra(self, idx: u32) -> [u32; 2] {
        match self.extra.get(idx as usize) {
            Some(&pair) => pair,
            None => self.t.scope.extra_pair(idx),
        }
    }

    /// The loose bound variables of `e`, as a bit set (or `ALL_VARIABLES`).
    #[inline(always)]
    fn mask(self, e: Expr) -> u64 {
        let p = self.packed(e);
        if let Some(m) = p.inline_mask() {
            u64::from(m)
        } else if p.is_all_short() {
            ALL_VARIABLES
        } else {
            mask_slow(self.t, e)
        }
    }

    #[inline(always)]
    fn view_node(self, e: Expr) -> NodeView {
        self.packed(e).decode_view(|idx| self.extra(idx))
    }

    /// The universe arguments of constant `e`.
    #[inline]
    fn universe_args(self, e: Expr) -> SmallVec<[Level; 4]> {
        self.t.const_universe_args_from_packed(self.packed(e))
    }

    fn str_literal(self, e: Expr) -> &'v str {
        self.t.str_literal_at(self.packed(e).unary())
    }

    /// The head of an application and its arguments, last to first: in
    /// `buf` when there are at most `SPINE`, otherwise in `spill`.
    /// Starts with `buf[..n]` already populated and continues peeling from `e`.
    #[inline(always)]
    fn peel_apps_from<'b>(
        self,
        mut e: Expr,
        mut n: usize,
        buf: &'b mut [Expr; SPINE],
        spill: &'b mut Vec<Expr>,
    ) -> (Expr, PackedNode, &'b [Expr]) {
        loop {
            let p = self.packed(e);
            if p.kind() != PackedKind::App {
                return (e, p, &buf[..n]);
            }
            let (f, a) = p.binary();
            if n == SPINE {
                spill.extend_from_slice(buf);
                loop {
                    let p = self.packed(e);
                    if p.kind() != PackedKind::App {
                        return (e, p, spill);
                    }
                    let (f, a) = p.binary();
                    spill.push(a);
                    e = f;
                }
            }
            buf[n] = a;
            n += 1;
            e = f;
        }
    }

    #[inline(always)]
    fn root_of(self, env: EnvId) -> EnvId {
        match self.s.envs[env.0 as usize].subst {
            NONE => ROOT,
            s => self.s.substs[s as usize].root,
        }
    }

    fn is_pi(self, v: V) -> bool {
        matches!(self.val(v), Val::Pi(..) | Val::LamType(..))
    }

    /// A hidden definition is neutral except for a possible primitive arithmetic step.
    /// The caller checks the operands before allowing that step.
    fn reducible(self, context: &crate::synthetic::Context, mut v: V) -> bool {
        loop {
            match self.val(v) {
                Val::Neutral(head, sp) => match head {
                    Head::Const(n, _, Class::Definition) => {
                        return !context.is_opaque_def(n)
                            || (self.spine_len(sp) == 2 && context.is_hidden_native(n));
                    }
                    Head::Const(_, _, Class::Recursor | Class::QuotLift | Class::QuotInd) => {
                        return true;
                    }
                    Head::Const(_, _, Class::Constructor | Class::Inductive | Class::Opaque | Class::QuotMk) => {
                        return false;
                    }
                    Head::Local(id) => {
                        return self.s.locals[id as usize].value.is_some();
                    }
                    Head::Let(..) => return true,
                    Head::Proj(_, _, s) => v = s,
                    Head::Var(..) | Head::Stuck(_) => return false,
                },
                Val::Lam(..) | Val::Pi(..) | Val::LamType(..) | Val::Sort(_) | Val::Nat(_) | Val::Str(_) | Val::Unused => {
                    return false;
                }
            }
        }
    }

    fn is_constructor(self, v: V) -> bool {
        matches!(
            self.val(v),
            Val::Neutral(Head::Const(_, _, Class::Constructor), _)
        )
    }

    fn is_definition(self, context: &crate::synthetic::Context, v: V) -> bool {
        matches!(self.val(v), Val::Neutral(Head::Const(n, _, Class::Definition), sp)
            if !context.is_opaque_def(n) || (self.spine_len(sp) == 2 && context.is_hidden_native(n)))
    }

    /// Whether `v` is an application of a recursor or a quotient eliminator.
    fn is_eliminator(self, v: V) -> bool {
        matches!(
            self.val(v),
            Val::Neutral(
                Head::Const(_, _, Class::Recursor | Class::QuotLift | Class::QuotInd),
                _
            )
        )
    }

    /// Whether `v` is a let-bound local, a checked `let` value, or a projection
    /// out of a reducible term, which reduce before any comparison of heads.
    fn reduces_first(self, context: &crate::synthetic::Context, v: V) -> bool {
        match self.val(v) {
            Val::Neutral(head, _) => match head {
                Head::Local(_) => self.reducible(context, v),
                Head::Let(..) => true,
                Head::Proj(_, _, s) => self.reducible(context, s),
                Head::Var(..) | Head::Stuck(_) | Head::Const(..) => false,
            },
            Val::Lam(..) | Val::Pi(..) | Val::LamType(..) | Val::Sort(_) | Val::Nat(_) | Val::Str(_) | Val::Unused => {
                false
            }
        }
    }

    /// Whether `v` is a sort or a function type.
    fn is_type(self, v: V) -> bool {
        matches!(self.val(v), Val::Sort(_) | Val::Pi(..) | Val::LamType(..))
    }

    /// Whether `v` is a sort, a function type or a literal, none of which
    /// is a proof.
    fn is_type_or_literal(self, v: V) -> bool {
        matches!(
            self.val(v),
            Val::Sort(_) | Val::Pi(..) | Val::LamType(..) | Val::Nat(_) | Val::Str(_)
        )
    }

    /// Pushes the arguments of spine `sp`.
    fn push_spine_args(self, sp: u32, todo: &mut Vec<(V, bool)>) {
        for &a in self.args(sp) {
            todo.push((a, false));
        }
    }

    /// Pushes the values `env` holds.
    fn push_env_values(self, mut e: EnvId, todo: &mut Vec<(V, bool)>) {
        while self.s.envs[e.0 as usize].len > 0 {
            let node = self.s.envs[e.0 as usize];
            if node.is_frame() {
                if node.is_dense() {
                    let start = node.frame_start() as usize;
                    let len = node.len as usize;
                    for &value in &self.s.frame_values[start..start + len] {
                        todo.push((value, false));
                    }
                    break;
                }
                if node.presence.is_power_of_two() {
                    todo.push((node.value, false));
                } else {
                    self.push_closed_frame(node.frame_start(), node.presence, todo);
                }
            } else {
                todo.push((node.value, false));
            }
            e = node.parent;
        }
    }

    /// Pushes the captured values of one compact environment frame.
    fn push_closed_frame(self, start: u32, mask: u64, todo: &mut Vec<(V, bool)>) {
        let start = start as usize;
        let len = mask.count_ones() as usize;
        for value in &self.s.frame_values[start..start + len] {
            todo.push((*value, false));
        }
    }

    #[inline(always)]
    fn nonrec_structure(self, n: Name) -> bool {
        if !self.decl_meta.is_empty() {
            return self.decl_meta.get(n as usize).is_some_and(|m| m.flags & 2 != 0);
        }
        matches!(&self.env.decls().get(&n).map(|d| &d.kind),
            Some(Kind::Inductive { indices: 0, ctors, recursive: false, .. }) if ctors.len() == 1)
    }

    #[inline(always)]
    fn delta_rank(self, context: &crate::synthetic::Context, v: V) -> (u8, u32) {
        let Val::Neutral(Head::Const(n, _, Class::Definition), _) = self.val(v) else {
            return (0, 0);
        };
        if context.is_opaque_def(n) {
            return (0, 0);
        }
        if !self.decl_meta.is_empty() {
            let m = self.decl_meta[n as usize];
            return ((m.flags >> 2) & 3, m.height);
        }
        match self.env.decls().get(&n).map(|d| &d.kind) {
            Some(Kind::Definition { hints, .. }) => match hints {
                Hints::Abbrev => (2, 0),
                Hints::Opaque => (0, 0),
                Hints::Regular(h) => (1, *h),
            },
            _ => (0, 0),
        }
    }

    /// Whether `a` is `eagerReduce _ x`.
    #[inline(always)]
    fn is_eager_argument(self, a: Expr) -> bool {
        let p = self.packed(a);
        if p.kind() != PackedKind::App {
            return false;
        }
        let pf = self.packed(p.binary().0);
        if pf.kind() != PackedKind::App {
            return false;
        }
        let ph = self.packed(pf.binary().0);
        ph.kind() == PackedKind::Const && Some(ph.unary()) == self.known.eager_reduce
    }

    /// Whether `v` is a nonzero literal or `Nat.succ` applied to one argument.
    fn has_nat_predecessor(self, v: V) -> bool {
        match self.val(v) {
            Val::Nat(i) => !self.s.nats[i as usize].is_zero(),
            Val::Neutral(Head::Const(c, _, Class::Constructor), sp) => {
                Some(c) == self.known.nat_succ && self.spine_len(sp) == 1
            }
            _ => false,
        }
    }

    fn nat_zero(self, v: V) -> bool {
        match self.val(v) {
            Val::Nat(i) => self.s.nats[i as usize].is_zero(),
            Val::Neutral(Head::Const(c, _, Class::Constructor), 0) => {
                Some(c) == self.known.nat_zero
            }
            _ => false,
        }
    }
}

impl<'a> Engine<'a> {
    /// An engine owning the term storage `t` and the store `s`, checking
    /// under universe parameters `params`, with no locals, resolving spellings
    /// in `context` (in `env` without one). `packed` is the frozen
    /// prefix of `t`, read directly.
    pub(crate) fn new(
        config: crate::limits::Config,
        t: Terms,
        frozen: Option<&'a Frozen>,
        env: &'a Environment,
        context: &'a crate::synthetic::Context,
        mut s: Store,
        params: Vec<Name>,
        unsafe_: bool,
        partial: bool,
    ) -> Self {
        let scope = if s.last_scope.3 != 0
            && s.last_scope.1 == unsafe_
            && s.last_scope.2 == partial
            && s.last_scope.0 == params
        {
            s.last_scope.3
        } else {
            let next = id(s.scopes.len()) + 1;
            let scope = *s
                .scopes
                .entry((params.clone(), unsafe_, partial))
                .or_insert(next);
            s.last_scope.0.clear();
            s.last_scope.0.extend_from_slice(&params);
            s.last_scope.1 = unsafe_;
            s.last_scope.2 = partial;
            s.last_scope.3 = scope;
            scope
        };
        let known = Known::new(env, context);
        // A native verdict holds only for the resolution of the engine-known names it was checked with.
        s.keep_verdicts_for(known);
        Self {
            #[cfg(debug_assertions)]
            frozen_len: frozen.map_or(usize::MAX, |f| f.packed().len()),
            packed: frozen.map_or(&[], |f| f.packed().contiguous()),
            extra: frozen.map_or(&[], |f| f.extra().contiguous()),
            decl_meta: env
                .checking_cache()
                .and_then(|c| c.decl_meta.as_deref())
                .unwrap_or(&[]),
            t,
            env,
            context,
            admission: reduction::Admission::new(s.vals.len()),
            region_at: usize::MAX,
            s,
            params,
            locals: Vec::new(),
            local_binders: Vec::new(),
            local_infer: Table::default(),
            local_eval: Table::default(),
            local_values: Vec::new(),
            scope,
            unsafe_,
            known,
            config,
            string_expansion_supported: None,
            eager: false,
            native: Native::Recorded,
            wanted: None,
            d: 0,
            depth: 0,
            depth_limit: DEPTH_LIMIT,
            budget: crate::limits::Budget::unlimited(),
            in_whnf: false,
            first_trial_env: NONE,
            trial_evals: Vec::new(),
            region: None,
            dropped_whnf_fps: FxHashMap::default(),
            region_subst_keys: FxHashMap::default(),
            closures: FxHashMap::default(),
            probe: None,
            aborted: false,
            failure: None,
        }
    }

    /// An engine owning the term storage `t` with a fresh store, checking closed terms without universe parameters
    /// and with binary Nat operations never computing natively, within `heartbeats` and nesting depth `depth`: the
    /// engine that checks the schemas authorizing native arithmetic (`native`).
    pub(crate) fn without_native(
        t: Terms,
        env: &'a Environment,
        context: &'a crate::synthetic::Context,
        heartbeats: u64,
        depth: u32,
    ) -> Self {
        let mut en = Self::new(crate::limits::Config::DEFAULT, t, None, env, context, Store::default(), Vec::new(), false, false);
        en.native = Native::Off;
        en.start_attempt(crate::limits::Budget::fixed(heartbeats));
        en.depth_limit = depth;
        en
    }

    /// Reclaiming a memo can change the number of reductions in a check.
    /// Keep every memo for a finite budget, including across native retries.
    pub(crate) fn start_attempt(&mut self, budget: crate::limits::Budget) {
        self.budget = budget;
        self.region_at = if self.budget.is_limited() {
            usize::MAX
        } else {
            self.s.vals.len().saturating_add(region::REGION_TRIGGER)
        };
    }

    /// Make a missing native verdict stop the check ([`Native::OnDemand`]).
    pub(crate) fn native_on_demand(&mut self) {
        self.native = Native::OnDemand;
    }

    /// The operation whose missing verdict stopped the check, which its owner authorizes (`native::authorized`)
    /// before checking again.
    pub(crate) fn wanted(&self) -> Option<Name> {
        self.wanted
    }

    pub(crate) fn limit_recursion(&mut self, max_rec_depth: u32) {
        self.depth_limit = crate::limits::recursion_limit(max_rec_depth, DEPTH_LIMIT);
    }

    pub(crate) fn locals(&self) -> &[(Expr, Option<Expr>)] {
        &self.locals
    }

    pub(crate) fn initialize_locals(&mut self, locals: Vec<(Expr, Option<Expr>)>) {
        assert!(self.locals.is_empty());
        self.locals = locals;
    }

    pub(crate) fn push_local(&mut self, ty: Expr, value: Option<Expr>) -> u32 {
        let index =
            u32::try_from(self.locals.len()).expect("local context exhausted its index type");
        self.locals.push((ty, value));
        index
    }

    /// The term storage and the store, handed back to their owner.
    pub(crate) fn into_parts(self) -> (Terms, Store) {
        (self.t, self.s)
    }

    // ------------------------------------------------------------ plumbing

    #[inline(always)]
    fn view(&self) -> View<'_, 'a> {
        View {
            t: &self.t,
            s: &self.s,
            packed: self.packed,
            extra: self.extra,
            decl_meta: self.decl_meta,
            env: self.env,
            known: &self.known,
        }
    }

    #[cold]
    #[inline(never)]
    fn fail(&mut self, failure: impl Into<Failure>) -> Fail {
        self.failure = Some(failure.into());
        Fail
    }

    #[cold]
    #[inline(never)]
    fn fail_str(&mut self, message: &'static str) -> Fail {
        self.failure = Some(message.into());
        Fail
    }

    #[cold]
    #[inline(never)]
    fn fail_depth_limit(&mut self) -> Fail {
        self.failure = Some(
            Error::Unsupported(crate::error::Diagnostic::resource(
                KernelException::DeepRecursion,
                "recursion depth limit exceeded",
            ))
            .into(),
        );
        Fail
    }

    #[cold]
    #[inline(never)]
    fn fail_lookup(&mut self, err: LookupErr) -> Fail {
        self.failure = Some(err.into_failure());
        Fail
    }

    #[cold]
    #[inline(never)]
    pub(super) fn take_failure(&mut self) -> Failure {
        self.failure
            .take()
            .expect("nbe Err(Fail) without recorded failure")
    }

    #[cold]
    #[inline(never)]
    fn take_error_if_msg(&mut self, expected: &str) -> Option<Error> {
        if let Some(Failure::Error(error)) = self.failure.as_ref()
            && matches!(error.exception(), KernelException::Other(msg) if msg == expected)
        {
            if let Some(Failure::Error(error)) = self.failure.take() {
                return Some(error);
            }
        }
        None
    }

    #[inline(always)]
    fn lookup(&mut self, env: EnvId, i: u32) -> Result<V> {
        match self.view().lookup(env, i) {
            Ok(v) => Ok(v),
            Err(err) => Err(self.fail_lookup(err)),
        }
    }

    #[inline(always)]
    fn decl(&mut self, n: Name) -> Result<&'a Decl> {
        match self.env.get_opt(n) {
            Some(d) => Ok(d),
            None => Err(self.unknown_decl(n)),
        }
    }

    #[cold]
    #[inline(never)]
    fn unknown_decl(&mut self, n: Name) -> Fail {
        let error = self.env.unknown_constant(n);
        self.fail(error)
    }

    #[inline(always)]
    fn known(&mut self, n: Option<Name>, what: &str) -> Result<Name> {
        let n = match n {
            Some(n) => n,
            None => match crate::synthetic::require(self.env, self.context, what) {
                Ok(n) => n,
                Err(error) => return Err(self.fail(error)),
            },
        };
        self.decl(n)?;
        Ok(n)
    }

    pub(crate) fn is_nat_succ(&self, n: Name) -> bool {
        Some(n) == self.known.nat_succ
    }

    #[cold]
    fn oversized_nat(&mut self) -> Fail {
        self.fail(Error::Unsupported(
            "the kernel refused a `Nat` numeral because its size exceeds the maximum; increase the LEAN_NAT_MAX_SIZE environment variable to allow it".into(),
        ))
    }

    fn native_count(&mut self, n: &BigUint, op: &str) -> Result<u32> {
        match n.to_u32() {
            Some(v) => Ok(v),
            None => Err(self.fail(Error::Unsupported(
                format!("the kernel refused to evaluate `{op}` because its second argument does not fit in a 32-bit unsigned integer").as_str().into(),
            ))),
        }
    }

    fn guarded<T>(&mut self, f: impl FnOnce(&mut Self) -> Result<T>) -> Result<T> {
        self.depth += 1;
        if self.depth > self.depth_limit {
            self.depth -= 1;
            return Err(self.fail_depth_limit());
        }
        let r = f(self);
        self.depth -= 1;
        r
    }

    /// Run `f` under a binder of type `dom`, with a fresh variable for it.
    fn under<T>(&mut self, dom: V, f: impl FnOnce(&mut Self, V) -> Result<T>) -> Result<T> {
        let x = self.fresh(self.d, dom);
        self.d += 1;
        let r = f(self, x);
        self.d -= 1;
        if r.is_err() {
            self.binder_failure(dom);
        }
        r
    }

    fn push(&mut self, val: Val) -> V {
        let v = V(id(self.s.vals.len()));
        self.s.vals.push(Slot::new(val));
        v
    }

    fn list(&mut self, levels: &[Level]) -> List {
        let len = levels.len();
        if len == 0 {
            return List(0);
        }
        if len == 1 {
            let a = levels[0];
            let key = u64::from(a);
            if let Some(l) = self.s.list1.get(key) {
                return l;
            }
            let l = List(id(self.s.lists.len()));
            self.s.lists.push(levels.into());
            self.s.lists_bytes += std::mem::size_of::<Level>();
            self.s.list1.insert(key, l);
            return l;
        }
        if len == 2 {
            let key = pack(levels[0], levels[1]);
            // `u64::MAX` is the table's empty marker: that pair goes through `list_ids`.
            if key != u64::MAX {
                if let Some(l) = self.s.list2.get(key) {
                    return l;
                }
                let l = List(id(self.s.lists.len()));
                self.s.lists.push(levels.into());
                self.s.lists_bytes += 2 * std::mem::size_of::<Level>();
                self.s.list2.insert(key, l);
                return l;
            }
        }
        if let Some(&l) = self.s.list_ids.get(levels) {
            return l;
        }
        let l = List(id(self.s.lists.len()));
        self.s.lists.push(levels.into());
        self.s.list_ids.insert(levels.into(), l);
        self.s.lists_bytes += 2 * len * std::mem::size_of::<Level>();
        l
    }

    // ------------------------------------------------------------ values

    fn sort(&mut self, l: Level) -> V {
        let key = u64::from(l);
        if let Some(v) = self.lookup_sort(key) {
            return v;
        }
        let v = self.push(Val::Sort(l));
        self.insert_sort(key, v);
        v
    }

    fn nat(&mut self, n: BigUint) -> V {
        if self.in_region() {
            let n = Arc::new(n);
            if let Some(v) = self.lookup_nat_id(&n) {
                return v;
            }
            let i = id(self.s.nats.len());
            self.s.nats_bytes = self.s.nats_bytes.saturating_add(nat_limb_bytes(&n));
            self.s.nats.push(Arc::clone(&n));
            let v = self.push(Val::Nat(i));
            self.insert_nat_id(n, v);
            return v;
        }
        if let Some(&v) = self.s.nat_ids.get(&n) {
            return v;
        }
        let i = id(self.s.nats.len());
        let n = Arc::new(n);
        self.s.nats_bytes = self.s.nats_bytes.saturating_add(nat_limb_bytes(&n));
        self.s.nats.push(Arc::clone(&n));
        let v = self.push(Val::Nat(i));
        self.s.nat_ids.insert(n, v);
        v
    }

    fn fresh(&mut self, level: u32, ty: V) -> V {
        assert!(level < u32::MAX, "binder depth overflow");
        let key = pack(level, ty.0);
        if self.in_region() {
            if let Some(v) = self.lookup_var(key) {
                return v;
            }
            let v = self.push(Val::Neutral(Head::Var(level, ty), 0));
            self.insert_var(key, v);
            return v;
        }
        match self.s.vars.probe(key) {
            Probe::Found(v) => v,
            Probe::Vacant(slot) => {
                let v = self.push(Val::Neutral(Head::Var(level, ty), 0));
                self.s.vars.insert_at(slot, key, v);
                v
            }
        }
    }

    /// A constant as a value: a neutral with an empty spine. A constant not
    /// (yet) declared is an opaque atom; inferring its type fails.
    fn constant(&mut self, n: Name, levels: List) -> V {
        let key = pack(n, levels.0);
        if let Some(v) = self.lookup_head(key) {
            return v;
        }
        let declared = self.env.contains_decl(n);
        let v = self.push(Val::Neutral(
            Head::Const(n, levels, self.view().class(n)),
            0,
        ));
        if declared {
            self.insert_head(key, v);
        }
        v
    }

    fn named(&mut self, n: Name, levels: &[Level]) -> V {
        let l = self.list(levels);
        self.constant(n, l)
    }

    // Each interning operation chooses its index once. Passing a literal
    // bool to an inlined body keeps the scratch probe out of the hot path.
    // Nothing between reservation and insertion can open or close a frame.
    fn neutral_apply_head(&mut self, head: Head, args: &[V]) -> V {
        if self.region.is_some() {
            return self.neutral_apply_head_scratch(head, args);
        }
        self.neutral_apply_head_inner(false, head, args)
    }

    #[cold]
    #[inline(never)]
    fn neutral_apply_head_scratch(&mut self, head: Head, args: &[V]) -> V {
        self.neutral_apply_head_inner(true, head, args)
    }

    #[inline(always)]
    fn neutral_apply_head_inner(&mut self, scratch: bool, head: Head, args: &[V]) -> V {
        let total = args.len();
        let hash = neu_hash_args(head, args);
        let vals = &self.s.vals;
        let spines = &self.s.spines;
        let spine_args = &self.s.spine_args;
        let matches = |id: V| {
            let Val::Neutral(h, sp) = vals[id.0 as usize].val else {
                return false;
            };
            if h != head {
                return false;
            }
            if total == 0 {
                return sp == 0;
            }
            let s = spines[sp as usize];
            s.len as usize == total && &spine_args[s.start as usize..s.end()] == args
        };
        let hash_of = |id: V| neu_hash_of(vals, spines, spine_args, id);
        let probe = if scratch {
            let active = self.region.as_mut().expect("active region");
            if args.last().is_none_or(|v| (v.0 as usize) < active.vals_mark) {
                if let Some(hit) = self.s.neus.get(hash, matches) {
                    return hit;
                }
            }
            active.scratch.neus.probe(hash, matches, hash_of)
        } else {
            self.s.neus.probe(hash, matches, hash_of)
        };
        let slot = match probe {
            Probe::Found(v) => return v,
            Probe::Vacant(slot) => slot,
        };
        let sp = if total == 0 {
            0
        } else {
            let start = id(self.s.spine_args.len());
            let len = id(total);
            assert!(start.checked_add(len).is_some(), "spine argument store exhausted");
            self.s.spine_args.extend_from_slice(args);
            let sp = id(self.s.spines.len());
            self.s.spines.push(Spine { start, len });
            sp
        };
        let v = self.push(Val::Neutral(head, sp));
        if scratch {
            let active = self.region.as_mut().expect("active region");
            active.scratch.neus.insert_at(slot, hash, v);
        } else {
            self.s.neus.insert_at(slot, hash, v);
        }
        v
    }

    fn neutral_apply_slice(&mut self, head: Head, prefix_sp: u32, extra: &[V]) -> V {
        if self.region.is_some() {
            return self.neutral_apply_slice_scratch(head, prefix_sp, extra);
        }
        self.neutral_apply_slice_inner(false, head, prefix_sp, extra)
    }

    #[cold]
    #[inline(never)]
    fn neutral_apply_slice_scratch(&mut self, head: Head, prefix_sp: u32, extra: &[V]) -> V {
        self.neutral_apply_slice_inner(true, head, prefix_sp, extra)
    }

    #[inline(always)]
    fn neutral_apply_slice_inner(&mut self, scratch: bool, head: Head, prefix_sp: u32, extra: &[V]) -> V {
        if prefix_sp == 0 {
            return self.neutral_apply_head(head, extra);
        }
        let ps = self.s.spines[prefix_sp as usize];
        let pstart = ps.start as usize;
        let plen = ps.len as usize;
        let total = plen.checked_add(extra.len()).expect("spine length overflow");
        let hash = neu_hash_parts(head, &self.s.spine_args[pstart..pstart + plen], extra);
        let vals = &self.s.vals;
        let spines = &self.s.spines;
        let spine_args = &self.s.spine_args;
        let matches = |id: V| {
            let Val::Neutral(h, sp) = vals[id.0 as usize].val else {
                return false;
            };
            if h != head {
                return false;
            }
            let s = spines[sp as usize];
            if s.len as usize != total {
                return false;
            }
            let stored = &spine_args[s.start as usize..s.end()];
            let prefix = &spine_args[pstart..pstart + plen];
            stored[..plen] == *prefix && stored[plen..] == *extra
        };
        let hash_of = |id: V| neu_hash_of(vals, spines, spine_args, id);
        let probe = if scratch {
            let active = self.region.as_mut().expect("active region");
            if extra.last().is_none_or(|v| (v.0 as usize) < active.vals_mark) {
                if let Some(hit) = self.s.neus.get(hash, matches) {
                    return hit;
                }
            }
            active.scratch.neus.probe(hash, matches, hash_of)
        } else {
            self.s.neus.probe(hash, matches, hash_of)
        };
        let slot = match probe {
            Probe::Found(v) => return v,
            Probe::Vacant(slot) => slot,
        };
        let sp = if total == 0 {
            0
        } else {
            let start = id(self.s.spine_args.len());
            let len = id(total);
            assert!(start.checked_add(len).is_some(), "spine argument store exhausted");
            if plen > 0 {
                self.s.spine_args.extend_from_within(pstart..pstart + plen);
            }
            self.s.spine_args.extend_from_slice(extra);
            let sp = id(self.s.spines.len());
            self.s.spines.push(Spine { start, len });
            sp
        };
        let v = self.push(Val::Neutral(head, sp));
        if scratch {
            let active = self.region.as_mut().expect("active region");
            active.scratch.neus.insert_at(slot, hash, v);
        } else {
            self.s.neus.insert_at(slot, hash, v);
        }
        v
    }

    #[inline(always)]
    fn neutral_apply(&mut self, f: V, a: V) -> V {
        let (head, sp) = self.view().spine(f);
        self.neutral_apply_slice(head, sp, &[a])
    }

    #[inline(always)]
    fn neutral_proj(&mut self, s: V, n: Name, i: u32) -> V {
        self.neutral_apply_head(Head::Proj(n, i, s), &[])
    }

    /// The value at the head of a spine.
    #[allow(dead_code)]
    fn head_value(&mut self, h: Head) -> V {
        match h {
            Head::Var(level, ty) => self.fresh(level, ty),
            Head::Local(id) => self.s.locals[id as usize].head,
            Head::Let(v, ty) => self.neutral_apply_head(Head::Let(v, ty), &[]),
            Head::Proj(n, i, s) => self.neutral_proj(s, n, i),
            Head::Stuck(f) => f,
            Head::Const(n, l, _) => self.constant(n, l),
        }
    }

    // ------------------------------------------------------------ environments

    fn extend(&mut self, parent: EnvId, value: V) -> EnvId {
        if self.region.is_some() {
            return self.extend_scratch(parent, value);
        }
        self.extend_inner(false, parent, value)
    }

    #[cold]
    #[inline(never)]
    fn extend_scratch(&mut self, parent: EnvId, value: V) -> EnvId {
        self.extend_inner(true, parent, value)
    }

    #[inline(always)]
    fn extend_inner(&mut self, scratch: bool, parent: EnvId, value: V) -> EnvId {
        let hash = binding_hash(parent, value);
        let envs = &self.s.envs;
        let matches = |id: EnvId| {
            let n = &envs[id.0 as usize];
            n.parent == parent && n.value == value
        };
        let hash_of = |id: EnvId| {
            let n = &envs[id.0 as usize];
            binding_hash(n.parent, n.value)
        };
        let probe = if scratch {
            let active = self.region.as_mut().expect("active region");
            if (value.0 as usize) < active.vals_mark && (parent.0 as usize) < active.envs_mark {
                if let Some(hit) = self.s.extended.get(hash, matches) {
                    return hit;
                }
            }
            active.scratch.extended.probe(hash, matches, hash_of)
        } else {
            self.s.extended.probe(hash, matches, hash_of)
        };
        let slot = match probe {
            Probe::Found(e) => return e,
            Probe::Vacant(slot) => slot,
        };
        let p = self.s.envs[parent.0 as usize];
        let len = p.len.checked_add(1).expect("environment length overflow");
        let base_id = if p.is_frame() || p.len == 0 {
            parent
        } else {
            p.base_env()
        };
        let base_node = self.s.envs[base_id.0 as usize];
        let run = p.len - base_node.len;
        let e = env_id(self.s.envs.len());
        if run >= 63
            && (base_node.len == 0 || base_node.is_dense())
            && self
                .s
                .frame_values
                .len()
                .saturating_add(p.len as usize + 1)
                < ENV_LINK_LIMIT as usize
        {
            // Collapse a 64-deep cons run into a flat dense frame so deep lookups stay O(1).
            let start = frame_id(self.s.frame_values.len());
            self.s.frame_values.reserve(p.len as usize + 1);
            self.s.frame_values.push(value);
            let mut cur = parent;
            for _ in 0..run {
                let n = self.s.envs[cur.0 as usize];
                self.s.frame_values.push(n.value);
                cur = n.parent;
            }
            if base_node.len > 0 {
                let bstart = base_node.frame_start() as usize;
                let blen = base_node.len as usize;
                self.s.frame_values.extend_from_within(bstart..bstart + blen);
            }
            self.s.envs.push(EnvNode {
                parent,
                value,
                len,
                subst: p.subst,
                link: start | ENV_DENSE,
                pruned: ROOT,
                presence: ALL_VARIABLES,
            });
        } else {
            self.s.envs.push(EnvNode {
                parent,
                value,
                len,
                subst: p.subst,
                link: base_id.0,
                pruned: ROOT,
                presence: (p.presence << 1) | 1,
            });
        }
        if scratch {
            let active = self.region.as_mut().expect("active region");
            active.scratch.extended.insert_at(slot, hash, e);
        } else {
            self.s.extended.insert_at(slot, hash, e);
        }
        e
    }

    /// Canonicalize an environment on an exact set of indices below 64.
    #[inline]
    fn masked_key(&mut self, env: EnvId, m: u64) -> Result<EnvId> {
        let node = self.s.envs[env.0 as usize];
        if m == node.presence && node.len <= 64 && !node.is_dense() {
            return Ok(env);
        }
        if node.pruned != ROOT {
            if self.s.envs[node.pruned.0 as usize].presence == m {
                return Ok(node.pruned);
            }
            if let Some(f) = self.s.pruned_cache.get(env, m, &self.s.envs) {
                return Ok(f);
            }
        }
        self.prune(env, m)
    }

    /// Cache exact loose-variable sets by postorder traversal of the term DAG.
    fn exact_vars(&mut self, e: Expr) {
        if self.s.exact_vars.contains_key(&e) {
            return;
        }
        let mut todo = vec![(e, false)];
        while let Some((e, ready)) = todo.pop() {
            if self.s.exact_vars.contains_key(&e) {
                continue;
            }
            let mut bits = self.view().mask(e);
            let mut vars = Vec::new();
            if bits != ALL_VARIABLES {
                while bits != 0 {
                    vars.push(bits.trailing_zeros());
                    bits &= bits - 1;
                }
            } else if !ready {
                todo.push((e, true));
                match self.view().view_node(e) {
                    NodeView::App(a, b) | NodeView::Lam(a, b) | NodeView::Pi(a, b) => {
                        todo.push((b, false));
                        todo.push((a, false));
                    }
                    NodeView::Let(a, v, b) => {
                        todo.push((b, false));
                        todo.push((v, false));
                        todo.push((a, false));
                    }
                    NodeView::Proj(_, _, a) => todo.push((a, false)),
                    _ => {}
                }
                continue;
            } else {
                match self.view().view_node(e) {
                    NodeView::Bound(i) => vars.push(i),
                    NodeView::App(a, b) => {
                        let a = self.s.exact_vars.get(&a).expect("cached variable set");
                        let b = self.s.exact_vars.get(&b).expect("cached variable set");
                        vars = a.clone();
                        union_vars(&mut vars, b, 0);
                    }
                    NodeView::Lam(a, b) | NodeView::Pi(a, b) => {
                        let a = self.s.exact_vars.get(&a).expect("cached variable set");
                        let b = self.s.exact_vars.get(&b).expect("cached variable set");
                        vars = a.clone();
                        union_vars(&mut vars, b, 1);
                    }
                    NodeView::Let(a, v, b) => {
                        let a = self.s.exact_vars.get(&a).expect("cached variable set");
                        let v = self.s.exact_vars.get(&v).expect("cached variable set");
                        let b = self.s.exact_vars.get(&b).expect("cached variable set");
                        vars = a.clone();
                        union_vars(&mut vars, v, 0);
                        union_vars(&mut vars, b, 1);
                    }
                    NodeView::Proj(_, _, a) => {
                        vars = self
                            .s
                            .exact_vars
                            .get(&a)
                            .expect("cached variable set")
                            .clone()
                    }
                    _ => {}
                }
            }
            self.s.sparse_bytes += vars.len() * std::mem::size_of::<u32>();
            self.s.exact_vars.insert(e, vars);
        }
    }

    /// Canonicalize environments by the exact support of a term's saturated mask.
    #[inline(never)]
    fn sparse_key(&mut self, env: EnvId, e: Expr) -> Result<EnvId> {
        let cache_key = pack(env.0, e);
        if let Some(key) = self.s.sparse_keys.get(cache_key) {
            return Ok(key);
        }
        self.exact_vars(e);
        let vars = self.s.exact_vars.get(&e).expect("cached variable set");
        if self.view().packed(e).short_bound() <= 64 {
            let mut mask = 0;
            let mut i = 0;
            while i < vars.len() {
                mask |= 1u64 << vars[i];
                i += 1;
            }
            let canonical = self.masked_key(env, mask)?;
            if !self.in_region() {
                self.s.sparse_keys.insert(cache_key, canonical);
            }
            return Ok(canonical);
        }
        if !vars.is_empty() && vars[vars.len() - 1] >= self.s.envs[env.0 as usize].len {
            return Err(self.fail_str("loose bound variable"));
        }
        if vars.len() == self.s.envs[env.0 as usize].len as usize {
            self.complete_env(env)?;
            if !self.in_region() {
                self.s.sparse_keys.insert(cache_key, env);
            }
            return Ok(env);
        }
        let mut values = Vec::with_capacity(vars.len());
        let mut lookup_err = None;
        {
            let envs = &self.s.envs;
            let frame_values = &self.s.frame_values;
            let (mut i, mut offset) = (0usize, 0u32);
            let mut node = envs[env.0 as usize];
            while i < vars.len() {
                let index = vars[i];
                while offset < index {
                    let width = if node.is_cons() {
                        1
                    } else if node.is_dense() {
                        node.len
                    } else {
                        node.len - envs[node.parent.0 as usize].len
                    };
                    if index - offset < width {
                        break;
                    }
                    node = envs[node.parent.0 as usize];
                    offset += width;
                }
                if node.is_cons() {
                    values.push((index, node.value));
                    i += 1;
                } else if node.is_dense() {
                    let start = node.frame_start();
                    while i < vars.len() {
                        let idx = vars[i];
                        let relative = idx - offset;
                        if relative >= node.len {
                            lookup_err = Some(LookupErr::LooseBound);
                            break;
                        }
                        values.push((idx, frame_values[(start + relative) as usize]));
                        i += 1;
                    }
                    break;
                } else {
                    let relative = index - offset;
                    if relative >= 64 {
                        lookup_err = Some(LookupErr::OutsidePruned);
                        break;
                    }
                    let bit = 1u64 << relative;
                    if node.presence & bit == 0 {
                        lookup_err = Some(LookupErr::OutsidePruned);
                        break;
                    }
                    let value = if node.presence == bit {
                        node.value
                    } else {
                        let below = node.presence & (bit - 1);
                        frame_values[(node.frame_start() + below.count_ones()) as usize]
                    };
                    values.push((index, value));
                    i += 1;
                }
            }
        }
        if let Some(err) = lookup_err {
            return Err(self.fail_lookup(err));
        }
        let subst = self.s.envs[env.0 as usize].subst;
        let key = (subst, values);
        let canonical = if self.in_region() {
            let mut found = self.s.sparse_envs.get(&key).copied();
            if found.is_none() {
                if let Some(f) = &self.region {
                    if let Some(&c) = f.scratch.sparse_envs.get(&key) {
                        found = Some(c);
                    }
                }
            }
            match found {
                Some(c) => c,
                None => {
                    let canonical = self.prune_sparse(env, &key.1);
                    if let Some(frame) = &mut self.region {
                        frame.scratch.sparse_envs.insert(key, canonical);
                    }
                    canonical
                }
            }
        } else {
            match self.s.sparse_envs.get(&key) {
                Some(&canonical) => canonical,
                None => {
                    self.s.sparse_bytes += key.1.len() * std::mem::size_of::<(u32, V)>();
                    let canonical = self.prune_sparse(env, &key.1);
                    self.s.sparse_envs.insert(key, canonical);
                    canonical
                }
            }
        };
        if !self.in_region() {
            self.s.sparse_keys.insert(cache_key, canonical);
        }
        Ok(canonical)
    }

    /// Retain exactly the sparse key's cells, in chained 64-index frames.
    /// Empty ranges occupy one frame regardless of their length.
    fn prune_sparse(&mut self, env: EnvId, values: &[(u32, V)]) -> EnvId {
        let len = values.last().expect("nonempty sparse support").0 + 1;
        let subst = self.s.envs[env.0 as usize].subst;
        let mut parent = self.view().root_of(env);
        let mut end = values.len();
        let mut base = len;
        while end > 0 {
            base = values[end - 1].0 & !63;
            let mut first = end - 1;
            while first > 0 && values[first - 1].0 >= base {
                first -= 1;
            }
            let (mask, start, inline_val) = if end - first == 1 {
                (1u64 << (values[first].0 - base), 0, values[first].1)
            } else {
                let start = frame_id(self.s.frame_values.len());
                let mut mask = 0u64;
                let mut i = first;
                while i < end {
                    mask |= 1u64 << (values[i].0 - base);
                    self.s.frame_values.push(values[i].1);
                    i += 1;
                }
                (mask, start, V(0))
            };
            parent = self.sparse_frame(parent, len - base, subst, mask, start, inline_val);
            end = first;
        }
        if base > 0 {
            parent = self.sparse_frame(parent, len, subst, 0, frame_id(self.s.frame_values.len()), V(0));
        }
        parent
    }

    /// A frame's parent starts after the difference in environment lengths.
    fn sparse_frame(
        &mut self,
        parent: EnvId,
        len: u32,
        subst: u32,
        mask: u64,
        start: u32,
        value: V,
    ) -> EnvId {
        let env = env_id(self.s.envs.len());
        self.s.envs.push(EnvNode {
            parent,
            value,
            len,
            subst,
            link: start | ENV_PRUNED,
            pruned: ROOT,
            presence: mask,
        });
        env
    }

    /// Validate and memoize that an environment has no missing variables.
    fn complete_env(&mut self, mut env: EnvId) -> Result<()> {
        let mut todo = Vec::new();
        while self.s.complete_envs.get(u64::from(env.0)).is_none() {
            let node = self.s.envs[env.0 as usize];
            todo.push(env);
            if node.len == 0 {
                break;
            }
            if node.is_frame() {
                if node.is_dense() {
                    break;
                }
                let width = node.len - self.s.envs[node.parent.0 as usize].len;
                if width > 64 {
                    return Err(self.fail_str("variable outside its pruned environment"));
                }
                let mask = if width == 64 {
                    u64::MAX
                } else {
                    (1u64 << width) - 1
                };
                if node.presence != mask {
                    return Err(self.fail_str("variable outside its pruned environment"));
                }
            }
            env = node.parent;
        }
        if !self.in_region() {
            while let Some(env) = todo.pop() {
                self.s.complete_envs.insert(u64::from(env.0), ());
            }
        }
        Ok(())
    }

    /// Intern a 1-variable pruned frame inline in `EnvNode::value` (no `frame_values` entry).
    fn intern_frame_one(&mut self, subst: u32, m: u64, v: V) -> EnvId {
        if self.region.is_some() {
            return self.intern_frame_one_scratch(subst, m, v);
        }
        self.intern_frame_one_inner(false, subst, m, v)
    }

    #[cold]
    #[inline(never)]
    fn intern_frame_one_scratch(&mut self, subst: u32, m: u64, v: V) -> EnvId {
        self.intern_frame_one_inner(true, subst, m, v)
    }

    #[inline(always)]
    fn intern_frame_one_inner(&mut self, scratch: bool, subst: u32, m: u64, v: V) -> EnvId {
        debug_assert!(m.is_power_of_two());
        let hash = frame_hash_one(subst, m, v);
        let envs = &self.s.envs;
        let values = &self.s.frame_values;
        let matches = |id: EnvId| {
            let f = &envs[id.0 as usize];
            f.subst == subst && f.presence == m && f.value == v
        };
        let hash_of = |id: EnvId| env_frame_hash(envs, values, id);
        let probe = if scratch {
            let active = self.region.as_mut().expect("active region");
            if (v.0 as usize) < active.vals_mark {
                if let Some(hit) = self.s.frame_ids.get(hash, matches) {
                    return hit;
                }
            }
            active.scratch.frame_ids.probe(hash, matches, hash_of)
        } else {
            self.s.frame_ids.probe(hash, matches, hash_of)
        };
        match probe {
            Probe::Found(f) => f,
            Probe::Vacant(slot) => {
                let f = env_id(self.s.envs.len());
                self.s.envs.push(EnvNode {
                    parent: ROOT,
                    value: v,
                    len: 64 - m.leading_zeros(),
                    subst,
                    link: ENV_PRUNED,
                    pruned: ROOT,
                    presence: m,
                });
                if scratch {
                    let active = self.region.as_mut().expect("active region");
                    active.scratch.frame_ids.insert_at(slot, hash, f);
                } else {
                    self.s.frame_ids.insert_at(slot, hash, f);
                }
                f
            }
        }
    }

    /// Intern a pruned frame holding `captured` values for `(subst, m)`.
    fn intern_frame(&mut self, subst: u32, m: u64, captured: &[V]) -> EnvId {
        if self.region.is_some() {
            return self.intern_frame_scratch(subst, m, captured);
        }
        self.intern_frame_inner(false, subst, m, captured)
    }

    #[cold]
    #[inline(never)]
    fn intern_frame_scratch(&mut self, subst: u32, m: u64, captured: &[V]) -> EnvId {
        self.intern_frame_inner(true, subst, m, captured)
    }

    #[inline(always)]
    fn intern_frame_inner(&mut self, scratch: bool, subst: u32, m: u64, captured: &[V]) -> EnvId {
        debug_assert_eq!(captured.len(), m.count_ones() as usize);
        if captured.len() == 1 {
            return self.intern_frame_one(subst, m, captured[0]);
        }
        let hash = frame_hash(subst, m, captured);
        let envs = &self.s.envs;
        let values = &self.s.frame_values;
        let matches = |id: EnvId| {
            let f = &envs[id.0 as usize];
            let old = f.frame_start() as usize;
            f.subst == subst
                && f.presence == m
                && values[old..old + captured.len()] == *captured
        };
        let hash_of = |id: EnvId| env_frame_hash(envs, values, id);
        let probe = if scratch {
            let active = self.region.as_mut().expect("active region");
            if captured.last().is_none_or(|v| (v.0 as usize) < active.vals_mark) {
                if let Some(hit) = self.s.frame_ids.get(hash, matches) {
                    return hit;
                }
            }
            active.scratch.frame_ids.probe(hash, matches, hash_of)
        } else {
            self.s.frame_ids.probe(hash, matches, hash_of)
        };
        match probe {
            Probe::Found(f) => f,
            Probe::Vacant(slot) => {
                let start = frame_id(self.s.frame_values.len());
                self.s.frame_values.extend_from_slice(captured);
                let f = env_id(self.s.envs.len());
                self.s.envs.push(EnvNode {
                    parent: ROOT,
                    value: V(0),
                    len: 64 - m.leading_zeros(),
                    subst,
                    link: start | ENV_PRUNED,
                    pruned: ROOT,
                    presence: m,
                });
                if scratch {
                    let active = self.region.as_mut().expect("active region");
                    active.scratch.frame_ids.insert_at(slot, hash, f);
                } else {
                    self.s.frame_ids.insert_at(slot, hash, f);
                }
                f
            }
        }
    }

    /// The environment of just the variables of `m` in `env`, shared by
    /// every environment that gives them the same values.
    #[inline(never)]
    fn prune(&mut self, env: EnvId, m: u64) -> Result<EnvId> {
        let node = self.s.envs[env.0 as usize];
        if 64 - m.leading_zeros() > node.len {
            return Err(self.fail_str("loose bound variable"));
        }
        let f = if m == 0 {
            self.intern_frame(node.subst, 0, &[])
        } else if m.is_power_of_two() {
            let v = self.lookup(env, m.trailing_zeros())?;
            self.intern_frame_one(node.subst, m, v)
        } else if m.count_ones() <= 8 {
            let mut stack = [UNUSED; 8];
            let n = match self.collect_values_slice(env, m, &mut stack) {
                Ok(n) => n,
                Err(err) => return Err(self.fail_lookup(err)),
            };
            self.intern_frame(node.subst, m, &stack[..n])
        } else {
            let mut stack = [UNUSED; 64];
            let n = match self.collect_values_slice(env, m, &mut stack) {
                Ok(n) => n,
                Err(err) => return Err(self.fail_lookup(err)),
            };
            self.intern_frame(node.subst, m, &stack[..n])
        };
        let old = self.s.envs[env.0 as usize].pruned;
        if !self.in_region() {
            if old != ROOT {
                let old_mask = self.s.envs[old.0 as usize].presence;
                self.s.pruned_cache.insert(env, old_mask, old);
            }
            self.s.envs[env.0 as usize].pruned = f;
        } else if env.0 >= self.active_envs_mark() {
            self.s.envs[env.0 as usize].pruned = f;
        }
        Ok(f)
    }

    /// Collect the values of the variables of `m` in `env` into `out`,
    /// in increasing order, skipping cons-runs directly to their base frame.
    fn collect_values_slice(
        &self,
        env: EnvId,
        m: u64,
        out: &mut [V],
    ) -> std::result::Result<usize, LookupErr> {
        let envs = &self.s.envs;
        let frame_values = &self.s.frame_values;
        let mut bits = m;
        let mut node = envs[env.0 as usize];
        let mut count = 0usize;
        while bits != 0 {
            if node.is_frame() {
                if node.is_dense() {
                    let start = node.frame_start() as usize;
                    while bits != 0 {
                        let idx = bits.trailing_zeros();
                        if idx >= node.len {
                            return Err(LookupErr::LooseBound);
                        }
                        out[count] = frame_values[start + idx as usize];
                        count += 1;
                        bits &= bits - 1;
                    }
                    break;
                }
                if bits & !node.presence != 0 {
                    return Err(LookupErr::OutsidePruned);
                }
                if node.presence.is_power_of_two() {
                    out[count] = node.value;
                    count += 1;
                } else if bits == node.presence {
                    let start = node.frame_start() as usize;
                    let n = node.presence.count_ones() as usize;
                    out[count..count + n].copy_from_slice(&frame_values[start..start + n]);
                    count += n;
                } else {
                    let start = node.frame_start() as usize;
                    let mask = node.presence;
                    while bits != 0 {
                        let below = mask & ((1u64 << bits.trailing_zeros()) - 1);
                        out[count] = frame_values[start + below.count_ones() as usize];
                        count += 1;
                        bits &= bits - 1;
                    }
                }
                break;
            }
            if bits & 1 != 0 {
                out[count] = node.value;
                count += 1;
                bits >>= 1;
                node = envs[node.parent.0 as usize];
                continue;
            }
            let base = node.base_env();
            let run = node.len - envs[base.0 as usize].len;
            let tz = bits.trailing_zeros();
            if tz >= run {
                bits >>= run;
                node = envs[base.0 as usize];
            } else {
                bits >>= 1;
                node = envs[node.parent.0 as usize];
            }
        }
        Ok(count)
    }

    /// Collect values of `m` from `base` extended by `pushed` (oldest first,
    /// `pushed[pushed.len() - 1]` is index `0`).
    fn collect_values_pushed(
        &self,
        base: EnvId,
        pushed: &[V],
        m: u64,
        out: &mut [V],
    ) -> std::result::Result<usize, LookupErr> {
        let k = pushed.len();
        let mut count = 0usize;
        if k >= 64 {
            let mut bits = m;
            while bits != 0 {
                let idx = bits.trailing_zeros() as usize;
                out[count] = pushed[k - 1 - idx];
                count += 1;
                bits &= bits - 1;
            }
            return Ok(count);
        }
        let low_mask = (1u64 << k) - 1;
        let mut low = m & low_mask;
        while low != 0 {
            let idx = low.trailing_zeros() as usize;
            out[count] = pushed[k - 1 - idx];
            count += 1;
            low &= low - 1;
        }
        let high = m >> k;
        if high != 0 {
            let base_node = self.s.envs[base.0 as usize];
            if 64 - high.leading_zeros() > base_node.len {
                return Err(LookupErr::LooseBound);
            }
            let n = self.collect_values_slice(base, high, &mut out[count..])?;
            count += n;
        }
        Ok(count)
    }

    /// Build the canonical pruned frame for mask `m` over `base` extended by `pushed`,
    /// without allocating intermediate cons nodes in `Store::envs` / `Store::extended`.
    fn prune_pushed(&mut self, base: EnvId, pushed: &[V], m: u64) -> Result<EnvId> {
        let subst = self.s.envs[base.0 as usize].subst;
        if m.is_power_of_two() {
            let idx = m.trailing_zeros() as usize;
            let v = if idx < pushed.len() {
                pushed[pushed.len() - 1 - idx]
            } else {
                self.lookup(base, (idx - pushed.len()) as u32)?
            };
            return Ok(self.intern_frame_one(subst, m, v));
        }
        if m.count_ones() <= 8 {
            let mut stack = [UNUSED; 8];
            let n = match self.collect_values_pushed(base, pushed, m, &mut stack) {
                Ok(n) => n,
                Err(err) => return Err(self.fail_lookup(err)),
            };
            Ok(self.intern_frame(subst, m, &stack[..n]))
        } else {
            let mut stack = [UNUSED; 64];
            let n = match self.collect_values_pushed(base, pushed, m, &mut stack) {
                Ok(n) => n,
                Err(err) => return Err(self.fail_lookup(err)),
            };
            Ok(self.intern_frame(subst, m, &stack[..n]))
        }
    }

    /// The root environment of constant `n`'s universe substitution.
    fn subst_root(&mut self, n: Name, levels: List) -> Result<EnvId> {
        let d = self.decl(n)?;
        if self.view().identity_levels(&d.params, levels) {
            return Ok(ROOT);
        }
        let key = pack(n, levels.0);
        if let Some(s) = self.lookup_subst_id(key) {
            return Ok(self.s.substs[s as usize].root);
        }
        let s = id(self.s.substs.len());
        let root = env_id(self.s.envs.len());
        self.s.envs.push(EnvNode {
            parent: root,
            value: V(0),
            len: 0,
            subst: s,
            link: root.0,
            pruned: ROOT,
            presence: 0,
        });
        self.s.substs.push(Subst {
            params: d.params.clone().into(),
            levels,
            root,
        });
        self.insert_subst_id(key, s);
        Ok(root)
    }

    fn subst_level(&mut self, env: EnvId, l: Level) -> Level {
        let s = self.s.envs[env.0 as usize].subst;
        if s == NONE {
            return l;
        }
        let key = pack(s, l);
        if let Some(r) = self.s.subst_levels.get(key) {
            return r;
        }
        let subst = &self.s.substs[s as usize];
        let levels = &self.s.lists[subst.levels.0 as usize];
        let r = if subst.params.len() == levels.len() {
            self.s.u.subst_level(l, &subst.params, levels)
        } else {
            l
        };
        if !self.in_region() {
            self.s.subst_levels.insert(key, r);
        }
        r
    }

    fn subst_list(&mut self, env: EnvId, list: List) -> List {
        let s = self.s.envs[env.0 as usize].subst;
        if s == NONE || list.0 == 0 {
            return list;
        }
        let key = pack(s, list.0);
        if let Some(r) = self.s.subst_lists.get(key) {
            return r;
        }
        let len = self.s.lists[list.0 as usize].len();
        let mut substituted = SmallVec::<[Level; 4]>::with_capacity(len);
        for i in 0..len {
            let l = self.s.lists[list.0 as usize][i];
            substituted.push(self.subst_level(env, l));
        }
        let r = self.list(&substituted);
        if !self.in_region() {
            self.s.subst_lists.insert(key, r);
        }
        r
    }

    /// A level of the term storage as a level of the store.
    fn import_level(&mut self, l: Level) -> Level {
        let key = u64::from(l);
        if let Some(r) = self.s.imported.get(key) {
            return r;
        }
        let node = match self.t.u.levels[l as usize] {
            Univ::Zero => Univ::Zero,
            Univ::Param(p) => Univ::Param(p),
            Univ::Succ(a) => Univ::Succ(self.import_level(a)),
            Univ::Max(a, b) => Univ::Max(self.import_level(a), self.import_level(b)),
            Univ::IMax(a, b) => Univ::IMax(self.import_level(a), self.import_level(b)),
        };
        let r = self.s.u.level(node);
        // Only the frozen levels keep their meaning in later term snapshots.
        if (l as usize) < self.t.u.levels.base_len() {
            self.s.imported.insert(key, r);
        }
        r
    }

    /// A level of the store as a level of the term storage.
    pub(crate) fn export_level(&mut self, l: Level) -> Level {
        let node = match self.s.u.levels[l as usize] {
            Univ::Zero => Univ::Zero,
            Univ::Param(p) => Univ::Param(p),
            Univ::Succ(a) => Univ::Succ(self.export_level(a)),
            Univ::Max(a, b) => Univ::Max(self.export_level(a), self.export_level(b)),
            Univ::IMax(a, b) => Univ::IMax(self.export_level(a), self.export_level(b)),
        };
        self.t.level(node)
    }

    fn const_levels(&mut self, e: Expr) -> List {
        let key = u64::from(e);
        if let Some(l) = self.s.const_lists.get(key) {
            return l;
        }
        let us = self.view().universe_args(e);
        if us.is_empty() {
            return List(0);
        }
        let mut levels = SmallVec::<[Level; 4]>::with_capacity(us.len());
        for &l in &us {
            levels.push(self.import_level(l));
        }
        let l = self.list(&levels);
        if (e as usize) < self.t.base_node_len() {
            self.s.const_lists.insert(key, l);
        }
        l
    }

    // ------------------------------------------------------------ evaluation

    #[inline(always)]
    fn eval(&mut self, env: EnvId, e: Expr) -> Result<V> {
        let p = self.view().packed(e);
        match p.kind() {
            PackedKind::Bound => self.lookup(env, p.unary()),
            PackedKind::App
            | PackedKind::Lam
            | PackedKind::Pi
            | PackedKind::Let
            | PackedKind::Proj => self.eval_memo(env, e, p),
            _ => self.eval_leaf(env, e, p),
        }
    }

    #[inline(never)]
    fn eval_leaf(&mut self, env: EnvId, e: Expr, p: PackedNode) -> Result<V> {
        match p.kind() {
            PackedKind::Free => {
                let i = p.unary();
                self.local(i)
            }
            PackedKind::Sort => {
                let l = p.unary();
                if l == 0 {
                    if self.s.prop_val != UNUSED {
                        return Ok(self.s.prop_val);
                    }
                    let v = self.sort(0);
                    if !self.in_region() {
                        self.s.prop_val = v;
                    }
                    return Ok(v);
                }
                let key = pack(self.s.envs[env.0 as usize].subst, e);
                if let Some(v) = self.s.consts.get(key) {
                    return Ok(v);
                }
                let l = self.import_level(l);
                let l = self.subst_level(env, l);
                let v = self.sort(l);
                if (e as usize) < self.t.base_node_len() {
                    if !self.in_region() {
                        self.s.consts.insert(key, v);
                    }
                }
                Ok(v)
            }
            PackedKind::Const => {
                let (n, empty) = (p.unary(), p.const_empty_levels());
                if empty {
                    return Ok(self.constant(n, List(0)));
                }
                let key = pack(self.s.envs[env.0 as usize].subst, e);
                if let Some(v) = self.s.consts.get(key) {
                    return Ok(v);
                }
                let levels = self.const_levels(e);
                let levels = self.subst_list(env, levels);
                let v = self.constant(n, levels);
                // Like `constant`, only declared constants of frozen terms
                // keep their value.
                if (e as usize) < self.t.base_node_len() && self.env.contains_decl(n) {
                    if !self.in_region() {
                        self.s.consts.insert(key, v);
                    }
                }
                Ok(v)
            }
            PackedKind::Nat | PackedKind::Str => Ok(self.literal(e)),
            _ => unreachable!("eval_leaf of a compound term"),
        }
    }

    #[inline(always)]
    fn fast_key_env_inline(&mut self, env: EnvId, e: Expr, meta: PackedMeta) -> Result<EnvId> {
        if meta.short_bound() == 0 {
            Ok(self.view().root_of(env))
        } else if let Some(mask) = meta.inline_mask() {
            self.masked_key(env, u64::from(mask))
        } else {
            self.fast_key_env_slow(env, e)
        }
    }

    #[cold]
    #[inline(never)]
    fn fast_key_env_slow(&mut self, env: EnvId, e: Expr) -> Result<EnvId> {
        let p = self.view().packed(e);
        let mask = self.t.scope.mask_from_packed(&p);
        if mask != ALL_VARIABLES {
            return self.masked_key(env, mask);
        }
        let loose = self.t.scope.loose_from_packed(&p);
        let node = self.s.envs[env.0 as usize];
        if loose > u64::from(node.len) {
            return Err(self.fail_str("loose bound variable"));
        }
        let complete = node.is_dense()
            || (node.is_cons() && {
                let base = self.s.envs[node.base_env().0 as usize];
                base.len == 0 || base.is_dense()
            });
        if !complete
            || (node.len <= 128 && matches!(p.kind(), PackedKind::Lam | PackedKind::Pi))
        {
            self.sparse_key(env, e)
        } else {
            Ok(env)
        }
    }

    /// Evaluate a compound term whose canonical key environment is already known
    /// (no free variables).
    #[inline]
    fn eval_memo_keyed(&mut self, key: EnvId, e: Expr, p: PackedNode) -> Result<V> {
        if key.0 >= self.first_trial_env {
            return self.scoped_eval(key, e, p);
        }
        let eval_key = pack(key.0, e);
        if self.in_region() {
            if let Some(v) = self.lookup_eval_region(eval_key) {
                return Ok(v);
            }
            let v = if matches!(p.kind(), PackedKind::Lam | PackedKind::Pi) {
                if self.depth >= self.depth_limit {
                    return Err(self.fail_depth_limit());
                }
                let (d, b) = p.binary();
                let is_pi = p.kind() == PackedKind::Pi;
                if let Some(found) = self.lookup_closure(is_pi, d, key, b) {
                    found
                } else {
                    let val = if is_pi {
                        Val::Pi(d, key, b)
                    } else {
                        Val::Lam(d, key, b)
                    };
                    let v = self.push(val);
                    self.insert_closure(is_pi, d, key, b, v);
                    v
                }
            } else {
                self.guarded(|en| en.eval_compound(key, p))?
            };
            self.insert_eval_region(eval_key, v);
            return Ok(v);
        }
        if matches!(p.kind(), PackedKind::Lam | PackedKind::Pi) {
            return match self.s.eval.probe(eval_key) {
                Probe::Found(v) => Ok(v),
                Probe::Vacant(slot) => {
                    if self.depth >= self.depth_limit {
                        return Err(self.fail_depth_limit());
                    }
                    let (d, b) = p.binary();
                    let is_pi = p.kind() == PackedKind::Pi;
                    let v = if !self.closures.is_empty()
                        && let Some(&found) = self.closures.get(&(is_pi, d, key, b))
                    {
                        found
                    } else {
                        let val = if is_pi {
                            Val::Pi(d, key, b)
                        } else {
                            Val::Lam(d, key, b)
                        };
                        self.push(val)
                    };
                    self.s.eval.insert_at(slot, eval_key, v);
                    Ok(v)
                }
            };
        }
        if let Some(v) = self.s.eval.get(eval_key) {
            return Ok(v);
        }
        let v = self.guarded(|en| en.eval_compound(key, p))?;
        self.s.eval.insert(eval_key, v);
        Ok(v)
    }

    /// Evaluate a compound term, memoized under the environment of just the
    /// variables it mentions.
    #[inline(never)]
    fn eval_memo(&mut self, env: EnvId, e: Expr, p: PackedNode) -> Result<V> {
        #[cfg(debug_assertions)]
        debug_assert!((e as usize) < self.frozen_len);
        let meta = p.meta();
        if meta.has_free() {
            if meta.short_bound() != 0 {
                return self.guarded(|en| en.eval_compound(env, p));
            }
            let root = self.view().root_of(env);
            let key = pack(root.0, e);
            if let Some(v) = self.local_eval.get(key) {
                return Ok(v);
            }
            let v = self.guarded(|en| en.eval_compound(root, p))?;
            if !self.in_region() {
                self.local_eval.insert(key, v);
            }
            return Ok(v);
        }
        let key = self.fast_key_env_inline(env, e, meta)?;
        self.eval_memo_keyed(key, e, p)
    }

    /// Evaluate `body` under `*env` extended by `pushed[..*n]` (oldest first, so
    /// `pushed[*n - 1]` is bound variable `0`), bypassing dead intermediate
    /// `extend` calls when `body` is a bound variable, closed, or has a mask
    /// below 64 without free variables.
    ///
    /// When the fallback path extends `*env`, `*env` is updated in place and
    /// `*n` is reset to `0` so telescope loops never re-extend buffered args.
    #[inline]
    fn eval_under_args_mut(
        &mut self,
        env: &mut EnvId,
        pushed: &[V],
        n: &mut usize,
        body: Expr,
    ) -> Result<V> {
        let k = *n;
        let bp = self.view().packed(body);
        if bp.kind() == PackedKind::Bound {
            let idx = bp.unary() as usize;
            return if idx < k {
                Ok(pushed[k - 1 - idx])
            } else {
                self.lookup(*env, (idx - k) as u32)
            };
        }
        let meta = bp.meta();
        if meta.short_bound() == 0 {
            return self.eval(self.view().root_of(*env), body);
        }
        if !meta.has_free() {
            let m = if let Some(im) = bp.inline_mask() {
                u64::from(im)
            } else if bp.is_all_short() {
                ALL_VARIABLES
            } else {
                self.t.scope.mask_from_packed(&bp)
            };
            if m != ALL_VARIABLES {
                let node = self.s.envs[env.0 as usize];
                let cons_hit = k == 1
                    && node.len < 64
                    && !node.is_dense()
                    && m == ((node.presence << 1) | 1);
                if !cons_hit {
                    let frame = self.prune_pushed(*env, &pushed[..k], m)?;
                    return self.eval_memo_keyed(frame, body, bp);
                }
            }
        }
        for &v in &pushed[..k] {
            *env = self.extend(*env, v);
        }
        *n = 0;
        self.eval_memo(*env, body, bp)
    }

    #[inline]
    fn eval_under_args(&mut self, mut env: EnvId, pushed: &[V], body: Expr) -> Result<V> {
        let mut n = pushed.len();
        self.eval_under_args_mut(&mut env, pushed, &mut n, body)
    }

    fn literal(&mut self, e: Expr) -> V {
        #[cfg(debug_assertions)]
        debug_assert!((e as usize) < self.frozen_len);
        if let Some(v) = self.lookup_literal(e) {
            return v;
        }
        let p = self.view().packed(e);
        let v = match p.kind() {
            PackedKind::Nat => {
                let n = self.t.nat_literal_at(p.unary()).clone();
                self.nat(n)
            }
            _ => self.push(Val::Str(e)),
        };
        self.insert_literal(e, v);
        v
    }

    fn local(&mut self, i: u32) -> Result<V> {
        let index = i as usize;
        if let Some(Some(v)) = self.local_values.get(index) {
            return Ok(*v);
        }
        let v = self.make_local(i)?;
        if !self.in_region() {
            if self.local_values.len() <= index {
                self.local_values.resize(index + 1, None);
            }
            self.local_values[index] = Some(v);
        }
        Ok(v)
    }

    fn make_local(&mut self, i: u32) -> Result<V> {
        let &(ty, value) = match self.locals.get(i as usize) {
            Some(entry) => entry,
            None => return Err(self.fail_str("unknown free variable")),
        };
        let key = (self.s.context, i, ty, value);
        if let Some(&v) = self.s.local_ids.get(&key) {
            return Ok(v);
        }
        let ty = self.eval(ROOT, ty)?;
        let id = id(self.s.locals.len());
        let v = self.push(Val::Neutral(Head::Local(id), 0));
        self.s.locals.push(LocalInfo {
            index: i,
            ty,
            value,
            head: v,
        });
        self.s.local_ids.insert(key, v);
        Ok(v)
    }

    fn eval_compound(&mut self, env: EnvId, p: PackedNode) -> Result<V> {
        match p.kind() {
            PackedKind::App => {
                let (f, a) = p.binary();
                self.eval_app(env, f, a)
            }
            PackedKind::Lam => {
                let (d, b) = p.binary();
                Ok(self.push(Val::Lam(d, env, b)))
            }
            PackedKind::Pi => {
                let (d, b) = p.binary();
                Ok(self.push(Val::Pi(d, env, b)))
            }
            PackedKind::Let => {
                let [value, body] = self.view().extra(p.extra_index());
                self.eval_let(env, value, body)
            }
            PackedKind::Proj => {
                let s = p.unary();
                let [n, i] = self.view().extra(p.extra_index());
                let s = self.eval(env, s)?;
                self.project(s, n, i)
            }
            _ => unreachable!("eval_compound of a leaf"),
        }
    }

    #[cold]
    #[inline(never)]
    fn apply_stuck(&mut self, f: V, args: &[V]) -> Result<V> {
        match self.view().val(f) {
            Val::Sort(_) | Val::Pi(..) | Val::Nat(_) | Val::Str(_) => {
                Ok(self.neutral_apply_head(Head::Stuck(f), args))
            }
            _ => Err(self.fail_str("application of an internal value")),
        }
    }

    fn apply(&mut self, f: V, a: V) -> Result<V> {
        match self.view().val(f) {
            Val::Lam(_, env, body) => self.eval_under_args(env, &[a], body),
            Val::Neutral(head, sp) => Ok(self.neutral_apply_slice(head, sp, &[a])),
            _ => self.apply_stuck(f, &[a]),
        }
    }

    #[inline(always)]
    fn eval_const_head(&mut self, env: EnvId, head: Expr, hp: PackedNode) -> Head {
        let (n, empty) = (hp.unary(), hp.const_empty_levels());
        let levels = if empty {
            List(0)
        } else {
            let s = self.s.envs[env.0 as usize].subst;
            if s == NONE {
                self.const_levels(head)
            } else {
                let key = pack(s, head);
                if let Some(l) = self.s.const_subst_lists.get(key) {
                    l
                } else {
                    let base = self.const_levels(head);
                    let l = self.subst_list(env, base);
                    if (head as usize) < self.t.base_node_len() {
                        if !self.in_region() {
                            self.s.const_subst_lists.insert(key, l);
                        }
                    }
                    l
                }
            }
        };
        Head::Const(n, levels, self.view().class(n))
    }

    #[inline]
    fn eval_app(&mut self, env: EnvId, first_f: Expr, first_a: Expr) -> Result<V> {
        let fp = self.view().packed(first_f);
        if fp.kind() != PackedKind::App {
            if fp.kind() == PackedKind::Const {
                let h = self.eval_const_head(env, first_f, fp);
                let a = self.eval(env, first_a)?;
                return Ok(self.neutral_apply_head(h, &[a]));
            }
            let f = self.eval(env, first_f)?;
            let a = self.eval(env, first_a)?;
            return self.apply(f, a);
        }
        let (mut buf, mut spill) = ([0; SPINE], Vec::new());
        buf[0] = first_a;
        let (f2, a2) = fp.binary();
        buf[1] = a2;
        let (head, hp, args) = self.view().peel_apps_from(f2, 2, &mut buf, &mut spill);
        if hp.kind() == PackedKind::Const {
            let h = self.eval_const_head(env, head, hp);
            let mut i = args.len();
            if i <= 4 {
                let mut vals = [UNUSED; 4];
                let mut k = 0;
                while i > 0 {
                    i -= 1;
                    vals[k] = self.eval(env, args[i])?;
                    k += 1;
                }
                return Ok(self.neutral_apply_head(h, &vals[..k]));
            }
            if i <= SPINE {
                let mut vals = [UNUSED; SPINE];
                let mut k = 0;
                while i > 0 {
                    i -= 1;
                    vals[k] = self.eval(env, args[i])?;
                    k += 1;
                }
                return Ok(self.neutral_apply_head(h, &vals[..k]));
            }
            let mut vals = Vec::with_capacity(i);
            while i > 0 {
                i -= 1;
                vals.push(self.eval(env, args[i])?);
            }
            return Ok(self.neutral_apply_head(h, &vals));
        }
        let mut f = self.eval(env, head)?;
        // The arguments are last to first.
        let mut i = args.len();
        while i > 0 {
            match self.view().val(f) {
                Val::Lam(_, lenv, body) => {
                    i -= 1;
                    let a = self.eval(env, args[i])?;
                    if i == 0 || self.view().packed(body).kind() != PackedKind::Lam {
                        f = self.eval_under_args(lenv, &[a], body)?;
                    } else {
                        let (next, val) = self.eval_lam_args(env, args, i, lenv, a, body)?;
                        i = next;
                        f = val;
                    }
                }
                Val::Neutral(h, sp) => {
                    if i <= 4 {
                        let mut vals = [UNUSED; 4];
                        let mut k = 0;
                        while i > 0 {
                            i -= 1;
                            vals[k] = self.eval(env, args[i])?;
                            k += 1;
                        }
                        return Ok(self.neutral_apply_slice(h, sp, &vals[..k]));
                    }
                    if i <= SPINE {
                        let mut vals = [UNUSED; SPINE];
                        let mut k = 0;
                        while i > 0 {
                            i -= 1;
                            vals[k] = self.eval(env, args[i])?;
                            k += 1;
                        }
                        return Ok(self.neutral_apply_slice(h, sp, &vals[..k]));
                    }
                    let mut vals = Vec::with_capacity(i);
                    while i > 0 {
                        i -= 1;
                        vals.push(self.eval(env, args[i])?);
                    }
                    return Ok(self.neutral_apply_slice(h, sp, &vals));
                }
                _ => {
                    i -= 1;
                    let a = self.eval(env, args[i])?;
                    f = self.apply(f, a)?;
                }
            }
        }
        Ok(f)
    }
    /// Evaluates consecutive λ applications (`first_a` already evaluated for the
    /// outer λ, `body` known to be a λ, `i > 0`) without building dead
    /// intermediate cons nodes.
    #[inline]
    fn eval_lam_args(
        &mut self,
        env: EnvId,
        args: &[Expr],
        mut i: usize,
        mut lenv: EnvId,
        first_a: V,
        mut body: Expr,
    ) -> Result<(usize, V)> {
        let mut pushed = [UNUSED; SPINE];
        pushed[0] = first_a;
        let mut n = 1usize;
        while i > 0 {
            let p = self.view().packed(body);
            if p.kind() != PackedKind::Lam {
                break;
            }
            let b = p.binary().1;
            i -= 1;
            let a = self.eval(env, args[i])?;
            if n == SPINE {
                for &v in &pushed {
                    lenv = self.extend(lenv, v);
                }
                n = 0;
            }
            pushed[n] = a;
            n += 1;
            body = b;
        }
        let val = self.eval_under_args(lenv, &pushed[..n], body)?;
        Ok((i, val))
    }
    /// Evaluates a chain of `let`s, the first binding `value` in `body`.
    #[inline]
    fn eval_let(&mut self, mut env: EnvId, mut value: Expr, mut body: Expr) -> Result<V> {
        loop {
            let v = self.eval(env, value)?;
            let p = self.view().packed(body);
            if p.kind() == PackedKind::Let {
                let [nv, nb] = self.view().extra(p.extra_index());
                env = self.extend(env, v);
                (value, body) = (nv, nb);
            } else {
                return self.eval_under_args(env, &[v], body);
            }
        }
    }
    #[inline]
    fn apply_many(&mut self, mut f: V, args: &[V]) -> Result<V> {
        let mut i = 0;
        while i < args.len() {
            match self.view().val(f) {
                Val::Lam(_, env, body) => {
                    let start = i;
                    let mut cur_body = body;
                    i += 1;
                    while i < args.len() {
                        let p = self.view().packed(cur_body);
                        if p.kind() != PackedKind::Lam {
                            break;
                        }
                        cur_body = p.binary().1;
                        i += 1;
                    }
                    f = self.eval_under_args(env, &args[start..i], cur_body)?;
                }
                Val::Neutral(head, sp) => {
                    return Ok(self.neutral_apply_slice(head, sp, &args[i..]));
                }
                _ => return self.apply_stuck(f, &args[i..]),
            }
        }
        Ok(f)
    }
    /// Apply the arguments of spine `sp` to `f`.
    fn apply_spine(&mut self, f: V, sp: u32) -> Result<V> {
        if sp == 0 {
            return Ok(f);
        }
        let args: SmallVec<[V; 16]> = SmallVec::from_slice(self.view().args(sp));
        self.apply_many(f, &args)
    }

    /// Extract field `i` of structure `n` from `s` when `s` is a saturated constructor
    /// application (or an expandable string literal). Returns `Ok(None)` when no field
    /// is selected; when `check_opaque` is set (demanded reduction), looks up opaque
    /// constant heads so undeclared receivers raise `UnknownConstant`.
    #[inline(always)]
    fn try_project(&mut self, s: V, n: Name, i: u32, check_opaque: bool) -> Result<Option<V>> {
        let s = match self.view().val(s) {
            Val::Str(_) => {
                let Some(c) = self.string_constructor(s)? else {
                    return Ok(None);
                };
                self.whnf(c)?
            }
            _ => s,
        };
        let Val::Neutral(head, sp) = self.view().val(s) else {
            return match self.view().val(s) {
                Val::Unused | Val::LamType(..) => {
                    Err(self.fail_str("projection of an internal value"))
                }
                _ => Ok(None),
            };
        };
        if check_opaque && let Head::Const(c, _, Class::Opaque) = head {
            self.decl(c)?;
            return Ok(None);
        }
        if let Head::Const(c, _, Class::Constructor) = head
            && let Kind::Constructor { induct, params, fields } = self.decl(c)?.kind
            && induct == n
            && (i as usize) < fields
            && self.view().spine_len(sp) as usize == add_arity(params, fields)
        {
            // A proposition's proofs all denote the same element, so a
            // constructor application in a structure that can be a proposition
            // is projected only at its own checked type, as ι checks its major.
            if !self.never_zero(n)? {
                let ty = self.checked_type(s)?;
                self.projection_type(s, ty, n, i, true)?;
            }
            return Ok(Some(self.view().args(sp)[params + i as usize]));
        }
        Ok(None)
    }

    #[inline(never)]
    fn project(&mut self, s: V, n: Name, i: u32) -> Result<V> {
        match self.try_project(s, n, i, false)? {
            Some(field) => Ok(field),
            None => Ok(self.neutral_proj(s, n, i)),
        }
    }

    fn step_proj(&mut self, n: Name, i: u32, s: V, sp: u32) -> Result<Option<V>> {
        let s_red = self.whnf(s)?;
        if s_red == s {
            match self.view().val(s_red) {
                Val::Str(_) => {}
                Val::Neutral(Head::Const(c, _, Class::Opaque), _) => {
                    self.decl(c)?;
                    return Ok(None);
                }
                _ => return Ok(None),
            }
        }
        match self.try_project(s_red, n, i, true)? {
            Some(field) => self.apply_spine(field, sp).map(Some),
            None => Ok(None),
        }
    }

    /// Whether inductive `n`'s declared result level is positive at every
    /// instantiation of its universe parameters.
    fn never_zero(&mut self, n: Name) -> Result<bool> {
        match self.decl(n)?.kind {
            Kind::Inductive { result, .. } => Ok(self.t.positive(result)),
            _ => Ok(false),
        }
    }

    fn lam_domain(&mut self, v: V) -> Result<V> {
        let slot = &self.s.vals[v.0 as usize];
        let (d, env) = match slot.val {
            Val::Lam(d, env, _) | Val::Pi(d, env, _) => (d, env),
            Val::LamType(d, ..) => return Ok(d),
            _ => unreachable!("domain of a non-binder"),
        };
        if slot.whnf_or_domain != NONE {
            return Ok(V(slot.whnf_or_domain));
        }
        let d = self.eval(env, d)?;
        self.set_domain(v, d);
        Ok(d)
    }

    /// A type as a value, evaluating it if it is still a term.
    fn ty_value(&mut self, t: Ty) -> Result<V> {
        match t {
            Ty::Value(v) => Ok(v),
            Ty::Term(env, e) => self.eval(env, e),
        }
    }

    /// The Π at the front of a type: syntactically when the type is a Π
    /// term, otherwise its weak head normal form. Returns `Ok(None)` when
    /// the head is not a Π or lambda type.
    fn ty_pi(&mut self, t: Ty) -> Result<Option<Pi>> {
        if let Ty::Term(env, e) = t {
            let p = self.view().packed(e);
            if p.kind() == PackedKind::Pi {
                let (d, b) = p.binary();
                return Ok(Some(Pi::Term(env, d, b)));
            }
        }
        let v = self.ty_value(t)?;
        let p = self.whnf(v)?;
        match self.view().val(p) {
            Val::Pi(_, env, b) => Ok(Some(Pi::Closure(p, env, b))),
            Val::LamType(..) => Ok(Some(Pi::Value(p))),
            _ => Ok(None),
        }
    }

    fn pi_domain(&mut self, pi: Pi) -> Result<V> {
        match pi {
            Pi::Term(env, d, _) => self.eval(env, d),
            Pi::Closure(p, ..) | Pi::Value(p) => self.lam_domain(p),
        }
    }

    /// Whether the codomain mentions the bound variable.
    fn pi_uses_binder(&mut self, pi: Pi) -> bool {
        match pi {
            Pi::Term(_, _, b) | Pi::Closure(_, _, b) => self.view().mask(b) & 1 != 0,
            Pi::Value(p) => !self.binds_unused(p),
        }
    }

    /// The codomain at argument `a`.
    fn pi_apply(&mut self, pi: Pi, a: V) -> Result<Ty> {
        match pi {
            Pi::Term(env, _, b) | Pi::Closure(_, env, b) => {
                let bp = self.view().packed(b);
                if bp.meta().short_bound() == 0 {
                    Ok(Ty::Term(self.view().root_of(env), b))
                } else if bp.kind() == PackedKind::Bound {
                    let i = bp.unary();
                    let v = if i == 0 { a } else { self.lookup(env, i - 1)? };
                    Ok(Ty::Value(v))
                } else {
                    Ok(Ty::Term(self.extend(env, a), b))
                }
            }
            Pi::Value(p) => self.instantiate(p, a).map(Ty::Value),
        }
    }

    /// Instantiate a Pi (or a lambda's type) with argument `a`.
    fn instantiate(&mut self, p: V, a: V) -> Result<V> {
        match self.view().val(p) {
            Val::Pi(_, env, body) => {
                let key = pack(p.0, a.0);
                if let Some(v) = self.s.insts.get(key) {
                    return Ok(V(v));
                }
                let v = self.eval_under_args(env, &[a], body)?;
                if !self.in_region() {
                    self.s.insts.insert(key, v.0);
                }
                Ok(v)
            }
            Val::LamType(_, env, body) => {
                let env = self.extend(env, a);
                self.infer(false, env, body)
            }
            _ => unreachable!("instantiate a non-Pi"),
        }
    }

    // ------------------------------------------------------------ literals

    fn string_parts(&mut self) -> Result<(Name, Name, Name, Name, Name)> {
        Ok((
            self.known(self.known.char_, "Char")?,
            self.known(self.known.list_nil, "List.nil")?,
            self.known(self.known.list_cons, "List.cons")?,
            self.known(self.known.char_of_nat, "Char.ofNat")?,
            self.known(self.known.string_of_list, "String.ofList")?,
        ))
    }

    /// The list of characters of a string literal, built from the tail.
    fn string_list(&mut self, s: V) -> Result<V> {
        let Val::Str(e) = self.view().val(s) else {
            unreachable!("string_list of a non-string")
        };
        let chars: Vec<char> = self.view().str_literal(e).chars().collect();
        let (char_, nil, cons, of_nat, _) = self.string_parts()?;
        let char_ty = self.named(char_, &[]);
        let nil = self.named(nil, &[0]);
        let cons = self.named(cons, &[0]);
        let of_nat = self.named(of_nat, &[]);
        let mut list = self.apply(nil, char_ty)?;
        let cons = self.apply(cons, char_ty)?;
        let mut i = chars.len();
        while i > 0 {
            i -= 1;
            let code = self.nat(BigUint::from(chars[i] as u32));
            let ch = self.apply(of_nat, code)?;
            let partial = self.apply(cons, ch)?;
            list = self.apply(partial, list)?;
        }
        Ok(list)
    }

    /// A string literal's constructor form `String.ofList [c₁, …]`, when
    /// the resolved constants have the signatures required for expansion.
    fn string_constructor(&mut self, s: V) -> Result<Option<V>> {
        if !self.string_expansion_supported() {
            return Ok(None);
        }
        let list = self.string_list(s)?;
        let (.., of_list) = self.string_parts()?;
        let of_list = self.named(of_list, &[]);
        self.apply(of_list, list).map(Some)
    }

    /// Whether the resolved literal constants have the signatures
    /// `string_schema` requires, decided once per engine.
    fn string_expansion_supported(&mut self) -> bool {
        match self.string_expansion_supported {
            Some(supported) => supported,
            None => {
                let supported = string_schema::supported(&self.t, self.env, self.known);
                self.string_expansion_supported = Some(supported);
                supported
            }
        }
    }

    /// The type of a string literal in the canonical package.
    fn string_type(&mut self) -> Result<V> {
        if !self.string_expansion_supported() {
            return Err(self.fail_str("string literal requires the canonical String package"));
        }
        let name = self.known(self.known.string, "String")?;
        Ok(self.named(name, &[]))
    }

    /// A natural number as a constructor application, for iota reduction.
    fn nat_constructor(&mut self, v: V) -> Result<V> {
        let n = self.view().nat_value(v).unwrap().clone();
        if n.is_zero() {
            let zero = self.known(self.known.nat_zero, "Nat.zero")?;
            Ok(self.named(zero, &[]))
        } else {
            let succ = self.known(self.known.nat_succ, "Nat.succ")?;
            let succ = self.named(succ, &[]);
            let pred = self.nat(n - BigUint::one());
            Ok(self.neutral_apply(succ, pred))
        }
    }

    /// `v` as a numeral after reduction: a literal, `Nat.zero` or `Nat.succ` of one.
    fn as_nat(&mut self, v: V) -> Result<Option<BigUint>> {
        let w = self.whnf(v)?;
        self.nat_from_whnf(w)
    }

    /// The numeral weak head normal form `v` denotes: a literal or `Nat.zero` under `Nat.succ`s. Only a closed
    /// predecessor is reduced; an open one is taken as no numeral, since reducing it to find out can take as many steps
    /// as the numeral it is added to (`x + k` reduces to `Nat.succ (x + (k - 1))`). So reading an argument as a numeral
    /// never normalizes an open chain down a large literal, in weak head normalization and in conversion alike.
    fn nat_from_whnf(&mut self, mut v: V) -> Result<Option<BigUint>> {
        let mut succs = 0u64;
        let mut pending = Vec::new();
        let number = loop {
            if let Some(n) = self.view().nat_value(v) {
                let result = n + succs;
                if succs != 0 && numeral_bytes(&result) > self.config.nat_max_size {
                    return Err(self.oversized_nat());
                }
                break Some(result);
            }
            let Val::Neutral(Head::Const(c, _, Class::Constructor), sp) = self.view().val(v) else {
                break None;
            };
            if Some(c) == self.known.nat_zero && sp == 0 {
                if succs != 0 && self.config.nat_max_size < 8 {
                    return Err(self.oversized_nat());
                }
                break Some(BigUint::from(succs));
            }
            if Some(c) == self.known.nat_succ && self.view().spine_len(sp) == 1 {
                succs = succs.checked_add(1).expect("nat successor count overflow");
                if self.s.vals[v.0 as usize].red == NONE {
                    pending.push(v);
                }
                let pred = self.view().args(sp)[0];
                if !self.closed(pred) {
                    break None;
                }
                v = if matches!(self.view().val(pred), Val::Neutral(..)) {
                    self.whnf_walk(pred, true)?
                } else {
                    pred
                };
                continue;
            }
            break None;
        };
        // A stuck tail leaves every enclosing successor neutral. Only publish
        // after the scan, so an error or probe abort cannot skip a later size
        // check, and a fitting numeral can still reduce to its literal in `step`.
        if number.is_none() {
            while let Some(node) = pending.pop() {
                if self.s.vals[node.0 as usize].red == NONE {
                    self.set_red(node, STUCK);
                }
            }
        }
        Ok(number)
    }

    // ------------------------------------------------------------ reduction

    fn whnf(&mut self, v: V) -> Result<V> {
        if !matches!(self.view().val(v), Val::Neutral(..)) {
            return Ok(v);
        }
        if let Some(w) = self.get_whnf(v) {
            return Ok(w);
        }
        if self.in_whnf {
            return self.whnf_walk(v, false);
        }
        self.in_whnf = true;
        let start = self.s.vals.len();
        let result = if !self.in_region()
            && start >= self.admission.observe_at
            && self.probe.is_none()
            && let Val::Neutral(Head::Const(name, _, Class::Definition), _) = self.view().val(v)
        {
            self.observe_whnf(v, name, start)
        } else {
            self.whnf_walk(v, false)
        };
        self.in_whnf = false;
        result
    }

    /// A useful checkpoint saves a substantial suffix and returns into its
    /// prefix. A large reduction returning a fresh value cannot predict that.
    #[cold]
    fn observe_whnf(&mut self, v: V, name: Name, start: usize) -> Result<V> {
        if self.admission.head == Some(name)
            && start >= self.admission.observe_at.saturating_add(128 * 1024)
            && start < 1024 * 1024 && self.s.table_live_size() < 100 * 1024 * 1024
        {
            return self.scoped_whnf(v);
        }
        let result = self.whnf_walk(v, false);
        if self.can_reclaim(start, &result) {
            self.admission.head = Some(name);
        }
        result
    }

    fn can_reclaim(&self, start: usize, result: &Result<V>) -> bool {
        result.as_ref().is_ok_and(|v| (v.0 as usize) < start)
            && self.s.vals.len() - start >= (start / 16).max(16 * 1024)
    }

    fn whnf_walk(&mut self, v: V, scanning_nat: bool) -> Result<V> {
        let track_redo = !scanning_nat && self.in_region();
        let mut owned = false;
        let mut trail = SmallVec::<[V; 8]>::new();
        let res = self.whnf_walk_inner(v, scanning_nat, &mut owned, &mut trail);
        if owned {
            return self.exit_whnf_region(res, &trail);
        }
        let cur = res?;
        if !scanning_nat {
            for &node in &trail {
                self.set_whnf(node, cur);
            }
            if track_redo && trail.len() >= 64 {
                for &node in &trail[..16] {
                    self.record_expensive_whnf(node);
                }
            }
        }
        Ok(cur)
    }

    fn whnf_walk_inner(
        &mut self,
        v: V,
        scanning_nat: bool,
        owned: &mut bool,
        trail: &mut SmallVec<[V; 8]>,
    ) -> Result<V> {
        let loop_entry_vals = self.s.vals.len();
        let mut cur = v;
        let mut tortoise = v;
        let mut power = 1usize;
        let mut steps = 0usize;

        loop {
            if let Some(w) = self.get_whnf(cur) {
                cur = w;
                break;
            }
            // The caller accumulates successors, including ones exposed by
            // unfolding. Leave the trail unstamped until the size is known.
            if scanning_nat
                && let Val::Neutral(Head::Const(n, _, Class::Constructor), sp) = self.view().val(cur)
                && Some(n) == self.known.nat_succ && self.view().spine_len(sp) == 1
            {
                if self.s.vals[cur.0 as usize].red == NONE {
                    self.charge_probe()?;
                }
                break;
            }
            if *owned && self.region_should_checkpoint() {
                let mark = self.active_vals_mark();
                let mut prefix = SmallVec::new();
                for &node in &*trail {
                    if node.0 < mark {
                        prefix.push(node);
                    }
                }
                *trail = prefix;
                let remapped = self.checkpoint_region(&[cur, tortoise]);
                cur = remapped[0];
                tortoise = remapped[1];
            }
            match self.step(cur, true)? {
                Some(r) if matches!(self.view().val(r), Val::Neutral(..)) => {
                    if r == tortoise {
                        if self.probe.is_some() {
                            self.aborted = true;
                            return Err(self.fail(Error::Unsupported(
                                "non-terminating weak-head reduction".into(),
                            )));
                        }
                        if self.budget.is_limited() {
                            self.budget.stop();
                            self.heartbeat()?;
                        }
                        return Err(self.fail(Error::Unsupported(
                            "non-terminating weak-head reduction".into(),
                        )));
                    }
                    if !scanning_nat {
                        trail.push(cur);
                    }
                    steps = steps.saturating_add(1);
                    if steps == power {
                        tortoise = r;
                        power = power.saturating_mul(2);
                        steps = 0;
                    }
                    cur = r;
                    if !scanning_nat
                        && self.s.vals.len() >= self.region_at
                        && self.region.is_none()
                        && self.maybe_open_region(loop_entry_vals)
                    {
                        *owned = true;
                    }
                }
                Some(r) => {
                    if !scanning_nat {
                        trail.push(cur);
                    }
                    cur = r;
                    break;
                }
                None => {
                    if !scanning_nat {
                        trail.push(cur);
                    }
                    break;
                }
            }
        }
        Ok(cur)
    }

    /// One head reduction step (delta, iota, quotient, let-local), if any.
    fn step(&mut self, v: V, whnf: bool) -> Result<Option<V>> {
        let Val::Neutral(head, sp) = self.view().val(v) else {
            return Ok(None);
        };
        match self.s.vals[v.0 as usize].red {
            NONE => {}
            STUCK => return Ok(None),
            r => return Ok(Some(V(r))),
        }
        self.charge_probe()?;
        let r = self.guarded(|en| match head {
            Head::Local(id) => match en.s.locals[id as usize].value {
                Some(value) => {
                    let h = en.eval(ROOT, value)?;
                    en.apply_spine(h, sp).map(Some)
                }
                None => Ok(None),
            },
            Head::Let(value, _) => en.apply_spine(value, sp).map(Some),
            Head::Proj(n, i, s) => en.step_proj(n, i, s, sp),
            // Fold a unary `Nat.succ` over any closed numeral (literal, `Nat.zero`,
            // or definition/let reducing to one), checking `nat_max_size`, only when
            // `Nat.succ` is a constructor of the active `Nat` spelling.
            Head::Const(n, _, Class::Constructor)
                if Some(n) == en.known.nat_succ && en.view().spine_len(sp) == 1 =>
            {
                if matches!(
                    en.decl(n)?.kind,
                    Kind::Constructor { induct, .. } if Some(induct) == en.known.nat
                ) {
                    Ok(match en.nat_from_whnf(v)? {
                        Some(num) => Some(en.nat(num)),
                        None => None,
                    })
                } else {
                    Ok(None)
                }
            }
            Head::Const(n, levels, Class::Definition) => en.unfold(n, levels, sp, whnf),
            Head::Const(n, levels, Class::Recursor) => en.iota(n, levels, sp),
            Head::Const(n, levels, Class::QuotLift | Class::QuotInd) => en.quot(n, levels, sp),
            Head::Var(..)
            | Head::Stuck(_)
            | Head::Const(_, _, Class::Constructor | Class::Inductive | Class::Opaque | Class::QuotMk) => {
                Ok(None)
            }
        })?;
        self.set_red(v, r.map_or(STUCK, |r| r.0));
        Ok(r)
    }

    /// Comparisons and head reductions take a heartbeat, and share the
    /// enclosing argument probe's budget. Exhaustion unwinds to that probe
    /// before a result is cached.
    fn charge_probe(&mut self) -> Result<()> {
        self.heartbeat()?;
        if let Some(left) = self.probe {
            if left == 0 {
                self.aborted = true;
                return Err(self.fail(Error::Unsupported("argument probe exhausted".into())));
            }
            self.probe = Some(left - 1);
        }
        Ok(())
    }

    /// A heartbeat (`limits`): once the check's budget is spent or it is
    /// cancelled, every heartbeat fails, and so does the check.
    #[inline]
    fn heartbeat(&mut self) -> Result<()> {
        match self.budget.beat() {
            Ok(()) => Ok(()),
            Err(error) => Err(self.fail(error)),
        }
    }

    /// The value of definition `n` at `levels`, evaluated once per store.
    fn definition(&mut self, n: Name, levels: List) -> Result<Option<V>> {
        if self.context.is_opaque_def(n) {
            return Ok(None);
        }
        if let Some(v) = self.lookup_unfolded(&(n, levels)) {
            return Ok(Some(v));
        }
        let d = self.decl(n)?;
        let Kind::Definition { value, .. } = d.kind else {
            return Ok(None);
        };
        if d.unsafe_ || d.partial || d.params.len() != self.view().levels(levels).len() {
            return Ok(None);
        }
        let root = self.subst_root(n, levels)?;
        let v = self.eval(root, value)?;
        self.insert_unfolded((n, levels), v);
        Ok(Some(v))
    }

    fn unfold(&mut self, n: Name, levels: List, sp: u32, whnf: bool) -> Result<Option<V>> {
        if let Some(r) = self.native_arithmetic(n, sp, whnf)? {
            return Ok(Some(r));
        }
        self.unfold_body(n, levels, sp)
    }

    fn unfold_body(&mut self, n: Name, levels: List, sp: u32) -> Result<Option<V>> {
        let Some(h) = self.definition(n, levels)? else {
            return Ok(None);
        };
        self.apply_spine(h, sp).map(Some)
    }

    /// Whether an immutable value graph contains no bound variable.
    fn closed(&mut self, root: V) -> bool {
        if let Some(&Some(closed)) = self.s.closed.get(root.0 as usize) {
            return closed;
        }
        self.s.closed.resize(self.s.vals.len(), None);
        self.closed_loop(root)
    }

    /// Computes dependencies before committing a closed value; stored values only reference earlier values.
    fn closed_loop(&mut self, root: V) -> bool {
        let mut todo = vec![(root, false)];
        while let Some((v, done)) = todo.pop() {
            if let Some(closed) = self.s.closed[v.0 as usize] {
                if !closed {
                    self.s.closed[root.0 as usize] = Some(false);
                    return false;
                }
                continue;
            }
            if done {
                self.s.closed[v.0 as usize] = Some(true);
                continue;
            }
            match self.view().val(v) {
                Val::Neutral(head, sp) => match head {
                    Head::Var(..) => {
                        self.s.closed[v.0 as usize] = Some(false);
                        self.s.closed[root.0 as usize] = Some(false);
                        return false;
                    }
                    Head::Let(val, ty) => {
                        todo.push((v, true));
                        todo.push((val, false));
                        todo.push((ty, false));
                        self.view().push_spine_args(sp, &mut todo);
                    }
                    Head::Proj(_, _, s) | Head::Stuck(s) => {
                        todo.push((v, true));
                        todo.push((s, false));
                        self.view().push_spine_args(sp, &mut todo);
                    }
                    Head::Local(_) | Head::Const(..) => {
                        todo.push((v, true));
                        self.view().push_spine_args(sp, &mut todo);
                    }
                },
                Val::Lam(_, env, _) | Val::Pi(_, env, _) | Val::LamType(_, env, _) => {
                    todo.push((v, true));
                    self.view().push_env_values(env, &mut todo);
                    if let Val::LamType(domain, ..) = self.view().val(v) {
                        todo.push((domain, false));
                    }
                }
                Val::Sort(_) | Val::Nat(_) | Val::Str(_) | Val::Unused => {
                    self.s.closed[v.0 as usize] = Some(true);
                }
            }
        }
        true
    }

    /// The numerals the arguments of a native operation denote (`native_arithmetic`).
    fn native_operands(&mut self, op: Op, n: Name, arg0: V, arg1: V, whnf: bool) -> Result<Option<(BigUint, BigUint)>> {
        let left = if op == Op::Add && whnf && self.probe.is_none()
            && matches!(self.view().val(arg0), Val::Neutral(Head::Const(_, _, Class::Recursor), _))
        {
            self.increment_operand(arg0, n, arg1)?
        } else {
            self.as_nat(arg0)?
        };
        let Some(a) = left else { return Ok(None) };
        Ok(self.as_nat(arg1)?.map(|b| (a, b)))
    }

    /// Binary Nat operations on numerals, computed with big integers when the
    /// store records that the operation's definition satisfies its equation
    /// schemas (`native::authorized`),
    /// whenever both arguments reduce to numerals (`as_nat`), in weak head
    /// normalization and conversion alike.
    fn native_arithmetic(&mut self, n: Name, sp: u32, whnf: bool) -> Result<Option<V>> {
        if self.native == Native::Off || self.view().spine_len(sp) != 2 {
            return Ok(None);
        }
        let Some(op) = Op::of(self.view().name(n)) else {
            return Ok(None);
        };
        match self.s.native.get(&n) {
            Some(&true) => {}
            Some(&false) => return Ok(None),
            None => {
                if self.native == Native::OnDemand {
                    self.wanted = Some(n);
                    self.budget.stop();
                    self.heartbeat()?;
                }
                return Ok(None);
            }
        }
        let (arg0, arg1) = {
            let args = self.view().args(sp);
            (args[0], args[1])
        };
        let open = !self.eager && !(self.closed(arg0) && self.closed(arg1));
        // An open operation's arguments are read under a probe's budget, as unfolding the operation is preferred to
        // normalizing its arguments: an argument whose reading exhausts it is no numeral here.
        let probed = open && self.probe.is_none();
        if probed {
            self.probe = Some(PROBE_BUDGET);
        }
        let operands = self.native_operands(op, n, arg0, arg1, whnf);
        if probed {
            self.probe = None;
            if std::mem::take(&mut self.aborted) {
                self.failure = None;
                return Ok(None);
            }
        }
        let Some((a, b)) = operands? else {
            return Ok(None);
        };
        let result = match op {
            Op::Beq | Op::Ble => {
                let yes = if op == Op::Beq { a == b } else { a <= b };
                let k = if yes {
                    self.known(self.known.bool_true, "Bool.true")?
                } else {
                    self.known(self.known.bool_false, "Bool.false")?
                };
                return Ok(Some(self.named(k, &[])));
            }
            Op::Add => a + b,
            Op::Sub => {
                if a >= b {
                    a - b
                } else {
                    BigUint::zero()
                }
            }
            Op::Mul => a * b,
            Op::Div => {
                if b.is_zero() {
                    BigUint::zero()
                } else {
                    a / b
                }
            }
            Op::Mod => {
                if b.is_zero() {
                    a
                } else {
                    a % b
                }
            }
            Op::Gcd => a.gcd(&b),
            Op::Land => a & b,
            Op::Lor => a | b,
            Op::Xor => a ^ b,
            Op::Pow => {
                let e = self.native_count(&b, "Nat.pow")?;
                // `a^e` has at most `bytes(a) * e` bytes; `a <= 1` gives 0 or 1.
                if a > BigUint::one() && e != 0 && numeral_bytes(&a) > self.config.nat_max_size / u64::from(e) {
                    return Err(self.fail(Error::Unsupported(
                        "the kernel refused to evaluate `Nat.pow` because the result would exceed the maximum numeral size; increase the LEAN_NAT_MAX_SIZE environment variable to allow it".into(),
                    )));
                }
                a.pow(e)
            }
            Op::ShiftLeft => {
                if a.is_zero() {
                    a
                } else {
                    let e = self.native_count(&b, "Nat.shiftLeft")?;
                    if numeral_bytes(&a) + u64::from(e) / 8 + 1 > self.config.nat_max_size {
                        return Err(self.oversized_nat());
                    }
                    a << e
                }
            }
            Op::ShiftRight => crate::native::shift_right(a, &b),
        };
        if matches!(op, Op::Add | Op::Sub | Op::Mul) && numeral_bytes(&result) > self.config.nat_max_size {
            return Err(self.oversized_nat());
        }
        Ok(Some(self.nat(result)))
    }

    /// Force a recursor operand of an authorized addition. Suspend nested
    /// additions with the same right operand until the innermost left operand
    /// is known. Each entry owes an addition step and its operand's WHNF stamp.
    fn increment_operand(&mut self, mut root: V, add: Name, rhs: V) -> Result<Option<BigUint>> {
        let mut cur = root;
        let mut pending = Vec::new();
        let mut stamp_root = self.get_whnf(root).is_none();
        loop {
            while let Val::Neutral(head, sp) = self.view().val(cur) {
                if let Some(w) = self.get_whnf(cur) {
                    cur = w;
                    break;
                }
                let slot = &self.s.vals[cur.0 as usize];
                if slot.red == NONE
                    && matches!(head, Head::Const(n, _, Class::Definition) if n == add)
                    && self.view().spine_len(sp) == 2
                {
                    let args = self.view().args(sp);
                    let (a0, a1) = (args[0], args[1]);
                    if a1 == rhs
                        && matches!(self.view().val(a0), Val::Neutral(Head::Const(_, _, Class::Recursor), _))
                    {
                        pending.push((root, cur));
                        root = a0;
                        cur = root;
                        stamp_root = self.get_whnf(root).is_none();
                        continue;
                    }
                }
                match self.step(cur, true)? {
                    Some(next) => cur = next,
                    None => break,
                }
            }
            let number = self.nat_from_whnf(cur)?;
            let increment = if let Some(ref n) = number && !pending.is_empty() {
                let by = self.as_nat(rhs)?;
                // All partial sums are bounded by the last. Check it before
                // publishing any pending result, including the root stamp.
                if let Some(ref b) = by
                    && numeral_bytes(&(n + b.clone() * BigUint::from(pending.len() as u64))) > self.config.nat_max_size
                {
                    return Err(self.oversized_nat());
                }
                by
            } else {
                None
            };
            if stamp_root {
                self.set_whnf(root, cur);
            }
            if pending.is_empty() {
                return Ok(number);
            }
            if let (Some(number), Some(by)) = (number, increment) {
                return Ok(Some(self.finish_increment_pending(number, by, &mut pending)));
            }
            let Some((operand, application)) = pending.pop() else { return Ok(None) };
            let Val::Neutral(Head::Const(_, levels, _), sp) = self.view().val(application) else {
                unreachable!("pending addition")
            };
            let result = self.unfold_body(add, levels, sp)?;
            self.set_red(
                application,
                match result {
                    Some(v) => v.0,
                    None => STUCK,
                },
            );
            root = operand;
            stamp_root = true;
            cur = result.unwrap_or(application);
        }
    }

    /// Complete the pending additions from the inside out.
    fn finish_increment_pending(&mut self, mut number: BigUint, by: BigUint, pending: &mut Vec<(V, V)>) -> BigUint {
        let one = by.is_one();
        while let Some((operand, application)) = pending.pop() {
            if one {
                number += 1u32;
            } else {
                number = number + by.clone();
            }
            let result = self.nat(number.clone());
            self.set_red(application, result.0);
            self.set_whnf(operand, result);
        }
        number
    }

    fn iota(&mut self, n: Name, levels: List, sp: u32) -> Result<Option<V>> {
        let d = self.decl(n)?;
        let Kind::Recursor {
            params,
            indices,
            motives,
            minors,
            ref rules,
            k,
            induct,
        } = d.kind
        else {
            return Ok(None);
        };
        if d.params.len() != self.view().levels(levels).len() {
            return Ok(None);
        }
        let major_index = add_arity(add_arity(add_arity(params, motives), minors), indices);
        if (self.view().spine_len(sp) as usize) <= major_index {
            return Ok(None);
        }
        let mut major = self.view().args(sp)[major_index];
        // A K-like recursor reduces on the constructor its major premise's
        // type forces. When the type forces none, the application is stuck:
        // a constructor the major premise reduced to would have that type,
        // and the major premise, a proof, need not have a weak head normal form.
        if k {
            if matches!(self.view().val(major), Val::Str(_)) {
                return Ok(None);
            }
            match self.k_constructor(induct, params, major)? {
                Some(c) => major = c,
                None => return Ok(None),
            }
        }
        // A structure's major premise is expanded into its projections before
        // it is reduced: the result is the same (eta holds for structures),
        // and a major premise without a weak head normal form needs none.
        if !self.view().is_constructor(major) {
            major = self.structure_eta(induct, major, rules.len() == 1)?;
        }
        // Skip folding a fitting `Nat.succ (Val::Nat(n))` to `Val::Nat(n + 1)` only to
        // unfold it right back to `Nat.succ (Val::Nat(n))` in `nat_constructor` below.
        let already_succ_lit = if let Val::Neutral(Head::Const(c, _, Class::Constructor), msp) =
            self.view().val(major)
        {
            if Some(c) == self.known.nat_succ && self.view().spine_len(msp) == 1 {
                let pred = self.view().args(msp)[0];
                match self.view().nat_value(pred) {
                    Some(num) => numeral_bytes(num).saturating_add(8) <= self.config.nat_max_size,
                    None => false,
                }
            } else {
                false
            }
        } else {
            false
        };
        if !already_succ_lit {
            major = self.whnf(major)?;
        }
        let mut string_major = false;
        major = match self.view().val(major) {
            Val::Nat(_) => self.nat_constructor(major)?,
            Val::Str(_) => {
                if k {
                    return Ok(None);
                }
                string_major = true;
                let Some(c) = self.string_constructor(major)? else {
                    return Ok(None);
                };
                self.whnf(c)?
            }
            _ => major,
        };
        let Val::Neutral(Head::Const(c, clevels, Class::Constructor), csp) = self.view().val(major) else {
            return Ok(None);
        };
        let Some(rule) = rules.iter().find(|r| r.ctor == c) else {
            return Ok(None);
        };
        let Kind::Constructor {
            induct: ctor_induct,
            params: ctor_params,
            fields,
        } = self.decl(c)?.kind
        else {
            return Ok(None);
        };
        if (string_major && ctor_params != 0)
            || fields != rule.nfields
            || self.view().spine_len(csp) as usize != add_arity(ctor_params, fields)
        {
            return Ok(None);
        }
        // A proposition's proofs all denote the same element, so normalizing a
        // proof does not by itself identify its constructor's parameters or
        // indices. Establish that the constructor application really inhabits
        // the major premise before using its fields. A universe parameter can
        // be zero, so the premise's universe decides, not `is_prop` alone.
        if !k {
            let prefix: SmallVec<[V; 16]> =
                SmallVec::from_slice(&self.view().args(sp)[..major_index]);
            let expected = self.major_premise(n, levels, &prefix)?;
            let sort = self.value_type(expected)?;
            let level = self.value_sort_level(sort, expected)?;
            let positive = self.s.u.positive(level);
            if string_major && !positive {
                return Ok(None);
            }
            let inhabits = if positive {
                // Outside propositions it suffices that the constructor's
                // universe levels and parameters are the major premise's.
                self.constructor_of_family(ctor_induct, clevels, csp, ctor_params, expected)?
            } else {
                let actual = self.checked_type(major)?;
                self.same_family_instance(actual, expected)?
            };
            if !inhabits {
                return Err(self.fail_str("recursor constructor does not inhabit the major premise"));
            }
        }
        let rhs = match self.s.rules.get(&(n, rule.rhs, levels.0)) {
            Some(&v) => v,
            None => {
                let root = self.subst_root(n, levels)?;
                let v = self.eval(root, rule.rhs)?;
                if !self.in_region() {
                    self.s.rules.insert((n, rule.rhs, levels.0), v);
                }
                v
            }
        };
        let mut applied = SmallVec::<[V; 16]>::new();
        {
            let args = self.view().args(sp);
            let ctor_args = self.view().args(csp);
            applied.extend_from_slice(&args[..params + motives + minors]);
            applied.extend_from_slice(&ctor_args[ctor_args.len() - rule.nfields..]);
            applied.extend_from_slice(&args[major_index + 1..]);
        }
        self.apply_many(rhs, &applied).map(Some)
    }

    /// For a K-like recursor: the constructor its major premise's type forces.
    fn k_constructor(&mut self, induct: Name, params: usize, major: V) -> Result<Option<V>> {
        let ty = self.value_type(major)?;
        let ty = self.whnf(ty)?;
        let Val::Neutral(Head::Const(i, ls, _), sp) = self.view().val(ty) else {
            return Ok(None);
        };
        if i != induct || (self.view().spine_len(sp) as usize) < params {
            return Ok(None);
        }
        let Kind::Inductive { ref ctors, .. } = self.decl(i)?.kind else {
            return Ok(None);
        };
        let Some(&ctor) = ctors.first() else {
            return Ok(None);
        };
        let c = self.constant(ctor, ls);
        let type_args: SmallVec<[V; 8]> = SmallVec::from_slice(&self.view().args(sp)[..params]);
        let c = self.apply_many(c, &type_args)?;
        let ct = self.value_type(c)?;
        Ok(if self.conv_types(ct, ty)? {
            Some(c)
        } else {
            None
        })
    }

    /// Whether the term-storage level `l` over the universe parameters `params` is positive at
    /// every valuation once each parameter is replaced by the corresponding level of `levels`:
    /// `positive` of the substituted level, decided without building it. A list of another
    /// length substitutes nothing, so it decides `l` itself.
    fn positive_instance(&self, l: Level, params: &[Name], levels: List) -> bool {
        let args = self.view().levels(levels).to_vec();
        if params.len() != args.len() {
            return self.t.positive(l);
        }
        self.positive_under(l, params, &args)
    }

    /// `positive_instance` below a node of the term-storage level.
    fn positive_under(&self, l: Level, params: &[Name], args: &[Level]) -> bool {
        match self.t.u.levels[l as usize] {
            Univ::Zero => false,
            Univ::Succ(_) => true,
            Univ::Max(a, b) => self.positive_under(a, params, args) || self.positive_under(b, params, args),
            Univ::IMax(_, b) => self.positive_under(b, params, args),
            Univ::Param(p) => {
                let mut i = 0;
                while i < params.len() {
                    if params[i] == p {
                        return self.s.u.positive(args[i]);
                    }
                    i += 1;
                }
                false
            }
        }
    }

    /// A structure's major premise as its constructor applied to projections.
    /// For propositions, this expansion requires the two proof slots of `And`.
    fn structure_eta(&mut self, induct: Name, major: V, single_rule: bool) -> Result<V> {
        let Val::Neutral(major_head, _) = self.view().val(major) else {
            return Ok(major);
        };
        if !self.view().nonrec_structure(induct) {
            return Ok(major);
        }
        // A major that projects gets its type by full inference: its
        // projections' typing is then checked rather than assumed.
        let ty = if matches!(major_head, Head::Proj(..)) {
            self.checked_type(major)?
        } else {
            self.value_type(major)?
        };
        let ty = self.whnf(ty)?;
        let Val::Neutral(Head::Const(i, ls, _), sp) = self.view().val(ty) else {
            return Ok(major);
        };
        if i != induct {
            return Ok(major);
        }
        let is_prop = self.is_prop_type(ty)?;
        let declaration = self.decl(induct)?;
        let Kind::Inductive {
            params,
            ref ctors,
            result,
            ..
        } = declaration.kind
        else {
            return Ok(major);
        };
        // A data expansion needs the instance's result level to be positive, as con-leche's
        // eta needs a never-zero result sort: a level that can be zero can be a proposition.
        // A stored level that is identically zero is zero at every instance.
        if !is_prop && self.t.level_eq(result, 0) {
            return Ok(major);
        }
        if !is_prop && !self.t.positive(result) && !self.positive_instance(result, &declaration.params, ls) {
            return Ok(major);
        }
        let ctor = ctors[0];
        let constructor = self.decl(ctor)?;
        let Kind::Constructor { fields, params: ctor_params, induct: parent } = constructor.kind else {
            return Ok(major);
        };
        let sp_len = self.view().spine_len(sp) as usize;
        if sp_len < params {
            return Ok(major);
        }
        if is_prop
            && (!single_rule
                || self.known.and != Some(induct)
                || !self.t.level_eq(result, 0)
                || parent != induct
                || fields != 2
                || ctor_params != params
                || sp_len != params
                || self.view().levels(ls).len() != constructor.params.len()
                || !self.proof_only_structure(induct, ls, sp)?)
        {
            return Ok(major);
        }
        let c = self.constant(ctor, ls);
        let mut ctor_args = SmallVec::<[V; 16]>::with_capacity(add_arity(params, fields));
        ctor_args.extend_from_slice(&self.view().args(sp)[..params]);
        for f in 0..fields {
            let p = self.project(major, induct, f as u32)?;
            ctor_args.push(p);
        }
        self.apply_many(c, &ctor_args)
    }

    /// Proof irrelevance permits replacing a proof-only structure by its
    /// projections. Data fields in Prop cannot be projected.
    fn proof_only_structure(&mut self, induct: Name, ls: List, sp: u32) -> Result<bool> {
        let Kind::Inductive {
            params, ref ctors, ..
        } = self.decl(induct)?.kind
        else {
            return Ok(false);
        };
        let mut ty = self.const_type(ctors[0], ls)?;
        let start = self.s.spines[sp as usize].start as usize;
        for i in 0..params {
            let a = self.s.spine_args[start + i];
            let p = self.whnf(ty)?;
            if !self.view().is_pi(p) {
                return Ok(false);
            }
            ty = self.instantiate(p, a)?;
        }
        self.fields_are_proofs(ty)
    }

    /// Whether every binder of the telescope `ty` has a proposition as its type,
    /// ending in an inductive family application.
    fn fields_are_proofs(&mut self, ty: V) -> Result<bool> {
        let p = self.whnf(ty)?;
        if !self.view().is_pi(p) {
            return Ok(matches!(
                self.view().val(p),
                Val::Neutral(Head::Const(_, _, Class::Inductive), _)
            ));
        }
        let dom = self.lam_domain(p)?;
        if !self.is_prop_type(dom)? {
            return Ok(false);
        }
        self.under(dom, |en, x| {
            let body = en.instantiate(p, x)?;
            en.fields_are_proofs(body)
        })
    }

    /// The type of the major premise of recursor (or quotient eliminator) `n`
    /// applied to `prefix`.
    #[cold]
    fn major_function_expected(&mut self, n: Name, levels: List, args: &[V]) -> Fail {
        let head = Head::Const(n, levels, self.view().class(n));
        let value = if args.is_empty() {
            self.constant(n, levels)
        } else {
            self.neutral_apply_slice(head, 0, args)
        };
        self.diagnostic(DiagnosticKind::FunExpected {
            expr: DiagnosticExpr::Value(value),
            error: "function type expected".into(),
        })
    }

    fn major_premise(&mut self, n: Name, levels: List, prefix: &[V]) -> Result<V> {
        let mut ty = self.const_type(n, levels)?;
        for (position, &a) in prefix.iter().enumerate() {
            let p = self.whnf(ty)?;
            if !self.view().is_pi(p) {
                return Err(self.major_function_expected(n, levels, &prefix[..position]));
            }
            ty = self.instantiate(p, a)?;
        }
        let p = self.whnf(ty)?;
        if !self.view().is_pi(p) {
            return Err(self.major_function_expected(n, levels, prefix));
        }
        self.lam_domain(p)
    }

    /// Same family, universe instances, parameters and indices.
    /// Whether a constructor application with universe levels `levels` and
    /// spine `sp` is headed by `induct`'s constructor at the universe levels
    /// and parameters of the family application `expected`.
    fn constructor_of_family(
        &mut self,
        induct: Name,
        levels: List,
        sp: u32,
        params: usize,
        expected: V,
    ) -> Result<bool> {
        let expected = self.whnf(expected)?;
        let Val::Neutral(Head::Const(en, el, _), esp) = self.view().val(expected) else {
            return Ok(false);
        };
        if en != induct
            || (self.view().spine_len(esp) as usize) < params
            || !self.levels_eq(levels, el)
        {
            return Ok(false);
        }
        let (cs, es) = (
            self.s.spines[sp as usize].start as usize,
            self.s.spines[esp as usize].start as usize,
        );
        for i in 0..params {
            let (ca, ea) = (self.s.spine_args[cs + i], self.s.spine_args[es + i]);
            if !self.conv_types(ca, ea)? {
                return Ok(false);
            }
        }
        Ok(true)
    }
    fn same_family_instance(&mut self, actual: V, expected: V) -> Result<bool> {
        let actual = self.whnf(actual)?;
        let expected = self.whnf(expected)?;
        let (Val::Neutral(Head::Const(an, al, _), asp), Val::Neutral(Head::Const(en, el, _), esp)) =
            (self.view().val(actual), self.view().val(expected))
        else {
            return Ok(false);
        };
        if an != en
            || self.view().spine_len(asp) != self.view().spine_len(esp)
            || !self.levels_eq(al, el)
        {
            return Ok(false);
        }
        let (as_, es, len) = (
            self.s.spines[asp as usize].start as usize,
            self.s.spines[esp as usize].start as usize,
            self.s.spines[asp as usize].len as usize,
        );
        for i in 0..len {
            let (a, e) = (self.s.spine_args[as_ + i], self.s.spine_args[es + i]);
            if !self.conv_types(a, e)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// `Quot.lift` or `Quot.ind` `n` applied to spine `sp`, reduced when its major premise is a `Quot.mk` application of
    /// the eliminator's own package. An input can hold several quotient packages (an import root's copies beside a
    /// hidden original), and a `Quot.mk` of another is not the eliminator's major premise.
    fn quot(&mut self, n: Name, levels: List, sp: u32) -> Result<Option<V>> {
        let major_index = match self.view().class(n) {
            Class::QuotLift => 5,
            _ => 4,
        };
        let sp_len = self.view().spine_len(sp) as usize;
        if sp_len <= major_index {
            return Ok(None);
        }
        let major = self.view().args(sp)[major_index];
        let m = self.whnf(major)?;
        let Val::Neutral(Head::Const(mk, mlevels, Class::QuotMk), msp) = self.view().val(m) else {
            return Ok(None);
        };
        if self.view().spine_len(msp) != 3 {
            return Ok(None);
        }
        let level = self.view().levels(levels).first().copied();
        let inhabits = match level {
            Some(level) if self.s.u.positive(level) => {
                // Outside propositions it suffices that `Quot.mk` is of the eliminator's package and its universe
                // level, type and relation are the eliminator's.
                let family = self.view().quot_family(mk, 3, false);
                let same_package = family.is_some() && family == self.view().quot_family(n, major_index, true);
                let mk_level = self.view().levels(mlevels).first().copied();
                let (mtype, mrel) = {
                    let margs = self.view().args(msp);
                    (margs[0], margs[1])
                };
                let (arg0, arg1) = {
                    let args = self.view().args(sp);
                    (args[0], args[1])
                };
                let level_agrees = match mk_level {
                    Some(u) => self.level_eq(u, level),
                    None => false,
                };
                same_package && level_agrees && self.conv_types(mtype, arg0)? && self.conv_types(mrel, arg1)?
            }
            _ => {
                let prefix: SmallVec<[V; 8]> =
                    SmallVec::from_slice(&self.view().args(sp)[..major_index]);
                let expected = self.major_premise(n, levels, &prefix)?;
                let actual = self.checked_type(m)?;
                self.same_family_instance(actual, expected)?
            }
        };
        if !inhabits {
            return Err(self.fail_str("quotient constructor does not inhabit the major premise"));
        }
        let rep = self.view().args(msp)[2];
        let f = self.view().args(sp)[3];
        let mut applied = SmallVec::<[V; 8]>::with_capacity(1 + (sp_len - major_index - 1));
        applied.push(rep);
        applied.extend_from_slice(&self.view().args(sp)[major_index + 1..]);
        self.apply_many(f, &applied).map(Some)
    }

    // ------------------------------------------------------------ types of values

    fn const_type(&mut self, n: Name, levels: List) -> Result<V> {
        if let Some(&v) = self.s.const_types.get(&(n, levels)) {
            return Ok(v);
        }
        let d = self.decl(n)?;
        if d.params.len() != self.view().levels(levels).len() {
            let err = crate::error::universe_arity(
                self.env,
                n,
                d.params.len(),
                self.view().levels(levels).len(),
            );
            return Err(self.fail(err));
        }
        let root = self.subst_root(n, levels)?;
        let v = self.eval(root, d.ty)?;
        if !self.in_region() {
            self.s.const_types.insert((n, levels), v);
        }
        Ok(v)
    }

    fn head_type(&mut self, h: Head) -> Result<V> {
        match h {
            Head::Var(_, ty) => Ok(ty),
            Head::Local(id) => Ok(self.s.locals[id as usize].ty),
            Head::Let(_, ty) => Ok(ty),
            Head::Proj(n, i, s) => {
                let st = self.value_type(s)?;
                self.projection_type(s, st, n, i, false)
            }
            Head::Stuck(f) => self.value_type(f),
            Head::Const(n, levels, _) => self.const_type(n, levels),
        }
    }

    /// The type of a value, trusting its applications to be well typed.
    fn value_type(&mut self, v: V) -> Result<V> {
        match self.view().val(v) {
            Val::Unused => Err(self.fail_str("an unused argument was used")),
            Val::Sort(l) => {
                let l = self.s.u.succ(l);
                Ok(self.sort(l))
            }
            Val::Nat(i) => {
                if numeral_bytes(&self.s.nats[i as usize]) > self.config.nat_max_size {
                    return Err(self.oversized_nat());
                }
                let nat = self.known(self.known.nat, "Nat")?;
                Ok(self.named(nat, &[]))
            }
            Val::Str(_) => self.string_type(),
            Val::Pi(..) | Val::LamType(..) => {
                let l = self.type_level(v)?;
                Ok(self.sort(l))
            }
            Val::Lam(_, env, body) => {
                let dom = self.lam_domain(v)?;
                Ok(self.push(Val::LamType(dom, env, body)))
            }
            Val::Neutral(h, 0) if !matches!(h, Head::Proj(..)) => self.head_type(h),
            Val::Neutral(h, sp) => {
                if let Some(t) = self.lookup_type(v) {
                    return Ok(t);
                }
                let t = self.guarded(|en| en.spine_type(h, sp, false))?;
                self.insert_type(v, t);
                Ok(t)
            }
        }
    }

    /// The type of a neutral, walking its spine; with `check`, every argument's
    /// type is fully inferred and compared with the domain it meets.
    fn spine_type(&mut self, h: Head, sp: u32, check: bool) -> Result<V> {
        let t = if check {
            self.checked_head_type(h)?
        } else {
            self.head_type(h)?
        };
        let Spine { start, len } = self.s.spines[sp as usize];
        let start = start as usize;
        let len = len as usize;
        let mut ty = Ty::Value(t);
        for position in 0..len {
            let a = self.s.spine_args[start + position];
            let Some(pi) = self.ty_pi(ty)? else {
                let prefix_args: SmallVec<[V; 8]> =
                    SmallVec::from_slice(&self.s.spine_args[start..start + position + 1]);
                let prefix = self.neutral_apply_slice(h, 0, &prefix_args);
                return Err(self.diagnostic(DiagnosticKind::FunExpected {
                    expr: DiagnosticExpr::Value(prefix),
                    error: "function type expected".into(),
                }));
            };
            if check {
                let dom = self.pi_domain(pi)?;
                let at = self.checked_type(a)?;
                if !self.conv_types(dom, at)? {
                    let prefix_args: SmallVec<[V; 8]> =
                        SmallVec::from_slice(&self.s.spine_args[start..start + position + 1]);
                    let prefix = self.neutral_apply_slice(h, 0, &prefix_args);
                    return Err(self.diagnostic(DiagnosticKind::AppTypeMismatch {
                        app: DiagnosticExpr::Value(prefix),
                        fn_type: ty,
                        arg_type: at,
                    }));
                }
            }
            ty = self.pi_apply(pi, a)?;
        }
        self.ty_value(ty)
    }

    fn checked_head_type(&mut self, h: Head) -> Result<V> {
        match h {
            Head::Const(n, levels, _) => self.check_constant(n, levels)?,
            Head::Proj(n, i, s) => {
                let st = self.checked_type(s)?;
                return self.projection_type(s, st, n, i, true);
            }
            Head::Stuck(f) => return self.checked_type(f),
            Head::Var(..) | Head::Local(_) | Head::Let(..) => {}
        }
        self.head_type(h)
    }

    fn check_constant(&mut self, n: Name, levels: List) -> Result<()> {
        let d = self.decl(n)?;
        if d.params.len() != self.view().levels(levels).len() {
            let err = crate::error::universe_arity(
                self.env,
                n,
                d.params.len(),
                self.view().levels(levels).len(),
            );
            return Err(self.fail(err));
        }
        if d.unsafe_ && !self.unsafe_ {
            let msg = format!(
                "invalid declaration, it uses unsafe declaration '{}'",
                self.view().name(n)
            );
            return Err(self.fail(msg));
        }
        if d.partial && !self.unsafe_ {
            let msg = format!(
                "invalid declaration, safe declaration must not contain partial declaration '{}'",
                self.view().name(n)
            );
            return Err(self.fail(msg));
        }
        if self
            .view()
            .levels(levels)
            .iter()
            .any(|&l| !self.s.u.level_allowed(l, &self.params))
        {
            let level = *self.view().levels(levels).iter()
                .find(|&&l| !self.s.u.level_allowed(l, &self.params)).unwrap();
            let err =
                crate::error::undefined_universe(self.env, &self.s.u.levels, level, &self.params);
            return Err(self.fail(err));
        }
        Ok(())
    }

    /// The type of a value by full inference: what inferring its read-back
    /// term in checking mode would give.
    fn checked_type(&mut self, v: V) -> Result<V> {
        if let Some(t) = self.lookup_checked(pack(v.0, self.scope)) {
            return Ok(t);
        }
        let t = self.guarded(|en| match en.view().val(v) {
            Val::Unused => Err(en.fail_str("an unused argument was used")),
            Val::Sort(l) => {
                if !en.s.u.level_allowed(l, &en.params) {
                    let err = crate::error::undefined_universe(
                        en.env,
                        &en.s.u.levels,
                        l,
                        &en.params,
                    );
                    return Err(en.fail(err));
                }
                en.value_type(v)
            }
            Val::Nat(_) => en.value_type(v),
            Val::Str(_) => en.string_type(),
            Val::Lam(dom, env, body) => {
                let dt = en.infer(true, env, dom)?;
                en.source_sort_level(dt, env, dom)?;
                let dv = en.lam_domain(v)?;
                en.under(dv, |en, x| {
                    let inner = en.extend(env, x);
                    en.infer(true, inner, body)
                })?;
                Ok(en.push(Val::LamType(dv, env, body)))
            }
            Val::Pi(dom, env, body) => {
                let dt = en.infer(true, env, dom)?;
                let l1 = en.source_sort_level(dt, env, dom)?;
                let dv = en.lam_domain(v)?;
                let l2 = en.under(dv, |en, x| {
                    let inner = en.extend(env, x);
                    let bt = en.infer(true, inner, body)?;
                    en.source_sort_level(bt, inner, body)
                })?;
                let l = en.s.u.imax(l1, l2);
                Ok(en.sort(l))
            }
            Val::LamType(dom, ..) => {
                let dt = en.checked_type(dom)?;
                let l1 = en.value_sort_level(dt, dom)?;
                let l2 = en.under(dom, |en, x| {
                    let body = en.instantiate(v, x)?;
                    let bt = en.checked_type(body)?;
                    en.value_sort_level(bt, body)
                })?;
                let l = en.s.u.imax(l1, l2);
                Ok(en.sort(l))
            }
            Val::Neutral(h, sp) => en.spine_type(h, sp, true),
        })?;
        self.insert_checked(pack(v.0, self.scope), t);
        Ok(t)
    }

    #[cold]
    fn value_type_expected(&mut self, source: V) -> Fail {
        self.diagnostic(DiagnosticKind::TypeExpected {
            expr: DiagnosticExpr::Value(source),
        })
    }

    #[inline]
    fn value_sort_level(&mut self, ty: V, source: V) -> Result<Level> {
        match self.sort_level(ty) {
            Ok(level) => Ok(level),
            Err(Fail) => {
                if self.take_error_if_msg("type expected").is_some() {
                    return Err(self.value_type_expected(source));
                }
                Err(Fail)
            }
        }
    }

    #[inline]
    fn source_sort_level(&mut self, t: V, env: EnvId, source: Expr) -> Result<Level> {
        match self.sort_level(t) {
            Ok(level) => Ok(level),
            Err(Fail) => {
                if self.take_error_if_msg("type expected").is_some() {
                    return Err(self.diagnostic(DiagnosticKind::TypeExpected {
                        expr: DiagnosticExpr::Source(env, source),
                    }));
                }
                Err(Fail)
            }
        }
    }

    fn sort_level(&mut self, t: V) -> Result<Level> {
        let s = self.whnf(t)?;
        match self.view().val(s) {
            Val::Sort(l) => Ok(l),
            _ => Err(self.fail_str("type expected")),
        }
    }

    /// The universe level of type `ty`.
    fn type_level(&mut self, ty: V) -> Result<Level> {
        self.guarded(|en| {
            let ty = en.whnf(ty)?;
            match en.view().val(ty) {
                Val::Sort(l) => Ok(en.s.u.succ(l)),
                Val::Pi(..) | Val::LamType(..) => {
                    let dom = en.lam_domain(ty)?;
                    let l1 = en.type_level(dom)?;
                    let l2 = en.under(dom, |en, x| {
                        let body = en.instantiate(ty, x)?;
                        en.type_level(body)
                    })?;
                    Ok(en.s.u.imax(l1, l2))
                }
                Val::Neutral(..) => {
                    let s = en.value_type(ty)?;
                    en.value_sort_level(s, ty)
                }
                _ => Err(en.value_type_expected(ty)),
            }
        })
    }

    /// Whether type `ty` is a proposition.
    fn is_prop_type(&mut self, ty: V) -> Result<bool> {
        let ty = self.whnf(ty)?;
        if let Some(r) = self.lookup_prop(ty) {
            return Ok(r);
        }
        let r = self.guarded(|en| match en.view().val(ty) {
            Val::Sort(_) => Ok(false),
            Val::Pi(..) | Val::LamType(..) => {
                let dom = en.lam_domain(ty)?;
                en.under(dom, |en, x| {
                    let body = en.instantiate(ty, x)?;
                    en.is_prop_type(body)
                })
            }
            Val::Neutral(..) => {
                let s = en.value_type(ty)?;
                let l = en.value_sort_level(s, ty)?;
                Ok(en.level_eq(l, 0))
            }
            _ => Err(en.value_type_expected(ty)),
        })?;
        self.insert_prop(ty, r);
        Ok(r)
    }

    #[cold]
    fn projection_error(&mut self, s: V, n: Name, i: u32, message: &str) -> Fail {
        self.diagnostic(DiagnosticKind::InvalidProj {
            expr: DiagnosticExpr::Projection(s, n, i),
            error: message.into(),
        })
    }

    fn projection_type(&mut self, s: V, st: V, n: Name, i: u32, check: bool) -> Result<V> {
        let st = self.whnf(st)?;
        let Val::Neutral(Head::Const(sn, ls, _), sp) = self.view().val(st) else {
            return Err(self.projection_error(s, n, i, "projection from non-structure"));
        };
        if sn != n {
            return Err(self.projection_error(s, n, i, "projection structure name mismatch"));
        }
        let d = self.decl(n)?;
        if check {
            if d.unsafe_ && !self.unsafe_ {
                let msg = format!(
                    "invalid declaration, it uses unsafe declaration '{}'",
                    self.view().name(n)
                );
                return Err(self.fail(msg));
            }
            if d.partial && !self.unsafe_ {
                let msg = format!(
                    "invalid declaration, safe declaration must not contain partial declaration '{}'",
                    self.view().name(n)
                );
                return Err(self.fail(msg));
            }
        }
        let Kind::Inductive {
            params,
            indices,
            ref ctors,
            result,
            ..
        } = d.kind
        else {
            return Err(self.projection_error(s, n, i, "projection from non-inductive"));
        };
        if indices != 0 {
            return Err(self.projection_error(s, n, i, "projection from an indexed family"));
        }
        if ctors.len() != 1 || self.view().spine_len(sp) as usize != params {
            return Err(self.projection_error(s, n, i, "invalid structure projection"));
        }
        // An owner declared in `Prop` projects as a proposition at every
        // instance; otherwise the instance's own sort decides.
        let prop = check && (self.t.level_eq(result, 0) || self.is_prop_type(st)?);
        let mut ty = Ty::Value(self.const_type(ctors[0], ls)?);
        let start = self.s.spines[sp as usize].start as usize;
        for idx in 0..params {
            let a = self.s.spine_args[start + idx];
            let Some(pi) = self.ty_pi(ty)? else {
                return Err(self.projection_error(s, n, i, "invalid structure projection"));
            };
            ty = self.pi_apply(pi, a)?;
        }
        for f in 0..i {
            let Some(pi) = self.ty_pi(ty)? else {
                return Err(self.projection_error(s, n, i, "invalid structure projection"));
            };
            let field = if self.pi_uses_binder(pi) {
                if prop {
                    let dom = self.pi_domain(pi)?;
                    if !self.is_prop_type(dom)? {
                        return Err(self.projection_error(
                            s,
                            n,
                            i,
                            "projection depends on data in Prop",
                        ));
                    }
                }
                self.project(s, n, f)?
            } else {
                UNUSED
            };
            ty = self.pi_apply(pi, field)?;
        }
        let Some(pi) = self.ty_pi(ty)? else {
            return Err(self.projection_error(s, n, i, "invalid structure projection"));
        };
        let r = self.pi_domain(pi)?;
        if prop && !self.is_prop_type(r)? {
            return Err(self.projection_error(s, n, i, "data projection out of Prop"));
        }
        Ok(r)
    }

    /// Whether a Pi's (or lambda type's) body certainly does not mention its
    /// bound variable.
    fn binds_unused(&mut self, p: V) -> bool {
        match self.view().val(p) {
            Val::Pi(_, _, body) | Val::LamType(_, _, body) => self.view().mask(body) & 1 == 0,
            _ => false,
        }
    }

    // ------------------------------------------------------------ inference

    /// Infer the type of term `e` under `env`; with `check`,
    /// fully check it.
    fn infer(&mut self, check: bool, env: EnvId, e: Expr) -> Result<V> {
        #[cfg(debug_assertions)]
        debug_assert!((e as usize) < self.frozen_len);
        let p = self.view().packed(e);
        match p.kind() {
            PackedKind::Bound => {
                let i = p.unary();
                let v = self.lookup(env, i)?;
                if check {
                    if let Val::Neutral(Head::Var(_, ty) | Head::Let(_, ty), 0) = self.view().val(v) {
                        return Ok(ty);
                    }
                    self.checked_type(v)
                } else {
                    self.value_type(v)
                }
            }
            PackedKind::Free => {
                let i = p.unary();
                let v = self.local(i)?;
                self.value_type(v)
            }
            PackedKind::Sort => {
                let l = p.unary();
                let l = self.import_level(l);
                let l = self.subst_level(env, l);
                if check && !self.s.u.level_allowed(l, &self.params) {
                    let err = crate::error::undefined_universe(
                        self.env,
                        &self.s.u.levels,
                        l,
                        &self.params,
                    );
                    return Err(self.fail(err));
                }
                let l = self.s.u.succ(l);
                Ok(self.sort(l))
            }
            PackedKind::Const => {
                let (n, mono) = (p.unary(), p.const_empty_levels());
                let key = pack(if mono { NONE } else { self.s.envs[env.0 as usize].subst }, e);
                if let Some((t, levels, checked)) = self.s.const_infer.get(key) {
                    if check && checked != self.scope {
                        self.check_constant(n, levels)?;
                        if !self.in_region() {
                            self.s.const_infer.insert(key, (t, levels, self.scope));
                        }
                    }
                    return Ok(t);
                }
                let levels = if mono {
                    List(0)
                } else {
                    let levels = self.const_levels(e);
                    self.subst_list(env, levels)
                };
                if check {
                    self.check_constant(n, levels)?;
                }
                let t = self.const_type(n, levels)?;
                if (e as usize) < self.t.base_node_len() {
                    let checked = if check { self.scope } else { 0 };
                    if !self.in_region() {
                        self.s.const_infer.insert(key, (t, levels, checked));
                    }
                }
                Ok(t)
            }
            PackedKind::Nat => {
                if numeral_bytes(self.t.nat_literal_at(p.unary())) > self.config.nat_max_size {
                    return Err(self.oversized_nat());
                }
                let nat = self.known(self.known.nat, "Nat")?;
                Ok(self.named(nat, &[]))
            }
            PackedKind::Str => self.string_type(),
            _ => {
                let meta = p.meta();
                self.heartbeat()?;
                let cacheable = !meta.has_free();
                let closed = meta.short_bound() == 0;
                if !cacheable && check && closed {
                    let root = self.view().root_of(env);
                    let key = pack(root.0, e);
                    if let Some(t) = self.local_infer.get(key) {
                        return Ok(t);
                    }
                    let t = self.guarded(|en| en.infer_compound(true, root, e, p))?;
                    if !self.in_region() {
                        self.local_infer.insert(key, t);
                    }
                    return Ok(t);
                }
                // Safe checks of closed, monomorphic terms can share a scope.
                // Unsafe checks use their own scope, even for these terms.
                let scope = if !check {
                    0
                } else if !self.unsafe_ && closed && !meta.polymorphic() {
                    ANY_SCOPE
                } else {
                    self.scope
                };
                if !cacheable {
                    return self.guarded(|en| en.infer_compound(check, env, e, p));
                }
                let key = self.fast_key_env_inline(env, e, meta)?;
                if let Some((t, s)) = self.lookup_infer(pack(key.0, e))
                    && (!check || s == scope)
                {
                    return Ok(t);
                }
                let t = self.guarded(|en| en.infer_compound(check, key, e, p))?;
                self.insert_infer(pack(key.0, e), (t, scope));
                Ok(t)
            }
        }
    }

    fn infer_compound(&mut self, check: bool, env: EnvId, e: Expr, p: PackedNode) -> Result<V> {
        match p.kind() {
            PackedKind::App => {
                let (first_f, first_a) = p.binary();
                let (mut buf, mut spill) = ([0; SPINE], Vec::new());
                buf[0] = first_a;
                let (mut head, mut hp, mut args) =
                    self.view().peel_apps_from(first_f, 1, &mut buf, &mut spill);
                // Lean's type checker descends through the function of each application. The
                // engine peels that spine iteratively, so charge its depth before checking it.
                if self.depth.saturating_add(u32::try_from(args.len()).unwrap_or(u32::MAX)) > self.depth_limit {
                    return Err(self.fail_depth_limit());
                }
                let mut head_env = env;
                let mut args_len = args.len();
                if !check {
                    while args_len > 0 {
                        if hp.kind() != PackedKind::Lam {
                            break;
                        }
                        let (dom, body) = hp.binary();
                        let arg = args[args_len - 1];
                        let _ = self.eval(head_env, dom)?;
                        let av = if self.view().mask(body) & 1 != 0 {
                            self.eval(env, arg)?
                        } else {
                            UNUSED
                        };
                        head_env = self.extend(head_env, av);
                        head = body;
                        hp = self.view().packed(head);
                        args_len -= 1;
                    }
                    args = &args[..args_len];
                    if args.is_empty() {
                        return self.infer(false, head_env, head);
                    }
                } else if args.len() == 1 && hp.kind() == PackedKind::Lam {
                    let (dom, body) = hp.binary();
                    // Direct checking of a single beta-redex `(fun x : dom => body) arg`:
                    // checks `dom`, checks `body` under fresh `x : dom`, and checks `arg : dom`.
                    // When the inferred body type `bt` is closed, it cannot mention `x`, so
                    // return `bt` directly without building `Val::LamType` or re-inferring `body`.
                    let dt = self.infer(true, env, dom)?;
                    self.source_sort_level(dt, env, dom)?;
                    let dv = self.eval(env, dom)?;
                    let bt = match self.under(dv, |en, x| {
                        let inner = en.extend(env, x);
                        en.infer(true, inner, body)
                    }) {
                        Ok(bt) => bt,
                        Err(Fail) => return Err(self.source_binder(head)),
                    };
                    let a = args[0];
                    let previous = self.eager;
                    self.eager |= self.view().is_eager_argument(a);
                    let r = match self.infer(true, env, a) {
                        Ok(at) => self.conv_types(dv, at),
                        Err(err) => Err(err),
                    };
                    self.eager = previous;
                    if !r? {
                        let at = self.infer(true, env, a)?;
                        let fn_type = Ty::Value(self.push(Val::LamType(dv, env, body)));
                        return Err(self.diagnostic(DiagnosticKind::Mismatch(Mismatch {
                            e,
                            a,
                            dom: dv,
                            at,
                            fn_type,
                            env,
                            remaining: 0,
                        })));
                    }
                    if self.closed(bt) {
                        return Ok(bt);
                    }
                    let av = if self.view().mask(body) & 1 != 0 {
                        self.eval(env, a)?
                    } else {
                        UNUSED
                    };
                    let inner = self.extend(env, av);
                    return self.infer(false, inner, body);
                }
                let mut t = Ty::Value(self.infer(check, head_env, head)?);
                let mut idx = args.len();
                while idx > 0 {
                    let Some(pi) = self.ty_pi(t)? else {
                        let mut function = e;
                        for _ in 0..idx - 1 {
                            let fp = self.view().packed(function);
                            if fp.kind() == PackedKind::App {
                                function = fp.binary().0;
                            }
                        }
                        return Err(self.diagnostic(DiagnosticKind::FunExpected {
                            expr: DiagnosticExpr::Source(env, function),
                            error: "function type expected".into(),
                        }));
                    };
                    match pi {
                        Pi::Value(p) => {
                            idx -= 1;
                            let a = args[idx];
                            if check {
                                let dom = self.lam_domain(p)?;
                                self.check_argument(e, env, a, dom, t, idx)?;
                            }
                            let av = if !self.binds_unused(p) {
                                self.eval(env, a)?
                            } else {
                                UNUSED
                            };
                            t = Ty::Value(self.instantiate(p, av)?);
                        }
                        Pi::Term(..) | Pi::Closure(..) => {
                            let (mut pi_env, mut dom, mut body, mut cur_pi_expr) = match pi {
                                Pi::Term(pe_env, d, b) => (
                                    pe_env,
                                    d,
                                    b,
                                    match t {
                                        Ty::Term(_, pe) => Some(pe),
                                        Ty::Value(_) => None,
                                    },
                                ),
                                Pi::Closure(_, pe_env, b) => (pe_env, 0, b, None),
                                Pi::Value(_) => unreachable!(),
                            };
                            if idx == 1 {
                                let a = args[0];
                                if check {
                                    let dom_v = self.pi_domain(pi)?;
                                    self.check_argument(e, env, a, dom_v, t, 0)?;
                                }
                                let bp = self.view().packed(body);
                                if bp.meta().short_bound() == 0 {
                                    return self.eval(self.view().root_of(pi_env), body);
                                }
                                let av = if self.view().mask(body) & 1 != 0 {
                                    self.eval(env, a)?
                                } else {
                                    UNUSED
                                };
                                return self.eval_under_args(pi_env, &[av], body);
                            }
                            let mut pushed = [UNUSED; SPINE];
                            let mut n = 0usize;
                            loop {
                                idx -= 1;
                                let a = args[idx];
                                if check {
                                    let dom_v = if n == 0 {
                                        match pi {
                                            Pi::Closure(p, ..) if cur_pi_expr.is_none() => {
                                                self.lam_domain(p)?
                                            }
                                            _ => self.eval(pi_env, dom)?,
                                        }
                                    } else {
                                        self.eval_under_args_mut(
                                            &mut pi_env,
                                            &pushed,
                                            &mut n,
                                            dom,
                                        )?
                                    };
                                    let previous = self.eager;
                                    self.eager |= self.view().is_eager_argument(a);
                                    let r = match self.infer(true, env, a) {
                                        Ok(at) => self.conv_types(dom_v, at),
                                        Err(err) => Err(err),
                                    };
                                    self.eager = previous;
                                    if !r? {
                                        let fn_type = if let Some(pe) = cur_pi_expr {
                                            let mut fe = pi_env;
                                            for &v in &pushed[..n] {
                                                fe = self.extend(fe, v);
                                            }
                                            Ty::Term(fe, pe)
                                        } else {
                                            t
                                        };
                                        let at = self.infer(true, env, a)?;
                                        return Err(self.diagnostic(DiagnosticKind::Mismatch(
                                            Mismatch {
                                                e,
                                                a,
                                                dom: dom_v,
                                                at,
                                                fn_type,
                                                env,
                                                remaining: idx,
                                            },
                                        )));
                                    }
                                }
                                let bp = self.view().packed(body);
                                if bp.meta().short_bound() == 0 {
                                    pi_env = self.view().root_of(pi_env);
                                    n = 0;
                                } else {
                                    let av = if self.view().mask(body) & 1 != 0 {
                                        self.eval(env, a)?
                                    } else {
                                        UNUSED
                                    };
                                    if n == SPINE {
                                        for &v in &pushed {
                                            pi_env = self.extend(pi_env, v);
                                        }
                                        n = 0;
                                    }
                                    pushed[n] = av;
                                    n += 1;
                                }
                                if idx > 0 && bp.kind() == PackedKind::Pi {
                                    cur_pi_expr = Some(body);
                                    let (nd, nb) = bp.binary();
                                    dom = nd;
                                    body = nb;
                                    continue;
                                }
                                t = if n == 0 {
                                    Ty::Term(pi_env, body)
                                } else {
                                    Ty::Value(self.eval_under_args(pi_env, &pushed[..n], body)?)
                                };
                                break;
                            }
                        }
                    }
                }
                self.ty_value(t)
            }
            PackedKind::Lam => {
                let (dom, body) = p.binary();
                if check {
                    let dt = self.infer(true, env, dom)?;
                    self.source_sort_level(dt, env, dom)?;
                }
                let dv = self.eval(env, dom)?;
                if check {
                    let result = self.under(dv, |en, x| {
                        let inner = en.extend(env, x);
                        en.infer(true, inner, body)
                    });
                    if result.is_err() {
                        return Err(self.source_binder(e));
                    }
                }
                Ok(self.push(Val::LamType(dv, env, body)))
            }
            PackedKind::Pi => {
                let (dom, body) = p.binary();
                let dt = self.infer(check, env, dom)?;
                let l1 = self.source_sort_level(dt, env, dom)?;
                let dv = self.eval(env, dom)?;
                let l2 = match self.under(dv, |en, x| {
                    let inner = en.extend(env, x);
                    let bt = en.infer(check, inner, body)?;
                    en.source_sort_level(bt, inner, body)
                }) {
                    Ok(l2) => l2,
                    Err(Fail) => return Err(self.source_binder(e)),
                };
                let l = self.s.u.imax(l1, l2);
                Ok(self.sort(l))
            }
            PackedKind::Let => {
                let ty = p.unary();
                let [value, body] = self.view().extra(p.extra_index());
                let let_ty = if check {
                    let tt = self.infer(true, env, ty)?;
                    self.source_sort_level(tt, env, ty)?;
                    let vt = self.infer(true, env, value)?;
                    let tv = self.eval(env, ty)?;
                    if !self.conv_types(tv, vt)? {
                        return Err(self.diagnostic(DiagnosticKind::LetTypeMismatch {
                            binder: e,
                            given_type: vt,
                            expected_type: tv,
                        }));
                    }
                    Some(tv)
                } else {
                    None
                };
                let v = self.eval(env, value)?;
                let bound = match let_ty {
                    Some(tv) => self.neutral_apply_head(Head::Let(v, tv), &[]),
                    None => v,
                };
                let inner = self.extend(env, bound);
                self.infer(check, inner, body)
            }
            PackedKind::Proj => {
                let s = p.unary();
                let [n, i] = self.view().extra(p.extra_index());
                let st = self.infer(check, env, s)?;
                let sv = self.eval(env, s)?;
                match self.projection_type(sv, st, n, i, check) {
                    Ok(v) => Ok(v),
                    Err(Fail) => {
                        self.replace_invalid_proj(env, e);
                        Err(Fail)
                    }
                }
            }
            _ => unreachable!("infer_compound of a leaf"),
        }
    }

    /// Check argument `a` of application `e` against domain `dom`.
    fn check_argument(
        &mut self,
        e: Expr,
        env: EnvId,
        a: Expr,
        dom: V,
        fn_type: Ty,
        remaining: usize,
    ) -> Result<()> {
        let previous = self.eager;
        self.eager |= self.view().is_eager_argument(a);
        let r = match self.infer(true, env, a) {
            Ok(at) => self.conv_types(dom, at),
            Err(e) => Err(e),
        };
        self.eager = previous;
        if r? {
            return Ok(());
        }
        let at = self.infer(true, env, a)?;
        Err(self.diagnostic(DiagnosticKind::Mismatch(Mismatch {
            e,
            a,
            dom,
            at,
            fn_type,
            env,
            remaining,
        })))
    }

    // ------------------------------------------------------------ conversion

    /// Definitional equality of two types (or two terms of a common type).
    fn conv_types(&mut self, x: V, y: V) -> Result<bool> {
        if x == y {
            return Ok(true);
        }
        self.conv(x, y)
    }

    /// Conversion iterates over steps that replace the compared pair by an
    /// equivalent one (unfolding, reduction, proof irrelevance), so the
    /// native stack does not grow with the length of a reduction sequence.
    /// Every pair visited this way has the same verdict and is cached with it.
    fn conv(&mut self, x: V, y: V) -> Result<bool> {
        let mut owned = false;
        let mut visited = SmallVec::<[u64; 4]>::new();
        let eager = usize::from(self.eager);
        let res = self.conv_inner(x, y, eager, &mut owned, &mut visited);
        if owned {
            return self.exit_conv_region(res, &visited, eager);
        }
        let verdict = res?;
        for key in visited {
            self.insert_conv_verdict(eager, key, verdict);
        }
        Ok(verdict)
    }

    fn conv_inner(
        &mut self,
        mut x: V,
        mut y: V,
        eager: usize,
        owned: &mut bool,
        visited: &mut SmallVec<[u64; 4]>,
    ) -> Result<bool> {
        let loop_entry_vals = self.s.vals.len();
        let mut unfolded = false;
        loop {
            if x == y || self.same_closure(x, y)? {
                return Ok(true);
            }
            self.charge_probe()?;
            if *owned && self.region_should_checkpoint() {
                let mark = self.active_vals_mark();
                let mut prefix = SmallVec::new();
                for &k in &*visited {
                    if ((k >> 32) as u32) < mark && (k as u32) < mark {
                        prefix.push(k);
                    }
                }
                *visited = prefix;
                let remapped = self.checkpoint_region(&[x, y]);
                x = remapped[0];
                y = remapped[1];
            }
            let key = if x < y {
                pack(x.0, y.0)
            } else {
                pack(y.0, x.0)
            };
            if self.is_equal(eager, key) {
                return Ok(true);
            }
            if self.is_unequal(eager, key) {
                return Ok(false);
            }
            if visited.len() < CONV_VISITED_LIMIT {
                visited.push(key);
            }
            let (a, b) = match self.guarded(|en| en.conv_step(x, y, unfolded))? {
                Step::Done(r) => return Ok(r),
                Step::Next(a, b) => (a, b),
                Step::Unfolded(a, b) => {
                    unfolded = true;
                    (a, b)
                }
            };
            (x, y) = (a, b);
            if self.s.vals.len() >= self.region_at
                && self.region.is_none()
                && self.maybe_open_region(loop_entry_vals)
            {
                *owned = true;
            }
        }
    }

    /// Two closures of the same terms whose environments give the variables
    /// those terms mention the same values.
    fn same_closure(&mut self, x: V, y: V) -> Result<bool> {
        let ((d1, e1, b1), (d2, e2, b2)) = match (self.view().val(x), self.view().val(y)) {
            (Val::Lam(a, e, b), Val::Lam(c, f, d)) | (Val::Pi(a, e, b), Val::Pi(c, f, d)) => {
                ((a, e, b), (c, f, d))
            }
            _ => return Ok(false),
        };
        if d1 != d2 || b1 != b2 {
            return Ok(false);
        }
        if e1 == e2 {
            return Ok(true);
        }
        if self.s.envs[e1.0 as usize].subst != self.s.envs[e2.0 as usize].subst {
            return Ok(false);
        }
        let (md, mb) = (self.view().mask(d1), self.view().mask(b1));
        if md == ALL_VARIABLES || mb == ALL_VARIABLES {
            return Ok(false);
        }
        match self.view().env_agree(e1, e2, md | (mb >> 1)) {
            Ok(yes) => Ok(yes),
            Err(err) => Err(self.fail_lookup(err)),
        }
    }

    /// Match stock `whnf_core(..., cheap_proj = true)`'s lookup of opaque
    /// constant heads under a demanded projection.
    #[cold]
    #[inline(never)]
    fn check_proj_opaque(&mut self, v: V) -> Result<()> {
        let Val::Neutral(Head::Proj(_, _, mut s), _) = self.view().val(v) else {
            return Ok(());
        };
        while let Val::Neutral(Head::Proj(_, _, next), _) = self.view().val(s) {
            s = next;
        }
        if let Val::Neutral(Head::Const(c, _, Class::Opaque), _) = self.view().val(s) {
            self.decl(c)?;
        }
        Ok(())
    }

    /// Whether `x` and `y` are identical unapplied opaque constants (or identical
    /// projections over them), which `constant()` does not intern when undeclared.
    fn same_opaque_atom(&mut self, mut x: V, mut y: V) -> bool {
        loop {
            if x == y {
                return true;
            }
            match (self.view().val(x), self.view().val(y)) {
                (Val::Neutral(Head::Proj(nx, ix, sx), 0), Val::Neutral(Head::Proj(ny, iy, sy), 0))
                    if nx == ny && ix == iy =>
                {
                    x = sx;
                    y = sy;
                }
                (
                    Val::Neutral(Head::Const(_, _, Class::Opaque), 0),
                    Val::Neutral(Head::Const(_, _, Class::Opaque), 0),
                ) => return self.same_head(x, y),
                _ => return false,
            }
        }
    }

    #[cold]
    #[inline(never)]
    fn infer_for_conv(&mut self, x: V) -> Result<()> {
        let _ = self.value_type(x)?;
        Ok(())
    }

    /// Entry-level checks matching stock `is_def_eq_core_intern` (`quick_is_def_eq`,
    /// opaque projection head lookup, and one left-side type inference before delta
    /// reduction), while keeping recursive conversion fast on checked terms.
    fn conv_entry(&mut self, mut x: V, mut y: V) -> Result<bool> {
        loop {
            if x == y || self.same_closure(x, y)? {
                return Ok(true);
            }
            if matches!(self.view().val(x), Val::Neutral(Head::Local(_) | Head::Let(..), _))
                && self.view().reducible(self.context, x)
                && let Some(r) = self.step(x, false)?
            {
                x = r;
                continue;
            }
            if matches!(self.view().val(y), Val::Neutral(Head::Local(_) | Head::Let(..), _))
                && self.view().reducible(self.context, y)
                && let Some(r) = self.step(y, false)?
            {
                y = r;
                continue;
            }
            break;
        }
        if self.same_opaque_atom(x, y) {
            return self.conv(x, y);
        }
        self.check_proj_opaque(x)?;
        self.check_proj_opaque(y)?;
        let cheap = matches!(
            (self.view().val(x), self.view().val(y)),
            (Val::Sort(_), Val::Sort(_))
                | (Val::Nat(_), Val::Nat(_))
                | (Val::Str(_), Val::Str(_))
                | (Val::Lam(..), Val::Lam(..))
        ) || (self.view().is_pi(x) && self.view().is_pi(y))
            || (self.view().has_nat_predecessor(x) && self.view().has_nat_predecessor(y))
            || (self.view().nat_zero(x) && self.view().nat_zero(y));
        if !cheap && !self.view().is_type_or_literal(x) && self.static_proof(x)? != Some(false) {
            self.infer_for_conv(x)?;
        }
        self.conv(x, y)
    }

    fn conv_step(&mut self, x: V, y: V, unfolded: bool) -> Result<Step> {
        match (self.view().val(x), self.view().val(y)) {
            (Val::Sort(a), Val::Sort(b)) => return Ok(Step::Done(self.level_eq(a, b))),
            (Val::Nat(a), Val::Nat(b)) => {
                return Ok(Step::Done(
                    self.s.nats[a as usize] == self.s.nats[b as usize],
                ));
            }
            (Val::Str(a), Val::Str(b)) => {
                return Ok(Step::Done(
                    self.view().str_literal(a) == self.view().str_literal(b),
                ));
            }
            (Val::Lam(..), Val::Lam(..)) => return self.conv_lambdas(x, y).map(Step::Done),
            _ => {}
        }
        if self.view().is_pi(x) && self.view().is_pi(y) {
            return self.conv_pis(x, y).map(Step::Done);
        }
        // `succ a =?= n+1` compares `a =?= n` once; a literal is never
        // unfolded further here.
        if self.view().has_nat_predecessor(x) && self.view().has_nat_predecessor(y) {
            let (px, py) = (self.nat_predecessor(x), self.nat_predecessor(y));
            return Ok(Step::Next(px, py));
        }
        if self.view().nat_zero(x) && self.view().nat_zero(y) {
            return Ok(Step::Done(true));
        }
        let neutrals =
            matches!(self.view().val(x), Val::Neutral(..)) && matches!(self.view().val(y), Val::Neutral(..));
        if neutrals
            && !self.view().reducible(self.context, x)
            && !matches!(self.view().val(x), Val::Neutral(Head::Stuck(_), _))
        {
            if self.same_head(x, y) && self.conv_spines(x, y)? {
                return Ok(Step::Done(true));
            }
            if let (
                Val::Neutral(Head::Proj(nx, ix, sx), spx),
                Val::Neutral(Head::Proj(ny, iy, sy), spy),
            ) = (self.view().val(x), self.view().val(y))
                && nx == ny
                && ix == iy
                && sx != sy
                && self.view().spine_len(spx) == self.view().spine_len(spy)
                && self.conv(sx, sy)?
                && self.conv_spines(x, y)?
            {
                return Ok(Step::Done(true));
            }
        }
        if self.view().reducible(self.context, x) || self.view().reducible(self.context, y) {
            return self.conv_delta(x, y, unfolded);
        }
        self.conv_cold(x, y, unfolded)
    }

    /// The predecessor of a value `has_nat_predecessor` holds of.
    fn nat_predecessor(&mut self, v: V) -> V {
        match self.view().val(v) {
            Val::Nat(i) => {
                let n = &*self.s.nats[i as usize] - BigUint::one();
                self.nat(n)
            }
            Val::Neutral(_, sp) => self.view().args(sp)[0],
            _ => unreachable!("predecessor of a value without one"),
        }
    }

    /// Whether levels `a` and `b` are equivalent, decided once per pair.
    fn level_eq(&mut self, a: Level, b: Level) -> bool {
        if a == b {
            return true;
        }
        let key = (a.min(b), a.max(b));
        if let Some(&r) = self.s.level_eqs.get(&key) {
            return r;
        }
        let r = self.s.u.level_eq(a, b);
        self.s.level_eqs.insert(key, r);
        r
    }

    fn levels_eq(&mut self, a: List, b: List) -> bool {
        if a == b {
            return true;
        }
        let n = self.view().levels(a).len();
        if n != self.view().levels(b).len() {
            return false;
        }
        for i in 0..n {
            let (u, v) = (self.view().levels(a)[i], self.view().levels(b)[i]);
            if !self.level_eq(u, v) {
                return false;
            }
        }
        true
    }

    #[inline(always)]
    fn same_head(&mut self, x: V, y: V) -> bool {
        let (Val::Neutral(hx, _), Val::Neutral(hy, _)) = (self.view().val(x), self.view().val(y)) else {
            return false;
        };
        match (hx, hy) {
            (Head::Const(a, la, _), Head::Const(b, lb, _)) => a == b && self.levels_eq(la, lb),
            (Head::Var(a, ta), Head::Var(b, tb)) => a == b && ta == tb,
            (Head::Local(a), Head::Local(b)) => a == b,
            (Head::Let(va, ta), Head::Let(vb, tb)) => va == vb && ta == tb,
            (Head::Proj(na, ia, sa), Head::Proj(nb, ib, sb)) => na == nb && ia == ib && sa == sb,
            (Head::Stuck(a), Head::Stuck(b)) => a == b,
            (Head::Const(..), _)
            | (Head::Var(..), _)
            | (Head::Local(_), _)
            | (Head::Let(..), _)
            | (Head::Proj(..), _)
            | (Head::Stuck(_), _) => false,
        }
    }

    /// Two applications differing only at binders absent from the exposed
    /// definition and its residual type need no argument reductions.
    fn absent_pair(&mut self, x: V, y: V) -> bool {
        let (Val::Neutral(Head::Const(n, _, Class::Definition), sx), Val::Neutral(_, sy)) =
            (self.view().val(x), self.view().val(y)) else {
            return false;
        };
        if self.view().spine_len(sx) > 64 || self.view().spine_len(sx) != self.view().spine_len(sy)
            || !self.same_head(x, y)
        {
            return false;
        }
        let absent = self.absent_arguments(n);
        let mut i = 0;
        while i < self.view().args(sx).len() {
            if (i >= 64 || (absent >> i) & 1 == 0) && self.view().args(sx)[i] != self.view().args(sy)[i] {
                return false;
            }
            i += 1;
        }
        true
    }

    /// Follow the single outstanding argument of equally headed applications.
    /// A miss leaves the ordinary argument comparison available.
    fn congruent_chain(&mut self, mut x: V, mut y: V) -> bool {
        // Every descent goes to an older value, so the value count bounds the walk.
        let mut fuel = self.s.vals.len();
        while x != y {
            if fuel == 0 {
                return false;
            }
            fuel -= 1;
            let (Val::Neutral(_, sx), Val::Neutral(_, sy)) = (self.view().val(x), self.view().val(y)) else {
                return false;
            };
            if !self.same_head(x, y) || self.view().spine_len(sx) != self.view().spine_len(sy) {
                return false;
            }
            let mut next = None;
            let mut i = 0;
            while i < self.view().args(sx).len() {
                let a = self.view().args(sx)[i];
                let b = self.view().args(sy)[i];
                if a != b && !self.absent_pair(a, b) {
                    if next.is_some() {
                        return false;
                    }
                    next = Some((a, b));
                }
                i += 1;
            }
            let Some((a, b)) = next else { return true };
            x = a;
            y = b;
        }
        true
    }

    /// Whether `x` and `y` are equal by structure, comparing at most `budget`
    /// pairs: known equal, or equal heads with congruent spines, closures with
    /// congruent domains and bodies, equal sorts and literals. Nothing is
    /// reduced.
    fn congruent(&mut self, x: V, y: V, budget: &mut u32) -> Result<bool> {
        if x == y {
            return Ok(true);
        }
        if *budget == 0 {
            return Ok(false);
        }
        *budget -= 1;
        let key = if x < y {
            pack(x.0, y.0)
        } else {
            pack(y.0, x.0)
        };
        let eager = usize::from(self.eager);
        if self.is_equal(eager, key) || self.same_closure(x, y)? {
            return Ok(true);
        }
        if self.is_incongruent(eager, key) {
            return Ok(false);
        }
        let r = self.congruent_step(x, y, budget)?;
        self.record_congruence_region(eager, key, r, *budget > 0);
        Ok(r)
    }

    /// Opened lambda bodies have no checked common type at this point, so
    /// their structural comparison cannot use a cached conversion verdict.
    fn congruent_body(&mut self, x: V, y: V, budget: &mut u32) -> Result<bool> {
        if x == y {
            return Ok(true);
        }
        if *budget == 0 {
            return Ok(false);
        }
        *budget -= 1;
        if self.same_closure(x, y)? {
            return Ok(true);
        }
        self.congruent_step(x, y, budget)
    }

    fn congruent_step(&mut self, x: V, y: V, budget: &mut u32) -> Result<bool> {
        match (self.view().val(x), self.view().val(y)) {
            (Val::Neutral(hx, sx), Val::Neutral(hy, sy)) => {
                if self.view().spine_len(sx) != self.view().spine_len(sy) {
                    return Ok(false);
                }
                match (hx, hy) {
                    (Head::Proj(nx, ix, rx), Head::Proj(ny, iy, ry)) => {
                        if nx != ny || ix != iy || !self.congruent(rx, ry, budget)? {
                            return Ok(false);
                        }
                    }
                    _ => {
                        if !self.same_head(x, y) {
                            return Ok(false);
                        }
                    }
                }
                if sx != sy {
                    let (ax, ay, len) = (
                        self.s.spines[sx as usize].start as usize,
                        self.s.spines[sy as usize].start as usize,
                        self.s.spines[sx as usize].len as usize,
                    );
                    for i in 0..len {
                        let (a, b) = (self.s.spine_args[ax + i], self.s.spine_args[ay + i]);
                        if !self.congruent(a, b, budget)? {
                            return Ok(false);
                        }
                    }
                }
                Ok(true)
            }
            (Val::Sort(a), Val::Sort(b)) => Ok(self.level_eq(a, b)),
            (Val::Nat(a), Val::Nat(b)) => Ok(self.s.nats[a as usize] == self.s.nats[b as usize]),
            (Val::Lam(..), Val::Lam(..)) | (Val::Pi(..), Val::Pi(..)) => {
                let (dx, dy) = (self.lam_domain(x)?, self.lam_domain(y)?);
                if !self.congruent(dx, dy, budget)? {
                    return Ok(false);
                }
                let lambda = matches!(self.view().val(x), Val::Lam(..));
                self.under(dx, |en, v| {
                    let (bx, by) = if lambda {
                        (en.apply(x, v)?, en.apply(y, v)?)
                    } else {
                        (en.instantiate(x, v)?, en.instantiate(y, v)?)
                    };
                    if lambda {
                        en.congruent_body(bx, by, budget)
                    } else {
                        en.congruent(bx, by, budget)
                    }
                })
            }
            _ => Ok(false),
        }
    }

    /// Compare two spines of equal heads.
    fn conv_spines(&mut self, x: V, y: V) -> Result<bool> {
        let ((_, sx), (_, sy)) = (self.view().spine(x), self.view().spine(y));
        if sx == sy {
            return Ok(true);
        }
        let (ax, lenx) = {
            let s = self.s.spines[sx as usize];
            (s.start as usize, s.len as usize)
        };
        let (ay, leny) = {
            let s = self.s.spines[sy as usize];
            (s.start as usize, s.len as usize)
        };
        if lenx != leny {
            return Ok(false);
        }
        // Ignorable arguments need no comparison: proofs, of the same
        // proposition once the other arguments are equal, and arguments the
        // definition never uses. Arguments are compared from the first to the
        // last: a pair that differs is usually found among the smaller leading
        // arguments.
        let ignorable = match self.view().val(x) {
            Val::Neutral(Head::Const(n, _, _), _) => self.signature(n)?.ignorable(),
            _ => 0,
        };
        for i in 0..lenx {
            if i < 64 && ignorable & (1 << i) != 0 {
                continue;
            }
            let (a, b) = (self.s.spine_args[ax + i], self.s.spine_args[ay + i]);
            if a != b && !self.conv(a, b)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// Compare the spines of two equally headed terms before deciding to
    /// unfold them, each pair of arguments under its own step budget: true
    /// only when every pair is decided equal. Inside a probe, the spines are
    /// compared under the probe's remaining budget.
    fn probe_spines(&mut self, x: V, y: V) -> Result<bool> {
        if self.probe.is_some() {
            return self.conv_spines(x, y);
        }
        let ((_, sx), (_, sy)) = (self.view().spine(x), self.view().spine(y));
        if sx == sy {
            return Ok(true);
        }
        let (ax, lenx) = {
            let s = self.s.spines[sx as usize];
            (s.start as usize, s.len as usize)
        };
        let (ay, leny) = {
            let s = self.s.spines[sy as usize];
            (s.start as usize, s.len as usize)
        };
        if lenx != leny {
            return Ok(false);
        }
        let ignorable = match self.view().val(x) {
            Val::Neutral(Head::Const(n, _, _), _) => self.signature(n)?.ignorable(),
            _ => 0,
        };
        // From the first argument to the last: a pair that differs is
        // usually found among the smaller leading arguments.
        let mut decided = true;
        for i in 0..lenx {
            if i < 64 && ignorable & (1 << i) != 0 {
                continue;
            }
            let (a, b) = (self.s.spine_args[ax + i], self.s.spine_args[ay + i]);
            if a == b {
                continue;
            }
            self.probe = Some(PROBE_BUDGET);
            let r = self.conv(a, b);
            self.probe = None;
            if std::mem::take(&mut self.aborted) {
                self.failure = None;
                decided = false;
                continue;
            }
            if !r? {
                return Ok(false);
            }
        }
        Ok(decided)
    }

    /// Cached WHNF of a neutral projection receiver when it is a non-stuck neutral;
    /// non-neutral values are returned unchanged so `Lam`/`Pi` `whnf_or_domain`
    /// domain caches are never read as weak-head normal forms.
    #[inline(always)]
    fn cached_proj_receiver(&self, s: V) -> V {
        if matches!(self.view().val(s), Val::Neutral(..)) {
            match self.get_whnf(s) {
                Some(w)
                    if matches!(
                        self.view().val(w),
                        Val::Neutral(h, _) if !matches!(h, Head::Stuck(_))
                    ) =>
                {
                    w
                }
                _ => s,
            }
        } else {
            s
        }
    }

    fn conv_delta(&mut self, x: V, y: V, unfolded: bool) -> Result<Step> {
        // Let-bound locals, and projections out of definitions, reduce
        // before any comparison of heads.
        if self.view().reduces_first(self.context, x)
            && let Some(r) = self.step(x, false)?
        {
            return Ok(Step::Unfolded(r, y));
        }
        if self.view().reduces_first(self.context, y)
            && let Some(r) = self.step(y, false)?
        {
            return Ok(Step::Unfolded(x, r));
        }
        // Equally headed definitions: compare the arguments first, as equal
        // arguments make equal applications. Arguments of the same structure
        // are found without reducing them; regular definitions, which may be
        // costly to unfold, then have their arguments compared in full, both
        // under a budget.
        let same = self.same_head(x, y);
        let rank = self.view().delta_rank(self.context, x).0;
        let mut budget = PROBE_BUDGET;
        if same
            && rank > 0
            && (self.congruent(x, y, &mut budget)?
                || (budget == 0 && !unfolded && self.probe.is_none() && self.congruent_chain(x, y))
                || self.probe_spines(x, y)?)
        {
            return Ok(Step::Done(true));
        }
        if let Some(r) = self.proof_irrelevant(x, y)? {
            return Ok(Step::Done(r));
        }
        if self.view().is_eliminator(x)
            && let Some(r) = self.step(x, false)?
        {
            return Ok(Step::Unfolded(r, y));
        }
        if self.view().is_eliminator(y)
            && let Some(r) = self.step(y, false)?
        {
            return Ok(Step::Unfolded(x, r));
        }
        match (self.view().is_definition(self.context, x), self.view().is_definition(self.context, y)) {
            (true, true) => {
                let (rx, ry) = (self.view().delta_rank(self.context, x), self.view().delta_rank(self.context, y));
                let (sx, sy) = if self.same_head(x, y) || rx == ry {
                    (self.step(x, false)?, self.step(y, false)?)
                } else if rx > ry {
                    (self.step(x, false)?, None)
                } else {
                    (None, self.step(y, false)?)
                };
                match (sx, sy) {
                    (None, None) => {
                        // The preferred side did not unfold; try the other.
                        let (sx, sy) = (self.step(x, false)?, self.step(y, false)?);
                        if sx.is_some() || sy.is_some() {
                            return Ok(Step::Unfolded(sx.unwrap_or(x), sy.unwrap_or(y)));
                        }
                    }
                    (sx, sy) => return Ok(Step::Unfolded(sx.unwrap_or(x), sy.unwrap_or(y))),
                }
            }
            (true, false) => {
                if let Some(r) = self.step(x, false)? {
                    return Ok(Step::Unfolded(r, y));
                }
            }
            (false, true) => {
                if let Some(r) = self.step(y, false)? {
                    return Ok(Step::Unfolded(x, r));
                }
            }
            (false, false) => {}
        }
        if same && self.conv_spines(x, y)? {
            return Ok(Step::Done(true));
        }
        if let (
            Val::Neutral(Head::Proj(nx, ix, sx), spx),
            Val::Neutral(Head::Proj(ny, iy, sy), spy),
        ) = (self.view().val(x), self.view().val(y))
            && nx == ny
            && ix == iy
            && sx != sy
            && self.view().spine_len(spx) == self.view().spine_len(spy)
        {
            let sx_w = self.cached_proj_receiver(sx);
            let sy_w = self.cached_proj_receiver(sy);
            let recv_eq = if sx_w == sy_w {
                true
            } else if self.same_head(sx, sy) {
                self.conv(sx, sy)?
            } else {
                self.conv(sx_w, sy_w)?
            };
            if recv_eq && self.conv_spines(x, y)? {
                return Ok(Step::Done(true));
            }
        }
        self.conv_cold(x, y, unfolded)
    }

    fn conv_cold(&mut self, x: V, y: V, unfolded: bool) -> Result<Step> {
        if matches!(self.view().val(x), Val::Neutral(Head::Proj(..), _)) {
            self.check_proj_opaque(x)?;
        }
        if matches!(self.view().val(y), Val::Neutral(Head::Proj(..), _)) {
            self.check_proj_opaque(y)?;
        }
        if unfolded
            && let (Val::Neutral(Head::Stuck(fx), spx), Val::Neutral(Head::Stuck(fy), spy)) =
                (self.view().val(x), self.view().val(y))
            && self.view().spine_len(spx) == self.view().spine_len(spy)
            && self.conv(fx, fy)?
            && self.conv_spines(x, y)?
        {
            return Ok(Step::Done(true));
        }
        if !unfolded && matches!(self.view().val(x), Val::Neutral(Head::Stuck(_), _)) {
            self.infer_for_conv(x)?;
        }
        if let Some(r) = self.proof_irrelevant(x, y)? {
            return Ok(Step::Done(r));
        }
        match (self.view().val(x), self.view().val(y)) {
            (Val::Lam(..), Val::Lam(..)) => return self.conv_lambdas(x, y).map(Step::Done),
            // Eta for functions first; when it fails, eta for structures, as
            // stock's `is_def_eq_core` orders `try_eta_expansion` and
            // `try_eta_struct`.
            (Val::Lam(..), Val::Neutral(..)) => {
                if self.conv_eta(x, y)? {
                    return Ok(Step::Done(true));
                }
                return self.conv_structure_eta(x, y).map(Step::Done);
            }
            (Val::Neutral(..), Val::Lam(..)) => {
                if self.conv_eta(y, x)? {
                    return Ok(Step::Done(true));
                }
                return self.conv_structure_eta(y, x).map(Step::Done);
            }
            (Val::Nat(_), Val::Neutral(..)) => {
                let c = self.nat_constructor(x)?;
                return Ok(Step::Next(c, y));
            }
            (Val::Neutral(..), Val::Nat(_)) => {
                let c = self.nat_constructor(y)?;
                return Ok(Step::Next(x, c));
            }
            (Val::Str(_), Val::Neutral(..)) => {
                if let Some(c) = self.string_constructor(x)? {
                    let c = self.whnf(c)?;
                    return Ok(Step::Next(c, y));
                }
            }
            (Val::Neutral(..), Val::Str(_)) => {
                if let Some(c) = self.string_constructor(y)? {
                    let c = self.whnf(c)?;
                    return Ok(Step::Next(x, c));
                }
            }
            _ => {}
        }
        if self.conv_structure_eta(x, y)? || self.conv_structure_eta(y, x)? {
            return Ok(Step::Done(true));
        }
        self.conv_unit(x, y).map(Step::Done)
    }

    /// `Some(verdict)` when `x` is a proof: proofs of the same proposition are equal.
    fn proof_irrelevant(&mut self, x: V, y: V) -> Result<Option<bool>> {
        if self.view().is_type_or_literal(x)
            || self.view().is_type_or_literal(y)
            || self.static_proof(x)? == Some(false)
            || self.static_proof(y)? == Some(false)
        {
            return Ok(None);
        }
        let tx = self.value_type(x)?;
        if !self.is_prop_type(tx)? {
            return Ok(None);
        }
        let ty = self.value_type(y)?;
        self.conv_types(tx, ty).map(Some)
    }

    /// Whether a constant application or variable is a proof, when its type decides it.
    fn static_proof(&mut self, v: V) -> Result<Option<bool>> {
        match self.view().val(v) {
            Val::Neutral(Head::Const(n, _, _), sp) => {
                let k = self.view().spine_len(sp);
                if k >= 64 {
                    return Ok(None);
                }
                let sig = self.signature(n)?;
                Ok((sig.known & (1 << k) != 0).then_some(sig.proofs & (1 << k) != 0))
            }
            Val::Neutral(Head::Var(_, ty) | Head::Let(_, ty), 0) => {
                if matches!(self.view().val(ty), Val::Sort(_)) {
                    return Ok(Some(false));
                }
                Ok(None)
            }
            _ => Ok(None),
        }
    }

    /// The signature of constant `n`, computed at its own universe
    /// parameters: a level that is zero (or positive) for every value of the
    /// parameters is so at every instance. Universe levels do not depend on
    /// terms, so the sorts computed on fresh variables are the sorts at any
    /// arguments.
    fn signature(&mut self, n: Name) -> Result<Signature> {
        if let Some(&sig) = self.s.signatures.get(&n) {
            return Ok(sig);
        }
        let sig = match self.declared_signature(n) {
            Ok(sig) => sig,
            Err(Fail) if self.aborted || self.budget.spent() => return Err(Fail),
            Err(Fail) => {
                self.failure = None;
                Signature::default()
            }
        };
        let sig = Signature {
            absent: self.absent_arguments(n),
            ..sig
        };
        self.s.signatures.insert(n, sig);
        Ok(sig)
    }

    /// The signature computed from constant `n`'s type at its own universe
    /// parameters.
    fn declared_signature(&mut self, n: Name) -> Result<Signature> {
        let params = &self.decl(n)?.params;
        let levels = self.s.u.param_levels(params);
        let l = self.list(&levels);
        let t = self.const_type(n, l)?;
        self.telescope_signature(t, 0)
    }

    /// The arguments below 64 of a definition that its value, a function of
    /// them, and the rest of its type after them never mention. The
    /// definition must be one `definition` unfolds.
    fn absent_arguments(&mut self, n: Name) -> u64 {
        if self.context.is_opaque_def(n) {
            return 0;
        }
        let Some(d) = self.view().decl(n) else {
            return 0;
        };
        let Kind::Definition { value, .. } = d.kind else {
            return 0;
        };
        if d.unsafe_ || d.partial {
            return 0;
        }
        let (mut body, mut arity) = (value, 0);
        while arity < 64 {
            let p = self.view().packed(body);
            if p.kind() != PackedKind::Lam {
                break;
            }
            body = p.binary().1;
            arity += 1;
        }
        let used = self.view().mask(body);
        if used == ALL_VARIABLES {
            return 0;
        }
        let (mut ty, mut absent) = (d.ty, 0);
        for i in 0..arity {
            let p = self.view().packed(ty);
            if p.kind() != PackedKind::Pi {
                break;
            }
            let rest = p.binary().1;
            if used >> (arity - 1 - i) & 1 == 0 && self.view().mask(rest) & 1 == 0 {
                absent |= 1 << i;
            }
            ty = rest;
        }
        absent
    }

    fn telescope_signature(&mut self, t: V, k: u32) -> Result<Signature> {
        let mut sig = Signature::default();
        if k >= 64 {
            return Ok(sig);
        }
        let level = self.type_level(t)?;
        if self.level_eq(level, 0) {
            sig.known |= 1 << k;
            sig.proofs |= 1 << k;
        } else if self.s.u.positive(level) {
            sig.known |= 1 << k;
        }
        let w = self.whnf(t)?;
        if !self.view().is_pi(w) {
            return Ok(sig);
        }
        let dom = self.lam_domain(w)?;
        let dom_level = self.type_level(dom)?;
        if self.level_eq(dom_level, 0) {
            sig.argument_props |= 1 << k;
        }
        let rest = self.under(dom, |en, x| {
            let body = en.instantiate(w, x)?;
            en.telescope_signature(body, k + 1)
        })?;
        sig.argument_props |= rest.argument_props;
        sig.known |= rest.known;
        sig.proofs |= rest.proofs;
        Ok(sig)
    }

    fn conv_pis(&mut self, mut x: V, mut y: V) -> Result<bool> {
        let saved_d = self.d;
        let res = (|| -> Result<bool> {
            loop {
                if x == y || self.same_closure(x, y)? {
                    return Ok(true);
                }
                if self.depth + (self.d - saved_d) >= self.depth_limit {
                    return Err(self.fail_depth_limit());
                }
                let dx = self.lam_domain(x)?;
                let dy = self.lam_domain(y)?;
                if dx != dy && !self.conv(dx, dy)? {
                    return Ok(false);
                }
                let v = if self.binds_unused(x) && self.binds_unused(y) {
                    UNUSED
                } else {
                    let v = self.fresh(self.d, dx);
                    self.d += 1;
                    v
                };
                x = self.instantiate(x, v)?;
                y = self.instantiate(y, v)?;
                if !self.view().is_pi(x) || !self.view().is_pi(y) {
                    return self.conv(x, y);
                }
            }
        })();
        self.d = saved_d;
        res
    }

    /// Compare two lambdas binder by binder, checking domain equality and
    /// instantiating both bodies at a fresh rigid variable.
    fn conv_lambdas(&mut self, mut x: V, mut y: V) -> Result<bool> {
        let saved_d = self.d;
        let res = (|| -> Result<bool> {
            loop {
                if x == y || self.same_closure(x, y)? {
                    return Ok(true);
                }
                if self.depth + (self.d - saved_d) >= self.depth_limit {
                    return Err(self.fail_depth_limit());
                }
                let dx = self.lam_domain(x)?;
                let dy = self.lam_domain(y)?;
                if dx != dy && !self.conv(dx, dy)? {
                    return Ok(false);
                }
                let v = self.fresh(self.d, dx);
                self.d += 1;
                let bx = self.apply(x, v)?;
                let by = self.apply(y, v)?;
                if !matches!(
                    (self.view().val(bx), self.view().val(by)),
                    (Val::Lam(..), Val::Lam(..))
                ) {
                    return self.conv(bx, by);
                }
                x = bx;
                y = by;
            }
        })();
        self.d = saved_d;
        res
    }

    /// Eta: a lambda against a neutral `other`, whose function type has a
    /// convertible domain; then the bodies at a fresh rigid variable of the
    /// lambda's domain.
    fn conv_eta(&mut self, lam: V, other: V) -> Result<bool> {
        let t = self.value_type(other)?;
        let t = self.whnf(t)?;
        if !self.view().is_pi(t) {
            return Ok(false);
        }
        let dl = self.lam_domain(lam)?;
        let dt = self.lam_domain(t)?;
        if !self.conv(dl, dt)? {
            return Ok(false);
        }
        self.under(dl, |en, v| {
            let bl = en.apply(lam, v)?;
            let bo = en.apply(other, v)?;
            en.conv(bl, bo)
        })
    }

    /// Eta for structures: a constructor application `y`, applied to at most
    /// its parameters and fields, against any `x` of the same type. When `y`
    /// is under-applied, `x` and `y` are both applied to fresh variables for
    /// `y`'s remaining binders before the fields are compared
    /// (`try_eta_struct_core`).
    fn conv_structure_eta(&mut self, x: V, y: V) -> Result<bool> {
        let Val::Neutral(Head::Const(c, _, class), sp) = self.view().val(y) else {
            return Ok(false);
        };
        if class == Class::Opaque {
            self.decl(c)?;
            return Ok(false);
        }
        if class != Class::Constructor {
            return Ok(false);
        }
        if self.view().is_type(x) {
            return Ok(false);
        }
        let Kind::Constructor {
            induct,
            params,
            fields,
        } = self.decl(c)?.kind
        else {
            return Ok(false);
        };
        let arity = add_arity(params, fields);
        let applied = self.view().spine_len(sp) as usize;
        if !self.view().nonrec_structure(induct) || applied > arity {
            return Ok(false);
        }
        let tx = self.value_type(x)?;
        let ty = self.value_type(y)?;
        if !self.conv_types(tx, ty)? {
            return Ok(false);
        }
        let saved_d = self.d;
        let res = (|| -> Result<bool> {
            let (mut x, mut y, mut t) = (x, y, ty);
            for _ in applied..arity {
                if self.depth + (self.d - saved_d) >= self.depth_limit {
                    return Err(self.fail_depth_limit());
                }
                t = self.whnf(t)?;
                if !self.view().is_pi(t) {
                    return Ok(false);
                }
                let dom = self.lam_domain(t)?;
                let v = self.fresh(self.d, dom);
                self.d += 1;
                x = self.apply(x, v)?;
                y = self.apply(y, v)?;
                t = self.instantiate(t, v)?;
            }
            self.conv_structure_fields(x, y, induct, params, fields)
        })();
        self.d = saved_d;
        res
    }

    /// The fields of the saturated constructor application `y` against the
    /// projections of `x`.
    fn conv_structure_fields(&mut self, x: V, y: V, induct: Name, params: usize, fields: usize) -> Result<bool> {
        let Val::Neutral(_, sp) = self.view().val(y) else {
            return Ok(false);
        };
        if self.view().spine_len(sp) as usize != add_arity(params, fields) {
            return Ok(false);
        }
        let start = self.s.spines[sp as usize].start as usize;
        for f in 0..fields {
            let p = self.project(x, induct, f as u32)?;
            let field = self.s.spine_args[start + params + f];
            if !self.conv(p, field)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// Terms of a field-free, index-free, non-recursive structure are equal.
    fn conv_unit(&mut self, x: V, y: V) -> Result<bool> {
        if self.view().is_type(x) || self.view().is_type(y) {
            return Ok(false);
        }
        let t = self.value_type(x)?;
        let t = self.whnf(t)?;
        let Val::Neutral(Head::Const(i, _, Class::Inductive), sp) = self.view().val(t) else {
            return Ok(false);
        };
        if !self.view().nonrec_structure(i) {
            return Ok(false);
        }
        let Kind::Inductive { params, ref ctors, .. } = self.decl(i)?.kind else {
            return Ok(false);
        };
        // The structure type is applied to exactly its parameters.
        if self.view().spine_len(sp) as usize != params {
            return Ok(false);
        }
        if !matches!(
            self.decl(ctors[0])?.kind,
            Kind::Constructor { fields: 0, .. }
        ) {
            return Ok(false);
        }
        let ty = self.value_type(y)?;
        self.conv_types(t, ty)
    }

    // ------------------------------------------------------------ read-back

    /// The term a value denotes at the current binder depth.
    fn quote(&mut self, v: V) -> Result<Expr> {
        self.guarded(|en| match en.view().val(v) {
            Val::Unused => Err(en.fail_str("an unused argument was used")),
            Val::Sort(l) => {
                let l = en.export_level(l);
                Ok(en.t.node(Node::Sort(l)))
            }
            Val::Nat(i) => Ok(en.t.node(Node::Nat(en.s.nats[i as usize].clone()))),
            Val::Str(e) => Ok(e),
            Val::Lam(..) | Val::Pi(..) | Val::LamType(..) => {
                let dom = en.lam_domain(v)?;
                let de = en.quote(dom)?;
                let x = en.fresh(en.d, dom);
                en.d += 1;
                let result = en.quote_body(v, x);
                en.d -= 1;
                let be = match result {
                    Ok(body) => body,
                    Err(Fail) => return Err(en.binder_failure(dom)),
                };
                Ok(en.t.node(if matches!(en.view().val(v), Val::Lam(..)) {
                    Node::Lam(de, be)
                } else {
                    Node::Pi(de, be)
                }))
            }
            Val::Neutral(h, sp) => {
                let mut e = match h {
                    Head::Var(level, _) => {
                        if level >= en.d {
                            return Err(en.fail_str("read-back of a variable out of scope"));
                        }
                        en.t.node(Node::Bound(en.d - 1 - level))
                    }
                    Head::Local(id) => {
                        let index = en.s.locals[id as usize].index;
                        en.t.node(Node::Free(index))
                    }
                    Head::Let(v, _) => {
                        let applied = en.apply_spine(v, sp)?;
                        return en.quote(applied);
                    }
                    Head::Proj(n, i, s) => {
                        let se = en.quote(s)?;
                        en.t.node(Node::Proj(n, i, se))
                    }
                    Head::Stuck(f) => en.quote(f)?,
                    Head::Const(n, l, _) => {
                        let mut levels = en.view().levels(l).to_vec();
                        for i in 0..levels.len() {
                            levels[i] = en.export_level(levels[i]);
                        }
                        en.t.constant(n, &levels)
                    }
                };
                let Spine { start, len } = en.s.spines[sp as usize];
                for i in 0..len as usize {
                    let a = en.s.spine_args[start as usize + i];
                    let a = en.quote(a)?;
                    e = en.t.app(e, a);
                }
                Ok(e)
            }
        })
    }

    fn quote_body(&mut self, v: V, x: V) -> Result<Expr> {
        let body = if matches!(self.view().val(v), Val::Lam(..)) {
            self.apply(v, x)?
        } else {
            self.instantiate(v, x)?
        };
        self.quote(body)
    }

    // ------------------------------------------------------------ entry points

    /// Check a declaration's type telescope iteratively and return its sort level.
    pub(crate) fn check_decl_type(&mut self, ty: Expr) -> crate::check::Result<Level> {
        let r = self.check_telescope(ty);
        diagnostic::verdict(self, r)
    }

    /// The sort level of the closed telescope `e`, checking each domain under fresh locals from depth `saved_d` on.
    fn check_telescope_inner(&mut self, mut e: Expr, saved_d: u32) -> Result<Level> {
        let mut env = ROOT;
        let mut sorts = SmallVec::<[Level; 8]>::new();
        loop {
            let p = self.view().packed(e);
            if p.kind() != PackedKind::Pi {
                break;
            }
            let (dom, body) = p.binary();
            if self.depth + (self.d - saved_d) >= self.depth_limit {
                return Err(self.fail_depth_limit());
            }
            let dt = self.infer(true, env, dom)?;
            let l1 = self.source_sort_level(dt, env, dom)?;
            sorts.push(l1);
            let dv = self.eval(env, dom)?;
            let x = self.fresh(self.d, dv);
            self.d += 1;
            env = self.extend(env, x);
            e = body;
        }
        let bt = self.infer(true, env, e)?;
        let mut l = self.source_sort_level(bt, env, e)?;
        for &l1 in sorts.iter().rev() {
            l = self.s.u.imax(l1, l);
        }
        Ok(l)
    }

    fn check_telescope(&mut self, ty: Expr) -> Result<Level> {
        let (kind, meta) = {
            let p = self.view().packed(ty);
            (p.kind(), p.meta())
        };
        if kind != PackedKind::Pi || meta.has_free() {
            let tt = self.infer(true, ROOT, ty)?;
            return self.sort_level(tt);
        }
        let scope = if !self.unsafe_ && meta.short_bound() == 0 && !meta.polymorphic() {
            ANY_SCOPE
        } else {
            self.scope
        };
        if let Some((t, s)) = self.lookup_infer(pack(ROOT.0, ty))
            && s == scope
        {
            return self.sort_level(t);
        }
        let saved_d = self.d;
        let res = self.check_telescope_inner(ty, saved_d);
        self.d = saved_d;
        match res {
            Ok(l) => {
                let sort = self.sort(l);
                self.insert_infer(pack(ROOT.0, ty), (sort, scope));
                Ok(l)
            }
            Err(Fail) => {
                let err = self.take_failure();
                if matches!(err, Failure::Error(Error::Unsupported(_))) {
                    self.failure = Some(err);
                    return Err(Fail);
                }
                // Re-run recursively on error for exact structured diagnostic binders.
                let tt = self.infer(true, ROOT, ty)?;
                match self.sort_level(tt) {
                    Ok(l) => Ok(l),
                    Err(Fail) => {
                        self.failure = Some(err);
                        Err(Fail)
                    }
                }
            }
        }
    }

    /// Check a declaration's value against its already-checked type by peeling
    /// matching `(Lam, Pi)` binders in lockstep.
    pub(crate) fn check_decl_value(&mut self, value: Expr, ty: Expr) -> crate::check::Result<bool> {
        let r = self.check_value(value, ty);
        diagnostic::verdict(self, r)
    }

    fn check_value(&mut self, value: Expr, ty: Expr) -> Result<bool> {
        if self.view().packed(value).kind() != PackedKind::Lam
            || self.view().packed(ty).kind() != PackedKind::Pi
        {
            let vt = self.infer(true, ROOT, value)?;
            let tv = self.eval(ROOT, ty)?;
            return self.conv_types(vt, tv);
        }
        let saved_d = self.d;
        let res = self.check_value_binders(value, ty, saved_d);
        self.d = saved_d;
        res
    }

    fn check_value_binders(&mut self, mut v: Expr, mut t: Expr, saved_d: u32) -> Result<bool> {
        let mut env = ROOT;
        let mut all_same = true;
        let mut doms = SmallVec::<[(V, EnvId, Expr); 8]>::new();
        loop {
            let (a, body, b, tb) = {
                let pv = self.view().packed(v);
                let pt = self.view().packed(t);
                if pv.kind() != PackedKind::Lam || pt.kind() != PackedKind::Pi {
                    break;
                }
                let (a, body) = pv.binary();
                let (b, tb) = pt.binary();
                (a, body, b, tb)
            };
            if self.depth + (self.d - saved_d) >= self.depth_limit {
                return Err(self.fail_depth_limit());
            }
            if !all_same || a != b {
                let dt = self.infer(true, env, a)?;
                self.source_sort_level(dt, env, a)?;
            }
            let dv = self.eval(env, a)?;
            if a != b {
                all_same = false;
                doms.push((dv, env, b));
            }
            let x = self.fresh(self.d, dv);
            self.d += 1;
            env = self.extend(env, x);
            v = body;
            t = tb;
        }
        let vt = self.infer(true, env, v)?;
        for &(dv, denv, b) in &doms {
            let bv = self.eval(denv, b)?;
            if !self.conv_types(dv, bv)? {
                return Ok(false);
            }
        }
        let tv = self.eval(env, t)?;
        self.conv_types(vt, tv)
    }

    /// Whether a store level is definitionally zero.
    pub(crate) fn is_level_zero(&mut self, l: Level) -> bool {
        self.level_eq(l, 0)
    }

    /// The value of a term without loose bound variables.
    pub(crate) fn eval_term(&mut self, e: Expr) -> crate::check::Result<V> {
        let r = self.eval(ROOT, e);
        diagnostic::verdict(self, r)
    }

    /// The type of a term without loose bound variables.
    pub(crate) fn infer_term(&mut self, check: bool, e: Expr) -> crate::check::Result<V> {
        let r = self.infer(check, ROOT, e);
        diagnostic::verdict(self, r)
    }

    #[cold]
    pub(crate) fn type_expected(
        &self,
        error: Error,
        expr: Expr,
        message: impl Into<String>,
    ) -> Error {
        if !matches!(error.exception(), KernelException::Other(text) if text == "type expected") {
            return error;
        }
        let lctx = self.diagnostic_context();
        Error::structured(KernelException::TypeExpected { lctx, expr }, message)
    }

    /// The sort level of a type value.
    pub(crate) fn level_of_sort(&mut self, v: V) -> crate::check::Result<Level> {
        let r = self.sort_level(v);
        diagnostic::verdict(self, r)
    }

    /// Whether `v` reduces to `Prop`.
    pub(crate) fn is_sort_zero(&mut self, v: V) -> crate::check::Result<bool> {
        let r = self.whnf(v);
        let w = diagnostic::verdict(self, r)?;
        Ok(matches!(self.view().val(w), Val::Sort(l) if self.level_eq(l, 0)))
    }

    /// The weak head normal form of a value.
    pub(crate) fn weak_head(&mut self, v: V) -> crate::check::Result<V> {
        let r = self.whnf(v);
        diagnostic::verdict(self, r)
    }

    /// Whether two types (or arbitrary query values) are definitionally equal.
    pub(crate) fn types_agree(&mut self, x: V, y: V) -> crate::check::Result<bool> {
        let r = self.conv_entry(x, y);
        diagnostic::verdict(self, r)
    }

    /// The term a value denotes.
    pub(crate) fn read_back(&mut self, v: V) -> crate::check::Result<Expr> {
        let r = self.quote(v);
        diagnostic::verdict(self, r)
    }
}

#[cfg(test)]
include!("../tests/unit/nbe.rs");
