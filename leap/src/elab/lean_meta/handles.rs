//! Terms between the engine and Lean objects.
//!
//! An `Expr` or `Level` the engine returns is a handle: an external object whose data is the index of its slot,
//! which holds the store id, Lean's constructor index, the `data` once computed and the object fields once
//! projected. The interpreter's `case`, `proj` and `sproj` read it through [`case_tag`], [`proj`] and [`sproj`],
//! so that Lean code sees the inductive type; store terms do not change, so what a slot caches stays right. Lean
//! constructors use ordinary objects or native views with the same fields; ordinary objects become store ids
//! when they reach the engine ([`to_expr`]). A handle's cached `data` is the one Lean computes: it
//! uses the same computed-field functions as the constructors, on the handle's fields.
//!
//! Handles of persistent store terms are cached while referenced by Lean values. Declaration-local handles are reference counted;
//! the cache owns one reference and releases unused handles and their projected fields during the declaration.
//! Handles still referenced when the declaration ends are marked dead, so that a stale use traps.
#![forbid(unsafe_code)]
use crate::elab::lean_meta::lend::Lend as _;
use super::MetaHost;
mod own;
mod images;
mod persistent;
use images::ImageRanges;
pub(crate) use own::Objects;
pub(in crate::elab::lean_meta) use own::{EscapedKind, verify_pure_publish};
use super::syntax::{lean_name_owned, native_name_ref};
use crate::core::Core;
use crate::expr::{BI, E, Expr, KV, KVal, ProjIndex};
use crate::level::{LNode, Level, Levels};
use lean_rt::interp::{R, Rt, trap};
use lean_rt::name::{NameKey, NameMap, NameRef};
use lean_rt::obj::*;
use rustc_hash::{FxHashMap, FxHashSet};

pub const K_EXPR: usize = 1;
pub const K_LEVEL: usize = 2;
pub const K_DEAD: usize = 99;

/// A handle's external kind word: its kind (`K_EXPR`, `K_LEVEL`) in byte 0, the handle table that made it
/// ([`Handles::owner`]) in byte 1, its Lean constructor tag in byte 2, and its store id in the high half, so that
/// any thread reads its kind, tag, and store id without touching the handle table.
fn handle_word(kind: usize, owner: u8, tag: u8, id: u32) -> usize {
    kind | (owner as usize) << 8 | (tag as usize) << 16 | (id as usize) << 32
}

/// The constructor tag packed in byte 2 of a `K_EXPR` or `K_LEVEL` handle's external kind word.
#[inline(always)]
pub(super) fn handle_tag(k_full: usize) -> usize {
    (k_full >> 16) & 0xff
}

/// Where a handle's term lives: a slot of the current declaration's or a shared one.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(super) enum HandleSlot {
    Local(usize),
    Global(usize),
}

/// The kind of external object `o` (a handle's without its owner and store id) and its data word.
#[inline(always)]
fn external_handle(o: Ref<'_>) -> Option<(usize, usize)> {
    o.external_word().map(|(k, d)| (k & 0xff, d))
}

/// The kind (`K_EXPR`, `K_LEVEL`, `K_DEAD`) and slot of handle `o`, when it is one.
pub(super) fn kind_of(o: Ref<'_>) -> Option<(usize, HandleSlot)> {
    let (k, d) = external_handle(o)?;
    if !matches!(k, K_EXPR | K_LEVEL | K_DEAD) { return None; }
    Some((k, if d & LOCAL != 0 { HandleSlot::Local(d & !LOCAL) } else { HandleSlot::Global(d) }))
}

/// The store id handle `o` stands for.
#[inline(always)]
fn handle_store_id(o: Ref<'_>) -> u32 {
    o.external_word().map_or(0, |(k, _)| (k >> 32) as u32)
}

/// Lean's constructor indices of `Expr` and `Level`.
pub(super) mod tags {
    pub const BVAR: usize = 0;
    pub const FVAR: usize = 1;
    pub const MVAR: usize = 2;
    pub const SORT: usize = 3;
    pub const CONST: usize = 4;
    pub const APP: usize = 5;
    pub const LAM: usize = 6;
    pub const FORALL: usize = 7;
    pub const LET: usize = 8;
    pub const LIT: usize = 9;
    pub const MDATA: usize = 10;
    pub const PROJ: usize = 11;
}

/// Names of metavariables (universe ones with `level`) as Lean declared them, newest first, each with the engine
/// metavariable it names from then on and the one it named before: a persistent list, shared by the versions that
/// have seen its entries.
#[derive(Clone, Default)]
pub struct Renames(Option<std::rc::Rc<Rename>>);

struct Rename {
    name: NameKey,
    prev: Option<u32>,
    next: u32,
    level: bool,
    len: usize,
    rest: Renames,
}

impl Renames {
    fn len(&self) -> usize {
        self.0.as_ref().map_or(0, |r| r.len)
    }
    fn push(&mut self, name: NameKey, prev: Option<u32>, next: u32, level: bool) {
        let rest = std::mem::take(self);
        let len = rest.len() + 1;
        self.0 = Some(std::rc::Rc::new(Rename { name, prev, next, level, len, rest }));
    }
    pub(super) fn same(&self, other: &Self) -> bool {
        match (&self.0, &other.0) {
            (Some(a), Some(b)) => std::rc::Rc::ptr_eq(a, b),
            (a, b) => a.is_none() && b.is_none(),
        }
    }
}

impl Drop for Renames {
    /// Iteratively: a long list would recurse once per entry.
    fn drop(&mut self) {
        let mut next = self.0.take();
        while let Some(r) = next {
            next = match std::rc::Rc::try_unwrap(r) {
                Ok(mut r) => r.rest.0.take(),
                Err(_) => None,
            };
        }
    }
}

/// The active Lean context's bindings are materialized in hash maps. A saved context holds the
/// persistent history, so a task switch only changes the names since the two contexts diverged.
#[derive(Default)]
struct MetavariableNames {
    exprs: NameMap<u32>,
    levels: NameMap<u32>,
    retired_exprs: NameMap<u32>,
    retired_levels: NameMap<u32>,
    history: Renames,
}

impl MetavariableNames {
    fn maps(&mut self, level: bool) -> (&mut NameMap<u32>, &mut NameMap<u32>) {
        if level { (&mut self.levels, &mut self.retired_levels) } else { (&mut self.exprs, &mut self.retired_exprs) }
    }
}

pub(super) struct TaskBindings {
    history: Renames,
}

const TERM_FRONT_BITS: u32 = 10;

/// Generation-tagged 1024-slot L1 front cache mapping `Expr.0 -> slot` (with `LOCAL` bit preserved).
struct TermFront {
    slots: Box<[(u32, usize, u32)]>,
    epoch: u32,
}

impl Default for TermFront {
    fn default() -> Self {
        Self { slots: vec![(0, 0, 0); 1 << TERM_FRONT_BITS].into_boxed_slice(), epoch: 1 }
    }
}

impl TermFront {
    #[inline(always)]
    fn slot_idx(id: u32) -> usize {
        (id.wrapping_mul(0x9E37_79B9) >> (32 - TERM_FRONT_BITS)) as usize
    }
    #[inline(always)]
    fn get(&self, id: u32) -> Option<usize> {
        let (k, d, g) = self.slots[Self::slot_idx(id)];
        (g == self.epoch && k == id).then_some(d)
    }
    #[inline(always)]
    fn put(&mut self, id: u32, d: usize) {
        self.slots[Self::slot_idx(id)] = (id, d, self.epoch);
    }
    #[inline]
    fn clear(&mut self) {
        self.epoch = self.epoch.wrapping_add(1);
        if self.epoch == 0 {
            self.slots.fill((0, 0, 0));
            self.epoch = 1;
        }
    }
}

/// Non-owning locator for a Lean `Expr` already kept alive by one of `Handles`'s conversion or alpha-sharing tables
/// (or a persistent Lean `Expr`, whose refcount is never modified). Using a bucket index avoids taking a second
/// reference on converted objects, so the conversion memo holds at most one reference per converted term.
enum ConvRev {
    Conversion { deps: u8, slot: usize },
    AlphaShared(usize),
    Persistent(Obj<lean_rt::views::Expr>),
}

#[derive(Default)]
pub struct Handles {
    /// Which handle table this is: the one of the thread's meta layer, recorded in each handle it makes.
    owner: u8,
    /// The universe metavariables of terms carried past their declaration (`make_lasting`): rigid levels of these
    /// names natively, metavariables of these names to Lean code, as Lean's carry a metavariable no later context
    /// declares.
    retained_lmvars: rustc_hash::FxHashSet<crate::name::Name>,
    /// The objects `make_lasting` went through, whose handles are lasting.
    durable: persistent::Persistent,
    /// Transient objects visited by the current retention traversal.
    local_durable: rustc_hash::FxHashSet<usize>,
    images: ImageRanges,
    /// Recent applications of two engine terms, each with the slot of its result's handle in the local or lasting
    /// table. Clear these rows before removing or replacing those handles.
    applications: FxHashMap<(u32, u32), usize>,
    /// The last deep applications compared equal with binders. Holding both roots
    /// keeps each identity alive and prevents in-place changes to their fields.
    pub(super) equal_apps: Option<(Obj<lean_rt::views::Expr>, Obj<lean_rt::views::Expr>)>,
    /// The slots of handles by store id: lasting terms', the declaration's terms' (with [`LOCAL`] set). A lasting id
    /// whose term two handles persisted to has the newer one's.
    lasting: FxHashMap<u32, usize>,
    local: FxHashMap<u32, usize>,
    term_front: TermFront,
    lasting_lv: FxHashMap<u32, usize>,
    local_lv: FxHashMap<u32, usize>,
    /// `List Level` objects of level lists, owned by the cache. Projections and info trees own separate references.
    lists: FxHashMap<u32, Obj>,
    /// Literal objects of literal terms, owned likewise.
    lits: FxHashMap<u32, Obj>,
    /// Cached Lean `Expr.data` / `Level.data` words by store id, and `Name.hash` by native name,
    /// so `expr_data` / `level_data` never need to materialize child handles via `proj`.
    expr_data_cache: crate::meta::memo::IdMemo32<u64>,
    level_data_cache: FxHashMap<u32, u64>,
    name_hash_cache: FxHashMap<crate::name::Name, u64>,
    /// The store terms of the Lean objects converted in this declaration, by address, each with a bitmask of
    /// mutable bindings its conversion reached (`CONV_MVAR`, `CONV_FVAR`, `CONV_FVAR_ALT`).
    /// Objects are held (one reference each, so none is freed, its address reused, or updated in place), partitioned
    /// by dependency class so metavariable restores and `map_fvar` switches drop only the affected entries while
    /// keeping pure and unaffected conversions intact.
    conv: FxHashMap<usize, (Expr, u8)>,
    conv_rev: FxHashMap<Expr, ConvRev>,
    /// One bucket for each combination of variable dependencies. A
    /// context switch visits only the objects whose bindings it changes.
    conversions: [Vec<Obj>; CONV_BUCKETS],
    /// Dependency bits reached by the conversion currently walking.
    conv_deps: u8,
    /// Live memo roots after the last sweep; doubling bounds the cost of scanning a live DAG.
    conv_collected: usize,
    conv_reclaimed: usize,
    /// The alpha-shared form an alpha-sharing traversal gave each term handle it rebuilt, by the handle's address:
    /// the handle and its form, one reference held each (`terms::sharing`).
    alpha_shared: FxHashMap<usize, (Obj, Obj<lean_rt::views::Expr>)>,
    /// The slots of lasting handles and of the declaration's (index with [`LOCAL`] set), and their handles with the
    /// object fields once projected (none while the slot is free). The sweeps walk the fields' children before
    /// releasing them.
    slots: Vec<Slot>,
    entries: Vec<Option<ExternalEntry>>,
    free_lasting_slots: Vec<usize>,
    /// Number of lasting slots inherited from the zygote (`layer_for_lane`): the sweep does not
    /// scan or free inherited slots.
    zygote_entries_len: usize,
    /// Lane lasting handles surviving the last sweep; doubling bounds intra-module sweep cost.
    lasting_live: usize,
    /// Lasting handle allocations since the last sweep.
    lasting_since_sweep: usize,
    /// The handles of ended declarations that Lean values still hold, with the fields they lent: released once their
    /// holders are ([`Handles::sweep_retired`]).
    retired: Vec<ExternalEntry>,
    /// Retired handles still held after the last sweep; doubling bounds the cost of sweeping.
    retired_live: usize,
    local_slots: Vec<Slot>,
    local_entries: Vec<Option<ExternalEntry>>,
    /// Reusable slots, whose cached handle has no references outside its table.
    free_slots: Vec<usize>,
    /// Handle allocations before the next cache sweep.
    until_collection: usize,
    /// Immutable generated names shared across declarations and isolated realization contexts.
    generated_names: [FxHashMap<u32, Ref<'static, lean_rt::views::Name>>; 3],
    generated_prefixes: [Option<Ref<'static, lean_rt::views::Name>>; 3],
    /// Lean names of the engine's free variables, metavariables and universe metavariables, and back.
    pub fvar_name: FxHashMap<u32, NameKey>,
    pub fvar_of: NameMap<u32>,
    /// A conversion for `known_expr`: a variable the engine has none for fails it.
    known_only: bool,
    /// The engine's free variables of an ID Lean declared again with another type or value, oldest first.
    fvar_alts: NameMap<Vec<u32>>,
    /// Append-only log of `(id, x)` pairs added to `fvar_alts` in oldest-first order since the last reset.
    fvar_alts_log: Vec<(NameKey, u32)>,
    /// Changes with every variable `fvar_alts` gains, unique among all handles' (`next_alts_generation`).
    alts_generation: u64,
    /// Changes only when `fvar_alts` is cleared, unique among all handles' (`next_alts_generation`).
    alts_reset_gen: u64,
    /// Changes whenever `fvar_of` is mutated, unique among all handles' (`next_alts_generation`).
    fvar_map_gen: u64,
    /// Changes whenever metavariable bindings are swapped, exchanged across tasks, or cleared.
    context_swap_gen: u64,
    pub mvar_name: FxHashMap<u32, NameKey>,
    /// Incremented whenever `mvar_name`/`lmvar_name` mints a new `_leap_mvar`/`_leap_lmvar`
    /// binding (which inserts directly into `metavariable_names` without advancing `Renames`).
    generated_mvar_gen: u64,
    metavariable_names: MetavariableNames,
    /// Lean can declare a metavariable name after a term has already mentioned it. External handles for terms of
    /// another context resolve their native IDs against the current name binding on entry.
    rebound_names: bool,
    /// The metavariables and universe metavariables of each term `remap_external_expr` resolved in the declaration.
    term_mvars: FxHashMap<Expr, std::rc::Rc<(Vec<u32>, Vec<u32>)>>,
    scoped_aliases: Option<ScopedAliases>,
    /// Whether the declaration's synchronizations took up a value Lean code assigned to a metavariable: until one
    /// has, no term Lean code instantiates can hold a value of its own whose identity Lean's `instantiateMVars` keeps.
    pub lean_assigned_values: bool,
    pub lmvar_name: FxHashMap<u32, NameKey>,
    /// Lean's constructors of `Expr` (by tag) and `Level`, which compute `data`.
    pub expr_ctor: [u32; 12],
    pub level_ctor: [u32; 6],
    pub level_data_fn: u32,
}

#[derive(Clone, Default)]
struct Aliases {
    exprs: FxHashMap<u32, u32>,
    levels: FxHashMap<u32, u32>,
}

impl Aliases {
    fn is_empty(&self) -> bool {
        self.exprs.is_empty() && self.levels.is_empty()
    }
}

/// Conversions of external handles for one synchronized context and native metavariable state.
struct ScopedAliases {
    key: (Option<u64>, u64),
    exprs: FxHashMap<Expr, Expr>,
    levels: FxHashMap<Level, Level>,
}

impl Handles {
    pub(super) fn register_export(&mut self, region: lean_rt::region::Region) {
        self.images.insert_export(region.begin, region.size);
    }

    pub(super) fn immutable_image_contains(&mut self, images: &lean_rt::images::Images, address: usize) -> bool {
        self.images.update(images);
        self.images.contains(address)
    }

    pub(super) fn memory_counts(&self) -> serde_json::Value {
        serde_json::json!({"lastingTerms": self.lasting.len(), "localTerms": self.local.len(),
            "lastingLevels": self.lasting_lv.len(), "localLevels": self.local_lv.len(),
            "lastingSlots": self.slots.len(), "freeLastingSlots": self.free_lasting_slots.len(),
            "localSlots": self.local_slots.len(), "freeSlots": self.free_slots.len(), "retiredHandles": self.retired.len(),
            "converted": self.conv_tracked_len(), "reclaimedConversions": self.conv_reclaimed,
            "durable": self.durable.len(), "localDurable": self.local_durable.len(),
            "generatedNames": self.generated_names.iter().map(|names| names.len()).sum::<usize>(),
            "fvarNames": self.fvar_name.len(), "mvarNames": self.mvar_name.len(), "levelNames": self.lmvar_name.len(),
            "literalValues": self.lits.len(), "levelLists": self.lists.len()})
    }
    pub(crate) fn swap_context(&mut self, other: &mut Self) {
        self.swap_metavariable_context(other);
        macro_rules! fields { ($($f:ident),* $(,)?) => { $(std::mem::swap(&mut self.$f, &mut other.$f);)* } }
        fields!(fvar_name, fvar_of, fvar_alts, fvar_alts_log, alts_generation, alts_reset_gen, fvar_map_gen);
    }
    /// `swap_context` of the metavariable handles and the term conversions that may hold them, the free variables'
    /// handles kept: terms of the live local context still name their variables.
    pub(crate) fn swap_metavariable_context(&mut self, other: &mut Self) {
        self.applications.clear();
        other.applications.clear();
        self.equal_apps = None;
        other.equal_apps = None;
        self.context_swap_gen = next_alts_generation();
        other.context_swap_gen = next_alts_generation();
        macro_rules! fields { ($($f:ident),* $(,)?) => { $(std::mem::swap(&mut self.$f, &mut other.$f);)* } }
        fields!(conv, conv_rev, conversions, conv_collected, alpha_shared, mvar_name, lmvar_name, generated_mvar_gen, metavariable_names,
            rebound_names, scoped_aliases);
    }
    pub(super) fn context_swap_gen(&self) -> u64 { self.context_swap_gen }
    pub(super) fn invalidate_level_inputs(&mut self) {
        self.context_swap_gen = next_alts_generation();
        self.invalidate_aliases();
        if self.rebound_names { self.release_volatile_conversions(); }
    }

    pub(super) fn mvar_bindings(&self) -> &NameMap<u32> { &self.metavariable_names.exprs }
    pub(super) fn lmvar_bindings(&self) -> &NameMap<u32> { &self.metavariable_names.levels }
    pub(super) fn generated_mvar_gen(&self) -> u64 { self.generated_mvar_gen }
    pub(super) fn has_conv_expr(&self, addr: usize) -> bool { self.conv.contains_key(&addr) }
    pub(super) fn renames(&self) -> Renames { self.metavariable_names.history.clone() }

    /// An earlier context used this name. A redeclaration can keep that engine metavariable.
    pub(super) fn retired_mvar(&self, name: Ref<'_, lean_rt::views::Name>) -> Option<u32> {
        self.metavariable_names.retired_exprs.get(&NameRef(name)).copied()
    }

    /// The engine universe metavariable a restore retired the binding of Lean's universe metavariable `name` from.
    pub(super) fn retired_lmvar(&self, name: Ref<'_, lean_rt::views::Name>) -> Option<u32> {
        self.metavariable_names.retired_levels.get(&NameRef(name)).copied()
    }

    /// Record every binding of a Lean-owned name, even one whose declaration has not reached the engine.
    /// Engine-generated names encode the ID and are permanent for the declaration.
    pub(super) fn bind_lean_mvar(&mut self, name: NameKey, id: u32, level: bool) -> Option<u32> {
        let (bindings, retired) = self.metavariable_names.maps(level);
        let previous = bindings.insert(name.clone(), id);
        let retired = retired.remove(&name);
        if previous == Some(id) && retired.is_none() {
            return previous;
        }
        self.metavariable_names.history.push(name, previous, id, level);
        if previous.or(retired).is_some_and(|old| old != id) {
            self.rebind_mvar_name();
        }
        previous
    }

    pub(super) fn fork_task_bindings(&self) -> TaskBindings {
        TaskBindings { history: self.renames() }
    }

    pub(super) fn exchange_task_bindings(&mut self, task: &mut TaskBindings) {
        let history = self.renames();
        self.rebind_to(&task.history);
        task.history = history;
        self.context_swap_gen = next_alts_generation();
        // Scoped aliases depend on the task's synchronized context and named levels, and converted terms on both.
        self.invalidate_aliases();
        self.release_conversions();
    }

    /// Restore the bindings of a synchronized metavariable context. A conversion that reached no metavariable,
    /// universe metavariable, external handle or lazy value names what it named before: the expression store only
    /// grows within the declaration, and free variables keep their engine variables until `map_fvar` changes one.
    pub(super) fn rename_to(&mut self, to: &Renames) {
        if self.rebind_to(to) {
            self.invalidate_aliases();
            self.release_volatile_conversions();
        }
    }

    /// Undo bindings outside the shared history, then replay the target's bindings oldest first. Whether the history
    /// changed.
    fn rebind_to(&mut self, to: &Renames) -> bool {
        let (mut from, mut target) = (self.renames(), to.clone());
        if from.same(&target) { return false; }
        let mut rebound = false;
        let mut redo = Vec::new();
        while !from.same(&target) {
            let (f, t) = (from.len(), target.len());
            if f >= t {
                let r = from.0.clone().expect("a longer list");
                let (bindings, retired) = self.metavariable_names.maps(r.level);
                let key = &r.name;
                match r.prev {
                    Some(j) => { rebound |= bindings.insert(key.clone(), j).is_some_and(|old| old != j); }
                    None => {
                        if let Some(j) = bindings.remove(key) {
                            retired.insert(key.clone(), j);
                        }
                    }
                }
                from = r.rest.clone();
            }
            if t >= f {
                let r = target.0.clone().expect("a longer list");
                target = r.rest.clone();
                redo.push(r);
            }
        }
        for r in redo.iter().rev() {
            let (bindings, retired) = self.metavariable_names.maps(r.level);
            let key = &r.name;
            let previous = bindings.insert(key.clone(), r.next);
            rebound |= previous.or(retired.remove(key)).is_some_and(|old| old != r.next);
        }
        self.metavariable_names.history = to.clone();
        self.rebound_names |= rebound;
        true
    }

    /// The binding of a Lean metavariable name changed. An external handle made under an earlier binding may still
    /// be held by Lean code and must resolve that name in the current context when it comes back to the engine.
    fn rebind_mvar_name(&mut self) {
        self.rebound_names = true;
        self.invalidate_aliases();
        self.release_volatile_conversions();
    }

    fn invalidate_aliases(&mut self) {
        self.scoped_aliases = None;
    }

    /// The metavariable Lean binds the name of the engine's metavariable `old` to now, when another one.
    fn expr_alias(&self, old: u32) -> Option<u32> {
        let name = self.mvar_name.get(&old)?;
        self.metavariable_names.exprs.get(name).copied().filter(|&current| current != old)
    }

    /// The universe metavariable Lean binds the name of the engine's `old` to now, when another one.
    fn level_alias(&self, old: u32) -> Option<u32> {
        let name = self.lmvar_name.get(&old)?;
        self.metavariable_names.levels.get(name).copied().filter(|&current| current != old)
    }
    /// The ID-keyed caches surviving end_declaration may only refer to
    /// the owner's prefix. A subsequent job can reuse every other index.
    pub(super) fn verify_reader(&self, st: &crate::env::Store) {
        assert!(self.local.is_empty() && self.local_lv.is_empty());
        assert!(self.lasting.keys().chain(self.lits.keys()).all(|&id| st.ex.is_stable(Expr(id))));
        assert!(self.lasting_lv.keys().all(|&id| st.lv.is_stable(Level(id))));
        assert!(self.lists.keys().all(|&id| st.lv.list_is_stable(crate::level::Levels(id))));
        assert!(self.retained_lmvars.iter().all(|&name| st.names.is_stable(name)));
    }

    /// Terms, levels, literals and lists enter the lasting tables only
    /// after a stability check. Temporary names made while closing level
    /// metavariables belong to the job even when retention failed.
    pub(super) fn retire_reader_private(&mut self, st: &crate::env::Store) {
        self.retained_lmvars.retain(|&name| st.names.is_stable(name));
    }

    /// End the declaration: its handles become dead, its names are forgotten.
    pub fn end_declaration(&mut self) {
        crate::shared::clear_map(&mut self.applications);
        let _meter = super::meters::enter(super::meters::Kind::Terms);
        crate::shared::clear_set(&mut self.local_durable);
        // Drop host tables that may hold references to local handles before retiring them.
        self.release_conversions();
        crate::shared::clear_map(&mut self.conv);
        crate::shared::clear_map(&mut self.conv_rev);
        for bucket in &mut self.conversions { crate::shared::clear_vec(bucket); }
        // A dead handle's fields go once nothing else holds it: native code asks the host, which reports it dead.
        // Drain in reverse creation order so parents release their child handles first, then settle any remaining
        // intra-declaration parent->child chains before retaining genuinely escaped handles in `self.retired`.
        let mut still_live = Vec::new();
        for entry in self.local_entries.drain(..).rev().flatten() {
            if let Some(live) = entry.retire_if_used(K_DEAD) {
                still_live.push(live);
            }
        }
        while !still_live.is_empty() {
            let before = still_live.len();
            still_live.retain(|entry| !entry.is_unused());
            if still_live.len() == before { break; }
        }
        if !still_live.is_empty() {
            self.retired.extend(still_live);
        }
        self.sweep_retired();
        crate::shared::clear_map(&mut self.local);
        self.term_front.clear();
        crate::shared::clear_map(&mut self.local_lv);
        self.sweep_lasting();
        self.expr_data_cache.clear();
        crate::shared::clear_map(&mut self.level_data_cache);
        crate::shared::clear_map(&mut self.name_hash_cache);
        crate::shared::clear_vec(&mut self.local_slots);
        crate::shared::clear_vec(&mut self.local_entries);
        crate::shared::clear_vec(&mut self.free_slots);
        self.until_collection = 0;
        crate::shared::clear_map(&mut self.fvar_name);
        crate::shared::clear_name_map(&mut self.fvar_of);
        crate::shared::clear_name_map(&mut self.fvar_alts);
        crate::shared::clear_vec(&mut self.fvar_alts_log);
        let g = next_alts_generation();
        self.alts_generation = g;
        self.alts_reset_gen = g;
        self.fvar_map_gen = next_alts_generation();
        self.context_swap_gen = next_alts_generation();
        crate::shared::clear_map(&mut self.mvar_name);
        self.generated_mvar_gen = self.generated_mvar_gen.wrapping_add(1);
        crate::shared::clear_name_map(&mut self.metavariable_names.exprs);
        self.rebound_names = false;
        self.invalidate_aliases();
        crate::shared::clear_map(&mut self.term_mvars);
        self.lean_assigned_values = false;
        crate::shared::clear_map(&mut self.lmvar_name);
        crate::shared::clear_name_map(&mut self.metavariable_names.levels);
        self.metavariable_names.history = Renames::default();
        crate::shared::clear_name_map(&mut self.metavariable_names.retired_exprs);
        crate::shared::clear_name_map(&mut self.metavariable_names.retired_levels);
    }
}

/// A handle's slot: the store id, Lean's constructor index and the `data` once computed.
#[derive(Clone, Copy)]
struct Slot {
    id: u32,
    tag: u8,
    data: Option<u64>,
}

/// The bit of a slot index that marks the declaration's slots.
pub(super) const LOCAL: usize = 1 << 40;

const CONV_MVAR: u8 = 1;
const CONV_FVAR: u8 = 2;
const CONV_FVAR_ALT: u8 = 4;
const CONV_BUCKETS: usize = (CONV_MVAR | CONV_FVAR | CONV_FVAR_ALT) as usize + 1;

impl Handles {
    pub(super) fn fvar_alts_of(&self, id: Ref<'_, lean_rt::views::Name>) -> Option<&[u32]> {
        self.fvar_alts.get(&NameRef(id)).map(Vec::as_slice)
    }

    /// The engine's variable `x` for Lean's free variable ID `id` from now on. Converted terms that mention `id` stand
    /// for the variable it named before, so the conversions are released when that changes.
    pub fn map_fvar(&mut self, id: NameKey, x: u32) -> Option<u32> {
        let is_alt = self.fvar_alts.contains_key(&id);
        let old = self.fvar_of.insert(id, x);
        if old != Some(x) {
            self.equal_apps = None;
            self.fvar_map_gen = next_alts_generation();
            self.context_swap_gen = next_alts_generation();
            if old.is_some() {
                let _meter = super::meters::enter(super::meters::Kind::Terms);
                self.forget_bindings(if is_alt { CONV_FVAR_ALT } else { CONV_FVAR | CONV_FVAR_ALT });
            }
        }
        old
    }

    /// The engine's free variables of each ID Lean declared again, oldest first.
    pub fn fvar_alts(&self) -> &NameMap<Vec<u32>> {
        &self.fvar_alts
    }

    #[inline(always)]
    pub(super) fn has_rebound_names(&self) -> bool {
        self.rebound_names
    }

    /// Append-only log of `(id, x)` entries added to `fvar_alts` since the last reset.
    pub fn fvar_alts_log(&self) -> &[(NameKey, u32)] {
        &self.fvar_alts_log
    }

    /// The generation of `fvar_alts`: equal generations have the same variables.
    pub fn alts_generation(&self) -> u64 {
        self.alts_generation
    }

    /// The reset generation of `fvar_alts`: unchanged while `fvar_alts_log` only grows.
    pub fn alts_reset_gen(&self) -> u64 {
        self.alts_reset_gen
    }

    /// The generation of `fvar_of`: unchanged while no free variable mapping changes.
    pub fn fvar_map_gen(&self) -> u64 {
        self.fvar_map_gen
    }

    /// `x` is another engine variable of Lean's ID `id`, whose variable was `first` (the ID's first, if it has none
    /// besides).
    pub fn add_fvar_alt(&mut self, id: NameKey, first: u32, x: u32) {
        let is_new = !self.fvar_alts.contains_key(&id);
        if is_new {
            self.fvar_alts_log.push((id.clone(), first));
            self.fvar_alts_log.push((id.clone(), x));
            self.fvar_alts.insert(id, vec![first, x]);
        } else {
            self.fvar_alts_log.push((id.clone(), x));
            self.fvar_alts.get_mut(&id).expect("checked").push(x);
        }
        self.equal_apps = None;
        self.alts_generation = next_alts_generation();
    }

    #[inline]
    fn conv_tracked_len(&self) -> usize {
        self.conversions.iter().map(Vec::len).sum()
    }

    /// Forget the converted objects and the alpha-shared forms of handles, releasing them.
    pub fn release_conversions(&mut self) {
        self.equal_apps = None;
        let _meter = super::meters::enter(super::meters::Kind::Terms);
        for bucket in &mut self.conversions { bucket.clear(); }
        self.conv.clear();
        self.conv_rev.clear();
        self.conv_collected = 0;
        self.alpha_shared.clear();
    }

    /// Forget the conversions that depend on the bindings of metavariable names, and the alpha-shared forms of
    /// handles, releasing them.
    pub(super) fn release_volatile_conversions(&mut self) {
        let _meter = super::meters::enter(super::meters::Kind::Terms);
        self.forget_bindings(CONV_MVAR);
        self.alpha_shared.clear();
    }

    /// Keep a conversion while every binding it observed is still valid.
    #[inline]
    fn forget_bindings(&mut self, changed: u8) {
        self.equal_apps = None;
        for (deps, bucket) in self.conversions.iter_mut().enumerate() {
            if deps as u8 & changed != 0 {
                for o in bucket.drain(..) { self.conv.remove(&o.borrow().addr()); }
            }
        }
        self.conv_rev.clear();
        self.conv_collected = self.conv_collected.min(self.conv_tracked_len());
    }
    /// The most recent shared Lean `Expr` converted to native store term `e` (or its alpha-shared form),
    /// preserving pointer identity for `Sym`'s maximal sharing when exporting metavariable assignments.
    pub(super) fn conv_rev_expr(&self, e: Expr) -> Option<Obj<lean_rt::views::Expr>> {
        if !self.fvar_alts.is_empty() {
            return None;
        }
        match self.conv_rev.get(&e)? {
            ConvRev::Conversion { deps, slot } => self.conversions[*deps as usize].get(*slot)?.borrow().downcast().ok().map(|r| r.to_owned()),
            ConvRev::AlphaShared(addr) => self.alpha_shared.get(addr).map(|(_, form)| form.clone()),
            ConvRev::Persistent(form) => Some(form.clone()),
        }
    }

    /// The alpha-shared form recorded for term handle `handle`.
    pub(super) fn alpha_shared<T>(&self, handle: Ref<'_, T>) -> Option<Ref<'_, lean_rt::views::Expr>> {
        self.alpha_shared.get(&handle.addr()).map(|(_, form)| form.borrow())
    }
    /// Record `form` as the alpha-shared form of term handle `handle`.
    pub(super) fn set_alpha_shared(&mut self, handle: Obj, form: Obj<lean_rt::views::Expr>) {
        let addr = handle.borrow().addr();
        if let Some((k, _)) = handle.borrow().external_word() && k & 0xff == K_EXPR && self.fvar_alts.is_empty() {
            self.conv_rev.insert(Expr((k >> 32) as u32), ConvRev::AlphaShared(addr));
        }
        self.alpha_shared.insert(addr, (handle, form));
    }
    /// Children enter the memo before their parents. Walk backwards so releasing an unused parent also
    /// exposes children owned only by the memo, without traversing or rebuilding a live expression graph.
    fn collect_conversions(&mut self) {
        if self.equal_apps.as_ref().is_some_and(|(x, y)| x.borrow().erase().is_sole_reference() || y.borrow().erase().is_sole_reference()) {
            self.equal_apps = None;
        }
        self.conv_rev.clear();
        let before = self.conv_tracked_len();
        // Each parent's mask contains every bit in its children. Descending
        // mask order, then reverse insertion order, releases parents first.
        for bucket in self.conversions.iter_mut().rev() {
            let mut kept = Vec::with_capacity(bucket.len());
            for o in std::mem::take(bucket).into_iter().rev() {
                if o.borrow().is_sole_reference() {
                    self.conv.remove(&o.borrow().addr());
                } else {
                    kept.push(o);
                }
            }
            kept.reverse();
            *bucket = kept;
        }
        self.conv_collected = self.conv_tracked_len();
        self.conv_reclaimed += before - self.conv_collected;
    }
    /// The handle of local slot `i`, while it is still that slot's (`make_lasting` moves handles to lasting slots).
    fn local_handle(&self, i: usize) -> Option<(usize, &ExternalEntry)> {
        let entry = self.local_entries[i].as_ref()?;
        match kind_of(entry.object()) {
            Some((k, HandleSlot::Local(j))) if j == i => Some((k, entry)),
            _ => None,
        }
    }
    fn collect_unused(&mut self) {
        self.applications.clear();
        self.term_front.clear();
        let _meter = super::meters::enter(super::meters::Kind::Terms);
        let mut todo: Vec<usize> = self.local.values().chain(self.local_lv.values()).filter(|&&d| d & LOCAL != 0).map(|&d| d & !LOCAL)
            .filter(|&i| self.local_handle(i).is_some_and(|(_, entry)| entry.is_unused())).collect();
        while let Some(i) = todo.pop() {
            // Slots may be queued by several shared fields; look up the owning table before reading the object.
            let Some((k, entry)) = self.local_handle(i) else { continue; };
            if !entry.is_unused() { continue; }
            let id = self.local_slots[i].id;
            let map = if k == K_EXPR { &mut self.local } else { &mut self.local_lv };
            if map.get(&id) != Some(&(i | LOCAL)) { continue; }
            map.remove(&id);
            let mut entry = self.local_entries[i].take().expect("a live handle's slot");
            self.free_slots.push(i);
            for field in entry.take_fields().into_iter().flatten() {
                let mut children_to_release = vec![field.borrow()];
                while let Some(child) = children_to_release.pop() {
                    if child.is_scalar() { continue; }
                    match kind_of(child) {
                        Some((K_EXPR | K_LEVEL, HandleSlot::Local(j))) => todo.push(j),
                        _ if child.is_sole_reference() => children_to_release.extend(child.children()),
                        _ => {}
                    }
                }
            }
        }
        self.sweep_retired();
        // Nonpersistent objects can reuse addresses after the cache releases them.
        self.local_durable.clear();
    }
    /// Release the retired handles nothing holds any more, once their number has doubled since the last sweep.
    /// Releasing one can leave another so, for the next sweep.
    fn sweep_retired(&mut self) {
        if self.retired.len() < self.retired_live.saturating_mul(2).max(256) { return; }
        self.release_retired();
    }
    /// Release the retired handles nothing holds any more, looping until cascading field drops settle.
    fn release_retired(&mut self) {
        while !self.retired.is_empty() {
            let before = self.retired.len();
            self.retired.retain(|entry| !entry.is_unused());
            if self.retired.len() == before { break; }
        }
        self.retired_live = self.retired.len();
        let cap_target = self.retired_live.saturating_mul(2).max(256);
        if self.retired.capacity() > cap_target.saturating_mul(2) {
            self.retired.shrink_to(cap_target);
        }
    }
    fn allocation(&mut self) {
        if self.until_collection == 0 {
            self.collect_unused();
            self.until_collection = self.local.len().saturating_add(self.local_lv.len()).max(65536);
        }
        self.until_collection -= 1;
    }
    /// Isolate zygote-inherited lasting handle tables for a forked lane so intra-module sweeps
    /// and new lasting allocations do not CoW-dirty zygote slots or persistent address bitmaps.
    pub(super) fn layer_for_lane(&mut self) {
        self.durable.layer_for_lane();
        self.zygote_entries_len = self.entries.len();
        self.lasting_live = 0;
        self.lasting_since_sweep = 0;
        // Forget inherited free slot indices without touching the zygote Vec buffer so new
        // lasting slots append to lane-owned tail entries instead of dirtying zygote pages.
        let inherited_free = std::mem::take(&mut self.free_lasting_slots);
        std::mem::forget(inherited_free);
    }
    /// Release unused lane-allocated lasting handles between declarations once enough have accumulated,
    /// using doubling over surviving lane handles to keep per-declaration sweep cost amortized O(1).
    fn sweep_lasting(&mut self) {
        if self.lasting_since_sweep < self.lasting_live.max(2048) { return; }
        self.collect_lasting_from(self.zygote_entries_len);
        self.lasting_live = self.entries[self.zygote_entries_len..].iter().filter(|e| e.is_some()).count();
        self.lasting_since_sweep = 0;
    }
    /// Saved Lean values own their handles independently of the cache. Release unread projected fields
    /// when a module ends, following newly unreferenced children without revisiting retained graphs.
    pub(super) fn collect_lasting(&mut self) {
        self.collect_lasting_from(self.zygote_entries_len);
        self.lasting_live = self.entries[self.zygote_entries_len..].iter().filter(|e| e.is_some()).count();
        self.lasting_since_sweep = 0;
    }
    fn collect_lasting_from(&mut self, start: usize) {
        self.applications.clear();
        self.term_front.clear();
        let _meter = super::meters::enter(super::meters::Kind::Terms);
        self.release_retired();
        // The declaration's ids of terms made lasting (`make_lasting`) still find their handles.
        let pinned: FxHashSet<usize> = if self.local.is_empty() && self.local_lv.is_empty() {
            FxHashSet::default()
        } else {
            self.local.values().chain(self.local_lv.values()).copied().filter(|&d| d & LOCAL == 0).collect()
        };
        let unused = |entry: &Option<ExternalEntry>| entry.as_ref().is_some_and(ExternalEntry::is_unused);
        loop {
            let mut todo: Vec<usize> = self.entries[start..].iter().enumerate()
                .filter_map(|(offset, entry)| {
                    let i = start + offset;
                    (unused(entry) && !pinned.contains(&i)).then_some(i)
                }).collect();
            while let Some(i) = todo.pop() {
                if i < start || !unused(&self.entries[i]) || pinned.contains(&i) { continue; }
                let id = self.slots[i].id;
                let mut entry = self.entries[i].take().expect("an unused handle");
                let expr = external_handle(entry.object()).is_some_and(|(k, _)| k == K_EXPR);
                let map = if expr { &mut self.lasting } else { &mut self.lasting_lv };
                if map.get(&id) == Some(&i) { map.remove(&id); }
                self.free_lasting_slots.push(i);
                for field in entry.take_fields().into_iter().flatten() {
                    let mut children_to_release = vec![field.borrow()];
                    while let Some(child) = children_to_release.pop() {
                        if child.is_scalar() { continue; }
                        match kind_of(child) {
                            Some((K_EXPR | K_LEVEL, slot)) => if let HandleSlot::Global(j) = slot && j >= start { todo.push(j); },
                            _ if child.is_sole_reference() => children_to_release.extend(child.children()),
                            _ => {}
                        }
                    }
                }
            }
            if !self.collect_field_values() { break; }
        }
    }
    /// Preserve shared children as well as roots, so materialization keeps the sharing of saved Lean values.
    fn collect_field_values(&mut self) -> bool {
        self.lits.retain(|_, value| {
            let value = value.borrow();
            !value.is_sole_reference() || {
                let child = value.field(0);
                !child.is_scalar() && !child.is_sole_reference()
            }
        });
        let before = self.lists.len();
        let (slots, indexed) = (&self.slots, &self.lasting_lv);
        self.lists.retain(|_, value| {
            let mut list = value.borrow();
            if list.is_scalar() { return true; }
            while !list.is_scalar() {
                if !list.is_sole_reference() { return true; }
                let level = list.field(0);
                if !level.is_scalar() {
                    // Several handles can denote one persisted level. A rebuilt list must reuse this handle.
                    let Some((K_LEVEL, HandleSlot::Global(slot))) = kind_of(level) else { return true; };
                    if indexed.get(&slots[slot].id) != Some(&slot) { return true; }
                }
                list = list.field(1);
            }
            false
        });
        // Dropping a list can expose universe handles owned only by their cache.
        before != self.lists.len()
    }
    /// Index lasting slot `slot`, the handle of `id`.
    fn cache_lasting(&mut self, kind: usize, id: u32, slot: usize) {
        if kind == K_EXPR {
            if self.lasting.insert(id, slot).is_some() {
                self.applications.clear();
                self.term_front.clear();
            } else {
                self.term_front.put(id, slot);
            }
        } else {
            self.lasting_lv.insert(id, slot);
        }
    }
    #[cfg(test)]
    pub(super) fn local_count(&self) -> usize { self.local_slots.len() }
    #[inline(always)]
    fn slot(&mut self, d: usize) -> &mut Slot {
        if d & LOCAL != 0 { &mut self.local_slots[d & !LOCAL] } else { &mut self.slots[d] }
    }
    #[inline(always)]
    pub(super) fn slot_tag(&self, d: usize) -> usize {
        if d & LOCAL != 0 { self.local_slots[d & !LOCAL].tag as usize } else { self.slots[d].tag as usize }
    }
    #[inline(always)]
    pub(super) fn slot_data(&self, d: usize) -> Option<u64> {
        if d & LOCAL != 0 { self.local_slots[d & !LOCAL].data } else { self.slots[d].data }
    }
    #[inline(always)]
    pub(super) fn has_expr_handle(&self, e: Expr) -> bool {
        self.lasting.contains_key(&e.0) || self.local.contains_key(&e.0)
    }
    #[inline(always)]
    pub(super) fn has_projected_field(&self, o: Ref<'_>, d: usize, i: usize) -> bool {
        self.entry(d).field_of(o, i).is_some()
    }
    #[inline(always)]
    pub(super) fn is_retained_lmvar(&self, n: crate::name::Name) -> bool {
        !self.retained_lmvars.is_empty() && self.retained_lmvars.contains(&n)
    }
    /// The handle of live slot `d`.
    #[inline(always)]
    fn handle(&self, d: usize) -> Ref<'_> {
        self.entry(d).object()
    }
    #[inline(always)]
    fn entry(&self, d: usize) -> &ExternalEntry {
        let entry = if d & LOCAL != 0 {
            lean_rt::obj::mark_impure();
            &self.local_entries[d & !LOCAL]
        } else {
            &self.entries[d]
        };
        entry.as_ref().expect("a live handle's slot")
    }
    fn entry_mut(&mut self, d: usize) -> &mut ExternalEntry {
        let entry = if d & LOCAL != 0 { &mut self.local_entries[d & !LOCAL] } else { &mut self.entries[d] };
        entry.as_mut().expect("a live handle's slot")
    }
    /// A new slot of store id `id` and Lean's constructor index `tag`, with the handle `entry` makes for its index.
    fn new_slot(&mut self, lasting: bool, id: u32, tag: usize, entry: impl FnOnce(&mut Self, usize) -> ExternalEntry) -> usize {
        let s = Slot { id, tag: tag as u8, data: None };
        let d = if lasting {
            self.lasting_since_sweep += 1;
            if let Some(i) = self.free_lasting_slots.pop() {
                self.slots[i] = s;
                i
            } else {
                self.slots.push(s);
                self.entries.push(None);
                self.slots.len() - 1
            }
        } else if let Some(i) = self.free_slots.pop() {
            self.local_slots[i] = s;
            i | LOCAL
        } else {
            self.local_slots.push(s);
            self.local_entries.push(None);
            (self.local_slots.len() - 1) | LOCAL
        };
        let entry = entry(self, d);
        if d & LOCAL != 0 { self.local_entries[d & !LOCAL] = Some(entry) } else { self.entries[d] = Some(entry) }
        d
    }
}

fn expr_tag(n: E) -> usize {
    match n {
        E::BVar(_) => tags::BVAR,
        E::FVar(_) => tags::FVAR,
        E::MVar(_) => tags::MVAR,
        E::Sort(_) => tags::SORT,
        E::Const(..) => tags::CONST,
        E::App(..) => tags::APP,
        E::Lam(..) => tags::LAM,
        E::Pi(..) => tags::FORALL,
        E::Let(..) => tags::LET,
        E::Nat(_) | E::BigNat(_) | E::Str(_) => tags::LIT,
        E::Proj(..) => tags::PROJ,
        E::MData(..) => tags::MDATA,
    }
}
fn level_tag(n: LNode) -> usize {
    match n {
        LNode::Zero => 0,
        LNode::Succ(_) => 1,
        LNode::Max(..) => 2,
        LNode::IMax(..) => 3,
        LNode::Param(_) => 4,
        LNode::MVar(_) => 5,
    }
}

/// Persist the term handles in a retired constant's info and move them to lasting slots.
/// `previous` is another view of the constant whose shared subtrees already have lasting handles.
pub fn make_lasting<C: Core>(h: &mut MetaHost<C>, root: Ref, previous: Ref) -> R<()> {
    let _meter = super::meters::enter(super::meters::Kind::Terms);
    if root.same(previous) || root.is_scalar() { return Ok(()); }
    // Only this traversal keeps transient addresses live; later states may reuse them.
    h.hs.local_durable.clear();
    h.hs.images.update(&h.im);
    let mut todo = vec![(root, previous)];
    while let Some((o, previous)) = todo.pop() {
        if o.same(previous) || o.is_scalar() {
            continue;
        }
        // Image subgraphs contain only stock Lean objects, never native context handles.
        let address = o.addr();
        if h.hs.images.contains(address) { continue; }
        let fresh = if o.is_persistent() { h.hs.durable.insert(address) }
            else { h.hs.local_durable.insert(address) };
        if !fresh { continue; }
        if !o.is_external() {
            let prior = previous.children_slice();
            todo.extend(o.children_slice().iter().enumerate().map(|(i, &field)| (field, prior.get(i).copied().unwrap_or(Ref::scalar(0)))));
            continue;
        }
        let Some((k @ (K_EXPR | K_LEVEL), HandleSlot::Local(i))) = kind_of(o) else { continue; };
        let (local_id, t) = (h.hs.local_slots[i].id, h.hs.local_slots[i].tag);
        let id = local_id;
        let mut retained = FxHashMap::default();
        let id = if k == K_EXPR {
            let e = Expr(id);
            let st = h.elab_held().m.st_ref();
            if st.ex.has_fvar(e) || st.ex.has_mvar(e) {
                return trap("a retired constant holds a term of the declaration's local context");
            }
            let e = if st.ex.has_lmvar(e) { retain_expr_lmvars(h, e, &mut retained, &mut FxHashMap::default()) } else { e };
            h.elab_held().m.st().persist(e).expect("the persistent segment is full").0
        } else {
            let l = retain_lmvars(h, Level(id), &mut retained);
            h.elab_held().m.st().lv.persist(l).expect("the persistent segment is full").0
        };
        h.hs.applications.clear();
        h.hs.term_front.clear();
        let st = h.elab_held().m.st_ref();
        if !(if k == K_EXPR { st.ex.is_stable(Expr(id)) } else { st.lv.is_stable(Level(id)) }) {
            return trap("a reader-private handle cannot be made lasting in place");
        }
        // The handle's entry moves to a lasting slot, with the fields it lent; the local id finds it there.
        let word = handle_word(k, h.hs.owner, t, id);
        let slot = h.hs.new_slot(true, id, t as usize,
            |hs, slot| hs.local_entries[i].take().expect("a live handle's slot").move_to(word, slot));
        h.hs.free_slots.push(i);
        if k == K_EXPR { h.hs.local.insert(local_id, slot); } else { h.hs.local_lv.insert(local_id, slot); }
        h.hs.cache_lasting(k, id, slot);
    }
    Ok(())
}

/// `l` with each universe metavariable a retained one (`Handles::retained_lmvars`), the same for the same
/// metavariable (`retained`).
fn retain_lmvars<C: Core>(h: &mut MetaHost<C>, l: Level, retained: &mut FxHashMap<u32, Level>) -> Level {
    let lv = &h.elab_held().m.st_ref().lv;
    if !lv.has_mvar(l) {
        return l;
    }
    match lv.get(l) {
        LNode::MVar(m) => {
            if let Some(&r) = retained.get(&m) {
                return r;
            }
            let k = h.hs.retained_lmvars.len() as u64;
            let names = &mut h.elab_held().m.st().names;
            let base = names.str(crate::name::Name::ANON, "_leap_retained_lmvar");
            let n = names.num(base, k);
            h.hs.retained_lmvars.insert(n);
            let r = h.elab_held().m.st().lv.param(n);
            retained.insert(m, r);
            r
        }
        LNode::Succ(a) => {
            let a = retain_lmvars(h, a, retained);
            h.elab_held().m.st().lv.succ(a)
        }
        LNode::Max(a, b) | LNode::IMax(a, b) => {
            let imax = matches!(lv.get(l), LNode::IMax(..));
            let (a, b) = (retain_lmvars(h, a, retained), retain_lmvars(h, b, retained));
            let lv = &mut h.elab_held().m.st().lv;
            if imax { lv.imax_raw(a, b) } else { lv.max_raw(a, b) }
        }
        LNode::Zero | LNode::Param(_) => l,
    }
}

/// `e` (without free variables or term metavariables) with its universe metavariables retained (`retain_lmvars`).
fn retain_expr_lmvars<C: Core>(h: &mut MetaHost<C>, e: Expr, retained: &mut FxHashMap<u32, Level>, memo: &mut FxHashMap<Expr, Expr>) -> Expr {
    if !h.elab_held().m.st_ref().ex.has_lmvar(e) {
        return e;
    }
    if let Some(&r) = memo.get(&e) {
        return r;
    }
    let n = h.elab_held().m.st_ref().get(e);
    let r = match n {
        E::Sort(l) => {
            let l = retain_lmvars(h, l, retained);
            h.elab_held().m.st().sort(l)
        }
        E::Const(c, us) => {
            let us: Vec<Level> = h.elab_held().m.st_ref().lv.list_get(us).to_vec();
            let us: Vec<Level> = us.into_iter().map(|u| retain_lmvars(h, u, retained)).collect();
            h.elab_held().m.st().cnst(c, &us)
        }
        E::App(f, a) => {
            let (f, a) = (retain_expr_lmvars(h, f, retained, memo), retain_expr_lmvars(h, a, retained, memo));
            h.elab_held().m.st().app(f, a)
        }
        E::Lam(x, bi, t, b) => {
            let (t, b) = (retain_expr_lmvars(h, t, retained, memo), retain_expr_lmvars(h, b, retained, memo));
            h.elab_held().m.st().lam(x, bi, t, b)
        }
        E::Pi(x, bi, t, b) => {
            let (t, b) = (retain_expr_lmvars(h, t, retained, memo), retain_expr_lmvars(h, b, retained, memo));
            h.elab_held().m.st().pi(x, bi, t, b)
        }
        E::Let(x, t, v, b, nd) => {
            let (t, v, b) = (retain_expr_lmvars(h, t, retained, memo), retain_expr_lmvars(h, v, retained, memo), retain_expr_lmvars(h, b, retained, memo));
            h.elab_held().m.st().mk(E::Let(x, t, v, b, nd))
        }
        E::MData(kv, y) => {
            let y = retain_expr_lmvars(h, y, retained, memo);
            h.elab_held().m.st().mk(E::MData(kv, y))
        }
        E::Proj(s2, i, y) => {
            let y = retain_expr_lmvars(h, y, retained, memo);
            h.elab_held().m.st().mk(E::Proj(s2, i, y))
        }
        _ => e,
    };
    memo.insert(e, r);
    r
}

/// The handle of store term `e`.
#[inline]
pub fn expr<C: Core>(h: &mut MetaHost<C>, e: Expr) -> Obj {
    term(h, e).erase()
}

/// The handle of store term `e`, a Lean `Expr`.
#[inline]
pub fn term<C: Core>(h: &mut MetaHost<C>, e: Expr) -> Obj<lean_rt::views::Expr> {
    let _meter = super::meters::enter(super::meters::Kind::Terms);
    if let Some(d) = h.hs.term_front.get(e.0) {
        if d & LOCAL != 0 {
            lean_rt::obj::mark_impure();
            return h.hs.local_entries[d & !LOCAL].as_ref().expect("a live handle's slot").object_as::<lean_rt::views::Expr>().to_owned();
        }
        return h.hs.entries[d].as_ref().expect("a live handle's slot").object_as::<lean_rt::views::Expr>().to_owned();
    }
    let lasting = h.elab_held().m.st_ref().ex.is_stable(e);
    if lasting {
        let d = match h.hs.lasting.get(&e.0) {
            Some(&d) => { h.hs.term_front.put(e.0, d); d }
            None => expr_uncached(h, e, true),
        };
        h.hs.entries[d].as_ref().expect("a live handle's slot").object_as::<lean_rt::views::Expr>().to_owned()
    } else {
        lean_rt::obj::mark_impure();
        let d = match h.hs.local.get(&e.0) {
            Some(&d) => {
                if d & LOCAL != 0 { h.hs.term_front.put(e.0, d); }
                d
            }
            None => expr_uncached(h, e, false),
        };
        h.hs.entry(d).object_as::<lean_rt::views::Expr>().to_owned()
    }
}

/// The slot of the handle of store term `e`.
#[inline(always)]
fn term_slot<C: Core>(h: &mut MetaHost<C>, e: Expr) -> usize {
    let _meter = super::meters::enter(super::meters::Kind::Terms);
    if let Some(d) = h.hs.term_front.get(e.0) {
        if d & LOCAL != 0 { lean_rt::obj::mark_impure(); }
        return d;
    }
    let lasting = h.elab_held().m.st_ref().ex.is_stable(e);
    if !lasting { lean_rt::obj::mark_impure(); }
    let map = if lasting { &h.hs.lasting } else { &h.hs.local };
    match map.get(&e.0) {
        Some(&d) => {
            if lasting || (d & LOCAL != 0) { h.hs.term_front.put(e.0, d); }
            d
        }
        None => expr_uncached(h, e, lasting),
    }
}

/// Make the objects that present the engine's terms to Lean code (handles, level lists, literals, metadata) without
/// counting them: stock's Lean code holds the terms themselves, and the engine counted the work that made them
/// (ideas/heartbeats.md, rule 2). The objects of persisted terms are kept for the process, so counting them would
/// also make a command's count depend on the modules its process ran before (rule 6).
pub(super) fn uncounted<T>(f: impl FnOnce() -> T) -> T {
    let beats = lean_rt::obj::heartbeats();
    let r = f();
    lean_rt::obj::set_heartbeats(beats);
    r
}

/// The slot of a new handle, which its slot keeps.
fn new_handle(h: &mut Handles, kind: usize, id: u32, lasting: bool, t: usize) -> usize {
    let word = handle_word(kind, h.owner, t as u8, id);
    let d = h.new_slot(lasting, id, t, |_, d| uncounted(|| ExternalEntry::new(word, d, t)));
    if lasting { h.cache_lasting(kind, id, d); }
    else if kind == K_EXPR { h.local.insert(id, d); h.term_front.put(id, d); }
    else { h.local_lv.insert(id, d); }
    d
}

#[cold]
#[inline(never)]
fn expr_uncached<C: Core>(h: &mut MetaHost<C>, e: Expr, lasting: bool) -> usize {
    if !lasting { h.hs.allocation(); }
    let t = expr_tag(h.elab_held().m.st_ref().get(e));
    new_handle(&mut h.hs, K_EXPR, e.0, lasting, t)
}

pub fn level<C: Core>(h: &mut MetaHost<C>, l: Level) -> Obj<lean_rt::views::Level> {
    // Lean IR can copy a known nullary constructor without retaining it.
    if l == crate::level::LevelStore::ZERO { return Obj::<lean_rt::views::Level>::zero_impl(); }
    let _meter = super::meters::enter(super::meters::Kind::Terms);
    let lasting = h.elab_held().m.st_ref().lv.is_stable(l);
    let map = if lasting { &h.hs.lasting_lv } else { &h.hs.local_lv };
    let d = match map.get(&l.0) {
        Some(&d) => d,
        None => level_uncached(h, l, lasting),
    };
    h.hs.entry(d).object_as::<lean_rt::views::Level>().to_owned()
}

#[cold]
#[inline(never)]
fn level_uncached<C: Core>(h: &mut MetaHost<C>, l: Level, lasting: bool) -> usize {
    if !lasting { h.hs.allocation(); }
    let t = match h.elab_held().m.st_ref().lv.get(l) {
        LNode::Param(n) if h.hs.retained_lmvars.contains(&n) => level_tag(LNode::MVar(0)),
        n => level_tag(n),
    };
    new_handle(&mut h.hs, K_LEVEL, l.0, lasting, t)
}

fn levels<C: Core>(h: &mut MetaHost<C>, ls: Levels) -> Obj {
    if let Some(value) = h.hs.lists.get(&ls.0) {
        return value.clone();
    }
    let v: Vec<Level> = h.elab_held().m.st_ref().lv.list_get(ls).to_vec();
    let mut l = Obj::scalar(0);
    for u in v.into_iter().rev() {
        let u = level(h, u).erase();
        l = uncounted(|| Obj::ctor(1, [u, l], 0));
    }
    if h.elab_held().m.st_ref().lv.list_is_stable(ls) {
        h.hs.lists.insert(ls.0, l.clone());
    }
    l
}

/// A generation of `Handles::fvar_alts` no handles had before.
fn next_alts_generation() -> u64 {
    static NEXT: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(1);
    NEXT.fetch_add(1, std::sync::atomic::Ordering::Relaxed)
}

/// The Lean name of an engine free variable, metavariable or universe metavariable,
/// returning `(key, is_new, replaced_back_id)`.
fn var_name_ex(map: &mut FxHashMap<u32, NameKey>, back: &mut NameMap<u32>,
    generated: &mut FxHashMap<u32, Ref<'static, lean_rt::views::Name>>, prefix_obj: &mut Option<Ref<'static, lean_rt::views::Name>>,
    prefix: &str, i: u32) -> (NameKey, bool, Option<u32>) {
    if let Some(key) = map.get(&i) {
        return (key.clone(), false, None);
    }
    let name = *generated.entry(i).or_insert_with(|| {
        let prefix = *prefix_obj.get_or_insert_with(|| lean_rt::name::cached_name_str(lean_rt::name::anonymous(), prefix));
        lean_rt::name::cached_name_num(prefix, i as usize)
    });
    let key = NameKey::of(name);
    map.insert(i, key.clone());
    let prev = back.insert(key.clone(), i);
    (key, true, prev)
}

/// The Lean name of an engine free variable, metavariable or universe metavariable.
fn var_name(map: &mut FxHashMap<u32, NameKey>, back: &mut NameMap<u32>,
    generated: &mut FxHashMap<u32, Ref<'static, lean_rt::views::Name>>, prefix_obj: &mut Option<Ref<'static, lean_rt::views::Name>>,
    prefix: &str, i: u32) -> NameKey {
    var_name_ex(map, back, generated, prefix_obj, prefix, i).0
}
impl Handles {
    /// Probe the metavariable maps.
    pub(super) fn known_mvar(&self, name: Ref<'_, lean_rt::views::Name>, level: bool) -> Option<u32> {
        let map = if level { &self.metavariable_names.levels } else { &self.metavariable_names.exprs };
        map.get(&NameRef(name)).copied()
    }

    /// Whether `name` is the name the engine gave its metavariable `i`.
    pub fn generated_mvar_name(&self, i: u32, name: Ref<'_, lean_rt::views::Name>) -> bool {
        self.generated_names[1].get(&i).is_some_and(|&o| lean_rt::name::eq(o, name))
    }

    /// The engine metavariable that supplied this name, independent of the current context's binding.
    pub(super) fn generated_mvar_id(&self, name: Ref<'_, lean_rt::views::Name>) -> Option<u32> {
        let lean_rt::views::NameView::Num(n) = name.view() else { return None };
        let i = n.i().to_machine::<u32>()?;
        self.generated_mvar_name(i, name).then_some(i)
    }

    /// Name a metavariable created by Lean's `MkBinding` from its caller's name generator.
    pub(super) fn binding_mvar_name(&mut self, i: u32, name: Obj<lean_rt::views::Name>) {
        assert!(!self.mvar_name.contains_key(&i));
        let key = NameKey::from_owned(name);
        self.mvar_name.insert(i, key.clone());
        self.bind_lean_mvar(key, i, false);
    }
}

/// The Lean name of the engine's free variable `i`, a reference of its own to the name the map borrows.
pub fn fvar_name<C: Core>(h: &mut MetaHost<C>, i: u32) -> Obj<lean_rt::views::Name> {
    if let Some(index) = i.checked_sub(crate::meta::synth::TC_FVAR_BASE) {
        // Table keys use loose free variables to number the goal's assignable metavariables.
        let names = &mut h.elab_held().m.st().names;
        let prefix = names.of("_tc");
        let name = names.num(prefix, u64::from(index));
        return lean_name_owned(h, name);
    }
    if let Some(name) = h.hs.fvar_name.get(&i) {
        return name.name().to_owned();
    }
    let root = h.elab_held().m.st_ref().fvar_root(i);
    let prev_len = h.hs.fvar_of.len();
    let name = var_name(&mut h.hs.fvar_name, &mut h.hs.fvar_of, &mut h.hs.generated_names[0],
        &mut h.hs.generated_prefixes[0], "_leap_fvar", root);
    if h.hs.fvar_of.len() != prev_len {
        h.hs.fvar_map_gen = next_alts_generation();
    }
    if i != root {
        h.hs.fvar_name.insert(i, name.clone());
        h.hs.add_fvar_alt(name.clone(), root, i);
    }
    name.into_inner()
}
/// The Lean name of the engine's metavariable `i`, as [`fvar_name`].
pub fn mvar_name<C: Core>(h: &mut MetaHost<C>, i: u32) -> Obj<lean_rt::views::Name> {
    let (key, is_new, prev_back) = var_name_ex(
        &mut h.hs.mvar_name, &mut h.hs.metavariable_names.exprs,
        &mut h.hs.generated_names[1], &mut h.hs.generated_prefixes[1], "_leap_mvar", i,
    );
    if is_new {
        if prev_back.is_some_and(|prev| prev != i) {
            h.hs.context_swap_gen = next_alts_generation();
        }
        h.hs.generated_mvar_gen = h.hs.generated_mvar_gen.wrapping_add(1);
    }
    key.into_inner()
}
/// Naming a level for hashing, comparison or a saved diagnostic leaves the active
/// context alone. Only an input or a projection requests a declaration for writeback.
pub(super) fn level_name<C: Core>(h: &mut MetaHost<C>, i: u32) -> Obj<lean_rt::views::Name> {
    let (key, is_new, prev_back) = var_name_ex(
        &mut h.hs.lmvar_name, &mut h.hs.metavariable_names.levels,
        &mut h.hs.generated_names[2], &mut h.hs.generated_prefixes[2], "_leap_lmvar", i,
    );
    if is_new {
        if prev_back.is_some_and(|prev| prev != i) {
            h.hs.context_swap_gen = next_alts_generation();
        }
        h.hs.generated_mvar_gen = h.hs.generated_mvar_gen.wrapping_add(1);
    }
    key.into_inner()
}

pub(super) fn bi_byte(b: BI) -> u64 {
    match b {
        BI::Default => 0,
        BI::Implicit => 1,
        BI::StrictImplicit => 2,
        BI::Inst => 3,
    }
}

/// The engine term or universe level a live handle `o` stands for: `(kind, id)`.
#[inline(always)]
pub(super) fn handle_id(o: Ref) -> R<(usize, u32)> {
    let (k, _) = live(o)?;
    if k != K_EXPR && k != K_LEVEL {
        return trap(format!("an external object of kind {k} as a handle"));
    }
    Ok((k, handle_store_id(o)))
}

/// `o` as a `T`, checked in its outermost object.
#[inline(always)]
fn typed<T: lean_rt::verified::Shape>(o: Ref<'_>) -> R<Ref<'_, T>> {
    o.downcast().or_else(trap)
}

/// The kind (without owner/store id), data word, and store id of `o` when it is a live external object;
/// `Ok(None)` for a non-external object, `Err` for a retired (`K_DEAD`) handle.
#[inline(always)]
fn live_external(o: Ref) -> R<Option<(usize, usize, u32)>> {
    let Some((k_full, d)) = o.external_word() else { return Ok(None) };
    let k = k_full & 0xff;
    if k == K_DEAD {
        return trap("use of an engine term from an earlier declaration");
    }
    Ok(Some((k, d, (k_full >> 32) as u32)))
}

/// The kind and data of a live external object (a handle's data is its slot index).
#[inline(always)]
fn live(o: Ref) -> R<(usize, usize)> {
    let Some((k, d, _)) = live_external(o)? else { return trap("an engine term expected") };
    Ok((k, d))
}

/// Construct an application directly in the term store when both children are native views. The returned
/// handle shares the store's immutable term and its cached fields, including unchanged application spines.
/// Non-handle external views (lazy value roots) stay verbatim in the Lean `Expr.app` object so `(Expr.app f a)` keeps
/// `f` and `a`'s pointer identity.
#[inline(always)]
pub fn app<C: Core>(rt: &mut Rt<MetaHost<C>>, f: Obj, a: Obj) -> R<Obj> {
    if let Some((fk_full, _)) = f.borrow().external_word()
        && let Some((ak_full, _)) = a.borrow().external_word()
    {
        let (fk, ak) = (fk_full & 0xff, ak_full & 0xff);
        if fk == K_DEAD || ak == K_DEAD {
            return trap("use of an engine term from an earlier declaration");
        }
        if fk == K_EXPR && ak == K_EXPR {
            let (f_id, a_id) = ((fk_full >> 32) as u32, (ak_full >> 32) as u32);
            let d = if let Some(&result) = rt.host.hs.applications.get(&(f_id, a_id)) {
                result
            } else {
                app_miss(rt, f_id, a_id)
            };
            let out = rt.host.hs.handle(d).to_owned();
            drop((f, a));
            return Ok(out);
        }
    }
    rt.expr_app_obj(f, a)
}

#[inline(never)]
fn app_miss<C: Core>(rt: &mut Rt<MetaHost<C>>, f_id: u32, a_id: u32) -> usize {
    let value = rt.elab().m.st().app(Expr(f_id), Expr(a_id));
    let d = term_slot(&mut rt.host, value);
    if rt.host.hs.applications.len() >= 16384 {
        rt.host.hs.applications.clear();
    }
    rt.host.hs.applications.insert((f_id, a_id), d);
    d
}

/// `case` on a handle.
#[inline]
pub fn case_tag<C: Core>(rt: &mut Rt<MetaHost<C>>, o: Ref) -> R<usize> {
    let Some((k_full, _)) = o.external_word() else { return Ok(o.tag() as usize) };
    let k = k_full & 0xff;
    if k == K_EXPR || k == K_LEVEL {
        return Ok(handle_tag(k_full));
    }
    if k == super::lazy_value::K_LAZY_EXPR {
        if let Some(e) = super::lazy_value::type_term(&mut rt.host, o) {
            return Ok(expr_tag(rt.elab().m.st_ref().get(e)));
        }
        return Ok(super::lazy_value::resolve(rt, o)?.tag() as usize);
    }
    if k == K_DEAD {
        return trap("use of an engine term from an earlier declaration");
    }
    match k {
        // Single-constructor env stand-ins (`ModuleData`, `ConstMap`, `ImportedConsts`, saved realizations).
        super::env::K_MODULE_DATA
        | super::env::K_CONSTS
        | super::env::K_IMPORTED_CONSTS
        | super::env::K_MODULES
        | super::env::reader::K_SAVED_REALIZATION => Ok(0),
        // `DiscrTree.Trie` has two constructors (`chain` = 0, `node` = 1).
        super::simp::trie::lazy::K_LAZY_TRIE | super::simp::trie::lazy::K_LAZY_INST_TRIE => {
            super::simp::trie::lazy::tag(rt, o)
        }
        _ => trap(format!("case on an external object of kind {k}")),
    }
}

/// `proj[i]` on a handle: a field its slot owns, borrowed as long as the handle.
#[inline]
pub fn proj<'a, C: Core>(rt: &mut Rt<MetaHost<C>>, o: Ref<'a>, i: usize) -> R<Ref<'a>> {
    let _meter = super::meters::enter(super::meters::Kind::Terms);
    let Some((k_full, d)) = o.external_word() else { return Ok(o.field(i)) };
    let k = k_full & 0xff;
    if k == K_EXPR || k == K_LEVEL {
        let field = read_field(rt, o, i, k_full, d)?;
        if k == K_LEVEL && handle_tag(k_full) == level_tag(LNode::MVar(0))
            && let LNode::MVar(m) = rt.host.elab_held().m.st_ref().lv.get(Level(handle_store_id(o)))
        {
            expose_mvar(&mut rt.host, m);
        }
        return Ok(field);
    }
    proj_other(rt, o, i, k)
}

/// Inspect the name stored in a level for comparison, printing or substitution
/// in a snapshot. These reads have no effect on the live metavariable context.
pub(super) fn inspect_level_id<'a, C: Core>(
    rt: &mut Rt<MetaHost<C>>, v: lean_rt::views::LevelMvar<'a>,
) -> R<Ref<'a, lean_rt::views::Name>> {
    let o = v.this().erase();
    if let Some((k, d)) = o.external_word() && k & 0xff == K_LEVEL {
        return read_field(rt, o, 0, k, d)?.downcast().map_err(lean_rt::interp::Trap);
    }
    v.field0(rt)
}

#[inline]
fn read_field<'a, C: Core>(rt: &mut Rt<MetaHost<C>>, o: Ref<'a>, i: usize, k_full: usize, d: usize) -> R<Ref<'a>> {
    let k = k_full & 0xff;
    if d & LOCAL == 0 && !rt.host.hs.entries.get(d).and_then(Option::as_ref).is_some_and(|entry| entry.object().same(o)) {
        return trap(format!("term slot {d} belongs to another runtime (kind {k}, id {}): {}", k_full >> 32, rt.current_frames()));
    }
    if let Some(field) = rt.host.hs.entry(d).field_of(o, i) { return Ok(field); }
    handle_field(rt, o, i, k, d)
}

#[cold]
#[inline(never)]
fn proj_other<'a, C: Core>(rt: &mut Rt<MetaHost<C>>, o: Ref<'a>, i: usize, k: usize) -> R<Ref<'a>> {
    if k == super::lazy_value::K_LAZY_EXPR {
        let resolved = super::lazy_value::resolve(rt, o)?;
        let Some((rk_full, rd)) = resolved.external_word() else { return Ok(resolved.field(i)) };
        let rk = rk_full & 0xff;
        if rk == K_EXPR || rk == K_LEVEL {
            return read_field(rt, resolved, i, rk_full, rd);
        }
        return trap(format!("projection of an external object of kind {rk}"));
    }
    if k == K_DEAD {
        return trap("use of an engine term from an earlier declaration");
    }
    // A lazy simp or instance trie's fields are made on first projection.
    if k == super::simp::trie::lazy::K_LAZY_TRIE || k == super::simp::trie::lazy::K_LAZY_INST_TRIE {
        return super::simp::trie::lazy::field(rt, o, i);
    }
    super::env::handle_field(rt, o, i, k)
}

/// Make a handle's field, which its slot owns from now on.
#[cold]
fn handle_field<'a, C: Core>(rt: &mut Rt<MetaHost<C>>, o: Ref<'a>, i: usize, k: usize, d: usize) -> R<Ref<'a>> {
    let h = &mut rt.host;
    let id = h.hs.slot(d).id;
    let field = proj_go(h, k, id, i)?;
    // A cached universe name must be observed in each branch that projects it,
    // including projections from native code. Other fields can be read inline.
    let scoped = k == K_LEVEL && matches!(h.elab_held().m.st_ref().lv.get(Level(id)), LNode::MVar(_));
    let entry = h.hs.entry_mut(d);
    if scoped { entry.set_host_field(i, field); } else { entry.set_field(i, field); }
    Ok(entry.field_of(o, i).expect("the field just set"))
}

fn proj_go<C: Core>(h: &mut MetaHost<C>, k: usize, id: u32, i: usize) -> R<Obj> {
    match k {
        K_EXPR => {
            let e = Expr(id);
            let n = h.elab_held().m.st_ref().get(e);
            Ok(match (n, i) {
                (E::BVar(j), 0) => Obj::scalar(j as usize),
                (E::FVar(x), 0) => fvar_name(h, x).erase(),
                (E::MVar(m), 0) => mvar_name(h, m).erase(),
                (E::Sort(l), 0) => level(h, l).erase(),
                (E::Const(c, _), 0) => name_obj(h, c),
                (E::Const(_, us), 1) => levels(h, us),
                (E::App(f, _), 0) => expr(h, f),
                (E::App(_, a), 1) => expr(h, a),
                (E::Lam(x, _, _, _) | E::Pi(x, _, _, _), 0) => name_obj(h, x),
                (E::Lam(_, _, t, _) | E::Pi(_, _, t, _), 1) => expr(h, t),
                (E::Lam(_, _, _, b) | E::Pi(_, _, _, b), 2) => expr(h, b),
                (E::Let(x, ..), 0) => name_obj(h, x),
                (E::Let(_, t, ..), 1) => expr(h, t),
                (E::Let(_, _, v, ..), 2) => expr(h, v),
                (E::Let(_, _, _, b, _), 3) => expr(h, b),
                (E::Nat(_) | E::BigNat(_) | E::Str(_), 0) => literal(h, e, n),
                (E::Proj(s, _, _), 0) => name_obj(h, s),
                (E::Proj(_, j, _), 1) => projection_index(h, j),
                (E::Proj(_, _, y), 2) => expr(h, y),
                (E::MData(kv, _), 0) => kvmap(h, kv),
                (E::MData(_, y), 1) => expr(h, y),
                _ => return trap(format!("field {i} of {n:?}")),
            })
        }
        K_LEVEL => {
            let l = Level(id);
            Ok(match (h.elab_held().m.st_ref().lv.get(l), i) {
                (LNode::Succ(u), 0) | (LNode::Max(u, _), 0) | (LNode::IMax(u, _), 0) => level(h, u).erase(),
                (LNode::Max(_, v), 1) | (LNode::IMax(_, v), 1) => level(h, v).erase(),
                (LNode::Param(n), 0) => name_obj(h, n),
                (LNode::MVar(m), 0) => level_name(h, m).erase(),
                (n, _) => return trap(format!("field {i} of level {n:?}")),
            })
        }
        _ => trap(format!("projection of an external object of kind {k}")),
    }
}

/// The Lean name of `n` (`syntax::lean_name`, owned).
fn name_obj<C: Core>(h: &mut MetaHost<C>, n: crate::name::Name) -> Obj {
    lean_name_owned(h, n).erase()
}

pub(super) fn projection_index<C: Core>(h: &mut MetaHost<C>, index: ProjIndex) -> Obj {
    match index {
        ProjIndex::Small(i) => Obj::scalar(i as usize),
        ProjIndex::Big(i) => {
            let n = &h.elab_held().m.st_ref().ex.bignats[i as usize];
            uncounted(|| Obj::<lean_rt::view::Nat>::of_big(num_bigint::BigInt::from(n.clone())).erase())
        }
    }
}

pub(super) fn literal<C: Core>(h: &mut MetaHost<C>, e: Expr, n: E) -> Obj {
    if let Some(value) = h.hs.lits.get(&e.0) {
        return value.clone();
    }
    let st = h.elab_held().m.st_ref();
    let (o, lasting) = uncounted(|| {
        let (t, v) = match n {
            E::Nat(k) => (0, Obj::<lean_rt::view::Nat>::of_u64(k).erase()),
            E::BigNat(i) => (0, Obj::<lean_rt::view::Nat>::of_big(num_bigint::BigInt::from(st.ex.bignats[i as usize].clone())).erase()),
            E::Str(i) => (1, Obj::string(&st.ex.strs[i as usize])),
            _ => unreachable!(),
        };
        (Obj::ctor(t, [v], 0), st.ex.is_stable(e))
    });
    if lasting {
        h.hs.lits.insert(e.0, o.clone());
    }
    o
}

/// `sproj[n, off]` on a handle: the cached `data` (offset 0), a binder's `BinderInfo` or a let's `nonDep`
/// (offset 8).
#[inline]
pub fn sproj<C: Core>(rt: &mut Rt<MetaHost<C>>, o: Ref, _n: usize, off: usize) -> R<u64> {
    if off == 0
        && let Some((k_full, d)) = o.external_word()
        && k_full & 0xff == K_EXPR
        && let Some(v) = rt.host.hs.slot(d).data
    {
        return Ok(v);
    }
    let o = super::lazy_value::resolve(rt, o)?;
    if !o.is_external() {
        let n = o.num_objs();
        return Ok(if off == 0 { o.scalar_field::<u64>(n, 0) } else { o.scalar_field::<u8>(n, off) as u64 });
    }
    let (k, d) = live(o)?;
    match (k, off) {
        (K_EXPR, 0) => expr_data(rt, o),
        (K_EXPR, 8) => Ok(match {
            let id = rt.host.hs.slot(d).id;
            rt.elab().m.st_ref().get(Expr(id))
        } {
            E::Lam(_, b, _, _) | E::Pi(_, b, _, _) => bi_byte(b),
            E::Let(_, _, _, _, nd) => nd as u64,
            n => return trap(format!("scalar field of {n:?}")),
        }),
        (K_LEVEL, 0) => level_data(rt, o),
        (_, 0) => super::env::handle_scalar(rt, o, k)
            .map_or_else(|| trap(format!("scalar projection at {off} of an external object of kind {k}")), Ok),
        _ => trap(format!("scalar projection at {off} of an external object of kind {k}")),
    }
}

/// The application head of an external expression, optionally looking through metadata: for a term handle, the handle
/// of the store spine's head (matching its `proj` chain); for a lazy value root, by walking its projections so a
/// non-application keeps `o`'s own identity and an application returns its projected head.
pub fn app_fn<C: Core>(rt: &mut Rt<MetaHost<C>>, o: Ref, mdata: bool) -> R<Obj> {
    if matches!(kind_of(o), Some((K_EXPR, _))) || super::lazy_value::is_type(o) {
        let (head, n) = app_spine(rt, o, mdata)?;
        return Ok(if n == 0 && !mdata { o.to_owned() } else { expr(&mut rt.host, head) });
    }
    let mut cur = o;
    loop {
        match case_tag(rt, cur)? {
            tags::APP => cur = proj(rt, cur, 0)?,
            tags::MDATA if mdata => cur = proj(rt, cur, 1)?,
            _ => return Ok(cur.to_owned()),
        }
    }
}

/// The application head and argument count, without materializing handles for intermediate nodes.
pub fn app_spine<C: Core>(rt: &mut Rt<MetaHost<C>>, o: Ref, mdata: bool) -> R<(Expr, usize)> {
    let mut e = match super::lazy_value::term(&mut rt.host, o) {
        Some(e) => e,
        None => {
            let (kind, slot) = live(o)?;
            if kind != K_EXPR { return trap("application spine of a non-expression handle"); }
            Expr(rt.host.hs.slot(slot).id)
        }
    };
    let st = rt.elab().m.st_ref();
    let mut n = 0;
    loop {
        match st.get(e) {
            E::App(f, _) => { e = f; n += 1; }
            E::MData(_, body) if mdata => e = body,
            _ => return Ok((e, n)),
        }
    }
}

/// Variable flags and the loose bound variable range in Lean's `Expr.data` layout, without its hash.
#[inline]
pub fn expr_flags<C: Core>(rt: &mut Rt<MetaHost<C>>, o: Ref) -> R<u64> {
    let Some((k_full, _)) = o.external_word() else {
        return Ok(o.scalar_field::<u64>(o.num_objs(), 0) & (u64::MAX << 40));
    };
    if k_full & 0xff == K_EXPR {
        let info = rt.elab().m.st_ref().ex.properties(Expr((k_full >> 32) as u32));
        return Ok(((info.flags() & 15) as u64) << 40 | (info.lbr() as u64) << 44);
    }
    expr_flags_other(rt, o)
}

#[cold]
#[inline(never)]
fn expr_flags_other<C: Core>(rt: &mut Rt<MetaHost<C>>, o: Ref) -> R<u64> {
    if let Some(e) = super::lazy_value::type_term(&mut rt.host, o) {
        let info = rt.elab().m.st_ref().ex.properties(e);
        return Ok(((info.flags() & 15) as u64) << 40 | (info.lbr() as u64) << 44);
    }
    let o = super::lazy_value::resolve(rt, o)?;
    if !o.is_external() {
        return Ok(o.scalar_field::<u64>(o.num_objs(), 0) & (u64::MAX << 40));
    }
    let (kind, slot) = live(o)?;
    if kind != K_EXPR { return trap("expression flags of a non-expression handle"); }
    let e = Expr(rt.host.hs.slot(slot).id);
    let info = rt.elab().m.st_ref().ex.properties(e);
    Ok(((info.flags() & 15) as u64) << 40 | (info.lbr() as u64) << 44)
}

/// The loose bound variable range, read from the representation that already holds the expression.
#[inline]
pub fn expr_range<C: Core>(rt: &mut Rt<MetaHost<C>>, o: Ref) -> R<u32> {
    let Some((k_full, _)) = o.external_word() else {
        return Ok((o.scalar_field::<u64>(o.num_objs(), 0) >> 44) as u32);
    };
    if k_full & 0xff == K_EXPR {
        return Ok(rt.elab().m.st_ref().ex.properties(Expr((k_full >> 32) as u32)).lbr());
    }
    expr_range_other(rt, o)
}

#[cold]
#[inline(never)]
fn expr_range_other<C: Core>(rt: &mut Rt<MetaHost<C>>, o: Ref) -> R<u32> {
    if let Some(e) = super::lazy_value::type_term(&mut rt.host, o) {
        return Ok(rt.elab().m.st_ref().ex.properties(e).lbr());
    }
    let o = super::lazy_value::resolve(rt, o)?;
    if !o.is_external() {
        return Ok((o.scalar_field::<u64>(o.num_objs(), 0) >> 44) as u32);
    }
    let (kind, slot) = live(o)?;
    if kind != K_EXPR { return trap("bound variable range of a non-expression handle"); }
    let e = Expr(rt.host.hs.slot(slot).id);
    Ok(rt.elab().m.st_ref().ex.properties(e).lbr())
}

/// Lean's `Expr.data` of a term, a handle or one of Lean's objects.
#[inline]
pub fn expr_data<C: Core>(rt: &mut Rt<MetaHost<C>>, o: Ref) -> R<u64> {
    let Some((k_full, d)) = o.external_word() else {
        return Ok(o.scalar_field::<u64>(o.num_objs(), 0));
    };
    if k_full & 0xff == K_EXPR && let Some(v) = rt.host.hs.slot(d).data {
        return Ok(v);
    }
    expr_data_slow(rt, o)
}

/// Hash a native expression with the same hash used by Lean's Expr hash maps.
pub(super) fn native_expr_hash<C: Core>(rt: &mut Rt<MetaHost<C>>, e: Expr) -> R<u32> {
    if let Some(data) = expr_data_native(&mut rt.host, e)? {
        return Ok(data as u32);
    }
    let obj = super::boundary::lean_expr(&mut rt.host, e);
    Ok(expr_data(rt, obj.borrow().erase())? as u32)
}

/// Lean's `Name.hash` computed directly from the native `Names` store without allocating a Lean `Name`.
fn native_name_hash<C: Core>(h: &mut MetaHost<C>, n: crate::name::Name) -> u64 {
    if n.is_anon() {
        return 1723;
    }
    if let Some(&hash) = h.hs.name_hash_cache.get(&n) {
        return hash;
    }
    if let Some(&o) = h.names.get(&n.0) {
        let hash = o.hash();
        if h.hs.name_hash_cache.len() >= 16384 {
            h.hs.name_hash_cache.clear();
        }
        h.hs.name_hash_cache.insert(n, hash);
        return hash;
    }
    let mut chain: smallvec::SmallVec<[crate::name::Name; 8]> = smallvec::SmallVec::new();
    let mut cur = n;
    let mut hash = 1723u64;
    while !cur.is_anon() {
        if let Some(&cached) = h.hs.name_hash_cache.get(&cur) {
            hash = cached;
            break;
        }
        if let Some(&o) = h.names.get(&cur.0) {
            hash = o.hash();
            break;
        }
        chain.push(cur);
        cur = h.elab_held().m.st_ref().names.prefix(cur);
    }
    if h.hs.name_hash_cache.len() >= 16384 {
        h.hs.name_hash_cache.clear();
    }
    for &id in chain.iter().rev() {
        let names = &h.elab_held().m.st_ref().names;
        hash = match names.part(id) {
            crate::name::Part::Str(s) => lean_rt::name::mix_hash(hash, lean_rt::name::string_hash(names.sym_str(s).as_bytes())),
            crate::name::Part::Num(k) => lean_rt::name::mix_hash(hash, k),
        };
        h.hs.name_hash_cache.insert(id, hash);
    }
    hash
}

fn fvar_name_hash<C: Core>(h: &mut MetaHost<C>, i: u32) -> u64 {
    if i < crate::meta::synth::TC_FVAR_BASE && let Some(name) = h.hs.fvar_name.get(&i) {
        return name.name().hash();
    }
    fvar_name(h, i).borrow().hash()
}

fn mvar_name_hash<C: Core>(h: &mut MetaHost<C>, i: u32) -> u64 {
    if let Some(name) = h.hs.mvar_name.get(&i) {
        return name.name().hash();
    }
    mvar_name(h, i).borrow().hash()
}

fn lmvar_name_hash<C: Core>(h: &mut MetaHost<C>, i: u32) -> u64 {
    if let Some(name) = h.hs.lmvar_name.get(&i) {
        return name.name().hash();
    }
    level_name(h, i).borrow().hash()
}

/// Lean's `Level.data` computed directly from `LevelStore` without projecting child handles.
fn level_data_native<C: Core>(h: &mut MetaHost<C>, root: Level) -> R<u64> {
    use lean_rt::name::mix_hash;
    if let Some(&v) = h.hs.level_data_cache.get(&root.0) {
        return Ok(v);
    }
    if h.hs.level_data_cache.len() >= 4096 {
        h.hs.level_data_cache.clear();
    }
    let mut stack: smallvec::SmallVec<[(Level, bool); 16]> = smallvec::smallvec![(root, false)];
    while let Some((l, ready)) = stack.pop() {
        if h.hs.level_data_cache.contains_key(&l.0) {
            continue;
        }
        let node = h.elab_held().m.st_ref().lv.get(l);
        if !ready {
            match node {
                LNode::Zero => {
                    h.hs.level_data_cache.insert(l.0, 2221);
                    continue;
                }
                LNode::Param(n) => {
                    let nh = native_name_hash(h, n);
                    let v = if !h.hs.retained_lmvars.is_empty() && h.hs.retained_lmvars.contains(&n) {
                        (mix_hash(2237, mix_hash(0, nh)) as u32 as u64) | (1 << 32)
                    } else {
                        (mix_hash(2239, nh) as u32 as u64) | (1 << 33)
                    };
                    h.hs.level_data_cache.insert(l.0, v);
                    continue;
                }
                LNode::MVar(m) => {
                    let mh = lmvar_name_hash(h, m);
                    let v = (mix_hash(2237, mix_hash(0, mh)) as u32 as u64) | (1 << 32);
                    h.hs.level_data_cache.insert(l.0, v);
                    continue;
                }
                LNode::Succ(a) => {
                    if let Some(&ad) = h.hs.level_data_cache.get(&a.0) {
                        let depth = (ad >> 40) + 1;
                        if depth >= 1 << 24 { return trap("universe level depth is too big"); }
                        let v = (mix_hash(2243, ad as u32 as u64) as u32 as u64) | (depth << 40) | (ad & (3 << 32));
                        h.hs.level_data_cache.insert(l.0, v);
                    } else {
                        stack.push((l, true));
                        stack.push((a, false));
                    }
                    continue;
                }
                LNode::Max(a, b) | LNode::IMax(a, b) => {
                    stack.push((l, true));
                    if !h.hs.level_data_cache.contains_key(&b.0) { stack.push((b, false)); }
                    if !h.hs.level_data_cache.contains_key(&a.0) { stack.push((a, false)); }
                    continue;
                }
            }
        }
        let v = match node {
            LNode::Succ(a) => {
                let ad = h.hs.level_data_cache[&a.0];
                let depth = (ad >> 40) + 1;
                if depth >= 1 << 24 { return trap("universe level depth is too big"); }
                (mix_hash(2243, ad as u32 as u64) as u32 as u64) | (depth << 40) | (ad & (3 << 32))
            }
            LNode::Max(a, b) | LNode::IMax(a, b) => {
                let ad = h.hs.level_data_cache[&a.0];
                let bd = h.hs.level_data_cache[&b.0];
                let depth = (ad >> 40).max(bd >> 40) + 1;
                if depth >= 1 << 24 { return trap("universe level depth is too big"); }
                let seed = if matches!(node, LNode::IMax(..)) { 2267 } else { 2251 };
                (mix_hash(seed, mix_hash(ad as u32 as u64, bd as u32 as u64)) as u32 as u64)
                    | (depth << 40)
                    | ((ad | bd) & (3 << 32))
            }
            _ => unreachable!("level leaf already resolved"),
        };
        h.hs.level_data_cache.insert(l.0, v);
    }
    Ok(h.hs.level_data_cache[&root.0])
}

#[inline(always)]
fn binding_data_words(seed: u32, ty: u64, value: Option<u64>, body: u64) -> u64 {
    use lean_rt::name::mix_hash32;
    let mut depth = ((ty >> 32) & 255).max((body >> 32) & 255);
    let mut range = (ty >> 44).max((body >> 44).saturating_sub(1));
    let mut flags = ty | body;
    let mut hash = mix_hash32(seed, ty as u32);
    if let Some(value) = value {
        depth = depth.max((value >> 32) & 255);
        range = range.max(value >> 44);
        flags |= value;
        hash = mix_hash32(hash, value as u32);
    }
    hash = mix_hash32(hash, body as u32);
    depth += 1;
    (hash as u64) | (depth.min(255) << 32) | (flags & (15 << 40)) | (range << 44)
}

/// Lean's `Expr.data` computed directly from `Exprs` without projecting child handles (`None` on rare big-index/bignat
/// nodes that fall back to Lean's constructor).
fn expr_data_native<C: Core>(h: &mut MetaHost<C>, root: Expr) -> R<Option<u64>> {
    if let Some(v) = h.hs.expr_data_cache.get(root.0) {
        return Ok(Some(v));
    }
    if h.hs.expr_data_cache.len() >= 65536 {
        h.hs.expr_data_cache.clear();
    }
    expr_data_native_rec(h, root, 0)
}

fn expr_data_native_rec<C: Core>(h: &mut MetaHost<C>, e: Expr, depth: u32) -> R<Option<u64>> {
    use lean_rt::name::mix_hash;
    if let Some(v) = h.hs.expr_data_cache.get(e.0) {
        return Ok(Some(v));
    }
    if depth >= 256 {
        return expr_data_native_iter(h, e);
    }
    let node = h.elab_held().m.st_ref().get(e);
    let v = match node {
        E::BVar(idx) => {
            if idx >= (1 << 20) - 1 {
                return Ok(None);
            }
            (mix_hash(7, idx as u64) as u32 as u64) | (((idx as u64) + 1) << 44)
        }
        E::FVar(i) => {
            let nh = fvar_name_hash(h, i);
            (mix_hash(13, mix_hash(0, nh)) as u32 as u64) | (1 << 40)
        }
        E::MVar(i) => {
            let nh = mvar_name_hash(h, i);
            (mix_hash(17, mix_hash(0, nh)) as u32 as u64) | (1 << 41)
        }
        E::Sort(u) => {
            let ud = level_data_native(h, u)?;
            (mix_hash(11, ud as u32 as u64) as u32 as u64) | ((ud & (3 << 32)) << 10)
        }
        E::Const(n, ls) => {
            let nh = native_name_hash(h, n);
            if ls == Levels(0) {
                mix_hash(5, mix_hash(nh, 7)) as u32 as u64
            } else {
                let lvs: smallvec::SmallVec<[Level; 4]> = h.elab_held().m.st_ref().lv.list_get(ls).iter().copied().collect();
                let mut hash = 7u64;
                let mut flags = 0u64;
                for u in lvs {
                    let ud = level_data_native(h, u)?;
                    hash = mix_hash(hash, ud as u32 as u64);
                    flags |= ud;
                }
                (mix_hash(5, mix_hash(nh, hash)) as u32 as u64) | ((flags & (3 << 32)) << 10)
            }
        }
        E::Nat(k) => mix_hash(3, k) as u32 as u64,
        E::Str(i) => {
            let sh = lean_rt::name::string_hash(h.elab_held().m.st_ref().ex.strs[i as usize].as_bytes());
            mix_hash(3, sh) as u32 as u64
        }
        E::BigNat(i) => {
            let k = super::terms::constructors::bignat_hash(&h.elab_held().m.st_ref().ex.bignats[i as usize]);
            mix_hash(3, k) as u32 as u64
        }
        E::App(f, a) => {
            let Some(fd) = expr_data_native_rec(h, f, depth + 1)? else { return Ok(None); };
            let Some(ad) = expr_data_native_rec(h, a, depth + 1)? else { return Ok(None); };
            lean_rt::prog::expr_app_data(fd, ad)
        }
        E::Lam(_, _, t, b) | E::Pi(_, _, t, b) => {
            let Some(td) = expr_data_native_rec(h, t, depth + 1)? else { return Ok(None); };
            let Some(bd) = expr_data_native_rec(h, b, depth + 1)? else { return Ok(None); };
            binding_data_words(if matches!(node, E::Lam(..)) { 29 } else { 31 }, td, None, bd)
        }
        E::Let(_, t, val, b, nondep) => {
            let Some(td) = expr_data_native_rec(h, t, depth + 1)? else { return Ok(None); };
            let Some(vd) = expr_data_native_rec(h, val, depth + 1)? else { return Ok(None); };
            let Some(bd) = expr_data_native_rec(h, b, depth + 1)? else { return Ok(None); };
            binding_data_words(if nondep { 41 } else { 37 }, td, Some(vd), bd)
        }
        E::MData(_, y) => {
            let Some(ed) = expr_data_native_rec(h, y, depth + 1)? else { return Ok(None); };
            let d = ((ed >> 32) & 255) + 1;
            let hash = lean_rt::name::mix_hash32(19, ed as u32) as u64;
            hash | (d.min(255) << 32) | (ed & !((255u64 << 32) | 0xffff_ffff))
        }
        E::Proj(s, j, y) => {
            let Some(ed) = expr_data_native_rec(h, y, depth + 1)? else { return Ok(None); };
            let d = ((ed >> 32) & 255) + 1;
            let sh = native_name_hash(h, s);
            let idx = match j {
                ProjIndex::Small(k) => k as u64,
                ProjIndex::Big(i) => h.elab_held().m.st_ref().ex.bignats[i as usize].iter_u64_digits().next().unwrap_or(0),
            };
            let hash = lean_rt::name::mix_hash32(mix_hash(23, mix_hash(sh, idx)) as u32, ed as u32) as u64;
            hash | (d.min(255) << 32) | (ed & !((255u64 << 32) | 0xffff_ffff))
        }
    };
    h.hs.expr_data_cache.put(e.0, v);
    Ok(Some(v))
}

#[cold]
#[inline(never)]
/// [`expr_data_native_rec`] past its recursion depth: a walk that carries the data of each node's children on a stack
/// of its own, since the memo it fills may forget every entry before the node's turn (`IdMemo`'s entry limit).
fn expr_data_native_iter<C: Core>(h: &mut MetaHost<C>, root: Expr) -> R<Option<u64>> {
    use lean_rt::name::mix_hash;
    let mut todo: smallvec::SmallVec<[(Expr, bool); 32]> = smallvec::smallvec![(root, false)];
    let mut data: smallvec::SmallVec<[u64; 32]> = smallvec::SmallVec::new();
    while let Some((e, ready)) = todo.pop() {
        let node = h.elab_held().m.st_ref().get(e);
        if !ready {
            if let Some(v) = h.hs.expr_data_cache.get(e.0) {
                data.push(v);
                continue;
            }
            let v = match node {
                E::BVar(idx) => {
                    if idx >= (1 << 20) - 1 { return Ok(None); }
                    (mix_hash(7, idx as u64) as u32 as u64) | (((idx as u64) + 1) << 44)
                }
                E::FVar(i) => {
                    let nh = fvar_name_hash(h, i);
                    (mix_hash(13, mix_hash(0, nh)) as u32 as u64) | (1 << 40)
                }
                E::MVar(i) => {
                    let nh = mvar_name_hash(h, i);
                    (mix_hash(17, mix_hash(0, nh)) as u32 as u64) | (1 << 41)
                }
                E::Sort(u) => {
                    let ud = level_data_native(h, u)?;
                    (mix_hash(11, ud as u32 as u64) as u32 as u64) | ((ud & (3 << 32)) << 10)
                }
                E::Const(n, ls) => {
                    let nh = native_name_hash(h, n);
                    if ls == Levels(0) {
                        mix_hash(5, mix_hash(nh, 7)) as u32 as u64
                    } else {
                        let lvs: smallvec::SmallVec<[Level; 4]> = h.elab_held().m.st_ref().lv.list_get(ls).iter().copied().collect();
                        let mut hash = 7u64;
                        let mut flags = 0u64;
                        for u in lvs {
                            let ud = level_data_native(h, u)?;
                            hash = mix_hash(hash, ud as u32 as u64);
                            flags |= ud;
                        }
                        (mix_hash(5, mix_hash(nh, hash)) as u32 as u64) | ((flags & (3 << 32)) << 10)
                    }
                }
                E::Nat(k) => mix_hash(3, k) as u32 as u64,
                E::Str(i) => {
                    let sh = lean_rt::name::string_hash(h.elab_held().m.st_ref().ex.strs[i as usize].as_bytes());
                    mix_hash(3, sh) as u32 as u64
                }
                E::BigNat(i) => {
                    let k = super::terms::constructors::bignat_hash(&h.elab_held().m.st_ref().ex.bignats[i as usize]);
                    mix_hash(3, k) as u32 as u64
                }
                // The children's data, first child first, then the node's.
                E::App(f, a) => {
                    todo.extend([(e, true), (a, false), (f, false)]);
                    continue;
                }
                E::Lam(_, _, t, b) | E::Pi(_, _, t, b) => {
                    todo.extend([(e, true), (b, false), (t, false)]);
                    continue;
                }
                E::Let(_, t, v, b, _) => {
                    todo.extend([(e, true), (b, false), (v, false), (t, false)]);
                    continue;
                }
                E::MData(_, y) | E::Proj(_, _, y) => {
                    todo.extend([(e, true), (y, false)]);
                    continue;
                }
            };
            h.hs.expr_data_cache.put(e.0, v);
            data.push(v);
            continue;
        }
        let mut pop = || data.pop().expect("a child's data");
        let v = match node {
            E::App(..) => {
                let ad = pop();
                lean_rt::prog::expr_app_data(pop(), ad)
            }
            E::Lam(..) | E::Pi(..) => {
                let bd = pop();
                binding_data_words(if matches!(node, E::Lam(..)) { 29 } else { 31 }, pop(), None, bd)
            }
            E::Let(_, _, _, _, nondep) => {
                let bd = pop();
                let vd = pop();
                binding_data_words(if nondep { 41 } else { 37 }, pop(), Some(vd), bd)
            }
            E::MData(..) => {
                let ed = pop();
                let d = ((ed >> 32) & 255) + 1;
                let hash = lean_rt::name::mix_hash32(19, ed as u32) as u64;
                hash | (d.min(255) << 32) | (ed & !((255u64 << 32) | 0xffff_ffff))
            }
            E::Proj(s, j, _) => {
                let ed = pop();
                let d = ((ed >> 32) & 255) + 1;
                let sh = native_name_hash(h, s);
                let idx = match j {
                    ProjIndex::Small(k) => k as u64,
                    ProjIndex::Big(i) => h.elab_held().m.st_ref().ex.bignats[i as usize].iter_u64_digits().next().unwrap_or(0),
                };
                let hash = lean_rt::name::mix_hash32(mix_hash(23, mix_hash(sh, idx)) as u32, ed as u32) as u64;
                hash | (d.min(255) << 32) | (ed & !((255u64 << 32) | 0xffff_ffff))
            }
            _ => unreachable!("a leaf's data is pushed when it is visited"),
        };
        h.hs.expr_data_cache.put(e.0, v);
        data.push(v);
    }
    Ok(data.pop())
}

#[inline(never)]
fn expr_data_slow<C: Core>(rt: &mut Rt<MetaHost<C>>, o: Ref) -> R<u64> {
    let o = super::lazy_value::resolve(rt, o)?;
    if !o.is_external() {
        return Ok(o.scalar_field::<u64>(o.num_objs(), 0));
    }
    let (k, d) = live(o)?;
    if let Some(v) = rt.host.hs.slot(d).data {
        return Ok(v);
    }
    if k == K_EXPR {
        let id = rt.host.hs.slot(d).id;
        if let Some(v) = expr_data_native(&mut rt.host, Expr(id))? {
            rt.host.hs.slot(d).data = Some(v);
            return Ok(v);
        }
    }
    let t = case_tag(rt, o)?;
    let nobj = [1, 1, 1, 1, 2, 2, 3, 3, 4, 1, 2, 3][t];
    let v = match t {
        tags::APP => {
            let f = proj(rt, o, 0)?;
            let a = proj(rt, o, 1)?;
            super::terms::constructors::app_data(rt, typed(f)?, typed(a)?)?
        }
        tags::LAM | tags::FORALL => {
            let ty = proj(rt, o, 1)?;
            let body = proj(rt, o, 2)?;
            super::terms::constructors::binding_data(rt, if t == tags::LAM { 29 } else { 31 }, typed(ty)?, None, typed(body)?)?
        }
        tags::LET => {
            let ty = proj(rt, o, 1)?;
            let val = proj(rt, o, 2)?;
            let body = proj(rt, o, 3)?;
            let nondep = sproj(rt, o, 4, 8)? != 0;
            super::terms::constructors::binding_data(rt, if nondep { 41 } else { 37 }, typed(ty)?, Some(typed(val)?), typed(body)?)?
        }
        tags::MDATA => {
            let y = proj(rt, o, 1)?;
            let ed = expr_data(rt, y)?;
            let depth = ((ed >> 32) & 255) + 1;
            let h = lean_rt::name::mix_hash32(19, ed as u32) as u64;
            h | (depth.min(255) << 32) | (ed & !((255u64 << 32) | 0xffff_ffff))
        }
        tags::PROJ => {
            let sn = proj(rt, o, 0)?;
            let s_hash = typed::<lean_rt::views::Name>(sn)?.hash();
            let iv = proj(rt, o, 1)?;
            let idx = typed::<lean_rt::view::Nat>(iv)?.to_u64_wrapping();
            let y = proj(rt, o, 2)?;
            let ed = expr_data(rt, y)?;
            let depth = ((ed >> 32) & 255) + 1;
            let h = lean_rt::name::mix_hash32(lean_rt::name::mix_hash(23, lean_rt::name::mix_hash(s_hash, idx)) as u32, ed as u32) as u64;
            h | (depth.min(255) << 32) | (ed & !((255u64 << 32) | 0xffff_ffff))
        }
        _ => {
            let args = (0..nobj).map(|i| proj(rt, o, i).map(|x| lean_rt::typed::Value::Obj(x.to_owned()))).collect::<R<_>>()?;
            let r = rt.call_values(rt.host.hs.expr_ctor[t], args)?;
            r.borrow().scalar_field::<u64>(r.borrow().num_objs(), 0)
        }
    };
    rt.host.hs.slot(d).data = Some(v);
    Ok(v)
}

/// Lean's own object for a handle (an `Expr` or a `Level`): its constructor applied to the handle's fields, which may
/// be handles still.
pub fn native_term<C: Core>(rt: &mut Rt<MetaHost<C>>, o: Ref) -> R<Obj> {
    let _meter = super::meters::enter(super::meters::Kind::Terms);
    let o = super::lazy_value::resolve(rt, o)?;
    if !o.is_external() { return Ok(o.to_owned()); }
    let (k, _) = live(o)?;
    let t = case_tag(rt, o)?;
    // Compacted images contain ordinary Lean objects, constructed directly with their cached computed
    // `Expr.data` / `Level.data` fields without entering the Lean IR interpreter per AST node.
    let (nobj, data, binder) = match k {
        K_EXPR => {
            let nobj = [1, 1, 1, 1, 2, 2, 3, 3, 4, 1, 2, 3][t];
            let data = expr_data(rt, o)?;
            let binder = (t == tags::LAM || t == tags::FORALL || t == tags::LET)
                .then(|| sproj(rt, o, nobj, 8).map(|b| b as u8))
                .transpose()?;
            (nobj, data, binder)
        }
        // `Level.zero` is the scalar 0.
        K_LEVEL if t == 0 => return Ok(Obj::scalar(0)),
        K_LEVEL => ([0, 1, 2, 2, 1, 1][t], level_data(rt, o)?, None),
        _ => return trap(format!("an external object of kind {k} as a term")),
    };
    let mut fields = Vec::with_capacity(nobj);
    for i in 0..nobj {
        fields.push(proj(rt, o, i)?.to_owned());
    }
    let scalar_sz = if binder.is_some() { 9 } else { 8 };
    let mut ctor = Obj::ctor_of(t as u8, fields.into_iter(), scalar_sz);
    ctor.set_scalar_field(nobj, 0, data);
    if let Some(b) = binder {
        ctor.set_scalar_field(nobj, 8, b);
    }
    Ok(ctor)
}

/// Lean's own object for an `Expr` handle.
pub fn native_expr<C: Core>(rt: &mut Rt<MetaHost<C>>, o: Ref<lean_rt::views::Expr>) -> R<Obj<lean_rt::views::Expr>> {
    native_term(rt, o.erase())?.downcast().or_else(trap)
}

/// Lean's `Level.data` of a level handle: computed directly from `LevelStore` without projecting child handles.
pub fn level_data<C: Core>(rt: &mut Rt<MetaHost<C>>, o: Ref) -> R<u64> {
    let (_, d) = live(o)?;
    if let Some(v) = rt.host.hs.slot(d).data {
        return Ok(v);
    }
    let id = rt.host.hs.slot(d).id;
    let v = level_data_native(&mut rt.host, Level(id))?;
    rt.host.hs.slot(d).data = Some(v);
    Ok(v)
}

/// The store term of a Lean `Expr` (a handle or Lean's object, borrowed). `mdata` is dropped: the engine
/// has no metadata, and Lean's `whnf`, `isDefEq` and `inferType` look through it.
pub fn to_expr<C: Core>(h: &mut MetaHost<C>, o: Ref) -> R<Expr> {
    let _meter = super::meters::enter(super::meters::Kind::Terms);
    if let Some(e) = expr_handle(h, o)? { return Ok(e); }
    if o.is_external() {
        let (kind, _) = live(o)?;
        return trap(format!("an external object of kind {kind} as a term"));
    }
    if h.hs.conv_tracked_len() > h.hs.conv_collected.saturating_mul(2).max(1 << 16) {
        h.hs.collect_conversions();
    }
    let e = to_expr_go(h, o)?;
    Ok(expose_expr(h, e))
}

/// Observe the result once at the conversion boundary. A shared Lean node or an
/// engine handle can supply the whole term without visiting any of its levels.
#[inline]
fn expose_expr<C: Core>(h: &mut MetaHost<C>, e: Expr) -> Expr {
    if h.elab_held().m.st_ref().ex.has_lmvar(e) {
        for &i in &term_mvars(h, e).1 { expose_mvar(h, i); }
    }
    e
}

// An external handle keeps its name when Lean binds that name to another universe.
pub(super) fn visible_level_id<C: Core>(h: &mut MetaHost<C>, i: u32) -> u32 {
    if h.hs.rebound_names { scoped_level_alias(h, i).unwrap_or(i) } else { i }
}

pub(super) fn expose_mvar<C: Core>(h: &mut MetaHost<C>, i: u32) {
    let i = visible_level_id(h, i);
    if !h.sync.level_declared(i) && h.elab_held().m.lmvar_depth(i) != u32::MAX {
        h.sync.expose_level(i);
    }
}

fn remap_level(lv: &mut crate::level::LevelStore, l: Level, aliases: &FxHashMap<u32, u32>) -> Level {
    if aliases.is_empty() || !lv.has_mvar(l) { return l; }
    match lv.get(l) {
        LNode::MVar(i) => aliases.get(&i).map_or(l, |&j| lv.mvar(j)),
        LNode::Succ(a) => {
            let a = remap_level(lv, a, aliases);
            lv.succ(a)
        }
        LNode::Max(a, b) | LNode::IMax(a, b) => {
            let imax = matches!(lv.get(l), LNode::IMax(..));
            let (a, b) = (remap_level(lv, a, aliases), remap_level(lv, b, aliases));
            if imax { lv.imax_raw(a, b) } else { lv.max_raw(a, b) }
        }
        _ => l,
    }
}

/// The conversions of external handles in the current Lean context: a result computed for another context must not
/// be reused here.
fn scope<C: Core>(h: &mut MetaHost<C>) -> &mut ScopedAliases {
    let seq = h.sync.versions.last().map(|v| v.seq);
    let key = (seq, h.elab_held().m.assignment_revision());
    if h.hs.scoped_aliases.as_ref().is_none_or(|scope| scope.key != key) {
        h.hs.scoped_aliases = Some(ScopedAliases { key, exprs: FxHashMap::default(), levels: FxHashMap::default() });
    }
    h.hs.scoped_aliases.as_mut().expect("scoped aliases initialized")
}

/// The metavariable the engine's `old` stands for in the current Lean context: the one Lean binds its name to now,
/// unless `old` keeps its own identity there, as a native metavariable declared in that context or made after its
/// synchronization.
fn scoped_expr_alias<C: Core>(h: &mut MetaHost<C>, old: u32) -> Option<u32> {
    let current = h.hs.expr_alias(old)?;
    let declared = h.elab_held().m.mdecl(old).declared();
    let kept = declared && h.sync.versions.last().is_none_or(|v| (old as usize) >= v.mvars || v.declared.contains(&old));
    (!kept).then_some(current)
}

/// The universe metavariable the engine's `old` stands for in the current Lean context, as `scoped_expr_alias`.
fn scoped_level_alias<C: Core>(h: &mut MetaHost<C>, old: u32) -> Option<u32> {
    let current = h.hs.level_alias(old)?;
    // A name can come from Lean, a saved context or another task. The binding
    // itself identifies the handle, independently of any pending write-back.
    let live = h.elab_held().m.lmvar_depth(old) != u32::MAX;
    let kept = live && (!h.sync.has_level_context() || h.sync.level_declared(old));
    (!kept).then_some(current)
}

/// The metavariables and universe metavariables of `e`, which the declaration's terms keep.
fn term_mvars<C: Core>(h: &mut MetaHost<C>, e: Expr) -> std::rc::Rc<(Vec<u32>, Vec<u32>)> {
    if let Some(found) = h.hs.term_mvars.get(&e) { return found.clone(); }
    let st = h.elab_held().m.st_ref();
    let (mut exprs, mut levels) = (Vec::new(), Vec::new());
    let (mut seen, mut seen_levels) = (FxHashSet::default(), FxHashSet::default());
    let mut level = |l: Level, levels: &mut Vec<u32>| {
        let mut todo = vec![l];
        while let Some(l) = todo.pop() {
            if !st.lv.has_mvar(l) || !seen_levels.insert(l) { continue; }
            match st.lv.get(l) {
                LNode::MVar(i) => levels.push(i),
                LNode::Succ(a) => todo.push(a),
                LNode::Max(a, b) | LNode::IMax(a, b) => todo.extend([a, b]),
                _ => {}
            }
        }
    };
    let mut todo = vec![e];
    while let Some(x) = todo.pop() {
        if !st.ex.has_any_mvar(x) || !seen.insert(x) { continue; }
        match st.get(x) {
            E::MVar(i) => exprs.push(i),
            E::Sort(l) => level(l, &mut levels),
            E::Const(_, us) => for &l in st.lv.list_get(us) { level(l, &mut levels) },
            E::App(f, a) => todo.extend([f, a]),
            E::Lam(_, _, t, b) | E::Pi(_, _, t, b) => todo.extend([t, b]),
            E::Let(_, t, v, b, _) => todo.extend([t, v, b]),
            E::Proj(_, _, y) | E::MData(_, y) => todo.push(y),
            _ => {}
        }
    }
    let found = std::rc::Rc::new((exprs, levels));
    h.hs.term_mvars.insert(e, found.clone());
    found
}

/// Resolve an external handle's metavariables against the current Lean context. Pure Lean constructors resolve names
/// during conversion; a handle can have been constructed before Lean rebound a name.
fn remap_external_expr<C: Core>(h: &mut MetaHost<C>, e: Expr) -> Expr {
    if !h.hs.rebound_names || !h.elab_held().m.st_ref().ex.has_any_mvar(e) { return e; }
    if let Some(&r) = scope(h).exprs.get(&e) { return r; }
    let vars = term_mvars(h, e);
    let mut aliases = Aliases::default();
    for &i in &vars.0 {
        if let Some(j) = scoped_expr_alias(h, i) { aliases.exprs.insert(i, j); }
    }
    for &i in &vars.1 {
        if let Some(j) = scoped_level_alias(h, i) { aliases.levels.insert(i, j); }
    }
    let r = if aliases.is_empty() { e } else {
        h.elab_held().m.st().replace(e, &mut |st, sub, _| match st.get(sub) {
            E::MVar(i) => aliases.exprs.get(&i).map(|&j| st.mvar(j)),
            E::Sort(l) => {
                let new = remap_level(&mut st.lv, l, &aliases.levels);
                (new != l).then(|| st.sort(new))
            }
            E::Const(n, us) if !aliases.levels.is_empty() && st.lv.list_flags(us) & crate::level::HAS_MVAR != 0 => {
                let old = st.lv.list_get(us).to_vec();
                let new: Vec<_> = old.iter().map(|&l| remap_level(&mut st.lv, l, &aliases.levels)).collect();
                (old != new).then(|| st.cnst(n, &new))
            }
            _ => None,
        })
    };
    scope(h).exprs.insert(e, r);
    r
}

fn remap_external_level<C: Core>(h: &mut MetaHost<C>, l: Level) -> Level {
    if !h.hs.rebound_names || !h.elab_held().m.st_ref().lv.has_mvar(l) { return l; }
    if let Some(&r) = scope(h).levels.get(&l) { return r; }
    let mut levels = Vec::new();
    let mut todo = vec![l];
    while let Some(x) = todo.pop() {
        let lv = &h.elab_held().m.st_ref().lv;
        if !lv.has_mvar(x) { continue; }
        match lv.get(x) {
            LNode::MVar(i) => levels.push(i),
            LNode::Succ(a) => todo.push(a),
            LNode::Max(a, b) | LNode::IMax(a, b) => todo.extend([a, b]),
            _ => {}
        }
    }
    let mut aliases = FxHashMap::default();
    for i in levels {
        if let Some(j) = scoped_level_alias(h, i) { aliases.insert(i, j); }
    }
    let r = remap_level(&mut h.elab_held().m.st().lv, l, &aliases);
    scope(h).levels.insert(l, r);
    r
}

/// The store term of `o` if `o` is a live `K_EXPR` handle or lazy expression root, without interning plain Lean `Expr`s.
#[inline]
pub fn expr_handle<C: Core>(h: &mut MetaHost<C>, o: Ref) -> R<Option<Expr>> {
    if !o.is_external() { return Ok(None); }
    if let Some(e) = super::lazy_value::term(h, o) { return Ok(Some(expose_expr(h, e))); }
    let (k, d) = live(o)?;
    if k != K_EXPR { return Ok(None); }
    let e = Expr(h.hs.slot(d).id);
    let e = remap_external_expr(h, e);
    Ok(Some(expose_expr(h, e)))
}

/// The store term of `o` when the engine has a variable for each it mentions; `None` for a term of Lean code's own
/// variables (a telescope's), which Lean's term operations then work on as Lean objects (`terms`), without engine
/// variables of their own.
pub fn known_expr<C: Core>(h: &mut MetaHost<C>, o: Ref) -> R<Option<Expr>> {
    h.hs.known_only = true;
    let r = to_expr(h, o);
    h.hs.known_only = false;
    match r {
        Ok(e) => Ok(Some(e)),
        Err(lean_rt::interp::Trap(t)) if t == UNKNOWN => Ok(None),
        Err(e) => Err(e),
    }
}

const UNKNOWN: &str = "a variable the engine has none for";

/// The engine's level for `o` (borrowed), or `None` for one with a metavariable the engine has none for.
pub fn known_level<C: Core>(h: &mut MetaHost<C>, o: Ref) -> R<Option<Level>> {
    h.hs.known_only = true;
    let r = to_level(h, o);
    h.hs.known_only = false;
    match r {
        Ok(l) => Ok(Some(l)),
        Err(lean_rt::interp::Trap(t)) if t == UNKNOWN => Ok(None),
        Err(e) => Err(e),
    }
}

/// The engine's free variable for Lean's `id`, which no context the engine was given declares (Lean code made it):
/// undeclared until one does (`state::to_ctx`). Lean shows it as `_fvar.N` (`delabFVar`).
pub(super) fn undeclared_fvar<C: Core>(h: &mut MetaHost<C>, id: Ref<lean_rt::views::Name>) -> Expr {
    let shown = lean_rt::name::to_string(id).replacen("_uniq", "_fvar", 1);
    let name = h.elab_held().m.st().names.of(&shown);
    let e = h.elab_held().m.undeclared_fvar(name);
    let x = h.elab_held().m.fvar_id(e);
    let key = NameKey::of(id);
    h.hs.fvar_name.insert(x, key.clone());
    h.hs.map_fvar(key, x);
    e
}

/// The engine's metavariable for Lean's `id`, which the metavariable context the engine has seen does not declare
/// (Lean code made it since): undeclared until a sync does (`state::sync`).
pub(super) fn undeclared_mvar<C: Core>(h: &mut MetaHost<C>, id: Ref<lean_rt::views::Name>) -> (u32, Expr) {
    let name = native_name_ref(h, id);
    let e = h.elab_held().m.undeclared_mvar(name);
    let m = match h.elab_held().m.st_ref().get(e) { E::MVar(m) => m, _ => unreachable!("a metavariable") };
    let key = NameKey::of(id);
    h.hs.mvar_name.insert(m, key.clone());
    h.hs.bind_lean_mvar(key, m, false);
    (m, e)
}

/// A universe can occur in an expression or assignment before its declaration reaches the engine.
pub(super) fn undeclared_lmvar<C: Core>(h: &mut MetaHost<C>, id: Ref<lean_rt::views::Name>) -> (u32, Level) {
    let lean_name = native_name_ref(h, id);
    let order = lmvar_order(h, lean_name);
    let l = h.elab_held().m.undeclared_lmvar(order);
    let LNode::MVar(m) = h.elab_held().m.st_ref().lv.get(l) else { unreachable!("a universe metavariable") };
    let key = NameKey::of(id);
    h.hs.lmvar_name.insert(m, key.clone());
    super::state::bind_level(h, key, m);
    (m, l)
}

// The memo stays with its owned objects on Handles so rebinding during this walk also discards earlier conversions.
fn to_expr_go<C: Core>(h: &mut MetaHost<C>, o: Ref) -> R<Expr> {
    if let Some((k_full, _)) = o.external_word() {
        h.hs.conv_deps |= CONV_MVAR;
        let k = k_full & 0xff;
        if k == K_EXPR {
            return Ok(remap_external_expr(h, Expr((k_full >> 32) as u32)));
        }
        if k == super::lazy_value::K_LAZY_EXPR {
            return Ok(super::lazy_value::term(h, o).expect("lazy value"));
        }
        if k == K_DEAD {
            return trap("use of an engine term from an earlier declaration");
        }
        return trap(format!("an external object of kind {k} as a term"));
    }
    // Count incoming edges, independently of whether reference counts are
    // atomic. A subtree owned only by its parent needs no DAG memo.
    let shared = !o.is_sole_reference();
    if shared && let Some(&(e, deps)) = h.hs.conv.get(&o.addr()) {
        h.hs.conv_deps |= deps;
        return Ok(e);
    }
    let outer = std::mem::replace(&mut h.hs.conv_deps, 0);
    let f = |i| o.field(i);
    let t = o.tag() as usize;
    let e = match t {
        tags::BVAR => {
            let idx = f(0);
            let i = if idx.is_scalar() {
                idx.unbox()
            } else {
                let index: Ref<lean_rt::view::Nat> = typed(idx)?;
                let Some(i) = index.to_machine::<u32>() else { return trap("too many bound variables"); };
                i as usize
            };
            if i >= super::boundary::MAX_BVAR_RANGE as usize {
                return trap("too many bound variables");
            }
            h.elab_held().m.st().bvar(i as u32)
        }
        tags::FVAR => {
            let id = typed::<lean_rt::views::Name>(f(0))?;
            if h.hs.fvar_alts.contains_key(&NameRef(id)) {
                h.hs.conv_deps |= CONV_FVAR_ALT;
            } else {
                h.hs.conv_deps |= CONV_FVAR;
            }
            match h.hs.fvar_of.get(&NameRef(id)) {
                Some(&x) => h.elab_held().m.st().fvar(x),
                None if h.hs.known_only => return trap(UNKNOWN),
                None => undeclared_fvar(h, id),
            }
        }
        tags::MVAR => {
            h.hs.conv_deps |= CONV_MVAR;
            let id = typed::<lean_rt::views::Name>(f(0))?;
            match h.hs.metavariable_names.exprs.get(&NameRef(id)) {
                Some(&m) => h.elab_held().m.st().mvar(m),
                None if h.hs.known_only => return trap(UNKNOWN),
                None => undeclared_mvar(h, id).1,
            }
        }
        tags::SORT => {
            let l = to_level(h, f(0))?;
            h.elab_held().m.st().sort(l)
        }
        tags::CONST => {
            let n = native_name_ref(h, f(0));
            let mut l = f(1);
            if l.is_scalar() {
                h.elab_held().m.st().cnst_l(n, Levels(0))
            } else {
                let mut us: smallvec::SmallVec<[Level; 4]> = smallvec::SmallVec::new();
                while !l.is_scalar() {
                    us.push(to_level(h, l.field(0))?);
                    l = l.field(1);
                }
                h.elab_held().m.st().cnst(n, &us)
            }
        }
        tags::APP => {
            let a = to_expr_go(h, f(0))?;
            let b = to_expr_go(h, f(1))?;
            h.elab_held().m.st().app(a, b)
        }
        tags::LAM | tags::FORALL => {
            let x = native_name_ref(h, f(0));
            let ty = to_expr_go(h, f(1))?;
            let b = to_expr_go(h, f(2))?;
            let bi = match o.scalar_field::<u8>(3, 8) {
                0 => BI::Default,
                1 => BI::Implicit,
                2 => BI::StrictImplicit,
                _ => BI::Inst,
            };
            if t == tags::LAM { h.elab_held().m.st().lam(x, bi, ty, b) } else { h.elab_held().m.st().pi(x, bi, ty, b) }
        }
        tags::LET => {
            let x = native_name_ref(h, f(0));
            let ty = to_expr_go(h, f(1))?;
            let v = to_expr_go(h, f(2))?;
            let b = to_expr_go(h, f(3))?;
            let nd = o.scalar_field::<u8>(4, 8) != 0;
            h.elab_held().m.st().mk(E::Let(x, ty, v, b, nd))
        }
        tags::LIT => {
            let l = f(0);
            let v = l.field(0);
            if l.tag() == 0 {
                if v.is_scalar() {
                    h.elab_held().m.st().nat_lit(v.unbox() as u64)
                } else {
                    let n = lean_rt::prims::num::big(v);
                    let n = n.to_biguint().unwrap();
                    h.elab_held().m.mk_nat_big(n)
                }
            } else {
                let s = v.str();
                let st = h.elab_held().m.st();
                let i = st.ex.strs.intern(s.into());
                st.mk(E::Str(i))
            }
        }
        tags::MDATA => {
            let x = to_expr_go(h, f(1))?;
            let kv = kv_of(h, f(0))?;
            h.elab_held().m.st().mdata(kv, x)
        }
        tags::PROJ => {
            let idx = f(1);
            let s = native_name_ref(h, f(0));
            let y = to_expr_go(h, f(2))?;
            let st = h.elab_held().m.st();
            let index = if idx.is_scalar() {
                match u32::try_from(idx.unbox()) {
                    Ok(i) => ProjIndex::Small(i),
                    Err(_) => st.ex.proj_index(num_bigint::BigUint::from(idx.unbox())),
                }
            } else {
                let index: Ref<lean_rt::view::Nat> = typed(idx)?;
                match index.to_machine::<u32>() {
                    Some(i) => ProjIndex::Small(i),
                    None => st.ex.proj_index(lean_rt::prims::num::big(index.erase()).to_biguint().unwrap()),
                }
            };
            st.mk(E::Proj(s, index, y))
        }
        _ => return trap(format!("an object with tag {t} as a term")),
    };
    let deps = h.hs.conv_deps;
    h.hs.conv_deps = outer | deps;
    if shared {
        let rev = if deps == 0 && o.is_persistent() {
            o.downcast::<lean_rt::views::Expr>().ok().map(|typed| ConvRev::Persistent(typed.to_owned()))
        } else {
            let bucket = &mut h.hs.conversions[deps as usize];
            let slot = bucket.len();
            bucket.push(o.to_owned());
            Some(ConvRev::Conversion { deps, slot })
        };
        h.hs.conv.insert(o.addr(), (e, deps));
        if h.hs.fvar_alts.is_empty() && let Some(rev) = rev && o.downcast::<lean_rt::views::Expr>().is_ok() {
            h.hs.conv_rev.insert(e, rev);
        }
    }
    Ok(e)
}

/// A Lean `KVMap` (a list of `(Name × DataValue)` pairs) as the store's.
pub(super) fn kv_of<C: Core>(h: &mut MetaHost<C>, mut l: Ref) -> R<KV> {
    let mut es = Vec::new();
    while !l.is_scalar() {
        let p = l.field(0);
        let (k, v) = (p.field(0), p.field(1));
        let val = match v.tag() {
            0 => KVal::Str(v.field(0).str().into()),
            1 => KVal::Bool(v.scalar_field::<u8>(0, 0) != 0),
            2 => KVal::Name(native_name_ref(h, v.field(0))),
            3 => KVal::Nat(lean_rt::prims::num::big(v.field(0)).to_biguint().unwrap()),
            4 => KVal::Int(lean_rt::prims::num::int_big(v.field(0))),
            5 => KVal::Syntax(super::syntax::metadata_syntax(h, v.field(0))?.into()),
            t => return trap(format!("unknown DataValue tag {t}")),
        };
        es.push((native_name_ref(h, k), val));
        l = l.field(1);
    }
    Ok(h.elab_held().m.st().kv(&es))
}

/// The store's metadata map as Lean's `KVMap`.
pub(super) fn kvmap<C: Core>(h: &mut MetaHost<C>, kv: KV) -> Obj {
    let beats = lean_rt::obj::heartbeats();
    let l = kvmap_go(h, kv);
    lean_rt::obj::set_heartbeats(beats);
    l
}

fn kvmap_go<C: Core>(h: &mut MetaHost<C>, kv: KV) -> Obj {
    let es = h.elab_held().m.st_ref().kv_entries(kv).to_vec();
    let mut l = Obj::scalar(0);
    for (k, v) in es.into_iter().rev() {
        let dv = match v {
            KVal::Str(s) => Obj::ctor(0, [Obj::string(&s)], 0),
            KVal::Bool(b) => {
                let mut o = Obj::ctor(1, [], 1);
                o.set_scalar_field(0, 0, b as u8);
                o
            }
            KVal::Name(n) => Obj::ctor(2, [name_obj(h, n)], 0),
            KVal::Nat(n) => Obj::ctor(3, [Obj::<lean_rt::view::Nat>::of_big(n.into()).erase()], 0),
            KVal::Int(i) => Obj::ctor(4, [Obj::<lean_rt::containers::Int>::of_int(i).erase()], 0),
            KVal::Syntax(s) => Obj::ctor(5, [super::syntax::lean_metadata_syntax(h, &s)], 0),
        };
        let p = Obj::ctor(0, [name_obj(h, k), dv], 0);
        l = Obj::ctor(1, [p, l], 0);
    }
    l
}

/// A level returned to the engine may be the only reference to the universes whose
/// assignments Lean will inspect. Its fields need not have been projected.
pub(super) fn expose_level<C: Core>(h: &mut MetaHost<C>, l: Level) {
    let store = &h.elab_held().m.st_ref().lv;
    if !store.has_mvar(l) { return; }
    if let LNode::MVar(i) = store.get(l) {
        expose_mvar(h, i);
        return;
    }
    let mut todo = vec![l];
    let mut seen = FxHashSet::default();
    while let Some(u) = todo.pop() {
        let store = &h.elab_held().m.st_ref().lv;
        if !store.has_mvar(u) || !seen.insert(u) { continue; }
        match store.get(u) {
            LNode::MVar(i) => expose_mvar(h, i),
            LNode::Succ(u) => todo.push(u),
            LNode::Max(a, b) | LNode::IMax(a, b) => todo.extend([a, b]),
            _ => {}
        }
    }
}

pub fn to_level<C: Core>(h: &mut MetaHost<C>, o: Ref) -> R<Level> {
    let _meter = super::meters::enter(super::meters::Kind::Terms);
    if o.is_scalar() {
        // `Level.zero`, the only constructor without fields.
        return Ok(crate::level::LevelStore::ZERO);
    }
    if o.is_external() {
        h.hs.conv_deps |= CONV_MVAR;
        let (k, _) = live(o)?;
        if k != K_LEVEL { return trap(format!("an external object of kind {k} as a level")); }
        let l = remap_external_level(h, Level(handle_store_id(o)));
        expose_level(h, l);
        return Ok(l);
    }
    let f = |i| o.field(i);
    Ok(match o.tag() {
        0 => crate::level::LevelStore::ZERO,
        1 => {
            let u = to_level(h, f(0))?;
            h.elab_held().m.st().lv.succ(u)
        }
        2 | 3 => {
            let u = to_level(h, f(0))?;
            let v = to_level(h, f(1))?;
            let lv = &mut h.elab_held().m.st().lv;
            if o.tag() == 2 { lv.max_raw(u, v) } else { lv.imax_raw(u, v) }
        }
        4 => {
            let n = native_name_ref(h, typed::<lean_rt::views::Name>(f(0))?);
            h.elab_held().m.st().lv.param(n)
        }
        5 => {
            h.hs.conv_deps |= CONV_MVAR;
            let id = typed::<lean_rt::views::Name>(f(0))?;
            match h.hs.metavariable_names.levels.get(&NameRef(id)).copied() {
                Some(m) => {
                    expose_mvar(h, m);
                    h.elab_held().m.st().lv.mvar(m)
                }
                None if !h.hs.retained_lmvars.is_empty() && { let n = native_name_ref(h, id); h.hs.retained_lmvars.contains(&n) } => {
                    let n = native_name_ref(h, id);
                    h.elab_held().m.st().lv.param(n)
                }
                None if h.hs.known_only => return trap(UNKNOWN),
                None => undeclared_lmvar(h, id).1,
            }
        }
        t => return trap(format!("an object with tag {t} as a level")),
    })
}

fn lmvar_run_of(names: &crate::name::Names, lean_name: crate::name::Name) -> Option<usize> {
    let parts = names.parts(lean_name);
    match parts.as_slice() {
        [crate::name::Part::Str(root), crate::name::Part::Num(n), ..] if names.sym_str(*root) == "_uniq" => {
            Some(*n as usize / super::frame::RUN_NAMES)
        }
        _ => None,
    }
}

fn lmvar_created_after(
    run: Option<usize>,
    run_lmvar_counts: &[u32],
    diagnostic_run_lmvar_counts: &[u32],
    fallback: u32,
) -> u32 {
    run.and_then(|r| {
        if r >= super::frame::DIAGNOSTIC_RUN_BASE {
            r.checked_sub(super::frame::DIAGNOSTIC_RUN_BASE + 1)
                .and_then(|i| diagnostic_run_lmvar_counts.get(i))
        } else {
            r.checked_sub(1).and_then(|i| run_lmvar_counts.get(i))
        }
    })
    .copied()
    .unwrap_or(fallback)
}

/// The order of a universe metavariable Lean code named `lean_name`: one Lean run `R` named `_uniq.N…`, with `N` in
/// its range of indices (`frame::RUN_NAMES`), comes after the engine's metavariables made before the run started;
/// another one after all of them.
pub(super) fn lmvar_order<C: Core>(h: &mut MetaHost<C>, lean_name: crate::name::Name) -> crate::meta::LMVarOrder {
    let (run, fallback) = {
        let elab = h.elab_held();
        (lmvar_run_of(&elab.m.st_ref().names, lean_name), elab.m.num_lmvars() as u32)
    };
    let created_after = lmvar_created_after(run, &h.run_lmvar_counts, &h.diagnostic_run_lmvar_counts, fallback);
    crate::meta::LMVarOrder { created_after, lean_name }
}

#[cfg(test)]
mod tests {
    use super::*;
    use lean_rt::views::Name;

    /// A name of its own, `Name.str .anonymous s`.
    fn name(s: &str) -> Obj<Name> {
        Obj::<Name>::str(Obj::scalar(0).downcast().unwrap(), Obj::string(s).downcast().unwrap())
    }

    #[test]
    fn lmvar_order_resolves_diagnostic_run_counts() {
        let mut names = crate::name::Names::new();
        let uniq = names.str(crate::name::Name::ANON, "_uniq");
        let elab_name = names.num(uniq, (super::super::frame::RUN_NAMES + 5) as u64);
        let diag1_a = names.num(uniq, ((super::super::frame::DIAGNOSTIC_RUN_BASE + 1) * super::super::frame::RUN_NAMES + 3) as u64);
        let diag1_b = names.num(uniq, ((super::super::frame::DIAGNOSTIC_RUN_BASE + 1) * super::super::frame::RUN_NAMES + 9) as u64);
        let diag2 = names.num(uniq, ((super::super::frame::DIAGNOSTIC_RUN_BASE + 2) * super::super::frame::RUN_NAMES + 1) as u64);
        let info_name = names.num(uniq, (1u64 << 62) + 1);

        let run_counts = [4, 7];
        let diag_counts = [10, 12];
        assert_eq!(lmvar_created_after(lmvar_run_of(&names, elab_name), &run_counts, &diag_counts, 99), 4);
        // Multiple universe metavariables from one diagnostic run share their run's `created_after` even as `fallback` grows.
        assert_eq!(lmvar_created_after(lmvar_run_of(&names, diag1_a), &run_counts, &diag_counts, 20), 10);
        assert_eq!(lmvar_created_after(lmvar_run_of(&names, diag1_b), &run_counts, &diag_counts, 21), 10);
        assert_eq!(lmvar_created_after(lmvar_run_of(&names, diag2), &run_counts, &diag_counts, 22), 12);
        assert_eq!(lmvar_created_after(lmvar_run_of(&names, info_name), &run_counts, &diag_counts, 99), 99);
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn restored_level_aliases_follow_the_visible_names() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            super::super::set_imports(&["Lean".into()]);
            let mut layer = super::super::Meta::<Native>::load().expect("LEAP_LEAN_PATH");
            let mut elab = crate::elab::Elab::new(Native::new(crate::env::Store::empty(),
                crate::env::Env::new(Vec::new()), crate::info::Info::default()));
            let prop = elab.m.st.prop();
            let root = elab.m.new_mvar(prop, crate::meta::MKind::Natural);
            let u = elab.m.new_lmvar();
            let v = elab.m.new_lmvar();
            let LNode::MVar(i) = elab.m.st.lv.get(u) else { unreachable!() };
            let LNode::MVar(j) = elab.m.st.lv.get(v) else { unreachable!() };
            layer.rt.with_test_elab(&mut elab, |rt| {
                let key = NameKey::of(name("u").borrow());
                rt.host.hs.lmvar_name.insert(i, key.clone());
                rt.host.hs.bind_lean_mvar(key.clone(), i, true);
                let base = super::super::state::initial(rt, &[root]).unwrap();
                let revision = rt.elab().m.assignment_revision();
                let seq = rt.host.sync.versions.last().unwrap().seq;
                let handle = level(&mut rt.host, u);
                assert_eq!(remap_external_level(&mut rt.host, u), u);
                let name = proj(rt, handle.borrow().erase(), 0).unwrap().to_owned();
                let other = super::super::state::hand_over(rt, base.clone(), &[]).unwrap();
                assert!(rt.host.sync.versions.last().unwrap().lmvars.contains(&i));
                super::super::state::sync(rt, base.borrow()).unwrap();
                assert_eq!(rt.elab().m.assignment_revision(), revision);
                assert_eq!(rt.host.sync.versions.last().unwrap().seq, seq);
                rt.host.hs.lmvar_name.insert(j, key.clone());
                rt.host.hs.bind_lean_mvar(key, j, true);
                assert_eq!(remap_external_level(&mut rt.host, u), v);
                assert!(proj(rt, handle.borrow().erase(), 0).unwrap().same(name.borrow()));
                let visible = super::super::state::hand_over(rt, base, &[]).unwrap();
                let top = rt.host.sync.versions.last().unwrap();
                assert!(!top.lmvars.contains(&i) && top.lmvars.contains(&j));
                drop((handle, visible, other));
                rt.host.sync.end_declaration();
            });
        }).unwrap().join().unwrap();
    }

    #[test]
    fn aliases_follow_metavariable_bindings_across_task_switches() {
        let mut h = Handles::default();
        let name = name("sameMVarId");
        let key = NameKey::of(name.borrow());
        let level_name = super::tests::name("sameLevelId");
        let level_key = NameKey::of(level_name.borrow());

        h.mvar_name.insert(1, key.clone());
        h.bind_lean_mvar(key.clone(), 1, false);
        h.lmvar_name.insert(3, level_key.clone());
        h.bind_lean_mvar(level_key.clone(), 3, true);
        let mut saved = h.fork_task_bindings();

        h.mvar_name.insert(2, key.clone());
        h.bind_lean_mvar(key.clone(), 2, false);
        h.lmvar_name.insert(4, level_key.clone());
        h.bind_lean_mvar(level_key.clone(), 4, true);
        assert_eq!(h.expr_alias(1), Some(2));
        assert_eq!(h.level_alias(3), Some(4));

        h.exchange_task_bindings(&mut saved);
        assert_eq!(h.mvar_bindings()[&key], 1);
        assert_eq!(h.lmvar_bindings()[&level_key], 3);
        assert_eq!(h.expr_alias(2), Some(1));
        assert_eq!(h.level_alias(4), Some(3));

        h.exchange_task_bindings(&mut saved);
        assert_eq!(h.mvar_bindings()[&key], 2);
        assert_eq!(h.lmvar_bindings()[&level_key], 4);
    }

    /// A new handle of the declaration, and a reference of the caller's.
    fn local(h: &mut Handles, kind: usize, id: u32) -> Obj {
        let d = new_handle(h, kind, id, false, 0);
        h.handle(d).to_owned()
    }

    /// A new lasting handle, and a reference of the caller's.
    fn lasting(h: &mut Handles, kind: usize, id: u32) -> Obj {
        let d = new_handle(h, kind, id, true, 0);
        h.handle(d).to_owned()
    }

    #[test]
    fn a_local_handles_fields_go_with_its_slot() {
        let mut h = Handles::default();
        let parent = local(&mut h, K_EXPR, 1);
        let child = lasting(&mut h, K_EXPR, 2);
        let d = h.local[&1];
        h.entry_mut(d).set_field(1, child.clone());
        assert!(h.entry(d).field_of(parent.borrow(), 1).is_some_and(|field| field.same(child.borrow())));
        h.end_declaration();
        assert_eq!(kind_of(parent.borrow()).map(|(k, _)| k), Some(K_DEAD));
        // The dead parent keeps the field it lent while the caller holds it.
        assert_eq!(child.borrow().ref_count(), 3);
        drop(parent);
        h.release_retired();
        // The caller's reference and the lasting slot's.
        assert_eq!(child.borrow().ref_count(), 2);
        assert!(h.retired.is_empty());
    }

    #[test]
    fn variable_names_follow_their_native_context_and_keep_saved_values_alive() {
        let name = name("a_local_name");
        let key = NameKey::of(name.borrow());
        let mut outer = Handles::default();
        outer.mvar_name.insert(1, key.clone());
        outer.metavariable_names.exprs.insert(key, 1);
        assert_eq!(name.borrow().ref_count(), 3);
        let mut isolated = Handles::default();
        outer.swap_context(&mut isolated);
        outer.end_declaration();
        assert_eq!(name.borrow().ref_count(), 3);
        assert!(isolated.mvar_name[&1].name().same(name.borrow()));
        isolated.end_declaration();
        assert_eq!(name.borrow().ref_count(), 1);
        outer.mvar_name.insert(2, NameKey::of(name.borrow()));
        drop(outer);
        assert_eq!(name.borrow().ref_count(), 1);
        assert_eq!(lean_rt::name::to_string(name.borrow()), "a_local_name");
    }

    #[test]
    fn materialized_literals_keep_shared_children_and_release_unused_roots() {
        let mut h = Handles::default();
        let scalar = Obj::ctor(0, [Obj::scalar(7)], 0);
        h.lits.insert(1, scalar.clone());
        h.collect_lasting();
        assert!(h.lits[&1].borrow().same(scalar.borrow()));
        drop(scalar);
        h.collect_lasting();
        assert!(h.lits.is_empty());

        let text = Obj::string("a shared literal");
        let literal = Obj::ctor(1, [text.clone()], 0);
        let address = literal.borrow().addr();
        h.lits.insert(2, literal);
        h.collect_lasting();
        assert_eq!(h.lits[&2].borrow().addr(), address);
        assert_eq!(text.borrow().str(), "a shared literal");
        drop(text);
        h.collect_lasting();
        assert!(h.lits.is_empty());
    }

    #[test]
    fn materialized_level_lists_keep_shared_tails_and_release_unused_handles() {
        let mut h = Handles::default();
        let first = lasting(&mut h, K_LEVEL, 1);
        let second = lasting(&mut h, K_LEVEL, 2);
        let tail = Obj::ctor(1, [second, Obj::scalar(0)], 0);
        let head = Obj::ctor(1, [first, tail.clone()], 0);
        let address = head.borrow().addr();
        h.lists.insert(1, head);
        h.collect_lasting();
        assert_eq!(h.lists[&1].borrow().addr(), address);
        assert_eq!(h.lasting_lv.len(), 2);
        drop(tail);
        h.collect_lasting();
        assert!(h.lists.is_empty());
        assert!(h.lasting_lv.is_empty());
        assert_eq!(h.free_lasting_slots.len(), 2);
    }

    #[test]
    fn materialized_level_lists_preserve_distinct_live_handles_of_one_level() {
        let mut h = Handles::default();
        let original = lasting(&mut h, K_LEVEL, 1);
        let original_slot = h.lasting_lv[&1];
        let list = Obj::ctor(1, [original.clone(), Obj::scalar(0)], 0);
        let address = list.borrow().addr();
        h.lists.insert(1, list);
        let replacement = lasting(&mut h, K_LEVEL, 1);
        drop(replacement);
        h.collect_lasting();
        assert_eq!(h.lists[&1].borrow().addr(), address);
        assert!(h.lists[&1].borrow().field(0).same(original.borrow()));
        drop(original);
        h.lasting_lv.insert(1, original_slot);
        h.collect_lasting();
        assert!(h.lists.is_empty());
        assert!(h.lasting_lv.is_empty());
    }

    #[test]
    fn materialized_cache_roots_release_their_ownership_when_dropped() {
        let value = Obj::ctor(0, [Obj::scalar(42)], 0);
        {
            let mut h = Handles::default();
            h.lits.insert(1, value.clone());
        }
        assert_eq!(value.borrow().ref_count(), 1);
        assert_eq!(value.borrow().field(0).unbox(), 42);
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn command_readers_retire_private_ids_before_the_next_publication() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            use crate::elab::Elab;
            use crate::env::{Env, Store};
            use crate::meta::{Meta as Native, realize::EnvironmentReader};
            use super::super::{Meta as Layer, syntax};

            super::super::set_imports(&["Lean".into()]);
            let mut owner = Elab::new(Native::new(Store::empty(), Env::new(Vec::new()), Default::default()));
            owner.m.st.set_checkpoint();
            let mut reader = EnvironmentReader::default();
            let publish = |m: &mut Native| {
                let state = m.realization_environment(false).into();
                m.publish_environment(state).unwrap()
            };
            let mut first = Elab::new(reader.enter(publish(&mut owner.m)));
            let private = first.m.st.names.of("ReaderUniverse");
            let u = first.m.st.lv.param(private);
            let us = first.m.st.lv.list(&[u]);
            let x = first.m.st.cnst(private, &[u]);
            assert!(first.m.st.ex.is_lasting(x));
            assert!(!first.m.st.ex.is_stable(x));
            let (spelling, published) = {
                let mut layer = Layer::<Native>::enter(&mut first).unwrap();
                let h = &mut layer.rt.host;
                let spelling = syntax::lean_name_ref(h, private);
                assert_eq!(syntax::native_name_ref(h, spelling), private);
                let obj = expr(h, x);
                assert_eq!(handle_tag(obj.borrow().external_word().unwrap().0), tags::CONST);
                drop(levels(h, us));
                assert!(make_lasting(h, obj.borrow(), Ref::scalar(0)).is_err());
                let captured = super::super::env::retain_value(&mut layer.rt, obj.borrow()).unwrap();
                assert!(!captured.borrow().is_external());
                (spelling, captured)
            };
            super::super::forget_terms::<Native>();
            reader.release(first.m);

            // The producer appends different data at the same four indices.
            let name = owner.m.st.names.of("OwnerUniverse");
            let v = owner.m.st.lv.succ(Level(0));
            let vs = owner.m.st.lv.list(&[v]);
            let y = owner.m.st.nat_lit(671);
            assert_eq!((name, v, vs, y), (private, u, us, x));
            let mut second = Elab::new(reader.enter(publish(&mut owner.m)));
            let mut layer = Layer::<Native>::enter(&mut second).unwrap();
            let h = &mut layer.rt.host;
            assert_ne!(syntax::native_name_ref(h, spelling), name);
            let restored = to_expr(h, published.borrow()).unwrap();
            let E::Const(n, _) = h.elab_held().m.st_ref().get(restored) else { panic!("published constant") };
            assert_eq!(h.elab_held().m.st_ref().names.display(n), "ReaderUniverse");
            assert!(syntax::same_name(&h.elab_held().m.st_ref().names, name,
                Obj::<Name>::of_str("OwnerUniverse").borrow().erase()));
            assert!(!syntax::lean_name_ref(h, name).same(spelling));
            let obj = expr(h, y);
            assert_eq!(handle_tag(obj.borrow().external_word().unwrap().0), tags::LIT);
            let list = levels(h, vs);
            assert!(list.borrow().field(0).same(level(h, v).borrow().erase()));
            assert_eq!(handle_tag(list.borrow().field(0).external_word().unwrap().0), level_tag(LNode::Succ(Level(0))));
        }).unwrap().join().unwrap();
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn materialized_field_getters_return_owned_references() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            super::super::set_imports(&["Lean".into()]);
            let mut layer = super::super::Meta::<Native>::load().expect("meta image");
            let mut elab = crate::elab::Elab::new(Native::new(crate::env::Store::empty(),
                crate::env::Env::new(Vec::new()), crate::info::Info::default()));
            let term = elab.m.st.nat_lit(42);
            let term = elab.m.st.persist(term).unwrap();
            let universe = elab.m.st.lv.succ(Level(0));
            let us = elab.m.st.lv.list(&[universe]);
            let us = elab.m.st.lv.persist_list(us).unwrap();
            layer.rt.with_test_elab(&mut elab, |rt| {
                let h = &mut rt.host;
                let first = literal(h, term, E::Nat(42));
                let second = literal(h, term, E::Nat(42));
                assert!(first.borrow().same(second.borrow()));
                assert_eq!(first.borrow().ref_count(), 3);
                h.hs.collect_lasting();
                assert_eq!(first.borrow().field(0).unbox(), 42);
                drop((first, second));
                h.hs.collect_lasting();
                assert!(h.hs.lits.is_empty());

                let first = levels(h, us);
                let second = levels(h, us);
                assert!(first.borrow().same(second.borrow()));
                assert_eq!(first.borrow().ref_count(), 3);
                h.hs.collect_lasting();
                assert!(h.hs.lists[&us.0].borrow().same(first.borrow()));
                drop((first, second));
                h.hs.collect_lasting();
                assert!(h.hs.lists.is_empty());
                assert!(h.hs.lasting_lv.is_empty());
            });
        }).unwrap().join().unwrap();
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn goal_lists_retain_imported_variable_names() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            super::super::set_imports(&["Lean".into()]);
            let mut layer = super::super::Meta::<crate::meta::Meta>::load().expect("meta image");
            let h = &mut layer.rt.host;
            let name = name("imported_goal");
            h.hs.mvar_name.insert(42, NameKey::of(name.borrow()));
            let goals = super::super::lean_goals(h, &[42]).erase();
            assert_eq!(name.borrow().ref_count(), 3);
            h.hs.end_declaration();
            assert_eq!(name.borrow().ref_count(), 2);
            drop(name);
            assert_eq!(lean_rt::name::to_string(typed(goals.borrow().field(0)).unwrap()), "imported_goal");
        }).unwrap().join().unwrap();
    }

    #[test]
    fn lasting_collection_preserves_saved_fields_and_reuses_expired_slots() {
        let mut h = Handles::default();
        let parent = lasting(&mut h, K_EXPR, 1);
        let child = lasting(&mut h, K_EXPR, 2);
        let slot = h.lasting[&1];
        h.entry_mut(slot).set_field(0, child.clone());
        h.entry_mut(slot).set_field(1, child.clone());
        drop(parent);
        h.collect_lasting();
        assert!(!h.lasting.contains_key(&1));
        assert!(h.handle(h.lasting[&2]).same(child.borrow()));
        assert_eq!(child.borrow().ref_count(), 2);
        let next = lasting(&mut h, K_EXPR, 3);
        assert_eq!(h.lasting[&3], slot);
        drop((next, child));
        h.collect_lasting();
        assert!(h.lasting.is_empty());
        assert_eq!(h.free_lasting_slots.len(), 2);
    }

    #[test]
    fn lasting_collection_keeps_fields_while_their_parent_is_saved() {
        let mut h = Handles::default();
        let parent = lasting(&mut h, K_EXPR, 1);
        let child = lasting(&mut h, K_EXPR, 2);
        let child_address = child.borrow().addr();
        let slot = h.lasting[&1];
        h.entry_mut(slot).set_field(0, child);
        h.collect_lasting();
        assert!(h.handle(h.lasting[&1]).same(parent.borrow()));
        assert_eq!(h.handle(h.lasting[&2]).addr(), child_address);
        drop(parent);
        h.collect_lasting();
        assert!(h.lasting.is_empty());
        assert_eq!(h.free_lasting_slots.len(), 2);
    }

    #[test]
    fn lasting_collection_keeps_distinct_handles_of_the_same_persisted_term() {
        let mut h = Handles::default();
        let first = lasting(&mut h, K_EXPR, 1);
        let first_slot = h.lasting[&1];
        let second = lasting(&mut h, K_EXPR, 1);
        h.entry_mut(first_slot).set_field(0, Obj::scalar(7));
        h.collect_lasting();
        assert_eq!(h.entry(first_slot).field_of(first.borrow(), 0).map(Ref::unbox), Some(7));
        assert!(h.handle(h.lasting[&1]).same(second.borrow()));
        drop(first);
        h.collect_lasting();
        assert!(h.handle(h.lasting[&1]).same(second.borrow()));
        assert_eq!(second.borrow().ref_count(), 2);
        drop(second);
        h.collect_lasting();
        assert!(h.lasting.is_empty());
        assert_eq!(h.free_lasting_slots.len(), 2);
    }

    #[test]
    fn lasting_collection_releases_levels_reached_through_owned_lists() {
        let mut h = Handles::default();
        let parent = lasting(&mut h, K_EXPR, 1);
        let level = lasting(&mut h, K_LEVEL, 1);
        let slot = h.lasting[&1];
        h.entry_mut(slot).set_field(0, Obj::ctor(1, [level, Obj::scalar(0)], 0));
        drop(parent);
        h.collect_lasting();
        assert!(h.lasting.is_empty());
        assert!(h.lasting_lv.is_empty());
        assert_eq!(h.free_lasting_slots.len(), 2);
    }

    #[test]
    fn conversion_collection_releases_dead_dags_and_keeps_live_roots() {
        let mut h = Handles::default();
        let leaf = Obj::ctor(tags::BVAR as u8, [Obj::scalar(7)], 8);
        let dead = Obj::ctor(tags::APP as u8, [leaf.clone(), leaf.clone()], 8);
        let live = Obj::ctor(tags::APP as u8, [leaf.clone(), Obj::scalar(0)], 8);
        let [leaf_at, dead_at, live_at] = [&leaf, &dead, &live].map(|o| o.borrow().addr());
        for (i, o) in [leaf, dead, live.clone()].into_iter().enumerate() {
            h.conv.insert(o.borrow().addr(), (Expr(i as u32), 0));
            h.conversions[0].push(o);
        }
        h.collect_conversions();
        assert_eq!(h.conversions[0].iter().map(|o| o.borrow().addr()).collect::<Vec<_>>(), vec![leaf_at, live_at]);
        assert!(!h.conv.contains_key(&dead_at));
        assert_eq!(h.conversions[0][0].borrow().ref_count(), 2);
        assert_eq!(live.borrow().ref_count(), 2);
        drop(live);
        h.collect_conversions();
        assert!(h.conv.is_empty());
        assert!(h.conversions[0].is_empty());
        assert_eq!(h.conv_collected, 0);
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn conversion_memo_reuses_shared_terms_without_pinning_unique_spines() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            super::super::set_imports(&["Lean".into()]);
            let mut layer = super::super::Meta::<Native>::load().expect("meta image");
            let mut elab = crate::elab::Elab::new(Native::new(crate::env::Store::empty(),
                crate::env::Env::new(Vec::new()), crate::info::Info::default()));
            layer.rt.with_test_elab(&mut elab, |rt| {
                let h = &mut rt.host;
                let leaf = Obj::ctor(tags::BVAR as u8, [Obj::scalar(7)], 8);
                let leaf_at = leaf.borrow().addr();
                let branch = Obj::ctor(tags::APP as u8, [leaf.clone(), leaf], 8);
                // The second argument is an external engine term, with its own lifetime.
                let arg = h.elab_held().m.st().bvar(3);
                let root = Obj::ctor(tags::APP as u8, [branch, expr(h, arg)], 8);
                let expected_leaf = h.elab_held().m.st().bvar(7);
                let expected_branch = h.elab_held().m.st().app(expected_leaf, expected_leaf);
                let expected = h.elab_held().m.st().app(expected_branch, arg);
                assert_eq!(to_expr(h, root.borrow()).unwrap(), expected);
                assert_eq!(h.hs.conv.len(), 1);
                assert_eq!(h.hs.conv[&leaf_at], (expected_leaf, 0));
                assert_eq!(root.borrow().ref_count(), 1);
                assert_eq!(root.borrow().field(0).ref_count(), 1);
                assert_eq!(root.borrow().field(0).field(0).ref_count(), 3);
                let shared = root.clone();
                assert_eq!(to_expr(h, root.borrow()).unwrap(), expected);
                assert_eq!(h.hs.conv.len(), 2);
                assert_eq!(h.hs.conv[&root.borrow().addr()], (expected, CONV_MVAR));
                assert_eq!(to_expr(h, root.borrow()).unwrap(), expected);
                drop((root, shared));
                h.hs.release_conversions();
                assert!(h.hs.conv.is_empty() && h.hs.conversions[0].is_empty() && h.hs.conversions[CONV_MVAR as usize].is_empty());
                h.hs.end_declaration();
            });
        }).unwrap().join().unwrap();
    }

    /// Restoring different metavariable bindings also drops dependent conversions
    /// of persistent objects. A task switch drops every conversion.
    #[test]
    fn restores_drop_volatile_conversions_and_task_switches_drop_all() {
        let mut h = Handles::default();
        let first_name = name("restoredMVarId");
        let first = NameKey::of(first_name.borrow());
        let saved = h.renames();
        h.mvar_name.insert(1, first.clone());
        h.bind_lean_mvar(first.clone(), 1, false);
        let [stable, volatile, persistent] = [0, 1, 2].map(|i| Obj::ctor(tags::BVAR as u8, [Obj::scalar(i)], 8));
        persistent.mark_persistent();
        let at = |o: &Obj| o.borrow().addr();
        let convert = |h: &mut Handles| {
            h.conv.insert(at(&stable), (Expr(0), 0));
            h.conversions[0].push(stable.clone());
            for (i, o) in [&volatile, &persistent].into_iter().enumerate() {
                h.conv.insert(at(o), (Expr(1 + i as u32), CONV_MVAR));
                h.conversions[CONV_MVAR as usize].push(o.clone());
            }
        };
        convert(&mut h);
        let current = h.renames();
        h.rename_to(&current);
        assert_eq!(h.conv.len(), 3);
        h.rename_to(&saved);
        assert_eq!(h.retired_mvar(first_name.borrow()), Some(1));
        assert_eq!(h.conv.keys().copied().collect::<Vec<_>>(), vec![at(&stable)]);
        assert!(h.conversions[CONV_MVAR as usize].is_empty());
        assert_eq!(volatile.borrow().ref_count(), 1);

        let mut task = h.fork_task_bindings();
        h.exchange_task_bindings(&mut task);
        assert!(h.conv.is_empty() && h.conversions[0].is_empty());
        let second = NameKey::of(name("taskMVarId").borrow());
        h.mvar_name.insert(2, second.clone());
        h.bind_lean_mvar(second, 2, false);
        convert(&mut h);
        h.exchange_task_bindings(&mut task);
        assert!(h.conv.is_empty() && h.conversions[0].is_empty() && h.conversions[CONV_MVAR as usize].is_empty());
        assert_eq!(stable.borrow().ref_count(), 1);
    }

    #[test]
    fn map_fvar_alt_switch_preserves_pure_non_alt_fvar_and_mvar_conversions() {
        let mut h = Handles::default();
        let alt_key = NameKey::of(name("altFVar").borrow());
        let plain_key = NameKey::of(name("plainFVar").borrow());
        h.map_fvar(alt_key.clone(), 1);
        h.map_fvar(alt_key.clone(), 2);
        h.add_fvar_alt(alt_key.clone(), 1, 2);
        h.map_fvar(plain_key.clone(), 3);

        let objects: [_; CONV_BUCKETS] =
            std::array::from_fn(|i| Obj::ctor(tags::BVAR as u8, [Obj::scalar(i)], 8));
        let check = |h: &Handles, invalidated: u8| {
            for (i, o) in objects.iter().enumerate() {
                let kept = i as u8 & invalidated == 0;
                assert_eq!(h.conv.contains_key(&o.borrow().addr()), kept, "dependencies {i}");
                assert_eq!(o.borrow().ref_count(), if kept { 2 } else { 1 });
            }
        };
        let populate = |h: &mut Handles| {
            for (i, o) in objects.iter().enumerate() {
                h.conv.insert(o.borrow().addr(), (Expr(i as u32), i as u8));
                h.conversions[i].push(o.clone());
            }
        };
        populate(&mut h);
        h.map_fvar(alt_key.clone(), 2);
        check(&h, 0);
        h.map_fvar(alt_key, 1);
        check(&h, CONV_FVAR_ALT);
        h.map_fvar(plain_key, 4);
        check(&h, CONV_FVAR | CONV_FVAR_ALT);
        h.release_conversions();
        populate(&mut h);
        h.release_volatile_conversions();
        check(&h, CONV_MVAR);
    }

    #[test]
    fn swap_metavariable_context_isolates_conv_rev_and_alpha_shared() {
        let mut outer = Handles::default();
        let mut inner = Handles::default();
        let a = Obj::ctor(tags::BVAR as u8, [Obj::scalar(1)], 8);
        let b = Obj::ctor(tags::BVAR as u8, [Obj::scalar(2)], 8);
        let a_expr = Expr(10);
        let b_expr = Expr(20);

        outer.conv.insert(a.borrow().addr(), (a_expr, 0));
        outer.conversions[0].push(a.clone());
        outer.conv_rev.insert(a_expr, ConvRev::Conversion { deps: 0, slot: 0 });
        assert_eq!(a.borrow().ref_count(), 2);
        assert!(outer.conv_rev_expr(a_expr).is_some_and(|o| o.borrow().addr() == a.borrow().addr()));

        // Swap into an isolated metavariable context and populate the same Held(0) slot with `b`.
        outer.swap_metavariable_context(&mut inner);
        assert!(outer.conv_rev_expr(a_expr).is_none());
        outer.conv.insert(b.borrow().addr(), (b_expr, 0));
        outer.conversions[0].push(b.clone());
        outer.conv_rev.insert(b_expr, ConvRev::Conversion { deps: 0, slot: 0 });
        assert!(outer.conv_rev_expr(a_expr).is_none());
        assert!(outer.conv_rev_expr(b_expr).is_some_and(|o| o.borrow().addr() == b.borrow().addr()));

        // Swap back: `a_expr` must still resolve to `a` and `b_expr` must not leak back.
        outer.swap_metavariable_context(&mut inner);
        assert!(outer.conv_rev_expr(a_expr).is_some_and(|o| o.borrow().addr() == a.borrow().addr()));
        assert!(outer.conv_rev_expr(b_expr).is_none());
    }

    /// A conversion that reaches a metavariable, a universe metavariable or an external handle, itself, through a
    /// node the memo does not keep or through a memo hit, is volatile: a restore of the bindings drops it and keeps the
    /// others, and the held term converts to what its names are bound to then.
    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn restores_drop_exactly_the_conversions_that_reach_metavariable_bindings() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            super::super::set_imports(&["Lean".into()]);
            let mut layer = super::super::Meta::<Native>::load().expect("meta image");
            let mut elab = crate::elab::Elab::new(Native::new(crate::env::Store::empty(),
                crate::env::Env::new(Vec::new()), crate::info::Info::default()));
            layer.rt.with_test_elab(&mut elab, |rt| {
                let h = &mut rt.host;
                let app = |f: &Obj, a: &Obj| Obj::ctor(tags::APP as u8, [f.clone(), a.clone()], 8);
                let at = |o: &Obj| o.borrow().addr();
                let saved = h.hs.renames();
                let mvar_name = name("restoredMVar");
                let leaf = Obj::ctor(tags::BVAR as u8, [Obj::scalar(7)], 8);
                let stable = app(&leaf, &leaf);
                let mvar = Obj::ctor(tags::MVAR as u8, [mvar_name.clone().erase()], 8);
                let level = Obj::ctor(5, [name("restoredLevel").erase()], 8);
                let sort = Obj::ctor(tags::SORT as u8, [level], 8);
                let arg = h.elab_held().m.st().bvar(3);
                let external = app(&leaf, &expr(h, arg));
                // The metavariable is reached through a node with a single reference, which the memo does not keep.
                let through_unique = app(&Obj::ctor(tags::APP as u8, [stable.clone(), mvar.clone()], 8), &leaf);
                let root = app(&app(&through_unique, &sort), &external);
                to_expr(h, root.borrow()).unwrap();
                let via_hit = app(&stable, &mvar);
                let held = via_hit.clone();
                let before = to_expr(h, via_hit.borrow()).unwrap();
                let volatile = |conv: &FxHashMap<usize, (Expr, u8)>, o: &Obj| conv[&at(o)].1 & CONV_MVAR != 0;
                assert!(!volatile(&h.hs.conv, &leaf) && !volatile(&h.hs.conv, &stable));
                for o in [&mvar, &sort, &external, &through_unique, &via_hit] {
                    assert!(volatile(&h.hs.conv, o));
                }
                assert_eq!(h.hs.conv.len(), 7);

                h.hs.rename_to(&saved);
                assert!(h.hs.retired_mvar(mvar_name.borrow()).is_some());
                let mut kept: Vec<_> = h.hs.conv.keys().copied().collect();
                kept.sort();
                let mut expected = vec![at(&leaf), at(&stable)];
                expected.sort();
                assert_eq!(kept, expected);
                assert!(h.hs.conversions[CONV_MVAR as usize].is_empty());
                assert_eq!(mvar.borrow().ref_count(), 3);

                let after = to_expr(h, held.borrow()).unwrap();
                let st = h.elab_held().m.st_ref();
                let (E::App(f, old), E::App(g, new)) = (st.get(before), st.get(after)) else { panic!("applications") };
                assert_eq!(f, g);
                assert!(matches!(st.get(new), E::MVar(_)) && old != new);
                drop((root, via_hit, held));
                h.hs.end_declaration();
            });
        }).unwrap().join().unwrap();
    }

    #[test]
    fn generated_variable_names_share_storage_across_declarations_and_realizations() {
        let mut h = Handles::default();
        let get = |h: &mut Handles, i| var_name(&mut h.mvar_name, &mut h.metavariable_names.exprs,
            &mut h.generated_names[1], &mut h.generated_prefixes[1], "_leap_mvar", i).name().addr();
        let name = get(&mut h, 42);
        assert_eq!(lean_rt::name::to_string(h.mvar_name[&42].name()), "_leap_mvar.42");
        let prefix = h.generated_prefixes[1].expect("the generated names' prefix");
        h.end_declaration();
        assert_eq!(get(&mut h, 42), name);
        let mut context = Handles::default();
        h.swap_context(&mut context);
        assert_eq!(get(&mut h, 42), name);
        get(&mut h, 43);
        assert!(h.generated_names[1][&43].erase().field(0).same(prefix));
        h.swap_context(&mut context);
        assert_eq!(h.metavariable_names.exprs[&NameRef(h.generated_names[1][&42])], 42);
        assert_eq!(h.generated_names[1].len(), 2);
        h.end_declaration();
        context.end_declaration();
    }

    #[test]
    fn handles_carry_their_kind_table_and_store_id() {
        let mut h = Handles { owner: 3, ..Handles::default() };
        let e = local(&mut h, K_EXPR, 7);
        let l = lasting(&mut h, K_LEVEL, u32::MAX);
        let words = |o: &Obj| {
            let (k, _) = o.borrow().external_word().expect("a handle");
            (k & 0xff, handle_store_id(o.borrow()), (k >> 8) as u8)
        };
        assert_eq!(words(&e), (K_EXPR, 7, 3));
        assert_eq!(words(&l), (K_LEVEL, u32::MAX, 3));
        h.end_declaration();
        assert_eq!(external_handle(e.borrow()).map(|(k, _)| k), Some(K_DEAD));
    }

    #[test]
    fn sweeps_release_shared_handles_their_table_alone_keeps() {
        let mut h = Handles::default();
        let kept = local(&mut h, K_EXPR, 1);
        let unused = local(&mut h, K_EXPR, 2);
        let saved = lasting(&mut h, K_EXPR, 3);
        for o in [&kept, &unused, &saved] { o.mark_mt(); }
        drop((unused, saved));
        h.collect_unused();
        assert!(h.local.contains_key(&1) && !h.local.contains_key(&2));
        h.collect_lasting();
        assert!(!h.lasting.contains_key(&3));
        drop(kept);
        h.collect_unused();
        assert!(h.local.is_empty());
        h.end_declaration();
    }

    #[test]
    fn unused_handles_release_shared_fields_and_reuse_slots() {
        let mut h = Handles::default();
        let parent = local(&mut h, K_EXPR, 1);
        let child = local(&mut h, K_EXPR, 2);
        let i = h.local[&1];
        h.entry_mut(i).set_field(0, child.clone());
        h.entry_mut(i).set_field(1, child.clone());
        drop(parent);
        h.collect_unused();
        assert!(!h.local.contains_key(&1));
        assert!(h.handle(h.local[&2]).same(child.borrow()));
        assert_eq!(child.borrow().ref_count(), 2);
        let next = local(&mut h, K_EXPR, 3);
        assert_eq!(h.local[&3], i);
        drop((next, child));
        h.collect_unused();
        assert!(h.local.is_empty());
        assert_eq!(h.free_slots.len(), 2);
        h.end_declaration();
    }

    #[test]
    fn unused_handle_fields_release_level_lists_without_retaining_levels() {
        let mut h = Handles::default();
        let parent = local(&mut h, K_EXPR, 1);
        let level = local(&mut h, K_LEVEL, 1);
        let d = h.local[&1];
        h.entry_mut(d).set_field(0, Obj::ctor(1, [level, Obj::scalar(0)], 0));
        drop(parent);
        h.collect_unused();
        assert!(h.local.is_empty());
        assert!(h.local_lv.is_empty());
        assert_eq!(h.free_slots.len(), 2);
        h.end_declaration();
    }

    #[test]
    fn declaration_end_keeps_referenced_handles_dead_until_their_owner_releases_them() {
        let mut h = Handles::default();
        let fieldless = local(&mut h, K_EXPR, 1);
        let with_field = local(&mut h, K_EXPR, 2);
        let field = Obj::string("projected");
        let slot = match kind_of(with_field.borrow()) {
            Some((_, HandleSlot::Local(i))) => i | LOCAL,
            other => panic!("expected local handle, got {other:?}"),
        };
        h.entry_mut(slot).set_field(0, field.clone());
        h.end_declaration();
        assert!(live(fieldless.borrow()).is_err());
        // A fieldless dead handle carries no borrowed fields, so only the caller's reference stays.
        assert_eq!(fieldless.borrow().ref_count(), 1);
        assert!(live(with_field.borrow()).is_err());
        // A dead handle with projected fields stays retired until the caller lets it go.
        assert_eq!(with_field.borrow().ref_count(), 2);
        assert_eq!(field.borrow().ref_count(), 2);
        drop((fieldless, with_field));
        h.release_retired();
        assert!(h.retired.is_empty());
        assert_eq!(field.borrow().ref_count(), 1);
    }

    /// Lean's own object for `o`, its handles replaced by their constructors' objects, the same for the same object.
    fn materialize<C: Core>(rt: &mut Rt<MetaHost<C>>, o: Ref<'_>, memo: &mut FxHashMap<usize, Obj>) -> R<Obj> {
        if o.is_scalar() { return Ok(o.to_owned()); }
        if let Some(value) = memo.get(&o.addr()) { return Ok(value.clone()); }
        let value = if let Some((k, _)) = external_handle(o) {
            let t = case_tag(rt, o)?;
            if k == K_LEVEL && t == 0 { return Ok(Obj::scalar(0)); }
            let n = if k == K_EXPR { [1, 1, 1, 1, 2, 2, 3, 3, 4, 1, 2, 3][t] } else { [0, 1, 2, 2, 1, 1][t] };
            let f = if k == K_EXPR { rt.host.hs.expr_ctor[t] } else { rt.host.hs.level_ctor[t] };
            let mut args = Vec::new();
            for i in 0..n {
                let field = proj(rt, o, i)?;
                args.push(lean_rt::typed::Value::Obj(materialize(rt, field, memo)?));
            }
            if k == K_EXPR && matches!(t, tags::LAM | tags::FORALL | tags::LET) {
                args.push(lean_rt::typed::Value::Scalar(sproj(rt, o, n, 8)?));
            }
            rt.call_values(f, args)?
        } else if let ObjKind::Ctor(t) = o.object_kind() {
            let mut fields = Vec::new();
            for child in o.children() { fields.push(materialize(rt, child, memo)?); }
            if fields.iter().zip(o.children()).all(|(field, child)| field.borrow().same(child)) {
                o.to_owned()
            } else {
                // Only a handle's list fields hold handles: list cells, without scalars.
                let Ok(cell) = <[Obj; 2]>::try_from(fields) else { return trap("a list cell") };
                Obj::ctor(t, cell, 0)
            }
        } else { o.to_owned() };
        memo.insert(o.addr(), value.clone());
        Ok(value)
    }

    /// The iterative walk with the data memo one entry below its limit: putting one child's data forgets the other's,
    /// whether that one was memoized before the walk or put by it.
    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn iterative_expr_data_survives_memo_rollover() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            super::super::set_imports(&["Lean".into()]);
            let mut layer = super::super::Meta::<Native>::load().expect("meta image");
            let mut elab = crate::elab::Elab::new(Native::new(crate::env::Store::empty(), crate::env::Env::new(Vec::new()), crate::info::Info::default()));
            let st = elab.m.st();
            let name = st.names.of("Nat.succ");
            let f = st.cnst(name, &[]);
            let a = st.nat_lit(42);
            let root = st.app(f, a);
            layer.rt.with_test_elab(&mut elab, |rt| {
                let h = &mut rt.host;
                let expected = expr_data_native(h, root).unwrap().unwrap();
                let ad = h.hs.expr_data_cache.get(a.0).unwrap();
                for cached_arg in [true, false] {
                    // Keys outside the term ids, one below the memo's limit.
                    let cache = &mut h.hs.expr_data_cache;
                    cache.clear();
                    for i in 0..((1u32 << 19) - 1) {
                        cache.put((1u32 << 31) + i, 0);
                    }
                    if cached_arg { cache.put(a.0, ad); }
                    assert_eq!(expr_data_native_iter(h, root).unwrap(), Some(expected));
                    assert!(h.hs.expr_data_cache.len() <= 3, "the memo forgot its entries");
                }
            });
        }).unwrap().join().unwrap();
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn handle_data_equals_lean_on_materialized_terms_and_levels() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            super::super::set_imports(&["Lean".into()]);
            let mut layer = super::super::Meta::<Native>::load().expect("meta image");
            let mut elab = crate::elab::Elab::new(Native::new(crate::env::Store::empty(), crate::env::Env::new(Vec::new()), crate::info::Info::default()));
            let (levels, terms) = {
                let st = elab.m.st();
                let name = st.names.of("DataTest.x");
                let u = st.lv.param(name);
                let v = st.lv.mvar(3);
                let mut levels = vec![crate::level::LevelStore::ZERO, u, v];
                levels.push(st.lv.succ(u));
                levels.push(st.lv.max_raw(u, v));
                levels.push(st.lv.imax_raw(u, v));
                let mut terms = vec![st.bvar(0), st.bvar(1048574), st.fvar(5), st.mvar(7), st.nat_lit(u64::MAX)];
                for &l in &levels { terms.push(st.sort(l)); }
                terms.push(st.cnst(name, &levels));
                let ty = st.prop();
                let kv = st.kv(&[]);
                let mut body = terms[0];
                for i in 0..265 {
                    body = match i % 6 {
                        0 => st.app(body, terms[i % terms.len()]),
                        1 => st.lam(name, crate::expr::BI::Implicit, ty, body),
                        2 => st.pi(name, crate::expr::BI::Inst, ty, body),
                        3 => st.mk(E::Let(name, ty, terms[i % terms.len()], body, i % 2 == 0)),
                        4 => st.proj(name, i as u32, body),
                        _ => st.mdata(kv, body),
                    };
                    terms.push(body);
                }
                (levels, terms)
            };
            layer.rt.with_test_elab(&mut elab, |rt| {
                for f in rt.host.hs.expr_ctor.into_iter().chain(rt.host.hs.level_ctor).filter(|&f| f != 0) {
                    rt.fns[f as usize].kind = lean_rt::interp::Kind::Ir;
                    rt.fns[f as usize].host = false;
                }
                let mut memo = FxHashMap::default();
                for (kind, ids) in [(K_LEVEL, levels.iter().map(|u| u.0).collect::<Vec<_>>()), (K_EXPR, terms.iter().map(|e| e.0).collect())] {
                    for id in ids {
                        let handle = if kind == K_EXPR { expr(&mut rt.host, Expr(id)) } else { level(&mut rt.host, Level(id)).erase() };
                        let r = handle.borrow();
                        if kind == K_LEVEL && Level(id) == crate::level::LevelStore::ZERO {
                            assert!(r.is_scalar() && r.unbox() == 0);
                            assert_eq!(to_level(&mut rt.host, r).unwrap(), Level(id));
                            continue;
                        }
                        if kind == K_EXPR {
                            for mdata in [false, true] {
                                let slots = rt.host.hs.local.len() + rt.host.hs.lasting.len();
                                let (_, count) = app_spine(rt, r, mdata).unwrap();
                                assert_eq!(rt.host.hs.local.len() + rt.host.hs.lasting.len(), slots);
                                let head = app_fn(rt, r, mdata).unwrap();
                                let (mut expected, mut n) = (r, 0);
                                loop {
                                    match case_tag(rt, expected).unwrap() {
                                        tags::APP => { expected = proj(rt, expected, 0).unwrap(); n += 1; }
                                        tags::MDATA if mdata => expected = proj(rt, expected, 1).unwrap(),
                                        _ => break,
                                    }
                                }
                                assert_eq!(count, n);
                                assert!(head.borrow().same(expected));
                            }
                        }
                        let flags = if kind == K_EXPR { Some(expr_flags(rt, r).unwrap()) } else { None };
                        if kind == K_EXPR {
                            let (_, slot) = live(r).unwrap();
                            assert!(rt.host.hs.slot(slot).data.is_none());
                        }
                        let actual = if kind == K_EXPR { expr_data(rt, r).unwrap() } else { level_data(rt, r).unwrap() };
                        let reference = materialize(rt, r, &mut memo).unwrap();
                        let reference = reference.borrow();
                        let expected = if reference.is_scalar() { 2221 } else { reference.scalar_field::<u64>(reference.num_objs(), 0) };
                        assert_eq!(actual, expected, "kind {kind}, id {id}");
                        if let Some(flags) = flags {
                            assert_eq!(flags, expected & (u64::MAX << 40), "flags of expression {id}");
                            assert_eq!(expr_flags(rt, reference).unwrap(), flags);
                        }
                    }
                }
            });
        }).unwrap().join().unwrap();
    }

    #[test]
    fn layer_for_lane_sweeps_unused_lane_lasting_handles_and_preserves_zygote() {
        let mut h = Handles::default();
        // Create two zygote lasting slots, then free one so `free_lasting_slots` is non-empty before fork.
        let z0 = new_handle(&mut h, K_EXPR, 10, true, tags::BVAR);
        let z1 = new_handle(&mut h, K_EXPR, 11, true, tags::BVAR);
        let keep_z0 = h.entry(z0).object().to_owned();
        h.collect_lasting();
        assert!(h.entries[z0].is_some());
        assert!(h.entries[z1].is_none());
        assert_eq!(h.free_lasting_slots, vec![z1]);
        // Drop external ref to z0 so z0 is unused in the zygote; lane sweep must still leave it untouched.
        drop(keep_z0);
        h.layer_for_lane();
        assert_eq!(h.zygote_entries_len, 2);
        assert!(h.free_lasting_slots.is_empty());
        // Lane allocations append after zygote slots, never reusing z1.
        let lane_keep = new_handle(&mut h, K_EXPR, 100, true, tags::BVAR);
        assert!(lane_keep >= 2);
        let external_ref = h.entry(lane_keep).object().to_owned();
        for id in 101..(101 + 2050u32) {
            let slot = new_handle(&mut h, K_EXPR, id, true, tags::BVAR);
            assert!(slot >= 2);
        }
        // `end_declaration` sweeps unreferenced lane lasting handles while preserving `z0` and `lane_keep`.
        h.end_declaration();
        assert!(h.entries[z0].is_some(), "zygote slot must not be touched by lane sweep");
        assert!(h.entries[lane_keep].is_some(), "referenced lane handle must survive");
        assert_eq!(h.lasting_live, 1);
        assert_eq!(h.free_lasting_slots.len(), 2050);
        // Next lane allocation reuses a freed lane slot (>= 2) instead of growing `entries`.
        let entries_len = h.entries.len();
        let reused = new_handle(&mut h, K_EXPR, 9999, true, tags::BVAR);
        assert!(reused >= 2);
        assert_eq!(h.entries.len(), entries_len);
        drop(external_ref);
    }
}
