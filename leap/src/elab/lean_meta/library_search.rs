//! Two-level lazy-bucket index for `Lean.Meta.LibrarySearch.{libSearchFindDecls, getStarLemmas}`.
//!
//! Stock `LibrarySearch` eagerly scans every imported module's `ModuleData.constants` and runs
//! `addConstImportData` + `addImport` on all ~350k constants on the first `exact?` / `apply?` query.
//! In Leap, `K_MODULE_DATA` views hold lazy artifact constants; touching `mdata.constants` for all
//! modules forces `part_constant_names`, `part_constant_infos`, and `addImport` across the whole
//! import closure.
//!
//! Instead, Stage 1 does a single pure-Rust pass over `env.header.moduleData` (reading `ConstSection`
//! expression nodes in place for `K_MODULE_DATA` modules and safe `views::Expr` for `.olean` modules,
//! allocating zero `ConstantInfo` / `Expr` objects) and places surviving constants into compact 8-byte
//! buckets keyed by `(root_head, eq_ty_and_lhs_or_rhs)`. Stage 2 materializes ONLY the bucket(s)
//! matching the current query (typically ~200–1000 constants out of ~350k), sorted in exact
//! `(modIdx, moduleDataOrder)` order. Outside the public scope, a terminal wildcard with simple
//! domains needs only the eligibility checks. Other declarations run Lean's `addConstImportData`
//! and `addImport`. Lean's `extractKeys` and `getMatch` process the growing tree.
#![forbid(unsafe_code)]

use super::MetaHost;
use super::lend::Lend;
use crate::build::const_section::ConstSection;
use crate::core::Core;
use crate::env::{Env, Kind, Store};
use crate::expr::{E, Expr};
use crate::info::Red;
use crate::level::{LNode, Level, LevelStore};
use crate::name::{Name, Names, Part};
use lean_rt::calls;
use lean_rt::interp::{R, Rt, Trap};
use lean_rt::obj::{Any, Obj, Ref};
use lean_rt::typed::Erased;
use lean_rt::view::{Array, IoResult, List, Nat, Prod, StRef};
use lean_rt::views::{self as lean, ConstantInfoView, ExprView, LazyDiscrKeyView, NameView};
use rustc_hash::{FxHashMap, FxHashSet};
use std::cmp::Ordering;

type H<C> = MetaHost<C>;
type DeclModEntry = Prod<lean::Name, Any>;
type MatchBuckets = Array<Array<Array<Any>>>;

const ADD_IMPORT_NAME: &str =
    "_private.Lean.Meta.Tactic.LibrarySearch.0.Lean.Meta.LibrarySearch.addImport";

/// Compact 8-byte reference to a constant in `env.header.moduleData`.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
struct BucketEntry {
    mod_idx: u32,
    /// Bit 31: 1 = plain `.olean` `ModuleData` (bits 0..30 = index in `mdata.constants`);
    ///         0 = `K_MODULE_DATA` (bit 30 = `is_axiom`, bits 0..30 = `env_const_idx`).
    packed: u32,
}

impl BucketEntry {
    fn id(self) -> u64 {
        (u64::from(self.mod_idx) << 32) | u64::from(self.packed)
    }

    fn from_id(id: u64) -> Self {
        Self { mod_idx: (id >> 32) as u32, packed: id as u32 }
    }

    const OLEAN_BIT: u32 = 1 << 31;
    const AXIOM_BIT: u32 = 1 << 30;
    const IDX_MASK: u32 = (1 << 30) - 1;

    #[inline]
    fn env(mod_idx: u32, env_idx: usize, axiom: bool) -> Self {
        debug_assert!(env_idx <= Self::IDX_MASK as usize);
        let packed = (env_idx as u32) | if axiom { Self::AXIOM_BIT } else { 0 };
        Self { mod_idx, packed }
    }

    #[inline]
    fn olean(mod_idx: u32, pos: usize) -> Self {
        debug_assert!(pos <= Self::IDX_MASK as usize);
        Self { mod_idx, packed: Self::OLEAN_BIT | (pos as u32) }
    }

    #[inline]
    fn is_olean(self) -> bool {
        (self.packed & Self::OLEAN_BIT) != 0
    }

    #[inline]
    fn is_axiom(self) -> bool {
        (self.packed & Self::AXIOM_BIT) != 0
    }

    #[inline]
    fn idx(self) -> usize {
        (self.packed & Self::IDX_MASK) as usize
    }
}

/// Root-level bucket key for Stage 1 (excluding `Eq 3`, which uses 2-level buckets, and `Star`/`Fallback`).
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum RootKey {
    Const(Name, u32),
    Arrow,
    Other,
    Lit,
}

/// Type-argument key for 2-level `Eq α lhs rhs` bucketing.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum TyKey {
    Const(Name, u32),
    Star,
    Arrow,
    Other,
}

/// Non-star subterm key for `lhs` / `rhs` of `Eq α lhs rhs`.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum SubKey {
    Const(Name, u32),
    Lit,
    Arrow,
    Other,
    Proj,
}

/// Subterm classification result during Stage 1.
#[derive(Clone, Copy)]
enum SubClass {
    Exact(SubKey),
    Star,
    ConstAndLit(Name, u32),
    LitAndStar,
    ConstAndStar(Name, u32),
    Fallback,
}

/// Query-side subkey for `Eq` arguments (`α`, `lhs`, `rhs`).
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum QuerySubKey {
    Const(Name, u32),
    Lit,
    Arrow,
    Other,
    Proj,
    Fvar,
    Star,
    Unknown,
}

/// Cache key for materialized per-query `LazyDiscrTree`s.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum QueryKey {
    Const(Option<Name>, u32),
    Eq { ty: QuerySubKey, lhs: QuerySubKey, rhs: QuerySubKey },
    Arrow,
    Other,
    Lit,
    Proj,
    Fvar,
    Star,
}

/// Metadata recorded per module during Stage 1 so Stage 2 can sort selected entries in exact
/// `ModuleData.constants` order without ever materializing unselected constants.
enum ModOrderMeta {
    Olean,
    Public,
    Private {
        module: Name,
        ranks: Option<FxHashMap<Name, u32>>,
    },
}

/// Pre-interned well-known names checked during Stage 1.
struct WellKnown {
    sorry_ax: Option<Name>,
    eq: Option<Name>,
    iff: Option<Name>,
    nat_zero: Option<Name>,
    nat_succ: Option<Name>,
    nat_add: Option<Name>,
    add_add: Option<Name>,
    hadd_hadd: Option<Name>,
    of_nat: Option<Name>,
    native_ops: FxHashSet<Name>,
}

impl WellKnown {
    fn lookup(names: &Names) -> Self {
        let find = |path: &[&str]| -> Option<Name> {
            let mut cur = Name::ANON;
            for &s in path {
                cur = names.find_str(cur, s)?;
            }
            Some(cur)
        };
        let mut native_ops = FxHashSet::default();
        for op in ["reduceBool", "reduceNat"] {
            if let Some(n) = find(&["Lean", op]) {
                native_ops.insert(n);
            }
        }
        Self {
            sorry_ax: find(&["sorryAx"]),
            eq: find(&["Eq"]),
            iff: find(&["Iff"]),
            nat_zero: find(&["Nat", "zero"]),
            nat_succ: find(&["Nat", "succ"]),
            nat_add: find(&["Nat", "add"]),
            add_add: find(&["Add", "add"]),
            hadd_hadd: find(&["HAdd", "hAdd"]),
            of_nat: find(&["OfNat", "ofNat"]),
            native_ops,
        }
    }
}

/// An entry can become reachable through more than one query. Keep a single trie,
/// including its evaluated nodes, and only insert a declaration on its first visit.
#[derive(Default)]
struct Matches {
    tree: Option<Obj<ImportTree>>,
    queries: FxHashSet<QueryKey>,
    inserted: FxHashSet<BucketEntry>,
}

/// Import indexing is lazy. All batches use the environment and tree context of the
/// first search, with a separate child of its import name generator for each batch.
struct ImportContext {
    env: super::env::FrozenEnvironment,
    ctx: Obj<lean::CoreContext>,
    ngen: Obj<lean::NameGenerator>,
}

/// Each module search appends its dropped entries, including repeats. The
/// imported tree contributes its own entries once after the first local tree.
#[derive(Default)]
struct Stars {
    entries: Option<Obj<Array<DeclModEntry>>>,
}

impl Stars {
    fn append(&mut self, local: Obj<Array<DeclModEntry>>) {
        self.entries = Some(match self.entries.take() {
            None => local,
            Some(mut saved) => {
                for entry in local.borrow().iter() {
                    saved = saved.push(entry.to_owned());
                }
                saved
            }
        });
    }
}

/// The imported search index belongs to the retained environment header.
pub(super) struct LibrarySearchCache {
    header: Obj<lean::EnvironmentHeader>,
    module_data_len: usize,
    mod_meta: Vec<ModOrderMeta>,
    root_buckets: FxHashMap<RootKey, Vec<BucketEntry>>,
    root_star: Vec<BucketEntry>,
    terminal_stars: FxHashSet<BucketEntry>,
    root_fallback: Vec<BucketEntry>,
    eq_ty_lhs: FxHashMap<(TyKey, SubKey), Vec<BucketEntry>>,
    eq_star_rhs: FxHashMap<(TyKey, SubKey), Vec<BucketEntry>>,
    eq_star_star_ty: FxHashMap<TyKey, Vec<BucketEntry>>,
    eq_star_star_star: Vec<BucketEntry>,
    eq_fallback: Vec<BucketEntry>,
    matches: Matches,
    context: Option<ImportContext>,
    stars: Stars,
}

impl LibrarySearchCache {
    fn empty(header: Obj<lean::EnvironmentHeader>, module_data_len: usize) -> Self {
        Self {
            header,
            module_data_len,
            mod_meta: Vec::with_capacity(module_data_len),
            root_buckets: FxHashMap::default(),
            root_star: Vec::new(),
            terminal_stars: FxHashSet::default(),
            root_fallback: Vec::new(),
            eq_ty_lhs: FxHashMap::default(),
            eq_star_rhs: FxHashMap::default(),
            eq_star_star_ty: FxHashMap::default(),
            eq_star_star_star: Vec::new(),
            eq_fallback: Vec::new(),
            matches: Matches::default(),
            context: None,
            stars: Stars::default(),
        }
    }

    #[inline]
    fn push_root(&mut self, k: RootKey, e: BucketEntry) {
        self.root_buckets.entry(k).or_default().push(e);
    }

    #[inline]
    fn push_eq_ty_lhs(&mut self, ty: TyKey, lhs: SubKey, e: BucketEntry) {
        self.eq_ty_lhs.entry((ty, lhs)).or_default().push(e);
    }

    #[inline]
    fn push_eq_star_rhs(&mut self, ty: TyKey, rhs: SubKey, e: BucketEntry) {
        self.eq_star_rhs.entry((ty, rhs)).or_default().push(e);
    }

    /// An unresolved side can match any term of the indexed type. Only an
    /// unresolved type or a wildcard type can reach the dropped Eq * * * path.
    fn push_eq_unknown_sides(&mut self, ty: TyKey, e: BucketEntry) {
        match ty {
            TyKey::Star => self.eq_fallback.push(e),
            _ => self.eq_star_star_ty.entry(ty).or_default().push(e),
        }
    }

    #[inline]
    fn push_eq_star_star(&mut self, ty: TyKey, e: BucketEntry) {
        match ty {
            TyKey::Star => self.eq_star_star_star.push(e),
            other => self.eq_star_star_ty.entry(other).or_default().push(e),
        }
    }
}

// ---------------------------------------------------------------------------
// Name predicates (exact ports of Lean 4.35 CompletionName / LazyDiscrTree / Name)
// ---------------------------------------------------------------------------

#[inline]
fn match_internal_prefix(s: &str, pre: &str) -> bool {
    s.strip_prefix(pre)
        .is_some_and(|rest| rest.bytes().all(|b| b.is_ascii_digit() || b == b'_'))
}

fn is_internal_or_num_native(names: &Names, mut n: Name) -> bool {
    while !n.is_anon() {
        match names.part(n) {
            Part::Num(_) => return true,
            Part::Str(sym) => {
                if names.sym_str(sym).starts_with('_') {
                    return true;
                }
            }
        }
        n = names.prefix(n);
    }
    false
}

fn is_internal_detail_native(names: &Names, n: Name) -> bool {
    if n.is_anon() {
        return false;
    }
    match names.part(n) {
        Part::Num(_) => true,
        Part::Str(sym) => {
            let s = names.sym_str(sym);
            s.starts_with('_')
                || match_internal_prefix(s, "eq_")
                || match_internal_prefix(s, "match_")
                || match_internal_prefix(s, "proof_")
                || match_internal_prefix(s, "omega_")
                || is_internal_or_num_native(names, names.prefix(n))
        }
    }
}

fn is_internal_name_modulo_private_native(names: &Names, mut n: Name) -> bool {
    while !n.is_anon() {
        let p = names.prefix(n);
        if let Part::Str(sym) = names.part(n) {
            let s = names.sym_str(sym);
            if s.starts_with('_') && !(p.is_anon() && s == "_private") {
                return true;
            }
        }
        n = p;
    }
    false
}

fn is_metaprogramming_native(names: &Names, mut n: Name) -> bool {
    while !n.is_anon() {
        let p = names.prefix(n);
        if let Part::Str(sym) = names.part(n) {
            let s = names.sym_str(sym);
            if matches!(s, "Tactic" | "Linter" | "Simproc" | "Meta") {
                return true;
            }
            if p.is_anon() && s == "Lean" {
                return true;
            }
        }
        n = p;
    }
    false
}

fn is_blacklisted_native(
    names: &Names,
    wk: &WellKnown,
    n: Name,
    is_module_env: bool,
    mod_import_all: bool,
) -> bool {
    if wk.sorry_ax == Some(n) {
        return true;
    }
    if is_metaprogramming_native(names, n) || is_internal_name_modulo_private_native(names, n) {
        return true;
    }
    if !n.is_anon()
        && let Part::Str(sym) = names.part(n)
    {
        let s = names.sym_str(sym);
        if s == "inj" || s == "noConfusionType" {
            return true;
        }
    }
    if is_internal_detail_native(names, n) {
        let accessible_private = names.is_private(n) && is_module_env && mod_import_all;
        if !accessible_private {
            return true;
        }
    }
    false
}

fn is_internal_or_num_lean(mut n: Ref<'_, lean::Name>) -> bool {
    loop {
        match n.view() {
            NameView::Anonymous => return false,
            NameView::Num(_) => return true,
            NameView::Str(v) => {
                if v.str().as_str().starts_with('_') {
                    return true;
                }
                n = v.pre();
            }
        }
    }
}

fn is_private_lean(mut n: Ref<'_, lean::Name>) -> bool {
    loop {
        match n.view() {
            NameView::Anonymous => return false,
            NameView::Num(v) => n = v.pre(),
            NameView::Str(v) => {
                let p = v.pre();
                if matches!(p.view(), NameView::Anonymous) {
                    return v.str().as_str() == "_private";
                }
                n = p;
            }
        }
    }
}

fn is_internal_detail_lean(n: Ref<'_, lean::Name>) -> bool {
    match n.view() {
        NameView::Anonymous => false,
        NameView::Num(_) => true,
        NameView::Str(v) => {
            let s = v.str().as_str();
            s.starts_with('_')
                || match_internal_prefix(s, "eq_")
                || match_internal_prefix(s, "match_")
                || match_internal_prefix(s, "proof_")
                || match_internal_prefix(s, "omega_")
                || is_internal_or_num_lean(v.pre())
        }
    }
}

fn is_internal_name_modulo_private_lean(mut n: Ref<'_, lean::Name>) -> bool {
    loop {
        match n.view() {
            NameView::Anonymous => return false,
            NameView::Num(v) => n = v.pre(),
            NameView::Str(v) => {
                let s = v.str().as_str();
                let p = v.pre();
                if s.starts_with('_') && !(matches!(p.view(), NameView::Anonymous) && s == "_private") {
                    return true;
                }
                n = p;
            }
        }
    }
}

fn is_metaprogramming_lean(mut n: Ref<'_, lean::Name>) -> bool {
    loop {
        match n.view() {
            NameView::Anonymous => return false,
            NameView::Num(v) => n = v.pre(),
            NameView::Str(v) => {
                let s = v.str().as_str();
                let p = v.pre();
                if matches!(s, "Tactic" | "Linter" | "Simproc" | "Meta") {
                    return true;
                }
                if matches!(p.view(), NameView::Anonymous) && s == "Lean" {
                    return true;
                }
                n = p;
            }
        }
    }
}

fn is_blacklisted_lean(n: Ref<'_, lean::Name>, is_module_env: bool, mod_import_all: bool) -> bool {
    if let NameView::Str(v) = n.view() {
        let s = v.str().as_str();
        if (s == "sorryAx" && matches!(v.pre().view(), NameView::Anonymous))
            || s == "inj"
            || s == "noConfusionType"
        {
            return true;
        }
    }
    if is_metaprogramming_lean(n) || is_internal_name_modulo_private_lean(n) {
        return true;
    }
    if is_internal_detail_lean(n) {
        let accessible_private = is_private_lean(n) && is_module_env && mod_import_all;
        if !accessible_private {
            return true;
        }
    }
    false
}

/// Look up a Lean `Name` in `Names` without mutating `Names`.
fn find_lean_name(names: &Names, n: Ref<'_, lean::Name>) -> Option<Name> {
    match n.view() {
        NameView::Anonymous => Some(Name::ANON),
        NameView::Str(v) => {
            let pre = find_lean_name(names, v.pre())?;
            names.find_str(pre, v.str().as_str())
        }
        NameView::Num(v) => {
            let pre = find_lean_name(names, v.pre())?;
            let k = v.i().to_machine::<u64>()?;
            names.find(pre, Part::Num(k))
        }
    }
}

// ---------------------------------------------------------------------------
// Exact `Name.quickCmp` & `PersistentHashMap` ordering in pure Rust
// ---------------------------------------------------------------------------

fn quick_cmp_aux_native(names: &Names, x: Name, y: Name) -> Ordering {
    if x == y {
        return Ordering::Equal;
    }
    if x.is_anon() {
        return Ordering::Less;
    }
    if y.is_anon() {
        return Ordering::Greater;
    }
    let o = match (names.part(x), names.part(y)) {
        (Part::Num(a), Part::Num(b)) => a.cmp(&b),
        (Part::Num(_), Part::Str(_)) => Ordering::Less,
        (Part::Str(_), Part::Num(_)) => Ordering::Greater,
        (Part::Str(a), Part::Str(b)) => names.sym_str(a).cmp(names.sym_str(b)),
    };
    o.then_with(|| quick_cmp_aux_native(names, names.prefix(x), names.prefix(y)))
}

#[inline]
fn name_quick_cmp_native(names: &Names, x: Name, y: Name) -> Ordering {
    if x == y {
        return Ordering::Equal;
    }
    names
        .lean_hash(x)
        .cmp(&names.lean_hash(y))
        .then_with(|| quick_cmp_aux_native(names, x, y))
}

enum PhmEntry {
    Null,
    Single(Name, u64),
    Ref(Box<PhmNode>),
}

enum PhmNode {
    Entries(Box<[PhmEntry; 32]>),
    Collision(Vec<(Name, u64)>),
}

impl PhmNode {
    fn empty_entries() -> Self {
        Self::Entries(Box::new(std::array::from_fn(|_| PhmEntry::Null)))
    }

    fn insert(&mut self, shifted_hash: usize, depth: usize, k: Name, full_hash: u64) {
        match self {
            PhmNode::Collision(items) => {
                if let Some(slot) = items.iter_mut().find(|(k0, _)| *k0 == k) {
                    *slot = (k, full_hash);
                    return;
                }
                items.push((k, full_hash));
                if depth >= 7 || items.len() < 4 {
                    return;
                }
                let old = std::mem::take(items);
                let mut entries = Self::empty_entries();
                let shift = 5 * (depth - 1);
                for (ek, eh) in old {
                    entries.insert((eh as usize) >> shift, depth, ek, eh);
                }
                *self = entries;
            }
            PhmNode::Entries(slots) => {
                let j = shifted_hash & 31;
                match &mut slots[j] {
                    PhmEntry::Null => slots[j] = PhmEntry::Single(k, full_hash),
                    PhmEntry::Ref(node) => node.insert(shifted_hash >> 5, depth + 1, k, full_hash),
                    PhmEntry::Single(k0, h0) => {
                        if *k0 == k {
                            *h0 = full_hash;
                        } else {
                            let prev = (*k0, *h0);
                            slots[j] = PhmEntry::Ref(Box::new(PhmNode::Collision(vec![prev, (k, full_hash)])));
                        }
                    }
                }
            }
        }
    }

    fn assign_ranks(&self, out: &mut FxHashMap<Name, u32>, next: &mut u32) {
        match self {
            PhmNode::Collision(items) => {
                for &(k, _) in items {
                    out.insert(k, *next);
                    *next += 1;
                }
            }
            PhmNode::Entries(slots) => {
                for slot in slots.iter() {
                    match slot {
                        PhmEntry::Null => {}
                        PhmEntry::Single(k, _) => {
                            out.insert(*k, *next);
                            *next += 1;
                        }
                        PhmEntry::Ref(node) => node.assign_ranks(out, next),
                    }
                }
            }
        }
    }
}

fn compute_phm_ranks(names: &Names, mod_consts: &[Name]) -> FxHashMap<Name, u32> {
    let mut root = PhmNode::empty_entries();
    for &n in mod_consts {
        let h = names.lean_hash(n);
        root.insert(h as usize, 1, n, h);
    }
    let mut ranks = FxHashMap::with_capacity_and_hasher(mod_consts.len(), Default::default());
    let mut next = 0u32;
    root.assign_ranks(&mut ranks, &mut next);
    ranks
}

// ---------------------------------------------------------------------------
// Stage 1: sound static classifier over `ConstSection`, `Store`, and `.olean` `Expr`
// ---------------------------------------------------------------------------

#[derive(Clone, Copy)]
struct ConstStaticInfo {
    rigid: bool,
    is_ctor: bool,
    non_class_proj_nparams: Option<u32>,
}

#[derive(Default)]
struct Stage1Caches {
    consts: FxHashMap<Name, ConstStaticInfo>,
    not_prop: FxHashMap<Name, bool>,
}

fn compute_const_static_info(
    st: &Store,
    env: &Env,
    info: &crate::info::Info,
    wk: &WellKnown,
    c: Name,
) -> ConstStaticInfo {
    let non_class_proj_nparams = info
        .projections
        .get(&c)
        .and_then(|p| (!p.from_class).then_some(p.nparams));
    if wk.native_ops.contains(&c)
        || info.matchers.contains_key(&c)
        || info.aux_recursors.contains(&c)
    {
        return ConstStaticInfo { rigid: false, is_ctor: false, non_class_proj_nparams };
    }
    let Some(idx) = env.index_of(c) else {
        return ConstStaticInfo { rigid: false, is_ctor: false, non_class_proj_nparams };
    };
    let tag = env.kind_tag(st, idx);
    let rigid = match tag {
        0 | 2 | 3 | 5 | 6 => true,
        1 => !matches!(info.red.get(&c), Some(Red::Reducible)),
        _ => false,
    };
    ConstStaticInfo { rigid, is_ctor: tag == 6, non_class_proj_nparams }
}

fn compute_const_not_prop(st: &Store, env: &Env, c: Name) -> bool {
    let Some(idx) = env.index_of(c) else {
        return false;
    };
    match env.unmaterialized_source(idx) {
        Some((m, row)) => {
            let sec = env.mapped_module(m).section();
            let (mut cur, _) = sec.const_type_and_flags(row as usize);
            while let E::Pi(_, _, _, body) = sec.expr_view(cur) {
                cur = body.0;
            }
            matches!(sec.expr_view(cur), E::Sort(l) if !sec.level_maybe_zero(l.0))
        }
        None => {
            let mut cur = env.at(st, idx).ty;
            while let E::Pi(_, _, _, body) = st.ex.get(cur) {
                cur = body;
            }
            matches!(st.ex.get(cur), E::Sort(l) if !level_maybe_zero_store(st, l))
        }
    }
}

#[inline]
fn level_maybe_zero_store(st: &Store, l: Level) -> bool {
    if l == LevelStore::ZERO {
        return true;
    }
    matches!(st.lv.get(l), LNode::Max(_, _) | LNode::IMax(_, _))
}

#[derive(Clone, Copy)]
enum HeadKind {
    BVar(u32),
    Const(Option<Name>),
    Lit,
    Sort,
    Pi,
    Other,
    Fallback,
}

#[derive(Clone, Copy)]
enum PiBody {
    NonDep,
    DepNoLam,
    DepMaybeBeta,
}

trait StaticExpr {
    type Id: Copy;
    fn wk(&self) -> &WellKnown;
    fn sources(&self) -> (&Store, &Env, &crate::info::Info);
    fn const_static_info(&mut self, c: Name) -> ConstStaticInfo;
    #[inline]
    fn is_rigid_const(&mut self, c: Name) -> bool { self.const_static_info(c).rigid }
    #[inline]
    fn is_rigid_non_ctor_const(&mut self, c: Name) -> bool {
        let i = self.const_static_info(c);
        i.rigid && !i.is_ctor
    }
    #[inline]
    fn non_class_proj_nparams(&mut self, c: Name) -> Option<u32> {
        self.const_static_info(c).non_class_proj_nparams
    }
    fn const_definitely_not_prop(&mut self, c: Name) -> bool;
    fn peel_pi(&mut self, id: Self::Id) -> Option<(Self::Id, Self::Id)>;
    fn peel_app(&mut self, id: Self::Id) -> Option<(Self::Id, Self::Id)>;
    fn head_kind(&mut self, id: Self::Id) -> HeadKind;
    fn classify_pi_body(&mut self, id: Self::Id) -> PiBody;
    fn is_definitely_non_zero_sort(&mut self, id: Self::Id) -> bool;
}

// --- Backend 1: ConstSection (in-place on mmap bytes, zero Store allocation) ---

struct SectionExpr<'a, 'b> {
    sec: ConstSection<'a>,
    st: &'a Store,
    env: &'a Env,
    info: &'a crate::info::Info,
    wk: &'a WellKnown,
    caches: &'b mut Stage1Caches,
    name_cache: &'b mut FxHashMap<u32, Option<Name>>,
}

impl StaticExpr for SectionExpr<'_, '_> {
    type Id = u32;

    #[inline]
    fn wk(&self) -> &WellKnown {
        self.wk
    }

    fn sources(&self) -> (&Store, &Env, &crate::info::Info) {
        (self.st, self.env, self.info)
    }

    #[inline]
    fn const_static_info(&mut self, c: Name) -> ConstStaticInfo {
        if let Some(&v) = self.caches.consts.get(&c) {
            return v;
        }
        let v = compute_const_static_info(self.st, self.env, self.info, self.wk, c);
        self.caches.consts.insert(c, v);
        v
    }

    #[inline]
    fn const_definitely_not_prop(&mut self, c: Name) -> bool {
        if let Some(&v) = self.caches.not_prop.get(&c) {
            return v;
        }
        let v = compute_const_not_prop(self.st, self.env, c);
        self.caches.not_prop.insert(c, v);
        v
    }

    #[inline]
    fn peel_pi(&mut self, id: u32) -> Option<(u32, u32)> {
        if let E::Pi(_, _, d, b) = self.sec.expr_view(id) {
            Some((d.0, b.0))
        } else {
            None
        }
    }

    #[inline]
    fn peel_app(&mut self, id: u32) -> Option<(u32, u32)> {
        if let E::App(f, a) = self.sec.expr_view(id) {
            Some((f.0, a.0))
        } else {
            None
        }
    }

    #[inline]
    fn head_kind(&mut self, id: u32) -> HeadKind {
        match self.sec.expr_view(id) {
            E::BVar(i) => HeadKind::BVar(i),
            E::Const(n, _) => {
                let resolved = *self
                    .name_cache
                    .entry(n.0)
                    .or_insert_with(|| self.sec.find_name(n.0, &self.st.names));
                HeadKind::Const(resolved)
            }
            E::Nat(_) | E::BigNat(_) | E::Str(_) => HeadKind::Lit,
            E::Sort(_) => HeadKind::Sort,
            E::Pi(_, _, _, _) => HeadKind::Pi,
            E::MData(_, _) | E::Let(_, _, _, _, _) | E::Lam(_, _, _, _) | E::Proj(_, _, _) => {
                HeadKind::Fallback
            }
            E::App(_, _) | E::FVar(_) | E::MVar(_) => HeadKind::Other,
        }
    }

    fn classify_pi_body(&mut self, id: u32) -> PiBody {
        let mut stack = [(id, 0u32); 64];
        let mut sp = 1usize;
        let mut steps = 0usize;
        let mut has_bvar0 = false;
        let mut has_lam = false;
        while sp > 0 {
            steps += 1;
            if steps > 256 {
                return PiBody::DepMaybeBeta;
            }
            sp -= 1;
            let (cur, depth) = stack[sp];
            match self.sec.expr_view(cur) {
                E::BVar(i) => {
                    if i == depth {
                        has_bvar0 = true;
                        if has_lam {
                            return PiBody::DepMaybeBeta;
                        }
                    }
                }
                E::App(f, a) => {
                    if sp + 2 > stack.len() {
                        return PiBody::DepMaybeBeta;
                    }
                    stack[sp] = (a.0, depth);
                    stack[sp + 1] = (f.0, depth);
                    sp += 2;
                }
                E::Pi(_, _, d, b) => {
                    if sp + 2 > stack.len() {
                        return PiBody::DepMaybeBeta;
                    }
                    stack[sp] = (b.0, depth + 1);
                    stack[sp + 1] = (d.0, depth);
                    sp += 2;
                }
                E::Lam(_, _, d, b) => {
                    has_lam = true;
                    if has_bvar0 {
                        return PiBody::DepMaybeBeta;
                    }
                    if sp + 2 > stack.len() {
                        return PiBody::DepMaybeBeta;
                    }
                    stack[sp] = (b.0, depth + 1);
                    stack[sp + 1] = (d.0, depth);
                    sp += 2;
                }
                E::Let(_, t, v, b, _) => {
                    if sp + 3 > stack.len() {
                        return PiBody::DepMaybeBeta;
                    }
                    stack[sp] = (b.0, depth + 1);
                    stack[sp + 1] = (v.0, depth);
                    stack[sp + 2] = (t.0, depth);
                    sp += 3;
                }
                E::Proj(_, _, y) | E::MData(_, y) => {
                    if sp + 1 > stack.len() {
                        return PiBody::DepMaybeBeta;
                    }
                    stack[sp] = (y.0, depth);
                    sp += 1;
                }
                _ => {}
            }
        }
        if !has_bvar0 {
            PiBody::NonDep
        } else if !has_lam {
            PiBody::DepNoLam
        } else {
            PiBody::DepMaybeBeta
        }
    }

    #[inline]
    fn is_definitely_non_zero_sort(&mut self, id: u32) -> bool {
        matches!(self.sec.expr_view(id), E::Sort(l) if !self.sec.level_maybe_zero(l.0))
    }
}

// --- Backend 2: decoded Store `Expr` ---

struct StoreExpr<'a, 'b> {
    st: &'a Store,
    env: &'a Env,
    info: &'a crate::info::Info,
    wk: &'a WellKnown,
    caches: &'b mut Stage1Caches,
}

impl StaticExpr for StoreExpr<'_, '_> {
    type Id = Expr;

    #[inline]
    fn wk(&self) -> &WellKnown {
        self.wk
    }

    fn sources(&self) -> (&Store, &Env, &crate::info::Info) {
        (self.st, self.env, self.info)
    }

    #[inline]
    fn const_static_info(&mut self, c: Name) -> ConstStaticInfo {
        if let Some(&v) = self.caches.consts.get(&c) {
            return v;
        }
        let v = compute_const_static_info(self.st, self.env, self.info, self.wk, c);
        self.caches.consts.insert(c, v);
        v
    }

    #[inline]
    fn const_definitely_not_prop(&mut self, c: Name) -> bool {
        if let Some(&v) = self.caches.not_prop.get(&c) {
            return v;
        }
        let v = compute_const_not_prop(self.st, self.env, c);
        self.caches.not_prop.insert(c, v);
        v
    }

    #[inline]
    fn peel_pi(&mut self, id: Expr) -> Option<(Expr, Expr)> {
        if let E::Pi(_, _, d, b) = self.st.ex.get(id) {
            Some((d, b))
        } else {
            None
        }
    }

    #[inline]
    fn peel_app(&mut self, id: Expr) -> Option<(Expr, Expr)> {
        if let E::App(f, a) = self.st.ex.get(id) {
            Some((f, a))
        } else {
            None
        }
    }

    #[inline]
    fn head_kind(&mut self, id: Expr) -> HeadKind {
        match self.st.ex.get(id) {
            E::BVar(i) => HeadKind::BVar(i),
            E::Const(n, _) => HeadKind::Const(Some(n)),
            E::Nat(_) | E::BigNat(_) | E::Str(_) => HeadKind::Lit,
            E::Sort(_) => HeadKind::Sort,
            E::Pi(_, _, _, _) => HeadKind::Pi,
            E::MData(_, _) | E::Let(_, _, _, _, _) | E::Lam(_, _, _, _) | E::Proj(_, _, _) => {
                HeadKind::Fallback
            }
            E::App(_, _) | E::FVar(_) | E::MVar(_) => HeadKind::Other,
        }
    }

    #[inline]
    fn classify_pi_body(&mut self, id: Expr) -> PiBody {
        if self.st.ex.lbr(id) == 0 {
            PiBody::NonDep
        } else {
            PiBody::DepMaybeBeta
        }
    }

    #[inline]
    fn is_definitely_non_zero_sort(&mut self, id: Expr) -> bool {
        matches!(self.st.ex.get(id), E::Sort(l) if !level_maybe_zero_store(self.st, l))
    }
}

// --- Backend 3: plain `.olean` `Ref<'a, lean::Expr>` ---

struct OleanExpr<'a, 'b, C: Core> {
    rt: &'b mut Rt<H<C>>,
    wk: &'b WellKnown,
    caches: &'b mut Stage1Caches,
    name_cache: &'b mut FxHashMap<usize, Option<Name>>,
    _marker: std::marker::PhantomData<&'a ()>,
}

impl<'a, C: Core> StaticExpr for OleanExpr<'a, '_, C> {
    type Id = Ref<'a, lean::Expr>;

    #[inline]
    fn wk(&self) -> &WellKnown {
        self.wk
    }

    fn sources(&self) -> (&Store, &Env, &crate::info::Info) {
        let m = &self.rt.host.elab_ref().m;
        (m.st_ref(), m.env(), m.info())
    }

    #[inline]
    fn const_static_info(&mut self, c: Name) -> ConstStaticInfo {
        if let Some(&v) = self.caches.consts.get(&c) {
            return v;
        }
        let meta = &self.rt.host.elab_ref().m;
        let v = compute_const_static_info(meta.st_ref(), meta.env(), meta.info(), self.wk, c);
        self.caches.consts.insert(c, v);
        v
    }

    #[inline]
    fn const_definitely_not_prop(&mut self, c: Name) -> bool {
        if let Some(&v) = self.caches.not_prop.get(&c) {
            return v;
        }
        let meta = &self.rt.host.elab_ref().m;
        let v = compute_const_not_prop(meta.st_ref(), meta.env(), c);
        self.caches.not_prop.insert(c, v);
        v
    }

    #[inline]
    fn peel_pi(&mut self, id: Ref<'a, lean::Expr>) -> Option<(Ref<'a, lean::Expr>, Ref<'a, lean::Expr>)> {
        match id.view(self.rt).ok()? {
            ExprView::ForallE(v) => Some((v.binder_type(self.rt).ok()?, v.body(self.rt).ok()?)),
            _ => None,
        }
    }

    #[inline]
    fn peel_app(&mut self, id: Ref<'a, lean::Expr>) -> Option<(Ref<'a, lean::Expr>, Ref<'a, lean::Expr>)> {
        match id.view(self.rt).ok()? {
            ExprView::App(v) => Some((v.fn_(self.rt).ok()?, v.arg(self.rt).ok()?)),
            _ => None,
        }
    }

    #[inline]
    fn head_kind(&mut self, id: Ref<'a, lean::Expr>) -> HeadKind {
        let Ok(v) = id.view(self.rt) else {
            return HeadKind::Fallback;
        };
        match v {
            ExprView::Bvar(b) => match b.de_bruijn_index(self.rt).ok().and_then(|n| n.to_machine::<u32>()) {
                Some(i) => HeadKind::BVar(i),
                None => HeadKind::Fallback,
            },
            ExprView::Const(c) => {
                let Ok(name) = c.decl_name(self.rt) else {
                    return HeadKind::Fallback;
                };
                let addr = name.addr();
                let resolved = *self.name_cache.entry(addr).or_insert_with(|| {
                    find_lean_name(&self.rt.host.elab_ref().m.st_ref().names, name)
                });
                HeadKind::Const(resolved)
            }
            ExprView::Lit(_) => HeadKind::Lit,
            ExprView::Sort(_) => HeadKind::Sort,
            ExprView::ForallE(_) => HeadKind::Pi,
            ExprView::Mdata(_) | ExprView::LetE(_) | ExprView::Lam(_) | ExprView::Proj(_) => {
                HeadKind::Fallback
            }
            ExprView::App(_) | ExprView::Fvar(_) | ExprView::Mvar(_) => HeadKind::Other,
        }
    }

    fn classify_pi_body(&mut self, id: Ref<'a, lean::Expr>) -> PiBody {
        let mut stack = [(id, 0u32); 64];
        let mut sp = 1usize;
        let mut steps = 0usize;
        let mut has_bvar0 = false;
        let mut has_lam = false;
        while sp > 0 {
            steps += 1;
            if steps > 256 {
                return PiBody::DepMaybeBeta;
            }
            sp -= 1;
            let (cur, depth) = stack[sp];
            let Ok(v) = cur.view(self.rt) else {
                return PiBody::DepMaybeBeta;
            };
            match v {
                ExprView::Bvar(b) => {
                    if b.de_bruijn_index(self.rt).ok().and_then(|n| n.to_machine::<u32>()) == Some(depth) {
                        has_bvar0 = true;
                        if has_lam {
                            return PiBody::DepMaybeBeta;
                        }
                    }
                }
                ExprView::App(a) => {
                    if sp + 2 > stack.len() { return PiBody::DepMaybeBeta; }
                    let (Ok(f), Ok(arg)) = (a.fn_(self.rt), a.arg(self.rt)) else { return PiBody::DepMaybeBeta };
                    stack[sp] = (arg, depth);
                    stack[sp + 1] = (f, depth);
                    sp += 2;
                }
                ExprView::ForallE(p) => {
                    if sp + 2 > stack.len() { return PiBody::DepMaybeBeta; }
                    let (Ok(d), Ok(b)) = (p.binder_type(self.rt), p.body(self.rt)) else { return PiBody::DepMaybeBeta };
                    stack[sp] = (b, depth + 1);
                    stack[sp + 1] = (d, depth);
                    sp += 2;
                }
                ExprView::Lam(p) => {
                    has_lam = true;
                    if has_bvar0 { return PiBody::DepMaybeBeta; }
                    if sp + 2 > stack.len() { return PiBody::DepMaybeBeta; }
                    let (Ok(d), Ok(b)) = (p.binder_type(self.rt), p.body(self.rt)) else { return PiBody::DepMaybeBeta };
                    stack[sp] = (b, depth + 1);
                    stack[sp + 1] = (d, depth);
                    sp += 2;
                }
                ExprView::LetE(l) => {
                    if sp + 3 > stack.len() { return PiBody::DepMaybeBeta; }
                    let (Ok(t), Ok(val), Ok(b)) = (l.type_(self.rt), l.value(self.rt), l.body(self.rt)) else { return PiBody::DepMaybeBeta };
                    stack[sp] = (b, depth + 1);
                    stack[sp + 1] = (val, depth);
                    stack[sp + 2] = (t, depth);
                    sp += 3;
                }
                ExprView::Proj(p) => {
                    if sp + 1 > stack.len() { return PiBody::DepMaybeBeta; }
                    let Ok(y) = p.struct_(self.rt) else { return PiBody::DepMaybeBeta };
                    stack[sp] = (y, depth);
                    sp += 1;
                }
                ExprView::Mdata(m) => {
                    if sp + 1 > stack.len() { return PiBody::DepMaybeBeta; }
                    let Ok(y) = m.expr(self.rt) else { return PiBody::DepMaybeBeta };
                    stack[sp] = (y, depth);
                    sp += 1;
                }
                _ => {}
            }
        }
        if !has_bvar0 {
            PiBody::NonDep
        } else if !has_lam {
            PiBody::DepNoLam
        } else {
            PiBody::DepMaybeBeta
        }
    }
    #[inline]
    fn is_definitely_non_zero_sort(&mut self, id: Ref<'a, lean::Expr>) -> bool {
        let Ok(ExprView::Sort(s)) = id.view(self.rt) else {
            return false;
        };
        let Ok(u) = s.u(self.rt) else {
            return false;
        };
        matches!(u.view(self.rt), Ok(lean::LevelView::Succ(_) | lean::LevelView::Param(_)))
    }
}

#[inline]
fn unwind_app<B: StaticExpr>(b: &mut B, mut id: B::Id, rev_args: &mut Vec<B::Id>) -> B::Id {
    rev_args.clear();
    while let Some((f, a)) = b.peel_app(id) {
        rev_args.push(a);
        id = f;
    }
    id
}

fn eq_type_definitely_not_prop<B: StaticExpr>(
    b: &mut B,
    ty_id: B::Id,
    pi_doms: &[B::Id],
    scratch: &mut Vec<B::Id>,
) -> bool {
    let head = unwind_app(b, ty_id, scratch);
    match b.head_kind(head) {
        HeadKind::Sort => true,
        HeadKind::BVar(idx) => {
            let Some(pos) = pi_doms.len().checked_sub(1 + idx as usize) else {
                return false;
            };
            let nargs = scratch.len();
            let mut dom = pi_doms[pos];
            let mut n_pi = 0usize;
            while let Some((_, body)) = b.peel_pi(dom) {
                dom = body;
                n_pi += 1;
            }
            nargs <= n_pi && b.is_definitely_non_zero_sort(dom)
        }
        HeadKind::Const(Some(c)) => b.is_rigid_const(c) && b.const_definitely_not_prop(c),
        HeadKind::Pi => {
            let mut cur = ty_id;
            let mut extra = 0usize;
            while let Some((_, body)) = b.peel_pi(cur) {
                cur = body;
                extra += 1;
            }
            let inner_head = unwind_app(b, cur, scratch);
            match b.head_kind(inner_head) {
                HeadKind::Sort => true,
                HeadKind::Const(Some(c)) => b.is_rigid_const(c) && b.const_definitely_not_prop(c),
                HeadKind::BVar(idx) => {
                    let Some(orig_idx) = (idx as usize).checked_sub(extra) else {
                        return false;
                    };
                    let Some(pos) = pi_doms.len().checked_sub(1 + orig_idx) else {
                        return false;
                    };
                    scratch.is_empty() && b.is_definitely_non_zero_sort(pi_doms[pos])
                }
                _ => false,
            }
        }
        _ => false,
    }
}

fn classify_eq_ty<B: StaticExpr>(b: &mut B, id: B::Id, scratch: &mut Vec<B::Id>) -> Option<TyKey> {
    let head = unwind_app(b, id, scratch);
    let nargs = scratch.len() as u32;
    match b.head_kind(head) {
        HeadKind::BVar(_) => Some(TyKey::Star),
        HeadKind::Sort => Some(TyKey::Other),
        HeadKind::Pi if nargs == 0 => {
            let (_, body) = b.peel_pi(head)?;
            match b.classify_pi_body(body) {
                PiBody::NonDep => Some(TyKey::Arrow),
                PiBody::DepNoLam => Some(TyKey::Other),
                PiBody::DepMaybeBeta => None,
            }
        }
        HeadKind::Const(Some(c)) => {
            if !b.is_rigid_const(c) {
                return None;
            }
            let wk = b.wk();
            if (wk.nat_zero == Some(c) && nargs == 0)
                || (wk.nat_succ == Some(c) && nargs == 1)
                || (wk.of_nat == Some(c) && nargs == 3)
                || (wk.nat_add == Some(c) && nargs == 2)
                || (wk.add_add == Some(c) && nargs == 4)
                || (wk.hadd_hadd == Some(c) && nargs == 6)
            {
                return None;
            }
            Some(TyKey::Const(c, nargs))
        }
        _ => None,
    }
}

fn definitely_not_numeral<B: StaticExpr>(b: &mut B, id: B::Id, scratch: &mut Vec<B::Id>) -> bool {
    let head = unwind_app(b, id, scratch);
    let nargs = scratch.len();
    match b.head_kind(head) {
        HeadKind::BVar(_) | HeadKind::Sort | HeadKind::Pi => true,
        HeadKind::Const(Some(c)) => {
            let wk = b.wk();
            !(wk.nat_zero == Some(c) && nargs == 0)
                && !(wk.nat_succ == Some(c) && nargs == 1)
                && !(wk.of_nat == Some(c) && nargs == 3)
        }
        _ => false,
    }
}

fn classify_subterm<B: StaticExpr>(b: &mut B, id: B::Id, scratch: &mut Vec<B::Id>) -> SubClass {
    let head = unwind_app(b, id, scratch);
    let nargs = scratch.len() as u32;
    let last_arg = scratch.first().copied();
    match b.head_kind(head) {
        HeadKind::BVar(_) => SubClass::Star,
        HeadKind::Lit => SubClass::Exact(SubKey::Lit),
        HeadKind::Sort => SubClass::Exact(SubKey::Other),
        HeadKind::Pi if nargs == 0 => {
            if let Some((_, body)) = b.peel_pi(head) {
                match b.classify_pi_body(body) {
                    PiBody::NonDep => SubClass::Exact(SubKey::Arrow),
                    PiBody::DepNoLam => SubClass::Exact(SubKey::Other),
                    PiBody::DepMaybeBeta => SubClass::Fallback,
                }
            } else {
                SubClass::Fallback
            }
        }
        HeadKind::Const(Some(c)) => {
            let (is_zero, is_succ, is_of_nat, is_add, is_nat_add) = {
                let wk = b.wk();
                (
                    wk.nat_zero == Some(c) && nargs == 0,
                    wk.nat_succ == Some(c) && nargs == 1,
                    wk.of_nat == Some(c) && nargs == 3,
                    (wk.add_add == Some(c) && nargs == 4) || (wk.hadd_hadd == Some(c) && nargs == 6),
                    wk.nat_add == Some(c) && nargs == 2,
                )
            };
            if is_zero {
                return SubClass::Exact(SubKey::Lit);
            }
            if is_succ {
                return SubClass::LitAndStar;
            }
            if is_of_nat {
                return if b.is_rigid_const(c) {
                    SubClass::ConstAndLit(c, 3)
                } else {
                    SubClass::Fallback
                };
            }
            if is_add {
                if !b.is_rigid_const(c) {
                    return SubClass::Fallback;
                }
                if let Some(arg) = last_arg
                    && definitely_not_numeral(b, arg, scratch)
                {
                    return SubClass::Exact(SubKey::Const(c, nargs));
                }
                return SubClass::ConstAndStar(c, nargs);
            }
            if is_nat_add {
                if let Some(arg) = last_arg
                    && definitely_not_numeral(b, arg, scratch)
                {
                    return SubClass::Exact(SubKey::Const(c, 2));
                }
                return SubClass::ConstAndStar(c, 2);
            }
            if !b.is_rigid_const(c) {
                // Non-class `@[reducible]` structure projection (e.g. `Array.toList`, `Fin.val`, `Prod.fst`, `Subtype.val`):
                // unfolds to `.proj S i s` and does NOT reduce further when `s` is `BVar` or rigid non-ctor `Const`.
                if let Some(nparams) = b.non_class_proj_nparams(c)
                    && nargs > nparams
                {
                    let struct_arg = scratch[(nargs - 1 - nparams) as usize];
                    let s_head = unwind_app(b, struct_arg, scratch);
                    let stuck = match b.head_kind(s_head) {
                        HeadKind::BVar(_) => true,
                        HeadKind::Const(Some(sc)) => b.is_rigid_non_ctor_const(sc),
                        _ => false,
                    };
                    if stuck {
                        return SubClass::Exact(SubKey::Proj);
                    }
                }
                return SubClass::Fallback;
            }
            SubClass::Exact(SubKey::Const(c, nargs))
        }
        _ => SubClass::Fallback,
    }
}

fn classify_eq<B: StaticExpr>(
    b: &mut B,
    cache: &mut LibrarySearchCache,
    entry: BucketEntry,
    ty_id: B::Id,
    lhs_id: B::Id,
    rhs_id: B::Id,
    pi_doms: &[B::Id],
    scratch: &mut Vec<B::Id>,
) {
    let Some(ty_key) = classify_eq_ty(b, ty_id, scratch) else {
        cache.eq_fallback.push(entry);
        return;
    };
    if !eq_type_definitely_not_prop(b, ty_id, pi_doms, scratch) {
        cache.push_eq_unknown_sides(ty_key, entry);
        return;
    }

    let push_rhs_as_star_lhs = |b: &mut B, cache: &mut LibrarySearchCache, scratch: &mut Vec<B::Id>| {
        match classify_subterm(b, rhs_id, scratch) {
            SubClass::Fallback => cache.push_eq_unknown_sides(ty_key, entry),
            SubClass::Exact(rk) => cache.push_eq_star_rhs(ty_key, rk, entry),
            SubClass::ConstAndLit(c, n) => {
                cache.push_eq_star_rhs(ty_key, SubKey::Const(c, n), entry);
                cache.push_eq_star_rhs(ty_key, SubKey::Lit, entry);
            }
            SubClass::LitAndStar => {
                cache.push_eq_star_rhs(ty_key, SubKey::Lit, entry);
                cache.push_eq_star_star(ty_key, entry);
            }
            SubClass::ConstAndStar(c, n) => {
                cache.push_eq_star_rhs(ty_key, SubKey::Const(c, n), entry);
                cache.push_eq_star_star(ty_key, entry);
            }
            SubClass::Star => cache.push_eq_star_star(ty_key, entry),
        }
    };

    match classify_subterm(b, lhs_id, scratch) {
        SubClass::Fallback => cache.push_eq_unknown_sides(ty_key, entry),
        SubClass::Exact(lk) => cache.push_eq_ty_lhs(ty_key, lk, entry),
        SubClass::ConstAndLit(c, n) => {
            cache.push_eq_ty_lhs(ty_key, SubKey::Const(c, n), entry);
            cache.push_eq_ty_lhs(ty_key, SubKey::Lit, entry);
        }
        SubClass::LitAndStar => {
            cache.push_eq_ty_lhs(ty_key, SubKey::Lit, entry);
            push_rhs_as_star_lhs(b, cache, scratch);
        }
        SubClass::ConstAndStar(c, n) => {
            cache.push_eq_ty_lhs(ty_key, SubKey::Const(c, n), entry);
            push_rhs_as_star_lhs(b, cache, scratch);
        }
        SubClass::Star => push_rhs_as_star_lhs(b, cache, scratch),
    }
}

/// A definition whose result head is independent of every argument.
/// Substitution cannot change a constant head or the outer Pi. A Pi can
/// become nondependent, so use the bucket visited for both Pi keys.
fn fixed_result(mut value: Expr, mut nargs: u32, get: impl Fn(Expr) -> E) -> Option<RootKey> {
    while let E::Lam(_, _, _, body) = get(value) {
        nargs = nargs.checked_sub(1)?;
        value = body;
    }
    while let E::App(f, _) = get(value) {
        nargs = nargs.checked_add(1)?;
        value = f;
    }
    match get(value) {
        E::Const(c, _) => Some(RootKey::Const(c, nargs)),
        E::Pi(..) if nargs == 0 => Some(RootKey::Other),
        _ => None,
    }
}

fn alias_result<B: StaticExpr>(b: &B, c: Name, nargs: u32) -> Option<RootKey> {
    let (st, env, info) = b.sources();
    if !matches!(info.red.get(&c), Some(Red::Reducible))
        || info.projections.contains_key(&c)
        || info.matchers.contains_key(&c)
        || info.aux_recursors.contains(&c)
        || b.wk().native_ops.contains(&c)
    {
        return None;
    }
    let i = env.index_of(c)?;
    if let Some((m, row)) = env.unmaterialized_source(i) {
        let sec = env.mapped_module(m).section();
        let body = Expr(sec.definition_node(row as usize)?);
        match fixed_result(body, nargs, |e| sec.expr_view(e.0))? {
            RootKey::Const(n, k) => Some(RootKey::Const(sec.find_name(n.0, &st.names)?, k)),
            k => Some(k),
        }
    } else {
        let d = env.at(st, i);
        match d.kind {
            Kind::Def { value, partial: false, .. } if !d.unsafe_ => fixed_result(value, nargs, |e| st.ex.get(e)),
            _ => None,
        }
    }
}

/// Keep each possible stopping point of reduceUntilBadKey. Only follow
/// direct constant heads in safe definitions. Eq and Iff need their
/// argument keys too, so leave those and computed heads unclassified.
fn index_alias<B: StaticExpr>(
    b: &mut B, cache: &mut LibrarySearchCache, e: BucketEntry, mut c: Name, mut nargs: u32,
) {
    loop {
        match alias_result(b, c, nargs) {
            Some(RootKey::Const(n, k)) if b.wk().eq != Some(n) && b.wk().iff != Some(n) => {
                cache.push_root(RootKey::Const(c, nargs), e);
                if b.is_rigid_const(n) {
                    cache.push_root(RootKey::Const(n, k), e);
                    break;
                }
                (c, nargs) = (n, k);
            }
            Some(RootKey::Other) => {
                cache.push_root(RootKey::Const(c, nargs), e);
                cache.push_root(RootKey::Other, e);
                break;
            }
            _ => {
                cache.root_fallback.push(e);
                break;
            }
        }
    }
}

/// Cases where withNewLocalInstancesImp can classify a binder without
/// reducing its type. Opening the telescope replaces bound variables by
/// local declarations, which cannot reduce. A rigid constant cannot
/// unfold at reducible transparency, but must be visible to the search.
fn quick_domain<B: StaticExpr>(b: &mut B, mut dom: B::Id) -> bool {
    while let Some((_, body)) = b.peel_pi(dom) { dom = body; }
    while let Some((f, _)) = b.peel_app(dom) { dom = f; }
    match b.head_kind(dom) {
        HeadKind::Sort | HeadKind::BVar(_) | HeadKind::Lit => true,
        HeadKind::Const(Some(c)) => b.is_rigid_const(c),
        _ => false,
    }
}

fn classify_root<B: StaticExpr>(
    b: &mut B,
    cache: &mut LibrarySearchCache,
    entry: BucketEntry,
    id: B::Id,
    pi_doms: &[B::Id],
    allow_iff_sub: bool,
    scratch: &mut Vec<B::Id>,
) {
    let head = unwind_app(b, id, scratch);
    let nargs = scratch.len() as u32;
    match b.head_kind(head) {
        HeadKind::BVar(_) => {
            cache.root_star.push(entry);
            // A whole declaration headed by a telescope variable has a
            // single terminal .star. Iff directions still need the other
            // entries, and a reducing domain can report an import error.
            if allow_iff_sub && !entry.is_olean() && pi_doms.iter().all(|&d| quick_domain(b, d)) {
                cache.terminal_stars.insert(entry);
            }
        }
        HeadKind::Lit => cache.push_root(RootKey::Lit, entry),
        HeadKind::Sort => cache.push_root(RootKey::Other, entry),
        HeadKind::Pi if nargs == 0 => {
            if let Some((_, body)) = b.peel_pi(head) {
                match b.classify_pi_body(body) {
                    PiBody::NonDep => cache.push_root(RootKey::Arrow, entry),
                    PiBody::DepNoLam => cache.push_root(RootKey::Other, entry),
                    PiBody::DepMaybeBeta => cache.root_fallback.push(entry),
                }
            } else {
                cache.root_fallback.push(entry);
            }
        }
        HeadKind::Const(Some(c)) => {
            if !b.is_rigid_const(c) {
                index_alias(b, cache, entry, c, nargs);
                return;
            }
            let is_eq = b.wk().eq == Some(c) && nargs == 3;
            if is_eq {
                let rhs_id = scratch[0];
                let lhs_id = scratch[1];
                let ty_id = scratch[2];
                classify_eq(b, cache, entry, ty_id, lhs_id, rhs_id, pi_doms, scratch);
                return;
            }
            cache.push_root(RootKey::Const(c, nargs), entry);
            let is_iff = allow_iff_sub && b.wk().iff == Some(c) && nargs == 2;
            if is_iff {
                let q = scratch[0];
                let p = scratch[1];
                classify_root(b, cache, entry, p, pi_doms, false, scratch);
                classify_root(b, cache, entry, q, pi_doms, false, scratch);
            }
        }
        _ => cache.root_fallback.push(entry),
    }
}

fn classify_constant_type<B: StaticExpr>(
    b: &mut B,
    cache: &mut LibrarySearchCache,
    entry: BucketEntry,
    mut ty: B::Id,
    pi_doms: &mut Vec<B::Id>,
    scratch: &mut Vec<B::Id>,
) {
    pi_doms.clear();
    while let Some((dom, body)) = b.peel_pi(ty) {
        pi_doms.push(dom);
        ty = body;
    }
    classify_root(b, cache, entry, ty, pi_doms, true, scratch);
}

// ---------------------------------------------------------------------------
// Stage 1 builder: scans `env.header.moduleData` once per imported header
// ---------------------------------------------------------------------------

fn ensure_stage1<C: Core>(
    rt: &mut Rt<H<C>>,
    header: Ref<'_, lean::EnvironmentHeader>,
) -> R<()> {
    let module_data = header.module_data();
    let n_mods = module_data.len();
    if let Some(cache) = &rt.host.exts.library_search
        && cache.header.borrow().same(header)
        && cache.module_data_len == n_mods
    {
        return Ok(());
    }

    let is_module_env = header.is_module();
    let eff_modules = header.modules();
    let mut cache = LibrarySearchCache::empty(header.to_owned(), n_mods);

    // A module imported for its IR alone (`hasData` false) has the `.ir` part as its `ModuleData`, which has no
    // constants: Lean's scan finds none in it.
    let mut mod_infos: Vec<Option<(Option<(Name, bool)>, bool)>> = Vec::with_capacity(n_mods);
    for mod_idx in 0..n_mods {
        let eff = eff_modules.get(mod_idx).expect("an effective import per module");
        if !eff.has_data() {
            mod_infos.push(None);
            continue;
        }
        let mdata = module_data.get(mod_idx).expect("module_data index");
        let k_info = super::env::module_data_info(rt, mdata);
        mod_infos.push(Some((k_info, eff.to_import().import_all())));
    }

    let wk = WellKnown::lookup(&rt.host.elab_ref().m.st_ref().names);
    let mut caches = Stage1Caches::default();
    let mut sec_pi_doms: Vec<u32> = Vec::new();
    let mut sec_scratch: Vec<u32> = Vec::new();
    let mut store_pi_doms: Vec<Expr> = Vec::new();
    let mut store_scratch: Vec<Expr> = Vec::new();
    let mut lean_name_cache: FxHashMap<usize, Option<Name>> = FxHashMap::default();

    for (mod_idx, info) in mod_infos.into_iter().enumerate() {
        let mod_idx_u32 = mod_idx as u32;
        let Some((k_info, import_all)) = info else {
            cache.mod_meta.push(ModOrderMeta::Olean);
            continue;
        };
        if let Some((module, private)) = k_info {
            cache.mod_meta.push(if private {
                ModOrderMeta::Private { module, ranks: None }
            } else {
                ModOrderMeta::Public
            });
            let meta = &rt.host.elab_ref().m;
            let forms = meta.module_part_forms(module, private);
            let st = meta.st_ref();
            let env = meta.env();
            let info = meta.info();
            let mut cur_mapped: Option<(u32, FxHashMap<u32, Option<Name>>)> = None;
            for (env_idx, is_axiom) in forms {
                let name = env.name_at(env_idx);
                if is_blacklisted_native(&st.names, &wk, name, is_module_env, import_all)
                    || info.aux_recursors.contains(&name)
                    || info.no_confusion.contains(&name)
                    || info.matchers.contains_key(&name)
                {
                    continue;
                }
                let entry = BucketEntry::env(mod_idx_u32, env_idx, is_axiom);
                match env.unmaterialized_source(env_idx) {
                    Some((mapped_mod, row)) => {
                        let sec = env.mapped_module(mapped_mod).section();
                        let (ty_node, flags) = sec.const_type_and_flags(row as usize);
                        if (flags & (1 << 8)) != 0 || (!is_axiom && (flags & 0xff) == 7) {
                            continue;
                        }
                        if cur_mapped.as_ref().is_none_or(|(m, _)| *m != mapped_mod) {
                            cur_mapped = Some((mapped_mod, FxHashMap::default()));
                        }
                        let name_cache = &mut cur_mapped.as_mut().unwrap().1;
                        let mut backend = SectionExpr {
                            sec,
                            st,
                            env,
                            info,
                            wk: &wk,
                            caches: &mut caches,
                            name_cache,
                        };
                        classify_constant_type(
                            &mut backend,
                            &mut cache,
                            entry,
                            ty_node,
                            &mut sec_pi_doms,
                            &mut sec_scratch,
                        );
                    }
                    None => {
                        let c = env.at(st, env_idx);
                        if c.unsafe_ || (!is_axiom && matches!(c.kind, Kind::Rec { .. })) {
                            continue;
                        }
                        let mut backend = StoreExpr {
                            st,
                            env,
                            info,
                            wk: &wk,
                            caches: &mut caches,
                        };
                        classify_constant_type(
                            &mut backend,
                            &mut cache,
                            entry,
                            c.ty,
                            &mut store_pi_doms,
                            &mut store_scratch,
                        );
                    }
                }
            }
        } else {
            cache.mod_meta.push(ModOrderMeta::Olean);
            let mdata = module_data.get(mod_idx).expect("module_data index");
            let consts = mdata.constants();
            let mut lean_pi_doms: Vec<Ref<'_, lean::Expr>> = Vec::new();
            let mut lean_scratch: Vec<Ref<'_, lean::Expr>> = Vec::new();
            for pos in 0..consts.len() {
                let cinfo = consts.get(pos).expect("mdata.constants index");
                let (cval, is_unsafe, is_rec) = match cinfo.view() {
                    ConstantInfoView::AxiomInfo(v) => (v.val().to_constant_val(), v.val().is_unsafe(), false),
                    ConstantInfoView::DefnInfo(v) => {
                        (v.val().to_constant_val(), v.val().safety() == 0, false)
                    }
                    ConstantInfoView::ThmInfo(v) => (v.val().to_constant_val(), false, false),
                    ConstantInfoView::OpaqueInfo(v) => (v.val().to_constant_val(), v.val().is_unsafe(), false),
                    ConstantInfoView::QuotInfo(v) => (v.val().to_constant_val(), false, false),
                    ConstantInfoView::InductInfo(v) => (v.val().to_constant_val(), v.val().is_unsafe(), false),
                    ConstantInfoView::CtorInfo(v) => (v.val().to_constant_val(), v.val().is_unsafe(), false),
                    ConstantInfoView::RecInfo(v) => (v.val().to_constant_val(), v.val().is_unsafe(), true),
                };
                if is_unsafe || is_rec {
                    continue;
                }
                let cname = cval.name();
                if is_blacklisted_lean(cname, is_module_env, import_all) {
                    continue;
                }
                let entry = BucketEntry::olean(mod_idx_u32, pos);
                let mut backend = OleanExpr {
                    rt,
                    wk: &wk,
                    caches: &mut caches,
                    name_cache: &mut lean_name_cache,
                    _marker: std::marker::PhantomData,
                };
                classify_constant_type(
                    &mut backend,
                    &mut cache,
                    entry,
                    cval.type_(),
                    &mut lean_pi_doms,
                    &mut lean_scratch,
                );
            }
        }
    }

    rt.host.exts.library_search = Some(cache);
    Ok(())
}

// ---------------------------------------------------------------------------
// Stage 2: bucket selection, exact sorting, Lean materialization & matching
// ---------------------------------------------------------------------------

fn matching_ty_keys(q: QuerySubKey) -> [Option<TyKey>; 3] {
    match q {
        QuerySubKey::Const(c, n) => [Some(TyKey::Star), Some(TyKey::Const(c, n)), None],
        QuerySubKey::Arrow => [Some(TyKey::Star), Some(TyKey::Arrow), Some(TyKey::Other)],
        QuerySubKey::Other => [Some(TyKey::Star), Some(TyKey::Other), None],
        _ => [Some(TyKey::Star), None, None],
    }
}

fn matching_sub_keys(q: QuerySubKey) -> [Option<SubKey>; 2] {
    match q {
        QuerySubKey::Const(c, n) => [Some(SubKey::Const(c, n)), None],
        QuerySubKey::Lit => [Some(SubKey::Lit), None],
        QuerySubKey::Arrow => [Some(SubKey::Arrow), Some(SubKey::Other)],
        QuerySubKey::Other => [Some(SubKey::Other), None],
        QuerySubKey::Proj => [Some(SubKey::Proj), None],
        _ => [None, None],
    }
}

fn collect_entries_for_query(cache: &LibrarySearchCache, qk: QueryKey) -> Vec<BucketEntry> {
    let mut out = Vec::new();
    let mut extend_opt = |v: Option<&Vec<BucketEntry>>| {
        if let Some(slice) = v {
            out.extend_from_slice(slice);
        }
    };
    match qk {
        QueryKey::Const(Some(c), n) => {
            extend_opt(cache.root_buckets.get(&RootKey::Const(c, n)));
            out.extend_from_slice(&cache.root_fallback);
        }
        QueryKey::Const(None, _) => {
            out.extend_from_slice(&cache.root_fallback);
        }
        QueryKey::Arrow => {
            extend_opt(cache.root_buckets.get(&RootKey::Arrow));
            extend_opt(cache.root_buckets.get(&RootKey::Other));
            out.extend_from_slice(&cache.root_fallback);
        }
        QueryKey::Other => {
            extend_opt(cache.root_buckets.get(&RootKey::Other));
            out.extend_from_slice(&cache.root_fallback);
        }
        QueryKey::Lit => {
            extend_opt(cache.root_buckets.get(&RootKey::Lit));
            out.extend_from_slice(&cache.root_fallback);
        }
        QueryKey::Proj | QueryKey::Fvar => {
            out.extend_from_slice(&cache.root_fallback);
        }
        QueryKey::Star => {}
        QueryKey::Eq { ty, lhs, rhs } => {
            let ty_keys = matching_ty_keys(ty);
            let lhs_keys = matching_sub_keys(lhs);
            let rhs_keys = matching_sub_keys(rhs);
            for tk in ty_keys.into_iter().flatten() {
                for lk in lhs_keys.into_iter().flatten() {
                    extend_opt(cache.eq_ty_lhs.get(&(tk, lk)));
                }
                for rk in rhs_keys.into_iter().flatten() {
                    extend_opt(cache.eq_star_rhs.get(&(tk, rk)));
                }
                if tk != TyKey::Star {
                    extend_opt(cache.eq_star_star_ty.get(&tk));
                }
            }
            out.extend_from_slice(&cache.eq_fallback);
            out.extend_from_slice(&cache.root_fallback);
        }
    }
    out
}

fn collect_entries_for_star_lemmas(cache: &LibrarySearchCache) -> Vec<BucketEntry> {
    let mut out = Vec::with_capacity(
        cache.root_star.len()
            + cache.eq_star_star_star.len()
            + cache.eq_fallback.len()
            + cache.root_fallback.len(),
    );
    out.extend_from_slice(&cache.root_star);
    out.extend_from_slice(&cache.eq_star_star_star);
    out.extend_from_slice(&cache.eq_fallback);
    out.extend_from_slice(&cache.root_fallback);
    out
}

fn sort_entries<C: Core, T>(rt: &mut Rt<H<C>>, entries: &mut [T], key: impl Fn(&T) -> BucketEntry) {
    if entries.len() <= 1 {
        return;
    }

    entries.sort_by_key(|v| key(v).id());
    let mut i = 0usize;
    while i < entries.len() {
        let mod_idx = key(&entries[i]).mod_idx;
        let mut j = i + 1;
        while j < entries.len() && key(&entries[j]).mod_idx == mod_idx {
            j += 1;
        }
        if j - i >= 2 {
            let mode = {
                let cache = rt.host.exts.library_search.as_ref().expect("Stage 1 cache");
                match &cache.mod_meta[mod_idx as usize] {
                    ModOrderMeta::Olean => 0u8,
                    ModOrderMeta::Public => 1u8,
                    ModOrderMeta::Private { ranks: Some(_), .. } => 2u8,
                    ModOrderMeta::Private { module, ranks: None } => {
                        let module = *module;
                        let meta = &rt.host.elab_ref().m;
                        let mod_consts = meta.module_part_constant_names(module, true);
                        let ranks = compute_phm_ranks(&meta.st_ref().names, &mod_consts);
                        let cache = rt.host.exts.library_search.as_mut().expect("Stage 1 cache");
                        if let ModOrderMeta::Private { ranks: slot, .. } = &mut cache.mod_meta[mod_idx as usize] {
                            *slot = Some(ranks);
                        }
                        2u8
                    }
                }
            };
            match mode {
                0 => {}
                1 => {
                    let meta = &rt.host.elab_ref().m;
                    let names = &meta.st_ref().names;
                    let env = meta.env();
                    entries[i..j].sort_by(|a, b| {
                        name_quick_cmp_native(names, env.name_at(key(a).idx()), env.name_at(key(b).idx()))
                    });
                }
                _ => {
                    let cache = rt.host.exts.library_search.as_ref().expect("Stage 1 cache");
                    let ModOrderMeta::Private { ranks: Some(ranks), .. } = &cache.mod_meta[mod_idx as usize] else {
                        unreachable!()
                    };
                    let env = rt.host.elab_ref().m.env();
                    entries[i..j].sort_by_key(|e| {
                        ranks.get(&env.name_at(key(e).idx())).copied().unwrap_or(u32::MAX)
                    });
                }
            }
        }
        i = j;
    }
}

fn add_import_closure<C: Core>(rt: &mut Rt<H<C>>) -> R<Obj<Any>> {
    let fid = rt
        .find_str(ADD_IMPORT_NAME)
        .ok_or_else(|| Trap(format!("missing {ADD_IMPORT_NAME}")))?;
    super::closure(rt, fid)
}

fn key_to_query_subkey<C: Core>(rt: &Rt<H<C>>, k: Ref<'_, lean::LazyDiscrKey>) -> QuerySubKey {
    let names = &rt.host.elab_ref().m.st_ref().names;
    match k.view() {
        LazyDiscrKeyView::Const(c) => {
            let Some(nargs) = c.field1().to_machine::<u32>() else {
                return QuerySubKey::Unknown;
            };
            match find_lean_name(names, c.field0()) {
                Some(n) => QuerySubKey::Const(n, nargs),
                None => QuerySubKey::Unknown,
            }
        }
        LazyDiscrKeyView::Lit(_) => QuerySubKey::Lit,
        LazyDiscrKeyView::Arrow => QuerySubKey::Arrow,
        LazyDiscrKeyView::Other => QuerySubKey::Other,
        LazyDiscrKeyView::Proj(_) => QuerySubKey::Proj,
        LazyDiscrKeyView::Fvar(_) => QuerySubKey::Fvar,
        LazyDiscrKeyView::Star => QuerySubKey::Star,
    }
}

fn mctx_with_reducible<C: Core>(
    rt: &mut Rt<H<C>>,
    mctx: Ref<'_, lean::MetaContext>,
) -> R<Obj<lean::MetaContext>> {
    if mctx.keyed_config().config().transparency() == 2 {
        return Ok(mctx.to_owned());
    }
    let kc = calls::config_set_transparency(rt, 2, mctx.keyed_config().to_owned())?;
    let mut m = mctx.to_owned().into_mut();
    m.set_keyed_config(kc);
    Ok(m.into_obj())
}

fn begin_search<C: Core>(
    rt: &mut Rt<H<C>>,
    env: Ref<'_>,
    cctx: Ref<'_, lean::CoreContext>,
    cstate: Ref<'_, StRef<lean::CoreState>>,
) -> R<()> {
    // findImportMatches splits the outer generator even on a warm match.
    let child = split_generator(rt, cstate)?;
    if rt.host.exts.library_search.as_ref().expect("import index").matches.tree.is_some() {
        return Ok(());
    }
    let ctx = calls::lazy_discr_create_tree_ctx(rt, cctx.to_owned())?;
    let context = ImportContext {
        env: super::env::FrozenEnvironment::capture(rt, env)?,
        ctx: super::env::retain_value(rt, ctx.borrow())?,
        ngen: super::env::retain_value(rt, child.borrow())?,
    };
    let index = rt.host.exts.library_search.as_mut().expect("import index");
    index.context = Some(context);
    Ok(())
}

type Pieces = Array<Prod<Nat, lean::LazyPreDiscrTree<Any>>>;
type ImportBatch = (Obj<Pieces>, Obj<Array<lean::LazyImportFailure>>);

type ImportTree = lean::LazyDiscrTree<Prod<Nat, Any>>;

fn populate<C: Core>(
    rt: &mut Rt<H<C>>,
    entries: &[BucketEntry],
    header: Ref<'_, lean::EnvironmentHeader>,
    act: Obj<Any>,
    base: Option<Obj<ImportTree>>,
) -> R<(Obj<ImportTree>, Obj<Array<lean::LazyImportFailure>>)> {
    let context = rt.host.exts.library_search.as_ref().expect("import index").context.as_ref().expect("first search");
    let (env, ctx, ngen) = (context.env.clone(), context.ctx.clone(), context.ngen.clone());
    let pair = calls::ngen_mk_child(rt, ngen)?;
    let index = rt.host.exts.library_search.as_mut().expect("import index");
    index.context.as_mut().expect("first search").ngen = pair.borrow().snd().to_owned();
    let child = pair.borrow().fst().to_owned();
    env.with(rt, |rt, env| {
        let (extra, failures) = populate_batch(rt, entries, header, env, act, child, ctx)?;
        let base = base.map_or_else(Obj::none, Obj::some);
        let tree = calls::extend_library_tree(rt, Erased, base, extra.borrow())?;
        // Imported pending entries can hold local variables opened by
        // forallTelescope. Own them before leaving the import's context.
        let tree = super::env::retain_value(rt, tree.borrow())?;
        let failures = super::env::retain_value(rt, failures.borrow())?;
        Ok((tree, failures))
    })
}

/// Lean's import tasks populate the index from ModuleData.constants. Only that construction
/// belongs to the import. The caller selects the entries, splits the name generator, extracts
/// the dropped keys and performs the match against its goal.
fn populate_batch<C: Core>(
    rt: &mut Rt<H<C>>,
    entries: &[BucketEntry],
    header: Ref<'_, lean::EnvironmentHeader>,
    env: Obj<Any>,
    act: Obj<Any>,
    child_ngen: Obj<lean::NameGenerator>,
    tree_cctx: Obj<lean::CoreContext>,
) -> R<ImportBatch> {
    let errors_ref: Obj<lean::LazyImportData> = rt.new_ref(Obj::<Array<lean::LazyImportFailure>>::empty());
    let cache_init = calls::lazy_discr_cache_empty(rt, child_ngen)?;
    let cache_ref: Obj<StRef<lean::LazyImportCache>> = rt.new_ref(cache_init);
    let empty_ctx = Obj::pair(super::state::lctx_empty_obj(), Obj::<Array<lean::LocalInstance>>::empty());
    let empty = calls::lazy_discr_pre_empty(rt, Erased)?;
    let mut pieces = Obj::<Pieces>::empty().reserve(entries.len());

    let module_data = header.module_data();
    let eff_modules = header.modules();
    let mut cached_mod_idx = u32::MAX;
    let mut cached_mod_name: Option<Obj<lean::Name>> = None;

    // In the public scope even a rigid binder type can come from a private
    // import. Let forallTelescope report the failed lookup and omit the entry.
    let all_imports_visible = !super::env::exporting(env.borrow());
    for &e in entries {
        if all_imports_visible && rt.host.exts.library_search.as_ref().expect("import index").terminal_stars.contains(&e) {
            let name = rt.host.elab_ref().m.env().name_at(e.idx());
            let name = super::syntax::lean_name_owned(&mut rt.host, name);
            if calls::lazy_discr_blacklist(rt, env.clone(), name.clone())?
                || calls::library_deprecated(rt, env.clone(), name.clone())?
            {
                continue;
            }
            // evalLazyEntry never opens the saved context when todo is
            // empty. Insert at this position so extractKeys keeps its order.
            let value: Obj<DeclModEntry> = Obj::pair(name, Obj::scalar(0));
            let item = Obj::pair(Obj::<Array<lean::Expr>>::empty(), Obj::pair(empty_ctx.clone(), value.erase()));
            let tree = calls::lazy_discr_pre_push(rt, Erased, empty.clone(), Obj::<lean::LazyDiscrKey>::star(), item)?;
            pieces = pieces.push(Obj::pair(Obj::<Nat>::of_u64(e.id()), tree));
            continue;
        }
        if e.mod_idx != cached_mod_idx {
            cached_mod_idx = e.mod_idx;
            let mn = eff_modules
                .get(e.mod_idx as usize)
                .map(|eff| eff.to_import().module().to_owned())
                .unwrap_or_else(Obj::<lean::Name>::anonymous_impl);
            cached_mod_name = Some(mn);
        }
        let mod_name = cached_mod_name.as_ref().unwrap().clone();
        let cinfo: Obj<lean::ConstantInfo> = if e.is_olean() {
            module_data
                .get(e.mod_idx as usize)
                .expect("module_data index")
                .constants()
                .get(e.idx())
                .expect("mdata.constants index")
                .to_owned()
        } else {
            super::env::indexed_constant_obj(&mut rt.host, e.idx(), e.is_axiom())
        };
        let async_ci = calls::async_constant_info_of(rt, cinfo)?;
        let tree = calls::lazy_discr_add_const_import_data(
            rt,
            Erased,
            tree_cctx.clone(),
            env.clone(),
            mod_name,
            errors_ref.borrow(),
            cache_ref.borrow(),
            empty.clone(),
            act.clone(),
            async_ci,
            Erased,
        )?;
        pieces = pieces.push(Obj::pair(Obj::<Nat>::of_u64(e.id()), tree));
    }
    Ok((pieces, errors_ref.borrow().get(rt).to_owned()))
}

fn split_generator<C: Core>(rt: &mut Rt<H<C>>, cstate: Ref<'_, StRef<lean::CoreState>>) -> R<Obj<lean::NameGenerator>> {
    let cur_ngen = cstate.get(rt).ngen().to_owned();
    let pair = calls::ngen_mk_child(rt, cur_ngen)?;
    let child = pair.borrow().fst().to_owned();
    let next = pair.borrow().snd().to_owned();
    cstate.modify(rt, |cs| {
        let mut cs = cs.into_mut();
        cs.set_ngen(next);
        (cs.into_obj(), ())
    })?;
    Ok(child)
}

fn push_import_matches<C: Core>(
    rt: &mut Rt<H<C>>,
    out: &mut Vec<Obj<DeclModEntry>>,
    buckets: Ref<'_, MatchBuckets>,
) -> R<()> {
    // The score and traversal order of the groups come from getMatch. A terminal
    // can contain values discovered by different queries. Restore declaration
    // order within that terminal, preserving the order of one declaration's values.
    let mut group = smallvec::SmallVec::<[(BucketEntry, Ref<'_, DeclModEntry>); 8]>::new();
    for terminal in match_groups(buckets) {
        group.clear();
        for entry in terminal.iter() {
            let pair = entry.downcast::<Prod<Nat, DeclModEntry>>().map_err(Trap)?;
            let id = pair.fst().to_machine::<u64>().expect("import entry");
            group.push((BucketEntry::from_id(id), pair.snd()));
        }
        sort_entries(rt, &mut group, |&(e, _)| e);
        out.extend(group.iter().map(|(_, v)| (*v).to_owned()));
    }
    Ok(())
}

fn match_groups<'a>(buckets: Ref<'a, MatchBuckets>) -> impl Iterator<Item = Ref<'a, Array<Any>>> {
    buckets.iter().rev().flat_map(|group| group.iter())
}

fn build_local_tree<C: Core>(
    rt: &mut Rt<H<C>>,
    act: Obj<Any>,
    dropped_keys: Ref<'_, List<List<lean::LazyDiscrKey>>>,
    mctx: Ref<'_, lean::MetaContext>,
    mstate: Ref<'_, StRef<lean::MetaState>>,
    cctx: Ref<'_, lean::CoreContext>,
    cstate: Ref<'_, StRef<lean::CoreState>>,
) -> R<Result<(Obj<Array<DeclModEntry>>, Obj<lean::LazyDiscrTree<Any>>), Obj<Any>>> {
    let local_out = calls::lazy_discr_create_module_tree(rt, Erased, act, cctx, cstate, Erased)?;
    let local_tree = match local_out.into_result() {
        Ok(t) => t,
        Err(exc) => return Ok(Err(exc)),
    };
    let extracted_out = calls::lazy_discr_extract_keys(
        rt,
        Erased,
        local_tree,
        dropped_keys,
        mctx,
        mstate,
        cctx,
        cstate,
        Erased,
    )?;
    match extracted_out.into_result() {
        Ok(pair) => {
            let dropped = pair
                .borrow()
                .fst()
                .to_owned()
                .downcast_elements::<DeclModEntry>()
                .map_err(Trap)?;
            let tree = pair.borrow().snd().to_owned();
            Ok(Ok((dropped, tree)))
        }
        Err(exc) => Ok(Err(exc)),
    }
}

// ---------------------------------------------------------------------------
// Overrides
// ---------------------------------------------------------------------------

lean_rt::prim! {
    /// Two-level lazy-bucket `Lean.Meta.LibrarySearch.libSearchFindDecls`.
    fn lib_search_find_decls[C: Core](rt: H<C>) for lean_rt::overrides::LibrarySearchFindDecls
        => (ty, mctx, mstate, cctx, cstate, w) -> Obj<IoResult<Array<DeclModEntry>>>
    {
        if !super::boundary::elaborates_in(rt, cstate) {
            return rt.fallback_fn((ty, mctx, mstate, cctx, cstate, w));
        }
        let act = add_import_closure(rt)?;
        let dropped_keys = calls::library_search_dropped_keys(rt)?;

        // createModuleTreeRef appends this module’s dropped entries before matching.
        let (local_dropped, local_tree) = match build_local_tree(rt, act.clone(), dropped_keys.borrow(), mctx, mstate, cctx, cstate)? {
            Ok(pair) => pair,
            Err(exc) => return Ok(Obj::<IoResult<Array<DeclModEntry>>>::error(exc)),
        };
        let env = cstate.get(rt).env().to_owned();
        let header = calls::env_header(rt, env.borrow())?;
        ensure_stage1(rt, header.borrow())?;
        let local_dropped = super::env::retain_value(rt, local_dropped.borrow())?;
        rt.host.exts.library_search.as_mut().expect("import index").stars.append(local_dropped);
        let local_match_out = calls::lazy_discr_get_match(
            rt,
            Erased,
            local_tree,
            ty.clone(),
            mctx,
            mstate,
            cctx,
            cstate,
            Erased,
        )?;
        let local_buckets = match local_match_out.into_result() {
            Ok(pair) => pair.borrow().fst().to_owned(),
            Err(exc) => return Ok(Obj::<IoResult<Array<DeclModEntry>>>::error(exc)),
        };

        begin_search(rt, env.borrow(), cctx, cstate)?;

        // Classify query `ty` under `withReducible` using Lean's exact `MatchClone.getKeyArgs`.
        let mctx_red = mctx_with_reducible(rt, mctx)?;
        let key_out = calls::lazy_discr_get_key_args(
            rt,
            ty.clone(),
            true,
            true,
            mctx_red.borrow(),
            mstate,
            cctx,
            cstate,
            Erased,
        )?;
        let (root_key, root_args) = match key_out.into_result() {
            Ok(pair) => (pair.borrow().fst().to_owned(), pair.borrow().snd().to_owned()),
            Err(exc) => return Ok(Obj::<IoResult<Array<DeclModEntry>>>::error(exc)),
        };

        let eq_name = rt.host.elab_ref().m.st_ref().names.find_str(Name::ANON, "Eq");
        let query_key = match root_key.borrow().view() {
            LazyDiscrKeyView::Const(c) => {
                let nargs = c.field1().to_machine::<u32>().unwrap_or(u32::MAX);
                let cname = find_lean_name(&rt.host.elab_ref().m.st_ref().names, c.field0());
                if eq_name.is_some() && cname == eq_name && nargs == 3 && root_args.borrow().len() == 3 {
                    let rhs_expr = root_args.borrow().get(0).expect("rhs").to_owned();
                    let lhs_expr = root_args.borrow().get(1).expect("lhs").to_owned();
                    let ty_expr = root_args.borrow().get(2).expect("ty").to_owned();

                    let mut sub = |expr: Obj<lean::Expr>| -> R<Result<QuerySubKey, Obj<Any>>> {
                        let out = calls::lazy_discr_get_key_args(
                            rt,
                            expr,
                            true,
                            false,
                            mctx_red.borrow(),
                            mstate,
                            cctx,
                            cstate,
                            Erased,
                        )?;
                        match out.into_result() {
                            Ok(p) => Ok(Ok(key_to_query_subkey(rt, p.borrow().fst()))),
                            Err(exc) => Ok(Err(exc)),
                        }
                    };
                    let ty_q = match sub(ty_expr)? {
                        Ok(k) => k,
                        Err(exc) => return Ok(Obj::<IoResult<Array<DeclModEntry>>>::error(exc)),
                    };
                    let lhs_q = match sub(lhs_expr)? {
                        Ok(k) => k,
                        Err(exc) => return Ok(Obj::<IoResult<Array<DeclModEntry>>>::error(exc)),
                    };
                    let rhs_q = match sub(rhs_expr)? {
                        Ok(k) => k,
                        Err(exc) => return Ok(Obj::<IoResult<Array<DeclModEntry>>>::error(exc)),
                    };
                    QueryKey::Eq { ty: ty_q, lhs: lhs_q, rhs: rhs_q }
                } else {
                    QueryKey::Const(cname, nargs)
                }
            }
            LazyDiscrKeyView::Arrow => QueryKey::Arrow,
            LazyDiscrKeyView::Other => QueryKey::Other,
            LazyDiscrKeyView::Lit(_) => QueryKey::Lit,
            LazyDiscrKeyView::Proj(_) => QueryKey::Proj,
            LazyDiscrKeyView::Fvar(_) => QueryKey::Fvar,
            LazyDiscrKeyView::Star => QueryKey::Star,
        };

        // A failed getMatch leaves the last successful import tree in the
        // reference. Commit its query and declaration coverage with that tree.
        let index = rt.host.exts.library_search.as_ref().expect("import index");
        let matches = &index.matches;
        let first = matches.tree.is_none();
        let mut entries = if matches.queries.contains(&query_key) {
            Vec::new()
        } else {
            collect_entries_for_query(index, query_key)
        };
        if first { entries.extend(collect_entries_for_star_lemmas(index)); }
        entries.retain(|e| !matches.inserted.contains(e));
        let base = matches.tree.clone();
        let tree = if entries.is_empty() && base.is_some() {
            base.unwrap().erase().downcast::<lean::LazyDiscrTree<Any>>().map_err(Trap)?
        } else {
            sort_entries(rt, &mut entries, |&e| e);
            entries.dedup();
            let (tree, failures) = super::env::import_work(rt, |rt| {
                populate(rt, &entries, header.borrow(), act, base)
            })?;
            if !failures.borrow().is_empty() {
                let out = calls::log_library_failures(rt, failures.borrow(), mctx, mstate, cctx, cstate, Erased)?;
                if let Err(exc) = out.into_result() {
                    return Ok(Obj::<IoResult<Array<DeclModEntry>>>::error(exc));
                }
            }
            // Lean extracts the dropped paths from the whole imported tree
            // before matching. Bring each new portion up to the same point,
            // including the two extra directions contributed by iff lemmas.
            let tree = tree.erase().downcast::<lean::LazyDiscrTree<Any>>().map_err(Trap)?;
            let extracted = calls::lazy_discr_extract_keys(rt, Erased, tree, dropped_keys.borrow(), mctx, mstate, cctx, cstate, Erased)?;
            let pair = match extracted.into_result() {
                Ok(pair) => pair,
                Err(exc) => return Ok(Obj::<IoResult<Array<DeclModEntry>>>::error(exc)),
            };
            // The first pass selects all potential dropped declarations.
            if first {
                let mut stars = Obj::<Array<DeclModEntry>>::empty().reserve(pair.borrow().fst().len());
                for item in pair.borrow().fst().iter() {
                    let tagged = item.downcast::<Prod<Nat, DeclModEntry>>().map_err(Trap)?;
                    stars = stars.push(tagged.snd().to_owned());
                }
                let stars = super::env::retain_value(rt, stars.borrow())?;
                rt.host.exts.library_search.as_mut().expect("import index").stars.append(stars);
            }
            pair.borrow().snd().to_owned()
        };
        let import_match_out = calls::lazy_discr_get_match(
            rt,
            Erased,
            tree,
            ty,
            mctx,
            mstate,
            cctx,
            cstate,
            Erased,
        )?;
        let import_buckets = match import_match_out.into_result() {
            Ok(pair) => {
                let buckets = pair.borrow().fst().to_owned();
                let updated_tree = super::env::retain_value(rt, pair.borrow().snd())?;
                let updated_tree = updated_tree.erase().downcast().map_err(Trap)?;
                let matches = &mut rt.host.exts.library_search.as_mut().expect("import index").matches;
                matches.tree = Some(updated_tree);
                matches.queries.insert(query_key);
                matches.inserted.extend(entries);
                buckets
            }
            Err(exc) => return Ok(Obj::<IoResult<Array<DeclModEntry>>>::error(exc)),
        };

        // Concatenate local then imported matches in exact `MatchResult.appendResults` order.
        let mut combined = Vec::new();
        for group in match_groups(local_buckets.borrow()) {
            for entry in group.iter() {
                combined.push(entry.downcast::<DeclModEntry>().map_err(Trap)?.to_owned());
            }
        }
        push_import_matches(rt, &mut combined, import_buckets.borrow())?;
        let out = Obj::<Array<DeclModEntry>>::array_of(combined.into_iter());
        Ok(Obj::<IoResult<Array<DeclModEntry>>>::ok(out))
    }
}

lean_rt::prim! {
    /// Two-level lazy-bucket `Lean.Meta.LibrarySearch.getStarLemmas`.
    fn get_star_lemmas[C: Core](rt: H<C>) for lean_rt::overrides::LibrarySearchGetStarLemmas
        => (mctx, mstate, cctx, cstate, w) -> Obj<IoResult<Array<DeclModEntry>>>
    {
        if !super::boundary::elaborates_in(rt, cstate) {
            return rt.fallback_fn((mctx, mstate, cctx, cstate, w));
        }
        let env = cstate.get(rt).env().to_owned();
        let header = calls::env_header(rt, env.borrow())?;
        ensure_stage1(rt, header.borrow())?;
        if rt.host.exts.library_search.as_ref().expect("import index").stars.entries.is_none() {
            // getStarLemmas initializes the cache through an ordinary query for True.
            let goal = calls::expr_const(rt, Obj::<lean::Name>::of_str("True"), Obj::list_of(std::iter::empty()))?;
            let result = calls::library_search_find_decls(rt, goal, mctx, mstate, cctx, cstate, Erased)?;
            if let Err(exc) = result.into_result() {
                return Ok(Obj::<IoResult<Array<DeclModEntry>>>::error(exc));
            }
        }
        let index = rt.host.exts.library_search.as_ref().expect("import index");
        let stars = index.stars.entries.clone().unwrap_or_else(Obj::empty);
        Ok(Obj::<IoResult<Array<DeclModEntry>>>::ok(stars))
    }
}

pub(super) fn register<C: Core>(rt: &mut Rt<H<C>>) {
    rt.over_sig::<lean_rt::overrides::LibrarySearchFindDecls>(lib_search_find_decls::<C>());
    rt.over_sig::<lean_rt::overrides::LibrarySearchGetStarLemmas>(get_star_lemmas::<C>());
}

#[cfg(test)]
mod tests {
    use super::*;
    use lean_rt::typed::Fun;

    fn lean_name_to_string(n: Ref<'_, lean::Name>) -> String {
        match n.view() {
            NameView::Anonymous => String::new(),
            NameView::Str(v) => {
                let pre = lean_name_to_string(v.pre());
                if pre.is_empty() {
                    v.str().as_str().to_owned()
                } else {
                    format!("{pre}.{}", v.str().as_str())
                }
            }
            NameView::Num(v) => {
                let pre = lean_name_to_string(v.pre());
                let k = v.i().to_u64_wrapping();
                if pre.is_empty() {
                    format!("{k}")
                } else {
                    format!("{pre}.{k}")
                }
            }
        }
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn module_data_order_matches_lean_public_and_private() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            super::super::set_imports(&["Lean".into()]);
            let mut layer = super::super::Meta::<Native>::load().expect("meta image");
            let mut elab = crate::elab::Elab::new(Native::new(
                crate::env::Store::empty(),
                crate::env::Env::new(Vec::new()),
                crate::info::Info::default(),
            ));
            let mut native_names = Vec::new();
            for i in 0..250u64 {
                let n = if i % 5 == 0 {
                    let pre = elab.m.st.names.of(&format!("TestMod.Sub{}", i % 17));
                    elab.m.st.names.num(pre, i)
                } else {
                    elab.m.st.names.of(&format!("TestMod.Decl_{i}_x{}", (i * 37) % 101))
                };
                native_names.push(n);
            }
            use crate::elab::lean_meta::lend::Lend as _;
            layer.rt.with_test_elab(&mut elab, |rt| {
                let lean_objs: Vec<Obj<lean::Name>> = native_names
                    .iter()
                    .map(|&n| super::super::syntax::lean_name_owned(&mut rt.host, n))
                    .collect();
                let lean_arr = Obj::<Array<lean::Name>>::array_of(lean_objs.into_iter());
                let f_id = rt.find_str("Leap.moduleDataOrder").expect("Leap.moduleDataOrder");
                let f: Fun<(Obj<Array<lean::Name>>, bool), Obj<Array<lean::Name>>> = rt.typed_fn(f_id);

                let lean_pub = rt.call_fn(f, (lean_arr.clone(), false)).unwrap();
                let lean_pub_names: Vec<String> = (0..lean_pub.borrow().len())
                    .map(|k| lean_name_to_string(lean_pub.borrow().get(k).unwrap()))
                    .collect();
                let mut rust_pub = native_names.clone();
                {
                    let names = &rt.host.elab_ref().m.st_ref().names;
                    rust_pub.sort_unstable_by(|&a, &b| name_quick_cmp_native(names, a, b));
                }
                let rust_pub_names: Vec<String> = rust_pub
                    .iter()
                    .map(|&n| rt.host.elab_ref().m.st_ref().names.display(n))
                    .collect();
                assert_eq!(rust_pub_names, lean_pub_names, "public quickCmp order mismatch");

                let lean_priv = rt.call_fn(f, (lean_arr, true)).unwrap();
                let lean_priv_names: Vec<String> = (0..lean_priv.borrow().len())
                    .map(|k| lean_name_to_string(lean_priv.borrow().get(k).unwrap()))
                    .collect();
                let ranks = compute_phm_ranks(&rt.host.elab_ref().m.st_ref().names, &native_names);
                let mut rust_priv = native_names.clone();
                rust_priv.sort_unstable_by_key(|n| ranks[n]);
                let rust_priv_names: Vec<String> = rust_priv
                    .iter()
                    .map(|&n| rt.host.elab_ref().m.st_ref().names.display(n))
                    .collect();
                assert_eq!(rust_priv_names, lean_priv_names, "private PHM fold order mismatch");
            });
        }).unwrap().join().unwrap();
    }

    #[test]
    fn alias_heads_account_for_the_telescope_and_remaining_arguments() {
        let mut st = Store::empty();
        let nat = st.names.of("Nat");
        let ty = st.cnst(nat, &[]);
        let add = st.names.of("Nat.add");
        let f = st.cnst(add, &[]);
        let var = st.bvar(0);
        let body = st.app(f, var);
        let fixed = st.lam(Name::ANON, crate::expr::BI::Default, ty, body);
        let id = st.lam(Name::ANON, crate::expr::BI::Default, ty, var);
        let result = |e, n| fixed_result(e, n, |x| st.get(x));
        assert!(result(fixed, 0).is_none());
        assert!(result(fixed, 2) == Some(RootKey::Const(add, 2)));
        assert!(result(id, 1).is_none());
    }

    #[test]
    fn name_blacklist_predicates_match_lean_rules() {
        let mut names = Names::new();
        let wk = WellKnown::lookup(&names);
        let lean_foo = names.of("Lean.Meta.foo");
        let my_tactic = names.of("Mathlib.Tactic.Ring.foo");
        let user_thm = names.of("Nat.add_comm");
        let eq_1 = names.of("Foo.bar.eq_1");
        let eq_word = names.of("Foo.bar.eq_self");
        let inj = names.of("Foo.inj");
        let priv_n = names.of("_private.Mod.0.Foo.bar");
        let priv_internal = names.of("_private.Mod.0.Foo._aux");

        assert!(is_blacklisted_native(&names, &wk, lean_foo, false, false));
        assert!(is_blacklisted_native(&names, &wk, my_tactic, false, false));
        assert!(!is_blacklisted_native(&names, &wk, user_thm, false, false));
        assert!(is_blacklisted_native(&names, &wk, eq_1, false, false));
        assert!(!is_blacklisted_native(&names, &wk, eq_word, false, false));
        assert!(is_blacklisted_native(&names, &wk, inj, false, false));
        // Private name: blacklisted unless module system with importAll
        assert!(is_blacklisted_native(&names, &wk, priv_n, false, false));
        assert!(is_blacklisted_native(&names, &wk, priv_n, true, false));
        assert!(!is_blacklisted_native(&names, &wk, priv_n, true, true));
        // Private name with another `_` component: always blacklisted by isInternalNameModuloPrivate
        assert!(is_blacklisted_native(&names, &wk, priv_internal, true, true));
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn forget_terms_preserves_the_owned_import_index() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            super::super::set_imports(&["Lean".into()]);
            let mut layer = super::super::Meta::<Native>::load().expect("meta image");
            let mut elab = crate::elab::Elab::new(Native::new(
                crate::env::Store::empty(),
                crate::env::Env::new(Vec::new()),
                crate::info::Info::default(),
            ));
            elab.m.st.set_checkpoint();
            let nat = elab.m.st.names.of("Nat");
            let nat_e = elab.m.st.cnst(nat, &[]);
            let fv_e = elab.m.st.fvar(1);
            let app_e = elab.m.st.app(nat_e, fv_e);
            assert!(!elab.m.st.ex.is_lasting(app_e), "app_e should be a local Expr");

            use crate::elab::lean_meta::lend::Lend as _;
            layer.rt.with_test_elab(&mut elab, |rt| {
                let env = super::super::env::environment(rt, Name::ANON).unwrap().into_obj();
                let header = calls::env_header(rt, env.borrow()).unwrap();

                // A local handle is retired while immutable imported entries survive.
                let _local_expr = super::super::handles::term(&mut rt.host, app_e);
                let mut cache = LibrarySearchCache::empty(header.clone(), 1);
                let typed = BucketEntry::env(0, 4, false);
                let untyped = BucketEntry::env(0, 5, false);
                cache.push_eq_unknown_sides(TyKey::Const(nat, 0), typed);
                cache.push_eq_unknown_sides(TyKey::Star, untyped);
                let candidates = |ty| collect_entries_for_query(&cache, QueryKey::Eq {
                    ty, lhs: QuerySubKey::Other, rhs: QuerySubKey::Other,
                });
                assert!(candidates(QuerySubKey::Const(nat, 0)) == [typed, untyped]);
                assert!(candidates(QuerySubKey::Arrow) == [untyped]);
                assert!(collect_entries_for_star_lemmas(&cache) == [untyped]);

                cache.root_star.push(BucketEntry::env(0, 7, false));
                let pre = calls::lazy_discr_pre_empty(rt, Erased).unwrap();
                let tree = calls::lazy_discr_pre_to_lazy(rt, Erased, pre).unwrap();
                cache.matches.queries.insert(QueryKey::Other);
                cache.matches.tree = Some(tree.erase().downcast().unwrap());
                let star_name = super::super::syntax::lean_name_owned(&mut rt.host, nat);
                let star_entry: Obj<DeclModEntry> = Obj::pair(star_name.clone(), Obj::scalar(0));
                let stars: Obj<Array<DeclModEntry>> = Obj::array_of([star_entry].into_iter());
                super::super::handles::make_lasting(&mut rt.host, stars.borrow().erase(), Ref::scalar(0)).unwrap();
                cache.stars.append(stars);
                rt.host.exts.library_search = Some(cache);

                rt.host.exts.forget_terms();
                rt.host.hs.end_declaration();
                assert_eq!(rt.host.hs.local_count(), 0);
                rt.host.hs.collect_lasting();

                let cache = rt.host.exts.library_search.as_ref().expect("header cache preserved");
                assert!(cache.header.borrow().same(header.borrow()));
                assert!(cache.matches.queries.contains(&QueryKey::Other));
                assert!(cache.matches.tree.is_some());
                assert_eq!(cache.root_star.len(), 1, "Stage 1 buckets must survive forget_terms");
                let stars = cache.stars.entries.as_ref().expect("star lemmas preserved");
                assert_eq!(stars.borrow().len(), 1);
                let entry = stars.borrow().get(0).unwrap();
                assert!(entry.fst().same(star_name.borrow()));

                // Regression: `add_import_closure` must use the boxed consuming entry point (`._boxed`)
                // so `addConstImportData`'s closure application does not leak `Core.Context`/`Meta.Context`/refs.
                let act = add_import_closure(rt).expect("addImport closure");
                let fn_id = act.borrow().closure().expect("closure").fun_id();
                let fn_name = rt.name_of(fn_id);
                assert!(
                    fn_name.ends_with("._boxed"),
                    "addImport closure must resolve to boxed wrapper, got {fn_name}"
                );
            });
        }).unwrap().join().unwrap();
    }

    #[test]
    fn bucket_entry_bit_packing_round_trips() {
        let e1 = BucketEntry::env(42, 123_456, false);
        assert!(!e1.is_olean() && !e1.is_axiom() && e1.idx() == 123_456 && e1.mod_idx == 42);
        let e2 = BucketEntry::env(7, 999_999, true);
        assert!(!e2.is_olean() && e2.is_axiom() && e2.idx() == 999_999 && e2.mod_idx == 7);
        let e3 = BucketEntry::olean(3, 55_555);
        assert!(e3.is_olean() && e3.idx() == 55_555 && e3.mod_idx == 3);
    }
}
