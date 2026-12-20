//! Whole-pass native implementation of `Lean.Compiler.LCNF.Decl.simp`.
//!
//! Computes the exact same fixpoint simplification as Lean's `Simp.lean` / `Simp/Main.lean`,
//! keeping `Simp.State`, `DiscrM.Context`, and a write-back `LCtx` overlay in flat Rust maps so
//! temporary declarations created and eliminated inside `simp` never touch Lean's `HashMap`s.
#![forbid(unsafe_code)]

use super::env::{self, Env};
use super::handles::tags::{FORALL, LAM};
use super::lcnf::{
    code_size_le, decl_is_cases_on_param, instantiate_pure_code_levels,
    instantiate_pure_params_levels, is_lc_erased_expr, is_name_simple, name_ends_with_override,
    pure_let_decl_eq,
};
use super::lcnf_types::{expr_head_const_lean, proj_field_is_class};
use super::phm;
use super::syntax;
use super::terms::{self, fvar_hash_index, fvar_hashmap_find, has_fvar};
use super::lend::Lend as _;
use super::{MetaHost, Rt};
use crate::core::Core;
use hashbrown::HashTable;
use rustc_hash::{FxHashMap, FxHashSet};
use lean_rt::interp::R;
use lean_rt::obj::{Any, Obj, ObjId, Ref};
use lean_rt::typed::Erased;
use lean_rt::view::{Array, List, Nat, StRef};
use lean_rt::views::{
    AssocList, AssocListMut, AssocListView, CompilerMState, ConstructorVal, CoreContext, CoreState,
    EstOut, EstOutView, Expr, ExprView, FVarId, HashMapRaw, LcnfAlt, LcnfAltView, LcnfArg,
    LcnfArgView, LcnfCases, LcnfCode, LcnfCodeDecl, LcnfCodeDeclView, LcnfCodeView,
    LcnfCompilerContext, LcnfDecl, LcnfDeclValue, LcnfDeclValueView, LcnfFunDecl,
    LcnfInlineAttributeKindView, LcnfLCtx, LcnfLetDecl, LcnfLetValue, LcnfLetValueView,
    LcnfLitValue, LcnfLitValueView, LcnfParam, Level, Name, NameView, SMap,
};
use smallvec::SmallVec;

// ---------------------------------------------------------------------------
// Zero-RC-bump FVarId maps and sets
// ---------------------------------------------------------------------------



impl<V> Default for FVarMap<V> { fn default() -> Self { Self::new() } }

pub(super) struct FVarMap<V> {
    table: HashTable<(u64, Obj<FVarId>, V)>,
}

impl<V> FVarMap<V> {
    pub(super) fn new() -> Self {
        Self { table: HashTable::new() }
    }

    #[inline]
    pub(super) fn is_empty(&self) -> bool {
        self.table.is_empty()
    }

    #[inline]
    pub(super) fn clear(&mut self) {
        self.table.clear();
    }

    #[inline]
    fn clear_bounded(&mut self, max_cap: usize) {
        if self.table.capacity() > max_cap {
            self.table = HashTable::new();
        } else {
            self.table.clear();
        }
    }

    #[inline]
    pub(super) fn get(&self, k: Ref<'_, FVarId>) -> Option<&V> {
        let h = lean_rt::name::hash(k);
        self.get_hashed(h, k)
    }

    #[inline]
    fn get_hashed(&self, h: u64, k: Ref<'_, FVarId>) -> Option<&V> {
        self.table
            .find(h, |e| e.0 == h && (e.1.borrow().same(k) || lean_rt::name::eq(e.1.borrow(), k)))
            .map(|e| &e.2)
    }

    #[inline]
    fn get_mut(&mut self, k: Ref<'_, FVarId>) -> Option<&mut V> {
        let h = lean_rt::name::hash(k);
        self.table
            .find_mut(h, |e| e.0 == h && (e.1.borrow().same(k) || lean_rt::name::eq(e.1.borrow(), k)))
            .map(|e| &mut e.2)
    }

    #[inline]
    pub(super) fn insert(&mut self, k: Obj<FVarId>, v: V) -> Option<V> {
        let h = lean_rt::name::hash(k.borrow());
        if let Some(entry) = self.table.find_mut(h, |e| {
            e.0 == h && (e.1.borrow().same(k.borrow()) || lean_rt::name::eq(e.1.borrow(), k.borrow()))
        }) {
            return Some(std::mem::replace(&mut entry.2, v));
        }
        self.table.insert_unique(h, (h, k, v), |e| e.0);
        None
    }

    #[inline]
    pub(super) fn remove(&mut self, k: Ref<'_, FVarId>) -> Option<V> {
        let h = lean_rt::name::hash(k);
        match self.table.find_entry(h, |e| {
            e.0 == h && (e.1.borrow().same(k) || lean_rt::name::eq(e.1.borrow(), k))
        }) {
            Ok(occ) => Some(occ.remove().0.2),
            Err(_) => None,
        }
    }

    #[inline]
    fn erase_overlay(&mut self, k: Ref<'_, FVarId>)
    where
        V: OverlayErase,
    {
        let h = lean_rt::name::hash(k);
        match self.table.find_entry(h, |e| {
            e.0 == h && (e.1.borrow().same(k) || lean_rt::name::eq(e.1.borrow(), k))
        }) {
            Ok(mut occ) => {
                if occ.get().2.is_fresh() {
                    occ.remove();
                } else {
                    occ.get_mut().2 = V::erased();
                }
            }
            Err(_) => {
                self.table.insert_unique(h, (h, k.to_owned(), V::erased()), |e| e.0);
            }
        }
    }

    #[inline]
    fn upsert_overlay<T>(&mut self, k: Obj<FVarId>, d: Obj<T>)
    where
        V: OverlayUpsert<T>,
    {
        let h = lean_rt::name::hash(k.borrow());
        if let Some(entry) = self.table.find_mut(h, |e| {
            e.0 == h && (e.1.borrow().same(k.borrow()) || lean_rt::name::eq(e.1.borrow(), k.borrow()))
        }) {
            entry.2.update_existing(d);
            return;
        }
        self.table.insert_unique(h, (h, k, V::updated(d)), |e| e.0);
    }

    pub(super) fn drain(&mut self) -> impl Iterator<Item = (Obj<FVarId>, V)> + '_ {
        self.table.drain().map(|(_, k, v)| (k, v))
    }
}

struct FVarSet {
    table: HashTable<(u64, Obj<FVarId>)>,
}

impl FVarSet {
    fn new() -> Self {
        Self { table: HashTable::new() }
    }

    #[inline]
    fn clear(&mut self) {
        self.table.clear();
    }

    #[inline]
    fn clear_bounded(&mut self, max_cap: usize) {
        if self.table.capacity() > max_cap {
            self.table = HashTable::new();
        } else {
            self.table.clear();
        }
    }

    #[inline]
    fn contains(&self, k: Ref<'_, FVarId>) -> bool {
        let h = lean_rt::name::hash(k);
        self.table
            .find(h, |e| e.0 == h && (e.1.borrow().same(k) || lean_rt::name::eq(e.1.borrow(), k)))
            .is_some()
    }

    #[inline]
    fn insert(&mut self, k: Ref<'_, FVarId>) -> bool {
        let h = lean_rt::name::hash(k);
        if self
            .table
            .find(h, |e| e.0 == h && (e.1.borrow().same(k) || lean_rt::name::eq(e.1.borrow(), k)))
            .is_some()
        {
            return false;
        }
        self.table.insert_unique(h, (h, k.to_owned()), |e| e.0);
        true
    }

    fn extend_from(&mut self, other: FVarSet) {
        if other.table.len() > self.table.len() {
            let prev = std::mem::replace(self, other);
            for (h, k) in prev.table {
                if self
                    .table
                    .find(h, |e| e.0 == h && (e.1.borrow().same(k.borrow()) || lean_rt::name::eq(e.1.borrow(), k.borrow())))
                    .is_none()
                {
                    self.table.insert_unique(h, (h, k), |e| e.0);
                }
            }
        } else {
            for (h, k) in other.table {
                if self
                    .table
                    .find(h, |e| e.0 == h && (e.1.borrow().same(k.borrow()) || lean_rt::name::eq(e.1.borrow(), k.borrow())))
                    .is_none()
                {
                    self.table.insert_unique(h, (h, k), |e| e.0);
                }
            }
        }
    }
}

// ---------------------------------------------------------------------------
// Write-back overlay for CompilerM.State.lctx, nextIdx, and Core.State.ngen
// ---------------------------------------------------------------------------

trait OverlayErase: Sized {
    fn is_fresh(&self) -> bool;
    fn erased() -> Self;
}

trait OverlayUpsert<T>: Sized {
    fn updated(v: Obj<T>) -> Self;
    fn update_existing(&mut self, v: Obj<T>);
}

enum OverlayEntry<T> {
    Fresh(Obj<T>),
    Updated(Obj<T>),
    Erased,
}

impl<T> OverlayErase for OverlayEntry<T> {
    #[inline(always)]
    fn is_fresh(&self) -> bool {
        matches!(self, OverlayEntry::Fresh(_))
    }
    #[inline(always)]
    fn erased() -> Self {
        OverlayEntry::Erased
    }
}

impl<T> OverlayUpsert<T> for OverlayEntry<T> {
    #[inline(always)]
    fn updated(v: Obj<T>) -> Self {
        OverlayEntry::Updated(v)
    }
    #[inline(always)]
    fn update_existing(&mut self, v: Obj<T>) {
        match self {
            OverlayEntry::Fresh(old) => *old = v,
            _ => *self = OverlayEntry::Updated(v),
        }
    }
}

fn assoc_upsert_fvar<V>(
    list: Obj<AssocList<FVarId, V>>,
    key: Obj<FVarId>,
    val: Obj<V>,
) -> (Obj<AssocList<FVarId, V>>, bool) {
    let mut cur = list.borrow();
    let mut found = false;
    while let AssocListView::Cons(c) = cur.view() {
        if c.key().same(key.borrow()) || lean_rt::name::eq(c.key(), key.borrow()) {
            found = true;
            break;
        }
        cur = c.tail();
    }
    if !found {
        return (Obj::<AssocList<FVarId, V>>::cons(key, val, list), true);
    }
    fn replace<V>(
        list: Obj<AssocList<FVarId, V>>,
        key: Ref<'_, FVarId>,
        val: Obj<V>,
    ) -> Obj<AssocList<FVarId, V>> {
        match list.into_mut() {
            AssocListMut::Nil => Obj::<AssocList<FVarId, V>>::nil(),
            AssocListMut::Cons(mut c) => {
                let matched = match c.get().view() {
                    AssocListView::Cons(v) => v.key().same(key) || lean_rt::name::eq(v.key(), key),
                    AssocListView::Nil => false,
                };
                if matched {
                    c.set_value(val);
                } else {
                    c.update_tail(|t| replace(t, key, val));
                }
                c.into_obj()
            }
        }
    }
    (replace(list, key.borrow(), val), false)
}

fn assoc_erase_fvar<V>(
    list: Obj<AssocList<FVarId, V>>,
    key: Ref<'_, FVarId>,
) -> (Obj<AssocList<FVarId, V>>, bool) {
    let mut cur = list.borrow();
    let mut found = false;
    while let AssocListView::Cons(c) = cur.view() {
        if c.key().same(key) || lean_rt::name::eq(c.key(), key) {
            found = true;
            break;
        }
        cur = c.tail();
    }
    if !found {
        return (list, false);
    }
    fn remove<V>(list: Obj<AssocList<FVarId, V>>, key: Ref<'_, FVarId>) -> Obj<AssocList<FVarId, V>> {
        let matched = match list.borrow().view() {
            AssocListView::Cons(v) => v.key().same(key) || lean_rt::name::eq(v.key(), key),
            AssocListView::Nil => return list,
        };
        if matched {
            match list.borrow().view() {
                AssocListView::Cons(v) => v.tail().to_owned(),
                AssocListView::Nil => list,
            }
        } else {
            match list.into_mut() {
                AssocListMut::Cons(mut c) => {
                    c.update_tail(|t| remove(t, key));
                    c.into_obj()
                }
                AssocListMut::Nil => Obj::<AssocList<FVarId, V>>::nil(),
            }
        }
    }
    (remove(list, key), true)
}

fn apply_overlay_to_fvar_map<V>(
    map: Obj<HashMapRaw<FVarId, V>>,
    overlay: &mut FVarMap<OverlayEntry<V>>,
) -> Obj<HashMapRaw<FVarId, V>> {
    if overlay.is_empty() {
        return map;
    }
    let old_size = map.borrow().size().to_machine::<usize>().unwrap();
    let old_cap = map.borrow().buckets().len();
    let mut erases: Vec<(usize, Obj<FVarId>)> = Vec::new();
    let mut upserts: Vec<(usize, Obj<FVarId>, Obj<V>)> = Vec::new();
    for (k, entry) in overlay.drain() {
        let ih = fvar_hash_index(k.borrow());
        match entry {
            OverlayEntry::Erased => erases.push((ih, k)),
            OverlayEntry::Fresh(v) | OverlayEntry::Updated(v) => upserts.push((ih, k, v)),
        }
    }
    let mut size = old_size;
    let needed = (size + upserts.len()) * 4 / 3;
    if old_cap > 0 && old_cap.is_power_of_two() && needed <= old_cap {
        let mask = old_cap - 1;
        let mut m = map.into_mut();
        m.update_buckets(|mut buckets| {
            let slice = buckets.make_mut();
            for (ih, k) in erases {
                let slot = &mut slice[ih & mask];
                let cur = std::mem::replace(slot, Obj::<AssocList<FVarId, V>>::nil());
                let (nb, removed) = assoc_erase_fvar(cur, k.borrow());
                *slot = nb;
                if removed {
                    size -= 1;
                }
            }
            for (ih, k, v) in upserts {
                let slot = &mut slice[ih & mask];
                let cur = std::mem::replace(slot, Obj::<AssocList<FVarId, V>>::nil());
                let (nb, inserted) = assoc_upsert_fvar(cur, k, v);
                *slot = nb;
                if inserted {
                    size += 1;
                }
            }
            buckets
        });
        m.set_size(Obj::small(size));
        return m.into_obj();
    }
    let mut cap = old_cap.max(8);
    while needed > cap {
        cap *= 2;
    }
    let mask = cap - 1;
    let mut buckets: Vec<Obj<AssocList<FVarId, V>>> =
        (0..cap).map(|_| Obj::<AssocList<FVarId, V>>::nil()).collect();
    if old_size > 0 {
        for bkt in map.borrow().buckets().iter() {
            let mut list = bkt;
            while let AssocListView::Cons(c) = list.view() {
                let k = c.key();
                let idx = fvar_hash_index(k) & mask;
                let tail = std::mem::replace(&mut buckets[idx], Obj::<AssocList<FVarId, V>>::nil());
                buckets[idx] = Obj::<AssocList<FVarId, V>>::cons(k.to_owned(), c.value().to_owned(), tail);
                list = c.tail();
            }
        }
    }
    drop(map);
    for (ih, k) in erases {
        let idx = ih & mask;
        let cur = std::mem::replace(&mut buckets[idx], Obj::<AssocList<FVarId, V>>::nil());
        let (nb, removed) = assoc_erase_fvar(cur, k.borrow());
        buckets[idx] = nb;
        if removed {
            size -= 1;
        }
    }
    for (ih, k, v) in upserts {
        let idx = ih & mask;
        let cur = std::mem::replace(&mut buckets[idx], Obj::<AssocList<FVarId, V>>::nil());
        let (nb, inserted) = assoc_upsert_fvar(cur, k, v);
        buckets[idx] = nb;
        if inserted {
            size += 1;
        }
    }
    Obj::<HashMapRaw<FVarId, V>>::new(Obj::small(size), Obj::array_of(buckets.into_iter()))
}

pub(super) type PureOverlay = LocalContextOverlay<false>;
pub(super) type ImpureOverlay = LocalContextOverlay<true>;

/// Pending changes to the three local-declaration maps for one LCNF purity.
pub(super) struct LocalContextOverlay<const IMPURE: bool> {
    /// The state's local context the pending changes apply to. Released while [`Self::flush`] updates the state's
    /// own and while Lean code runs ([`Self::flush_for_lean`]), so that they find its maps unshared and change them
    /// in place.
    base_lctx: Option<Obj<LcnfLCtx>>,
    ngen_prefix: Obj<Name>,
    ngen_idx: u64,
    ngen_dirty: bool,
    next_idx: u64,
    next_idx_dirty: bool,
    params: FVarMap<OverlayEntry<LcnfParam>>,
    lets: FVarMap<OverlayEntry<LcnfLetDecl>>,
    funs: FVarMap<OverlayEntry<LcnfFunDecl>>,
    /// Lazily-computed 512-bit monotonic Bloom filters over `base_lctx.{fun_decls, let_decls}`.
    /// Only populated when `find_fun` / `find_fun_decl_prime*` is called so non-simp passes
    /// (`lcnf_specialize`, `lcnf_to_lcnf`, `lcnf_mono`, `lcnf_impure`, `cse`) pay zero base scans.
    base_blooms: std::cell::Cell<Option<(FVarBloom, FVarBloom)>>,
    /// 512-bit monotonic Bloom filter over FVarIds inserted into `self.funs`.
    overlay_fun_bloom: FVarBloom,
    /// 512-bit monotonic Bloom filter over zero-arg FVar-alias LetDecls inserted into `self.lets`.
    overlay_let_alias_bloom: FVarBloom,
    pub(super) name_x: Obj<Name>,
    pub(super) name_f: Obj<Name>,
    pub(super) name_y: Obj<Name>,
    pub(super) name_jp: Obj<Name>,
    erased_expr: Option<Obj<Expr>>,
    any_expr: Option<Obj<Expr>>,
    nat_expr: Option<Obj<Expr>>,
}

#[derive(Clone, Copy)]
struct FVarBloom([u64; 8]);

impl FVarBloom {
    const ZERO: Self = Self([0; 8]);
    const ALL: Self = Self([u64::MAX; 8]);

    #[inline(always)]
    fn is_zero(&self) -> bool {
        (self.0[0] | self.0[1] | self.0[2] | self.0[3] | self.0[4] | self.0[5] | self.0[6] | self.0[7]) == 0
    }

    #[inline(always)]
    fn insert_hash(&mut self, h: u64) {
        let b0 = (h & 511) as usize;
        let b1 = ((h >> 9) & 511) as usize;
        self.0[b0 >> 6] |= 1u64 << (b0 & 63);
        self.0[b1 >> 6] |= 1u64 << (b1 & 63);
    }

    #[inline(always)]
    fn insert(&mut self, fv: Ref<'_, FVarId>) {
        self.insert_hash(lean_rt::name::hash(fv));
    }

    #[inline(always)]
    fn may_contain(&self, h: u64) -> bool {
        let b0 = (h & 511) as usize;
        let b1 = ((h >> 9) & 511) as usize;
        ((self.0[b0 >> 6] >> (b0 & 63)) & (self.0[b1 >> 6] >> (b1 & 63)) & 1) != 0
    }

    #[inline(always)]
    fn union(self, other: Self) -> Self {
        Self([
            self.0[0] | other.0[0],
            self.0[1] | other.0[1],
            self.0[2] | other.0[2],
            self.0[3] | other.0[3],
            self.0[4] | other.0[4],
            self.0[5] | other.0[5],
            self.0[6] | other.0[6],
            self.0[7] | other.0[7],
        ])
    }
}

fn compute_base_blooms<const IMPURE: bool>(lctx: Ref<'_, LcnfLCtx>) -> (FVarBloom, FVarBloom) {
    // Base blooms are computed lazily (only by `Decl.simp`), and 512 bits stays selective
    // well past 256 buckets, so scanning up to 2048 buckets avoids falling back to `ALL`
    // on large declarations while skipping pathological maps.
    const MAX_SCAN_BUCKETS: usize = 2048;
    let f_map = if IMPURE { lctx.fun_decls_impure() } else { lctx.fun_decls_pure() };
    let mut fun_bloom = FVarBloom::ZERO;
    if f_map.size().small() != Some(0) {
        let buckets = f_map.buckets();
        if buckets.len() <= MAX_SCAN_BUCKETS {
            for i in 0..buckets.len() {
                let mut list = buckets.get(i).unwrap();
                while let AssocListView::Cons(c) = list.view() {
                    fun_bloom.insert(c.key());
                    list = c.tail();
                }
            }
        } else {
            fun_bloom = FVarBloom::ALL;
        }
    }
    let l_map = if IMPURE { lctx.let_decls_impure() } else { lctx.let_decls_pure() };
    let mut let_alias_bloom = FVarBloom::ZERO;
    if l_map.size().small() != Some(0) {
        let buckets = l_map.buckets();
        if buckets.len() <= MAX_SCAN_BUCKETS {
            for i in 0..buckets.len() {
                let mut list = buckets.get(i).unwrap();
                while let AssocListView::Cons(c) = list.view() {
                    if let LcnfLetValueView::Fvar(f) = c.value().value().view()
                        && f.args().len() == 0
                    {
                        let_alias_bloom.insert(c.key());
                    }
                    list = c.tail();
                }
            }
        } else {
            let_alias_bloom = FVarBloom::ALL;
        }
    }
    (fun_bloom, let_alias_bloom)
}

impl<const IMPURE: bool> LocalContextOverlay<IMPURE> {
    #[cfg(test)]
    pub(super) fn empty_for_test() -> Self {
        fn empty_map<V>() -> Obj<HashMapRaw<FVarId, V>> {
            Obj::<HashMapRaw<FVarId, V>>::new(Obj::small(0), Obj::array_of(std::iter::empty()))
        }
        let base_lctx = Obj::<LcnfLCtx>::new(
            empty_map(),
            empty_map(),
            empty_map(),
            empty_map(),
            empty_map(),
            empty_map(),
        );
        Self {
            base_lctx: Some(base_lctx),
            ngen_prefix: Obj::<Name>::of_str("_test_fv"),
            ngen_idx: 1,
            ngen_dirty: false,
            next_idx: 1,
            next_idx_dirty: false,
            params: FVarMap::new(),
            lets: FVarMap::new(),
            funs: FVarMap::new(),
            base_blooms: std::cell::Cell::new(Some((FVarBloom::ZERO, FVarBloom::ZERO))),
            overlay_fun_bloom: FVarBloom::ZERO,
            overlay_let_alias_bloom: FVarBloom::ZERO,
            name_x: Obj::<Name>::of_str("_x"),
            name_f: Obj::<Name>::of_str("_f"),
            name_y: Obj::<Name>::of_str("_y"),
            name_jp: Obj::<Name>::of_str("_jp"),
            erased_expr: None,
            any_expr: None,
            nat_expr: None,
        }
    }

    pub(super) fn from_state<C: Core>(
        rt: &Rt<MetaHost<C>>,
        c_st: Ref<'_, StRef<CompilerMState>>,
        core_st: Ref<'_, StRef<CoreState>>,
    ) -> Option<Self> {
        let (base_lctx, next_idx) = c_st.with_value(rt, |st| {
            Some((st.lctx().to_owned(), st.next_idx().to_machine::<u64>()?))
        })?;
        let (ngen_prefix, ngen_idx) = core_st.with_value(rt, |st| {
            Some((st.ngen().name_prefix().to_owned(), st.ngen().idx().to_machine::<u64>()?))
        })?;
        Some(Self {
            base_lctx: Some(base_lctx),
            ngen_prefix,
            ngen_idx,
            ngen_dirty: false,
            next_idx,
            next_idx_dirty: false,
            params: FVarMap::new(),
            lets: FVarMap::new(),
            funs: FVarMap::new(),
            base_blooms: std::cell::Cell::new(None),
            overlay_fun_bloom: FVarBloom::ZERO,
            overlay_let_alias_bloom: FVarBloom::ZERO,
            name_x: Obj::<Name>::of_str("_x"),
            name_f: Obj::<Name>::of_str("_f"),
            name_y: Obj::<Name>::of_str("_y"),
            name_jp: Obj::<Name>::of_str("_jp"),
            erased_expr: None,
            any_expr: None,
            nat_expr: None,
        })
    }

    pub(super) fn reload<C: Core>(
        &mut self,
        rt: &Rt<MetaHost<C>>,
        c_st: Ref<'_, StRef<CompilerMState>>,
        core_st: Ref<'_, StRef<CoreState>>,
    ) -> bool {
        let Some((base_lctx, next_idx)) = c_st.with_value(rt, |st| {
            Some((st.lctx().to_owned(), st.next_idx().to_machine::<u64>()?))
        }) else {
            return false;
        };
        if !self.reload_ngen(rt, core_st) {
            return false;
        }
        self.base_lctx = Some(base_lctx);
        self.next_idx = next_idx;
        self.next_idx_dirty = false;
        self.params.clear();
        self.lets.clear();
        self.funs.clear();
        self.base_blooms.set(None);
        self.overlay_fun_bloom = FVarBloom::ZERO;
        self.overlay_let_alias_bloom = FVarBloom::ZERO;
        true
    }

    fn flush_inner<C: Core>(
        &mut self,
        rt: &mut Rt<MetaHost<C>>,
        c_st: Ref<'_, StRef<CompilerMState>>,
        core_st: Ref<'_, StRef<CoreState>>,
        keep_snapshot: bool,
    ) -> R<()> {
        let lctx_dirty = !self.params.is_empty() || !self.lets.is_empty() || !self.funs.is_empty();
        self.base_lctx = None;
        if lctx_dirty || self.next_idx_dirty {
            let new_next = self.next_idx;
            let update_next = self.next_idx_dirty;
            let new_lctx = c_st.modify(rt, |st| {
                let mut sm = st.into_mut();
                if update_next {
                    sm.set_next_idx(Obj::of_u64(new_next));
                }
                if lctx_dirty {
                    sm.update_lctx(|lctx| {
                        let mut lm = lctx.into_mut();
                        if !self.params.is_empty() {
                            let apply = |map| apply_overlay_to_fvar_map(map, &mut self.params);
                            if IMPURE {
                                lm.update_params_impure(apply);
                            } else {
                                lm.update_params_pure(apply);
                            }
                        }
                        if !self.lets.is_empty() {
                            let apply = |map| apply_overlay_to_fvar_map(map, &mut self.lets);
                            if IMPURE {
                                lm.update_let_decls_impure(apply);
                            } else {
                                lm.update_let_decls_pure(apply);
                            }
                        }
                        if !self.funs.is_empty() {
                            let apply = |map| apply_overlay_to_fvar_map(map, &mut self.funs);
                            if IMPURE {
                                lm.update_fun_decls_impure(apply);
                            } else {
                                lm.update_fun_decls_pure(apply);
                            }
                        }
                        lm.into_obj()
                    });
                }
                let out = sm.into_obj();
                let snapshot = keep_snapshot.then(|| out.borrow().lctx().to_owned());
                (out, snapshot)
            })?;
            self.base_lctx = new_lctx;
            self.next_idx_dirty = false;
            if lctx_dirty {
                if let Some((bf, bl)) = self.base_blooms.get() {
                    self.base_blooms.set(Some((bf.union(self.overlay_fun_bloom), bl.union(self.overlay_let_alias_bloom))));
                }
                self.overlay_fun_bloom = FVarBloom::ZERO;
                self.overlay_let_alias_bloom = FVarBloom::ZERO;
            }
        } else if keep_snapshot {
            self.base_lctx = Some(c_st.with_value(rt, |st| st.lctx().to_owned()));
        }
        self.flush_ngen(rt, core_st)
    }

    pub(super) fn flush<C: Core>(
        &mut self,
        rt: &mut Rt<MetaHost<C>>,
        c_st: Ref<'_, StRef<CompilerMState>>,
        core_st: Ref<'_, StRef<CoreState>>,
    ) -> R<()> {
        self.flush_inner(rt, c_st, core_st, false)
    }

    /// [`Self::flush`] before Lean code that updates the state's local context, which [`Self::reload`] reads back
    /// after it: the snapshot is released meanwhile, so that the Lean code finds the maps unshared too.
    pub(super) fn flush_for_lean<C: Core>(
        &mut self,
        rt: &mut Rt<MetaHost<C>>,
        c_st: Ref<'_, StRef<CompilerMState>>,
        core_st: Ref<'_, StRef<CoreState>>,
    ) -> R<()> {
        self.flush_inner(rt, c_st, core_st, false)
    }

    fn flush_ngen<C: Core>(
        &mut self,
        rt: &mut Rt<MetaHost<C>>,
        core_st: Ref<'_, StRef<CoreState>>,
    ) -> R<()> {
        if self.ngen_dirty {
            let new_idx = self.ngen_idx;
            core_st.modify(rt, |st| {
                let mut sm = st.into_mut();
                sm.update_ngen(|ng| {
                    let mut ngm = ng.into_mut();
                    ngm.set_idx(Obj::of_u64(new_idx));
                    ngm.into_obj()
                });
                (sm.into_obj(), ())
            })?;
            self.ngen_dirty = false;
        }
        Ok(())
    }

    fn reload_ngen<C: Core>(
        &mut self,
        rt: &Rt<MetaHost<C>>,
        core_st: Ref<'_, StRef<CoreState>>,
    ) -> bool {
        let Some((ngen_prefix, ngen_idx)) = core_st.with_value(rt, |st| {
            Some((st.ngen().name_prefix().to_owned(), st.ngen().idx().to_machine::<u64>()?))
        }) else {
            return false;
        };
        self.ngen_prefix = ngen_prefix;
        self.ngen_idx = ngen_idx;
        self.ngen_dirty = false;
        true
    }

    /// Core callbacks share the name generator without accessing the compiler's local declarations.
    pub(super) fn with_core<C: Core, T, E: From<lean_rt::interp::Trap>>(
        &mut self,
        rt: &mut Rt<MetaHost<C>>,
        core_st: Ref<'_, StRef<CoreState>>,
        overflow: E,
        f: impl FnOnce(&mut Rt<MetaHost<C>>) -> Result<T, E>,
    ) -> Result<T, E> {
        self.flush_ngen(rt, core_st)?;
        let result = f(rt);
        if !self.reload_ngen(rt, core_st) {
            return Err(overflow);
        }
        result
    }

    /// Advance the Core name generator for binders opened by a compiler MetaM computation.
    pub(super) fn advance_fvar_ids(&mut self, count: u64) {
        self.ngen_idx += count;
        self.ngen_dirty |= count != 0;
    }

    #[inline]
    pub(super) fn mk_fresh_fvar_id(&mut self) -> Obj<FVarId> {
        let id = Obj::<Name>::num(self.ngen_prefix.clone(), Obj::of_u64(self.ngen_idx));
        self.ngen_idx += 1;
        self.ngen_dirty = true;
        id
    }

    #[inline]
    pub(super) fn mk_fresh_binder_name(&mut self, prefix: Obj<Name>) -> Obj<Name> {
        let name = Obj::<Name>::num(prefix, Obj::of_u64(self.next_idx));
        self.next_idx += 1;
        self.next_idx_dirty = true;
        name
    }

    #[inline]
    pub(super) fn erased_expr<C: Core>(&mut self, rt: &mut Rt<MetaHost<C>>) -> R<Obj<Expr>> {
        if let Some(ref e) = self.erased_expr {
            return Ok(e.clone());
        }
        let e = terms::mk_const(rt, Obj::<Name>::of_str("lcErased"), Obj::list_of(std::iter::empty()))?;
        self.erased_expr = Some(e.clone());
        Ok(e)
    }

    #[inline]
    pub(super) fn any_expr<C: Core>(&mut self, rt: &mut Rt<MetaHost<C>>) -> R<Obj<Expr>> {
        if let Some(ref e) = self.any_expr {
            return Ok(e.clone());
        }
        let e = terms::mk_const(rt, Obj::<Name>::of_str("lcAny"), Obj::list_of(std::iter::empty()))?;
        self.any_expr = Some(e.clone());
        Ok(e)
    }

    #[inline]
    pub(super) fn nat_expr<C: Core>(&mut self, rt: &mut Rt<MetaHost<C>>) -> R<Obj<Expr>> {
        if let Some(ref e) = self.nat_expr {
            return Ok(e.clone());
        }
        let e = terms::mk_const(rt, Obj::<Name>::of_str("Nat"), Obj::list_of(std::iter::empty()))?;
        self.nat_expr = Some(e.clone());
        Ok(e)
    }

    #[inline]
    fn base(&self) -> Ref<'_, LcnfLCtx> {
        self.base_lctx.as_ref().expect("the overlay's local context outside a flush").borrow()
    }

    #[inline]
    pub(super) fn find_param(&self, fv: Ref<'_, FVarId>) -> Option<Ref<'_, LcnfParam>> {
        if !self.params.is_empty()
            && let Some(e) = self.params.get(fv)
        {
            return match e {
                OverlayEntry::Fresh(p) | OverlayEntry::Updated(p) => Some(p.borrow()),
                OverlayEntry::Erased => None,
            };
        }
        let lctx = self.base();
        let map = if IMPURE { lctx.params_impure() } else { lctx.params_pure() };
        if map.size().small() == Some(0) {
            return None;
        }
        fvar_hashmap_find(map, fv)
    }

    #[inline]
    pub(super) fn find_let(&self, fv: Ref<'_, FVarId>) -> Option<Ref<'_, LcnfLetDecl>> {
        self.find_let_hashed(lean_rt::name::hash(fv), fv)
    }

    #[inline]
    fn find_let_hashed(&self, h: u64, fv: Ref<'_, FVarId>) -> Option<Ref<'_, LcnfLetDecl>> {
        if !self.lets.is_empty()
            && let Some(e) = self.lets.get_hashed(h, fv)
        {
            return match e {
                OverlayEntry::Fresh(d) | OverlayEntry::Updated(d) => Some(d.borrow()),
                OverlayEntry::Erased => None,
            };
        }
        let lctx = self.base();
        let map = if IMPURE { lctx.let_decls_impure() } else { lctx.let_decls_pure() };
        if map.size().small() == Some(0) {
            return None;
        }
        fvar_hashmap_find(map, fv)
    }

    #[inline]
    fn find_fun_raw_hashed(&self, h: u64, fv: Ref<'_, FVarId>) -> Option<Ref<'_, LcnfFunDecl>> {
        if !self.funs.is_empty()
            && let Some(e) = self.funs.get_hashed(h, fv)
        {
            return match e {
                OverlayEntry::Fresh(d) | OverlayEntry::Updated(d) => Some(d.borrow()),
                OverlayEntry::Erased => None,
            };
        }
        let lctx = self.base();
        let map = if IMPURE { lctx.fun_decls_impure() } else { lctx.fun_decls_pure() };
        if map.size().small() == Some(0) {
            return None;
        }
        fvar_hashmap_find(map, fv)
    }

    #[inline]
    fn blooms(&self) -> (FVarBloom, FVarBloom) {
        let (bf, bl) = match self.base_blooms.get() {
            Some(b) => b,
            None => {
                let b = compute_base_blooms::<IMPURE>(self.base());
                self.base_blooms.set(Some(b));
                b
            }
        };
        (bf.union(self.overlay_fun_bloom), bl.union(self.overlay_let_alias_bloom))
    }

    #[inline]
    pub(super) fn find_fun(&self, fv: Ref<'_, FVarId>) -> Option<Ref<'_, LcnfFunDecl>> {
        let (fun_bloom, _) = self.blooms();
        let h = lean_rt::name::hash(fv);
        if !fun_bloom.may_contain(h) {
            return None;
        }
        self.find_fun_raw_hashed(h, fv)
    }

    #[inline]
    fn find_fun_decl_prime_id<'s>(&'s self, mut fv: Ref<'s, FVarId>) -> Option<Ref<'s, FVarId>> {
        let (fun_bloom, let_alias_bloom) = self.blooms();
        if fun_bloom.is_zero() {
            return None;
        }
        loop {
            let h = lean_rt::name::hash(fv);
            if fun_bloom.may_contain(h)
                && let Some(fd) = self.find_fun_raw_hashed(h, fv)
            {
                return Some(fd.fvar_id());
            }
            if !let_alias_bloom.may_contain(h) {
                return None;
            }
            if let Some(ld) = self.find_let_hashed(h, fv) {
                if let LcnfLetValueView::Fvar(f) = ld.value().view()
                    && f.args().len() == 0
                {
                    fv = f.fvar_id();
                    continue;
                }
            }
            return None;
        }
    }

    fn find_fun_decl_prime<'s>(&'s self, mut fv: Ref<'s, FVarId>) -> Option<Obj<LcnfFunDecl>> {
        let (fun_bloom, let_alias_bloom) = self.blooms();
        if fun_bloom.is_zero() {
            return None;
        }
        loop {
            let h = lean_rt::name::hash(fv);
            if fun_bloom.may_contain(h)
                && let Some(fd) = self.find_fun_raw_hashed(h, fv)
            {
                return Some(fd.to_owned());
            }
            if !let_alias_bloom.may_contain(h) {
                return None;
            }
            if let Some(ld) = self.find_let_hashed(h, fv) {
                if let LcnfLetValueView::Fvar(f) = ld.value().view()
                    && f.args().len() == 0
                {
                    fv = f.fvar_id();
                    continue;
                }
            }
            return None;
        }
    }

    #[inline]
    pub(super) fn get_type(&self, fv: Ref<'_, FVarId>) -> Option<Obj<Expr>> {
        if let Some(d) = self.find_let(fv) {
            return Some(d.type_().to_owned());
        }
        if let Some(p) = self.find_param(fv) {
            return Some(p.type_().to_owned());
        }
        if let Some(f) = self.find_fun(fv) {
            return Some(f.type_().to_owned());
        }
        None
    }

    #[inline]
    pub(super) fn get_binder_name(&self, fv: Ref<'_, FVarId>) -> Option<Obj<Name>> {
        if let Some(d) = self.find_let(fv) {
            return Some(d.binder_name().to_owned());
        }
        if let Some(p) = self.find_param(fv) {
            return Some(p.binder_name().to_owned());
        }
        if let Some(f) = self.find_fun(fv) {
            return Some(f.binder_name().to_owned());
        }
        None
    }

    #[inline]
    pub(super) fn add_param_fresh(&mut self, p: Obj<LcnfParam>) {
        let fv = p.borrow().fvar_id().to_owned();
        self.params.insert(fv, OverlayEntry::Fresh(p));
    }

    #[inline]
    pub(super) fn add_param_update(&mut self, p: Obj<LcnfParam>) {
        let fv = p.borrow().fvar_id().to_owned();
        self.params.upsert_overlay(fv, p);
    }

    #[inline]
    pub(super) fn add_let_fresh(&mut self, d: Obj<LcnfLetDecl>) {
        let fv = {
            let dr = d.borrow();
            let fvr = dr.fvar_id();
            if let LcnfLetValueView::Fvar(f) = dr.value().view()
                && f.args().len() == 0
            {
                self.overlay_let_alias_bloom.insert(fvr);
            }
            fvr.to_owned()
        };
        self.lets.insert(fv, OverlayEntry::Fresh(d));
    }

    #[inline]
    pub(super) fn add_let_update(&mut self, d: Obj<LcnfLetDecl>) {
        let fv = {
            let dr = d.borrow();
            let fvr = dr.fvar_id();
            if let LcnfLetValueView::Fvar(f) = dr.value().view()
                && f.args().len() == 0
            {
                self.overlay_let_alias_bloom.insert(fvr);
            }
            fvr.to_owned()
        };
        self.lets.upsert_overlay(fv, d);
    }

    #[inline]
    pub(super) fn add_fun_fresh(&mut self, d: Obj<LcnfFunDecl>) {
        let fv = d.borrow().fvar_id().to_owned();
        self.overlay_fun_bloom.insert(fv.borrow());
        self.funs.insert(fv, OverlayEntry::Fresh(d));
    }

    #[inline]
    pub(super) fn add_fun_update(&mut self, d: Obj<LcnfFunDecl>) {
        let fv = d.borrow().fvar_id().to_owned();
        self.overlay_fun_bloom.insert(fv.borrow());
        self.funs.upsert_overlay(fv, d);
    }

    #[inline]
    pub(super) fn erase_param_id(&mut self, fv: Ref<'_, FVarId>) {
        self.params.erase_overlay(fv);
    }

    #[inline]
    pub(super) fn erase_let_id(&mut self, fv: Ref<'_, FVarId>) {
        self.lets.erase_overlay(fv);
    }

    #[inline]
    fn erase_fun_id(&mut self, fv: Ref<'_, FVarId>) {
        self.funs.erase_overlay(fv);
    }

    fn erase_params(&mut self, ps: Ref<'_, Array<LcnfParam>>) {
        for p in ps.iter() {
            self.erase_param_id(p.fvar_id());
        }
    }

    pub(super) fn erase_fun_decl(&mut self, d: Ref<'_, LcnfFunDecl>, recursive: bool) {
        self.erase_fun_id(d.fvar_id());
        if recursive {
            self.erase_params(d.params());
            self.erase_code(d.value());
        }
    }

    pub(super) fn erase_code(&mut self, root: Ref<'_, LcnfCode>) {
        let mut stack: SmallVec<[Ref<'_, LcnfCode>; 16]> = SmallVec::new();
        let mut cur = root;
        loop {
            match cur.view() {
                LcnfCodeView::Let(c) => {
                    self.erase_let_id(c.decl().fvar_id());
                    cur = c.k();
                    continue;
                }
                LcnfCodeView::Fun(c) => {
                    let fd = c.decl();
                    self.erase_params(fd.params());
                    self.erase_fun_id(fd.fvar_id());
                    stack.push(c.k());
                    cur = fd.value();
                    continue;
                }
                LcnfCodeView::Jp(c) => {
                    let fd = c.decl();
                    self.erase_params(fd.params());
                    self.erase_fun_id(fd.fvar_id());
                    stack.push(c.k());
                    cur = fd.value();
                    continue;
                }
                LcnfCodeView::Cases(c) => {
                    let alts = c.cases().alts();
                    for i in (0..alts.len()).rev() {
                        match alts.get(i).unwrap().view() {
                            LcnfAltView::Alt(a) => {
                                self.erase_params(a.params());
                                stack.push(a.code());
                            }
                            LcnfAltView::Default(a) => stack.push(a.code()),
                            LcnfAltView::CtorAlt(a) => stack.push(a.code()),
                        }
                    }
                }
                _ => {}
            }
            let Some(next) = stack.pop() else { break };
            cur = next;
        }
    }

    fn mk_let_decl_erased<C: Core>(&mut self, rt: &mut Rt<MetaHost<C>>) -> R<Obj<LcnfLetDecl>> {
        let fv = self.mk_fresh_fvar_id();
        let bn = self.mk_fresh_binder_name(self.name_x.clone());
        let ty = self.erased_expr(rt)?;
        let decl = Obj::<LcnfLetDecl>::new(fv, bn, ty, Obj::<LcnfLetValue>::erased());
        self.add_let_fresh(decl.clone());
        Ok(decl)
    }

    fn mk_return_erased<C: Core>(&mut self, rt: &mut Rt<MetaHost<C>>) -> R<Obj<LcnfCode>> {
        let decl = self.mk_let_decl_erased(rt)?;
        let fv = decl.borrow().fvar_id().to_owned();
        Ok(Obj::<LcnfCode>::let_(decl, Obj::<LcnfCode>::return_(fv)))
    }

    pub(super) fn mk_aux_param(&mut self, ty: Obj<Expr>, borrow: bool) -> Obj<LcnfParam> {
        let fv = self.mk_fresh_fvar_id();
        let bn = self.mk_fresh_binder_name(self.name_y.clone());
        let p = Obj::<LcnfParam>::new(fv, bn, ty, borrow);
        self.add_param_fresh(p.clone());
        p
    }

    pub(super) fn mk_param(&mut self, bn: Obj<Name>, ty: Obj<Expr>, borrow: bool) -> Obj<LcnfParam> {
        let fv = self.mk_fresh_fvar_id();
        let bn = if matches!(bn.borrow().view(), NameView::Anonymous) {
            self.mk_fresh_binder_name(self.name_y.clone())
        } else {
            bn
        };
        let p = Obj::<LcnfParam>::new(fv, bn, ty, borrow);
        self.add_param_fresh(p.clone());
        p
    }

    pub(super) fn mk_fresh_x_name(&mut self) -> Obj<Name> {
        self.mk_fresh_binder_name(self.name_x.clone())
    }

    pub(super) fn code_infer_type_lean<C: Core>(
        &mut self,
        rt: &mut Rt<MetaHost<C>>,
        mut code: Ref<'_, LcnfCode>,
    ) -> R<Option<Obj<Expr>>> {
        loop {
            match code.view() {
                LcnfCodeView::Let(c) => code = c.k(),
                LcnfCodeView::Fun(c) => code = c.k(),
                LcnfCodeView::Jp(c) => code = c.k(),
                LcnfCodeView::Return(r) => return Ok(self.get_type(r.fvar_id())),
                LcnfCodeView::Jmp(j) => {
                    let Some(mut f_ty) = self.get_type(j.fvar_id()) else {
                        return Ok(None);
                    };
                    let args: SmallVec<[Obj<LcnfArg>; 8]> = j.args().iter().map(|a| a.to_owned()).collect();
                    let mut start = 0usize;
                    for i in 0..args.len() {
                        f_ty = terms::head_beta(rt, f_ty)?;
                        if let ExprView::ForallE(f) = f_ty.borrow().view(rt)? {
                            f_ty = f.body(rt)?.to_owned();
                        } else {
                            if start < i {
                                let mut exprs: SmallVec<[Obj<Expr>; 8]> = SmallVec::with_capacity(i - start);
                                for a in &args[start..i] {
                                    exprs.push(match a.borrow().view() {
                                        LcnfArgView::Erased => self.erased_expr(rt)?,
                                        LcnfArgView::Type(t) => t.expr().to_owned(),
                                        LcnfArgView::Fvar(f) => terms::constructors::mk_fvar(f.fvar_id().to_owned()),
                                    });
                                }
                                let refs: SmallVec<[Ref<'_, Expr>; 8]> = exprs.iter().map(|x| x.borrow()).collect();
                                f_ty = terms::instantiate(rt, f_ty.borrow(), 0, &refs, true)?;
                            }
                            f_ty = terms::head_beta(rt, f_ty)?;
                            if let ExprView::ForallE(f) = f_ty.borrow().view(rt)? {
                                start = i;
                                f_ty = f.body(rt)?.to_owned();
                            } else {
                                return Ok(Some(self.any_expr(rt)?));
                            }
                        }
                    }
                    if start < args.len() {
                        let mut exprs: SmallVec<[Obj<Expr>; 8]> = SmallVec::with_capacity(args.len() - start);
                        for a in &args[start..] {
                            exprs.push(match a.borrow().view() {
                                LcnfArgView::Erased => self.erased_expr(rt)?,
                                LcnfArgView::Type(t) => t.expr().to_owned(),
                                LcnfArgView::Fvar(f) => terms::constructors::mk_fvar(f.fvar_id().to_owned()),
                            });
                        }
                        let refs: SmallVec<[Ref<'_, Expr>; 8]> = exprs.iter().map(|x| x.borrow()).collect();
                        f_ty = terms::instantiate(rt, f_ty.borrow(), 0, &refs, true)?;
                    }
                    return Ok(Some(terms::head_beta(rt, f_ty)?));
                }
                LcnfCodeView::Unreach(u) => return Ok(Some(u.type_().to_owned())),
                LcnfCodeView::Cases(c) => return Ok(Some(c.cases().result_type().to_owned())),
                _ => return Ok(None),
            }
        }
    }

    pub(super) fn mk_let_decl(&mut self, bn: Obj<Name>, ty: Obj<Expr>, val: Obj<LcnfLetValue>) -> Obj<LcnfLetDecl> {
        let fv = self.mk_fresh_fvar_id();
        let bn = if matches!(bn.borrow().view(), NameView::Anonymous) {
            self.mk_fresh_binder_name(self.name_x.clone())
        } else {
            bn
        };
        let d = Obj::<LcnfLetDecl>::new(fv, bn, ty, val);
        self.add_let_fresh(d.clone());
        d
    }

    pub(super) fn mk_fun_decl(
        &mut self,
        bn: Obj<Name>,
        ty: Obj<Expr>,
        params: Obj<Array<LcnfParam>>,
        val: Obj<LcnfCode>,
    ) -> Obj<LcnfFunDecl> {
        let fv = self.mk_fresh_fvar_id();
        let bn = if matches!(bn.borrow().view(), NameView::Anonymous) {
            self.mk_fresh_binder_name(self.name_f.clone())
        } else {
            bn
        };
        let d = Obj::<LcnfFunDecl>::new(fv, bn, params, ty, val);
        self.add_fun_fresh(d.clone());
        d
    }
}

// ---------------------------------------------------------------------------
// Small pure helpers matching Lean's LCNF definitions
// ---------------------------------------------------------------------------

fn is_marked_borrowed_lean<C: Core>(rt: &mut Rt<MetaHost<C>>, e: Ref<'_, Expr>) -> R<bool> {
    if let ExprView::Mdata(m) = e.view(rt)? {
        let mut cur = m.data(rt)?;
        while let Some((pair, tail)) = cur.uncons() {
            if let NameView::Str(k) = pair.fst().view()
                && k.pre().is_scalar()
                && k.str().bytes() == b"borrowed"
            {
                return Ok(matches!(pair.snd().view(), lean_rt::views::DataValueView::OfBool(b) if b.v()));
            }
            cur = tail;
        }
    }
    Ok(false)
}

fn name_is_internal(mut n: Ref<'_, Name>) -> bool {
    loop {
        match n.view() {
            NameView::Anonymous => return false,
            NameView::Num(x) => n = x.pre(),
            NameView::Str(x) => {
                if x.str().bytes().first() == Some(&b'_') {
                    return true;
                }
                n = x.pre();
            }
        }
    }
}

fn name_hashmap_contains(map: Ref<'_, HashMapRaw<Name, Any>>, name: Ref<'_, Name>) -> bool {
    let buckets = map.buckets();
    let len = buckets.len();
    if len == 0 {
        return false;
    }
    let hash = name.hash();
    let fold = hash ^ (hash >> 32);
    let idx = ((fold ^ (fold >> 16)) as usize) & (len - 1);
    let mut list = buckets.get(idx).expect("a bucket of the hash");
    while let AssocListView::Cons(c) = list.view() {
        if c.key().same(name) || lean_rt::name::eq(c.key(), name) {
            return true;
        }
        list = c.tail();
    }
    false
}

pub(super) fn smap_contains_name(smap: Ref<'_, SMap<Name, Any>>, name: Ref<'_, Name>) -> bool {
    if name_hashmap_contains(smap.field1(), name) {
        return true;
    }
    if !smap.field0() {
        return phm::name_value(smap.field2(), name).is_some();
    }
    false
}

fn one_exit_point_quick(mut code: Ref<'_, LcnfCode>) -> bool {
    loop {
        match code.view() {
            LcnfCodeView::Let(c) => code = c.k(),
            LcnfCodeView::Fun(c) => code = c.k(),
            LcnfCodeView::Cases(c) => {
                let alts = c.cases().alts();
                if alts.len() != 1 {
                    return false;
                }
                code = match alts.get(0).unwrap().view() {
                    LcnfAltView::Alt(a) => a.code(),
                    LcnfAltView::Default(a) => a.code(),
                    LcnfAltView::CtorAlt(a) => a.code(),
                };
            }
            LcnfCodeView::Return(_) => return true,
            _ => return false,
        }
    }
}

fn alt_code<'b>(alt: Ref<'b, LcnfAlt>) -> Ref<'b, LcnfCode> {
    match alt.view() {
        LcnfAltView::Alt(a) => a.code(),
        LcnfAltView::Default(a) => a.code(),
        LcnfAltView::CtorAlt(a) => a.code(),
    }
}

fn code_is_return_of(code: Ref<'_, LcnfCode>, fv: Ref<'_, FVarId>) -> bool {
    match code.view() {
        LcnfCodeView::Return(r) => r.fvar_id().same(fv) || lean_rt::name::eq(r.fvar_id(), fv),
        _ => false,
    }
}

pub(super) fn get_arrow_arity<C: Core>(rt: &mut Rt<MetaHost<C>>, mut ty: Obj<Expr>) -> R<usize> {
    let mut arity = 0;
    loop {
        if matches!(ty.borrow().view(rt)?, ExprView::App(_)) {
            ty = lean_rt::calls::head_beta(rt, ty)?;
        }
        let ExprView::ForallE(binder) = ty.borrow().view(rt)? else { return Ok(arity) };
        ty = binder.body(rt)?.to_owned();
        arity += 1;
    }
}

fn is_jp_cases_candidate(code: Ref<'_, LcnfCode>, small_threshold: u64) -> bool {
    let mut stack: SmallVec<[Ref<'_, LcnfCode>; 16]> = SmallVec::new();
    let mut cur = code;
    loop {
        match cur.view() {
            LcnfCodeView::Let(c) => {
                cur = c.k();
                continue;
            }
            LcnfCodeView::Fun(c) => {
                stack.push(c.k());
                cur = c.decl().value();
                continue;
            }
            LcnfCodeView::Jp(c) => {
                let fd = c.decl();
                let params = fd.params();
                if params.len() > 0 {
                    let mut pcur = fd.value();
                    let mut prefix = 0u64;
                    while prefix <= small_threshold {
                        match pcur.view() {
                            LcnfCodeView::Let(x) => {
                                prefix += 1;
                                pcur = x.k();
                            }
                            LcnfCodeView::Cases(cs) => {
                                let discr = cs.cases().discr();
                                if params
                                    .iter()
                                    .any(|p| p.fvar_id().same(discr) || lean_rt::name::eq(p.fvar_id(), discr))
                                {
                                    return true;
                                }
                                break;
                            }
                            _ => break,
                        }
                    }
                }
                stack.push(c.k());
                cur = fd.value();
                continue;
            }
            LcnfCodeView::Cases(c) => {
                let alts = c.cases().alts();
                for i in 0..alts.len() {
                    let k = match alts.get(i).unwrap().view() {
                        LcnfAltView::Alt(a) => a.code(),
                        LcnfAltView::Default(a) => a.code(),
                        LcnfAltView::CtorAlt(a) => a.code(),
                    };
                    stack.push(k);
                }
            }
            _ => {}
        }
        let Some(next) = stack.pop() else { return false };
        cur = next;
    }
}

fn let_value_to_expr<C: Core>(rt: &mut Rt<MetaHost<C>>, v: Ref<'_, LcnfLetValue>) -> R<Option<Obj<Expr>>> {
    let LcnfLetValueView::Const(c) = v.view() else {
        return Ok(None);
    };
    let mut e = terms::mk_const(rt, c.decl_name().to_owned(), c.us().to_owned())?;
    let mut erased_cache: Option<Obj<Expr>> = None;
    for a in c.args().iter() {
        let ae = match a.view() {
            LcnfArgView::Erased => {
                if erased_cache.is_none() {
                    erased_cache = Some(terms::mk_const(
                        rt,
                        Obj::<Name>::of_str("lcErased"),
                        Obj::list_of(std::iter::empty()),
                    )?);
                }
                erased_cache.as_ref().unwrap().clone()
            }
            LcnfArgView::Fvar(f) => terms::mk_fvar(f.fvar_id().to_owned()),
            LcnfArgView::Type(t) => t.expr().to_owned(),
        };
        e = terms::mk_app(rt, e, ae)?;
    }
    Ok(Some(e))
}

fn arg_to_let_value(arg: Ref<'_, LcnfArg>) -> Obj<LcnfLetValue> {
    match arg.view() {
        LcnfArgView::Fvar(f) => Obj::<LcnfLetValue>::fvar(f.fvar_id().to_owned(), Obj::array_of(std::iter::empty())),
        LcnfArgView::Erased | LcnfArgView::Type(_) => Obj::<LcnfLetValue>::erased(),
    }
}

fn expr_get_app_fn_and_args<C: Core>(
    rt: &mut Rt<MetaHost<C>>,
    mut e: Ref<'_, Expr>,
) -> R<(Obj<Expr>, SmallVec<[Obj<Expr>; 8]>)> {
    let mut args: SmallVec<[Obj<Expr>; 8]> = SmallVec::new();
    while let ExprView::App(a) = e.view(rt)? {
        args.push(a.arg(rt)?.to_owned());
        e = a.fn_(rt)?;
    }
    args.reverse();
    Ok((e.to_owned(), args))
}

// ---------------------------------------------------------------------------
// Alpha equivalence (`Lean.Compiler.LCNF.Code.alphaEqv`) for `addDefaultAlt`
// ---------------------------------------------------------------------------

struct AlphaEqvCtx {
    map: FVarMap<Obj<FVarId>>,
}

impl AlphaEqvCtx {
    fn new() -> Self {
        Self { map: FVarMap::new() }
    }

    #[inline]
    fn eqv_fvar(&self, a: Ref<'_, FVarId>, b: Ref<'_, FVarId>) -> bool {
        let mapped = self.map.get(b).map_or(b, |v| v.borrow());
        a.same(mapped) || lean_rt::name::eq(a, mapped)
    }

    fn eqv_type<C: Core>(&self, rt: &mut Rt<MetaHost<C>>, e1: Ref<'_, Expr>, e2: Ref<'_, Expr>) -> R<bool> {
        if self.map.is_empty() && e1.same(e2) {
            return Ok(true);
        }
        let v1 = e1.view(rt)?;
        let v2 = e2.view(rt)?;
        match (v1, v2) {
            (ExprView::App(a1), ExprView::App(a2)) => {
                let x1 = a1.arg(rt)?;
                let x2 = a2.arg(rt)?;
                if !self.eqv_type(rt, x1, x2)? {
                    return Ok(false);
                }
                let f1 = a1.fn_(rt)?;
                let f2 = a2.fn_(rt)?;
                self.eqv_type(rt, f1, f2)
            }
            (ExprView::Fvar(f1), ExprView::Fvar(f2)) => {
                let id1 = f1.fvar_id(rt)?;
                let id2 = f2.fvar_id(rt)?;
                Ok(self.eqv_fvar(id1, id2))
            }
            (ExprView::ForallE(f1), ExprView::ForallE(f2)) => {
                let d1 = f1.binder_type(rt)?;
                let d2 = f2.binder_type(rt)?;
                if !self.eqv_type(rt, d1, d2)? {
                    return Ok(false);
                }
                let b1 = f1.body(rt)?;
                let b2 = f2.body(rt)?;
                self.eqv_type(rt, b1, b2)
            }
            _ => terms::expr_eq(rt, e1, e2, false),
        }
    }

    fn eqv_arg<C: Core>(&self, rt: &mut Rt<MetaHost<C>>, a1: Ref<'_, LcnfArg>, a2: Ref<'_, LcnfArg>) -> R<bool> {
        match (a1.view(), a2.view()) {
            (LcnfArgView::Erased, LcnfArgView::Erased) => Ok(true),
            (LcnfArgView::Fvar(f1), LcnfArgView::Fvar(f2)) => Ok(self.eqv_fvar(f1.fvar_id(), f2.fvar_id())),
            (LcnfArgView::Type(t1), LcnfArgView::Type(t2)) => self.eqv_type(rt, t1.expr(), t2.expr()),
            _ => Ok(false),
        }
    }

    fn eqv_args<C: Core>(
        &self,
        rt: &mut Rt<MetaHost<C>>,
        as1: Ref<'_, Array<LcnfArg>>,
        as2: Ref<'_, Array<LcnfArg>>,
    ) -> R<bool> {
        if as1.len() != as2.len() {
            return Ok(false);
        }
        for i in 0..as1.len() {
            if !self.eqv_arg(rt, as1.get(i).unwrap(), as2.get(i).unwrap())? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    fn eqv_let_value<C: Core>(
        &self,
        rt: &mut Rt<MetaHost<C>>,
        v1: Ref<'_, LcnfLetValue>,
        v2: Ref<'_, LcnfLetValue>,
    ) -> R<bool> {
        match (v1.view(), v2.view()) {
            (LcnfLetValueView::Erased, LcnfLetValueView::Erased) => Ok(true),
            (LcnfLetValueView::Lit(l1), LcnfLetValueView::Lit(l2)) => {
                Ok(match (l1.value().view(), l2.value().view()) {
                    (LcnfLitValueView::Nat(a), LcnfLitValueView::Nat(b)) => a.val().eq(b.val()),
                    (LcnfLitValueView::Str(a), LcnfLitValueView::Str(b)) => a.val().bytes() == b.val().bytes(),
                    (LcnfLitValueView::Uint8(a), LcnfLitValueView::Uint8(b)) => a.val() == b.val(),
                    (LcnfLitValueView::Uint16(a), LcnfLitValueView::Uint16(b)) => a.val() == b.val(),
                    (LcnfLitValueView::Uint32(a), LcnfLitValueView::Uint32(b)) => a.val() == b.val(),
                    (LcnfLitValueView::Uint64(a), LcnfLitValueView::Uint64(b)) => a.val() == b.val(),
                    (LcnfLitValueView::Usize(a), LcnfLitValueView::Usize(b)) => a.val() == b.val(),
                    _ => false,
                })
            }
            (LcnfLetValueView::Proj(p1), LcnfLetValueView::Proj(p2)) => {
                Ok((p1.type_name().same(p2.type_name()) || lean_rt::name::eq(p1.type_name(), p2.type_name()))
                    && p1.idx().eq(p2.idx())
                    && self.eqv_fvar(p1.struct_(), p2.struct_()))
            }
            (LcnfLetValueView::Const(c1), LcnfLetValueView::Const(c2)) => {
                Ok((c1.decl_name().same(c2.decl_name()) || lean_rt::name::eq(c1.decl_name(), c2.decl_name()))
                    && terms::levels_eq(rt, c1.us(), c2.us())?
                    && self.eqv_args(rt, c1.args(), c2.args())?)
            }
            (LcnfLetValueView::Fvar(f1), LcnfLetValueView::Fvar(f2)) => {
                Ok(self.eqv_fvar(f1.fvar_id(), f2.fvar_id()) && self.eqv_args(rt, f1.args(), f2.args())?)
            }
            _ => Ok(false),
        }
    }

    fn with_params<C: Core>(
        &mut self,
        rt: &mut Rt<MetaHost<C>>,
        ps1: Ref<'_, Array<LcnfParam>>,
        ps2: Ref<'_, Array<LcnfParam>>,
        f: impl FnOnce(&mut Self, &mut Rt<MetaHost<C>>) -> R<bool>,
    ) -> R<bool> {
        if ps1.len() != ps2.len() {
            return Ok(false);
        }
        let mut saved: SmallVec<[(Obj<FVarId>, Option<Obj<FVarId>>); 8]> = SmallVec::with_capacity(ps1.len());
        for i in 0..ps1.len() {
            let p1 = ps1.get(i).unwrap();
            let p2 = ps2.get(i).unwrap();
            if !self.eqv_type(rt, p1.type_(), p2.type_())? {
                for (k, prev) in saved.into_iter().rev() {
                    if let Some(v) = prev {
                        self.map.insert(k, v);
                    } else {
                        self.map.remove(k.borrow());
                    }
                }
                return Ok(false);
            }
            let k = p2.fvar_id().to_owned();
            let prev = self.map.insert(k.clone(), p1.fvar_id().to_owned());
            saved.push((k, prev));
        }
        let ok = f(self, rt)?;
        for (k, prev) in saved.into_iter().rev() {
            if let Some(v) = prev {
                self.map.insert(k, v);
            } else {
                self.map.remove(k.borrow());
            }
        }
        Ok(ok)
    }

    fn eqv_alts<C: Core>(
        &mut self,
        rt: &mut Rt<MetaHost<C>>,
        alts1: Ref<'_, Array<LcnfAlt>>,
        alts2: Ref<'_, Array<LcnfAlt>>,
    ) -> R<bool> {
        if alts1.len() != alts2.len() {
            return Ok(false);
        }
        let mut a1: SmallVec<[Ref<'_, LcnfAlt>; 8]> = alts1.iter().collect();
        let mut a2: SmallVec<[Ref<'_, LcnfAlt>; 8]> = alts2.iter().collect();
        let cmp = |x: &Ref<'_, LcnfAlt>, y: &Ref<'_, LcnfAlt>| -> std::cmp::Ordering {
            match (x.view(), y.view()) {
                (LcnfAltView::Alt(_), LcnfAltView::Default(_)) => std::cmp::Ordering::Less,
                (LcnfAltView::Default(_), LcnfAltView::Alt(_)) => std::cmp::Ordering::Greater,
                (LcnfAltView::Alt(u), LcnfAltView::Alt(v)) => name_cmp(u.ctor_name(), v.ctor_name()),
                _ => std::cmp::Ordering::Equal,
            }
        };
        a1.sort_by(cmp);
        a2.sort_by(cmp);
        for (x, y) in a1.into_iter().zip(a2.into_iter()) {
            match (x.view(), y.view()) {
                (LcnfAltView::Default(u), LcnfAltView::Default(v)) => {
                    if !self.eqv_code(rt, u.code(), v.code())? {
                        return Ok(false);
                    }
                }
                (LcnfAltView::Alt(u), LcnfAltView::Alt(v)) => {
                    if !(u.ctor_name().same(v.ctor_name()) || lean_rt::name::eq(u.ctor_name(), v.ctor_name())) {
                        return Ok(false);
                    }
                    if !self.with_params(rt, u.params(), v.params(), |s, rt| s.eqv_code(rt, u.code(), v.code()))? {
                        return Ok(false);
                    }
                }
                _ => return Ok(false),
            }
        }
        Ok(true)
    }

    fn eqv_code<C: Core>(
        &mut self,
        rt: &mut Rt<MetaHost<C>>,
        c1: Ref<'_, LcnfCode>,
        c2: Ref<'_, LcnfCode>,
    ) -> R<bool> {
        match (c1.view(), c2.view()) {
            (LcnfCodeView::Let(a), LcnfCodeView::Let(b)) => {
                let d1 = a.decl();
                let d2 = b.decl();
                if !self.eqv_type(rt, d1.type_(), d2.type_())?
                    || !self.eqv_let_value(rt, d1.value(), d2.value())?
                {
                    return Ok(false);
                }
                let k = d2.fvar_id().to_owned();
                let prev = self.map.insert(k.clone(), d1.fvar_id().to_owned());
                let ok = self.eqv_code(rt, a.k(), b.k())?;
                if let Some(v) = prev {
                    self.map.insert(k, v);
                } else {
                    self.map.remove(k.borrow());
                }
                Ok(ok)
            }
            (LcnfCodeView::Fun(a), LcnfCodeView::Fun(b)) => {
                let d1 = a.decl();
                let d2 = b.decl();
                if !self.eqv_type(rt, d1.type_(), d2.type_())? {
                    return Ok(false);
                }
                if !self.with_params(rt, d1.params(), d2.params(), |s, rt| s.eqv_code(rt, d1.value(), d2.value()))? {
                    return Ok(false);
                }
                let k = d2.fvar_id().to_owned();
                let prev = self.map.insert(k.clone(), d1.fvar_id().to_owned());
                let ok = self.eqv_code(rt, a.k(), b.k())?;
                if let Some(v) = prev {
                    self.map.insert(k, v);
                } else {
                    self.map.remove(k.borrow());
                }
                Ok(ok)
            }
            (LcnfCodeView::Jp(a), LcnfCodeView::Jp(b)) => {
                let d1 = a.decl();
                let d2 = b.decl();
                if !self.eqv_type(rt, d1.type_(), d2.type_())? {
                    return Ok(false);
                }
                if !self.with_params(rt, d1.params(), d2.params(), |s, rt| s.eqv_code(rt, d1.value(), d2.value()))? {
                    return Ok(false);
                }
                let k = d2.fvar_id().to_owned();
                let prev = self.map.insert(k.clone(), d1.fvar_id().to_owned());
                let ok = self.eqv_code(rt, a.k(), b.k())?;
                if let Some(v) = prev {
                    self.map.insert(k, v);
                } else {
                    self.map.remove(k.borrow());
                }
                Ok(ok)
            }
            (LcnfCodeView::Cases(a), LcnfCodeView::Cases(b)) => {
                let cs1 = a.cases();
                let cs2 = b.cases();
                if !(cs1.type_name().same(cs2.type_name()) || lean_rt::name::eq(cs1.type_name(), cs2.type_name()))
                    || !self.eqv_fvar(cs1.discr(), cs2.discr())
                    || !self.eqv_type(rt, cs1.result_type(), cs2.result_type())?
                {
                    return Ok(false);
                }
                self.eqv_alts(rt, cs1.alts(), cs2.alts())
            }
            (LcnfCodeView::Jmp(a), LcnfCodeView::Jmp(b)) => {
                Ok(self.eqv_fvar(a.fvar_id(), b.fvar_id()) && self.eqv_args(rt, a.args(), b.args())?)
            }
            (LcnfCodeView::Return(a), LcnfCodeView::Return(b)) => Ok(self.eqv_fvar(a.fvar_id(), b.fvar_id())),
            (LcnfCodeView::Unreach(a), LcnfCodeView::Unreach(b)) => self.eqv_type(rt, a.type_(), b.type_()),
            _ => Ok(false),
        }
    }
}

fn name_cmp(a: Ref<'_, Name>, b: Ref<'_, Name>) -> std::cmp::Ordering {
    if a.same(b) {
        return std::cmp::Ordering::Equal;
    }
    match (a.view(), b.view()) {
        (NameView::Anonymous, NameView::Anonymous) => std::cmp::Ordering::Equal,
        (NameView::Anonymous, _) => std::cmp::Ordering::Less,
        (_, NameView::Anonymous) => std::cmp::Ordering::Greater,
        (NameView::Num(x), NameView::Num(y)) => {
            name_cmp(x.pre(), y.pre()).then_with(|| nat_cmp(x.i(), y.i()))
        }
        (NameView::Num(_), NameView::Str(_)) => std::cmp::Ordering::Less,
        (NameView::Str(_), NameView::Num(_)) => std::cmp::Ordering::Greater,
        (NameView::Str(x), NameView::Str(y)) => {
            name_cmp(x.pre(), y.pre()).then_with(|| x.str().bytes().cmp(y.str().bytes()))
        }
    }
}

fn nat_cmp(a: Ref<'_, Nat>, b: Ref<'_, Nat>) -> std::cmp::Ordering {
    if a.eq(b) {
        std::cmp::Ordering::Equal
    } else if a.lt(b) {
        std::cmp::Ordering::Less
    } else {
        std::cmp::Ordering::Greater
    }
}

fn code_alpha_eqv<C: Core>(rt: &mut Rt<MetaHost<C>>, c1: Ref<'_, LcnfCode>, c2: Ref<'_, LcnfCode>) -> R<bool> {
    if c1.same(c2) {
        return Ok(true);
    }
    let mut ctx = AlphaEqvCtx::new();
    ctx.eqv_code(rt, c1, c2)
}

// ---------------------------------------------------------------------------
// Core Simp engine
// ---------------------------------------------------------------------------

#[derive(Clone, Copy, PartialEq, Eq)]
enum FunDeclInfo {
    Once,
    Many,
    MustInline,
}

#[derive(Clone)]
enum RustCtorInfo {
    Ctor {
        val: Obj<ConstructorVal>,
        num_params: usize,
        args: Obj<Array<LcnfArg>>,
    },
    NatVal(Obj<Nat>),
}

impl RustCtorInfo {
    fn ctor_name(&self) -> Obj<Name> {
        match self {
            RustCtorInfo::Ctor { val, .. } => val.borrow().to_constant_val().name().to_owned(),
            RustCtorInfo::NatVal(n) => {
                if n.borrow().to_machine::<u64>() == Some(0) {
                    Obj::<Name>::str(Obj::<Name>::of_str("Nat"), Obj::string_of("zero"))
                } else {
                    Obj::<Name>::str(Obj::<Name>::of_str("Nat"), Obj::string_of("succ"))
                }
            }
        }
    }
}

struct InlineCandidate {
    params: Obj<Array<LcnfParam>>,
    value: Obj<LcnfCode>,
    f_type: Obj<Expr>,
    args: Obj<Array<LcnfArg>>,
    recursive: bool,
}



enum SimpErr {
    Trap(lean_rt::interp::Trap),
    LeanErr(Obj<Any>),
    BailToLean,
}

impl From<lean_rt::interp::Trap> for SimpErr {
    fn from(t: lean_rt::interp::Trap) -> Self {
        SimpErr::Trap(t)
    }
}

type SimpR<T> = Result<T, SimpErr>;

fn unwrap_est<T>(res: Obj<EstOut<Any, Any, T>>) -> SimpR<Obj<T>> {
    match res.borrow().view() {
        EstOutView::Ok(ok) => Ok(ok.field0().to_owned()),
        EstOutView::Error(e) => Err(SimpErr::LeanErr(e.field0().to_owned())),
    }
}

enum IntrSubst {
    Fvar(Obj<FVarId>),
    Arg(Obj<LcnfArg>),
}

struct CtorDiscrEntry {
    ctor_name: Obj<Name>,
    us: Obj<List<Level>>,
    args: Obj<Array<LcnfArg>>,
    discr: Obj<FVarId>,
}

#[inline]
fn ctor_discr_key(name: Ref<'_, Name>, num_args: usize) -> u64 {
    hash_mix(lean_rt::name::hash(name), num_args as u64)
}

#[inline]
fn ctor_args_quick_match(a: Ref<'_, Array<LcnfArg>>, b: Ref<'_, Array<LcnfArg>>) -> bool {
    if a.len() != b.len() {
        return false;
    }
    for i in 0..a.len() {
        match (a.get(i).unwrap().view(), b.get(i).unwrap().view()) {
            (LcnfArgView::Fvar(f1), LcnfArgView::Fvar(f2)) => {
                if !f1.fvar_id().same(f2.fvar_id()) && !lean_rt::name::eq(f1.fvar_id(), f2.fvar_id()) {
                    return false;
                }
            }
            (LcnfArgView::Fvar(_), LcnfArgView::Erased) | (LcnfArgView::Erased, LcnfArgView::Fvar(_)) => {
                return false;
            }
            _ => {}
        }
    }
    true
}

struct SimpScratch {
    subst: FVarMap<Obj<LcnfArg>>,
    used: FVarSet,
    binder_renaming: FVarMap<Obj<Name>>,
    fun_decl_info: FVarMap<FunDeclInfo>,
    discr_ctor: FVarMap<RustCtorInfo>,
    ctor_discr: Vec<(u64, CtorDiscrEntry)>,
    ctor_discr_index: FxHashMap<u64, SmallVec<[usize; 2]>>,
    inline_stack_occs: FVarMap<u64>,
    intr_sub: FVarMap<IntrSubst>,
    expr_memo: FxHashMap<ObjId, Obj<Expr>>,
}

impl SimpScratch {
    fn new() -> Self {
        Self {
            subst: FVarMap::new(),
            used: FVarSet::new(),
            binder_renaming: FVarMap::new(),
            fun_decl_info: FVarMap::new(),
            discr_ctor: FVarMap::new(),
            ctor_discr: Vec::new(),
            ctor_discr_index: FxHashMap::default(),
            inline_stack_occs: FVarMap::new(),
            intr_sub: FVarMap::new(),
            expr_memo: FxHashMap::default(),
        }
    }

    fn clear_for_pool(&mut self) {
        const CAP: usize = 256;
        self.subst.clear_bounded(CAP);
        self.used.clear_bounded(CAP);
        self.binder_renaming.clear_bounded(CAP);
        self.fun_decl_info.clear_bounded(CAP);
        self.discr_ctor.clear_bounded(CAP);
        if self.ctor_discr.capacity() > CAP {
            self.ctor_discr = Vec::new();
        } else {
            self.ctor_discr.clear();
        }
        if self.ctor_discr_index.capacity() > CAP {
            self.ctor_discr_index = FxHashMap::default();
        } else {
            self.ctor_discr_index.clear();
        }
        self.inline_stack_occs.clear_bounded(CAP);
        self.intr_sub.clear_bounded(CAP);
        if self.expr_memo.capacity() > CAP {
            self.expr_memo = FxHashMap::default();
        } else {
            self.expr_memo.clear();
        }
    }
}

thread_local! {
    static SIMP_SCRATCH: std::cell::RefCell<Option<SimpScratch>> = const { std::cell::RefCell::new(None) };
}

fn take_simp_scratch() -> SimpScratch {
    SIMP_SCRATCH.with(|cell| cell.borrow_mut().take()).unwrap_or_else(SimpScratch::new)
}

fn return_simp_scratch(mut scratch: SimpScratch) {
    scratch.clear_for_pool();
    SIMP_SCRATCH.with(|cell| {
        let mut slot = cell.borrow_mut();
        if slot.is_none() {
            *slot = Some(scratch);
        }
    });
}

struct SimpRunner<'a> {
    c_ctx: Ref<'a, LcnfCompilerContext>,
    c_st: Ref<'a, StRef<CompilerMState>>,
    core_ctx: Ref<'a, CoreContext>,
    core_st: Ref<'a, StRef<CoreState>>,
    env: Obj<Any>,
    folders: Obj<SMap<Name, Any>>,
    builtin_only_folders: bool,
    phase: u8,
    small_threshold: u64,
    max_rec_inline_if_reduce: u64,
    max_rec_depth: u64,
    rec_depth: u64,
    eta_poly: bool,
    inline_partial: bool,
    inline_defs: bool,
    implemented_by: bool,
    overlay: PureOverlay,
    orig_c_st: Option<Obj<CompilerMState>>,
    orig_core_st: Option<Obj<CoreState>>,
    subst: FVarMap<Obj<LcnfArg>>,
    used: FVarSet,
    binder_renaming: FVarMap<Obj<Name>>,
    fun_decl_info: FVarMap<FunDeclInfo>,
    discr_ctor: FVarMap<RustCtorInfo>,
    ctor_discr: Vec<(u64, CtorDiscrEntry)>,
    ctor_discr_index: FxHashMap<u64, SmallVec<[usize; 2]>>,
    inline_stack_occs: FVarMap<u64>,
    intr_sub: FVarMap<IntrSubst>,
    expr_memo: FxHashMap<ObjId, Obj<Expr>>,
    simplified: bool,
}

impl<'a> SimpRunner<'a> {
    fn reset_iteration(&mut self) {
        self.subst.clear();
        self.used.clear();
        self.binder_renaming.clear();
        self.fun_decl_info.clear();
        self.discr_ctor.clear();
        self.ctor_discr.clear();
        self.ctor_discr_index.clear();
        self.inline_stack_occs.clear();
        self.simplified = false;
    }

    #[inline]
    fn mark_simplified(&mut self) {
        self.simplified = true;
    }

    fn flush_and_reload<C: Core, T>(
        &mut self,
        rt: &mut Rt<MetaHost<C>>,
        f: impl FnOnce(
            &mut Rt<MetaHost<C>>,
            Ref<'a, LcnfCompilerContext>,
            Ref<'a, StRef<CompilerMState>>,
            Ref<'a, CoreContext>,
            Ref<'a, StRef<CoreState>>,
        ) -> SimpR<T>,
    ) -> SimpR<T> {
        if self.orig_c_st.is_none() {
            self.orig_c_st = Some(self.c_st.with_value(rt, |st| st.to_owned()));
            self.orig_core_st = Some(self.core_st.with_value(rt, |st| st.to_owned()));
        }
        self.overlay.flush_for_lean(rt, self.c_st, self.core_st)?;
        let out = f(rt, self.c_ctx, self.c_st, self.core_ctx, self.core_st);
        if !self.overlay.reload(rt, self.c_st, self.core_st) {
            return Err(SimpErr::BailToLean);
        }
        let new_env = self.core_st.with_value(rt, |st| st.env().to_owned());
        let env_changed = !new_env.borrow().same(self.env.borrow());
        self.env = new_env;
        if out.is_ok() {
            let checked_env = Env::resolve(rt, self.env.borrow())?;
            if env_changed
                && (!env::elaborates_natively(rt, checked_env) || env::lean_states(checked_env.exts()))
            {
                return Err(SimpErr::BailToLean);
            }
            env::simp_decl_cache_begin(rt, checked_env, self.phase, self.small_threshold)?;
            if env_changed {
                let Some((folders, builtin_only)) =
                    env::compiler::lookup_simp_folders_in_env(rt, checked_env)?
                else {
                    return Err(SimpErr::BailToLean);
                };
                self.folders = folders;
                self.builtin_only_folders = builtin_only;
            }
        }
        out
    }

    // ---- FunDeclInfoMap.update ----

    #[inline]
    fn add_fun_occ_map(info: &mut FVarMap<FunDeclInfo>, fv: Ref<'_, FVarId>) {
        match info.get_mut(fv) {
            Some(entry @ FunDeclInfo::Once) => *entry = FunDeclInfo::Many,
            Some(_) => {}
            None => {
                info.insert(fv.to_owned(), FunDeclInfo::Once);
            }
        }
    }

    #[inline]
    fn add_fun_ho_occ_map(info: &mut FVarMap<FunDeclInfo>, fv: Ref<'_, FVarId>) {
        match info.get_mut(fv) {
            Some(entry @ FunDeclInfo::Once) => *entry = FunDeclInfo::Many,
            Some(_) => {}
            None => {
                info.insert(fv.to_owned(), FunDeclInfo::Many);
            }
        }
    }

    #[inline]
    fn add_arg_occ_split(overlay: &PureOverlay, info: &mut FVarMap<FunDeclInfo>, arg: Ref<'_, LcnfArg>) {
        if let LcnfArgView::Fvar(f) = arg.view() {
            if let Some(fv) = overlay.find_fun_decl_prime_id(f.fvar_id()) {
                Self::add_fun_ho_occ_map(info, fv);
            }
        }
    }

    fn update_fun_decl_info(&mut self, root: Ref<'_, LcnfCode>, must_inline: bool) {
        let overlay = &self.overlay;
        let info = &mut self.fun_decl_info;
        let mut stack: SmallVec<[Ref<'_, LcnfCode>; 16]> = SmallVec::new();
        let mut cur = root;
        loop {
            match cur.view() {
                LcnfCodeView::Let(c) => {
                    match c.decl().value().view() {
                        LcnfLetValueView::Const(x) => {
                            for a in x.args().iter() {
                                Self::add_arg_occ_split(overlay, info, a);
                            }
                        }
                        LcnfLetValueView::Fvar(x) => {
                            if let Some(fv) = overlay.find_fun_decl_prime_id(x.fvar_id()) {
                                Self::add_fun_occ_map(info, fv);
                                for a in x.args().iter() {
                                    Self::add_arg_occ_split(overlay, info, a);
                                }
                            }
                        }
                        _ => {}
                    }
                    cur = c.k();
                    continue;
                }
                LcnfCodeView::Fun(c) => {
                    let fd = c.decl();
                    if must_inline {
                        info.insert(fd.fvar_id().to_owned(), FunDeclInfo::MustInline);
                    }
                    stack.push(c.k());
                    cur = fd.value();
                    continue;
                }
                LcnfCodeView::Jp(c) => {
                    let fd = c.decl();
                    stack.push(c.k());
                    cur = fd.value();
                    continue;
                }
                LcnfCodeView::Cases(c) => {
                    let alts = c.cases().alts();
                    for i in (0..alts.len()).rev() {
                        let k = match alts.get(i).unwrap().view() {
                            LcnfAltView::Alt(a) => a.code(),
                            LcnfAltView::Default(a) => a.code(),
                            LcnfAltView::CtorAlt(a) => a.code(),
                        };
                        stack.push(k);
                    }
                }
                LcnfCodeView::Jmp(j) => {
                    Self::add_fun_occ_map(info, j.fvar_id());
                    for a in j.args().iter() {
                        Self::add_arg_occ_split(overlay, info, a);
                    }
                }
                _ => {}
            }
            let Some(next) = stack.pop() else { break };
            cur = next;
        }
    }

    #[inline]
    fn is_once_or_must_inline(&self, fv: Ref<'_, FVarId>) -> bool {
        matches!(
            self.fun_decl_info.get(fv),
            Some(FunDeclInfo::Once | FunDeclInfo::MustInline)
        )
    }

    #[inline]
    fn should_inline_local(&self, fd: Ref<'_, LcnfFunDecl>) -> bool {
        self.is_once_or_must_inline(fd.fvar_id()) || code_size_le(fd.value(), self.small_threshold)
    }

    // ---- UsedLocalDecls ----

    fn attach_code_decls(
        &mut self,
        decls: &[Obj<LcnfCodeDecl>],
        mut code: Obj<LcnfCode>,
    ) -> Obj<LcnfCode> {
        for decl in decls.iter().rev() {
            match decl.borrow().view() {
                LcnfCodeDeclView::Let(d) => {
                    let ld = d.decl();
                    if self.used.contains(ld.fvar_id()) {
                        super::lcnf::visit_used_let_value(ld.value(), &mut |id| { self.used.insert(id); });
                        code = Obj::<LcnfCode>::let_(ld.to_owned(), code);
                    } else {
                        self.overlay.erase_let_id(ld.fvar_id());
                    }
                }
                LcnfCodeDeclView::Fun(d) => {
                    let fd = d.decl();
                    if self.used.contains(fd.fvar_id()) {
                        super::lcnf::visit_used_code(fd.value(), &mut |id| { self.used.insert(id); });
                        code = Obj::<LcnfCode>::fun(fd.to_owned(), code);
                    } else {
                        self.overlay.erase_fun_decl(fd, true);
                    }
                }
                LcnfCodeDeclView::Jp(d) => {
                    let fd = d.decl();
                    if self.used.contains(fd.fvar_id()) {
                        super::lcnf::visit_used_code(fd.value(), &mut |id| { self.used.insert(id); });
                        code = Obj::<LcnfCode>::jp(fd.to_owned(), code);
                    } else {
                        self.overlay.erase_fun_decl(fd, true);
                    }
                }
                _ => {}
            }
        }
        code
    }

    // ---- Subst & Normalization (translator = false) ----

    fn add_fvar_subst(&mut self, fv: Ref<'_, FVarId>, fv_new: Ref<'_, FVarId>) {
        self.subst.insert(fv.to_owned(), Obj::<LcnfArg>::fvar(fv_new.to_owned()));
        if let Some(bn) = self.overlay.get_binder_name(fv)
            && !name_is_internal(bn.borrow())
        {
            if let Some(bn2) = self.overlay.get_binder_name(fv_new)
                && name_is_internal(bn2.borrow())
            {
                self.binder_renaming.insert(fv_new.to_owned(), bn);
            }
        }
    }

    fn norm_fvar<'b>(&'b self, mut fv: Ref<'b, FVarId>) -> Option<Ref<'b, FVarId>> {
        if self.subst.is_empty() {
            return Some(fv);
        }
        loop {
            match self.subst.get(fv) {
                None => return Some(fv),
                Some(arg) => match arg.borrow().view() {
                    LcnfArgView::Fvar(f) => {
                        let next = f.fvar_id();
                        if next.same(fv) {
                            return Some(fv);
                        }
                        fv = next;
                    }
                    LcnfArgView::Erased | LcnfArgView::Type(_) => return None,
                },
            }
        }
    }

    fn norm_expr_go_app<C: Core>(
        &mut self,
        rt: &mut Rt<MetaHost<C>>,
        memo: &mut FxHashMap<ObjId, Obj<Expr>>,
        e: Ref<'_, Expr>,
    ) -> R<Obj<Expr>> {
        if !has_fvar(rt, e)? {
            return Ok(e.to_owned());
        }
        if let ExprView::App(a) = e.view(rt)? {
            let f = a.fn_(rt)?;
            let arg = a.arg(rt)?;
            let nf = self.norm_expr_go_app(rt, memo, f)?;
            let na = self.norm_expr_go(rt, memo, arg)?;
            if nf.borrow().same(f) && na.borrow().same(arg) {
                return Ok(e.to_owned());
            }
            return terms::mk_app(rt, nf, na);
        }
        self.norm_expr_go(rt, memo, e)
    }

    fn norm_expr_go<C: Core>(
        &mut self,
        rt: &mut Rt<MetaHost<C>>,
        memo: &mut FxHashMap<ObjId, Obj<Expr>>,
        e: Ref<'_, Expr>,
    ) -> R<Obj<Expr>> {
        if !has_fvar(rt, e)? {
            return Ok(e.to_owned());
        }
        let key = e.id();
        if !memo.is_empty()
            && let Some(cached) = memo.get(&key)
        {
            return Ok(cached.clone());
        }
        let res = match e.view(rt)? {
            ExprView::Fvar(x) => {
                let mut cur_fv = x.fvar_id(rt)?;
                let mut stepped = false;
                loop {
                    let Some(arg) = self.subst.get(cur_fv) else {
                        return Ok(if !stepped {
                            e.to_owned()
                        } else {
                            terms::mk_fvar(cur_fv.to_owned())
                        });
                    };
                    match arg.borrow().view() {
                        LcnfArgView::Fvar(f2) => {
                            let next_fv = f2.fvar_id();
                            if next_fv.same(cur_fv) {
                                return Ok(if !stepped {
                                    e.to_owned()
                                } else {
                                    terms::mk_fvar(cur_fv.to_owned())
                                });
                            }
                            cur_fv = next_fv;
                            stepped = true;
                        }
                        LcnfArgView::Type(t) => {
                            let ty = t.expr().to_owned();
                            return self.norm_expr_go(rt, memo, ty.borrow());
                        }
                        LcnfArgView::Erased => return self.overlay.erased_expr(rt),
                    }
                }
            }
            ExprView::App(a) => {
                let f = a.fn_(rt)?;
                let arg = a.arg(rt)?;
                let nf = self.norm_expr_go_app(rt, memo, f)?;
                let na = self.norm_expr_go(rt, memo, arg)?;
                let updated = if nf.borrow().same(f) && na.borrow().same(arg) {
                    e.to_owned()
                } else {
                    terms::mk_app(rt, nf, na)?
                };
                terms::head_beta(rt, updated)
            }
            ExprView::Mdata(m) => {
                let inner = m.expr(rt)?;
                let ni = self.norm_expr_go(rt, memo, inner)?;
                if ni.borrow().same(inner) {
                    Ok(e.to_owned())
                } else {
                    { let data = m.data(rt)?.to_owned(); terms::mk_mdata(rt, data, ni) }
                }
            }
            ExprView::Proj(p) => {
                let s = p.struct_(rt)?;
                let ns = self.norm_expr_go(rt, memo, s)?;
                if ns.borrow().same(s) {
                    Ok(e.to_owned())
                } else {
                    { let tn = p.type_name(rt)?.to_owned(); let idx = p.idx(rt)?.to_owned(); terms::mk_proj(rt, tn, idx, ns) }
                }
            }
            ExprView::ForallE(f) => {
                let d = f.binder_type(rt)?;
                let b = f.body(rt)?;
                let nd = self.norm_expr_go(rt, memo, d)?;
                let nb = self.norm_expr_go(rt, memo, b)?;
                if nd.borrow().same(d) && nb.borrow().same(b) {
                    Ok(e.to_owned())
                } else {
                    { let bn = f.binder_name(rt)?.to_owned(); let bi = f.binder_info(rt)?; terms::mk_binding(rt, FORALL, bn, nd, nb, bi) }
                }
            }
            ExprView::Lam(l) => {
                let d = l.binder_type(rt)?;
                let b = l.body(rt)?;
                let nd = self.norm_expr_go(rt, memo, d)?;
                let nb = self.norm_expr_go(rt, memo, b)?;
                if nd.borrow().same(d) && nb.borrow().same(b) {
                    Ok(e.to_owned())
                } else {
                    { let bn = l.binder_name(rt)?.to_owned(); let bi = l.binder_info(rt)?; terms::mk_binding(rt, LAM, bn, nd, nb, bi) }
                }
            }
            _ => Ok(e.to_owned()),
        }?;
        memo.insert(key, res.clone());
        Ok(res)
    }

    #[inline]
    fn norm_expr<C: Core>(&mut self, rt: &mut Rt<MetaHost<C>>, e: Ref<'_, Expr>) -> R<Obj<Expr>> {
        if self.subst.is_empty() || !has_fvar(rt, e)? {
            return Ok(e.to_owned());
        }
        let mut memo = std::mem::take(&mut self.expr_memo);
        if !memo.is_empty() {
            memo.clear();
        }
        let res = self.norm_expr_go(rt, &mut memo, e);
        self.expr_memo = memo;
        res
    }

    fn norm_arg<C: Core>(&mut self, rt: &mut Rt<MetaHost<C>>, arg: Ref<'_, LcnfArg>) -> R<Obj<LcnfArg>> {
        if self.subst.is_empty() {
            return Ok(arg.to_owned());
        }
        match arg.view() {
            LcnfArgView::Erased => Ok(arg.to_owned()),
            LcnfArgView::Fvar(_) => {
                let mut cur = arg.to_owned();
                loop {
                    let next = match cur.borrow().view() {
                        LcnfArgView::Fvar(ff) => self.subst.get(ff.fvar_id()).cloned(),
                        _ => return Ok(cur),
                    };
                    match next {
                        None => return Ok(cur),
                        Some(n) => {
                            if n.borrow().same(cur.borrow()) {
                                return Ok(cur);
                            }
                            cur = n;
                        }
                    }
                }
            }
            LcnfArgView::Type(t) => {
                let ne = self.norm_expr(rt, t.expr())?;
                if ne.borrow().same(t.expr()) {
                    Ok(arg.to_owned())
                } else {
                    Ok(Obj::<LcnfArg>::type_(ne))
                }
            }
        }
    }

    fn norm_arg_if_changed<C: Core>(&mut self, rt: &mut Rt<MetaHost<C>>, arg: Ref<'_, LcnfArg>) -> R<Option<Obj<LcnfArg>>> {
        match arg.view() {
            LcnfArgView::Erased => Ok(None),
            LcnfArgView::Fvar(f) => {
                let Some(first) = self.subst.get(f.fvar_id()) else {
                    return Ok(None);
                };
                if first.borrow().same(arg) {
                    return Ok(None);
                }
                let mut cur = first.borrow();
                loop {
                    let next = match cur.view() {
                        LcnfArgView::Fvar(ff) => self.subst.get(ff.fvar_id()),
                        _ => return Ok(Some(cur.to_owned())),
                    };
                    match next {
                        None => return Ok(Some(cur.to_owned())),
                        Some(n) => {
                            let nr = n.borrow();
                            if nr.same(cur) {
                                return Ok(Some(cur.to_owned()));
                            }
                            cur = nr;
                        }
                    }
                }
            }
            LcnfArgView::Type(t) => {
                let ne = self.norm_expr(rt, t.expr())?;
                if ne.borrow().same(t.expr()) {
                    Ok(None)
                } else {
                    Ok(Some(Obj::<LcnfArg>::type_(ne)))
                }
            }
        }
    }

    fn norm_args<C: Core>(&mut self, rt: &mut Rt<MetaHost<C>>, args: Ref<'_, Array<LcnfArg>>) -> R<Obj<Array<LcnfArg>>> {
        let len = args.len();
        if self.subst.is_empty() || len == 0 {
            return Ok(args.to_owned());
        }
        let mut out: Option<SmallVec<[Obj<LcnfArg>; 8]>> = None;
        for i in 0..len {
            let a = args.get(i).unwrap();
            if let Some(na) = self.norm_arg_if_changed(rt, a)? {
                let vec = out.get_or_insert_with(|| {
                    let mut v = SmallVec::with_capacity(len);
                    for j in 0..i {
                        v.push(args.get(j).unwrap().to_owned());
                    }
                    v
                });
                vec.push(na);
            } else if let Some(vec) = out.as_mut() {
                vec.push(a.to_owned());
            }
        }
        match out {
            None => Ok(args.to_owned()),
            Some(vec) => Ok(Obj::array_of(vec.into_iter())),
        }
    }

    fn norm_let_value<C: Core>(&mut self, rt: &mut Rt<MetaHost<C>>, v: Ref<'_, LcnfLetValue>) -> R<Obj<LcnfLetValue>> {
        if self.subst.is_empty() {
            return Ok(v.to_owned());
        }
        match v.view() {
            LcnfLetValueView::Erased | LcnfLetValueView::Lit(_) => Ok(v.to_owned()),
            LcnfLetValueView::Proj(p) => match self.norm_fvar(p.struct_()) {
                Some(fv2) if fv2.same(p.struct_()) => Ok(v.to_owned()),
                Some(fv2) => Ok(Obj::<LcnfLetValue>::proj(
                    p.type_name().to_owned(),
                    p.idx().to_owned(),
                    fv2.to_owned(),
                )),
                None => Ok(Obj::<LcnfLetValue>::erased()),
            },
            LcnfLetValueView::Const(c) => {
                let nargs = self.norm_args(rt, c.args())?;
                if nargs.borrow().same(c.args()) {
                    Ok(v.to_owned())
                } else {
                    Ok(Obj::<LcnfLetValue>::const_(c.decl_name().to_owned(), c.us().to_owned(), nargs))
                }
            }
            LcnfLetValueView::Fvar(f) => match self.norm_fvar(f.fvar_id()) {
                None => Ok(Obj::<LcnfLetValue>::erased()),
                Some(fv2) => {
                    let fv2_owned = fv2.to_owned();
                    let nargs = self.norm_args(rt, f.args())?;
                    if fv2_owned.borrow().same(f.fvar_id()) && nargs.borrow().same(f.args()) {
                        Ok(v.to_owned())
                    } else {
                        Ok(Obj::<LcnfLetValue>::fvar(fv2_owned, nargs))
                    }
                }
            },
            _ => Ok(v.to_owned()),
        }
    }

    fn update_param(&mut self, p: Ref<'_, LcnfParam>, new_ty: Obj<Expr>) -> Obj<LcnfParam> {
        if new_ty.borrow().same(p.type_()) {
            return p.to_owned();
        }
        let np = Obj::<LcnfParam>::new(
            p.fvar_id().to_owned(),
            p.binder_name().to_owned(),
            new_ty,
            p.borrow(),
        );
        self.overlay.add_param_update(np.clone());
        np
    }

    fn norm_params<C: Core>(&mut self, rt: &mut Rt<MetaHost<C>>, ps: Ref<'_, Array<LcnfParam>>) -> R<Obj<Array<LcnfParam>>> {
        if self.subst.is_empty() || ps.len() == 0 {
            return Ok(ps.to_owned());
        }
        let mut out: SmallVec<[Obj<LcnfParam>; 8]> = SmallVec::with_capacity(ps.len());
        let mut changed = false;
        for p in ps.iter() {
            let nty = self.norm_expr(rt, p.type_())?;
            let np = self.update_param(p, nty);
            if !np.borrow().same(p) {
                changed = true;
            }
            out.push(np);
        }
        if !changed {
            Ok(ps.to_owned())
        } else {
            Ok(Obj::array_of(out.into_iter()))
        }
    }

    fn update_let_decl(
        &mut self,
        d: Ref<'_, LcnfLetDecl>,
        new_ty: Obj<Expr>,
        new_val: Obj<LcnfLetValue>,
    ) -> Obj<LcnfLetDecl> {
        if new_ty.borrow().same(d.type_()) && new_val.borrow().same(d.value()) {
            return d.to_owned();
        }
        let nd = Obj::<LcnfLetDecl>::new(d.fvar_id().to_owned(), d.binder_name().to_owned(), new_ty, new_val);
        self.overlay.add_let_update(nd.clone());
        nd
    }

    fn norm_let_decl<C: Core>(&mut self, rt: &mut Rt<MetaHost<C>>, d: Ref<'_, LcnfLetDecl>) -> R<Obj<LcnfLetDecl>> {
        if self.subst.is_empty() {
            return Ok(d.to_owned());
        }
        let nty = self.norm_expr(rt, d.type_())?;
        let nval = self.norm_let_value(rt, d.value())?;
        Ok(self.update_let_decl(d, nty, nval))
    }

    fn update_fun_decl(
        &mut self,
        d: Ref<'_, LcnfFunDecl>,
        new_ty: Obj<Expr>,
        new_params: Obj<Array<LcnfParam>>,
        new_val: Obj<LcnfCode>,
    ) -> Obj<LcnfFunDecl> {
        if new_ty.borrow().same(d.type_())
            && new_params.borrow().same(d.params())
            && new_val.borrow().same(d.value())
        {
            return d.to_owned();
        }
        let nd = Obj::<LcnfFunDecl>::new(
            d.fvar_id().to_owned(),
            d.binder_name().to_owned(),
            new_params,
            new_ty,
            new_val,
        );
        self.overlay.add_fun_update(nd.clone());
        nd
    }

    fn norm_fun_decl<C: Core>(&mut self, rt: &mut Rt<MetaHost<C>>, d: Ref<'_, LcnfFunDecl>) -> R<Obj<LcnfFunDecl>> {
        if self.subst.is_empty() {
            return Ok(d.to_owned());
        }
        let nty = self.norm_expr(rt, d.type_())?;
        let nps = self.norm_params(rt, d.params())?;
        let nval = self.norm_code(rt, d.value())?;
        Ok(self.update_fun_decl(d, nty, nps, nval))
    }

    fn norm_code<C: Core>(&mut self, rt: &mut Rt<MetaHost<C>>, root: Ref<'_, LcnfCode>) -> R<Obj<LcnfCode>> {
        if self.subst.is_empty() {
            return Ok(root.to_owned());
        }
        enum Frame<'b> {
            Let(Ref<'b, LcnfCode>, Obj<LcnfLetDecl>),
            Fun(Ref<'b, LcnfCode>, Obj<LcnfFunDecl>),
            Jp(Ref<'b, LcnfCode>, Obj<LcnfFunDecl>),
        }
        let mut stack: SmallVec<[Frame<'_>; 16]> = SmallVec::new();
        let mut cur = root;
        let mut tail = loop {
            match cur.view() {
                LcnfCodeView::Let(c) => {
                    let nd = self.norm_let_decl(rt, c.decl())?;
                    stack.push(Frame::Let(cur, nd));
                    cur = c.k();
                }
                LcnfCodeView::Fun(c) => {
                    let nd = self.norm_fun_decl(rt, c.decl())?;
                    stack.push(Frame::Fun(cur, nd));
                    cur = c.k();
                }
                LcnfCodeView::Jp(c) => {
                    let nd = self.norm_fun_decl(rt, c.decl())?;
                    stack.push(Frame::Jp(cur, nd));
                    cur = c.k();
                }
                LcnfCodeView::Return(r) => match self.norm_fvar(r.fvar_id()) {
                    Some(fv2) if fv2.same(r.fvar_id()) => break cur.to_owned(),
                    Some(fv2) => break Obj::<LcnfCode>::return_(fv2.to_owned()),
                    None => break self.overlay.mk_return_erased(rt)?,
                },
                LcnfCodeView::Jmp(j) => match self.norm_fvar(j.fvar_id()) {
                    None => break self.overlay.mk_return_erased(rt)?,
                    Some(fv2) => {
                        let fv2_owned = fv2.to_owned();
                        let nargs = self.norm_args(rt, j.args())?;
                        if fv2_owned.borrow().same(j.fvar_id()) && nargs.borrow().same(j.args()) {
                            break cur.to_owned();
                        }
                        break Obj::<LcnfCode>::jmp(fv2_owned, nargs);
                    }
                },
                LcnfCodeView::Unreach(u) => {
                    let nty = self.norm_expr(rt, u.type_())?;
                    if nty.borrow().same(u.type_()) {
                        break cur.to_owned();
                    }
                    break Obj::<LcnfCode>::unreach(nty);
                }
                LcnfCodeView::Cases(c) => {
                    let cs = c.cases();
                    let nty = self.norm_expr(rt, cs.result_type())?;
                    let discr2 = match self.norm_fvar(cs.discr()) {
                        None => break self.overlay.mk_return_erased(rt)?,
                        Some(d) => d.to_owned(),
                    };
                    let alts = cs.alts();
                    let mut nalts: SmallVec<[Obj<LcnfAlt>; 8]> = SmallVec::with_capacity(alts.len());
                    let mut alts_changed = false;
                    for alt in alts.iter() {
                        match alt.view() {
                            LcnfAltView::Default(a) => {
                                let nk = self.norm_code(rt, a.code())?;
                                if nk.borrow().same(a.code()) {
                                    nalts.push(alt.to_owned());
                                } else {
                                    alts_changed = true;
                                    nalts.push(Obj::<LcnfAlt>::default(nk));
                                }
                            }
                            LcnfAltView::Alt(a) => {
                                let nps = self.norm_params(rt, a.params())?;
                                let nk = self.norm_code(rt, a.code())?;
                                if nps.borrow().same(a.params()) && nk.borrow().same(a.code()) {
                                    nalts.push(alt.to_owned());
                                } else {
                                    alts_changed = true;
                                    nalts.push(Obj::<LcnfAlt>::alt(a.ctor_name().to_owned(), nps, nk));
                                }
                            }
                            LcnfAltView::CtorAlt(a) => {
                                let nk = self.norm_code(rt, a.code())?;
                                if nk.borrow().same(a.code()) {
                                    nalts.push(alt.to_owned());
                                } else {
                                    alts_changed = true;
                                    nalts.push(Obj::<LcnfAlt>::ctor_alt(a.info().to_owned(), nk));
                                }
                            }
                        }
                    }
                    if !alts_changed
                        && nty.borrow().same(cs.result_type())
                        && discr2.borrow().same(cs.discr())
                    {
                        break cur.to_owned();
                    }
                    let nalts_arr = if alts_changed {
                        Obj::array_of(nalts.into_iter())
                    } else {
                        alts.to_owned()
                    };
                    break Obj::<LcnfCode>::cases(Obj::<LcnfCases>::new(
                        cs.type_name().to_owned(),
                        nty,
                        discr2,
                        nalts_arr,
                    ));
                }
                _ => break cur.to_owned(),
            }
        };
        for frame in stack.into_iter().rev() {
            tail = match frame {
                Frame::Let(orig, nd) => {
                    let LcnfCodeView::Let(c) = orig.view() else { unreachable!() };
                    if nd.borrow().same(c.decl()) && tail.borrow().same(c.k()) {
                        orig.to_owned()
                    } else {
                        Obj::<LcnfCode>::let_(nd, tail)
                    }
                }
                Frame::Fun(orig, nd) => {
                    let LcnfCodeView::Fun(c) = orig.view() else { unreachable!() };
                    if nd.borrow().same(c.decl()) && tail.borrow().same(c.k()) {
                        orig.to_owned()
                    } else {
                        Obj::<LcnfCode>::fun(nd, tail)
                    }
                }
                Frame::Jp(orig, nd) => {
                    let LcnfCodeView::Jp(c) = orig.view() else { unreachable!() };
                    if nd.borrow().same(c.decl()) && tail.borrow().same(c.k()) {
                        orig.to_owned()
                    } else {
                        Obj::<LcnfCode>::jp(nd, tail)
                    }
                }
            };
        }
        Ok(tail)
    }

    // ---- In-overlay Internalize / betaReduce (translator = true) ----

    fn intr_expr_go_app<C: Core>(
        &mut self,
        rt: &mut Rt<MetaHost<C>>,
        sub: &FVarMap<IntrSubst>,
        memo: &mut FxHashMap<ObjId, Obj<Expr>>,
        e: Ref<'_, Expr>,
    ) -> R<Obj<Expr>> {
        if !has_fvar(rt, e)? {
            return Ok(e.to_owned());
        }
        if let ExprView::App(a) = e.view(rt)? {
            let f = a.fn_(rt)?;
            let arg = a.arg(rt)?;
            let nf = self.intr_expr_go_app(rt, sub, memo, f)?;
            let na = self.intr_expr_go_rec(rt, sub, memo, arg)?;
            if nf.borrow().same(f) && na.borrow().same(arg) {
                return Ok(e.to_owned());
            }
            return terms::mk_app(rt, nf, na);
        }
        self.intr_expr_go_rec(rt, sub, memo, e)
    }

    fn intr_expr_go_rec<C: Core>(
        &mut self,
        rt: &mut Rt<MetaHost<C>>,
        sub: &FVarMap<IntrSubst>,
        memo: &mut FxHashMap<ObjId, Obj<Expr>>,
        e: Ref<'_, Expr>,
    ) -> R<Obj<Expr>> {
        if !has_fvar(rt, e)? {
            return Ok(e.to_owned());
        }
        let key = e.id();
        if let Some(cached) = memo.get(&key) {
            return Ok(cached.clone());
        }
        let res = match e.view(rt)? {
            ExprView::Fvar(x) => {
                let fv = x.fvar_id(rt)?;
                return match sub.get(fv) {
                    Some(IntrSubst::Fvar(fv2_obj)) => {
                        let fv2 = fv2_obj.borrow();
                        if self.overlay.find_param(fv2).is_some() {
                            if fv2.same(fv) {
                                Ok(e.to_owned())
                            } else {
                                Ok(terms::mk_fvar(fv2.to_owned()))
                            }
                        } else {
                            self.overlay.any_expr(rt)
                        }
                    }
                    Some(IntrSubst::Arg(arg)) => match arg.borrow().view() {
                        LcnfArgView::Fvar(f2) => {
                            let fv2 = f2.fvar_id();
                            if self.overlay.find_param(fv2).is_some() {
                                if fv2.same(fv) {
                                    Ok(e.to_owned())
                                } else {
                                    Ok(terms::mk_fvar(fv2.to_owned()))
                                }
                            } else {
                                self.overlay.any_expr(rt)
                            }
                        }
                        LcnfArgView::Type(t) => Ok(t.expr().to_owned()),
                        LcnfArgView::Erased => self.overlay.erased_expr(rt),
                    },
                    None => Ok(e.to_owned()),
                };
            }
            ExprView::App(a) => {
                let f = a.fn_(rt)?;
                let arg = a.arg(rt)?;
                let nf = self.intr_expr_go_app(rt, sub, memo, f)?;
                let na = self.intr_expr_go_rec(rt, sub, memo, arg)?;
                let updated = if nf.borrow().same(f) && na.borrow().same(arg) {
                    e.to_owned()
                } else {
                    terms::mk_app(rt, nf, na)?
                };
                terms::head_beta(rt, updated)
            }
            ExprView::Mdata(m) => {
                let inner = m.expr(rt)?;
                let ni = self.intr_expr_go_rec(rt, sub, memo, inner)?;
                if ni.borrow().same(inner) {
                    Ok(e.to_owned())
                } else {
                    { let data = m.data(rt)?.to_owned(); terms::mk_mdata(rt, data, ni) }
                }
            }
            ExprView::Proj(p) => {
                let s = p.struct_(rt)?;
                let ns = self.intr_expr_go_rec(rt, sub, memo, s)?;
                if ns.borrow().same(s) {
                    Ok(e.to_owned())
                } else {
                    { let tn = p.type_name(rt)?.to_owned(); let idx = p.idx(rt)?.to_owned(); terms::mk_proj(rt, tn, idx, ns) }
                }
            }
            ExprView::ForallE(f) => {
                let d = f.binder_type(rt)?;
                let b = f.body(rt)?;
                let nd = self.intr_expr_go_rec(rt, sub, memo, d)?;
                let nb = self.intr_expr_go_rec(rt, sub, memo, b)?;
                if nd.borrow().same(d) && nb.borrow().same(b) {
                    Ok(e.to_owned())
                } else {
                    { let bn = f.binder_name(rt)?.to_owned(); let bi = f.binder_info(rt)?; terms::mk_binding(rt, FORALL, bn, nd, nb, bi) }
                }
            }
            ExprView::Lam(l) => {
                let d = l.binder_type(rt)?;
                let b = l.body(rt)?;
                let nd = self.intr_expr_go_rec(rt, sub, memo, d)?;
                let nb = self.intr_expr_go_rec(rt, sub, memo, b)?;
                if nd.borrow().same(d) && nb.borrow().same(b) {
                    Ok(e.to_owned())
                } else {
                    { let bn = l.binder_name(rt)?.to_owned(); let bi = l.binder_info(rt)?; terms::mk_binding(rt, LAM, bn, nd, nb, bi) }
                }
            }
            _ => Ok(e.to_owned()),
        }?;
        memo.insert(key, res.clone());
        Ok(res)
    }

    fn intr_expr_go<C: Core>(
        &mut self,
        rt: &mut Rt<MetaHost<C>>,
        sub: &FVarMap<IntrSubst>,
        e: Ref<'_, Expr>,
    ) -> R<Obj<Expr>> {
        if sub.is_empty() || !has_fvar(rt, e)? {
            return Ok(e.to_owned());
        }
        let mut memo = std::mem::take(&mut self.expr_memo);
        memo.clear();
        let res = self.intr_expr_go_rec(rt, sub, &mut memo, e);
        self.expr_memo = memo;
        res
    }

    #[inline]
    fn intr_fvar<'b>(sub: &'b FVarMap<IntrSubst>, fv: Ref<'b, FVarId>) -> Option<Ref<'b, FVarId>> {
        match sub.get(fv) {
            None => Some(fv),
            Some(IntrSubst::Fvar(fv2)) => Some(fv2.borrow()),
            Some(IntrSubst::Arg(arg)) => match arg.borrow().view() {
                LcnfArgView::Fvar(f2) => Some(f2.fvar_id()),
                LcnfArgView::Erased | LcnfArgView::Type(_) => None,
            },
        }
    }

    fn intr_arg<C: Core>(
        &mut self,
        rt: &mut Rt<MetaHost<C>>,
        sub: &FVarMap<IntrSubst>,
        memo: &mut FxHashMap<ObjId, Obj<Expr>>,
        arg: Ref<'_, LcnfArg>,
    ) -> R<Obj<LcnfArg>> {
        match arg.view() {
            LcnfArgView::Fvar(f) => match sub.get(f.fvar_id()) {
                Some(IntrSubst::Fvar(fv2)) => Ok(Obj::<LcnfArg>::fvar(fv2.clone())),
                Some(IntrSubst::Arg(a)) => Ok(a.clone()),
                None => Ok(arg.to_owned()),
            },
            LcnfArgView::Type(t) => {
                let ne = self.intr_expr_go_rec(rt, sub, memo, t.expr())?;
                if ne.borrow().same(t.expr()) {
                    Ok(arg.to_owned())
                } else {
                    Ok(Obj::<LcnfArg>::type_(ne))
                }
            }
            LcnfArgView::Erased => Ok(arg.to_owned()),
        }
    }

    fn intr_args<C: Core>(
        &mut self,
        rt: &mut Rt<MetaHost<C>>,
        sub: &FVarMap<IntrSubst>,
        memo: &mut FxHashMap<ObjId, Obj<Expr>>,
        args: Ref<'_, Array<LcnfArg>>,
    ) -> R<Obj<Array<LcnfArg>>> {
        let len = args.len();
        for i in 0..len {
            let a = args.get(i).unwrap();
            let na = self.intr_arg(rt, sub, memo, a)?;
            if !na.borrow().same(a) {
                let mut out: SmallVec<[Obj<LcnfArg>; 8]> = SmallVec::with_capacity(len);
                for j in 0..i {
                    out.push(args.get(j).unwrap().to_owned());
                }
                out.push(na);
                for j in (i + 1)..len {
                    out.push(self.intr_arg(rt, sub, memo, args.get(j).unwrap())?);
                }
                return Ok(Obj::array_of(out.into_iter()));
            }
        }
        Ok(args.to_owned())
    }

    fn intr_let_value<C: Core>(
        &mut self,
        rt: &mut Rt<MetaHost<C>>,
        sub: &FVarMap<IntrSubst>,
        memo: &mut FxHashMap<ObjId, Obj<Expr>>,
        v: Ref<'_, LcnfLetValue>,
    ) -> R<Obj<LcnfLetValue>> {
        match v.view() {
            LcnfLetValueView::Proj(p) => match Self::intr_fvar(sub, p.struct_()) {
                None => Ok(Obj::<LcnfLetValue>::erased()),
                Some(fv2) if fv2.same(p.struct_()) => Ok(v.to_owned()),
                Some(fv2) => Ok(Obj::<LcnfLetValue>::proj(
                    p.type_name().to_owned(),
                    p.idx().to_owned(),
                    fv2.to_owned(),
                )),
            },
            LcnfLetValueView::Const(c) => {
                let nargs = self.intr_args(rt, sub, memo, c.args())?;
                if nargs.borrow().same(c.args()) {
                    Ok(v.to_owned())
                } else {
                    Ok(Obj::<LcnfLetValue>::const_(c.decl_name().to_owned(), c.us().to_owned(), nargs))
                }
            }
            LcnfLetValueView::Fvar(f) => match Self::intr_fvar(sub, f.fvar_id()) {
                None => Ok(Obj::<LcnfLetValue>::erased()),
                Some(fv2) => {
                    let fv2_owned = fv2.to_owned();
                    let nargs = self.intr_args(rt, sub, memo, f.args())?;
                    if fv2_owned.borrow().same(f.fvar_id()) && nargs.borrow().same(f.args()) {
                        Ok(v.to_owned())
                    } else {
                        Ok(Obj::<LcnfLetValue>::fvar(fv2_owned, nargs))
                    }
                }
            },
            _ => Ok(v.to_owned()),
        }
    }

    /// `Internalize.refreshBinderName` in the simplifier's default internalization context.
    fn internalize_binder_name(&mut self, name: Ref<'_, Name>) -> Obj<Name> {
        match name.view() {
            NameView::Num(n) => self.overlay.mk_fresh_binder_name(n.pre().to_owned()),
            _ => name.to_owned(),
        }
    }

    fn intr_param<C: Core>(
        &mut self,
        rt: &mut Rt<MetaHost<C>>,
        sub: &mut FVarMap<IntrSubst>,
        memo: &mut FxHashMap<ObjId, Obj<Expr>>,
        p: Ref<'_, LcnfParam>,
    ) -> R<Obj<LcnfParam>> {
        let binder_name = self.internalize_binder_name(p.binder_name());
        let ty = self.intr_expr_go_rec(rt, sub, memo, p.type_())?;
        let new_fv = self.overlay.mk_fresh_fvar_id();
        sub.insert(p.fvar_id().to_owned(), IntrSubst::Fvar(new_fv.clone()));
        let np = Obj::<LcnfParam>::new(new_fv, binder_name, ty, p.borrow());
        self.overlay.add_param_fresh(np.clone());
        Ok(np)
    }

    fn intr_let_decl<C: Core>(
        &mut self,
        rt: &mut Rt<MetaHost<C>>,
        sub: &mut FVarMap<IntrSubst>,
        memo: &mut FxHashMap<ObjId, Obj<Expr>>,
        d: Ref<'_, LcnfLetDecl>,
    ) -> R<Obj<LcnfLetDecl>> {
        let binder_name = self.internalize_binder_name(d.binder_name());
        let ty = self.intr_expr_go_rec(rt, sub, memo, d.type_())?;
        let val = self.intr_let_value(rt, sub, memo, d.value())?;
        let new_fv = self.overlay.mk_fresh_fvar_id();
        sub.insert(d.fvar_id().to_owned(), IntrSubst::Fvar(new_fv.clone()));
        let nd = Obj::<LcnfLetDecl>::new(new_fv, binder_name, ty, val);
        self.overlay.add_let_fresh(nd.clone());
        Ok(nd)
    }

    fn intr_fun_decl<C: Core>(
        &mut self,
        rt: &mut Rt<MetaHost<C>>,
        sub: &mut FVarMap<IntrSubst>,
        memo: &mut FxHashMap<ObjId, Obj<Expr>>,
        d: Ref<'_, LcnfFunDecl>,
    ) -> R<Obj<LcnfFunDecl>> {
        let ty = self.intr_expr_go_rec(rt, sub, memo, d.type_())?;
        let binder_name = self.internalize_binder_name(d.binder_name());
        let mut nps: SmallVec<[Obj<LcnfParam>; 8]> = SmallVec::with_capacity(d.params().len());
        for p in d.params().iter() {
            nps.push(self.intr_param(rt, sub, memo, p)?);
        }
        let val = self.intr_code_with_memo(rt, sub, memo, d.value())?;
        let new_fv = self.overlay.mk_fresh_fvar_id();
        sub.insert(d.fvar_id().to_owned(), IntrSubst::Fvar(new_fv.clone()));
        let nd = Obj::<LcnfFunDecl>::new(
            new_fv,
            binder_name,
            Obj::array_of(nps.into_iter()),
            ty,
            val,
        );
        self.overlay.add_fun_fresh(nd.clone());
        Ok(nd)
    }

    fn intr_code_with_memo<C: Core>(
        &mut self,
        rt: &mut Rt<MetaHost<C>>,
        sub: &mut FVarMap<IntrSubst>,
        memo: &mut FxHashMap<ObjId, Obj<Expr>>,
        root: Ref<'_, LcnfCode>,
    ) -> R<Obj<LcnfCode>> {
        enum Prefix {
            Let(Obj<LcnfLetDecl>),
            Fun(Obj<LcnfFunDecl>),
            Jp(Obj<LcnfFunDecl>),
        }
        let mut prefix: Vec<Prefix> = Vec::new();
        let mut cur = root;
        let mut tail = loop {
            match cur.view() {
                LcnfCodeView::Let(c) => {
                    let nd = self.intr_let_decl(rt, sub, memo, c.decl())?;
                    prefix.push(Prefix::Let(nd));
                    cur = c.k();
                }
                LcnfCodeView::Fun(c) => {
                    let nd = self.intr_fun_decl(rt, sub, memo, c.decl())?;
                    prefix.push(Prefix::Fun(nd));
                    cur = c.k();
                }
                LcnfCodeView::Jp(c) => {
                    let nd = self.intr_fun_decl(rt, sub, memo, c.decl())?;
                    prefix.push(Prefix::Jp(nd));
                    cur = c.k();
                }
                LcnfCodeView::Return(r) => match Self::intr_fvar(sub, r.fvar_id()) {
                    Some(fv2) => break Obj::<LcnfCode>::return_(fv2.to_owned()),
                    None => break self.overlay.mk_return_erased(rt)?,
                },
                LcnfCodeView::Jmp(j) => match Self::intr_fvar(sub, j.fvar_id()) {
                    Some(fv2) => {
                        let fv2_owned = fv2.to_owned();
                        let nargs = self.intr_args(rt, sub, memo, j.args())?;
                        break Obj::<LcnfCode>::jmp(fv2_owned, nargs);
                    }
                    None => break self.overlay.mk_return_erased(rt)?,
                },
                LcnfCodeView::Unreach(u) => {
                    let nty = self.intr_expr_go_rec(rt, sub, memo, u.type_())?;
                    break Obj::<LcnfCode>::unreach(nty);
                }
                LcnfCodeView::Cases(c) => {
                    let cs = c.cases();
                    let nty = self.intr_expr_go_rec(rt, sub, memo, cs.result_type())?;
                    let discr2 = match Self::intr_fvar(sub, cs.discr()) {
                        None => break self.overlay.mk_return_erased(rt)?,
                        Some(d) => d.to_owned(),
                    };
                    let alts = cs.alts();
                    let mut nalts: SmallVec<[Obj<LcnfAlt>; 8]> = SmallVec::with_capacity(alts.len());
                    for alt in alts.iter() {
                        match alt.view() {
                            LcnfAltView::Default(a) => {
                                let nk = self.intr_code_with_memo(rt, sub, memo, a.code())?;
                                nalts.push(Obj::<LcnfAlt>::default(nk));
                            }
                            LcnfAltView::Alt(a) => {
                                let mut nps: SmallVec<[Obj<LcnfParam>; 8]> =
                                    SmallVec::with_capacity(a.params().len());
                                for p in a.params().iter() {
                                    nps.push(self.intr_param(rt, sub, memo, p)?);
                                }
                                let nk = self.intr_code_with_memo(rt, sub, memo, a.code())?;
                                nalts.push(Obj::<LcnfAlt>::alt(
                                    a.ctor_name().to_owned(),
                                    Obj::array_of(nps.into_iter()),
                                    nk,
                                ));
                            }
                            LcnfAltView::CtorAlt(a) => {
                                let nk = self.intr_code_with_memo(rt, sub, memo, a.code())?;
                                nalts.push(Obj::<LcnfAlt>::ctor_alt(a.info().to_owned(), nk));
                            }
                        }
                    }
                    break Obj::<LcnfCode>::cases(Obj::<LcnfCases>::new(
                        cs.type_name().to_owned(),
                        nty,
                        discr2,
                        Obj::array_of(nalts.into_iter()),
                    ));
                }
                _ => break cur.to_owned(),
            }
        };
        for item in prefix.into_iter().rev() {
            tail = match item {
                Prefix::Let(d) => Obj::<LcnfCode>::let_(d, tail),
                Prefix::Fun(d) => Obj::<LcnfCode>::fun(d, tail),
                Prefix::Jp(d) => Obj::<LcnfCode>::jp(d, tail),
            };
        }
        Ok(tail)
    }

    fn intr_code<C: Core>(
        &mut self,
        rt: &mut Rt<MetaHost<C>>,
        sub: &mut FVarMap<IntrSubst>,
        root: Ref<'_, LcnfCode>,
    ) -> R<Obj<LcnfCode>> {
        let mut memo = std::mem::take(&mut self.expr_memo);
        memo.clear();
        let res = self.intr_code_with_memo(rt, sub, &mut memo, root);
        self.expr_memo = memo;
        res
    }

    fn beta_reduce<C: Core>(
        &mut self,
        rt: &mut Rt<MetaHost<C>>,
        params: Ref<'_, Array<LcnfParam>>,
        code: Ref<'_, LcnfCode>,
        args: &[Obj<LcnfArg>],
        must_inline: bool,
    ) -> R<Obj<LcnfCode>> {
        let mut sub = std::mem::take(&mut self.intr_sub);
        sub.clear();
        for (p, a) in params.iter().zip(args.iter()) {
            sub.insert(p.fvar_id().to_owned(), IntrSubst::Arg(a.clone()));
        }
        let res = self.intr_code(rt, &mut sub, code);
        self.intr_sub = sub;
        let code = res?;
        self.update_fun_decl_info(code.borrow(), must_inline);
        Ok(code)
    }

    // ---- DiscrM helpers: findCtor?, withDiscrCtor, simpCtorDiscr? ----

    fn find_ctor<C: Core>(&self, rt: &mut Rt<MetaHost<C>>, fv: Ref<'_, FVarId>) -> SimpR<Option<RustCtorInfo>> {
        if let Some(ctor) = self.discr_ctor.get(fv) {
            return Ok(Some(ctor.clone()));
        }
        if let Some(ld) = self.overlay.find_let(fv) {
            match ld.value().view() {
                LcnfLetValueView::Lit(l) => {
                    if let LcnfLitValueView::Nat(n) = l.value().view() {
                        return Ok(Some(RustCtorInfo::NatVal(n.val().to_owned())));
                    }
                }
                LcnfLetValueView::Const(c) => {
                    let decl_name = c.decl_name().to_owned();
                    let args = c.args().to_owned();
                    let Some(ctor_opt) = env::ctor_val_obj_in_env(rt, self.env.borrow(), decl_name.borrow())? else {
                        return Err(SimpErr::BailToLean);
                    };
                    let Some(val) = ctor_opt else {
                        return Ok(None);
                    };
                    let Some(num_params) = val.borrow().num_params().to_machine::<usize>() else {
                        return Err(SimpErr::BailToLean);
                    };
                    return Ok(Some(RustCtorInfo::Ctor { val, num_params, args }));
                }
                _ => {}
            }
        }
        Ok(None)
    }

    fn push_discr_ctor<C: Core>(
        &mut self,
        rt: &mut Rt<MetaHost<C>>,
        discr: Ref<'_, FVarId>,
        ctor_name: Ref<'_, Name>,
        fields: Ref<'_, Array<LcnfParam>>,
    ) -> SimpR<(Option<RustCtorInfo>, usize)> {
        let Some(Some(ctor_val)) = env::ctor_val_obj_in_env(rt, self.env.borrow(), ctor_name)? else {
            return Err(SimpErr::BailToLean);
        };
        let Some(num_params) = ctor_val.borrow().num_params().to_machine::<usize>() else {
            return Err(SimpErr::BailToLean);
        };
        let induct = ctor_val.borrow().induct().to_owned();
        let saved_ctor_discr_len = self.ctor_discr.len();
        let mut ind_info: Option<(Obj<List<Level>>, SmallVec<[Obj<LcnfArg>; 4]>)> = None;
        if let Some(discr_ty) = self.overlay.get_type(discr) {
            let ty_hb = terms::head_beta(rt, discr_ty)?;
            let (fn_e, app_args) = expr_get_app_fn_and_args(rt, ty_hb.borrow())?;
            if let ExprView::Const(c) = fn_e.borrow().view(rt)? {
                let dn = c.decl_name(rt)?;
                if dn.same(induct.borrow()) || lean_rt::name::eq(dn, induct.borrow()) {
                    if let Some(Some(ind_np)) = env::induct_num_params_in_env(rt, self.env.borrow(), dn)? {
                        if app_args.len() >= ind_np {
                            let mut params_out: SmallVec<[Obj<LcnfArg>; 4]> = SmallVec::with_capacity(ind_np);
                            for a in &app_args[..ind_np] {
                                let arg = match a.borrow().view(rt)? {
                                    ExprView::Fvar(f) => Obj::<LcnfArg>::fvar(f.fvar_id(rt)?.to_owned()),
                                    _ => {
                                        if is_lc_erased_expr(rt, a.borrow())? {
                                            Obj::<LcnfArg>::erased()
                                        } else {
                                            Obj::<LcnfArg>::type_(a.clone())
                                        }
                                    }
                                };
                                params_out.push(arg);
                            }
                            ind_info = Some((c.us(rt)?.to_owned(), params_out));
                        }
                    }
                }
            }
        }
        let info = if let Some((us, params)) = ind_info {
            let mut ctor_args: Vec<Obj<LcnfArg>> = Vec::with_capacity(params.len() + fields.len());
            ctor_args.extend(params);
            for p in fields.iter() {
                ctor_args.push(Obj::<LcnfArg>::fvar(p.fvar_id().to_owned()));
            }
            let args_arr = Obj::array_of(ctor_args.into_iter());
            let kh = ctor_discr_key(ctor_name, args_arr.borrow().len());
            let idx = self.ctor_discr.len();
            self.ctor_discr.push((
                kh,
                CtorDiscrEntry {
                    ctor_name: ctor_name.to_owned(),
                    us,
                    args: args_arr.clone(),
                    discr: discr.to_owned(),
                },
            ));
            self.ctor_discr_index.entry(kh).or_default().push(idx);
            RustCtorInfo::Ctor { val: ctor_val, num_params, args: args_arr }
        } else {
            let mut ctor_args: Vec<Obj<LcnfArg>> = Vec::with_capacity(num_params + fields.len());
            for _ in 0..num_params {
                ctor_args.push(Obj::<LcnfArg>::erased());
            }
            for p in fields.iter() {
                ctor_args.push(Obj::<LcnfArg>::fvar(p.fvar_id().to_owned()));
            }
            RustCtorInfo::Ctor {
                val: ctor_val,
                num_params,
                args: Obj::array_of(ctor_args.into_iter()),
            }
        };
        let prev = self.discr_ctor.insert(discr.to_owned(), info);
        Ok((prev, saved_ctor_discr_len))
    }

    fn pop_discr_ctor(&mut self, discr: Ref<'_, FVarId>, saved: (Option<RustCtorInfo>, usize)) {
        match saved.0 {
            Some(old) => {
                self.discr_ctor.insert(discr.to_owned(), old);
            }
            None => {
                self.discr_ctor.remove(discr);
            }
        }
        while self.ctor_discr.len() > saved.1 {
            if let Some((kh, _)) = self.ctor_discr.pop() {
                if let Some(bucket) = self.ctor_discr_index.get_mut(&kh) {
                    bucket.pop();
                    if bucket.is_empty() {
                        self.ctor_discr_index.remove(&kh);
                    }
                }
            }
        }
    }

    // ---- SimpValue: simpProj?, simpAppApp?, simpCtorDiscr?, applyImplementedBy? ----

    fn simp_value<C: Core>(&mut self, rt: &mut Rt<MetaHost<C>>, e: Ref<'_, LcnfLetValue>) -> SimpR<Option<Obj<LcnfLetValue>>> {
        match e.view() {
            LcnfLetValueView::Proj(p) => {
                let Some(idx) = p.idx().to_machine::<usize>() else {
                    return Err(SimpErr::BailToLean);
                };
                if let Some(RustCtorInfo::Ctor { num_params, args, .. }) = self.find_ctor(rt, p.struct_())? {
                    let ai = num_params + idx;
                    if let Some(arg) = args.borrow().get(ai) {
                        return Ok(Some(arg_to_let_value(arg)));
                    }
                    return Err(SimpErr::BailToLean);
                }
                Ok(None)
            }
            LcnfLetValueView::Fvar(f) => {
                if let Some(ld) = self.overlay.find_let(f.fvar_id()) {
                    match ld.value().view() {
                        LcnfLetValueView::Fvar(f2) => {
                            if f.args().len() > 0 {
                                let mut combined: SmallVec<[Obj<LcnfArg>; 8]> =
                                    SmallVec::with_capacity(f2.args().len() + f.args().len());
                                for a in f2.args().iter() {
                                    combined.push(a.to_owned());
                                }
                                for a in f.args().iter() {
                                    combined.push(a.to_owned());
                                }
                                return Ok(Some(Obj::<LcnfLetValue>::fvar(
                                    f2.fvar_id().to_owned(),
                                    Obj::array_of(combined.into_iter()),
                                )));
                            }
                        }
                        LcnfLetValueView::Const(c2) => {
                            if f.args().len() > 0 {
                                let mut combined: SmallVec<[Obj<LcnfArg>; 8]> =
                                    SmallVec::with_capacity(c2.args().len() + f.args().len());
                                for a in c2.args().iter() {
                                    combined.push(a.to_owned());
                                }
                                for a in f.args().iter() {
                                    combined.push(a.to_owned());
                                }
                                return Ok(Some(Obj::<LcnfLetValue>::const_(
                                    c2.decl_name().to_owned(),
                                    c2.us().to_owned(),
                                    Obj::array_of(combined.into_iter()),
                                )));
                            }
                        }
                        LcnfLetValueView::Erased => {
                            return Ok(Some(Obj::<LcnfLetValue>::erased()));
                        }
                        _ => {}
                    }
                }
                Ok(None)
            }
            LcnfLetValueView::Const(c) => {
                if !self.ctor_discr.is_empty() {
                    let kh = ctor_discr_key(c.decl_name(), c.args().len());
                    if let Some(bucket) = self.ctor_discr_index.get(&kh) {
                        let mut matched: Option<(Obj<FVarId>, Obj<Expr>)> = None;
                        let mut ce_cache: Option<Obj<Expr>> = None;
                        for &idx in bucket.iter().rev() {
                            let entry = &self.ctor_discr[idx].1;
                            if !(entry.ctor_name.borrow().same(c.decl_name())
                                || lean_rt::name::eq(entry.ctor_name.borrow(), c.decl_name()))
                            {
                                continue;
                            }
                            if !ctor_args_quick_match(entry.args.borrow(), c.args()) {
                                continue;
                            }
                            let ce = match ce_cache.as_ref() {
                                Some(x) => x.clone(),
                                None => {
                                    let Some(x) = let_value_to_expr(rt, e)? else { break; };
                                    ce_cache = Some(x.clone());
                                    x
                                }
                            };
                            let entry_lv = Obj::<LcnfLetValue>::const_(
                                entry.ctor_name.clone(),
                                entry.us.clone(),
                                entry.args.clone(),
                            );
                            if let Some(entry_e) = let_value_to_expr(rt, entry_lv.borrow())?
                                && terms::expr_eq(rt, entry_e.borrow(), ce.borrow(), false)?
                            {
                                matched = Some((entry.discr.clone(), ce));
                                break;
                            }
                        }
                        if let Some((discr, ce)) = matched {
                            if let Some(d_ty) = self.overlay.get_type(discr.borrow()) {
                                let ce_ty = self.flush_and_reload(rt, |rt, cc, cs, coc, cos| {
                                    unwrap_est(lean_rt::calls::lcnf_infer_type(rt, ce.clone(), cc, cs, coc, cos, Erased)?)
                                })?;
                                if lean_rt::calls::lcnf_eqv_types(rt, d_ty, ce_ty)? {
                                    return Ok(Some(Obj::<LcnfLetValue>::fvar(discr, Obj::array_of(std::iter::empty()))));
                                }
                            }
                        }
                    }
                }
                if self.implemented_by {
                    let imp_opt = if let Some(cached) = env::impl_by_cache_get(rt, c.decl_name()) {
                        cached
                    } else {
                        let imp = lean_rt::calls::lcnf_get_implemented_by(
                            rt,
                            self.env.clone(),
                            c.decl_name().to_owned(),
                        )?;
                        let val = imp.borrow().get().map(|n| n.to_owned());
                        env::impl_by_cache_insert(rt, c.decl_name().to_owned(), val.clone());
                        val
                    };
                    if let Some(new_name) = imp_opt {
                        return Ok(Some(Obj::<LcnfLetValue>::const_(
                            new_name,
                            c.us().to_owned(),
                            c.args().to_owned(),
                        )));
                    }
                }
                Ok(None)
            }
            _ => Ok(None),
        }
    }

    // ---- etaPolyApp? ----

    fn eta_poly_app<C: Core>(&mut self, rt: &mut Rt<MetaHost<C>>, decl: Ref<'_, LcnfLetDecl>) -> SimpR<Option<Obj<LcnfFunDecl>>> {
        if !self.eta_poly {
            return Ok(None);
        }
        let LcnfLetValueView::Const(c) = decl.value().view() else {
            return Ok(None);
        };
        let decl_name = c.decl_name();
        let args = c.args();
        let Some(meta_opt) = env::compiler::lookup_decl_meta_in_env(rt, self.env.borrow(), decl_name, self.phase)? else {
            return Err(SimpErr::BailToLean);
        };
        let Some((target_arity, _, _)) = meta_opt else {
            return Ok(None);
        };
        if target_arity <= args.len() {
            return Ok(None);
        }
        let Some(const_ty_opt) = env::const_type_in_env(rt, self.env.borrow(), decl_name)? else {
            return Err(SimpErr::BailToLean);
        };
        let Some(const_ty) = const_ty_opt else {
            return Ok(None);
        };
        let is_ir = lean_rt::calls::is_instance_reducible_core(rt, self.env.clone(), decl_name.to_owned())?;
        if is_ir {
            return Ok(None);
        }
        let has_li_obj = unwrap_est(lean_rt::calls::lcnf_has_local_inst(
            rt,
            const_ty,
            self.core_ctx,
            self.core_st,
            Erased,
        )?)?;
        if !has_li_obj.borrow().same(Ref::scalar(1)) {
            return Ok(None);
        }
        let params = self.mk_new_params_lean(rt, decl.type_().to_owned())?;
        let mut full_args: SmallVec<[Obj<LcnfArg>; 8]> = SmallVec::with_capacity(args.len() + params.borrow().len());
        for a in args.iter() {
            full_args.push(a.to_owned());
        }
        for p in params.borrow().iter() {
            full_args.push(Obj::<LcnfArg>::fvar(p.fvar_id().to_owned()));
        }
        let aux_val = Obj::<LcnfLetValue>::const_(
            decl_name.to_owned(),
            c.us().to_owned(),
            Obj::array_of(full_args.into_iter()),
        );
        let aux_ty = self.infer_let_value_type(rt, aux_val.borrow())?;
        let aux_bn = self.overlay.mk_fresh_binder_name(self.overlay.name_x.clone());
        let aux_decl = self.overlay.mk_let_decl(aux_bn, aux_ty, aux_val);
        let aux_fv = aux_decl.borrow().fvar_id().to_owned();
        let body = Obj::<LcnfCode>::let_(aux_decl, Obj::<LcnfCode>::return_(aux_fv));
        let fun_decl = self.mk_aux_fun_decl(rt, params, body, self.overlay.name_f.clone())?;
        self.add_fvar_subst(decl.fvar_id(), fun_decl.borrow().fvar_id());
        self.overlay.erase_let_id(decl.fvar_id());
        self.mark_simplified();
        Ok(Some(fun_decl))
    }

    // ---- inlineCandidate? ----

    fn inline_candidate<C: Core>(
        &mut self,
        rt: &mut Rt<MetaHost<C>>,
        orig_e: Ref<'_, LcnfLetValue>,
    ) -> SimpR<Option<InlineCandidate>> {
        let mut owned_e: Option<Obj<LcnfLetValue>> = None;
        let mut must_inline = false;
        if let LcnfLetValueView::Const(c) = orig_e.view()
            && is_name_simple(c.decl_name(), b"inline")
            && c.args().len() == 2
            && let LcnfArgView::Fvar(arg_fv) = c.args().get(1).unwrap().view()
        {
            must_inline = true;
            if let Some(fd) = self.overlay.find_fun_decl_prime(arg_fv.fvar_id()) {
                owned_e = Some(Obj::<LcnfLetValue>::fvar(
                    fd.borrow().fvar_id().to_owned(),
                    Obj::array_of(std::iter::empty()),
                ));
            } else if let Some(ld) = self.overlay.find_let(arg_fv.fvar_id()) {
                let lv = ld.value().to_owned();
                // `inline` of a let-bound constant: Lean's `inlineCandidate?` checks it against the current module's
                // declarations (`getLocalDecl?`) and reports a constructor or a non-local declaration.
                if let LcnfLetValueView::Const(_) = lv.borrow().view() {
                    return Err(SimpErr::BailToLean);
                }
                owned_e = Some(lv);
            } else {
                return Err(SimpErr::BailToLean);
            }
        }
        let e = owned_e.as_ref().map_or(orig_e, |o| o.borrow());
        match e.view() {
            LcnfLetValueView::Const(c) => {
                if !self.inline_defs {
                    return Ok(None);
                }
                let decl_name = c.decl_name();
                let args = c.args();
                let cached = match env::simp_decl_cache_get(rt, decl_name) {
                    Some(env::SimpDeclCacheEntry::NotInlineNormal) if !must_inline => {
                        return Ok(None);
                    }
                    Some(entry @ (env::SimpDeclCacheEntry::None | env::SimpDeclCacheEntry::Code { .. })) => {
                        entry
                    }
                    None | Some(env::SimpDeclCacheEntry::NotInlineNormal) => {
                        let Some(lookup) = env::compiler::lookup_decl_for_inline_in_env(
                            rt,
                            self.env.borrow(),
                            decl_name,
                            self.phase,
                            self.small_threshold,
                            must_inline,
                        )? else {
                            return Err(SimpErr::BailToLean);
                        };
                        let entry = match lookup {
                            env::InlineDeclLookup::Never => env::SimpDeclCacheEntry::None,
                            env::InlineDeclLookup::NotInlineNormal => {
                                env::SimpDeclCacheEntry::NotInlineNormal
                            }
                            env::InlineDeclLookup::Code(decl_obj) => {
                                let decl = decl_obj.borrow();
                                match decl.value().view() {
                                    LcnfDeclValueView::Code(code_wrap) => {
                                        let code = code_wrap.code();
                                        let inline_attr = decl.inline_attr().get().map(|k| k.view());
                                        let is_if_reduce = matches!(inline_attr, Some(LcnfInlineAttributeKindView::InlineIfReduce));
                                        if !is_if_reduce && decl.recursive() {
                                            env::SimpDeclCacheEntry::None
                                        } else {
                                            let attr_or_small = match inline_attr {
                                                Some(LcnfInlineAttributeKindView::AlwaysInline)
                                                | Some(LcnfInlineAttributeKindView::Inline)
                                                | Some(LcnfInlineAttributeKindView::InlineIfReduce) => true,
                                                Some(LcnfInlineAttributeKindView::Noinline) => false,
                                                _ => code_size_le(code, self.small_threshold),
                                            };
                                            let should_inline_normal = if !attr_or_small {
                                                false
                                            } else if self.phase == 0 {
                                                let sig_name = decl.to_signature().name();
                                                if name_ends_with_override(sig_name) {
                                                    false
                                                } else {
                                                    let Some(is_inst) = env::is_instance_in_env(rt, self.env.borrow(), sig_name)? else {
                                                        return Err(SimpErr::BailToLean);
                                                    };
                                                    !is_inst
                                                }
                                            } else {
                                                true
                                            };
                                            env::SimpDeclCacheEntry::Code {
                                                decl: decl.to_owned(),
                                                is_if_reduce,
                                                should_inline_normal,
                                            }
                                        }
                                    }
                                    LcnfDeclValueView::Extern(_) => env::SimpDeclCacheEntry::None,
                                }
                            }
                        };
                        env::simp_decl_cache_insert(rt, decl_name.to_owned(), entry.clone());
                        entry
                    }
                };
                let env::SimpDeclCacheEntry::Code { decl, is_if_reduce, should_inline_normal } = cached else {
                    return Ok(None);
                };
                if !must_inline && !should_inline_normal {
                    return Ok(None);
                }
                let decl_ref = decl.borrow();
                let LcnfDeclValueView::Code(code_wrap) = decl_ref.value().view() else {
                    return Ok(None);
                };
                let code = code_wrap.code();
                let sig = decl_ref.to_signature();
                let params = sig.params();
                if !must_inline && !self.inline_partial && args.len() < params.len() {
                    return Ok(None);
                }
                if is_if_reduce {
                    let Some(param_idx) = decl_is_cases_on_param(params, code) else {
                        return Ok(None);
                    };
                    if param_idx >= args.len() {
                        return Ok(None);
                    }
                    let LcnfArgView::Fvar(arg_fv) = args.get(param_idx).unwrap().view() else {
                        return Ok(None);
                    };
                    let Some(ld) = self.overlay.find_let(arg_fv.fvar_id()) else {
                        return Ok(None);
                    };
                    let LcnfLetValueView::Const(cc) = ld.value().view() else {
                        return Ok(None);
                    };
                    let Some(is_ctor) = env::is_ctor_in_env(rt, self.env.borrow(), cc.decl_name())? else {
                        return Err(SimpErr::BailToLean);
                    };
                    if !is_ctor {
                        return Ok(None);
                    }
                }
                let (inst_params, inst_code, inst_type) =
                    if c.us().uncons().is_some() && sig.level_params().uncons().is_some() {
                        let ps = sig.level_params();
                        let us = c.us();
                        let ip = instantiate_pure_params_levels(rt, params, ps, us)?;
                        let ic = instantiate_pure_code_levels(rt, code, ps, us)?;
                        let it = terms::levels::instantiate_list::<C, false>(rt, sig.type_(), ps, us)?;
                        (ip, ic, it)
                    } else {
                        (params.to_owned(), code.to_owned(), sig.type_().to_owned())
                    };
                Ok(Some(InlineCandidate {
                    params: inst_params,
                    value: inst_code,
                    f_type: inst_type,
                    args: args.to_owned(),
                    recursive: decl_ref.recursive(),
                }))
            }
            LcnfLetValueView::Fvar(f) => {
                let Some(fd) = self.overlay.find_fun_decl_prime(f.fvar_id()) else {
                    return Ok(None);
                };
                if !must_inline && f.args().len() == 0 {
                    return Ok(None);
                }
                if !must_inline && !self.should_inline_local(fd.borrow()) {
                    return Ok(None);
                }
                let Some(f_type) = self.overlay.get_type(f.fvar_id()) else {
                    return Err(SimpErr::BailToLean);
                };
                Ok(Some(InlineCandidate {
                    params: fd.borrow().params().to_owned(),
                    value: fd.borrow().value().to_owned(),
                    f_type,
                    args: f.args().to_owned(),
                    recursive: false,
                }))
            }
            _ => Ok(None),
        }
    }

    // ---- Auxiliary creators that may need type inference ----

    fn arg_to_expr_lean<C: Core>(&mut self, rt: &mut Rt<MetaHost<C>>, arg: Ref<'_, LcnfArg>) -> R<Obj<Expr>> {
        match arg.view() {
            LcnfArgView::Fvar(f) => Ok(terms::constructors::mk_fvar(f.fvar_id().to_owned())),
            LcnfArgView::Type(t) => Ok(t.expr().to_owned()),
            LcnfArgView::Erased => self.overlay.erased_expr(rt),
        }
    }

    fn instantiate_rev_range_args_lean<C: Core>(
        &mut self,
        rt: &mut Rt<MetaHost<C>>,
        e: Ref<'_, Expr>,
        start: usize,
        end: usize,
        args: &[Obj<LcnfArg>],
    ) -> R<Obj<Expr>> {
        if start >= end {
            return Ok(e.to_owned());
        }
        let mut exprs: SmallVec<[Obj<Expr>; 8]> = SmallVec::with_capacity(end - start);
        for a in &args[start..end] {
            exprs.push(self.arg_to_expr_lean(rt, a.borrow())?);
        }
        let refs: SmallVec<[Ref<'_, Expr>; 8]> = exprs.iter().map(|x| x.borrow()).collect();
        terms::instantiate(rt, e, 0, &refs, true)
    }

    /// Native port of `Lean.Compiler.LCNF.InferType.Pure.inferAppTypeCore` (zero overlay flush).
    fn infer_app_type_lean<C: Core>(
        &mut self,
        rt: &mut Rt<MetaHost<C>>,
        mut f_ty: Obj<Expr>,
        args: &[Obj<LcnfArg>],
    ) -> R<Obj<Expr>> {
        let mut j = 0usize;
        for i in 0..args.len() {
            f_ty = terms::head_beta(rt, f_ty)?;
            if let ExprView::ForallE(f) = f_ty.borrow().view(rt)? {
                f_ty = f.body(rt)?.to_owned();
            } else {
                f_ty = self.instantiate_rev_range_args_lean(rt, f_ty.borrow(), j, i, args)?;
                f_ty = terms::head_beta(rt, f_ty)?;
                if let ExprView::ForallE(f) = f_ty.borrow().view(rt)? {
                    j = i;
                    f_ty = f.body(rt)?.to_owned();
                } else {
                    return self.overlay.any_expr(rt);
                }
            }
        }
        f_ty = self.instantiate_rev_range_args_lean(rt, f_ty.borrow(), j, args.len(), args)?;
        terms::head_beta(rt, f_ty)
    }

    /// Native port of `Lean.Compiler.LCNF.Code.inferType` for pure LCNF (zero overlay flush).
    fn code_infer_type_lean<C: Core>(
        &mut self,
        rt: &mut Rt<MetaHost<C>>,
        mut code: Ref<'_, LcnfCode>,
    ) -> SimpR<Obj<Expr>> {
        loop {
            match code.view() {
                LcnfCodeView::Let(c) => code = c.k(),
                LcnfCodeView::Fun(c) => code = c.k(),
                LcnfCodeView::Jp(c) => code = c.k(),
                LcnfCodeView::Return(r) => {
                    let Some(ty) = self.overlay.get_type(r.fvar_id()) else {
                        return Err(SimpErr::BailToLean);
                    };
                    return Ok(ty);
                }
                LcnfCodeView::Jmp(j) => {
                    let Some(f_ty) = self.overlay.get_type(j.fvar_id()) else {
                        return Err(SimpErr::BailToLean);
                    };
                    let args: SmallVec<[Obj<LcnfArg>; 8]> = j.args().iter().map(|a| a.to_owned()).collect();
                    return Ok(self.infer_app_type_lean(rt, f_ty, &args)?);
                }
                LcnfCodeView::Unreach(u) => return Ok(u.type_().to_owned()),
                LcnfCodeView::Cases(c) => return Ok(c.cases().result_type().to_owned()),
                _ => return Err(SimpErr::BailToLean),
            }
        }
    }

    /// Native port of `Lean.Compiler.LCNF.InferType.Pure.mkForallParams` (zero overlay flush).
    fn mk_forall_params_lean<C: Core>(
        &mut self,
        rt: &mut Rt<MetaHost<C>>,
        params: Ref<'_, Array<LcnfParam>>,
        body_ty: Ref<'_, Expr>,
    ) -> R<Obj<Expr>> {
        let n = params.len();
        if n == 0 {
            return Ok(body_ty.to_owned());
        }
        let mut xs: SmallVec<[Obj<Expr>; 8]> = SmallVec::with_capacity(n);
        for p in params.iter() {
            xs.push(terms::constructors::mk_fvar(p.fvar_id().to_owned()));
        }
        let xrefs: SmallVec<[Ref<'_, Expr>; 8]> = xs.iter().map(|x| x.borrow()).collect();
        let mut b = terms::abstract_(rt, body_ty, &xrefs)?;
        for i in (0..n).rev() {
            let p = params.get(i).unwrap();
            let bn = p.binder_name().to_owned();
            let ty = if i == 0 {
                p.type_().to_owned()
            } else {
                terms::abstract_(rt, p.type_(), &xrefs[..i])?
            };
            b = terms::constructors::mk_binding(rt, FORALL, bn, ty, b, 0)?;
        }
        Ok(b)
    }

    /// Native port of `Lean.Compiler.LCNF.joinTypes?` / `joinTypes`.
    fn join_types_opt_lean<C: Core>(
        &mut self,
        rt: &mut Rt<MetaHost<C>>,
        a: Obj<Expr>,
        b: Obj<Expr>,
    ) -> R<Option<Obj<Expr>>> {
        if is_lc_erased_expr(rt, a.borrow())? || is_lc_erased_expr(rt, b.borrow())? {
            return Ok(Some(self.overlay.erased_expr(rt)?));
        }
        if a.borrow().same(b.borrow()) || terms::expr_eq(rt, a.borrow(), b.borrow(), false)? {
            return Ok(Some(a));
        }
        let a2 = terms::head_beta(rt, a.clone())?;
        let b2 = terms::head_beta(rt, b.clone())?;
        let a_changed = !a.borrow().same(a2.borrow()) && !terms::expr_eq(rt, a.borrow(), a2.borrow(), false)?;
        let b_changed = !b.borrow().same(b2.borrow()) && !terms::expr_eq(rt, b.borrow(), b2.borrow(), false)?;
        if a_changed || b_changed {
            return self.join_types_opt_lean(rt, a2, b2);
        }
        if let ExprView::Mdata(m) = a.borrow().view(rt)? {
            let inner = m.expr(rt)?.to_owned();
            return self.join_types_opt_lean(rt, inner, b);
        }
        if let ExprView::Mdata(m) = b.borrow().view(rt)? {
            let inner = m.expr(rt)?.to_owned();
            return self.join_types_opt_lean(rt, a, inner);
        }
        match (a.borrow().view(rt)?, b.borrow().view(rt)?) {
            (ExprView::App(aa), ExprView::App(bb)) => {
                let (af, ax) = (aa.fn_(rt)?.to_owned(), aa.arg(rt)?.to_owned());
                let (bf, bx) = (bb.fn_(rt)?.to_owned(), bb.arg(rt)?.to_owned());
                if let Some(jf) = self.join_types_opt_lean(rt, af, bf)?
                    && let Some(jx) = self.join_types_opt_lean(rt, ax, bx)?
                {
                    Ok(Some(terms::constructors::mk_app(rt, jf, jx)?))
                } else {
                    Ok(Some(self.overlay.any_expr(rt)?))
                }
            }
            (ExprView::ForallE(aa), ExprView::ForallE(bb)) => {
                let (n, ad, ab) = (aa.binder_name(rt)?.to_owned(), aa.binder_type(rt)?.to_owned(), aa.body(rt)?.to_owned());
                let (bd, bb_body) = (bb.binder_type(rt)?.to_owned(), bb.body(rt)?.to_owned());
                if let Some(jd) = self.join_types_opt_lean(rt, ad, bd)? {
                    let jb = self.join_types_lean(rt, ab, bb_body)?;
                    Ok(Some(terms::constructors::mk_binding(rt, FORALL, n, jd, jb, 0)?))
                } else {
                    Ok(Some(self.overlay.any_expr(rt)?))
                }
            }
            (ExprView::Lam(aa), ExprView::Lam(bb)) => {
                let (n, ad, ab) = (aa.binder_name(rt)?.to_owned(), aa.binder_type(rt)?.to_owned(), aa.body(rt)?.to_owned());
                let (bd, bb_body) = (bb.binder_type(rt)?.to_owned(), bb.body(rt)?.to_owned());
                if let Some(jd) = self.join_types_opt_lean(rt, ad, bd)? {
                    let jb = self.join_types_lean(rt, ab, bb_body)?;
                    Ok(Some(terms::constructors::mk_binding(rt, LAM, n, jd, jb, 0)?))
                } else {
                    Ok(Some(self.overlay.any_expr(rt)?))
                }
            }
            _ => Ok(None),
        }
    }

    fn join_types_lean<C: Core>(
        &mut self,
        rt: &mut Rt<MetaHost<C>>,
        a: Obj<Expr>,
        b: Obj<Expr>,
    ) -> R<Obj<Expr>> {
        match self.join_types_opt_lean(rt, a, b)? {
            Some(j) => Ok(j),
            None => self.overlay.any_expr(rt),
        }
    }

    /// Native port of `Lean.Compiler.LCNF.mkCasesResultType` (zero overlay flush).
    fn mk_cases_result_type_lean<C: Core>(
        &mut self,
        rt: &mut Rt<MetaHost<C>>,
        alts: Ref<'_, Array<LcnfAlt>>,
    ) -> SimpR<Obj<Expr>> {
        if alts.len() == 0 {
            return Err(SimpErr::BailToLean);
        }
        let mut res = self.code_infer_type_lean(rt, alt_code(alts.get(0).unwrap()))?;
        for i in 1..alts.len() {
            let next_ty = self.code_infer_type_lean(rt, alt_code(alts.get(i).unwrap()))?;
            res = self.join_types_lean(rt, res, next_ty)?;
        }
        Ok(res)
    }

    /// Native port of `Lean.Compiler.LCNF.mkNewParams` (zero overlay flush).
    fn mk_new_params_lean<C: Core>(
        &mut self,
        rt: &mut Rt<MetaHost<C>>,
        mut ty: Obj<Expr>,
    ) -> R<Obj<Array<LcnfParam>>> {
        let mut xs: SmallVec<[Obj<Expr>; 8]> = SmallVec::new();
        let mut ps: SmallVec<[Obj<LcnfParam>; 8]> = SmallVec::new();
        loop {
            if let ExprView::ForallE(f) = ty.borrow().view(rt)? {
                let d_raw = f.binder_type(rt)?.to_owned();
                let b_next = f.body(rt)?.to_owned();
                let d = if xs.is_empty() {
                    d_raw
                } else {
                    let xrefs: SmallVec<[Ref<'_, Expr>; 8]> = xs.iter().map(|x| x.borrow()).collect();
                    terms::instantiate(rt, d_raw.borrow(), 0, &xrefs, true)?
                };
                let borrow = is_marked_borrowed_lean(rt, d.borrow())?;
                let p = self.overlay.mk_aux_param(d, borrow);
                xs.push(terms::constructors::mk_fvar(p.borrow().fvar_id().to_owned()));
                ps.push(p);
                ty = b_next;
            } else {
                let inst = if xs.is_empty() {
                    ty
                } else {
                    let xrefs: SmallVec<[Ref<'_, Expr>; 8]> = xs.iter().map(|x| x.borrow()).collect();
                    terms::instantiate(rt, ty.borrow(), 0, &xrefs, true)?
                };
                let hb = terms::head_beta(rt, inst.clone())?;
                if !inst.borrow().same(hb.borrow()) && !terms::expr_eq(rt, inst.borrow(), hb.borrow(), false)? {
                    xs.clear();
                    ty = hb;
                } else {
                    return Ok(Obj::array_of(ps.into_iter()));
                }
            }
        }
    }

    /// Native port of `Lean.Compiler.LCNF.instantiateForall` (pure, zero overlay flush).
    fn instantiate_forall_lean<C: Core>(
        &mut self,
        rt: &mut Rt<MetaHost<C>>,
        mut ty: Obj<Expr>,
        xs: &[Obj<Expr>],
    ) -> SimpR<Obj<Expr>> {
        let mut j = 0usize;
        for i in 0..xs.len() {
            let mut cur = ty.clone();
            if !matches!(cur.borrow().view(rt)?, ExprView::ForallE(_)) {
                if j < i {
                    let refs: SmallVec<[Ref<'_, Expr>; 8]> = xs[j..i].iter().map(|x| x.borrow()).collect();
                    cur = terms::instantiate(rt, cur.borrow(), 0, &refs, true)?;
                    j = i;
                }
                cur = terms::head_beta(rt, cur)?;
            }
            if let ExprView::ForallE(f) = cur.borrow().view(rt)? {
                ty = f.body(rt)?.to_owned();
            } else {
                return Err(SimpErr::BailToLean);
            }
        }
        if j < xs.len() {
            let refs: SmallVec<[Ref<'_, Expr>; 8]> = xs[j..].iter().map(|x| x.borrow()).collect();
            ty = terms::instantiate(rt, ty.borrow(), 0, &refs, true)?;
        }
        Ok(ty)
    }

    /// Native port of `Lean.Compiler.LCNF.FunDecl.etaExpand` (zero overlay flush for single-exit).
    fn fun_decl_eta_expand_lean<C: Core>(
        &mut self,
        rt: &mut Rt<MetaHost<C>>,
        decl: Obj<LcnfFunDecl>,
    ) -> SimpR<Obj<LcnfFunDecl>> {
        if !one_exit_point_quick(decl.borrow().value()) {
            return self.flush_and_reload(rt, |rt, cc, cs, coc, cos| {
                unwrap_est(lean_rt::calls::lcnf_fun_decl_eta_expand(rt, decl, cc, cs, coc, cos, Erased)?)
            });
        }
        let d_ty = decl.borrow().type_().to_owned();
        let d_params = decl.borrow().params().to_owned();
        let d_val = decl.borrow().value().to_owned();
        let p_fvars: SmallVec<[Obj<Expr>; 8]> = d_params
            .borrow()
            .iter()
            .map(|p| terms::constructors::mk_fvar(p.fvar_id().to_owned()))
            .collect();
        let val_ty = self.instantiate_forall_lean(rt, d_ty.clone(), &p_fvars)?;
        let ps_new = self.mk_new_params_lean(rt, val_ty)?;
        let mut all_params: Vec<Obj<LcnfParam>> = Vec::with_capacity(d_params.borrow().len() + ps_new.borrow().len());
        for p in d_params.borrow().iter() {
            all_params.push(p.to_owned());
        }
        let mut xs_args: SmallVec<[Obj<LcnfArg>; 8]> = SmallVec::with_capacity(ps_new.borrow().len());
        for p in ps_new.borrow().iter() {
            xs_args.push(Obj::<LcnfArg>::fvar(p.fvar_id().to_owned()));
            all_params.push(p.to_owned());
        }
        let new_val = self.code_bind_single_exit(rt, d_val.borrow(), &mut |this, rt, fv| {
            let lv = Obj::<LcnfLetValue>::fvar(fv, Obj::array_of(xs_args.iter().cloned()));
            let aux_ty = this.infer_let_value_type(rt, lv.borrow())?;
            let aux_bn = this.overlay.mk_fresh_binder_name(this.overlay.name_x.clone());
            let aux_decl = this.overlay.mk_let_decl(aux_bn, aux_ty, lv);
            let aux_fv = aux_decl.borrow().fvar_id().to_owned();
            Ok(Obj::<LcnfCode>::let_(aux_decl, Obj::<LcnfCode>::return_(aux_fv)))
        })?;
        Ok(self.update_fun_decl(decl.borrow(), d_ty, Obj::array_of(all_params.into_iter()), new_val))
    }

    fn infer_let_value_type<C: Core>(&mut self, rt: &mut Rt<MetaHost<C>>, v: Ref<'_, LcnfLetValue>) -> SimpR<Obj<Expr>> {
        match v.view() {
            LcnfLetValueView::Erased => Ok(self.overlay.erased_expr(rt)?),
            LcnfLetValueView::Lit(l) => match l.value().view() {
                LcnfLitValueView::Nat(_) => Ok(self.overlay.nat_expr(rt)?),
                LcnfLitValueView::Str(_) => Ok(terms::mk_const(rt, Obj::<Name>::of_str("String"), Obj::list_of(std::iter::empty()))?),
                LcnfLitValueView::Uint8(_) => Ok(terms::mk_const(rt, Obj::<Name>::of_str("UInt8"), Obj::list_of(std::iter::empty()))?),
                LcnfLitValueView::Uint16(_) => Ok(terms::mk_const(rt, Obj::<Name>::of_str("UInt16"), Obj::list_of(std::iter::empty()))?),
                LcnfLitValueView::Uint32(_) => Ok(terms::mk_const(rt, Obj::<Name>::of_str("UInt32"), Obj::list_of(std::iter::empty()))?),
                LcnfLitValueView::Uint64(_) => Ok(terms::mk_const(rt, Obj::<Name>::of_str("UInt64"), Obj::list_of(std::iter::empty()))?),
                LcnfLitValueView::Usize(_) => Ok(terms::mk_const(rt, Obj::<Name>::of_str("USize"), Obj::list_of(std::iter::empty()))?),
            },
            LcnfLetValueView::Fvar(f) => {
                let Some(f_ty) = self.overlay.get_type(f.fvar_id()) else {
                    return Err(SimpErr::BailToLean);
                };
                if f.args().len() == 0 {
                    return Ok(f_ty);
                }
                let args: SmallVec<[Obj<LcnfArg>; 8]> = f.args().iter().map(|a| a.to_owned()).collect();
                Ok(self.infer_app_type_lean(rt, f_ty, &args)?)
            }
            LcnfLetValueView::Const(_) => {
                let Some(e) = let_value_to_expr(rt, v)? else {
                    return Err(SimpErr::BailToLean);
                };
                self.flush_and_reload(rt, |rt, cc, cs, coc, cos| {
                    unwrap_est(lean_rt::calls::lcnf_infer_type(rt, e, cc, cs, coc, cos, Erased)?)
                })
            }
            _ => Err(SimpErr::BailToLean),
        }
    }

    fn mk_aux_fun_decl<C: Core>(
        &mut self,
        rt: &mut Rt<MetaHost<C>>,
        params: Obj<Array<LcnfParam>>,
        code: Obj<LcnfCode>,
        prefix: Obj<Name>,
    ) -> SimpR<Obj<LcnfFunDecl>> {
        let code_ty = self.code_infer_type_lean(rt, code.borrow())?;
        let ty = if params.borrow().len() == 0 {
            code_ty
        } else {
            self.mk_forall_params_lean(rt, params.borrow(), code_ty.borrow())?
        };
        let bn = self.overlay.mk_fresh_binder_name(prefix);
        Ok(self.overlay.mk_fun_decl(bn, ty, params, code))
    }

    // ---- Code.bind (for inlineApp?) ----

    fn code_bind_single_exit<C: Core>(
        &mut self,
        rt: &mut Rt<MetaHost<C>>,
        code: Ref<'_, LcnfCode>,
        f: &mut impl FnMut(&mut Self, &mut Rt<MetaHost<C>>, Obj<FVarId>) -> SimpR<Obj<LcnfCode>>,
    ) -> SimpR<Obj<LcnfCode>> {
        match code.view() {
            LcnfCodeView::Let(c) => {
                let nk = self.code_bind_single_exit(rt, c.k(), f)?;
                Ok(Obj::<LcnfCode>::let_(c.decl().to_owned(), nk))
            }
            LcnfCodeView::Fun(c) => {
                let nk = self.code_bind_single_exit(rt, c.k(), f)?;
                Ok(Obj::<LcnfCode>::fun(c.decl().to_owned(), nk))
            }
            LcnfCodeView::Cases(c) => {
                let cs = c.cases();
                let alts = cs.alts();
                let mut nalts: SmallVec<[Obj<LcnfAlt>; 4]> = SmallVec::with_capacity(alts.len());
                for alt in alts.iter() {
                    match alt.view() {
                        LcnfAltView::Alt(a) => {
                            let nk = self.code_bind_single_exit(rt, a.code(), f)?;
                            nalts.push(Obj::<LcnfAlt>::alt(
                                a.ctor_name().to_owned(),
                                a.params().to_owned(),
                                nk,
                            ));
                        }
                        LcnfAltView::Default(a) => {
                            let nk = self.code_bind_single_exit(rt, a.code(), f)?;
                            nalts.push(Obj::<LcnfAlt>::default(nk));
                        }
                        LcnfAltView::CtorAlt(a) => {
                            let nk = self.code_bind_single_exit(rt, a.code(), f)?;
                            nalts.push(Obj::<LcnfAlt>::ctor_alt(a.info().to_owned(), nk));
                        }
                    }
                }
                let nalts_arr = Obj::array_of(nalts.into_iter());
                let res_ty = self.mk_cases_result_type_lean(rt, nalts_arr.borrow())?;
                Ok(Obj::<LcnfCode>::cases(Obj::<LcnfCases>::new(
                    cs.type_name().to_owned(),
                    res_ty,
                    cs.discr().to_owned(),
                    nalts_arr,
                )))
            }
            LcnfCodeView::Return(r) => f(self, rt, r.fvar_id().to_owned()),
            _ => Err(SimpErr::BailToLean),
        }
    }

    fn code_bind_to_jmp<C: Core>(
        &mut self,
        rt: &mut Rt<MetaHost<C>>,
        code: Ref<'_, LcnfCode>,
        jp_fv: Ref<'_, FVarId>,
        bound_jps: &mut FVarSet,
    ) -> SimpR<Obj<LcnfCode>> {
        match code.view() {
            LcnfCodeView::Let(c) => {
                let nk = self.code_bind_to_jmp(rt, c.k(), jp_fv, bound_jps)?;
                Ok(Obj::<LcnfCode>::let_(c.decl().to_owned(), nk))
            }
            LcnfCodeView::Fun(c) => {
                let nk = self.code_bind_to_jmp(rt, c.k(), jp_fv, bound_jps)?;
                Ok(Obj::<LcnfCode>::fun(c.decl().to_owned(), nk))
            }
            LcnfCodeView::Jp(c) => {
                let fd = c.decl();
                let nval = self.code_bind_to_jmp(rt, fd.value(), jp_fv, bound_jps)?;
                let nval_ty = self.code_infer_type_lean(rt, nval.borrow())?;
                let nty = if fd.params().len() == 0 {
                    nval_ty
                } else {
                    self.mk_forall_params_lean(rt, fd.params(), nval_ty.borrow())?
                };
                let nfd = self.update_fun_decl(fd, nty, fd.params().to_owned(), nval);
                bound_jps.insert(fd.fvar_id());
                let nk = self.code_bind_to_jmp(rt, c.k(), jp_fv, bound_jps)?;
                Ok(Obj::<LcnfCode>::jp(nfd, nk))
            }
            LcnfCodeView::Cases(c) => {
                let cs = c.cases();
                let alts = cs.alts();
                if alts.len() == 0 {
                    return Err(SimpErr::BailToLean);
                }
                let mut nalts: SmallVec<[Obj<LcnfAlt>; 8]> = SmallVec::with_capacity(alts.len());
                for alt in alts.iter() {
                    match alt.view() {
                        LcnfAltView::Alt(a) => {
                            let nk = self.code_bind_to_jmp(rt, a.code(), jp_fv, bound_jps)?;
                            nalts.push(Obj::<LcnfAlt>::alt(
                                a.ctor_name().to_owned(),
                                a.params().to_owned(),
                                nk,
                            ));
                        }
                        LcnfAltView::Default(a) => {
                            let nk = self.code_bind_to_jmp(rt, a.code(), jp_fv, bound_jps)?;
                            nalts.push(Obj::<LcnfAlt>::default(nk));
                        }
                        LcnfAltView::CtorAlt(a) => {
                            let nk = self.code_bind_to_jmp(rt, a.code(), jp_fv, bound_jps)?;
                            nalts.push(Obj::<LcnfAlt>::ctor_alt(a.info().to_owned(), nk));
                        }
                    }
                }
                let nalts_arr = Obj::array_of(nalts.into_iter());
                let res_ty = self.mk_cases_result_type_lean(rt, nalts_arr.borrow())?;
                Ok(Obj::<LcnfCode>::cases(Obj::<LcnfCases>::new(
                    cs.type_name().to_owned(),
                    res_ty,
                    cs.discr().to_owned(),
                    nalts_arr,
                )))
            }
            LcnfCodeView::Return(r) => Ok(Obj::<LcnfCode>::jmp(
                jp_fv.to_owned(),
                Obj::array_of(std::iter::once(Obj::<LcnfArg>::fvar(r.fvar_id().to_owned()))),
            )),
            LcnfCodeView::Jmp(j) => {
                if !bound_jps.contains(j.fvar_id()) {
                    return Err(SimpErr::BailToLean);
                }
                Ok(code.to_owned())
            }
            LcnfCodeView::Unreach(u) => {
                let aux_p = self.overlay.mk_aux_param(u.type_().to_owned(), false);
                let jmp_code = Obj::<LcnfCode>::jmp(
                    jp_fv.to_owned(),
                    Obj::array_of(std::iter::once(Obj::<LcnfArg>::fvar(aux_p.borrow().fvar_id().to_owned()))),
                );
                let new_ty = self.code_infer_type_lean(rt, jmp_code.borrow())?;
                self.overlay.erase_param_id(aux_p.borrow().fvar_id());
                Ok(Obj::<LcnfCode>::unreach(new_ty))
            }
            _ => Err(SimpErr::BailToLean),
        }
    }

    // ---- specializePartialApp & inlineApp? ----

    fn specialize_partial_app<C: Core>(
        &mut self,
        rt: &mut Rt<MetaHost<C>>,
        info: &InlineCandidate,
    ) -> SimpR<Obj<LcnfFunDecl>> {
        let mut sub: FVarMap<IntrSubst> = FVarMap::new();
        let params = info.params.borrow();
        let args = info.args.borrow();
        for i in 0..args.len() {
            sub.insert(
                params.get(i).unwrap().fvar_id().to_owned(),
                IntrSubst::Arg(args.get(i).unwrap().to_owned()),
            );
        }
        let mut params_new: SmallVec<[Obj<LcnfParam>; 8]> = SmallVec::with_capacity(params.len() - args.len());
        for i in args.len()..params.len() {
            let p = params.get(i).unwrap();
            let nty = self.intr_expr_go(rt, &sub, p.type_())?;
            let np = self.overlay.mk_aux_param(nty, false);
            sub.insert(p.fvar_id().to_owned(), IntrSubst::Fvar(np.borrow().fvar_id().to_owned()));
            params_new.push(np);
        }
        let code = self.intr_code(rt, &mut sub, info.value.borrow())?;
        self.update_fun_decl_info(code.borrow(), false);
        self.mk_aux_fun_decl(rt, Obj::array_of(params_new.into_iter()), code, self.overlay.name_f.clone())
    }

    fn inline_app<C: Core>(
        &mut self,
        rt: &mut Rt<MetaHost<C>>,
        let_decl: Ref<'_, LcnfLetDecl>,
        k: Ref<'_, LcnfCode>,
    ) -> SimpR<Option<Obj<LcnfCode>>> {
        let Some(info) = self.inline_candidate(rt, let_decl.value())? else {
            return Ok(None);
        };
        let inlined_const: Option<(Obj<Name>, Option<u64>)> =
            if let LcnfLetValueView::Const(c) = let_decl.value().view() {
                let dn = c.decl_name();
                let prev = self.inline_stack_occs.get(dn).copied();
                let num_occs = prev.unwrap_or(0) + 1;
                if info.recursive {
                    let is_if_reduce = env::compiler::lookup_decl_meta_in_env(rt, self.env.borrow(), dn, self.phase)?
                        .flatten()
                        .map(|(_, _, is_ifr)| is_ifr)
                        .unwrap_or(false);
                    if is_if_reduce && num_occs > self.max_rec_inline_if_reduce {
                        return Err(SimpErr::BailToLean);
                    }
                }
                self.inline_stack_occs.insert(dn.to_owned(), num_occs);
                Some((dn.to_owned(), prev))
            } else {
                None
            };

        let res = (|| -> SimpR<Obj<LcnfCode>> {
            let fvar_id = let_decl.fvar_id();
            let num_args = info.args.borrow().len();
            let arity = info.params.borrow().len();
            if num_args < arity {
                let fun_decl = self.specialize_partial_app(rt, &info)?;
                self.add_fvar_subst(fvar_id, fun_decl.borrow().fvar_id());
                self.mark_simplified();
                let next_code = Obj::<LcnfCode>::fun(fun_decl, k.to_owned());
                return self.simp_code(rt, next_code.borrow());
            }
            let head_args: SmallVec<[Obj<LcnfArg>; 8]> =
                (0..arity).map(|i| info.args.borrow().get(i).unwrap().to_owned()).collect();
            let code = self.beta_reduce(rt, info.params.borrow(), info.value.borrow(), &head_args, false)?;
            if code_is_return_of(k, fvar_id) && num_args == arity {
                self.mark_simplified();
                return self.simp_code(rt, code.borrow());
            }
            let code = self.simp_code(rt, code.borrow())?;
            let simp_k = |this: &mut Self, rt: &mut Rt<MetaHost<C>>, result: Obj<FVarId>| -> SimpR<Obj<LcnfCode>> {
                if num_args > arity {
                    let tail_args: SmallVec<[Obj<LcnfArg>; 8]> = (arity..num_args)
                        .map(|i| info.args.borrow().get(i).unwrap().to_owned())
                        .collect();
                    let lv = Obj::<LcnfLetValue>::fvar(result, Obj::array_of(tail_args.into_iter()));
                    let ty = this.infer_let_value_type(rt, lv.borrow())?;
                    let bn = this.overlay.mk_fresh_binder_name(this.overlay.name_x.clone());
                    let decl = this.overlay.mk_let_decl(bn, ty, lv);
                    this.add_fvar_subst(fvar_id, decl.borrow().fvar_id());
                    let next_code = Obj::<LcnfCode>::let_(decl, k.to_owned());
                    this.simp_code(rt, next_code.borrow())
                } else {
                    this.add_fvar_subst(fvar_id, result.borrow());
                    this.simp_code(rt, k)
                }
            };
            self.mark_simplified();
            if one_exit_point_quick(code.borrow()) {
                self.code_bind_single_exit(rt, code.borrow(), &mut |this, rt, fv| {
                    this.used.insert(fv.borrow());
                    simp_k(this, rt, fv)
                })
            } else {
                let f_ty = info.f_type.clone();
                let expected_ty = self.infer_app_type_lean(rt, f_ty, &head_args)?;
                let hb = terms::head_beta(rt, expected_ty.clone())?;
                if matches!(hb.borrow().view(rt)?, ExprView::ForallE(_)) {
                    let aux_fun = self.mk_aux_fun_decl(rt, Obj::array_of(std::iter::empty()), code, self.overlay.name_f.clone())?;
                    let aux_fun = self.fun_decl_eta_expand_lean(rt, aux_fun)?;
                    let aux_fv = aux_fun.borrow().fvar_id().to_owned();
                    let nk = simp_k(self, rt, aux_fv)?;
                    Ok(self.attach_code_decls(&[Obj::<LcnfCodeDecl>::fun(aux_fun)], nk))
                } else {
                    let jp_param = self.overlay.mk_aux_param(expected_ty, false);
                    let jp_p_fv = jp_param.borrow().fvar_id().to_owned();
                    let jp_val = simp_k(self, rt, jp_p_fv)?;
                    let jp_decl = self.mk_aux_fun_decl(
                        rt,
                        Obj::array_of(std::iter::once(jp_param)),
                        jp_val,
                        self.overlay.name_jp.clone(),
                    )?;
                    let jp_fv = jp_decl.borrow().fvar_id().to_owned();
                    let mut bound_jps = FVarSet::new();
                    let bound_code = self.code_bind_to_jmp(rt, code.borrow(), jp_fv.borrow(), &mut bound_jps)?;
                    Ok(Obj::<LcnfCode>::jp(jp_decl, bound_code))
                }
            }
        })();

        if let Some((dn, prev)) = inlined_const {
            match prev {
                Some(v) => {
                    self.inline_stack_occs.insert(dn, v);
                }
                None => {
                    self.inline_stack_occs.remove(dn.borrow());
                }
            }
        }
        res.map(Some)
    }

    // ---- inlineProjInst? (fully in-overlay) ----

    fn follow_proj_chain_to_const(
        &self,
        start: Ref<'_, FVarId>,
        projs: &mut SmallVec<[usize; 4]>,
    ) -> Option<(Obj<Name>, Obj<List<Level>>, Obj<Array<LcnfArg>>)> {
        let mut cur = start;
        loop {
            let d = self.overlay.find_let(cur)?;
            match d.value().view() {
                LcnfLetValueView::Proj(p) => {
                    let idx = p.idx().to_machine::<usize>()?;
                    projs.push(idx);
                    cur = p.struct_();
                }
                LcnfLetValueView::Const(c) => {
                    return Some((c.decl_name().to_owned(), c.us().to_owned(), c.args().to_owned()));
                }
                _ => return None,
            }
        }
    }

    fn inline_proj_inst<C: Core>(
        &mut self,
        rt: &mut Rt<MetaHost<C>>,
        e: Ref<'_, LcnfLetValue>,
    ) -> SimpR<Option<(Vec<Obj<LcnfCodeDecl>>, Obj<FVarId>)>> {
        let LcnfLetValueView::Proj(p) = e.view() else {
            return Ok(None);
        };
        let Some(idx_u) = p.idx().to_machine::<usize>() else {
            return Err(SimpErr::BailToLean);
        };
        let Some(s_ty) = self.overlay.get_type(p.struct_()) else {
            return Err(SimpErr::BailToLean);
        };
        let Some(s_head_const) = expr_head_const_lean(rt, s_ty.borrow())? else {
            return Ok(None);
        };
        let Some(is_cls) = env::is_class_in_env(rt, self.env.borrow(), s_head_const.borrow())? else {
            return Err(SimpErr::BailToLean);
        };
        if !is_cls {
            return Ok(None);
        }
        let mono = self.phase != 0;
        let core = super::metam::CoreArgs { ctx: self.core_ctx, state: self.core_st };
        let field_is_class = self.overlay.with_core(rt, core.state, SimpErr::BailToLean, |rt| {
            let env = core.state.with_value(rt, |s| s.env().to_owned());
            let checked_env = Env::resolve(rt, env.borrow())?;
            Ok(proj_field_is_class(rt, checked_env, core, s_ty.borrow(), idx_u, mono)?)
        })?;
        self.env = self.core_st.with_value(rt, |st| st.env().to_owned());
        match field_is_class {
            Some(true) => return Ok(None),
            Some(false) => {}
            None => return Err(SimpErr::BailToLean),
        }
        let mut projs: SmallVec<[usize; 4]> = smallvec::smallvec![idx_u];
        let mut cur_fv = p.struct_().to_owned();
        let mut decls: Vec<Obj<LcnfCodeDecl>> = Vec::new();
        let erase_decls = |this: &mut Self, code: Option<Ref<'_, LcnfCode>>, ds: &[Obj<LcnfCodeDecl>]| {
            if let Some(c) = code {
                this.overlay.erase_code(c);
            }
            for d in ds {
                match d.borrow().view() {
                    LcnfCodeDeclView::Let(x) => this.overlay.erase_let_id(x.decl().fvar_id()),
                    LcnfCodeDeclView::Fun(x) => this.overlay.erase_fun_decl(x.decl(), true),
                    LcnfCodeDeclView::Jp(x) => this.overlay.erase_fun_decl(x.decl(), true),
                    _ => {}
                }
            }
        };
        loop {
            let Some((decl_name, us, args)) = self.follow_proj_chain_to_const(cur_fv.borrow(), &mut projs) else {
                erase_decls(self, None, &decls);
                return Ok(None);
            };
            match env::ctor_num_params_in_env(rt, self.env.borrow(), decl_name.borrow())? {
                Some(Some(num_params)) => {
                    let Some(proj_i) = projs.pop() else {
                        erase_decls(self, None, &decls);
                        return Err(SimpErr::BailToLean);
                    };
                    let arg_idx = num_params + proj_i;
                    if arg_idx >= args.borrow().len() {
                        erase_decls(self, None, &decls);
                        return Err(SimpErr::BailToLean);
                    }
                    let next_fv = match args.borrow().get(arg_idx).unwrap().view() {
                        LcnfArgView::Fvar(fv) => fv.fvar_id().to_owned(),
                        LcnfArgView::Erased | LcnfArgView::Type(_) => {
                            let aux = self.overlay.mk_let_decl_erased(rt)?;
                            let fv = aux.borrow().fvar_id().to_owned();
                            decls.push(Obj::<LcnfCodeDecl>::let_(aux));
                            fv
                        }
                    };
                    if projs.is_empty() {
                        return Ok(Some((decls, next_fv)));
                    }
                    cur_fv = next_fv;
                }
                Some(None) => {
                    let decl_opt = if self.phase == 0 {
                        env::compiler::lookup_base_decl_in_env(rt, self.env.borrow(), decl_name.borrow())?
                    } else {
                        env::compiler::lookup_mono_decl_in_env(rt, self.env.borrow(), decl_name.borrow())?
                    };
                    let Some(decl_opt) = decl_opt else {
                        erase_decls(self, None, &decls);
                        return Err(SimpErr::BailToLean);
                    };
                    let Some(decl) = decl_opt.borrow().get() else {
                        erase_decls(self, None, &decls);
                        return Ok(None);
                    };
                    let LcnfDeclValueView::Code(code_wrap) = decl.value().view() else {
                        erase_decls(self, None, &decls);
                        return Ok(None);
                    };
                    let sig = decl.to_signature();
                    if decl.recursive() || sig.params().len() != args.borrow().len() {
                        erase_decls(self, None, &decls);
                        return Ok(None);
                    }
                    let (inst_params, inst_code) =
                        if us.borrow().uncons().is_some() && sig.level_params().uncons().is_some() {
                            let ip = instantiate_pure_params_levels(rt, sig.params(), sig.level_params(), us.borrow())?;
                            let ic = instantiate_pure_code_levels(rt, code_wrap.code(), sig.level_params(), us.borrow())?;
                            (ip, ic)
                        } else {
                            (sig.params().to_owned(), code_wrap.code().to_owned())
                        };
                    let arg_vec: SmallVec<[Obj<LcnfArg>; 8]> = args.borrow().iter().map(|a| a.to_owned()).collect();
                    let reduced = self.beta_reduce(rt, inst_params.borrow(), inst_code.borrow(), &arg_vec, true)?;
                    let mut code_cur = reduced.borrow();
                    let ret_fv = loop {
                        match code_cur.view() {
                            LcnfCodeView::Let(x) => {
                                decls.push(Obj::<LcnfCodeDecl>::let_(x.decl().to_owned()));
                                code_cur = x.k();
                            }
                            LcnfCodeView::Fun(x) => {
                                decls.push(Obj::<LcnfCodeDecl>::fun(x.decl().to_owned()));
                                code_cur = x.k();
                            }
                            LcnfCodeView::Return(r) => break Some(r.fvar_id().to_owned()),
                            _ => {
                                erase_decls(self, Some(code_cur), &decls);
                                break None;
                            }
                        }
                    };
                    let Some(next_fv) = ret_fv else {
                        return Ok(None);
                    };
                    cur_fv = next_fv;
                }
                None => {
                    erase_decls(self, None, &decls);
                    return Err(SimpErr::BailToLean);
                }
            }
        }
    }

    // ---- inlineJp? ----

    fn inline_jp<C: Core>(
        &mut self,
        rt: &mut Rt<MetaHost<C>>,
        fv: Ref<'_, FVarId>,
        args: Ref<'_, Array<LcnfArg>>,
    ) -> SimpR<Option<Obj<LcnfCode>>> {
        let Some(fd) = self.overlay.find_fun(fv).map(|d| d.to_owned()) else {
            return Ok(None);
        };
        if !self.should_inline_local(fd.borrow()) {
            return Ok(None);
        }
        self.mark_simplified();
        let arg_vec: SmallVec<[Obj<LcnfArg>; 8]> = args.iter().map(|a| a.to_owned()).collect();
        let code = self.beta_reduce(rt, fd.borrow().params(), fd.borrow().value(), &arg_vec, false)?;
        Ok(Some(code))
    }

    // ---- simpCasesOnCtor? & addDefaultAlt ----

    fn simp_cases_on_ctor<C: Core>(
        &mut self,
        rt: &mut Rt<MetaHost<C>>,
        cases: Ref<'_, LcnfCases>,
    ) -> SimpR<Option<Obj<LcnfCode>>> {
        let Some(discr) = self.norm_fvar(cases.discr()).map(|d| d.to_owned()) else {
            return Ok(Some(self.overlay.mk_return_erased(rt)?));
        };
        let Some(ctor_info) = self.find_ctor(rt, discr.borrow())? else {
            return Ok(None);
        };
        let ctor_name = ctor_info.ctor_name();
        let Some(ctor_val_opt) = env::ctor_val_obj_in_env(rt, self.env.borrow(), ctor_name.borrow())? else {
            return Err(SimpErr::BailToLean);
        };
        let Some(ctor_val) = ctor_val_opt else {
            return Ok(None);
        };
        let induct = ctor_val.borrow().induct();
        if !(cases.type_name().same(induct) || lean_rt::name::eq(cases.type_name(), induct)) {
            return Ok(None);
        }
        let alts = cases.alts();
        let mut match_idx: Option<usize> = None;
        let mut default_idx: Option<usize> = None;
        for (i, alt) in alts.iter().enumerate() {
            match alt.view() {
                LcnfAltView::Alt(a) => {
                    if a.ctor_name().same(ctor_name.borrow()) || lean_rt::name::eq(a.ctor_name(), ctor_name.borrow()) {
                        match_idx = Some(i);
                        break;
                    }
                }
                LcnfAltView::Default(_) => {
                    if default_idx.is_none() {
                        default_idx = Some(i);
                    }
                }
                _ => {}
            }
        }
        let Some(sel_idx) = match_idx.or(default_idx) else {
            return Err(SimpErr::BailToLean);
        };
        for (i, alt) in alts.iter().enumerate() {
            if i == sel_idx {
                continue;
            }
            match alt.view() {
                LcnfAltView::Alt(a) => {
                    self.overlay.erase_params(a.params());
                    self.overlay.erase_code(a.code());
                }
                LcnfAltView::Default(a) => self.overlay.erase_code(a.code()),
                LcnfAltView::CtorAlt(a) => self.overlay.erase_code(a.code()),
            }
        }
        self.mark_simplified();
        let sel_alt = alts.get(sel_idx).unwrap();
        match sel_alt.view() {
            LcnfAltView::Default(a) => Ok(Some(self.simp_code(rt, a.code())?)),
            LcnfAltView::Alt(a) => {
                let params = a.params();
                let k = a.code();
                match ctor_info {
                    RustCtorInfo::Ctor { num_params, args, .. } => {
                        let args_ref = args.borrow();
                        let n_fields = args_ref.len().saturating_sub(num_params);
                        for i in 0..params.len().min(n_fields) {
                            let p = params.get(i).unwrap();
                            let field = args_ref.get(num_params + i).unwrap();
                            self.subst.insert(p.fvar_id().to_owned(), field.to_owned());
                        }
                        let nk = self.simp_code(rt, k)?;
                        self.overlay.erase_params(params);
                        Ok(Some(nk))
                    }
                    RustCtorInfo::NatVal(n) => {
                        if n.borrow().to_machine::<u64>() == Some(0) {
                            return Ok(Some(self.simp_code(rt, k)?));
                        }
                        let Some(nv) = n.borrow().to_machine::<u64>() else {
                            return Err(SimpErr::BailToLean);
                        };
                        let nat_ty = self.overlay.nat_expr(rt)?;
                        let bn = self.overlay.mk_fresh_binder_name(self.overlay.name_x.clone());
                        let lit_val = Obj::<LcnfLetValue>::lit(Obj::<LcnfLitValue>::nat(Obj::of_u64(nv - 1)));
                        let aux_decl = self.overlay.mk_let_decl(bn, nat_ty, lit_val);
                        if params.len() == 0 {
                            return Err(SimpErr::BailToLean);
                        }
                        self.add_fvar_subst(params.get(0).unwrap().fvar_id(), aux_decl.borrow().fvar_id());
                        let nk = self.simp_code(rt, k)?;
                        self.overlay.erase_params(params);
                        Ok(Some(Obj::<LcnfCode>::let_(aux_decl, nk)))
                    }
                }
            }
            _ => Err(SimpErr::BailToLean),
        }
    }

    fn add_default_alt<C: Core>(
        &mut self,
        rt: &mut Rt<MetaHost<C>>,
        alts: SmallVec<[Obj<LcnfAlt>; 8]>,
    ) -> R<SmallVec<[Obj<LcnfAlt>; 8]>> {
        if alts.len() <= 1 {
            return Ok(alts);
        }
        let has_no_used_params = |alt: Ref<'_, LcnfAlt>| match alt.view() {
            LcnfAltView::Alt(a) => a.params().iter().all(|p| !self.used.contains(p.fvar_id())),
            LcnfAltView::Default(_) => true,
            LcnfAltView::CtorAlt(_) => unreachable!("a pure alternative"),
        };
        let root = alts.iter().position(|a| matches!(a.borrow().view(), LcnfAltView::Default(_)))
            .or_else(|| alts.iter().position(|a| has_no_used_params(a.borrow())));
        let Some(root) = root else { return Ok(alts) };
        let root_code = alt_code(alts[root].borrow()).to_owned();
        let mut equivalent = SmallVec::<[usize; 8]>::new();
        for (i, alt) in alts.iter().enumerate() {
            if i != root && has_no_used_params(alt.borrow())
                && code_alpha_eqv(rt, alt_code(alt.borrow()), root_code.borrow())?
            {
                equivalent.push(i);
            }
        }
        if equivalent.is_empty() {
            return Ok(alts);
        }
        self.mark_simplified();
        let mut equivalents = equivalent.into_iter().peekable();
        let mut result = SmallVec::with_capacity(alts.len());
        for (i, alt) in alts.into_iter().enumerate() {
            if i == root {
                if let LcnfAltView::Alt(a) = alt.borrow().view() {
                    self.overlay.erase_params(a.params());
                }
            } else if equivalents.next_if_eq(&i).is_some() {
                if let LcnfAltView::Alt(a) = alt.borrow().view() {
                    self.overlay.erase_params(a.params());
                }
                self.overlay.erase_code(alt_code(alt.borrow()));
            } else {
                result.push(alt);
            }
        }
        result.push(Obj::<LcnfAlt>::default(root_code));
        Ok(result)
    }

    // ---- Main mutual recursive simpFunDecl & simp ----


    fn simp_fun_or_jp<C: Core>(
        &mut self,
        rt: &mut Rt<MetaHost<C>>,
        code: Ref<'_, LcnfCode>,
        is_fun: bool,
        orig_decl: Ref<'_, LcnfFunDecl>,
        k: Ref<'_, LcnfCode>,
    ) -> SimpR<Obj<LcnfCode>> {
                let mut decl = orig_decl.to_owned();
                let to_be_inlined = self.is_once_or_must_inline(decl.borrow().fvar_id());
                if to_be_inlined {
                    decl = self.norm_fun_decl(rt, decl.borrow())?;
                } else {
                    if is_fun && get_arrow_arity(rt, decl.borrow().type_().to_owned())? > decl.borrow().params().len() {
                        decl = self.norm_fun_decl(rt, decl.borrow())?;
                        decl = self.fun_decl_eta_expand_lean(rt, decl)?;
                        self.mark_simplified();
                    }
                    decl = self.simp_fun_decl(rt, decl.borrow())?;
                }
                let nk = self.simp_code(rt, k)?;
                if self.used.contains(decl.borrow().fvar_id()) {
                    if to_be_inlined {
                        super::lcnf::visit_used_code(decl.borrow().value(), &mut |id| { self.used.insert(id); });
                    }
                    if decl.borrow().same(orig_decl) && nk.borrow().same(k) {
                        Ok(code.to_owned())
                    } else if is_fun {
                        Ok(Obj::<LcnfCode>::fun(decl, nk))
                    } else {
                        Ok(Obj::<LcnfCode>::jp(decl, nk))
                    }
                } else {
                    self.overlay.erase_fun_decl(decl.borrow(), true);
                    self.mark_simplified();
                    Ok(nk)
                }
    }

    fn simp_fun_decl<C: Core>(&mut self, rt: &mut Rt<MetaHost<C>>, decl: Ref<'_, LcnfFunDecl>) -> SimpR<Obj<LcnfFunDecl>> {
        let nty = self.norm_expr(rt, decl.type_())?;
        let nps = self.norm_params(rt, decl.params())?;
        let nval = self.simp_code(rt, decl.value())?;
        Ok(self.update_fun_decl(decl, nty, nps, nval))
    }

    fn simp_code<C: Core>(&mut self, rt: &mut Rt<MetaHost<C>>, code: Ref<'_, LcnfCode>) -> SimpR<Obj<LcnfCode>> {
        if self.max_rec_depth != 0 && self.rec_depth == self.max_rec_depth {
            return Err(SimpErr::BailToLean);
        }
        self.rec_depth += 1;
        let res = self.simp_code_inner(rt, code);
        self.rec_depth -= 1;
        res
    }

    fn simp_code_inner<C: Core>(&mut self, rt: &mut Rt<MetaHost<C>>, code: Ref<'_, LcnfCode>) -> SimpR<Obj<LcnfCode>> {
        match code.view() {
            LcnfCodeView::Let(c) => {
                let base_decl = c.decl();
                let k = c.k();
                let mut decl = self.norm_let_decl(rt, base_decl)?;
                if !decl.borrow().same(base_decl) && !pure_let_decl_eq(rt, base_decl, decl.borrow())? {
                    self.mark_simplified();
                }
                if let Some(val) = self.simp_value(rt, decl.borrow().value())? {
                    self.mark_simplified();
                    let ty = decl.borrow().type_().to_owned();
                    decl = self.update_let_decl(decl.borrow(), ty, val);
                }
                if is_lc_erased_expr(rt, decl.borrow().type_())?
                    && !matches!(decl.borrow().value().view(), LcnfLetValueView::Erased)
                {
                    self.subst.insert(decl.borrow().fvar_id().to_owned(), Obj::<LcnfArg>::erased());
                    self.overlay.erase_let_id(decl.borrow().fvar_id());
                    self.mark_simplified();
                    return self.simp_code(rt, k);
                }
                if let LcnfLetValueView::Const(cc) = decl.borrow().value().view() {
                    let fallback_to_lean = if self.builtin_only_folders {
                        match super::lcnf_const_fold::try_builtin_constant_fold(
                            rt,
                            self.env.borrow(),
                            self.phase,
                            &mut self.overlay,
                            cc.decl_name(),
                            cc.args(),
                        )? {
                            super::lcnf_const_fold::ConstFoldOut::None => false,
                            super::lcnf_const_fold::ConstFoldOut::Folded { mut aux, value } => {
                                let ty = decl.borrow().type_().to_owned();
                                let new_decl = self.update_let_decl(decl.borrow(), ty, value);
                                aux.push(Obj::<LcnfCodeDecl>::let_(new_decl));
                                self.mark_simplified();
                                let nk = self.simp_code(rt, k)?;
                                return Ok(self.attach_code_decls(&aux, nk));
                            }
                            super::lcnf_const_fold::ConstFoldOut::FallbackToLean => true,
                        }
                    } else {
                        smap_contains_name(self.folders.borrow(), cc.decl_name())
                    };
                    if fallback_to_lean {
                        let d_owned = decl.clone();
                        let folders = self.folders.clone();
                        let folded = self.flush_and_reload(rt, |rt, cc, cs, coc, cos| {
                            unwrap_est(lean_rt::calls::lcnf_apply_folders(
                                rt,
                                d_owned,
                                folders.borrow(),
                                cc,
                                cs,
                                coc,
                                cos,
                                Erased,
                            )?)
                        })?;
                        if let Some(arr) = folded.borrow().get() {
                            self.mark_simplified();
                            let nk = self.simp_code(rt, k)?;
                            let decls: Vec<Obj<LcnfCodeDecl>> = arr.iter().map(|d| d.to_owned()).collect();
                            return Ok(self.attach_code_decls(&decls, nk));
                        }
                    }
                }
                if let Some(fun_decl) = self.eta_poly_app(rt, decl.borrow())? {
                    let next = Obj::<LcnfCode>::fun(fun_decl, k.to_owned());
                    return self.simp_code(rt, next.borrow());
                }
                if let LcnfLetValueView::Fvar(f) = decl.borrow().value().view()
                    && f.args().len() == 0
                {
                    let target = f.fvar_id().to_owned();
                    self.add_fvar_subst(decl.borrow().fvar_id(), target.borrow());
                    self.overlay.erase_let_id(decl.borrow().fvar_id());
                    self.mark_simplified();
                    return self.simp_code(rt, k);
                }
                if let Some(inlined) = self.inline_app(rt, decl.borrow(), k)? {
                    self.overlay.erase_let_id(decl.borrow().fvar_id());
                    self.mark_simplified();
                    return Ok(inlined);
                }
                if let Some((decls, res_fv)) = self.inline_proj_inst(rt, decl.borrow().value())? {
                    self.add_fvar_subst(decl.borrow().fvar_id(), res_fv.borrow());
                    self.overlay.erase_let_id(decl.borrow().fvar_id());
                    self.mark_simplified();
                    let nk = self.simp_code(rt, k)?;
                    return Ok(self.attach_code_decls(&decls, nk));
                }
                let nk = self.simp_code(rt, k)?;
                if self.used.contains(decl.borrow().fvar_id()) {
                    super::lcnf::visit_used_let_value(decl.borrow().value(), &mut |id| { self.used.insert(id); });
                    if decl.borrow().same(base_decl) && nk.borrow().same(k) {
                        Ok(code.to_owned())
                    } else {
                        Ok(Obj::<LcnfCode>::let_(decl, nk))
                    }
                } else {
                    self.overlay.erase_let_id(decl.borrow().fvar_id());
                    self.mark_simplified();
                    Ok(nk)
                }
            }
            LcnfCodeView::Fun(c) => self.simp_fun_or_jp(rt, code, true, c.decl(), c.k()),
            LcnfCodeView::Jp(c) => self.simp_fun_or_jp(rt, code, false, c.decl(), c.k()),
            LcnfCodeView::Return(r) => match self.norm_fvar(r.fvar_id()).map(|x| x.to_owned()) {
                None => Ok(self.overlay.mk_return_erased(rt)?),
                Some(fv) => {
                    self.used.insert(fv.borrow());
                    if fv.borrow().same(r.fvar_id()) {
                        Ok(code.to_owned())
                    } else {
                        Ok(Obj::<LcnfCode>::return_(fv))
                    }
                }
            },
            LcnfCodeView::Unreach(u) => {
                let nty = self.norm_expr(rt, u.type_())?;
                if nty.borrow().same(u.type_()) {
                    Ok(code.to_owned())
                } else {
                    Ok(Obj::<LcnfCode>::unreach(nty))
                }
            }
            LcnfCodeView::Jmp(j) => match self.norm_fvar(j.fvar_id()).map(|x| x.to_owned()) {
                None => Ok(self.overlay.mk_return_erased(rt)?),
                Some(fv) => {
                    let nargs = self.norm_args(rt, j.args())?;
                    if let Some(inlined) = self.inline_jp(rt, fv.borrow(), nargs.borrow())? {
                        return self.simp_code(rt, inlined.borrow());
                    }
                    self.used.insert(fv.borrow());
                    super::lcnf::visit_used_args(nargs.borrow(), &mut |id| { self.used.insert(id); });
                    if fv.borrow().same(j.fvar_id()) && nargs.borrow().same(j.args()) {
                        Ok(code.to_owned())
                    } else {
                        Ok(Obj::<LcnfCode>::jmp(fv, nargs))
                    }
                }
            },
            LcnfCodeView::Cases(c) => {
                let cs = c.cases();
                if let Some(res) = self.simp_cases_on_ctor(rt, cs)? {
                    return Ok(res);
                }
                let Some(discr) = self.norm_fvar(cs.discr()).map(|d| d.to_owned()) else {
                    return Ok(self.overlay.mk_return_erased(rt)?);
                };
                let result_ty = self.norm_expr(rt, cs.result_type())?;
                let alts = cs.alts();
                let mut nalts: SmallVec<[Obj<LcnfAlt>; 8]> = SmallVec::with_capacity(alts.len());
                let mut alts_changed = false;
                for alt in alts.iter() {
                    match alt.view() {
                        LcnfAltView::Alt(a) => {
                            let k = a.code();
                            let ps = a.params();
                            let mut has_empty_ind = false;
                            if !matches!(k.view(), LcnfCodeView::Unreach(_)) {
                                for p in ps.iter() {
                                    if let Some(head) = expr_head_const_lean(rt, p.type_())? {
                                        let Some(no_ctors) =
                                            env::induct_has_no_ctors_in_env(rt, self.env.borrow(), head.borrow())?
                                        else {
                                            return Err(SimpErr::BailToLean);
                                        };
                                        if no_ctors {
                                            has_empty_ind = true;
                                            break;
                                        }
                                    }
                                }
                            }
                            if has_empty_ind {
                                let ty = self.code_infer_type_lean(rt, k)?;
                                self.overlay.erase_code(k);
                                self.mark_simplified();
                                alts_changed = true;
                                nalts.push(Obj::<LcnfAlt>::alt(
                                    a.ctor_name().to_owned(),
                                    ps.to_owned(),
                                    Obj::<LcnfCode>::unreach(ty),
                                ));
                            } else {
                                let saved = self.push_discr_ctor(rt, discr.borrow(), a.ctor_name(), ps)?;
                                let nk = self.simp_code(rt, k);
                                self.pop_discr_ctor(discr.borrow(), saved);
                                let nk = nk?;
                                if nk.borrow().same(k) {
                                    nalts.push(alt.to_owned());
                                } else {
                                    alts_changed = true;
                                    nalts.push(Obj::<LcnfAlt>::alt(a.ctor_name().to_owned(), ps.to_owned(), nk));
                                }
                            }
                        }
                        LcnfAltView::Default(a) => {
                            let nk = self.simp_code(rt, a.code())?;
                            if nk.borrow().same(a.code()) {
                                nalts.push(alt.to_owned());
                            } else {
                                alts_changed = true;
                                nalts.push(Obj::<LcnfAlt>::default(nk));
                            }
                        }
                        LcnfAltView::CtorAlt(_) => return Err(SimpErr::BailToLean),
                    }
                }
                let prev_len = nalts.len();
                let nalts = self.add_default_alt(rt, nalts)?;
                if nalts.len() != prev_len {
                    alts_changed = true;
                }
                if nalts.len() == 1 {
                    match nalts[0].borrow().view() {
                        LcnfAltView::Default(a) => return Ok(a.code().to_owned()),
                        LcnfAltView::Alt(a) => {
                            if !a.params().iter().any(|p| self.used.contains(p.fvar_id())) {
                                self.overlay.erase_params(a.params());
                                self.mark_simplified();
                                return Ok(a.code().to_owned());
                            }
                        }
                        _ => {}
                    }
                }
                if nalts.iter().all(|alt| {
                    let k = match alt.borrow().view() {
                        LcnfAltView::Alt(a) => a.code(),
                        LcnfAltView::Default(a) => a.code(),
                        LcnfAltView::CtorAlt(a) => a.code(),
                    };
                    matches!(k.view(), LcnfCodeView::Unreach(_))
                }) {
                    for alt in &nalts {
                        if let LcnfAltView::Alt(a) = alt.borrow().view() {
                            self.overlay.erase_params(a.params());
                        }
                    }
                    self.mark_simplified();
                    return Ok(Obj::<LcnfCode>::unreach(result_ty));
                }
                self.used.insert(discr.borrow());
                if !alts_changed
                    && result_ty.borrow().same(cs.result_type())
                    && discr.borrow().same(cs.discr())
                {
                    Ok(code.to_owned())
                } else {
                    let nalts_arr = if alts_changed {
                        Obj::array_of(nalts.into_iter())
                    } else {
                        alts.to_owned()
                    };
                    Ok(Obj::<LcnfCode>::cases(Obj::<LcnfCases>::new(
                        cs.type_name().to_owned(),
                        result_ty,
                        discr,
                        nalts_arr,
                    )))
                }
            }
            _ => Err(SimpErr::BailToLean),
        }
    }

    // ---- Code.applyRenaming ----

    fn apply_renaming_param(&mut self, p: Ref<'_, LcnfParam>) -> Obj<LcnfParam> {
        if let Some(bn) = self.binder_renaming.get(p.fvar_id()).cloned() {
            let np = Obj::<LcnfParam>::new(p.fvar_id().to_owned(), bn, p.type_().to_owned(), p.borrow());
            self.overlay.add_param_update(np.clone());
            np
        } else {
            p.to_owned()
        }
    }

    fn apply_renaming_let(&mut self, d: Ref<'_, LcnfLetDecl>) -> Obj<LcnfLetDecl> {
        if let Some(bn) = self.binder_renaming.get(d.fvar_id()).cloned() {
            let nd = Obj::<LcnfLetDecl>::new(
                d.fvar_id().to_owned(),
                bn,
                d.type_().to_owned(),
                d.value().to_owned(),
            );
            self.overlay.add_let_update(nd.clone());
            nd
        } else {
            d.to_owned()
        }
    }

    fn apply_renaming_fun(&mut self, d: Ref<'_, LcnfFunDecl>) -> Obj<LcnfFunDecl> {
        let new_bn = self.binder_renaming.get(d.fvar_id()).cloned();
        let d_with_bn = if let Some(bn) = new_bn {
            let nd = Obj::<LcnfFunDecl>::new(
                d.fvar_id().to_owned(),
                bn,
                d.params().to_owned(),
                d.type_().to_owned(),
                d.value().to_owned(),
            );
            self.overlay.add_fun_update(nd.clone());
            nd
        } else {
            d.to_owned()
        };
        let nval = self.apply_renaming_code(d_with_bn.borrow().value());
        self.update_fun_decl(
            d_with_bn.borrow(),
            d_with_bn.borrow().type_().to_owned(),
            d_with_bn.borrow().params().to_owned(),
            nval,
        )
    }

    fn apply_renaming_code(&mut self, code: Ref<'_, LcnfCode>) -> Obj<LcnfCode> {
        match code.view() {
            LcnfCodeView::Let(c) => {
                let nd = self.apply_renaming_let(c.decl());
                let nk = self.apply_renaming_code(c.k());
                if nd.borrow().same(c.decl()) && nk.borrow().same(c.k()) {
                    code.to_owned()
                } else {
                    Obj::<LcnfCode>::let_(nd, nk)
                }
            }
            LcnfCodeView::Fun(c) => {
                let nd = self.apply_renaming_fun(c.decl());
                let nk = self.apply_renaming_code(c.k());
                if nd.borrow().same(c.decl()) && nk.borrow().same(c.k()) {
                    code.to_owned()
                } else {
                    Obj::<LcnfCode>::fun(nd, nk)
                }
            }
            LcnfCodeView::Jp(c) => {
                let nd = self.apply_renaming_fun(c.decl());
                let nk = self.apply_renaming_code(c.k());
                if nd.borrow().same(c.decl()) && nk.borrow().same(c.k()) {
                    code.to_owned()
                } else {
                    Obj::<LcnfCode>::jp(nd, nk)
                }
            }
            LcnfCodeView::Cases(c) => {
                let cs = c.cases();
                let alts = cs.alts();
                let mut nalts: SmallVec<[Obj<LcnfAlt>; 8]> = SmallVec::with_capacity(alts.len());
                let mut changed = false;
                for alt in alts.iter() {
                    match alt.view() {
                        LcnfAltView::Default(a) => {
                            let nk = self.apply_renaming_code(a.code());
                            if nk.borrow().same(a.code()) {
                                nalts.push(alt.to_owned());
                            } else {
                                changed = true;
                                nalts.push(Obj::<LcnfAlt>::default(nk));
                            }
                        }
                        LcnfAltView::Alt(a) => {
                            let mut nps: SmallVec<[Obj<LcnfParam>; 8]> =
                                SmallVec::with_capacity(a.params().len());
                            let mut ps_changed = false;
                            for p in a.params().iter() {
                                let np = self.apply_renaming_param(p);
                                if !np.borrow().same(p) {
                                    ps_changed = true;
                                }
                                nps.push(np);
                            }
                            let nk = self.apply_renaming_code(a.code());
                            if !ps_changed && nk.borrow().same(a.code()) {
                                nalts.push(alt.to_owned());
                            } else {
                                changed = true;
                                let nps_arr = if ps_changed {
                                    Obj::array_of(nps.into_iter())
                                } else {
                                    a.params().to_owned()
                                };
                                nalts.push(Obj::<LcnfAlt>::alt(a.ctor_name().to_owned(), nps_arr, nk));
                            }
                        }
                        LcnfAltView::CtorAlt(a) => {
                            let nk = self.apply_renaming_code(a.code());
                            if nk.borrow().same(a.code()) {
                                nalts.push(alt.to_owned());
                            } else {
                                changed = true;
                                nalts.push(Obj::<LcnfAlt>::ctor_alt(a.info().to_owned(), nk));
                            }
                        }
                    }
                }
                if !changed {
                    code.to_owned()
                } else {
                    Obj::<LcnfCode>::cases(Obj::<LcnfCases>::new(
                        cs.type_name().to_owned(),
                        cs.result_type().to_owned(),
                        cs.discr().to_owned(),
                        Obj::array_of(nalts.into_iter()),
                    ))
                }
            }
            _ => code.to_owned(),
        }
    }

    // ---- Native `Lean.Compiler.LCNF.Simp.simpJpCases?` + in-overlay `reduceJpArity` ----

    fn jp_is_jp_cases(decl: Ref<'_, LcnfFunDecl>, small_threshold: u64) -> Option<usize> {
        let params = decl.params();
        if params.len() == 0 {
            return None;
        }
        let mut cur = decl.value();
        let mut prefix_size: u64 = 0;
        loop {
            if prefix_size > small_threshold {
                return None;
            }
            match cur.view() {
                LcnfCodeView::Let(c) => {
                    cur = c.k();
                    prefix_size += 1;
                }
                LcnfCodeView::Cases(c) => {
                    let discr = c.cases().discr();
                    return params.iter().position(|p| lean_rt::name::eq(discr, p.fvar_id()));
                }
                _ => return None,
            }
        }
    }

    fn jp_find_ctor<C: Core>(
        &self,
        rt: &mut Rt<MetaHost<C>>,
        discr_map: &FVarMap<JpCtor>,
        fv: Ref<'_, FVarId>,
    ) -> SimpR<Option<JpCtor>> {
        if let Some(ci) = discr_map.get(fv) {
            return Ok(Some(ci.clone()));
        }
        let Some(ld) = self.overlay.find_let(fv) else {
            return Ok(None);
        };
        match ld.value().view() {
            LcnfLetValueView::Lit(lit) => match lit.value().view() {
                LcnfLitValueView::Nat(n) => Ok(Some(JpCtor::NatVal(n.val().to_owned()))),
                _ => Ok(None),
            },
            LcnfLetValueView::Const(c) => {
                let decl_name = c.decl_name().to_owned();
                let args = c.args().to_owned();
                match env::ctor_num_params_in_env(rt, self.env.borrow(), decl_name.borrow())? {
                    Some(Some(num_params)) => Ok(Some(JpCtor::Ctor { name: decl_name, num_params, args })),
                    Some(None) => Ok(None),
                    None => Err(SimpErr::BailToLean),
                }
            }
            _ => Ok(None),
        }
    }

    fn jp_push_discr_ctor<C: Core>(
        &self,
        rt: &mut Rt<MetaHost<C>>,
        discr_map: &mut FVarMap<JpCtor>,
        discr: Ref<'_, FVarId>,
        ctor_name: Ref<'_, Name>,
        fields: Ref<'_, Array<LcnfParam>>,
    ) -> SimpR<Option<JpCtor>> {
        match env::ctor_num_params_in_env(rt, self.env.borrow(), ctor_name)? {
            Some(Some(_)) => {}
            _ => return Err(SimpErr::BailToLean),
        }
        if self.overlay.get_type(discr).is_none() {
            return Err(SimpErr::BailToLean);
        }
        let field_args = Obj::array_of(fields.iter().map(|p| Obj::<LcnfArg>::fvar(p.fvar_id().to_owned())));
        let entry = JpCtor::Ctor {
            name: ctor_name.to_owned(),
            num_params: 0,
            args: field_args,
        };
        Ok(discr_map.insert(discr.to_owned(), entry))
    }

    fn jp_pop_discr_ctor(discr_map: &mut FVarMap<JpCtor>, discr: Ref<'_, FVarId>, saved: Option<JpCtor>) {
        if let Some(prev) = saved {
            discr_map.insert(discr.to_owned(), prev);
        } else {
            discr_map.remove(discr);
        }
    }

    fn jp_collect_info<C: Core>(
        &self,
        rt: &mut Rt<MetaHost<C>>,
        code: Ref<'_, LcnfCode>,
        info_map: &mut FVarMap<JpCasesInfo>,
        discr_map: &mut FVarMap<JpCtor>,
    ) -> SimpR<()> {
        let mut cur = code;
        loop {
            match cur.view() {
                LcnfCodeView::Let(c) => cur = c.k(),
                LcnfCodeView::Fun(c) => {
                    self.jp_collect_info(rt, c.decl().value(), info_map, discr_map)?;
                    cur = c.k();
                }
                LcnfCodeView::Jp(c) => {
                    if let Some(param_idx) = Self::jp_is_jp_cases(c.decl(), self.small_threshold) {
                        info_map.insert(
                            c.decl().fvar_id().to_owned(),
                            JpCasesInfo { param_idx, ctor_names: SmallVec::new() },
                        );
                    }
                    self.jp_collect_info(rt, c.decl().value(), info_map, discr_map)?;
                    cur = c.k();
                }
                LcnfCodeView::Cases(c) => {
                    let cs = c.cases();
                    let discr = cs.discr();
                    for alt in cs.alts().iter() {
                        match alt.view() {
                            LcnfAltView::Default(a) => {
                                self.jp_collect_info(rt, a.code(), info_map, discr_map)?;
                            }
                            LcnfAltView::Alt(a) => {
                                let saved = self.jp_push_discr_ctor(rt, discr_map, discr, a.ctor_name(), a.params())?;
                                let res = self.jp_collect_info(rt, a.code(), info_map, discr_map);
                                Self::jp_pop_discr_ctor(discr_map, discr, saved);
                                res?;
                            }
                            LcnfAltView::CtorAlt(_) => return Err(SimpErr::BailToLean),
                        }
                    }
                    return Ok(());
                }
                LcnfCodeView::Return(_) | LcnfCodeView::Unreach(_) => return Ok(()),
                LcnfCodeView::Jmp(j) => {
                    if let Some(param_idx) = info_map.get(j.fvar_id()).map(|i| i.param_idx) {
                        if param_idx >= j.args().len() {
                            return Err(SimpErr::BailToLean);
                        }
                        if let LcnfArgView::Fvar(arg_fv) = j.args().get(param_idx).unwrap().view()
                            && let Some(ctor) = self.jp_find_ctor(rt, discr_map, arg_fv.fvar_id())?
                        {
                            let cname = ctor.get_name();
                            if let Some(info) = info_map.get_mut(j.fvar_id())
                                && !info.ctor_names.iter().any(|n| lean_rt::name::eq(n.borrow(), cname.borrow()))
                            {
                                info.ctor_names.push(cname);
                            }
                        }
                    }
                    return Ok(());
                }
                _ => return Err(SimpErr::BailToLean),
            }
        }
    }

    fn attach_code_decls_raw(
        decls: &[Obj<LcnfCodeDecl>],
        mut code: Obj<LcnfCode>,
    ) -> Obj<LcnfCode> {
        for decl in decls.iter().rev() {
            code = match decl.borrow().view() {
                LcnfCodeDeclView::Let(d) => Obj::<LcnfCode>::let_(d.decl().to_owned(), code),
                LcnfCodeDeclView::Fun(d) => Obj::<LcnfCode>::fun(d.decl().to_owned(), code),
                LcnfCodeDeclView::Jp(d) => Obj::<LcnfCode>::jp(d.decl().to_owned(), code),
                _ => unreachable!("pure CodeDecl in attach_code_decls_raw"),
            };
        }
        code
    }

    fn jp_mk_aux_jp_decl<C: Core>(
        &mut self,
        rt: &mut Rt<MetaHost<C>>,
        params: Obj<Array<LcnfParam>>,
        value: Obj<LcnfCode>,
    ) -> SimpR<Obj<LcnfFunDecl>> {
        self.mk_aux_fun_decl(rt, params, value, Obj::<Name>::of_str("_jp"))
    }

    fn jp_mk_aux_let_nat<C: Core>(
        &mut self,
        rt: &mut Rt<MetaHost<C>>,
        n: Obj<Nat>,
    ) -> R<Obj<LcnfLetDecl>> {
        let bn = self.overlay.mk_fresh_x_name();
        let ty = self.overlay.nat_expr(rt)?;
        let fv = self.overlay.mk_fresh_fvar_id();
        let val = Obj::<LcnfLetValue>::lit(Obj::<LcnfLitValue>::nat(n));
        let decl = Obj::<LcnfLetDecl>::new(fv, bn, ty, val);
        self.overlay.add_let_fresh(decl.clone());
        Ok(decl)
    }

    fn jp_mk_alt<C: Core>(
        &mut self,
        rt: &mut Rt<MetaHost<C>>,
        decls: &[Obj<LcnfLetDecl>],
        params: Ref<'_, Array<LcnfParam>>,
        target_param_idx: usize,
        fields: &[Obj<LcnfParam>],
        k: Ref<'_, LcnfCode>,
        default: bool,
    ) -> SimpR<JpCasesAlt> {
        let target_fv = params.get(target_param_idx).unwrap().fvar_id();
        let mut depends_on_discr = jp_code_depends_on_fvar(rt, k, target_fv)?;
        if !depends_on_discr {
            for d in decls {
                if jp_let_decl_depends_on_fvar(rt, d.borrow(), target_fv)? {
                    depends_on_discr = true;
                    break;
                }
            }
        }
        let mut sub: FVarMap<IntrSubst> = FVarMap::new();
        let mut memo = std::mem::take(&mut self.expr_memo);
        memo.clear();
        let res = (|| -> SimpR<JpCasesAlt> {
            let mut params_new: SmallVec<[Obj<LcnfParam>; 8]> =
                SmallVec::with_capacity(params.len() + fields.len());
            for i in 0..params.len() {
                let param = params.get(i).unwrap();
                if i == target_param_idx {
                    if depends_on_discr {
                        params_new.push(self.intr_param(rt, &mut sub, &mut memo, param)?);
                    }
                    for f in fields {
                        params_new.push(self.intr_param(rt, &mut sub, &mut memo, f.borrow())?);
                    }
                } else {
                    params_new.push(self.intr_param(rt, &mut sub, &mut memo, param)?);
                }
            }
            let mut new_decls: SmallVec<[Obj<LcnfCodeDecl>; 8]> = SmallVec::with_capacity(decls.len());
            for d in decls {
                let nd = self.intr_let_decl(rt, &mut sub, &mut memo, d.borrow())?;
                new_decls.push(Obj::<LcnfCodeDecl>::let_(nd));
            }
            let new_k = self.intr_code_with_memo(rt, &mut sub, &mut memo, k)?;
            let value = Self::attach_code_decls_raw(&new_decls, new_k);
            let decl = self.jp_mk_aux_jp_decl(rt, Obj::array_of(params_new.into_iter()), value)?;
            Ok(JpCasesAlt { decl, default, depends_on_discr })
        })();
        self.expr_memo = memo;
        res
    }

    fn jp_mk_jmp_new_args(
        args: Ref<'_, Array<LcnfArg>>,
        target_param_idx: usize,
        fields: &[Obj<LcnfArg>],
        depends_on_target: bool,
    ) -> Obj<Array<LcnfArg>> {
        let len = args.len();
        let mut out: SmallVec<[Obj<LcnfArg>; 8]> = SmallVec::with_capacity(len + fields.len());
        let prefix_end = if depends_on_target { target_param_idx + 1 } else { target_param_idx };
        for i in 0..prefix_end {
            out.push(args.get(i).unwrap().to_owned());
        }
        for f in fields {
            out.push(f.clone());
        }
        for i in (target_param_idx + 1)..len {
            out.push(args.get(i).unwrap().to_owned());
        }
        Obj::array_of(out.into_iter())
    }

    fn jp_mk_jmp_args_at_jp(
        params: Ref<'_, Array<LcnfParam>>,
        target_param_idx: usize,
        fields: &[Obj<LcnfParam>],
        depends_on_target: bool,
    ) -> Obj<Array<LcnfArg>> {
        let len = params.len();
        let mut out: SmallVec<[Obj<LcnfArg>; 8]> = SmallVec::with_capacity(len + fields.len());
        let prefix_end = if depends_on_target { target_param_idx + 1 } else { target_param_idx };
        for i in 0..prefix_end {
            out.push(Obj::<LcnfArg>::fvar(params.get(i).unwrap().fvar_id().to_owned()));
        }
        for f in fields {
            out.push(Obj::<LcnfArg>::fvar(f.borrow().fvar_id().to_owned()));
        }
        for i in (target_param_idx + 1)..len {
            out.push(Obj::<LcnfArg>::fvar(params.get(i).unwrap().fvar_id().to_owned()));
        }
        Obj::array_of(out.into_iter())
    }

    fn jp_visit<C: Core>(
        &mut self,
        rt: &mut Rt<MetaHost<C>>,
        code: Ref<'_, LcnfCode>,
        info_map: &FVarMap<JpCasesInfo>,
        ctor_to_alt: &mut FVarMap<SmallVec<[(Obj<Name>, JpCasesAlt); 4]>>,
        discr_map: &mut FVarMap<JpCtor>,
    ) -> SimpR<Obj<LcnfCode>> {
        match code.view() {
            LcnfCodeView::Let(c) => {
                let nk = self.jp_visit(rt, c.k(), info_map, ctor_to_alt, discr_map)?;
                if nk.borrow().same(c.k()) {
                    Ok(code.to_owned())
                } else {
                    Ok(Obj::<LcnfCode>::let_(c.decl().to_owned(), nk))
                }
            }
            LcnfCodeView::Fun(c) => {
                let decl = c.decl();
                let nv = self.jp_visit(rt, decl.value(), info_map, ctor_to_alt, discr_map)?;
                let nd = self.update_fun_decl(decl, decl.type_().to_owned(), decl.params().to_owned(), nv);
                let nk = self.jp_visit(rt, c.k(), info_map, ctor_to_alt, discr_map)?;
                if nd.borrow().same(decl) && nk.borrow().same(c.k()) {
                    Ok(code.to_owned())
                } else {
                    Ok(Obj::<LcnfCode>::fun(nd, nk))
                }
            }
            LcnfCodeView::Jp(c) => {
                let decl = c.decl();
                if let Some(info) = info_map.get(decl.fvar_id())
                    && !info.ctor_names.is_empty()
                {
                    let mut let_decls: SmallVec<[Obj<LcnfLetDecl>; 4]> = SmallVec::new();
                    let mut cur = decl.value();
                    let cases = loop {
                        match cur.view() {
                            LcnfCodeView::Let(lc) => {
                                let_decls.push(lc.decl().to_owned());
                                cur = lc.k();
                            }
                            LcnfCodeView::Cases(cc) => break cc.cases(),
                            _ => return Err(SimpErr::BailToLean),
                        }
                    };
                    let mut explicit_ctors: SmallVec<[Ref<'_, Name>; 8]> = SmallVec::new();
                    for alt in cases.alts().iter() {
                        if let LcnfAltView::Alt(a) = alt.view() {
                            explicit_ctors.push(a.ctor_name());
                        }
                    }
                    let mut jp_alt_map: SmallVec<[(Obj<Name>, JpCasesAlt); 4]> = SmallVec::new();
                    let mut jp_alt_decls: SmallVec<[Obj<LcnfCodeDecl>; 8]> = SmallVec::new();
                    let mut alts_new: SmallVec<[Obj<LcnfAlt>; 8]> = SmallVec::with_capacity(cases.alts().len());
                    let discr = cases.discr();
                    for alt in cases.alts().iter() {
                        match alt.view() {
                            LcnfAltView::Default(a) => {
                                let k = self.jp_visit(rt, a.code(), info_map, ctor_to_alt, discr_map)?;
                                let has_unmatched = info.ctor_names.iter().any(|cn| {
                                    !explicit_ctors.iter().any(|ec| lean_rt::name::eq(*ec, cn.borrow()))
                                });
                                if has_unmatched {
                                    let jp_alt = self.jp_mk_alt(
                                        rt,
                                        &let_decls,
                                        decl.params(),
                                        info.param_idx,
                                        &[],
                                        k.borrow(),
                                        true,
                                    )?;
                                    jp_alt_decls.push(Obj::<LcnfCodeDecl>::jp(jp_alt.decl.clone()));
                                    self.overlay.erase_code(k.borrow());
                                    for cn in &info.ctor_names {
                                        if !explicit_ctors.iter().any(|ec| lean_rt::name::eq(*ec, cn.borrow())) {
                                            jp_alt_map.push((cn.clone(), jp_alt.clone()));
                                        }
                                    }
                                    let args = Self::jp_mk_jmp_args_at_jp(
                                        decl.params(),
                                        info.param_idx,
                                        &[],
                                        jp_alt.depends_on_discr,
                                    );
                                    alts_new.push(Obj::<LcnfAlt>::default(Obj::<LcnfCode>::jmp(
                                        jp_alt.decl.borrow().fvar_id().to_owned(),
                                        args,
                                    )));
                                } else if k.borrow().same(a.code()) {
                                    alts_new.push(alt.to_owned());
                                } else {
                                    alts_new.push(Obj::<LcnfAlt>::default(k));
                                }
                            }
                            LcnfAltView::Alt(a) => {
                                let saved = self.jp_push_discr_ctor(rt, discr_map, discr, a.ctor_name(), a.params())?;
                                let k_res = self.jp_visit(rt, a.code(), info_map, ctor_to_alt, discr_map);
                                Self::jp_pop_discr_ctor(discr_map, discr, saved);
                                let k = k_res?;
                                if info.ctor_names.iter().any(|cn| lean_rt::name::eq(cn.borrow(), a.ctor_name())) {
                                    let fields: SmallVec<[Obj<LcnfParam>; 8]> =
                                        a.params().iter().map(|p| p.to_owned()).collect();
                                    let jp_alt = self.jp_mk_alt(
                                        rt,
                                        &let_decls,
                                        decl.params(),
                                        info.param_idx,
                                        &fields,
                                        k.borrow(),
                                        false,
                                    )?;
                                    jp_alt_decls.push(Obj::<LcnfCodeDecl>::jp(jp_alt.decl.clone()));
                                    jp_alt_map.push((a.ctor_name().to_owned(), jp_alt.clone()));
                                    let args = Self::jp_mk_jmp_args_at_jp(
                                        decl.params(),
                                        info.param_idx,
                                        &fields,
                                        jp_alt.depends_on_discr,
                                    );
                                    self.overlay.erase_code(k.borrow());
                                    alts_new.push(Obj::<LcnfAlt>::alt(
                                        a.ctor_name().to_owned(),
                                        a.params().to_owned(),
                                        Obj::<LcnfCode>::jmp(jp_alt.decl.borrow().fvar_id().to_owned(), args),
                                    ));
                                } else if k.borrow().same(a.code()) {
                                    alts_new.push(alt.to_owned());
                                } else {
                                    alts_new.push(Obj::<LcnfAlt>::alt(
                                        a.ctor_name().to_owned(),
                                        a.params().to_owned(),
                                        k,
                                    ));
                                }
                            }
                            LcnfAltView::CtorAlt(_) => return Err(SimpErr::BailToLean),
                        }
                    }
                    ctor_to_alt.insert(decl.fvar_id().to_owned(), jp_alt_map);
                    let new_cases = Obj::<LcnfCode>::cases(Obj::<LcnfCases>::new(
                        cases.type_name().to_owned(),
                        cases.result_type().to_owned(),
                        cases.discr().to_owned(),
                        Obj::array_of(alts_new.into_iter()),
                    ));
                    let code_decls: SmallVec<[Obj<LcnfCodeDecl>; 4]> =
                        let_decls.into_iter().map(Obj::<LcnfCodeDecl>::let_).collect();
                    let new_val = Self::attach_code_decls_raw(&code_decls, new_cases);
                    let nd = self.update_fun_decl(decl, decl.type_().to_owned(), decl.params().to_owned(), new_val);
                    let nk = self.jp_visit(rt, c.k(), info_map, ctor_to_alt, discr_map)?;
                    let jp_code = Obj::<LcnfCode>::jp(nd, nk);
                    return Ok(Self::attach_code_decls_raw(&jp_alt_decls, jp_code));
                }
                let nv = self.jp_visit(rt, decl.value(), info_map, ctor_to_alt, discr_map)?;
                let nd = self.update_fun_decl(decl, decl.type_().to_owned(), decl.params().to_owned(), nv);
                let nk = self.jp_visit(rt, c.k(), info_map, ctor_to_alt, discr_map)?;
                if nd.borrow().same(decl) && nk.borrow().same(c.k()) {
                    Ok(code.to_owned())
                } else {
                    Ok(Obj::<LcnfCode>::jp(nd, nk))
                }
            }
            LcnfCodeView::Cases(c) => {
                let cs = c.cases();
                let discr = cs.discr();
                let alts = cs.alts();
                let mut nalts: SmallVec<[Obj<LcnfAlt>; 8]> = SmallVec::with_capacity(alts.len());
                let mut changed = false;
                for alt in alts.iter() {
                    match alt.view() {
                        LcnfAltView::Alt(a) => {
                            let saved = self.jp_push_discr_ctor(rt, discr_map, discr, a.ctor_name(), a.params())?;
                            let nk_res = self.jp_visit(rt, a.code(), info_map, ctor_to_alt, discr_map);
                            Self::jp_pop_discr_ctor(discr_map, discr, saved);
                            let nk = nk_res?;
                            if nk.borrow().same(a.code()) {
                                nalts.push(alt.to_owned());
                            } else {
                                changed = true;
                                nalts.push(Obj::<LcnfAlt>::alt(a.ctor_name().to_owned(), a.params().to_owned(), nk));
                            }
                        }
                        LcnfAltView::Default(a) => {
                            let nk = self.jp_visit(rt, a.code(), info_map, ctor_to_alt, discr_map)?;
                            if nk.borrow().same(a.code()) {
                                nalts.push(alt.to_owned());
                            } else {
                                changed = true;
                                nalts.push(Obj::<LcnfAlt>::default(nk));
                            }
                        }
                        LcnfAltView::CtorAlt(_) => return Err(SimpErr::BailToLean),
                    }
                }
                if !changed {
                    Ok(code.to_owned())
                } else {
                    Ok(Obj::<LcnfCode>::cases(Obj::<LcnfCases>::new(
                        cs.type_name().to_owned(),
                        cs.result_type().to_owned(),
                        cs.discr().to_owned(),
                        Obj::array_of(nalts.into_iter()),
                    )))
                }
            }
            LcnfCodeView::Return(_) | LcnfCodeView::Unreach(_) => Ok(code.to_owned()),
            LcnfCodeView::Jmp(j) => {
                let Some(ctor_alt_list) = ctor_to_alt.get(j.fvar_id()) else {
                    return Ok(code.to_owned());
                };
                let Some(info) = info_map.get(j.fvar_id()) else {
                    return Ok(code.to_owned());
                };
                let Some(arg) = j.args().get(info.param_idx) else {
                    return Err(SimpErr::BailToLean);
                };
                let LcnfArgView::Fvar(arg_fv) = arg.view() else {
                    return Ok(code.to_owned());
                };
                let Some(ctor_info) = self.jp_find_ctor(rt, discr_map, arg_fv.fvar_id())? else {
                    return Ok(code.to_owned());
                };
                let cname = ctor_info.get_name();
                let Some((_, jp_alt)) = ctor_alt_list.iter().find(|(n, _)| lean_rt::name::eq(n.borrow(), cname.borrow())) else {
                    return Ok(code.to_owned());
                };
                if jp_alt.default {
                    let args_new = Self::jp_mk_jmp_new_args(j.args(), info.param_idx, &[], jp_alt.depends_on_discr);
                    return Ok(Obj::<LcnfCode>::jmp(jp_alt.decl.borrow().fvar_id().to_owned(), args_new));
                }
                match ctor_info {
                    JpCtor::Ctor { num_params, args, .. } => {
                        let ar = args.borrow();
                        if num_params > ar.len() {
                            return Err(SimpErr::BailToLean);
                        }
                        let fields: SmallVec<[Obj<LcnfArg>; 8]> =
                            (num_params..ar.len()).map(|i| ar.get(i).unwrap().to_owned()).collect();
                        let args_new = Self::jp_mk_jmp_new_args(j.args(), info.param_idx, &fields, jp_alt.depends_on_discr);
                        Ok(Obj::<LcnfCode>::jmp(jp_alt.decl.borrow().fvar_id().to_owned(), args_new))
                    }
                    JpCtor::NatVal(n) => {
                        if n.borrow().small() == Some(0) {
                            let args_new = Self::jp_mk_jmp_new_args(j.args(), info.param_idx, &[], jp_alt.depends_on_discr);
                            Ok(Obj::<LcnfCode>::jmp(jp_alt.decl.borrow().fvar_id().to_owned(), args_new))
                        } else if let Some(v) = n.borrow().small() {
                            let aux = self.jp_mk_aux_let_nat(rt, Obj::small(v - 1))?;
                            let field = [Obj::<LcnfArg>::fvar(aux.borrow().fvar_id().to_owned())];
                            let args_new = Self::jp_mk_jmp_new_args(j.args(), info.param_idx, &field, jp_alt.depends_on_discr);
                            Ok(Obj::<LcnfCode>::let_(
                                aux,
                                Obj::<LcnfCode>::jmp(jp_alt.decl.borrow().fvar_id().to_owned(), args_new),
                            ))
                        } else {
                            Err(SimpErr::BailToLean)
                        }
                    }
                }
            }
            _ => Err(SimpErr::BailToLean),
        }
    }

    fn simp_jp_cases_native<C: Core>(
        &mut self,
        rt: &mut Rt<MetaHost<C>>,
        code: Ref<'_, LcnfCode>,
    ) -> SimpR<Option<Obj<LcnfCode>>> {
        let mut info_map: FVarMap<JpCasesInfo> = FVarMap::new();
        let mut discr_map: FVarMap<JpCtor> = FVarMap::new();
        self.jp_collect_info(rt, code, &mut info_map, &mut discr_map)?;
        if !info_map.table.iter().any(|(_, _, i)| !i.ctor_names.is_empty()) {
            return Ok(None);
        }
        let mut ctor_to_alt: FVarMap<SmallVec<[(Obj<Name>, JpCasesAlt); 4]>> = FVarMap::new();
        discr_map.clear();
        let out = self.jp_visit(rt, code, &info_map, &mut ctor_to_alt, &mut discr_map)?;
        Ok(Some(out))
    }

    fn reduce_jp_arity_native<C: Core>(
        &mut self,
        rt: &mut Rt<MetaHost<C>>,
        code: Ref<'_, LcnfCode>,
        masks: &mut FVarMap<SmallVec<[bool; 8]>>,
    ) -> SimpR<(Obj<LcnfCode>, FVarSet)> {
        match code.view() {
            LcnfCodeView::Let(c) => {
                let (nk, mut used) = self.reduce_jp_arity_native(rt, c.k(), masks)?;
                jp_collect_used_expr(rt, c.decl().type_(), &mut used)?;
                jp_collect_used_let_value(rt, c.decl().value(), &mut used)?;
                if nk.borrow().same(c.k()) {
                    Ok((code.to_owned(), used))
                } else {
                    Ok((Obj::<LcnfCode>::let_(c.decl().to_owned(), nk), used))
                }
            }
            LcnfCodeView::Fun(c) => {
                let decl = c.decl();
                let (nv, mut val_used) = self.reduce_jp_arity_native(rt, decl.value(), masks)?;
                let nd = self.update_fun_decl(decl, decl.type_().to_owned(), decl.params().to_owned(), nv);
                jp_collect_used_expr(rt, nd.borrow().type_(), &mut val_used)?;
                jp_collect_used_params(rt, nd.borrow().params(), &mut val_used)?;
                let (nk, mut k_used) = self.reduce_jp_arity_native(rt, c.k(), masks)?;
                k_used.extend_from(val_used);
                if nd.borrow().same(decl) && nk.borrow().same(c.k()) {
                    Ok((code.to_owned(), k_used))
                } else {
                    Ok((Obj::<LcnfCode>::fun(nd, nk), k_used))
                }
            }
            LcnfCodeView::Jp(c) => {
                let decl = c.decl();
                let (nv, mut val_used) = self.reduce_jp_arity_native(rt, decl.value(), masks)?;
                let ps = decl.params();
                let n = ps.len();
                let mut mask: SmallVec<[bool; 8]> = SmallVec::with_capacity(n);
                let mut params_new: SmallVec<[Obj<LcnfParam>; 8]> = SmallVec::with_capacity(n);
                let mut dropped_any = false;
                for i in (0..n).rev() {
                    let param = ps.get(i).unwrap();
                    if val_used.contains(param.fvar_id()) {
                        jp_collect_used_expr(rt, param.type_(), &mut val_used)?;
                        mask.push(true);
                        params_new.push(param.to_owned());
                    } else {
                        dropped_any = true;
                        self.overlay.erase_param_id(param.fvar_id());
                        mask.push(false);
                    }
                }
                mask.reverse();
                params_new.reverse();
                if dropped_any {
                    let val_ty = self.code_infer_type_lean(rt, nv.borrow())?;
                    let params_arr = Obj::array_of(params_new.into_iter());
                    let new_ty = self.mk_forall_params_lean(rt, params_arr.borrow(), val_ty.borrow())?;
                    let nd = self.update_fun_decl(decl, new_ty, params_arr, nv);
                    jp_collect_used_expr(rt, nd.borrow().type_(), &mut val_used)?;
                    let prev_mask = masks.insert(nd.borrow().fvar_id().to_owned(), mask);
                    let k_res = self.reduce_jp_arity_native(rt, c.k(), masks);
                    if let Some(prev) = prev_mask {
                        masks.insert(nd.borrow().fvar_id().to_owned(), prev);
                    } else {
                        masks.remove(nd.borrow().fvar_id());
                    }
                    let (nk, mut k_used) = k_res?;
                    k_used.extend_from(val_used);
                    Ok((Obj::<LcnfCode>::jp(nd, nk), k_used))
                } else {
                    let nd = self.update_fun_decl(decl, decl.type_().to_owned(), decl.params().to_owned(), nv);
                    jp_collect_used_expr(rt, nd.borrow().type_(), &mut val_used)?;
                    let (nk, mut k_used) = self.reduce_jp_arity_native(rt, c.k(), masks)?;
                    k_used.extend_from(val_used);
                    if nd.borrow().same(decl) && nk.borrow().same(c.k()) {
                        Ok((code.to_owned(), k_used))
                    } else {
                        Ok((Obj::<LcnfCode>::jp(nd, nk), k_used))
                    }
                }
            }
            LcnfCodeView::Cases(c) => {
                let cs = c.cases();
                let mut used = FVarSet::new();
                used.insert(cs.discr());
                jp_collect_used_expr(rt, cs.result_type(), &mut used)?;
                let alts = cs.alts();
                let mut nalts: SmallVec<[Obj<LcnfAlt>; 8]> = SmallVec::with_capacity(alts.len());
                let mut changed = false;
                for alt in alts.iter() {
                    match alt.view() {
                        LcnfAltView::Alt(a) => {
                            let (nk, mut alt_used) = self.reduce_jp_arity_native(rt, a.code(), masks)?;
                            jp_collect_used_params(rt, a.params(), &mut alt_used)?;
                            used.extend_from(alt_used);
                            if nk.borrow().same(a.code()) {
                                nalts.push(alt.to_owned());
                            } else {
                                changed = true;
                                nalts.push(Obj::<LcnfAlt>::alt(a.ctor_name().to_owned(), a.params().to_owned(), nk));
                            }
                        }
                        LcnfAltView::Default(a) => {
                            let (nk, alt_used) = self.reduce_jp_arity_native(rt, a.code(), masks)?;
                            used.extend_from(alt_used);
                            if nk.borrow().same(a.code()) {
                                nalts.push(alt.to_owned());
                            } else {
                                changed = true;
                                nalts.push(Obj::<LcnfAlt>::default(nk));
                            }
                        }
                        LcnfAltView::CtorAlt(_) => return Err(SimpErr::BailToLean),
                    }
                }
                if !changed {
                    Ok((code.to_owned(), used))
                } else {
                    Ok((
                        Obj::<LcnfCode>::cases(Obj::<LcnfCases>::new(
                            cs.type_name().to_owned(),
                            cs.result_type().to_owned(),
                            cs.discr().to_owned(),
                            Obj::array_of(nalts.into_iter()),
                        )),
                        used,
                    ))
                }
            }
            LcnfCodeView::Return(r) => {
                let mut used = FVarSet::new();
                used.insert(r.fvar_id());
                Ok((code.to_owned(), used))
            }
            LcnfCodeView::Unreach(u) => {
                let mut used = FVarSet::new();
                jp_collect_used_expr(rt, u.type_(), &mut used)?;
                Ok((code.to_owned(), used))
            }
            LcnfCodeView::Jmp(j) => {
                let mut used = FVarSet::new();
                used.insert(j.fvar_id());
                if let Some(mask) = masks.get(j.fvar_id()) {
                    let mut args_new: SmallVec<[Obj<LcnfArg>; 8]> = SmallVec::with_capacity(mask.len());
                    for (keep, arg) in mask.iter().copied().zip(j.args().iter()) {
                        if keep {
                            jp_collect_used_arg(rt, arg, &mut used)?;
                            args_new.push(arg.to_owned());
                        }
                    }
                    Ok((Obj::<LcnfCode>::jmp(j.fvar_id().to_owned(), Obj::array_of(args_new.into_iter())), used))
                } else {
                    for arg in j.args().iter() {
                        jp_collect_used_arg(rt, arg, &mut used)?;
                    }
                    Ok((code.to_owned(), used))
                }
            }
            _ => Err(SimpErr::BailToLean),
        }
    }

    // ---- Fixpoint Decl.simp loop ----

    fn run<C: Core>(&mut self, rt: &mut Rt<MetaHost<C>>, mut decl: Obj<LcnfDecl>) -> SimpR<Obj<LcnfDecl>> {
        loop {
            let code = match decl.borrow().value().view() {
                LcnfDeclValueView::Code(c) => c.code().to_owned(),
                LcnfDeclValueView::Extern(_) => return Ok(decl),
            };
            self.reset_iteration();
            self.update_fun_decl_info(code.borrow(), false);
            let mut new_code = self.simp_code(rt, code.borrow())?;
            if !self.binder_renaming.is_empty() {
                new_code = self.apply_renaming_code(new_code.borrow());
            }
            if is_jp_cases_candidate(new_code.borrow(), self.small_threshold)
                && let Some(jpc_code) = self.simp_jp_cases_native(rt, new_code.borrow())?
            {
                let mut masks: FVarMap<SmallVec<[bool; 8]>> = FVarMap::new();
                let (reduced_code, _) = self.reduce_jp_arity_native(rt, jpc_code.borrow(), &mut masks)?;
                let mut dm = decl.into_mut();
                dm.set_value(Obj::<LcnfDeclValue>::code(reduced_code));
                decl = dm.into_obj();
                continue;
            }
            if self.simplified {
                let mut dm = decl.into_mut();
                dm.set_value(Obj::<LcnfDeclValue>::code(new_code));
                decl = dm.into_obj();
            } else {
                return Ok(decl);
            }
        }
    }
}

#[derive(Clone)]
enum JpCtor {
    Ctor {
        name: Obj<Name>,
        num_params: usize,
        args: Obj<Array<LcnfArg>>,
    },
    NatVal(Obj<Nat>),
}

impl JpCtor {
    fn get_name(&self) -> Obj<Name> {
        match self {
            JpCtor::Ctor { name, .. } => name.clone(),
            JpCtor::NatVal(n) => {
                if n.borrow().small() == Some(0) {
                    Obj::<Name>::of_str("Nat.zero")
                } else {
                    Obj::<Name>::of_str("Nat.succ")
                }
            }
        }
    }
}

struct JpCasesInfo {
    param_idx: usize,
    ctor_names: SmallVec<[Obj<Name>; 4]>,
}

#[derive(Clone)]
struct JpCasesAlt {
    decl: Obj<LcnfFunDecl>,
    default: bool,
    depends_on_discr: bool,
}

fn jp_expr_depends_on_fvar<C: Core>(
    rt: &mut Rt<MetaHost<C>>,
    root: Ref<'_, Expr>,
    target: Ref<'_, FVarId>,
) -> R<bool> {
    if !has_fvar(rt, root)? {
        return Ok(false);
    }
    let mut seen: FxHashSet<usize> = FxHashSet::default();
    let mut todo: SmallVec<[Ref<'_, Expr>; 16]> = smallvec::smallvec![root];
    while let Some(e) = todo.pop() {
        if !seen.insert(e.addr()) || !has_fvar(rt, e)? {
            continue;
        }
        match e.view(rt)? {
            ExprView::Fvar(x) => {
                if lean_rt::name::eq(x.fvar_id(rt)?, target) {
                    return Ok(true);
                }
            }
            ExprView::App(a) => {
                todo.push(a.arg(rt)?);
                todo.push(a.fn_(rt)?);
            }
            ExprView::Lam(b) => {
                todo.push(b.body(rt)?);
                todo.push(b.binder_type(rt)?);
            }
            ExprView::ForallE(b) => {
                todo.push(b.body(rt)?);
                todo.push(b.binder_type(rt)?);
            }
            ExprView::LetE(l) => {
                todo.push(l.body(rt)?);
                todo.push(l.value(rt)?);
                todo.push(l.type_(rt)?);
            }
            ExprView::Mdata(m) => todo.push(m.expr(rt)?),
            ExprView::Proj(p) => todo.push(p.struct_(rt)?),
            _ => {}
        }
    }
    Ok(false)
}

fn jp_arg_depends_on_fvar<C: Core>(
    rt: &mut Rt<MetaHost<C>>,
    arg: Ref<'_, LcnfArg>,
    target: Ref<'_, FVarId>,
) -> R<bool> {
    match arg.view() {
        LcnfArgView::Erased => Ok(false),
        LcnfArgView::Fvar(f) => Ok(lean_rt::name::eq(f.fvar_id(), target)),
        LcnfArgView::Type(t) => jp_expr_depends_on_fvar(rt, t.expr(), target),
    }
}

fn jp_let_value_depends_on_fvar<C: Core>(
    rt: &mut Rt<MetaHost<C>>,
    v: Ref<'_, LcnfLetValue>,
    target: Ref<'_, FVarId>,
) -> R<bool> {
    match v.view() {
        LcnfLetValueView::Erased | LcnfLetValueView::Lit(_) => Ok(false),
        LcnfLetValueView::Proj(p) => Ok(lean_rt::name::eq(p.struct_(), target)),
        LcnfLetValueView::Fvar(f) => {
            if lean_rt::name::eq(f.fvar_id(), target) {
                return Ok(true);
            }
            for a in f.args().iter() {
                if jp_arg_depends_on_fvar(rt, a, target)? {
                    return Ok(true);
                }
            }
            Ok(false)
        }
        LcnfLetValueView::Const(c) => {
            for a in c.args().iter() {
                if jp_arg_depends_on_fvar(rt, a, target)? {
                    return Ok(true);
                }
            }
            Ok(false)
        }
        _ => Ok(true),
    }
}

fn jp_let_decl_depends_on_fvar<C: Core>(
    rt: &mut Rt<MetaHost<C>>,
    d: Ref<'_, LcnfLetDecl>,
    target: Ref<'_, FVarId>,
) -> R<bool> {
    Ok(jp_expr_depends_on_fvar(rt, d.type_(), target)? || jp_let_value_depends_on_fvar(rt, d.value(), target)?)
}

fn jp_code_depends_on_fvar<C: Core>(
    rt: &mut Rt<MetaHost<C>>,
    code: Ref<'_, LcnfCode>,
    target: Ref<'_, FVarId>,
) -> R<bool> {
    let mut stack: SmallVec<[Ref<'_, LcnfCode>; 16]> = smallvec::smallvec![code];
    while let Some(cur) = stack.pop() {
        match cur.view() {
            LcnfCodeView::Let(c) => {
                if jp_let_decl_depends_on_fvar(rt, c.decl(), target)? {
                    return Ok(true);
                }
                stack.push(c.k());
            }
            LcnfCodeView::Fun(c) => {
                if jp_expr_depends_on_fvar(rt, c.decl().type_(), target)? {
                    return Ok(true);
                }
                stack.push(c.k());
                stack.push(c.decl().value());
            }
            LcnfCodeView::Jp(c) => {
                if jp_expr_depends_on_fvar(rt, c.decl().type_(), target)? {
                    return Ok(true);
                }
                stack.push(c.k());
                stack.push(c.decl().value());
            }
            LcnfCodeView::Cases(c) => {
                let cs = c.cases();
                if lean_rt::name::eq(cs.discr(), target) || jp_expr_depends_on_fvar(rt, cs.result_type(), target)? {
                    return Ok(true);
                }
                for alt in cs.alts().iter() {
                    stack.push(alt_code(alt));
                }
            }
            LcnfCodeView::Jmp(j) => {
                if lean_rt::name::eq(j.fvar_id(), target) {
                    return Ok(true);
                }
                for a in j.args().iter() {
                    if jp_arg_depends_on_fvar(rt, a, target)? {
                        return Ok(true);
                    }
                }
            }
            LcnfCodeView::Return(r) => {
                if lean_rt::name::eq(r.fvar_id(), target) {
                    return Ok(true);
                }
            }
            LcnfCodeView::Unreach(_) => {}
            _ => return Ok(true),
        }
    }
    Ok(false)
}

fn jp_collect_used_expr<C: Core>(
    rt: &mut Rt<MetaHost<C>>,
    root: Ref<'_, Expr>,
    used: &mut FVarSet,
) -> R<()> {
    if !has_fvar(rt, root)? {
        return Ok(());
    }
    let mut seen: FxHashSet<usize> = FxHashSet::default();
    let mut todo: SmallVec<[Ref<'_, Expr>; 16]> = smallvec::smallvec![root];
    while let Some(e) = todo.pop() {
        if !seen.insert(e.addr()) || !has_fvar(rt, e)? {
            continue;
        }
        match e.view(rt)? {
            ExprView::Fvar(x) => { used.insert(x.fvar_id(rt)?); }
            ExprView::App(a) => {
                todo.push(a.arg(rt)?);
                todo.push(a.fn_(rt)?);
            }
            ExprView::Lam(b) => {
                todo.push(b.body(rt)?);
                todo.push(b.binder_type(rt)?);
            }
            ExprView::ForallE(b) => {
                todo.push(b.body(rt)?);
                todo.push(b.binder_type(rt)?);
            }
            ExprView::Mdata(m) => todo.push(m.expr(rt)?),
            _ => {}
        }
    }
    Ok(())
}

fn jp_collect_used_arg<C: Core>(
    rt: &mut Rt<MetaHost<C>>,
    arg: Ref<'_, LcnfArg>,
    used: &mut FVarSet,
) -> R<()> {
    match arg.view() {
        LcnfArgView::Erased => Ok(()),
        LcnfArgView::Fvar(f) => { used.insert(f.fvar_id()); Ok(()) }
        LcnfArgView::Type(t) => jp_collect_used_expr(rt, t.expr(), used),
    }
}

fn jp_collect_used_params<C: Core>(
    rt: &mut Rt<MetaHost<C>>,
    params: Ref<'_, Array<LcnfParam>>,
    used: &mut FVarSet,
) -> R<()> {
    for p in params.iter() {
        jp_collect_used_expr(rt, p.type_(), used)?;
    }
    Ok(())
}

fn jp_collect_used_let_value<C: Core>(
    rt: &mut Rt<MetaHost<C>>,
    v: Ref<'_, LcnfLetValue>,
    used: &mut FVarSet,
) -> R<()> {
    match v.view() {
        LcnfLetValueView::Erased | LcnfLetValueView::Lit(_) => Ok(()),
        LcnfLetValueView::Proj(p) => { used.insert(p.struct_()); Ok(()) }
        LcnfLetValueView::Fvar(f) => {
            used.insert(f.fvar_id());
            for a in f.args().iter() {
                jp_collect_used_arg(rt, a, used)?;
            }
            Ok(())
        }
        LcnfLetValueView::Const(c) => {
            for a in c.args().iter() {
                jp_collect_used_arg(rt, a, used)?;
            }
            Ok(())
        }
        _ => Ok(()),
    }
}



lean_rt::prim! {
    fn lcnf_decl_simp[C: Core](rt: MetaHost<C>) for lean_rt::overrides::LcnfDeclSimp => (decl, config, c_ctx, c_st, core_ctx, core_st, w) -> Obj<EstOut<Any, Any, LcnfDecl>> {
        if core_ctx.to_cold().options().has_trace() || c_ctx.phase() > 1 {
            return rt.fallback_fn((decl, config, c_ctx, c_st, core_ctx, core_st, w));
        }
        if matches!(decl.borrow().value().view(), LcnfDeclValueView::Extern(_)) {
            return Ok(Obj::<EstOut<Any, Any, LcnfDecl>>::ok(decl));
        }
        let Some(small_threshold) = c_ctx.config().small_threshold().to_machine::<u64>() else {
            return rt.fallback_fn((decl, config, c_ctx, c_st, core_ctx, core_st, w));
        };
        let Some(max_rec_inline_if_reduce) = c_ctx.config().max_rec_inline_if_reduce().to_machine::<u64>() else {
            return rt.fallback_fn((decl, config, c_ctx, c_st, core_ctx, core_st, w));
        };
        let Some(max_rec_depth) = core_ctx.to_cold().max_rec_depth().to_machine::<u64>() else {
            return rt.fallback_fn((decl, config, c_ctx, c_st, core_ctx, core_st, w));
        };
        let Some(rec_depth) = core_ctx.curr_rec_depth().to_machine::<u64>() else {
            return rt.fallback_fn((decl, config, c_ctx, c_st, core_ctx, core_st, w));
        };
        let env_obj = core_st.with_value(rt, |st| st.env().to_owned());
        let checked_env = Env::resolve(rt, env_obj.borrow())?;
        if !env::elaborates_natively(rt, checked_env) {
            return rt.fallback_fn((decl, config, c_ctx, c_st, core_ctx, core_st, w));
        }
        env::simp_decl_cache_begin(rt, checked_env, c_ctx.phase(), small_threshold)?;

        let mut eta_poly = config.borrow().eta_poly();
        let mut inline_partial = config.borrow().inline_partial();
        let inline_defs = config.borrow().inline_defs();
        let implemented_by = config.borrow().implemented_by();
        if eta_poly || inline_partial {
            let tl = lean_rt::calls::lcnf_decl_is_template_like(rt, 0, decl.clone(), core_ctx, core_st, Erased)?;
            match tl.borrow().view() {
                EstOutView::Ok(ok) => {
                    if ok.field0().same(Ref::scalar(1)) {
                        eta_poly = false;
                        inline_partial = false;
                    }
                }
                EstOutView::Error(e) => return Ok(Obj::<EstOut<Any, Any, LcnfDecl>>::error(e.field0().to_owned())),
            }
        }
        if env::lean_states(checked_env.exts()) {
            return rt.fallback_fn((decl, config, c_ctx, c_st, core_ctx, core_st, w));
        }
        let Some((folders, builtin_only_folders)) =
            env::compiler::lookup_simp_folders_in_env(rt, checked_env)?
        else {
            return rt.fallback_fn((decl, config, c_ctx, c_st, core_ctx, core_st, w));
        };
        let Some(overlay) = PureOverlay::from_state(rt, c_st, core_st) else {
            return rt.fallback_fn((decl, config, c_ctx, c_st, core_ctx, core_st, w));
        };
        let scratch = take_simp_scratch();
        let mut runner = SimpRunner {
            c_ctx,
            c_st,
            core_ctx,
            core_st,
            env: env_obj,
            folders,
            builtin_only_folders,
            phase: c_ctx.phase(),
            small_threshold,
            max_rec_inline_if_reduce,
            max_rec_depth,
            rec_depth,
            eta_poly,
            inline_partial,
            inline_defs,
            implemented_by,
            overlay,
            orig_c_st: None,
            orig_core_st: None,
            subst: scratch.subst,
            used: scratch.used,
            binder_renaming: scratch.binder_renaming,
            fun_decl_info: scratch.fun_decl_info,
            discr_ctor: scratch.discr_ctor,
            ctor_discr: scratch.ctor_discr,
            ctor_discr_index: scratch.ctor_discr_index,
            inline_stack_occs: scratch.inline_stack_occs,
            intr_sub: scratch.intr_sub,
            expr_memo: scratch.expr_memo,
            simplified: false,
        };
        let res = runner.run(rt, decl.clone());
        return_simp_scratch(SimpScratch {
            subst: std::mem::replace(&mut runner.subst, FVarMap::new()),
            used: std::mem::replace(&mut runner.used, FVarSet::new()),
            binder_renaming: std::mem::replace(&mut runner.binder_renaming, FVarMap::new()),
            fun_decl_info: std::mem::replace(&mut runner.fun_decl_info, FVarMap::new()),
            discr_ctor: std::mem::replace(&mut runner.discr_ctor, FVarMap::new()),
            ctor_discr: std::mem::take(&mut runner.ctor_discr),
            ctor_discr_index: std::mem::take(&mut runner.ctor_discr_index),
            inline_stack_occs: std::mem::replace(&mut runner.inline_stack_occs, FVarMap::new()),
            intr_sub: std::mem::replace(&mut runner.intr_sub, FVarMap::new()),
            expr_memo: std::mem::take(&mut runner.expr_memo),
        });
        match res {
            Ok(out_decl) => {
                runner.orig_c_st = None;
                runner.orig_core_st = None;
                runner.overlay.flush(rt, c_st, core_st)?;
                Ok(Obj::<EstOut<Any, Any, LcnfDecl>>::ok(out_decl))
            }
            Err(SimpErr::Trap(t)) => Err(t),
            Err(SimpErr::LeanErr(e)) => {
                runner.orig_c_st = None;
                runner.orig_core_st = None;
                runner.overlay.flush(rt, c_st, core_st)?;
                Ok(Obj::<EstOut<Any, Any, LcnfDecl>>::error(e))
            }
            Err(SimpErr::BailToLean) => {
                let orig_c = runner.orig_c_st.take();
                let orig_core = runner.orig_core_st.take();
                drop(runner);
                if let Some(st) = orig_c {
                    c_st.modify(rt, |_| (st, ()))?;
                }
                if let Some(st) = orig_core {
                    core_st.modify(rt, |_| (st, ()))?;
                }
                rt.fallback_fn((decl, config, c_ctx, c_st, core_ctx, core_st, w))
            }
        }
    }
}


// ---- Native `Lean.Compiler.LCNF.Code.cse` ----

enum CseErr {
    Trap(lean_rt::interp::Trap),
    BailToLean,
}

impl From<lean_rt::interp::Trap> for CseErr {
    #[inline]
    fn from(t: lean_rt::interp::Trap) -> Self { Self::Trap(t) }
}

type CseR<T> = Result<T, CseErr>;

#[inline]
fn is_lc_erased_name(n: Ref<'_, Name>) -> bool {
    matches!(n.view(), NameView::Str(s) if s.pre().is_scalar() && s.str().bytes() == b"lcErased")
}

#[inline]
fn hash_mix(h: u64, v: u64) -> u64 {
    h.wrapping_mul(0x9e3779b97f4a7c15) ^ v.wrapping_add(0x517cc1b727220a95)
}

fn hash_levels<C: Core>(rt: &mut Rt<MetaHost<C>>, mut us: Ref<'_, List<Level>>) -> R<u64> {
    let mut h = 0x123456789abcdefu64;
    while let Some((u, tail)) = us.uncons() {
        h = hash_mix(h, terms::constructors::level_bits(rt, u)?);
        us = tail;
    }
    Ok(h)
}

fn hash_arg_cse<C: Core>(rt: &mut Rt<MetaHost<C>>, a: Ref<'_, LcnfArg>) -> R<u64> {
    match a.view() {
        LcnfArgView::Erased => Ok(0x7001),
        LcnfArgView::Fvar(f) => Ok(hash_mix(0x7002, lean_rt::name::hash(f.fvar_id()))),
        LcnfArgView::Type(t) => {
            let e = t.expr();
            if is_lc_erased_expr(rt, e)? {
                Ok(0x7001)
            } else if let ExprView::Fvar(f) = e.view(rt)? {
                Ok(hash_mix(0x7002, lean_rt::name::hash(f.fvar_id(rt)?)))
            } else {
                // `Expr.hash` is stored in the low 32 bits of `Expr.Data` (canonical under `Expr.eqv`).
                let eh = match e.view(rt)? {
                    ExprView::Bvar(x) => x.data(rt)? & 0xffff_ffff,
                    ExprView::Fvar(x) => x.data(rt)? & 0xffff_ffff,
                    ExprView::Mvar(x) => x.data(rt)? & 0xffff_ffff,
                    ExprView::Sort(x) => x.data(rt)? & 0xffff_ffff,
                    ExprView::Const(x) => x.data(rt)? & 0xffff_ffff,
                    ExprView::App(x) => x.data(rt)? & 0xffff_ffff,
                    ExprView::Lam(x) => x.data(rt)? & 0xffff_ffff,
                    ExprView::ForallE(x) => x.data(rt)? & 0xffff_ffff,
                    ExprView::LetE(x) => x.data(rt)? & 0xffff_ffff,
                    ExprView::Lit(x) => x.data(rt)? & 0xffff_ffff,
                    ExprView::Mdata(x) => x.data_computed(rt)? & 0xffff_ffff,
                    ExprView::Proj(x) => x.data(rt)? & 0xffff_ffff,
                };
                Ok(hash_mix(0x7003, eh))
            }
        }
    }
}

fn hash_lit_cse(v: Ref<'_, LcnfLitValue>) -> u64 {
    match v.view() {
        LcnfLitValueView::Nat(n) => {
            if let Some(u) = n.val().to_machine::<u64>() {
                hash_mix(0x5001, u)
            } else {
                0x5001_ffff
            }
        }
        LcnfLitValueView::Str(s) => {
            let mut h = 0x5002u64;
            for &b in s.val().bytes() {
                h = hash_mix(h, b as u64);
            }
            h
        }
        LcnfLitValueView::Uint8(x) => hash_mix(0x5003, x.val() as u64),
        LcnfLitValueView::Uint16(x) => hash_mix(0x5004, x.val() as u64),
        LcnfLitValueView::Uint32(x) => hash_mix(0x5005, x.val() as u64),
        LcnfLitValueView::Uint64(x) => hash_mix(0x5006, x.val()),
        LcnfLitValueView::Usize(x) => hash_mix(0x5007, x.val()),
    }
}

fn hash_let_value_cse<C: Core>(rt: &mut Rt<MetaHost<C>>, v: Ref<'_, LcnfLetValue>) -> R<u64> {
    match v.view() {
        LcnfLetValueView::Erased => Ok(0x1001),
        LcnfLetValueView::Lit(l) => Ok(hash_lit_cse(l.value())),
        LcnfLetValueView::Proj(p) => {
            let mut h = hash_mix(0x2001, lean_rt::name::hash(p.type_name()));
            h = hash_mix(h, p.idx().to_machine::<u64>().unwrap_or(u64::MAX));
            Ok(hash_mix(h, lean_rt::name::hash(p.struct_())))
        }
        LcnfLetValueView::Const(c) => {
            if c.args().len() == 0 && c.us().uncons().is_none() && is_lc_erased_name(c.decl_name()) {
                return Ok(0x1001);
            }
            let mut h = hash_mix(0x3001, lean_rt::name::hash(c.decl_name()));
            h = hash_mix(h, hash_levels(rt, c.us())?);
            h = hash_mix(h, c.args().len() as u64);
            for a in c.args().iter() {
                h = hash_mix(h, hash_arg_cse(rt, a)?);
            }
            Ok(h)
        }
        LcnfLetValueView::Fvar(f) => {
            let mut h = hash_mix(0x4001, lean_rt::name::hash(f.fvar_id()));
            h = hash_mix(h, f.args().len() as u64);
            for a in f.args().iter() {
                h = hash_mix(h, hash_arg_cse(rt, a)?);
            }
            Ok(h)
        }
        _ => Ok(0x9001),
    }
}

fn args_cse_eq<C: Core>(
    rt: &mut Rt<MetaHost<C>>,
    a: Ref<'_, Array<LcnfArg>>,
    b: Ref<'_, Array<LcnfArg>>,
) -> R<bool> {
    if a.len() != b.len() {
        return Ok(false);
    }
    for i in 0..a.len() {
        let x = a.get(i).unwrap();
        let y = b.get(i).unwrap();
        if x.same(y) {
            continue;
        }
        let eq = match (x.view(), y.view()) {
            (LcnfArgView::Erased, LcnfArgView::Erased) => true,
            (LcnfArgView::Fvar(f1), LcnfArgView::Fvar(f2)) => {
                f1.fvar_id().same(f2.fvar_id()) || lean_rt::name::eq(f1.fvar_id(), f2.fvar_id())
            }
            (LcnfArgView::Erased, LcnfArgView::Type(t)) | (LcnfArgView::Type(t), LcnfArgView::Erased) => {
                is_lc_erased_expr(rt, t.expr())?
            }
            (LcnfArgView::Fvar(f), LcnfArgView::Type(t)) | (LcnfArgView::Type(t), LcnfArgView::Fvar(f)) => {
                matches!(t.expr().view(rt)?, ExprView::Fvar(ef) if lean_rt::name::eq(ef.fvar_id(rt)?, f.fvar_id()))
            }
            (LcnfArgView::Type(t1), LcnfArgView::Type(t2)) => {
                terms::expr_eq(rt, t1.expr(), t2.expr(), false)?
            }
            _ => false,
        };
        if !eq {
            return Ok(false);
        }
    }
    Ok(true)
}

#[inline]
fn nat_eq_cse(a: Ref<'_, Nat>, b: Ref<'_, Nat>) -> bool {
    if a.same(b) {
        return true;
    }
    match (a.to_machine::<u64>(), b.to_machine::<u64>()) {
        (Some(x), Some(y)) => x == y,
        (None, None) => a.big() == b.big(),
        _ => false,
    }
}

fn lit_cse_eq(a: Ref<'_, LcnfLitValue>, b: Ref<'_, LcnfLitValue>) -> bool {
    match (a.view(), b.view()) {
        (LcnfLitValueView::Nat(x), LcnfLitValueView::Nat(y)) => nat_eq_cse(x.val(), y.val()),
        (LcnfLitValueView::Str(x), LcnfLitValueView::Str(y)) => x.val().bytes() == y.val().bytes(),
        (LcnfLitValueView::Uint8(x), LcnfLitValueView::Uint8(y)) => x.val() == y.val(),
        (LcnfLitValueView::Uint16(x), LcnfLitValueView::Uint16(y)) => x.val() == y.val(),
        (LcnfLitValueView::Uint32(x), LcnfLitValueView::Uint32(y)) => x.val() == y.val(),
        (LcnfLitValueView::Uint64(x), LcnfLitValueView::Uint64(y)) => x.val() == y.val(),
        (LcnfLitValueView::Usize(x), LcnfLitValueView::Usize(y)) => x.val() == y.val(),
        _ => false,
    }
}

fn let_value_cse_eq<C: Core>(
    rt: &mut Rt<MetaHost<C>>,
    a: Ref<'_, LcnfLetValue>,
    b: Ref<'_, LcnfLetValue>,
) -> R<bool> {
    if a.same(b) {
        return Ok(true);
    }
    let a_erased = matches!(a.view(), LcnfLetValueView::Erased)
        || matches!(a.view(), LcnfLetValueView::Const(c) if c.args().len() == 0 && c.us().uncons().is_none() && is_lc_erased_name(c.decl_name()));
    let b_erased = matches!(b.view(), LcnfLetValueView::Erased)
        || matches!(b.view(), LcnfLetValueView::Const(c) if c.args().len() == 0 && c.us().uncons().is_none() && is_lc_erased_name(c.decl_name()));
    if a_erased || b_erased {
        return Ok(a_erased && b_erased);
    }
    match (a.view(), b.view()) {
        (LcnfLetValueView::Lit(x), LcnfLetValueView::Lit(y)) => Ok(lit_cse_eq(x.value(), y.value())),
        (LcnfLetValueView::Proj(x), LcnfLetValueView::Proj(y)) => Ok(
            (x.struct_().same(y.struct_()) || lean_rt::name::eq(x.struct_(), y.struct_()))
                && nat_eq_cse(x.idx(), y.idx())
                && (x.type_name().same(y.type_name()) || lean_rt::name::eq(x.type_name(), y.type_name())),
        ),
        (LcnfLetValueView::Const(x), LcnfLetValueView::Const(y)) => {
            if !(x.decl_name().same(y.decl_name()) || lean_rt::name::eq(x.decl_name(), y.decl_name())) {
                return Ok(false);
            }
            if !terms::levels_eq(rt, x.us(), y.us())? {
                return Ok(false);
            }
            args_cse_eq(rt, x.args(), y.args())
        }
        (LcnfLetValueView::Fvar(x), LcnfLetValueView::Fvar(y)) => {
            if !(x.fvar_id().same(y.fvar_id()) || lean_rt::name::eq(x.fvar_id(), y.fvar_id())) {
                return Ok(false);
            }
            args_cse_eq(rt, x.args(), y.args())
        }
        _ => Ok(false),
    }
}

struct CseRunner {
    env: Obj<Any>,
    should_elim_fun_decls: bool,
    overlay: PureOverlay,
    subst: FVarMap<Obj<FVarId>>,
    map: hashbrown::HashTable<(u64, Obj<LcnfLetValue>, Obj<FVarId>)>,
    trail: Vec<(u64, Obj<LcnfLetValue>)>,
    expr_memo: FxHashMap<ObjId, Obj<Expr>>,
}

impl CseRunner {
    #[inline]
    fn norm_fvar<'s>(&'s self, mut fv: Ref<'s, FVarId>) -> Ref<'s, FVarId> {
        if self.subst.is_empty() {
            return fv;
        }
        let mut hops = 0usize;
        while let Some(next) = self.subst.get(fv) {
            fv = next.borrow();
            hops += 1;
            if hops > 64 {
                break;
            }
        }
        fv
    }

    fn norm_expr<C: Core>(&mut self, rt: &mut Rt<MetaHost<C>>, e: Ref<'_, Expr>) -> R<Obj<Expr>> {
        if self.subst.is_empty() || !has_fvar(rt, e)? {
            return Ok(e.to_owned());
        }
        self.expr_memo.clear();
        self.norm_expr_go(rt, e)
    }

    fn norm_expr_go<C: Core>(&mut self, rt: &mut Rt<MetaHost<C>>, e: Ref<'_, Expr>) -> R<Obj<Expr>> {
        if !has_fvar(rt, e)? {
            return Ok(e.to_owned());
        }
        let key = e.id();
        if let Some(cached) = self.expr_memo.get(&key) {
            return Ok(cached.clone());
        }
        let res = match e.view(rt)? {
            ExprView::Fvar(f) => {
                let fv = f.fvar_id(rt)?;
                let nfv = self.norm_fvar(fv);
                if nfv.same(fv) {
                    e.to_owned()
                } else {
                    terms::constructors::mk_fvar(nfv.to_owned())
                }
            }
            ExprView::App(a) => {
                let (f0, x0) = (a.fn_(rt)?, a.arg(rt)?);
                let f1 = self.norm_expr_go(rt, f0)?;
                let x1 = self.norm_expr_go(rt, x0)?;
                if f1.borrow().same(f0) && x1.borrow().same(x0) {
                    e.to_owned()
                } else {
                    terms::constructors::mk_app(rt, f1, x1)?
                }
            }
            ExprView::ForallE(f) => {
                let (d0, b0) = (f.binder_type(rt)?, f.body(rt)?);
                let d1 = self.norm_expr_go(rt, d0)?;
                let b1 = self.norm_expr_go(rt, b0)?;
                if d1.borrow().same(d0) && b1.borrow().same(b0) {
                    e.to_owned()
                } else {
                    { let bn = f.binder_name(rt)?.to_owned(); let bi = f.binder_info(rt)?; terms::constructors::mk_binding(rt, FORALL, bn, d1, b1, bi)? }
                }
            }
            ExprView::Lam(l) => {
                let (d0, b0) = (l.binder_type(rt)?, l.body(rt)?);
                let d1 = self.norm_expr_go(rt, d0)?;
                let b1 = self.norm_expr_go(rt, b0)?;
                if d1.borrow().same(d0) && b1.borrow().same(b0) {
                    e.to_owned()
                } else {
                    { let bn = l.binder_name(rt)?.to_owned(); let bi = l.binder_info(rt)?; terms::constructors::mk_binding(rt, LAM, bn, d1, b1, bi)? }
                }
            }
            ExprView::Mdata(m) => {
                let inner0 = m.expr(rt)?;
                let inner1 = self.norm_expr_go(rt, inner0)?;
                if inner1.borrow().same(inner0) {
                    e.to_owned()
                } else {
                    { let d = m.data(rt)?.to_owned(); terms::mk_mdata(rt, d, inner1)? }
                }
            }
            _ => e.to_owned(),
        };
        self.expr_memo.insert(key, res.clone());
        Ok(res)
    }

    fn norm_args<C: Core>(&mut self, rt: &mut Rt<MetaHost<C>>, args: Ref<'_, Array<LcnfArg>>) -> R<Obj<Array<LcnfArg>>> {
        if self.subst.is_empty() || args.len() == 0 {
            return Ok(args.to_owned());
        }
        let mut out: SmallVec<[Obj<LcnfArg>; 8]> = SmallVec::with_capacity(args.len());
        let mut changed = false;
        for a in args.iter() {
            let na = match a.view() {
                LcnfArgView::Fvar(f) => {
                    let nfv = self.norm_fvar(f.fvar_id());
                    if nfv.same(f.fvar_id()) {
                        a.to_owned()
                    } else {
                        changed = true;
                        Obj::<LcnfArg>::fvar(nfv.to_owned())
                    }
                }
                LcnfArgView::Type(t) => {
                    let ne = self.norm_expr(rt, t.expr())?;
                    if ne.borrow().same(t.expr()) {
                        a.to_owned()
                    } else {
                        changed = true;
                        Obj::<LcnfArg>::type_(ne)
                    }
                }
                LcnfArgView::Erased => a.to_owned(),
            };
            out.push(na);
        }
        if !changed {
            Ok(args.to_owned())
        } else {
            Ok(Obj::array_of(out.into_iter()))
        }
    }

    fn norm_params<C: Core>(&mut self, rt: &mut Rt<MetaHost<C>>, ps: Ref<'_, Array<LcnfParam>>) -> R<Obj<Array<LcnfParam>>> {
        if self.subst.is_empty() || ps.len() == 0 {
            return Ok(ps.to_owned());
        }
        let mut out: SmallVec<[Obj<LcnfParam>; 8]> = SmallVec::with_capacity(ps.len());
        let mut changed = false;
        for p in ps.iter() {
            let nty = self.norm_expr(rt, p.type_())?;
            if nty.borrow().same(p.type_()) {
                out.push(p.to_owned());
            } else {
                changed = true;
                let np = Obj::<LcnfParam>::new(p.fvar_id().to_owned(), p.binder_name().to_owned(), nty, p.borrow());
                self.overlay.add_param_update(np.clone());
                out.push(np);
            }
        }
        if !changed {
            Ok(ps.to_owned())
        } else {
            Ok(Obj::array_of(out.into_iter()))
        }
    }

    fn norm_let_decl<C: Core>(&mut self, rt: &mut Rt<MetaHost<C>>, d: Ref<'_, LcnfLetDecl>) -> R<Obj<LcnfLetDecl>> {
        if self.subst.is_empty() {
            return Ok(d.to_owned());
        }
        let nty = self.norm_expr(rt, d.type_())?;
        let v = d.value();
        let nv = match v.view() {
            LcnfLetValueView::Proj(p) => {
                let nfv = self.norm_fvar(p.struct_());
                if nfv.same(p.struct_()) {
                    v.to_owned()
                } else {
                    Obj::<LcnfLetValue>::proj(p.type_name().to_owned(), p.idx().to_owned(), nfv.to_owned())
                }
            }
            LcnfLetValueView::Const(c) => {
                let nargs = self.norm_args(rt, c.args())?;
                if nargs.borrow().same(c.args()) {
                    v.to_owned()
                } else {
                    Obj::<LcnfLetValue>::const_(c.decl_name().to_owned(), c.us().to_owned(), nargs)
                }
            }
            LcnfLetValueView::Fvar(f) => {
                let nfv = self.norm_fvar(f.fvar_id()).to_owned();
                let nargs = self.norm_args(rt, f.args())?;
                if nfv.borrow().same(f.fvar_id()) && nargs.borrow().same(f.args()) {
                    v.to_owned()
                } else {
                    Obj::<LcnfLetValue>::fvar(nfv, nargs)
                }
            }
            _ => v.to_owned(),
        };
        if nty.borrow().same(d.type_()) && nv.borrow().same(v) {
            Ok(d.to_owned())
        } else {
            let nd = Obj::<LcnfLetDecl>::new(d.fvar_id().to_owned(), d.binder_name().to_owned(), nty, nv);
            self.overlay.add_let_update(nd.clone());
            Ok(nd)
        }
    }

    fn pop_scope<C: Core>(&mut self, rt: &mut Rt<MetaHost<C>>, mark: usize) -> R<()> {
        while self.trail.len() > mark {
            let (h, val) = self.trail.pop().unwrap();
            let mut trap: Option<lean_rt::interp::Trap> = None;
            let entry = self.map.find_entry(h, |(_, k, _)| {
                if trap.is_some() {
                    return false;
                }
                match let_value_cse_eq(rt, k.borrow(), val.borrow()) {
                    Ok(b) => b,
                    Err(t) => {
                        trap = Some(t);
                        false
                    }
                }
            });
            if let Some(t) = trap {
                return Err(t);
            }
            if let Ok(occ) = entry {
                occ.remove();
            }
        }
        Ok(())
    }

    fn go_fun_decl<C: Core>(&mut self, rt: &mut Rt<MetaHost<C>>, d: Ref<'_, LcnfFunDecl>) -> CseR<Obj<LcnfFunDecl>> {
        let nty = self.norm_expr(rt, d.type_())?;
        let nps = self.norm_params(rt, d.params())?;
        let mark = self.trail.len();
        let nval = self.go(rt, d.value());
        self.pop_scope(rt, mark)?;
        let nval = nval?;
        if nty.borrow().same(d.type_()) && nps.borrow().same(d.params()) && nval.borrow().same(d.value()) {
            Ok(d.to_owned())
        } else {
            let nd = Obj::<LcnfFunDecl>::new(
                d.fvar_id().to_owned(),
                d.binder_name().to_owned(),
                nps,
                nty,
                nval,
            );
            self.overlay.add_fun_update(nd.clone());
            Ok(nd)
        }
    }

    fn go<C: Core>(&mut self, rt: &mut Rt<MetaHost<C>>, root: Ref<'_, LcnfCode>) -> CseR<Obj<LcnfCode>> {
        enum Frame<'a> {
            Let(Ref<'a, LcnfCode>, Ref<'a, LcnfLetDecl>, Obj<LcnfLetDecl>),
            Fun(Ref<'a, LcnfCode>, Ref<'a, LcnfFunDecl>, Obj<LcnfFunDecl>),
            Jp(Ref<'a, LcnfCode>, Ref<'a, LcnfFunDecl>, Obj<LcnfFunDecl>),
        }
        let mut frames: Vec<Frame<'_>> = Vec::new();
        let mut cur = root;
        let mut tail = loop {
            match cur.view() {
                LcnfCodeView::Let(c) => {
                    let orig_decl = c.decl();
                    let decl = self.norm_let_decl(rt, orig_decl)?;
                    let val = decl.borrow().value();
                    let never_extract = if let LcnfLetValueView::Const(cc) = val.view() {
                        env::compiler::has_never_extract(rt, self.env.borrow(), cc.decl_name().erase())?
                    } else {
                        false
                    };
                    if !never_extract {
                        let h = hash_let_value_cse(rt, val)?;
                        let mut trap: Option<lean_rt::interp::Trap> = None;
                        let hit = self
                            .map
                            .find(h, |(_, k, _)| {
                                if trap.is_some() {
                                    return false;
                                }
                                match let_value_cse_eq(rt, k.borrow(), val) {
                                    Ok(b) => b,
                                    Err(t) => {
                                        trap = Some(t);
                                        false
                                    }
                                }
                            })
                            .map(|(_, _, fv)| fv.clone());
                        if let Some(t) = trap {
                            return Err(CseErr::Trap(t));
                        }
                        if let Some(existing_fv) = hit {
                            self.overlay.erase_let_id(decl.borrow().fvar_id());
                            self.subst.insert(decl.borrow().fvar_id().to_owned(), existing_fv);
                            cur = c.k();
                            continue;
                        }
                        let val_owned = val.to_owned();
                        let fv_owned = decl.borrow().fvar_id().to_owned();
                        self.map.insert_unique(h, (h, val_owned.clone(), fv_owned), |(eh, _, _)| *eh);
                        self.trail.push((h, val_owned));
                    }
                    frames.push(Frame::Let(cur, orig_decl, decl));
                    cur = c.k();
                }
                LcnfCodeView::Fun(c) => {
                    if self.should_elim_fun_decls {
                        return Err(CseErr::BailToLean);
                    }
                    let orig_decl = c.decl();
                    let decl = self.go_fun_decl(rt, orig_decl)?;
                    frames.push(Frame::Fun(cur, orig_decl, decl));
                    cur = c.k();
                }
                LcnfCodeView::Jp(c) => {
                    let orig_decl = c.decl();
                    let decl = self.go_fun_decl(rt, orig_decl)?;
                    frames.push(Frame::Jp(cur, orig_decl, decl));
                    cur = c.k();
                }
                LcnfCodeView::Cases(c) => {
                    let cs = c.cases();
                    let discr = self.norm_fvar(cs.discr()).to_owned();
                    let res_ty = self.norm_expr(rt, cs.result_type())?;
                    let alts = cs.alts();
                    let mut nalts: SmallVec<[Obj<LcnfAlt>; 8]> = SmallVec::with_capacity(alts.len());
                    let mut alts_changed = false;
                    for alt in alts.iter() {
                        let mark = self.trail.len();
                        let nalt = match alt.view() {
                            LcnfAltView::Alt(a) => {
                                let nps = self.norm_params(rt, a.params())?;
                                let nk = self.go(rt, a.code());
                                self.pop_scope(rt, mark)?;
                                let nk = nk?;
                                if nps.borrow().same(a.params()) && nk.borrow().same(a.code()) {
                                    alt.to_owned()
                                } else {
                                    alts_changed = true;
                                    Obj::<LcnfAlt>::alt(a.ctor_name().to_owned(), nps, nk)
                                }
                            }
                            LcnfAltView::Default(a) => {
                                let nk = self.go(rt, a.code());
                                self.pop_scope(rt, mark)?;
                                let nk = nk?;
                                if nk.borrow().same(a.code()) {
                                    alt.to_owned()
                                } else {
                                    alts_changed = true;
                                    Obj::<LcnfAlt>::default(nk)
                                }
                            }
                            LcnfAltView::CtorAlt(_) => {
                                self.pop_scope(rt, mark)?;
                                return Err(CseErr::BailToLean);
                            }
                        };
                        nalts.push(nalt);
                    }
                    if !alts_changed
                        && discr.borrow().same(cs.discr())
                        && res_ty.borrow().same(cs.result_type())
                    {
                        break cur.to_owned();
                    }
                    break Obj::<LcnfCode>::cases(Obj::<LcnfCases>::new(
                        cs.type_name().to_owned(),
                        res_ty,
                        discr,
                        Obj::array_of(nalts.into_iter()),
                    ));
                }
                LcnfCodeView::Return(r) => {
                    let fv = self.norm_fvar(r.fvar_id());
                    if fv.same(r.fvar_id()) {
                        break cur.to_owned();
                    }
                    break Obj::<LcnfCode>::return_(fv.to_owned());
                }
                LcnfCodeView::Jmp(j) => {
                    let fv = self.norm_fvar(j.fvar_id()).to_owned();
                    let nargs = self.norm_args(rt, j.args())?;
                    if fv.borrow().same(j.fvar_id()) && nargs.borrow().same(j.args()) {
                        break cur.to_owned();
                    }
                    break Obj::<LcnfCode>::jmp(fv, nargs);
                }
                LcnfCodeView::Unreach(_) => break cur.to_owned(),
                _ => return Err(CseErr::BailToLean),
            }
        };
        for frame in frames.into_iter().rev() {
            tail = match frame {
                Frame::Let(orig_code, orig_decl, decl) => {
                    let orig_k = match orig_code.view() {
                        LcnfCodeView::Let(c) => c.k(),
                        _ => unreachable!(),
                    };
                    if decl.borrow().same(orig_decl) && tail.borrow().same(orig_k) {
                        orig_code.to_owned()
                    } else {
                        Obj::<LcnfCode>::let_(decl, tail)
                    }
                }
                Frame::Fun(orig_code, orig_decl, decl) => {
                    let orig_k = match orig_code.view() {
                        LcnfCodeView::Fun(c) => c.k(),
                        _ => unreachable!(),
                    };
                    if decl.borrow().same(orig_decl) && tail.borrow().same(orig_k) {
                        orig_code.to_owned()
                    } else {
                        Obj::<LcnfCode>::fun(decl, tail)
                    }
                }
                Frame::Jp(orig_code, orig_decl, decl) => {
                    let orig_k = match orig_code.view() {
                        LcnfCodeView::Jp(c) => c.k(),
                        _ => unreachable!(),
                    };
                    if decl.borrow().same(orig_decl) && tail.borrow().same(orig_k) {
                        orig_code.to_owned()
                    } else {
                        Obj::<LcnfCode>::jp(decl, tail)
                    }
                }
            };
        }
        Ok(tail)
    }
}

lean_rt::prim! {
    /// Whole-pass native implementation of `Lean.Compiler.LCNF.Code.cse`.
    fn lcnf_code_cse[C: Core](rt: MetaHost<C>) for lean_rt::overrides::LcnfCodeCse => (should_elim_fun_decls, code, c_ctx, c_st, core_ctx, core_st, w) -> Obj<EstOut<Any, Any, LcnfCode>> {
        let env_obj = core_st.with_value(rt, |st| st.env().to_owned());
        let checked_env = Env::resolve(rt, env_obj.borrow())?;
        if !env::elaborates_natively(rt, checked_env) {
            return rt.fallback_fn((should_elim_fun_decls, code, c_ctx, c_st, core_ctx, core_st, w));
        }
        let Some(overlay) = PureOverlay::from_state(rt, c_st, core_st) else {
            return rt.fallback_fn((should_elim_fun_decls, code, c_ctx, c_st, core_ctx, core_st, w));
        };
        let mut runner = CseRunner {
            env: env_obj,
            should_elim_fun_decls,
            overlay,
            subst: FVarMap::new(),
            map: hashbrown::HashTable::new(),
            trail: Vec::new(),
            expr_memo: FxHashMap::default(),
        };
        match runner.go(rt, code.borrow()) {
            Ok(new_code) => {
                runner.overlay.flush(rt, c_st, core_st)?;
                Ok(Obj::<EstOut<Any, Any, LcnfCode>>::ok(new_code))
            }
            Err(CseErr::Trap(t)) => Err(t),
            Err(CseErr::BailToLean) => {
                drop(runner);
                rt.fallback_fn((should_elim_fun_decls, code, c_ctx, c_st, core_ctx, core_st, w))
            }
        }
    }
}

pub(super) fn register<C: Core>(rt: &mut Rt<MetaHost<C>>) {
    rt.over_sig(lcnf_decl_simp::<C>());
    rt.over_sig(lcnf_code_cse::<C>());
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn fvar_bloom_and_upsert_overlay_unit() {
        let mut b1 = FVarBloom::ZERO;
        assert!(b1.is_zero());
        let fv1 = Obj::<Name>::of_str("_bloom_a");
        let fv2 = Obj::<Name>::of_str("_bloom_b");
        let h1 = lean_rt::name::hash(fv1.borrow());
        let h2 = lean_rt::name::hash(fv2.borrow());
        assert!(!b1.may_contain(h1));
        b1.insert(fv1.borrow());
        assert!(!b1.is_zero());
        assert!(b1.may_contain(h1));
        let mut b2 = FVarBloom::ZERO;
        b2.insert(fv2.borrow());
        let u = b1.union(b2);
        assert!(u.may_contain(h1));
        assert!(u.may_contain(h2));
        assert!(FVarBloom::ALL.may_contain(h1));
        assert!(FVarBloom::ALL.may_contain(h2));

        // `upsert_overlay` preserves `Fresh` state on existing fresh entries and inserts `Updated` otherwise.
        let mut map: FVarMap<OverlayEntry<Name>> = FVarMap::new();
        map.insert(fv1.clone(), OverlayEntry::Fresh(Obj::<Name>::of_str("v1")));
        map.upsert_overlay(fv1.clone(), Obj::<Name>::of_str("v2"));
        assert!(matches!(map.get(fv1.borrow()), Some(OverlayEntry::Fresh(_))));
        map.upsert_overlay(fv2.clone(), Obj::<Name>::of_str("v3"));
        assert!(matches!(map.get(fv2.borrow()), Some(OverlayEntry::Updated(_))));
        map.erase_overlay(fv1.borrow());
        assert!(map.get(fv1.borrow()).is_none(), "erasing a Fresh entry removes it from the overlay");
        map.erase_overlay(fv2.borrow());
        assert!(matches!(map.get(fv2.borrow()), Some(OverlayEntry::Erased)));
        map.upsert_overlay(fv2.clone(), Obj::<Name>::of_str("v4"));
        assert!(matches!(map.get(fv2.borrow()), Some(OverlayEntry::Updated(_))));
    }
}
