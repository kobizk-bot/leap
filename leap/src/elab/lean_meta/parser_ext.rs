//! Fast Rust implementation of `Lean.Parser.ParserExtension.addEntryImpl`, `SyntaxNodeKindSet.insert`,
//! and `TokenMap.insert`, matching Lean 4.35 bit-for-bit with in-place FBIP updates when exclusive.
#![forbid(unsafe_code)]
use super::MetaHost;
use super::phm::{self, Keys};
use super::terms::queries::{name_tree_prepend, name_tree_prepend_any};
use crate::core::Core;
use lean_rt::containers::ByteArray;
use lean_rt::interp::{R, Rt, Trap};
use lean_rt::obj::{Any, Obj, Ref};
use lean_rt::view::{List, Nat, Prod, Str};
#[cfg(test)]
use lean_rt::view::Opt;
use lean_rt::views::{
    self as lean, DataTrie, DataTrieMut, DataTrieView, FirstTokensView, Name,
    ParserCategory, ParserExtensionEntry, ParserExtensionEntryView, ParserExtensionState,
    ParserOLeanEntry, ParserOLeanEntryView, PhmEntry, PhmEntryMut, PhmNode, PhmNodeMut,
    PrattParsingTables, TreeImpl, TreeImplView,
};
use rustc_hash::{FxHashMap, FxHashSet};
use smallvec::SmallVec;
use std::convert::Infallible;

type H<C> = MetaHost<C>;

/// A compact inline-stored token key for skipping duplicate `Entry.token` entries during an import fold.
pub(super) type SeenTokens = FxHashSet<SmallVec<[u8; 24]>>;

struct NamePhmKeys;

impl Keys<Name> for NamePhmKeys {
    type Error = Infallible;
    #[inline(always)]
    fn hash(&mut self, key: Ref<Name>) -> Result<u64, Infallible> {
        Ok(lean_rt::name::hash(key))
    }
    #[inline(always)]
    fn equal(&mut self, key: Ref<Name>, other: Ref<Name>) -> Result<bool, Infallible> {
        Ok(lean_rt::name::eq(key, other))
    }
}

#[inline]
fn empty_phm<K, V>() -> Obj<PhmNode<K, V>> {
    Obj::<PhmNode<K, V>>::entries(Obj::array_of(
        (0..32).map(|_| Obj::<PhmEntry<K, V, PhmNode<K, V>>>::null()),
    ))
}

#[inline]
fn empty_tables() -> Obj<PrattParsingTables> {
    Obj::<PrattParsingTables>::new(
        Obj::<TreeImpl<Name, List<Prod<Any, Nat>>>>::leaf(),
        Obj::list_of(std::iter::empty()),
        Obj::<TreeImpl<Name, List<Prod<Any, Nat>>>>::leaf(),
        Obj::list_of(std::iter::empty()),
    )
}

/// Whether `key` has a `some _` value in `t`; `None` if a node is malformed (fewer children than bytes).
#[inline]
fn trie_contains(mut t: Ref<'_, DataTrie<Str>>, key: &[u8]) -> Option<bool> {
    for &byte in key {
        t = match t.view() {
            DataTrieView::Leaf(_) => return Some(false),
            DataTrieView::Node1(n) if n.field1() == byte => n.field2(),
            DataTrieView::Node1(_) => return Some(false),
            DataTrieView::Node(n) => {
                let Some(i) = n.field1().as_slice().iter().position(|&b| b == byte) else {
                    return Some(false);
                };
                n.field2().get(i)?
            }
        };
    }
    let val = match t.view() {
        DataTrieView::Leaf(l) => l.field0(),
        DataTrieView::Node1(n) => n.field0(),
        DataTrieView::Node(n) => n.field0(),
    };
    Some(val.get().is_some())
}

fn trie_suffix(key: &[u8], val: Obj<Str>) -> Obj<DataTrie<Str>> {
    let mut tree = Obj::<DataTrie<Str>>::leaf(Obj::some(val));
    for &byte in key.iter().rev() {
        tree = Obj::<DataTrie<Str>>::node1(Obj::none(), byte, tree);
    }
    tree
}

/// Insert `key => val` into a `Lean.Data.Trie String`, matching Lean's `Trie.upsert` child order with FBIP reuse.
fn trie_insert_token(t: Obj<DataTrie<Str>>, key: &[u8], val: Obj<Str>) -> Obj<DataTrie<Str>> {
    if key.is_empty() {
        return match t.into_mut() {
            DataTrieMut::Leaf(mut l) => {
                l.set_field0(Obj::some(val));
                l.into_obj()
            }
            DataTrieMut::Node1(mut n) => {
                n.set_field0(Obj::some(val));
                n.into_obj()
            }
            DataTrieMut::Node(mut n) => {
                n.set_field0(Obj::some(val));
                n.into_obj()
            }
        };
    }
    let byte = key[0];
    let rest = &key[1..];
    match t.into_mut() {
        DataTrieMut::Leaf(mut l) => {
            let v = l.replace_field0(Obj::none());
            drop(l);
            Obj::<DataTrie<Str>>::node1(v, byte, trie_suffix(rest, val))
        }
        DataTrieMut::Node1(mut n) => {
            let old = { let DataTrieView::Node1(v) = n.get().view() else { unreachable!() }; v.field1() };
            if byte == old {
                n.update_field2(|child| trie_insert_token(child, rest, val));
                n.into_obj()
            } else {
                let tail = trie_suffix(rest, val);
                let v = n.replace_field0(Obj::none());
                let old_child = n.replace_field2(Obj::<DataTrie<Str>>::leaf(Obj::none()));
                drop(n);
                let bytes = Obj::<ByteArray>::of_slice(&[byte, old]);
                let children = Obj::array_of([tail, old_child].into_iter());
                Obj::<DataTrie<Str>>::node(v, bytes, children)
            }
        }
        DataTrieMut::Node(mut n) => {
            let hit = { let DataTrieView::Node(v) = n.get().view() else { unreachable!() }; v.field1().as_slice().iter().position(|&b| b == byte).map(|idx| (idx, idx < v.field2().len())) };
            if let Some((idx, in_bounds)) = hit {
                if in_bounds {
                    n.update_field2(|mut cs| { cs.update(idx, |c| trie_insert_token(c, rest, val)); cs });
                }
                n.into_obj()
            } else {
                let tail = trie_suffix(rest, val);
                n.update_field1(|b| b.push(byte));
                n.update_field2(|cs| cs.push(tail));
                n.into_obj()
            }
        }
    }
}

/// Update an existing key `key` (whose presence was verified) in a `PersistentHashMap Name V` in place when exclusive,
/// transferring the existing value owned with refcount 1 into `f` so nested fields also update in place.
fn phm_update_present<V>(
    node: Obj<PhmNode<Name, V>>,
    hash: u64,
    key: Ref<'_, Name>,
    f: impl FnOnce(Obj<V>) -> R<Obj<V>>,
) -> R<Obj<PhmNode<Name, V>>> {
    match node.into_mut() {
        PhmNodeMut::Entries(e) => {
            let i = (hash & 31) as usize;
            e.try_update_es(|entries| {
                entries.try_update(i, |entry| match entry.into_mut() {
                    PhmEntryMut::Entry(x) => x.try_update_val(f).map(|x| x.into_obj()),
                    PhmEntryMut::Ref(r) => {
                        r.try_update_node(|n| phm_update_present(n, hash >> 5, key, f))
                            .map(|r| r.into_obj())
                    }
                    PhmEntryMut::Null => unreachable!("verified present category missing in PHashMap"),
                })
            })
            .map(|e| e.into_obj())
        }
        PhmNodeMut::Collision(c) => {
            let idx = {
                let lean::PhmNodeView::Collision(v) = c.get().view() else { unreachable!() };
                v.ks().iter()
                .position(|k| lean_rt::name::eq(key, k))
                .expect("verified present category missing in PHashMap collision")
            };
            c.try_update_vs(|vs| vs.try_update(idx, f)).map(|c| c.into_obj())
        }
    }
}

/// Core `ParserExtension.addEntryImpl` on owned `state` and borrowed `entry`.
/// Returns `Ok(Ok(next_state))` on normal paths, or `Ok(Err(state))` when the entry triggers an error
/// (`empty token` or `unknown parser category`, or malformed trie) so the caller can fall back to Lean IR.
pub(super) fn add_entry_core(
    state: Obj<ParserExtensionState>,
    entry: Ref<'_, ParserExtensionEntry>,
    seen_tokens: Option<&mut SeenTokens>,
) -> R<Result<Obj<ParserExtensionState>, Obj<ParserExtensionState>>> {
    match entry.view() {
        ParserExtensionEntryView::Token(t) => {
            let tk = t.val();
            let bytes = tk.bytes();
            if bytes.is_empty() {
                return Ok(Err(state));
            }
            if let Some(seen) = seen_tokens {
                if seen.contains(bytes) {
                    return Ok(Ok(state));
                }
                match trie_contains(state.borrow().tokens(), bytes) {
                    Some(true) => {
                        seen.insert(SmallVec::from_slice(bytes));
                        return Ok(Ok(state));
                    }
                    Some(false) => {
                        let mut s = state.into_mut();
                        s.update_tokens(|tokens| trie_insert_token(tokens, bytes, tk.to_owned()));
                        seen.insert(SmallVec::from_slice(bytes));
                        return Ok(Ok(s.into_obj()));
                    }
                    None => return Ok(Err(state)),
                }
            }
            match trie_contains(state.borrow().tokens(), bytes) {
                Some(true) => Ok(Ok(state)),
                Some(false) => {
                    let mut s = state.into_mut();
                    s.update_tokens(|tokens| trie_insert_token(tokens, bytes, tk.to_owned()));
                    Ok(Ok(s.into_obj()))
                }
                None => Ok(Err(state)),
            }
        }
        ParserExtensionEntryView::Kind(k) => {
            let kind = k.val();
            let h = lean_rt::name::hash(kind);
            let mut s = state.into_mut();
            s.update_kinds(|kinds| {
                phm::phm_insert(&mut NamePhmKeys, kinds, h, 1, kind.to_owned(), Obj::scalar(0))
                    .unwrap()
            });
            Ok(Ok(s.into_obj()))
        }
        ParserExtensionEntryView::Category(c) => {
            let cat_name = c.cat_name();
            let h = lean_rt::name::hash(cat_name);
            let exists = phm::phm_find(state.borrow().categories(), h, |k| {
                Ok::<_, Infallible>(lean_rt::name::eq(cat_name, k))
            })
            .unwrap()
            .is_some();
            if exists {
                return Ok(Ok(state));
            }
            let cat = Obj::<ParserCategory>::new(
                c.decl_name().to_owned(),
                empty_phm(),
                empty_tables(),
                c.behavior(),
            );
            let mut s = state.into_mut();
            s.update_categories(|cats| {
                phm::phm_insert(&mut NamePhmKeys, cats, h, 1, cat_name.to_owned(), cat).unwrap()
            });
            Ok(Ok(s.into_obj()))
        }
        ParserExtensionEntryView::Parser(p_entry) => {
            let parser = p_entry.p();
            let first_tokens = parser.field(0).field(2).downcast::<lean::FirstTokens>().map_err(Trap)?;
            add_parser_direct(
                state,
                p_entry.cat_name(),
                p_entry.decl_name(),
                p_entry.leading(),
                parser.to_owned(),
                first_tokens,
                p_entry.prio(),
            )
        }
    }
}

/// Insert a parser entry directly into `state` without allocating an intermediate `Entry.parser`.
pub(super) fn add_parser_direct(
    state: Obj<ParserExtensionState>,
    cat_name: Ref<'_, Name>,
    decl_name: Ref<'_, Name>,
    leading: bool,
    parser: Obj,
    first_tokens: Ref<'_, lean::FirstTokens>,
    prio: Ref<'_, Nat>,
) -> R<Result<Obj<ParserExtensionState>, Obj<ParserExtensionState>>> {
    let h = lean_rt::name::hash(cat_name);
    let exists = phm::phm_find(state.borrow().categories(), h, |k| {
        Ok::<_, Infallible>(lean_rt::name::eq(cat_name, k))
    })
    .unwrap()
    .is_some();
    if !exists {
        return Ok(Err(state));
    }
    let decl_hash = lean_rt::name::hash(decl_name);
    let mut s = state.into_mut();
    s = s.try_update_categories(|cats| {
        phm_update_present(cats, h, cat_name, |cat| {
            let mut cat = cat.into_mut();
            cat.update_kinds(|kinds| {
                phm::phm_insert(
                    &mut NamePhmKeys,
                    kinds,
                    decl_hash,
                    1,
                    decl_name.to_owned(),
                    Obj::scalar(0),
                )
                .unwrap()
            });
            let pair = Obj::<Prod<Any, Nat>>::pair(parser, prio.to_owned());
            cat = cat.try_update_tables(|tables| {
                let mut tables = tables.into_mut();
                let token_list = match first_tokens.view() {
                    FirstTokensView::Tokens(tks) => Some(tks.field0()),
                    FirstTokensView::OptTokens(tks) => Some(tks.field0()),
                    FirstTokensView::Epsilon | FirstTokensView::Unknown => None,
                };
                match token_list {
                    Some(tks) => {
                        let mut uniq: SmallVec<[Ref<'_, Str>; 4]> = SmallVec::new();
                        for tk in tks.iter() {
                            let b = tk.bytes();
                            if !uniq.iter().any(|u| u.bytes() == b) {
                                uniq.push(tk);
                            }
                        }
                        let n = uniq.len();
                        if n > 0 {
                            let mut pair = Some(pair);
                            let update_table = |mut tbl: Obj<TreeImpl<Name, List<Prod<Any, Nat>>>>| -> R<_> {
                                for (idx, tk) in uniq.into_iter().enumerate() {
                                    let key = Obj::<Name>::str(
                                        Obj::<Name>::anonymous_impl(),
                                        tk.to_owned(),
                                    );
                                    let p = if idx + 1 == n {
                                        pair.take().unwrap()
                                    } else {
                                        pair.as_ref().unwrap().clone()
                                    };
                                    tbl = name_tree_prepend(tbl, key, p)?;
                                }
                                Ok(tbl)
                            };
                            tables = if leading {
                                tables.try_update_leading_table(update_table)?
                            } else {
                                tables.try_update_trailing_table(update_table)?
                            };
                        }
                    }
                    None => {
                        if leading {
                            tables.update_leading_parsers(|ps| Obj::<List<_>>::cons(pair, ps));
                        } else {
                            tables.update_trailing_parsers(|ps| Obj::<List<_>>::cons(pair, ps));
                        }
                    }
                }
                Ok(tables.into_obj())
            })?;
            Ok(cat.into_obj())
        })
    })?;
    Ok(Ok(s.into_obj()))
}

/// Verified function IDs for Lean 4.37's `mkLazyImportedParser` closure family.
#[derive(Clone, Copy)]
pub(super) struct LazyParserFns {
    pub lam0: u32,
    pub lam1: u32,
    pub lam2: u32,
    pub lam3: u32,
}

impl LazyParserFns {
    pub(super) fn lookup<C: Core>(rt: &Rt<H<C>>) -> Option<Self> {
        let lam0 = rt.find_str("_private.Lean.Parser.Extension.0.Lean.Parser.mkLazyImportedParser._lam_0")?;
        let lam1 = rt.find_str("_private.Lean.Parser.Extension.0.Lean.Parser.mkLazyImportedParser._lam_1._boxed")?;
        let lam2 = rt.find_str("_private.Lean.Parser.Extension.0.Lean.Parser.mkLazyImportedParser._lam_2._boxed")?;
        let lam3 = rt.find_str("_private.Lean.Parser.Extension.0.Lean.Parser.mkLazyImportedParser._lam_3._boxed")?;
        if rt.arity(lam0) != Some(6)
            || rt.arity(lam1) != Some(2)
            || rt.arity(lam2) != Some(2)
            || rt.arity(lam3) != Some(3)
        {
            return None;
        }
        Some(Self { lam0, lam1, lam2, lam3 })
    }
}

/// Construct the exact Lean 4.37 `mkLazyImportedParser` `Parser` object directly in Rust,
/// placing its `Thunk` in `cell_ctx` (e.g. `ESCAPED_CONTEXT` when all captures are already escaped).
/// Returns `(parser, thunk_addr)` so callers can track the thunk in `Objects::escaped_cells`.
#[inline]
pub(super) fn mk_lazy_imported_parser(
    fns: LazyParserFns,
    env: Ref<'_>,
    opts: Ref<'_>,
    aliases: Ref<'_>,
    categories: Ref<'_>,
    decl_name: Ref<'_>,
    first_tokens: Ref<'_>,
    cell_ctx: usize,
) -> (Obj, usize) {
    let thunk_fn = Obj::closure_from_fn(fns.lam0, 6, 5, |idx| match idx {
        0 => env.to_owned(),
        1 => opts.to_owned(),
        2 => aliases.to_owned(),
        3 => categories.to_owned(),
        _ => decl_name.to_owned(),
    });
    let mut thunk = Some(Obj::new_imported_thunk(thunk_fn, cell_ctx));
    let thunk_addr = thunk.as_ref().unwrap().borrow().addr();
    let c1 = Obj::closure_from_fn(fns.lam1, 2, 1, |_| thunk.as_ref().unwrap().clone());
    let c2 = Obj::closure_from_fn(fns.lam2, 2, 1, |_| thunk.as_ref().unwrap().clone());
    let c3 = Obj::closure_from_fn(fns.lam3, 3, 1, |_| thunk.take().unwrap());
    let info = Obj::ctor(0, [c1, c2, first_tokens.to_owned()], 0);
    (Obj::ctor(0, [info, c3], 0), thunk_addr)
}

/// Insert an empty-table `ParserCategory` into a pure category-membership map if `cat_name` is absent.
pub(super) fn insert_empty_category(
    cats: Obj<PhmNode<Name, ParserCategory>>,
    cat_name: Ref<'_, Name>,
    decl_name: Ref<'_, Name>,
    behavior: u8,
) -> (Obj<PhmNode<Name, ParserCategory>>, bool) {
    let h = lean_rt::name::hash(cat_name);
    let exists = phm::phm_find(cats.borrow(), h, |k| {
        Ok::<_, Infallible>(lean_rt::name::eq(cat_name, k))
    })
    .unwrap()
    .is_some();
    if exists {
        return (cats, false);
    }
    let cat = Obj::<ParserCategory>::new(
        decl_name.to_owned(),
        empty_phm(),
        empty_tables(),
        behavior,
    );
    let next = phm::phm_insert(&mut NamePhmKeys, cats, h, 1, cat_name.to_owned(), cat).unwrap();
    (next, true)
}

#[derive(Clone)]
pub(super) struct ParserSpec {
    pub decl_name: Obj<Name>,
    pub first_tokens: Obj<lean::FirstTokens>,
    pub prio: Obj<Nat>,
    pub cat_snapshot_idx: u32,
}

#[derive(Clone)]
pub(super) struct TokenBucket {
    pub key: Obj<Name>,
    pub spec_indices: Vec<u32>,
    pub builtin_tail: Obj<List<Prod<Any, Nat>>>,
}

#[derive(Clone)]
pub(super) struct CategoryParsers {
    pub cat_name: Obj<Name>,
    pub cat_hash: u64,
    pub specs: Vec<ParserSpec>,
    pub leading_buckets: Vec<TokenBucket>,
    pub leading_parsers: Vec<u32>,
    pub builtin_leading_parsers: Obj<List<Prod<Any, Nat>>>,
    pub trailing_buckets: Vec<TokenBucket>,
    pub trailing_parsers: Vec<u32>,
    pub builtin_trailing_parsers: Obj<List<Prod<Any, Nat>>>,
}

/// Pure, environment-independent summary of folding `Lean.Parser.parserExtension` global entries
/// from `mkInitial` through a scoped `entry_key`. Contains zero `Thunk`s and captures no
/// `Environment` or `Options`, so it can be warmed once in the zygote, marked persistent, and
/// materialized for each module with its real `(ImportM.Context.env, opts, aliases)`.
#[derive(Clone)]
pub(super) struct ParserPrefix {
    pub tokens: Obj<DataTrie<Str>>,
    pub kinds: Obj<PhmNode<Name, Any>>,
    /// Categories map with all `cat.kinds` populated through this prefix and only builtin `tables`.
    pub categories_base: Obj<PhmNode<Name, ParserCategory>>,
    /// Pure category-membership snapshots (index 0 = `mkInitial.categories`, one appended per new category).
    pub cat_snapshots: Vec<Obj<PhmNode<Name, ParserCategory>>>,
    /// Undecoded scoped entries accumulated through this prefix (in reverse order).
    pub deferred: Obj<List<Any>>,
    /// Per-category pre-bucketed parser specs for O(n) materialization without tree rotations or PHashMap walks.
    pub parsers: Vec<CategoryParsers>,
    /// Whether every object owned by this prefix was constructed purely from certified inputs.
    pub pure: bool,
}

impl ParserPrefix {
    /// Visit every Lean object owned by this prefix (for marking `.lasting()` and publishing in the zygote).
    pub(super) fn for_each_root(&self, mut f: impl FnMut(Ref<'_>)) {
        f(self.tokens.borrow().erase());
        f(self.kinds.borrow().erase());
        f(self.categories_base.borrow().erase());
        for snap in &self.cat_snapshots {
            f(snap.borrow().erase());
        }
        f(self.deferred.borrow().erase());
        for cat in &self.parsers {
            f(cat.cat_name.borrow().erase());
            f(cat.builtin_leading_parsers.borrow().erase());
            f(cat.builtin_trailing_parsers.borrow().erase());
            for spec in &cat.specs {
                f(spec.decl_name.borrow().erase());
                f(spec.first_tokens.borrow().erase());
                f(spec.prio.borrow().erase());
            }
            for b in &cat.leading_buckets {
                f(b.key.borrow().erase());
                f(b.builtin_tail.borrow().erase());
            }
            for b in &cat.trailing_buckets {
                f(b.key.borrow().erase());
                f(b.builtin_tail.borrow().erase());
            }
        }
    }

    /// Materialize this pure prefix into a fresh exclusive `ParserExtensionState` bound to the
    /// caller's real `(env, opts, aliases)`, returning `(state, latest_cat_view, deferred)`.
    /// Every newly built `ParserCategory`, `PrattParsingTables`, `TreeImpl.inner`, and `List` stays
    /// exclusive (`rc == 1`) so subsequent `pending` entries update them in place before live-root
    /// certification via [`for_each_fresh_table_root`].
    pub(super) fn materialize(
        &self,
        fns: LazyParserFns,
        env: Ref<'_>,
        opts: Ref<'_>,
        aliases: Ref<'_, TreeImpl<Name, Any>>,
        cell_ctx: usize,
        mut on_cell: impl FnMut(usize),
    ) -> R<(Obj<ParserExtensionState>, Obj<PhmNode<Name, ParserCategory>>, Obj<List<Any>>)> {
        let mut categories = self.categories_base.clone();
        let aliases_erased = aliases.erase();
        let mut pairs: Vec<Obj<Prod<Any, Nat>>> = Vec::new();
        let mut tree_entries: Vec<Option<(Obj<Name>, Obj<List<Prod<Any, Nat>>>)>> = Vec::new();
        for cat in &self.parsers {
            pairs.clear();
            pairs.reserve(cat.specs.len());
            for spec in &cat.specs {
                let snap = self.cat_snapshots[spec.cat_snapshot_idx as usize].borrow().erase();
                let (parser, thunk_addr) = mk_lazy_imported_parser(
                    fns,
                    env,
                    opts,
                    aliases_erased,
                    snap,
                    spec.decl_name.borrow().erase(),
                    spec.first_tokens.borrow().erase(),
                    cell_ctx,
                );
                on_cell(thunk_addr);
                pairs.push(Obj::<Prod<Any, Nat>>::pair(parser, spec.prio.clone()));
            }
            let leading_table = materialize_token_table(&cat.leading_buckets, &pairs, &mut tree_entries);
            let trailing_table = materialize_token_table(&cat.trailing_buckets, &pairs, &mut tree_entries);
            let mut leading_parsers = cat.builtin_leading_parsers.clone();
            for &idx in &cat.leading_parsers {
                leading_parsers = Obj::<List<_>>::cons(pairs[idx as usize].clone(), leading_parsers);
            }
            let mut trailing_parsers = cat.builtin_trailing_parsers.clone();
            for &idx in &cat.trailing_parsers {
                trailing_parsers = Obj::<List<_>>::cons(pairs[idx as usize].clone(), trailing_parsers);
            }
            let new_tables = Obj::<PrattParsingTables>::new(
                leading_table,
                leading_parsers,
                trailing_table,
                trailing_parsers,
            );
            categories = phm_update_present(categories, cat.cat_hash, cat.cat_name.borrow(), |old_cat| {
                let mut c = old_cat.into_mut();
                c.set_tables(new_tables);
                Ok(c.into_obj())
            })?;
        }
        let state = Obj::<ParserExtensionState>::new(
            self.tokens.clone(),
            self.kinds.clone(),
            categories,
            aliases.to_owned(),
        );
        let cat_view = self.cat_snapshots.last().expect("at least initial category snapshot").clone();
        Ok((state, cat_view, self.deferred.clone()))
    }
}

/// Visit every newly built (non-persistent, uncertified) `ParserCategory`, `PrattParsingTables`,
/// `TreeImpl.inner` node, and token/fallback `List` head in `categories` so the caller can certify
/// them into `Objects::escaped` after all `pending` entries have updated them in place.
/// Stops descending whenever `on_node` returns `false`.
pub(super) fn for_each_fresh_table_root(
    categories: Ref<'_, PhmNode<Name, ParserCategory>>,
    on_node: &mut dyn FnMut(Ref<'_>) -> bool,
) {
    fn visit_tree(
        t: Ref<'_, TreeImpl<Name, List<Prod<Any, Nat>>>>,
        on_node: &mut dyn FnMut(Ref<'_>) -> bool,
    ) {
        let TreeImplView::Inner(n) = t.view() else { return };
        if t.is_persistent() || !on_node(t.erase()) {
            return;
        }
        let v = n.v();
        if !v.is_scalar() && !v.is_persistent() {
            let _ = on_node(v.erase());
        }
        visit_tree(n.l(), on_node);
        visit_tree(n.r(), on_node);
    }
    fn visit_cat(cat: Ref<'_, ParserCategory>, on_node: &mut dyn FnMut(Ref<'_>) -> bool) {
        if cat.is_persistent() || !on_node(cat.erase()) {
            return;
        }
        let tables = cat.tables();
        if tables.is_persistent() || !on_node(tables.erase()) {
            return;
        }
        visit_tree(tables.leading_table(), on_node);
        visit_tree(tables.trailing_table(), on_node);
        let lp = tables.leading_parsers();
        if !lp.is_scalar() && !lp.is_persistent() {
            let _ = on_node(lp.erase());
        }
        let tp = tables.trailing_parsers();
        if !tp.is_scalar() && !tp.is_persistent() {
            let _ = on_node(tp.erase());
        }
    }
    fn visit_phm(
        node: Ref<'_, PhmNode<Name, ParserCategory>>,
        on_node: &mut dyn FnMut(Ref<'_>) -> bool,
    ) {
        if node.is_persistent() {
            return;
        }
        match node.view() {
            lean::PhmNodeView::Entries(e) => {
                for entry in e.es().iter() {
                    if entry.is_scalar() || entry.is_persistent() {
                        continue;
                    }
                    match entry.view() {
                        lean::PhmEntryView::Null => {}
                        lean::PhmEntryView::Entry(x) => visit_cat(x.val(), on_node),
                        lean::PhmEntryView::Ref(r) => visit_phm(r.node(), on_node),
                    }
                }
            }
            lean::PhmNodeView::Collision(c) => {
                for cat in c.vs().iter() {
                    visit_cat(cat, on_node);
                }
            }
        }
    }
    visit_phm(categories, on_node);
}

fn materialize_token_table(
    buckets: &[TokenBucket],
    pairs: &[Obj<Prod<Any, Nat>>],
    scratch: &mut Vec<Option<(Obj<Name>, Obj<List<Prod<Any, Nat>>>)>>,
) -> Obj<TreeImpl<Name, List<Prod<Any, Nat>>>> {
    if buckets.is_empty() {
        return Obj::<TreeImpl<Name, List<Prod<Any, Nat>>>>::leaf();
    }
    scratch.clear();
    scratch.reserve(buckets.len());
    for b in buckets {
        let mut list = b.builtin_tail.clone();
        for &idx in &b.spec_indices {
            list = Obj::<List<_>>::cons(pairs[idx as usize].clone(), list);
        }
        scratch.push(Some((b.key.clone(), list)));
    }
    build_balanced_tree(scratch.as_mut_slice())
}

fn build_balanced_tree(
    entries: &mut [Option<(Obj<Name>, Obj<List<Prod<Any, Nat>>>)>],
) -> Obj<TreeImpl<Name, List<Prod<Any, Nat>>>> {
    let n = entries.len();
    if n == 0 {
        return Obj::<TreeImpl<Name, List<Prod<Any, Nat>>>>::leaf();
    }
    let mid = n / 2;
    let (left_slice, right_with_mid) = entries.split_at_mut(mid);
    let (mid_slot, right_slice) = right_with_mid.split_first_mut().expect("non-empty right half");
    let (k, v) = mid_slot.take().expect("unconsumed tree entry");
    let l = build_balanced_tree(left_slice);
    let r = build_balanced_tree(right_slice);
    Obj::<TreeImpl<Name, List<Prod<Any, Nat>>>>::inner(Obj::small(n), k, v, l, r)
}

fn collect_tree_inorder(
    tree: Ref<'_, TreeImpl<Name, List<Prod<Any, Nat>>>>,
    out: &mut Vec<(Obj<Name>, Obj<List<Prod<Any, Nat>>>)>,
) {
    match tree.view() {
        TreeImplView::Leaf => {}
        TreeImplView::Inner(n) => {
            collect_tree_inorder(n.l(), out);
            out.push((n.k().to_owned(), n.v().to_owned()));
            collect_tree_inorder(n.r(), out);
        }
    }
}

fn merge_token_buckets(
    builtin_tree: Ref<'_, TreeImpl<Name, List<Prod<Any, Nat>>>>,
    added_map: &FxHashMap<SmallVec<[u8; 24]>, (Obj<Name>, Vec<u32>)>,
) -> Vec<TokenBucket> {
    let mut builtin = Vec::new();
    collect_tree_inorder(builtin_tree, &mut builtin);
    let mut added: Vec<(Obj<Name>, Vec<u32>)> = added_map.values().cloned().collect();
    added.sort_unstable_by(|a, b| a.0.borrow().quick_cmp(b.0.borrow()));
    let empty_list = Obj::<List<Prod<Any, Nat>>>::list_of(std::iter::empty());
    let mut out = Vec::with_capacity(builtin.len() + added.len());
    let (mut bi, mut ai) = (0usize, 0usize);
    while bi < builtin.len() && ai < added.len() {
        match builtin[bi].0.borrow().quick_cmp(added[ai].0.borrow()) {
            std::cmp::Ordering::Less => {
                let (key, builtin_tail) = builtin[bi].clone();
                out.push(TokenBucket { key, spec_indices: Vec::new(), builtin_tail });
                bi += 1;
            }
            std::cmp::Ordering::Greater => {
                let (key, spec_indices) = added[ai].clone();
                out.push(TokenBucket { key, spec_indices, builtin_tail: empty_list.clone() });
                ai += 1;
            }
            std::cmp::Ordering::Equal => {
                let (key, builtin_tail) = builtin[bi].clone();
                let spec_indices = added[ai].1.clone();
                out.push(TokenBucket { key, spec_indices, builtin_tail });
                bi += 1;
                ai += 1;
            }
        }
    }
    while bi < builtin.len() {
        let (key, builtin_tail) = builtin[bi].clone();
        out.push(TokenBucket { key, spec_indices: Vec::new(), builtin_tail });
        bi += 1;
    }
    while ai < added.len() {
        let (key, spec_indices) = added[ai].clone();
        out.push(TokenBucket { key, spec_indices, builtin_tail: empty_list.clone() });
        ai += 1;
    }
    out
}

#[derive(Clone)]
struct CatParserBuilder {
    cat_name: Obj<Name>,
    cat_hash: u64,
    specs: Vec<ParserSpec>,
    leading_map: FxHashMap<SmallVec<[u8; 24]>, (Obj<Name>, Vec<u32>)>,
    leading_parsers: Vec<u32>,
    trailing_map: FxHashMap<SmallVec<[u8; 24]>, (Obj<Name>, Vec<u32>)>,
    trailing_parsers: Vec<u32>,
}

/// Incremental pure builder for [`ParserPrefix`] (used in zygote warming and cross-module checkpoints).
pub(super) struct ParserPrefixBuilder {
    tokens: Obj<DataTrie<Str>>,
    seen_tokens: SeenTokens,
    kinds: Obj<PhmNode<Name, Any>>,
    categories_base: Obj<PhmNode<Name, ParserCategory>>,
    cat_snapshots: Vec<Obj<PhmNode<Name, ParserCategory>>>,
    deferred: Obj<List<Any>>,
    cats: Vec<CatParserBuilder>,
}

impl ParserPrefixBuilder {
    pub(super) fn from_initial(initial: Ref<'_, ParserExtensionState>) -> Self {
        let cats = initial.categories().to_owned();
        Self {
            tokens: initial.tokens().to_owned(),
            seen_tokens: SeenTokens::default(),
            kinds: initial.kinds().to_owned(),
            categories_base: cats.clone(),
            cat_snapshots: vec![cats],
            deferred: Obj::<List<Any>>::list_of(std::iter::empty()),
            cats: Vec::new(),
        }
    }

    pub(super) fn from_prefix(prefix: &ParserPrefix) -> Self {
        let mut cats = Vec::with_capacity(prefix.parsers.len());
        for c in &prefix.parsers {
            let mut leading_map = FxHashMap::default();
            for b in &c.leading_buckets {
                if !b.spec_indices.is_empty() {
                    let lean::NameView::Str(s) = b.key.borrow().view() else { unreachable!("token key is Name.str") };
                    leading_map.insert(SmallVec::from_slice(s.str().bytes()), (b.key.clone(), b.spec_indices.clone()));
                }
            }
            let mut trailing_map = FxHashMap::default();
            for b in &c.trailing_buckets {
                if !b.spec_indices.is_empty() {
                    let lean::NameView::Str(s) = b.key.borrow().view() else { unreachable!("token key is Name.str") };
                    trailing_map.insert(SmallVec::from_slice(s.str().bytes()), (b.key.clone(), b.spec_indices.clone()));
                }
            }
            cats.push(CatParserBuilder {
                cat_name: c.cat_name.clone(),
                cat_hash: c.cat_hash,
                specs: c.specs.clone(),
                leading_map,
                leading_parsers: c.leading_parsers.clone(),
                trailing_map,
                trailing_parsers: c.trailing_parsers.clone(),
            });
        }
        Self {
            tokens: prefix.tokens.clone(),
            seen_tokens: SeenTokens::default(),
            kinds: prefix.kinds.clone(),
            categories_base: prefix.categories_base.clone(),
            cat_snapshots: prefix.cat_snapshots.clone(),
            deferred: prefix.deferred.clone(),
            cats,
        }
    }

    /// Fold one module's `ScopedEntry ParserOLeanEntry` array into this pure builder.
    /// Returns `Ok(false)` if any entry triggers an error path (empty token, unknown category,
    /// malformed trie) so the caller can abort pure prefix construction and use exact Lean IR.
    pub(super) fn push_entries(&mut self, entries: Ref<'_>) -> R<bool> {
        for k in 0..entries.array_size() {
            let entry = entries.array_get(k);
            if entry.obj_tag() != 0 {
                self.deferred = Obj::<List<Any>>::cons(entry.to_owned(), self.deferred.clone());
                continue;
            }
            let alpha = entry.field(0).downcast::<ParserOLeanEntry>().map_err(Trap)?;
            match alpha.view() {
                ParserOLeanEntryView::Token(t) => {
                    let tk = t.val();
                    let bytes = tk.bytes();
                    if bytes.is_empty() {
                        return Ok(false);
                    }
                    if !self.seen_tokens.contains(bytes) {
                        match trie_contains(self.tokens.borrow(), bytes) {
                            Some(true) => {
                                self.seen_tokens.insert(SmallVec::from_slice(bytes));
                            }
                            Some(false) => {
                                let tokens = std::mem::replace(
                                    &mut self.tokens,
                                    Obj::<DataTrie<Str>>::leaf(Obj::none()),
                                );
                                self.tokens = trie_insert_token(tokens, bytes, tk.to_owned());
                                self.seen_tokens.insert(SmallVec::from_slice(bytes));
                            }
                            None => return Ok(false),
                        }
                    }
                }
                ParserOLeanEntryView::Kind(k) => {
                    let kind = k.val();
                    let h = lean_rt::name::hash(kind);
                    let kinds = std::mem::replace(&mut self.kinds, empty_phm());
                    self.kinds = phm::phm_insert(&mut NamePhmKeys, kinds, h, 1, kind.to_owned(), Obj::scalar(0)).unwrap();
                }
                ParserOLeanEntryView::Category(c) => {
                    let cat_name = c.cat_name();
                    let h = lean_rt::name::hash(cat_name);
                    let exists = phm::phm_find(self.categories_base.borrow(), h, |k| {
                        Ok::<_, Infallible>(lean_rt::name::eq(cat_name, k))
                    })
                    .unwrap()
                    .is_some();
                    if !exists {
                        let cat = Obj::<ParserCategory>::new(
                            c.decl_name().to_owned(),
                            empty_phm(),
                            empty_tables(),
                            c.behavior(),
                        );
                        let cats_base = std::mem::replace(&mut self.categories_base, empty_phm());
                        self.categories_base = phm::phm_insert(
                            &mut NamePhmKeys,
                            cats_base,
                            h,
                            1,
                            cat_name.to_owned(),
                            cat,
                        )
                        .unwrap();
                        if self.cats.is_empty() {
                            self.cat_snapshots.push(self.categories_base.clone());
                        } else {
                            let last_snap = self.cat_snapshots.last().expect("initial snapshot").clone();
                            let (next_snap, _) = insert_empty_category(last_snap, cat_name, c.decl_name(), c.behavior());
                            self.cat_snapshots.push(next_snap);
                        }
                    }
                }
                ParserOLeanEntryView::Parser(p) => {
                    let cat_name = p.cat_name();
                    let h = lean_rt::name::hash(cat_name);
                    let exists = phm::phm_find(self.categories_base.borrow(), h, |k| {
                        Ok::<_, Infallible>(lean_rt::name::eq(cat_name, k))
                    })
                    .unwrap()
                    .is_some();
                    if !exists {
                        return Ok(false);
                    }
                    let decl_name = p.decl_name();
                    let decl_hash = lean_rt::name::hash(decl_name);
                    let cats_base = std::mem::replace(&mut self.categories_base, empty_phm());
                    self.categories_base = phm_update_present(cats_base, h, cat_name, |cat| {
                        let mut cat = cat.into_mut();
                        cat.update_kinds(|kinds| {
                            phm::phm_insert(
                                &mut NamePhmKeys,
                                kinds,
                                decl_hash,
                                1,
                                decl_name.to_owned(),
                                Obj::scalar(0),
                            )
                            .unwrap()
                        });
                        Ok(cat.into_obj())
                    })?;
                    let cat_idx = match self.cats.iter().position(|c| c.cat_hash == h && lean_rt::name::eq(c.cat_name.borrow(), cat_name)) {
                        Some(idx) => idx,
                        None => {
                            let idx = self.cats.len();
                            self.cats.push(CatParserBuilder {
                                cat_name: cat_name.to_owned(),
                                cat_hash: h,
                                specs: Vec::new(),
                                leading_map: FxHashMap::default(),
                                leading_parsers: Vec::new(),
                                trailing_map: FxHashMap::default(),
                                trailing_parsers: Vec::new(),
                            });
                            idx
                        }
                    };
                    let cb = &mut self.cats[cat_idx];
                    let spec_idx = u32::try_from(cb.specs.len()).expect("parser spec count");
                    let first_tokens = p.first_tokens();
                    cb.specs.push(ParserSpec {
                        decl_name: decl_name.to_owned(),
                        first_tokens: first_tokens.to_owned(),
                        prio: p.prio().to_owned(),
                        cat_snapshot_idx: (self.cat_snapshots.len() - 1) as u32,
                    });
                    let leading = p.leading();
                    let token_list = match first_tokens.view() {
                        FirstTokensView::Tokens(tks) => Some(tks.field0()),
                        FirstTokensView::OptTokens(tks) => Some(tks.field0()),
                        FirstTokensView::Epsilon | FirstTokensView::Unknown => None,
                    };
                    match token_list {
                        Some(tks) => {
                            let mut uniq: SmallVec<[Ref<'_, Str>; 4]> = SmallVec::new();
                            for tk in tks.iter() {
                                let b = tk.bytes();
                                if !uniq.iter().any(|u| u.bytes() == b) {
                                    uniq.push(tk);
                                }
                            }
                            let map = if leading { &mut cb.leading_map } else { &mut cb.trailing_map };
                            for tk in uniq {
                                let bytes = tk.bytes();
                                if let Some((_, list)) = map.get_mut(bytes) {
                                    list.push(spec_idx);
                                } else {
                                    let key = Obj::<Name>::str(Obj::<Name>::anonymous_impl(), tk.to_owned());
                                    map.insert(SmallVec::from_slice(bytes), (key, vec![spec_idx]));
                                }
                            }
                        }
                        None => {
                            if leading {
                                cb.leading_parsers.push(spec_idx);
                            } else {
                                cb.trailing_parsers.push(spec_idx);
                            }
                        }
                    }
                }
            }
        }
        Ok(true)
    }

    pub(super) fn snapshot(&self, pure: bool) -> ParserPrefix {
        let mut parsers = Vec::with_capacity(self.cats.len());
        for cb in &self.cats {
            let (_, builtin_cat) = phm::phm_find(
                self.categories_base.borrow(),
                cb.cat_hash,
                |k| Ok::<_, Infallible>(lean_rt::name::eq(cb.cat_name.borrow(), k)),
            )
            .unwrap()
            .expect("builder category present in categories_base");
            let tables = builtin_cat.tables();
            let leading_buckets = merge_token_buckets(tables.leading_table(), &cb.leading_map);
            let trailing_buckets = merge_token_buckets(tables.trailing_table(), &cb.trailing_map);
            parsers.push(CategoryParsers {
                cat_name: cb.cat_name.clone(),
                cat_hash: cb.cat_hash,
                specs: cb.specs.clone(),
                leading_buckets,
                leading_parsers: cb.leading_parsers.clone(),
                builtin_leading_parsers: tables.leading_parsers().to_owned(),
                trailing_buckets,
                trailing_parsers: cb.trailing_parsers.clone(),
                builtin_trailing_parsers: tables.trailing_parsers().to_owned(),
            });
        }
        ParserPrefix {
            tokens: self.tokens.clone(),
            kinds: self.kinds.clone(),
            categories_base: self.categories_base.clone(),
            cat_snapshots: self.cat_snapshots.clone(),
            deferred: self.deferred.clone(),
            parsers,
            pure,
        }
    }
}

/// Direct `scoped_state` entry point for `Lean.Parser.parserExtension` on an untyped `Obj` accumulator and borrowed
/// `Entry` (or `OLeanEntry` with tag < 3, which shares identical layout).
pub(super) fn add_parser_entry_direct<C: Core>(
    rt: &mut Rt<H<C>>,
    add: &Obj,
    state: Obj,
    entry: Ref<'_>,
    seen_tokens: &mut SeenTokens,
) -> R<Obj> {
    let typed_state = state.downcast::<ParserExtensionState>().map_err(Trap)?;
    let typed_entry = entry.downcast::<ParserExtensionEntry>().map_err(Trap)?;
    match add_entry_core(typed_state, typed_entry, Some(seen_tokens))? {
        Ok(next) => Ok(next.erase()),
        Err(state) => rt.apply_obj(add.clone(), [state.erase(), entry.to_owned()]),
    }
}

lean_rt::prim! {
    /// `Lean.Parser.ParserExtension.addEntryImpl`.
    fn parser_add_entry[C: Core](rt: H<C>) for lean_rt::overrides::ParserExtensionAddEntryImpl => (state, entry) -> Obj<ParserExtensionState> {
        match add_entry_core(state, entry.borrow(), None)? {
            Ok(next) => Ok(next),
            Err(state) => rt.fallback_fn((state, entry)),
        }
    }
}

lean_rt::prim! {
    /// `Lean.Parser.SyntaxNodeKindSet.insert`.
    fn syntax_node_kind_set_insert[C: Core](_rt: H<C>) for lean_rt::overrides::SyntaxNodeKindSetInsert => (set, kind) -> Obj<PhmNode<Name, Any>> {
        let h = lean_rt::name::hash(kind.borrow());
        Ok(phm::phm_insert(&mut NamePhmKeys, set, h, 1, kind, Obj::scalar(0)).unwrap())
    }
}

lean_rt::prim! {
    /// `Lean.Parser.TokenMap.insert`.
    fn token_map_insert[C: Core](_rt: H<C>) for lean_rt::overrides::TokenMapInsert => (_a, map, key, val) -> Obj<TreeImpl<Name, Any>> {
        name_tree_prepend_any(map, key, val)
    }
}

lean_rt::prim! {
    /// `Lean.Parser.TokenMap.insert._redArg`.
    fn token_map_insert_red_arg[C: Core](_rt: H<C>) for lean_rt::overrides::TokenMapInsertRedArg => (map, key, val) -> Obj<TreeImpl<Name, Any>> {
        name_tree_prepend_any(map, key, val)
    }
}

pub fn register<C: Core>(rt: &mut Rt<H<C>>) {
    rt.over_sig(parser_add_entry::<C>());
    rt.over_sig(syntax_node_kind_set_insert::<C>());
    rt.over_sig(token_map_insert::<C>());
    rt.over_sig(token_map_insert_red_arg::<C>());
}


#[cfg(test)]
mod tests {
    use super::*;
    use crate::elab::lean_meta::terms::queries::{name_set_insert_obj, name_tree_insert};
    use lean_rt::views::{PhmEntryView, PhmNodeView, TreeImplView};

    fn same_tree<V>(a: Ref<'_, TreeImpl<Name, V>>, b: Ref<'_, TreeImpl<Name, V>>, eq_v: &impl Fn(Ref<'_, V>, Ref<'_, V>) -> bool) -> bool {
        match (a.view(), b.view()) {
            (TreeImplView::Leaf, TreeImplView::Leaf) => true,
            (TreeImplView::Inner(x), TreeImplView::Inner(y)) => {
                x.size().to_machine::<usize>() == y.size().to_machine::<usize>()
                    && lean_rt::name::eq(x.k(), y.k())
                    && eq_v(x.v(), y.v())
                    && same_tree(x.l(), y.l(), eq_v)
                    && same_tree(x.r(), y.r(), eq_v)
            }
            _ => false,
        }
    }

    fn same_trie(a: Ref<'_, DataTrie<Str>>, b: Ref<'_, DataTrie<Str>>) -> bool {
        let eq_opt = |x: Ref<'_, Opt<Str>>, y: Ref<'_, Opt<Str>>| match (x.get(), y.get()) {
            (None, None) => true,
            (Some(u), Some(v)) => u.bytes() == v.bytes(),
            _ => false,
        };
        match (a.view(), b.view()) {
            (DataTrieView::Leaf(x), DataTrieView::Leaf(y)) => eq_opt(x.field0(), y.field0()),
            (DataTrieView::Node1(x), DataTrieView::Node1(y)) => {
                eq_opt(x.field0(), y.field0()) && x.field1() == y.field1() && same_trie(x.field2(), y.field2())
            }
            (DataTrieView::Node(x), DataTrieView::Node(y)) => {
                eq_opt(x.field0(), y.field0())
                    && x.field1().as_slice() == y.field1().as_slice()
                    && x.field2().len() == y.field2().len()
                    && x.field2().iter().zip(y.field2().iter()).all(|(c1, c2)| same_trie(c1, c2))
            }
            _ => false,
        }
    }

    fn same_phm<V>(a: Ref<'_, PhmNode<Name, V>>, b: Ref<'_, PhmNode<Name, V>>, eq_v: &impl Fn(Ref<'_, V>, Ref<'_, V>) -> bool) -> bool {
        match (a.view(), b.view()) {
            (PhmNodeView::Collision(x), PhmNodeView::Collision(y)) => {
                x.ks().len() == y.ks().len()
                    && x.ks().iter().zip(y.ks().iter()).all(|(k1, k2)| lean_rt::name::eq(k1, k2))
                    && x.vs().iter().zip(y.vs().iter()).all(|(v1, v2)| eq_v(v1, v2))
            }
            (PhmNodeView::Entries(x), PhmNodeView::Entries(y)) => {
                x.es().len() == y.es().len()
                    && x.es().iter().zip(y.es().iter()).all(|(e1, e2)| match (e1.view(), e2.view()) {
                        (PhmEntryView::Null, PhmEntryView::Null) => true,
                        (PhmEntryView::Entry(a), PhmEntryView::Entry(b)) => {
                            lean_rt::name::eq(a.key(), b.key()) && eq_v(a.val(), b.val())
                        }
                        (PhmEntryView::Ref(a), PhmEntryView::Ref(b)) => same_phm(a.node(), b.node(), eq_v),
                        _ => false,
                    })
            }
            _ => false,
        }
    }

    #[test]
    fn name_tree_insert_balances_and_updates_in_place_and_shared() {
        let mut keys: Vec<Obj<Name>> = Vec::new();
        for i in 0..80usize {
            let n = if i % 3 == 0 {
                Obj::<Name>::of_str(&format!("a.b.k{i:02}"))
            } else if i % 3 == 1 {
                Obj::<Name>::num(Obj::<Name>::of_str("num"), Obj::small(i))
            } else {
                Obj::<Name>::of_str(&format!("z{i}"))
            };
            keys.push(n);
        }
        // Build via both exclusive and shared (cloned) paths in forward, reverse, and shuffled orders.
        let mut order: Vec<usize> = (0..keys.len()).collect();
        let mut x = 0x1234_5678u64;
        for i in (1..order.len()).rev() {
            x = x.wrapping_mul(6364136223846793005).wrapping_add(1);
            let j = (x as usize) % (i + 1);
            order.swap(i, j);
        }
        for seq in [
            (0..keys.len()).collect::<Vec<_>>(),
            (0..keys.len()).rev().collect::<Vec<_>>(),
            order,
        ] {
            let mut excl = Obj::<TreeImpl<Name, Nat>>::leaf();
            let mut shared = Obj::<TreeImpl<Name, Nat>>::leaf();
            let mut set = Obj::<TreeImpl<Name, Any>>::leaf();
            for (step, &i) in seq.iter().enumerate() {
                let k = keys[i].clone();
                let v = Obj::small(step);
                excl = name_tree_insert(excl, k.clone(), v.clone()).unwrap();
                let keep = shared.clone();
                shared = name_tree_insert(shared, k.clone(), v).unwrap();
                drop(keep);
                assert!(same_tree(excl.borrow(), shared.borrow(), &|a, b| a.to_machine::<usize>() == b.to_machine::<usize>()));
                set = name_set_insert_obj(set, k.clone()).unwrap();
                // Duplicate set insert must return exact same pointer without copying.
                let before = set.borrow().addr();
                let keep_set = set.clone();
                set = name_set_insert_obj(set, k).unwrap();
                assert_eq!(set.borrow().addr(), before);
                drop(keep_set);
            }
            // Overwrite all keys with new values; size must remain keys.len().
            for (step, &i) in seq.iter().enumerate() {
                excl = name_tree_insert(excl, keys[i].clone(), Obj::small(step + 1000)).unwrap();
                shared = name_tree_insert(shared, keys[i].clone(), Obj::small(step + 1000)).unwrap();
            }
            assert!(same_tree(excl.borrow(), shared.borrow(), &|a, b| a.to_machine::<usize>() == b.to_machine::<usize>()));
            let TreeImplView::Inner(root) = excl.borrow().view() else { panic!("expected non-empty tree") };
            assert_eq!(root.size().to_machine::<usize>(), Some(keys.len()));
        }
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn parser_ext_and_name_map_insert_match_lean_ir() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            super::super::set_imports(&["Lean".into()]);
            let mut layer = super::super::Meta::<Native>::load().expect("meta image");
            let rt = &mut layer.rt;

            // 1. Compare NameMap.insert, NameSet.insert, TokenMap.insert against Lean IR.
            let map_ir = rt.ir_fn::<lean_rt::overrides::DTreeMapImplInsertAtredArg>().unwrap();
            let set_ir = rt.ir_fn::<lean_rt::overrides::NameSetInsert>().unwrap();
            let tok_ir = rt.ir_fn::<lean_rt::overrides::TokenMapInsertRedArg>().unwrap();
            let map_id = super::super::fun(rt, "Std.DTreeMap.Internal.Impl.insert._at_.Lean.NameMap.insert.spec_0._redArg");
            let map_fn = rt.typed_fn::<(Obj<Name>, Obj<Any>, Obj<TreeImpl<Name, Any>>), Obj<TreeImpl<Name, Any>>>(map_id);
            let set_id = super::super::fun(rt, "Lean.NameSet.insert");
            let set_fn = rt.typed_fn::<(Obj<TreeImpl<Name, Any>>, Obj<Name>), Obj<TreeImpl<Name, Any>>>(set_id);
            let tok_id = super::super::fun(rt, "Lean.Parser.TokenMap.insert._redArg");
            let tok_fn = rt.typed_fn::<(Obj<TreeImpl<Name, Any>>, Obj<Name>, Obj<Any>), Obj<TreeImpl<Name, Any>>>(tok_id);

            let mut names: Vec<Obj<Name>> = ["", "a", "b", "c", "term", "tactic", "a.b", "a.c", "x.0", "x.1"]
                .into_iter()
                .map(|s| if s.is_empty() { Obj::<Name>::anonymous_impl() } else { Obj::<Name>::of_str(s) })
                .collect();
            for i in 0..40usize {
                names.push(Obj::<Name>::num(Obj::<Name>::of_str("p"), Obj::small(i)));
            }
            for rev in [false, true] {
                let (mut m_ir, mut m_rs) = (Obj::<TreeImpl<Name, Any>>::leaf(), Obj::<TreeImpl<Name, Any>>::leaf());
                let (mut s_ir, mut s_rs) = (Obj::<TreeImpl<Name, Any>>::leaf(), Obj::<TreeImpl<Name, Any>>::leaf());
                let (mut t_ir, mut t_rs) = (Obj::<TreeImpl<Name, Any>>::leaf(), Obj::<TreeImpl<Name, Any>>::leaf());
                for j in 0..names.len() {
                    let i = if rev { names.len() - 1 - j } else { j };
                    let k = names[i].clone();
                    let v = Obj::small(j).erase();
                    m_ir = rt.call_ir_sig(map_ir, (k.clone(), v.clone(), m_ir)).unwrap();
                    m_rs = rt.call_fn(map_fn, (k.clone(), v.clone(), m_rs)).unwrap();
                    assert!(same_tree(m_ir.borrow(), m_rs.borrow(), &|a, b| a.same(b)));
                    s_ir = rt.call_ir_sig(set_ir, (s_ir, k.clone())).unwrap();
                    s_rs = rt.call_fn(set_fn, (s_rs, k.clone())).unwrap();
                    assert!(same_tree(s_ir.borrow(), s_rs.borrow(), &|a, b| a.same(b)));
                    t_ir = rt.call_ir_sig(tok_ir, (t_ir, k.clone(), v.clone())).unwrap();
                    t_rs = rt.call_fn(tok_fn, (t_rs, k.clone(), v)).unwrap();
                }
                // Duplicate inserts & updates
                for (j, k) in names.iter().enumerate() {
                    let v = Obj::small(j + 500).erase();
                    m_ir = rt.call_ir_sig(map_ir, (k.clone(), v.clone(), m_ir)).unwrap();
                    m_rs = rt.call_fn(map_fn, (k.clone(), v.clone(), m_rs)).unwrap();
                    assert!(same_tree(m_ir.borrow(), m_rs.borrow(), &|a, b| a.same(b)));
                    s_ir = rt.call_ir_sig(set_ir, (s_ir, k.clone())).unwrap();
                    s_rs = rt.call_fn(set_fn, (s_rs, k.clone())).unwrap();
                    assert!(same_tree(s_ir.borrow(), s_rs.borrow(), &|a, b| a.same(b)));
                    t_ir = rt.call_ir_sig(tok_ir, (t_ir, k.clone(), v.clone())).unwrap();
                    t_rs = rt.call_fn(tok_fn, (t_rs, k.clone(), v)).unwrap();
                }
                assert!(same_tree(t_ir.borrow(), t_rs.borrow(), &|a, b| {
                    let la = a.downcast::<List<Nat>>().unwrap();
                    let lb = b.downcast::<List<Nat>>().unwrap();
                    la.iter().map(|x| x.to_machine::<usize>()).eq(lb.iter().map(|x| x.to_machine::<usize>()))
                }));
            }

            // 2. Compare ParserExtension.addEntryImpl against Lean IR on all 4 Entry kinds.
            let add_ir = rt.ir_fn::<lean_rt::overrides::ParserExtensionAddEntryImpl>().unwrap();
            let add_id = super::super::fun(rt, "Lean.Parser.ParserExtension.addEntryImpl");
            let add_fn = rt.typed_fn::<(Obj<ParserExtensionState>, Obj<ParserExtensionEntry>), Obj<ParserExtensionState>>(add_id);
            let empty_state = || Obj::<ParserExtensionState>::new(
                Obj::<DataTrie<Str>>::leaf(Obj::none()),
                empty_phm(),
                empty_phm(),
                Obj::<lean::TreeImpl<Name, Any>>::leaf(),
            );
            let mk_parser = |ft: Obj<lean::FirstTokens>| -> Obj {
                let info = Obj::ctor(0, [Obj::scalar(0), Obj::scalar(0), ft.erase()], 0);
                Obj::ctor(0, [info, Obj::scalar(0)], 0)
            };
            let entries: Vec<Obj<ParserExtensionEntry>> = vec![
                Obj::<ParserExtensionEntry>::token(Obj::<Str>::string_of("(")),
                Obj::<ParserExtensionEntry>::token(Obj::<Str>::string_of(":=")),
                Obj::<ParserExtensionEntry>::token(Obj::<Str>::string_of("(")), // duplicate
                Obj::<ParserExtensionEntry>::token(Obj::<Str>::string_of(":")),
                Obj::<ParserExtensionEntry>::token(Obj::<Str>::string_of("::")),
                Obj::<ParserExtensionEntry>::kind(Obj::<Name>::of_str("Lean.Parser.Term.app")),
                Obj::<ParserExtensionEntry>::kind(Obj::<Name>::of_str("Lean.Parser.Term.app")),
                Obj::<ParserExtensionEntry>::category(Obj::<Name>::of_str("term"), Obj::<Name>::of_str("Lean.Parser.Category.term"), 0),
                Obj::<ParserExtensionEntry>::category(Obj::<Name>::of_str("term"), Obj::<Name>::of_str("ignored"), 1), // duplicate
                Obj::<ParserExtensionEntry>::category(Obj::<Name>::of_str("tactic"), Obj::<Name>::of_str("Lean.Parser.Category.tactic"), 2),
                Obj::<ParserExtensionEntry>::parser(
                    Obj::<Name>::of_str("term"),
                    Obj::<Name>::of_str("myLeading"),
                    true,
                    mk_parser(Obj::<lean::FirstTokens>::tokens(Obj::list_of([
                        Obj::<Str>::string_of("("),
                        Obj::<Str>::string_of("["),
                        Obj::<Str>::string_of("("), // duplicate in firstTokens
                    ].into_iter()))),
                    Obj::small(1024),
                ),
                Obj::<ParserExtensionEntry>::parser(
                    Obj::<Name>::of_str("term"),
                    Obj::<Name>::of_str("myLeading2"),
                    true,
                    mk_parser(Obj::<lean::FirstTokens>::opt_tokens(Obj::list_of([
                        Obj::<Str>::string_of("("),
                    ].into_iter()))),
                    Obj::small(500),
                ),
                Obj::<ParserExtensionEntry>::parser(
                    Obj::<Name>::of_str("term"),
                    Obj::<Name>::of_str("myUnknownLeading"),
                    true,
                    mk_parser(Obj::<lean::FirstTokens>::unknown()),
                    Obj::small(10),
                ),
                Obj::<ParserExtensionEntry>::parser(
                    Obj::<Name>::of_str("term"),
                    Obj::<Name>::of_str("myTrailing"),
                    false,
                    mk_parser(Obj::<lean::FirstTokens>::tokens(Obj::list_of([
                        Obj::<Str>::string_of("+"),
                    ].into_iter()))),
                    Obj::small(65),
                ),
                Obj::<ParserExtensionEntry>::parser(
                    Obj::<Name>::of_str("tactic"),
                    Obj::<Name>::of_str("myTrailingEps"),
                    false,
                    mk_parser(Obj::<lean::FirstTokens>::epsilon()),
                    Obj::small(1),
                ),
            ];
            let (mut st_ir, mut st_rs, mut st_direct) = (empty_state(), empty_state(), empty_state());
            let mut seen = SeenTokens::default();
            for e in &entries {
                st_ir = rt.call_ir_sig(add_ir, (st_ir, e.clone())).unwrap();
                st_rs = rt.call_fn(add_fn, (st_rs, e.clone())).unwrap();
                st_direct = add_entry_core(st_direct, e.borrow(), Some(&mut seen)).unwrap().ok().unwrap();
            }
            for st in [&st_rs, &st_direct] {
                assert!(same_trie(st_ir.borrow().tokens(), st.borrow().tokens()));
                assert!(same_phm(st_ir.borrow().kinds(), st.borrow().kinds(), &|a, b| a.same(b)));
                assert!(same_phm(st_ir.borrow().categories(), st.borrow().categories(), &|ca, cb| {
                    let eq_pair = |x: Ref<'_, Prod<Any, Nat>>, y: Ref<'_, Prod<Any, Nat>>| x.snd().to_machine::<usize>() == y.snd().to_machine::<usize>();
                    let eq_list = |x: Ref<'_, List<Prod<Any, Nat>>>, y: Ref<'_, List<Prod<Any, Nat>>>| {
                        x.iter().count() == y.iter().count() && x.iter().zip(y.iter()).all(|(u, v)| eq_pair(u, v))
                    };
                    lean_rt::name::eq(ca.decl_name(), cb.decl_name())
                        && ca.behavior() == cb.behavior()
                        && same_phm(ca.kinds(), cb.kinds(), &|a, b| a.same(b))
                        && same_tree(ca.tables().leading_table(), cb.tables().leading_table(), &eq_list)
                        && eq_list(ca.tables().leading_parsers(), cb.tables().leading_parsers())
                        && same_tree(ca.tables().trailing_table(), cb.tables().trailing_table(), &eq_list)
                        && eq_list(ca.tables().trailing_parsers(), cb.tables().trailing_parsers())
                }));
            }
        }).unwrap().join().unwrap();
    }
}
