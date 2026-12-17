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
use lean_rt::typed::Erased;
use lean_rt::view::{List, Nat, Opt, Prod, Str};
use lean_rt::views::{
    self as lean, DataTrie, DataTrieMut, DataTrieView, FirstTokensView, Name,
    ParserCategory, ParserExtensionEntry, ParserExtensionEntryView, ParserExtensionState, PhmEntry,
    PhmEntryMut, PhmNode, PhmNodeMut, PrattParsingTables, TreeImpl,
};
use rustc_hash::FxHashSet;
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
            let cat_name = p_entry.cat_name();
            let h = lean_rt::name::hash(cat_name);
            let exists = phm::phm_find(state.borrow().categories(), h, |k| {
                Ok::<_, Infallible>(lean_rt::name::eq(cat_name, k))
            })
            .unwrap()
            .is_some();
            if !exists {
                return Ok(Err(state));
            }
            let decl_name = p_entry.decl_name();
            let decl_hash = lean_rt::name::hash(decl_name);
            let leading = p_entry.leading();
            let parser = p_entry.p();
            let prio = p_entry.prio();
            let first_tokens = parser.field(0).field(2).downcast::<lean::FirstTokens>().map_err(Trap)?;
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
                    let pair = Obj::<Prod<Any, Nat>>::pair(parser.to_owned(), prio.to_owned());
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
