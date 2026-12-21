//! Fast Rust implementation of `Lean.Parser.ParserExtension.addEntryImpl`, `SyntaxNodeKindSet.insert`,
//! and `TokenMap.insert`, matching Lean 4.35 bit-for-bit with in-place FBIP updates when exclusive.
#![forbid(unsafe_code)]
use super::{Lend, MetaHost};
use super::env::State;
use super::phm::{self, Keys};
use super::terms::queries::{name_tree_prepend, name_tree_prepend_any};
use crate::core::Core;
use crate::env::Kind;
use crate::expr::{E, Expr};
use crate::name::{Name as NativeName, Names as NativeNames};
use lean_rt::containers::ByteArray;
use lean_rt::interp::{R, Rt, Trap};
use lean_rt::name::{NameKey, NameMap, NameRef, NameSet};
use lean_rt::obj::{Any, Obj, Ref};
use lean_rt::view::{List, Nat, Prod, Str};
use lean_rt::views::{
    self as lean, DataTrie, DataTrieMut, DataTrieView, FirstTokens, FirstTokensView, Name,
    ParserCategory, ParserExtensionEntry, ParserExtensionEntryView, ParserExtensionState, PhmEntry,
    PhmEntryMut, PhmNode, PhmNodeMut, PrattParsingTables, TreeImpl, TreeImplView,
};
use rustc_hash::{FxHashMap, FxHashSet};
use smallvec::SmallVec;
use std::convert::Infallible;

type H<C> = MetaHost<C>;

/// Compact duplicate-skipping sets for `Entry.token` and `Entry.kind` during a `parserExtension` import fold.
/// Persistent image addresses are only inserted after the corresponding payload has passed shape validation.
#[derive(Default)]
pub(super) struct SeenParserEntries {
    tokens: FxHashSet<SmallVec<[u8; 24]>>,
    token_addrs: FxHashSet<usize>,
    kinds: NameSet,
    kind_addrs: FxHashSet<usize>,
}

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
    seen: Option<&mut SeenParserEntries>,
) -> R<Result<Obj<ParserExtensionState>, Obj<ParserExtensionState>>> {
    match entry.view() {
        ParserExtensionEntryView::Token(t) => {
            let tk = t.val();
            let bytes = tk.bytes();
            if bytes.is_empty() {
                return Ok(Err(state));
            }
            if let Some(seen) = seen {
                let persistent = tk.is_persistent();
                if persistent && seen.token_addrs.contains(&tk.addr()) {
                    return Ok(Ok(state));
                }
                if seen.tokens.contains(bytes) {
                    if persistent {
                        seen.token_addrs.insert(tk.addr());
                    }
                    return Ok(Ok(state));
                }
                match trie_contains(state.borrow().tokens(), bytes) {
                    Some(true) => {
                        seen.tokens.insert(SmallVec::from_slice(bytes));
                        if persistent {
                            seen.token_addrs.insert(tk.addr());
                        }
                        return Ok(Ok(state));
                    }
                    Some(false) => {
                        let mut s = state.into_mut();
                        s.update_tokens(|tokens| trie_insert_token(tokens, bytes, tk.to_owned()));
                        seen.tokens.insert(SmallVec::from_slice(bytes));
                        if persistent {
                            seen.token_addrs.insert(tk.addr());
                        }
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
            if let Some(seen) = seen {
                let persistent = kind.is_persistent();
                if persistent && seen.kind_addrs.contains(&kind.addr()) {
                    return Ok(Ok(state));
                }
                if seen.kinds.contains(&NameRef(kind)) {
                    if persistent {
                        seen.kind_addrs.insert(kind.addr());
                    }
                    return Ok(Ok(state));
                }
                let h = lean_rt::name::hash(kind);
                let exists = phm::phm_find(state.borrow().kinds(), h, |existing| {
                    Ok::<_, Infallible>(lean_rt::name::eq(kind, existing))
                })
                .unwrap()
                .is_some();
                seen.kinds.insert(NameKey::of(kind));
                if persistent {
                    seen.kind_addrs.insert(kind.addr());
                }
                if exists {
                    return Ok(Ok(state));
                }
                let mut s = state.into_mut();
                s.update_kinds(|kinds| {
                    phm::phm_insert(&mut NamePhmKeys, kinds, h, 1, kind.to_owned(), Obj::scalar(0))
                        .unwrap()
                });
                return Ok(Ok(s.into_obj()));
            }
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
        ParserExtensionEntryView::Parser(p_entry) => add_parser_parts(
            state,
            p_entry.cat_name(),
            p_entry.decl_name(),
            p_entry.leading(),
            None,
            p_entry.p(),
            p_entry.prio(),
        ),
    }
}

fn add_parser_parts(
    state: Obj<ParserExtensionState>,
    cat_name: Ref<'_, Name>,
    decl_name: Ref<'_, Name>,
    leading: bool,
    first_tokens_rust: Option<&Ft>,
    parser: Ref<'_, Any>,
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
    let lean_first_tokens = if first_tokens_rust.is_none() {
        Some(parser.field(0).field(2).downcast::<lean::FirstTokens>().map_err(Trap)?)
    } else {
        None
    };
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
                if let Some(ft) = first_tokens_rust {
                    match ft {
                        Ft::Tokens(tks) | Ft::OptTokens(tks) => {
                            let mut uniq: SmallVec<[&str; 4]> = SmallVec::new();
                            for tk in tks {
                                let s = tk.as_str();
                                if !uniq.contains(&s) {
                                    uniq.push(s);
                                }
                            }
                            let n = uniq.len();
                            if n > 0 {
                                let mut pair = Some(pair);
                                let update_table = |mut tbl: Obj<TreeImpl<Name, List<Prod<Any, Nat>>>>| -> R<_> {
                                    for (idx, tk) in uniq.into_iter().enumerate() {
                                        let key = Obj::<Name>::str(
                                            Obj::<Name>::anonymous_impl(),
                                            Obj::<Str>::string_of(tk),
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
                        Ft::Epsilon | Ft::Unknown => {
                            if leading {
                                tables.update_leading_parsers(|ps| Obj::<List<_>>::cons(pair, ps));
                            } else {
                                tables.update_trailing_parsers(|ps| Obj::<List<_>>::cons(pair, ps));
                            }
                        }
                    }
                    return Ok(tables.into_obj());
                }
                let first_tokens = lean_first_tokens.expect("lean first_tokens");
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

/// Add a decoded `ParserExtensionEntry.parser` directly into a typed `ParserExtensionState`
/// without downcasting `state` or allocating the outer `Entry.parser` wrapper on the common path.
#[allow(clippy::too_many_arguments)]
pub(super) fn add_decoded_parser_direct_typed<C: Core>(
    rt: &mut Rt<H<C>>,
    add: &Obj,
    state: Obj<ParserExtensionState>,
    cat_name: Ref<'_, Name>,
    decl_name: Ref<'_, Name>,
    leading: bool,
    first_tokens: Option<&Ft>,
    parser: Obj,
    prio: Ref<'_, Nat>,
) -> R<Obj<ParserExtensionState>> {
    match add_parser_parts(state, cat_name, decl_name, leading, first_tokens, parser.borrow(), prio)? {
        Ok(next) => Ok(next),
        Err(state) => {
            let entry = Obj::<ParserExtensionEntry>::parser(
                cat_name.to_owned(),
                decl_name.to_owned(),
                leading,
                parser,
                prio.to_owned(),
            );
            let next_raw: Obj = rt.apply_obj(add.clone(), [state.erase(), entry.erase()])?;
            next_raw.downcast::<ParserExtensionState>().map_err(Trap)
        }
    }
}

/// Rust mirror of `Lean.Parser.FirstTokens` (`Lean/Parser/Types.lean`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum Ft {
    Epsilon,
    Unknown,
    Tokens(SmallVec<[String; 4]>),
    OptTokens(SmallVec<[String; 4]>),
}

/// `String.trimAscii` in Lean 4.36 (`dropWhile Char.isWhitespace`, i.e., ASCII space/tab/CR/LF).
#[inline]
fn trim_lean_whitespace(s: &str) -> &str {
    s.trim_matches(|c| matches!(c, ' ' | '\t' | '\r' | '\n'))
}

impl Ft {
    #[inline]
    fn single(tk: &str) -> Self {
        let mut v = SmallVec::new();
        v.push(tk.to_owned());
        Self::Tokens(v)
    }

    #[inline]
    fn pair(a: &str, b: &str) -> Self {
        let mut v = SmallVec::new();
        v.push(a.to_owned());
        v.push(b.to_owned());
        Self::Tokens(v)
    }

    /// `Lean.Parser.FirstTokens.seq` (`Types.lean`).
    fn seq(self, other: Self) -> Self {
        match (self, other) {
            (Self::Epsilon, tks) => tks,
            (Self::OptTokens(mut s1), Self::OptTokens(s2)) => {
                s1.extend(s2);
                Self::OptTokens(s1)
            }
            (Self::OptTokens(mut s1), Self::Tokens(s2)) => {
                s1.extend(s2);
                Self::Tokens(s1)
            }
            (Self::OptTokens(_), Self::Unknown) => Self::Unknown,
            (tks, _) => tks,
        }
    }

    /// `Lean.Parser.FirstTokens.toOptional` (`Types.lean`).
    fn to_optional(self) -> Self {
        match self {
            Self::Tokens(tks) => Self::OptTokens(tks),
            tks => tks,
        }
    }

    /// `Lean.Parser.FirstTokens.merge` (`Types.lean`).
    fn merge(self, other: Self) -> Self {
        match (self, other) {
            (Self::Epsilon, tks) | (tks, Self::Epsilon) => tks.to_optional(),
            (Self::Tokens(mut s1), Self::Tokens(s2)) => {
                s1.extend(s2);
                Self::Tokens(s1)
            }
            (Self::OptTokens(mut s1), Self::OptTokens(s2))
            | (Self::Tokens(mut s1), Self::OptTokens(s2))
            | (Self::OptTokens(mut s1), Self::Tokens(s2)) => {
                s1.extend(s2);
                Self::OptTokens(s1)
            }
            _ => Self::Unknown,
        }
    }

    /// `withAntiquotSpliceAndSuffix _ p (symbol suffix)`:
    /// `merge (tokens ["$"]) (seq p.firstTokens (tokens [suffix]))`.
    fn with_antiquot_splice(self, suffix: &str) -> Self {
        Self::single("$").merge(self.seq(Self::single(suffix)))
    }

    fn from_lean(ft: Ref<'_, FirstTokens>) -> Option<Self> {
        Some(match ft.view() {
            FirstTokensView::Epsilon => Self::Epsilon,
            FirstTokensView::Unknown => Self::Unknown,
            FirstTokensView::Tokens(tks) => {
                let mut v = SmallVec::new();
                for s in tks.field0().iter() {
                    v.push(std::str::from_utf8(s.bytes()).ok()?.to_owned());
                }
                Self::Tokens(v)
            }
            FirstTokensView::OptTokens(tks) => {
                let mut v = SmallVec::new();
                for s in tks.field0().iter() {
                    v.push(std::str::from_utf8(s.bytes()).ok()?.to_owned());
                }
                Self::OptTokens(v)
            }
        })
    }

    fn to_lean(&self) -> Obj<FirstTokens> {
        match self {
            Self::Epsilon => Obj::<FirstTokens>::epsilon(),
            Self::Unknown => Obj::<FirstTokens>::unknown(),
            Self::Tokens(tks) => {
                Obj::<FirstTokens>::tokens(Obj::list_of(tks.iter().map(|s| Obj::<Str>::string_of(s))))
            }
            Self::OptTokens(tks) => {
                Obj::<FirstTokens>::opt_tokens(Obj::list_of(tks.iter().map(|s| Obj::<Str>::string_of(s))))
            }
        }
    }
}

/// Verified `FirstTokens` transformation rule for a unary parser alias (`Parser -> Parser`).
#[derive(Clone, Debug, PartialEq, Eq)]
enum UnaryFt {
    Identity,
    AlwaysUnknown,
    ToOptional,
    Optional,
    Many1,
    SepBy1Indent,
    SeqLeft(Ft),
    Const(Ft),
}

impl UnaryFt {
    fn apply(&self, ft: Ft) -> Ft {
        match self {
            Self::Identity => ft,
            Self::AlwaysUnknown => Ft::Unknown,
            Self::ToOptional => ft.to_optional(),
            Self::Optional => ft.with_antiquot_splice("?").to_optional(),
            Self::Many1 => ft.with_antiquot_splice("*"),
            Self::SepBy1Indent => {
                let inner = ft.with_antiquot_splice("*");
                inner.with_antiquot_splice(";*")
            }
            Self::SeqLeft(prefix) => prefix.clone().seq(ft),
            Self::Const(fixed) => fixed.clone(),
        }
    }
}

/// Verified `FirstTokens` transformation rule for a binary parser alias (`Parser -> Parser -> Parser`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum BinaryFt {
    Seq,
    Merge,
    First,
    Second,
}

impl BinaryFt {
    fn apply(self, a: Ft, b: Ft) -> Ft {
        match self {
            Self::Seq => a.seq(b),
            Self::Merge => a.merge(b),
            Self::First => a,
            Self::Second => b,
        }
    }
}

/// Direct Rust decoder for imported `Lean.Parser.ParserExtension.OLeanEntry.parser` entries whose
/// target constant is a safe literal `Lean.ParserDescr` / `Lean.TrailingParserDescr` definition in
/// the current module's engine environment.
///
/// Mirrors `Lean.Parser.mkParserOfConstantUnsafe` and `Lean.Parser.compileParserDescr` in
/// `Lean/Parser/Extension.lean`, computing the exact `FirstTokens` in Rust and constructing a lazy
/// `Lean.Parser.Parser` whose `fn`, `collectTokens`, and `collectKinds` closures compile the real
/// parser on first invocation via `Lean.Parser.mkParserOfConstant` (matching Lean 4.37's
/// `mkLazyImportedParser`). Falls back to Lean's `decode` on any non-literal definition,
/// `@[implemented_by]`/`@[extern]`/`[init]`/sorry override, unrecognized alias, or error condition
/// so observable behaviour and error messages match stock Lean identically.
#[derive(Default)]
struct VerifyStats {
    accepted_descr: usize,
    accepted_parser: usize,
    mismatches: usize,
    disk_hits: usize,
    disk_refused_cat: usize,
    disk_refused_const: usize,
    fb_rec_depth: usize,
    fb_implemented_by: usize,
    fb_extern_sorry_init: usize,
    fb_visibility_or_type: usize,
    fb_non_literal_descr: usize,
    fb_eval_ft_none: usize,
    fb_eval_const_err: usize,
}

fn resolve_disk_ft_entry<E>(
    disk_cache: &FxHashMap<u32, DiskFtEntry>,
    const_idx: u32,
    stats: &mut VerifyStats,
    check_cats: impl FnOnce(&[EncodedName]) -> bool,
    check_consts: impl FnOnce(&[u32]) -> Result<bool, E>,
) -> Result<Option<DiskFtEntry>, E> {
    let Some(entry) = disk_cache.get(&const_idx).cloned() else {
        return Ok(None);
    };
    if !check_cats(&entry.required_cats) {
        stats.disk_refused_cat += 1;
        return Ok(None);
    }
    if !check_consts(&entry.required_consts)? {
        stats.disk_refused_const += 1;
        return Ok(None);
    }
    stats.disk_hits += 1;
    Ok(Some(entry))
}

const PARSER_FT_MAGIC: &[u8; 8] = b"LPFT0001";

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
enum NameSeg {
    Str(String),
    Num(u64),
}

type EncodedName = SmallVec<[NameSeg; 2]>;

fn encode_lean_name(mut n: Ref<'_, Name>) -> Option<EncodedName> {
    let mut segs = EncodedName::new();
    loop {
        match n.view() {
            lean_rt::views::NameView::Anonymous => break,
            lean_rt::views::NameView::Str(x) => {
                segs.push(NameSeg::Str(x.str().as_str().to_owned()));
                n = x.pre();
            }
            lean_rt::views::NameView::Num(x) => {
                segs.push(NameSeg::Num(x.i().to_machine::<u64>()?));
                n = x.pre();
            }
        }
    }
    segs.reverse();
    Some(segs)
}

fn decode_lean_name(segs: &[NameSeg]) -> Obj<Name> {
    let mut acc = Obj::<Name>::anonymous_impl();
    for seg in segs {
        acc = match seg {
            NameSeg::Str(s) => lean_rt::name::mk_str(acc, s),
            NameSeg::Num(v) => lean_rt::name::mk_num(acc, *v),
        };
    }
    acc
}

fn key_name_bytes(mut n: Ref<'_, Name>) -> Vec<u8> {
    enum RawSeg<'a> {
        Str(&'a str),
        Num(String),
    }
    let mut segs = SmallVec::<[RawSeg<'_>; 4]>::new();
    loop {
        match n.view() {
            lean_rt::views::NameView::Anonymous => break,
            lean_rt::views::NameView::Str(x) => {
                segs.push(RawSeg::Str(x.str().as_str()));
                n = x.pre();
            }
            lean_rt::views::NameView::Num(x) => {
                let s = x.i().to_machine::<u64>().map_or_else(|| x.i().big().to_string(), |v| v.to_string());
                segs.push(RawSeg::Num(s));
                n = x.pre();
            }
        }
    }
    segs.reverse();
    let mut out = Vec::new();
    out.extend_from_slice(&(segs.len() as u32).to_le_bytes());
    for seg in segs {
        match seg {
            RawSeg::Str(s) => {
                out.push(0);
                out.extend_from_slice(&(s.len() as u32).to_le_bytes());
                out.extend_from_slice(s.as_bytes());
            }
            RawSeg::Num(s) => {
                out.push(1);
                out.extend_from_slice(&(s.len() as u32).to_le_bytes());
                out.extend_from_slice(s.as_bytes());
            }
        }
    }
    out
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct DiskFtEntry {
    leading: bool,
    ft: Ft,
    required_cats: SmallVec<[EncodedName; 2]>,
    required_consts: SmallVec<[u32; 2]>,
}

fn push_req_cat(cats: &mut SmallVec<[EncodedName; 2]>, cat: EncodedName) {
    if !cats.contains(&cat) {
        cats.push(cat);
    }
}

fn cats_present_in(
    categories: Ref<'_, PhmNode<Name, ParserCategory>>,
    cats: &[EncodedName],
    cat_names: &mut FxHashMap<EncodedName, Obj<Name>>,
) -> bool {
    for cat in cats {
        let name = cat_names
            .entry(cat.clone())
            .or_insert_with(|| decode_lean_name(cat));
        let name_ref = name.borrow();
        let h = lean_rt::name::hash(name_ref);
        let exists = phm::phm_find(categories, h, |k| {
            Ok::<_, Infallible>(lean_rt::name::eq(name_ref, k))
        })
        .unwrap()
        .is_some();
        if !exists {
            return false;
        }
    }
    true
}

fn push_req_const(consts: &mut SmallVec<[u32; 2]>, idx: u32) {
    if !consts.contains(&idx) {
        consts.push(idx);
    }
}

fn hash_ft(h: &mut blake3::Hasher, ft: &Ft) {
    match ft {
        Ft::Epsilon => { h.update(&[0]); }
        Ft::Unknown => { h.update(&[1]); }
        Ft::Tokens(tks) => {
            h.update(&[2]);
            h.update(&(tks.len() as u32).to_le_bytes());
            for tk in tks {
                h.update(&(tk.len() as u32).to_le_bytes());
                h.update(tk.as_bytes());
            }
        }
        Ft::OptTokens(tks) => {
            h.update(&[3]);
            h.update(&(tks.len() as u32).to_le_bytes());
            for tk in tks {
                h.update(&(tk.len() as u32).to_le_bytes());
                h.update(tk.as_bytes());
            }
        }
    }
}

fn compute_disk_ft_cache_key(
    imported_len: usize,
    const_first: &NameMap<Ft>,
    unary_rules: &NameMap<UnaryFt>,
    binary_rules: &NameMap<BinaryFt>,
) -> [u8; 32] {
    let mut h = blake3::Hasher::new();
    h.update(PARSER_FT_MAGIC);
    h.update(&(imported_len as u64).to_le_bytes());

    let mut consts: Vec<(Vec<u8>, &Ft)> = const_first
        .iter()
        .map(|(k, v)| (key_name_bytes(k.name()), v))
        .collect();
    consts.sort_unstable_by(|a, b| a.0.cmp(&b.0));
    h.update(&(consts.len() as u32).to_le_bytes());
    for (name, ft) in consts {
        h.update(&(name.len() as u32).to_le_bytes());
        h.update(&name);
        hash_ft(&mut h, ft);
    }

    let mut unaries: Vec<(Vec<u8>, &UnaryFt)> = unary_rules
        .iter()
        .map(|(k, v)| (key_name_bytes(k.name()), v))
        .collect();
    unaries.sort_unstable_by(|a, b| a.0.cmp(&b.0));
    h.update(&(unaries.len() as u32).to_le_bytes());
    for (name, rule) in unaries {
        h.update(&(name.len() as u32).to_le_bytes());
        h.update(&name);
        match rule {
            UnaryFt::Identity => { h.update(&[0]); }
            UnaryFt::AlwaysUnknown => { h.update(&[1]); }
            UnaryFt::ToOptional => { h.update(&[2]); }
            UnaryFt::Optional => { h.update(&[3]); }
            UnaryFt::Many1 => { h.update(&[4]); }
            UnaryFt::SepBy1Indent => { h.update(&[5]); }
            UnaryFt::SeqLeft(prefix) => { h.update(&[6]); hash_ft(&mut h, prefix); }
            UnaryFt::Const(fixed) => { h.update(&[7]); hash_ft(&mut h, fixed); }
        }
    }

    let mut binaries: Vec<(Vec<u8>, BinaryFt)> = binary_rules
        .iter()
        .map(|(k, &v)| (key_name_bytes(k.name()), v))
        .collect();
    binaries.sort_unstable_by(|a, b| a.0.cmp(&b.0));
    h.update(&(binaries.len() as u32).to_le_bytes());
    for (name, rule) in binaries {
        h.update(&(name.len() as u32).to_le_bytes());
        h.update(&name);
        let tag = match rule {
            BinaryFt::Seq => 0u8,
            BinaryFt::Merge => 1u8,
            BinaryFt::First => 2u8,
            BinaryFt::Second => 3u8,
        };
        h.update(&[tag]);
    }

    *h.finalize().as_bytes()
}

fn encode_disk_ft_cache(cache_key: &[u8; 32], entries: &FxHashMap<u32, DiskFtEntry>) -> Vec<u8> {
    let mut rows: Vec<(u32, &DiskFtEntry)> = entries.iter().map(|(&k, v)| (k, v)).collect();
    rows.sort_unstable_by_key(|&(k, _)| k);
    let mut payload = Vec::with_capacity(4 + rows.len() * 24);
    payload.extend_from_slice(&(rows.len() as u32).to_le_bytes());
    let write_str = |buf: &mut Vec<u8>, s: &str| {
        buf.extend_from_slice(&(s.len() as u32).to_le_bytes());
        buf.extend_from_slice(s.as_bytes());
    };
    for (const_idx, e) in rows {
        payload.extend_from_slice(&const_idx.to_le_bytes());
        payload.push(u8::from(e.leading));
        match &e.ft {
            Ft::Epsilon => payload.push(0),
            Ft::Unknown => payload.push(1),
            Ft::Tokens(tks) => {
                payload.push(2);
                payload.extend_from_slice(&(tks.len() as u32).to_le_bytes());
                for tk in tks {
                    write_str(&mut payload, tk);
                }
            }
            Ft::OptTokens(tks) => {
                payload.push(3);
                payload.extend_from_slice(&(tks.len() as u32).to_le_bytes());
                for tk in tks {
                    write_str(&mut payload, tk);
                }
            }
        }
        payload.extend_from_slice(&(e.required_cats.len() as u32).to_le_bytes());
        for cat in &e.required_cats {
            payload.extend_from_slice(&(cat.len() as u32).to_le_bytes());
            for seg in cat {
                match seg {
                    NameSeg::Str(s) => {
                        payload.push(0);
                        write_str(&mut payload, s);
                    }
                    NameSeg::Num(v) => {
                        payload.push(1);
                        payload.extend_from_slice(&v.to_le_bytes());
                    }
                }
            }
        }
        payload.extend_from_slice(&(e.required_consts.len() as u32).to_le_bytes());
        for &dep_idx in &e.required_consts {
            payload.extend_from_slice(&dep_idx.to_le_bytes());
        }
    }
    let payload_hash = blake3::hash(&payload);
    let mut out = Vec::with_capacity(8 + 32 + 32 + payload.len());
    out.extend_from_slice(PARSER_FT_MAGIC);
    out.extend_from_slice(cache_key);
    out.extend_from_slice(payload_hash.as_bytes());
    out.extend_from_slice(&payload);
    out
}

fn decode_disk_ft_cache(raw: &[u8], expected_key: &[u8; 32]) -> Option<FxHashMap<u32, DiskFtEntry>> {
    let rest = raw.strip_prefix(PARSER_FT_MAGIC)?;
    if rest.len() < 64 {
        return None;
    }
    let (stored_key, rest) = rest.split_at(32);
    if stored_key != expected_key {
        return None;
    }
    let (stored_hash, mut cur) = rest.split_at(32);
    if blake3::hash(cur).as_bytes() != stored_hash {
        return None;
    }
    fn take<'a>(cur: &mut &'a [u8], n: usize) -> Option<&'a [u8]> {
        let (h, t) = cur.split_at_checked(n)?;
        *cur = t;
        Some(h)
    }
    fn read_u8(cur: &mut &[u8]) -> Option<u8> {
        Some(take(cur, 1)?[0])
    }
    fn read_u32(cur: &mut &[u8]) -> Option<u32> {
        Some(u32::from_le_bytes(take(cur, 4)?.try_into().ok()?))
    }
    fn read_u64(cur: &mut &[u8]) -> Option<u64> {
        Some(u64::from_le_bytes(take(cur, 8)?.try_into().ok()?))
    }
    fn read_str(cur: &mut &[u8]) -> Option<String> {
        let len = read_u32(cur)? as usize;
        let bytes = take(cur, len)?;
        std::str::from_utf8(bytes).ok().map(str::to_owned)
    }
    let count = read_u32(&mut cur)? as usize;
    // Each entry requires at least 4 (const_idx) + 1 (leading) + 1 (ft tag) + 4 (n_cats) + 4 (n_consts) = 14 bytes.
    if count > cur.len() / 14 {
        return None;
    }
    let mut out = FxHashMap::with_capacity_and_hasher(count, Default::default());
    for _ in 0..count {
        let const_idx = read_u32(&mut cur)?;
        let leading = match read_u8(&mut cur)? {
            0 => false,
            1 => true,
            _ => return None,
        };
        let ft = match read_u8(&mut cur)? {
            0 => Ft::Epsilon,
            1 => Ft::Unknown,
            tag @ (2 | 3) => {
                let n = read_u32(&mut cur)? as usize;
                if n > cur.len() / 4 {
                    return None;
                }
                let mut tks = SmallVec::with_capacity(n);
                for _ in 0..n {
                    tks.push(read_str(&mut cur)?);
                }
                if tag == 2 { Ft::Tokens(tks) } else { Ft::OptTokens(tks) }
            }
            _ => return None,
        };
        let n_cats = read_u32(&mut cur)? as usize;
        if n_cats > cur.len() / 4 {
            return None;
        }
        let mut required_cats = SmallVec::with_capacity(n_cats);
        for _ in 0..n_cats {
            let n_segs = read_u32(&mut cur)? as usize;
            if n_segs > cur.len() / 5 {
                return None;
            }
            let mut segs = EncodedName::with_capacity(n_segs);
            for _ in 0..n_segs {
                match read_u8(&mut cur)? {
                    0 => segs.push(NameSeg::Str(read_str(&mut cur)?)),
                    1 => segs.push(NameSeg::Num(read_u64(&mut cur)?)),
                    _ => return None,
                }
            }
            required_cats.push(segs);
        }
        let n_consts = read_u32(&mut cur)? as usize;
        if n_consts > cur.len() / 4 {
            return None;
        }
        let mut required_consts = SmallVec::with_capacity(n_consts);
        for _ in 0..n_consts {
            required_consts.push(read_u32(&mut cur)?);
        }
        out.insert(const_idx, DiskFtEntry { leading, ft, required_cats, required_consts });
    }
    if !cur.is_empty() {
        return None;
    }
    Some(out)
}

#[derive(Clone)]
struct DecodedCacheEntry {
    leading: bool,
    ft: Option<Ft>,
    parser: Obj,
    used_eval_const: bool,
    required_cats: SmallVec<[EncodedName; 2]>,
    required_consts: SmallVec<[u32; 2]>,
    all_in_dep_set: bool,
}

struct DescrFtCacheEntry {
    ft: Ft,
    required_cats: SmallVec<[EncodedName; 2]>,
    required_consts: SmallVec<[u32; 2]>,
    all_in_dep_set: bool,
}

pub(super) struct FastParserDecoder {
    const_first: NameMap<Ft>,
    unary_rules: NameMap<UnaryFt>,
    binary_rules: NameMap<BinaryFt>,
    implemented_by: NameSet,
    decoded_cache: NameMap<DecodedCacheEntry>,
    descr_ft_cache: FxHashMap<NativeName, DescrFtCacheEntry>,
    disk_cache: FxHashMap<u32, DiskFtEntry>,
    cache_path: Option<std::path::PathBuf>,
    cache_key: [u8; 32],
    disk_dirty: bool,
    cat_names: FxHashMap<EncodedName, Obj<Name>>,
    lazy_parser_fn: u32,
    lazy_collect_tokens_fn: u32,
    lazy_collect_kinds_fn: u32,
    ids: DescrIds,
    verify: bool,
    log_stats: bool,
    stats: VerifyStats,
}

struct DescrIds {
    parser_descr: Option<NativeName>,
    trailing_parser_descr: Option<NativeName>,
    parser_ty: Option<NativeName>,
    trailing_parser_ty: Option<NativeName>,
    d_const: Option<NativeName>,
    d_unary: Option<NativeName>,
    d_binary: Option<NativeName>,
    d_node: Option<NativeName>,
    d_trailing_node: Option<NativeName>,
    d_symbol: Option<NativeName>,
    d_non_reserved_symbol: Option<NativeName>,
    d_cat: Option<NativeName>,
    d_parser: Option<NativeName>,
    d_node_with_antiquot: Option<NativeName>,
    d_sep_by: Option<NativeName>,
    d_sep_by1: Option<NativeName>,
    d_unicode_symbol: Option<NativeName>,
    name_anon: Option<NativeName>,
    name_str: Option<NativeName>,
    name_mk_str0: Option<NativeName>,
    name_num: Option<NativeName>,
    name_mk_num: Option<NativeName>,
    name_mk_simple: Option<NativeName>,
    name_append: Option<NativeName>,
    name_mk_str: [Option<NativeName>; 8],
    bool_false: Option<NativeName>,
    bool_true: Option<NativeName>,
    nat_ty: Option<NativeName>,
    nat_zero: Option<NativeName>,
    nat_succ: Option<NativeName>,
    of_nat: Option<NativeName>,
}

enum DescrExpr {
    Const(Obj<Name>),
    Unary(Obj<Name>, Box<DescrExpr>),
    Binary(Obj<Name>, Box<DescrExpr>, Box<DescrExpr>),
    Node(Box<DescrExpr>),
    TrailingNode(Box<DescrExpr>),
    Symbol(String),
    NonReservedSymbol(String, bool),
    Cat(Obj<Name>),
    Parser(Obj<Name>),
    /// Direct reference to another `ParserDescr` / `TrailingParserDescr` constant (generated by `syntax foo := ...`).
    DescrConst(NativeName),
    NodeWithAntiquot(Box<DescrExpr>),
    SepBy { one: bool, p: Box<DescrExpr>, sep: Option<String>, psep: Box<DescrExpr> },
    UnicodeSymbol(String, String),
}

fn find_dotted(names: &NativeNames, s: &str) -> Option<NativeName> {
    let mut n = NativeName::ANON;
    for part in s.split('.') {
        n = names.find_str(n, part)?;
    }
    Some(n)
}

impl DescrIds {
    fn from_names(names: &NativeNames) -> Self {
        let f = |s: &str| find_dotted(names, s);
        Self {
            parser_descr: f("Lean.ParserDescr"),
            trailing_parser_descr: f("Lean.TrailingParserDescr"),
            parser_ty: f("Lean.Parser.Parser"),
            trailing_parser_ty: f("Lean.Parser.TrailingParser"),
            d_const: f("Lean.ParserDescr.const"),
            d_unary: f("Lean.ParserDescr.unary"),
            d_binary: f("Lean.ParserDescr.binary"),
            d_node: f("Lean.ParserDescr.node"),
            d_trailing_node: f("Lean.ParserDescr.trailingNode"),
            d_symbol: f("Lean.ParserDescr.symbol"),
            d_non_reserved_symbol: f("Lean.ParserDescr.nonReservedSymbol"),
            d_cat: f("Lean.ParserDescr.cat"),
            d_parser: f("Lean.ParserDescr.parser"),
            d_node_with_antiquot: f("Lean.ParserDescr.nodeWithAntiquot"),
            d_sep_by: f("Lean.ParserDescr.sepBy"),
            d_sep_by1: f("Lean.ParserDescr.sepBy1"),
            d_unicode_symbol: f("Lean.ParserDescr.unicodeSymbol"),
            name_anon: f("Lean.Name.anonymous"),
            name_str: f("Lean.Name.str"),
            name_mk_str0: f("Lean.Name.mkStr"),
            name_num: f("Lean.Name.num"),
            name_mk_num: f("Lean.Name.mkNum"),
            name_mk_simple: f("Lean.Name.mkSimple"),
            name_append: f("Lean.Name.append"),
            name_mk_str: [
                f("Lean.Name.mkStr1"),
                f("Lean.Name.mkStr2"),
                f("Lean.Name.mkStr3"),
                f("Lean.Name.mkStr4"),
                f("Lean.Name.mkStr5"),
                f("Lean.Name.mkStr6"),
                f("Lean.Name.mkStr7"),
                f("Lean.Name.mkStr8"),
            ],
            bool_false: f("Bool.false"),
            bool_true: f("Bool.true"),
            nat_ty: f("Nat"),
            nat_zero: f("Nat.zero"),
            nat_succ: f("Nat.succ"),
            of_nat: f("OfNat.ofNat"),
        }
    }

    fn strip_mdata(&self, st: &crate::env::Store, mut e: Expr) -> Expr {
        while let E::MData(_, inner) = st.ex.get(e) {
            e = inner;
        }
        e
    }

    fn app_spine(&self, st: &crate::env::Store, e: Expr) -> (Expr, SmallVec<[Expr; 8]>) {
        let mut args = SmallVec::<[Expr; 8]>::new();
        let mut cur = self.strip_mdata(st, e);
        while let E::App(f, a) = st.ex.get(cur) {
            args.push(a);
            cur = self.strip_mdata(st, f);
        }
        args.reverse();
        (cur, args)
    }

    fn extract_str(&self, st: &crate::env::Store, e: Expr) -> Option<Obj<Str>> {
        let e = self.strip_mdata(st, e);
        match st.ex.get(e) {
            E::Str(i) => Some(Obj::string_of(&st.ex.strs[i as usize])),
            _ => None,
        }
    }

    fn extract_str_slice<'a>(&self, st: &'a crate::env::Store, e: Expr) -> Option<&'a str> {
        let e = self.strip_mdata(st, e);
        match st.ex.get(e) {
            E::Str(i) => Some(&st.ex.strs[i as usize]),
            _ => None,
        }
    }

    fn extract_bool(&self, st: &crate::env::Store, e: Expr) -> Option<bool> {
        let e = self.strip_mdata(st, e);
        match st.ex.get(e) {
            E::Const(c, lvls) if lvls.0 == 0 => {
                if Some(c) == self.bool_false {
                    Some(false)
                } else if Some(c) == self.bool_true {
                    Some(true)
                } else {
                    None
                }
            }
            _ => None,
        }
    }

    fn extract_nat(&self, st: &crate::env::Store, env: &crate::env::Env, e: Expr, depth: u8) -> Option<Obj<Nat>> {
        if depth == 0 {
            return None;
        }
        let e = self.strip_mdata(st, e);
        match st.ex.get(e) {
            E::Nat(n) => Some(Obj::<Nat>::of_u64(n)),
            E::BigNat(i) => Some(Obj::<Nat>::of_big(num_bigint::BigInt::from(st.ex.bignats[i as usize].clone()))),
            E::Const(c, lvls) if lvls.0 == 0 => {
                if Some(c) == self.nat_zero {
                    return Some(Obj::<Nat>::of_u64(0));
                }
                None
            }
            E::App(..) => {
                let (head, args) = self.app_spine(st, e);
                let E::Const(c, _) = st.ex.get(head) else { return None };
                if Some(c) == self.of_nat && args.len() == 3 {
                    let E::Const(ty_c, ty_lvls) = st.ex.get(self.strip_mdata(st, args[0])) else { return None };
                    if ty_lvls.0 != 0 || Some(ty_c) != self.nat_ty {
                        return None;
                    }
                    return self.extract_nat(st, env, args[1], depth - 1);
                }
                if Some(c) == self.nat_succ && args.len() == 1 {
                    let prev = self.extract_nat(st, env, args[0], depth - 1)?;
                    let v = prev.borrow().to_machine::<u64>()?;
                    return v.checked_add(1).map(Obj::<Nat>::of_u64);
                }
                None
            }
            _ => None,
        }
    }

    fn extract_name(&self, st: &crate::env::Store, env: &crate::env::Env, e: Expr, depth: u8) -> Option<Obj<Name>> {
        if depth == 0 {
            return None;
        }
        let e = self.strip_mdata(st, e);
        match st.ex.get(e) {
            E::Const(c, lvls) if lvls.0 == 0 && Some(c) == self.name_anon => {
                Some(lean_rt::name::anonymous().to_owned())
            }
            E::App(..) => {
                let (head, args) = self.app_spine(st, e);
                let E::Const(c, lvls) = st.ex.get(head) else { return None };
                if lvls.0 != 0 {
                    return None;
                }
                if (Some(c) == self.name_str || Some(c) == self.name_mk_str0) && args.len() == 2 {
                    let pre = self.extract_name(st, env, args[0], depth - 1)?;
                    let s = self.extract_str(st, args[1])?;
                    return Some(lean_rt::name::str_node(pre, s));
                }
                if (Some(c) == self.name_num || Some(c) == self.name_mk_num) && args.len() == 2 {
                    let pre = self.extract_name(st, env, args[0], depth - 1)?;
                    let n = self.extract_nat(st, env, args[1], 4)?;
                    return Some(lean_rt::name::num_node(pre, n));
                }
                if Some(c) == self.name_mk_simple && args.len() == 1 {
                    let s = self.extract_str(st, args[0])?;
                    return Some(lean_rt::name::str_node(lean_rt::name::anonymous().to_owned(), s));
                }
                if Some(c) == self.name_append && args.len() == 2 {
                    let a = self.extract_name(st, env, args[0], depth - 1)?;
                    let b = self.extract_name(st, env, args[1], depth - 1)?;
                    return Some(lean_rt::name::append(a.borrow(), b.borrow()));
                }
                for (i, &mk_id) in self.name_mk_str.iter().enumerate() {
                    if Some(c) == mk_id && args.len() == i + 1 {
                        let mut acc = lean_rt::name::anonymous().to_owned();
                        for &arg in &args {
                            let s = self.extract_str_slice(st, arg)?;
                            acc = lean_rt::name::mk_str(acc, s);
                        }
                        return Some(acc);
                    }
                }
                None
            }
            _ => None,
        }
    }

    fn extract_descr(&self, st: &crate::env::Store, env: &crate::env::Env, e: Expr, depth: u16) -> Option<DescrExpr> {
        let mut lets = SmallVec::<[Expr; 4]>::new();
        self.extract_descr_with_lets(st, env, e, depth, &mut lets)
    }

    fn extract_descr_with_lets(
        &self,
        st: &crate::env::Store,
        env: &crate::env::Env,
        e: Expr,
        depth: u16,
        lets: &mut SmallVec<[Expr; 4]>,
    ) -> Option<DescrExpr> {
        if depth == 0 {
            return None;
        }
        let e = self.strip_mdata(st, e);
        match st.ex.get(e) {
            E::Let(_, _, val, body, _) => {
                lets.push(val);
                let out = self.extract_descr_with_lets(st, env, body, depth - 1, lets);
                lets.pop();
                return out;
            }
            E::BVar(idx) => {
                let idx = idx as usize;
                if idx < lets.len() {
                    let val = lets[lets.len() - 1 - idx];
                    let saved_len = lets.len();
                    let mut prefix: SmallVec<[Expr; 4]> = lets[..saved_len - 1 - idx].iter().copied().collect();
                    return self.extract_descr_with_lets(st, env, val, depth - 1, &mut prefix);
                }
                return None;
            }
            _ => {}
        }
        let (head, args) = self.app_spine(st, e);
        let E::Const(c, lvls) = st.ex.get(head) else { return None };
        if lvls.0 != 0 {
            return None;
        }
        let next = depth - 1;
        if Some(c) == self.d_const && args.len() == 1 {
            return Some(DescrExpr::Const(self.extract_name(st, env, args[0], 32)?));
        }
        if Some(c) == self.d_unary && args.len() == 2 {
            return Some(DescrExpr::Unary(
                self.extract_name(st, env, args[0], 32)?,
                Box::new(self.extract_descr_with_lets(st, env, args[1], next, lets)?),
            ));
        }
        if Some(c) == self.d_binary && args.len() == 3 {
            return Some(DescrExpr::Binary(
                self.extract_name(st, env, args[0], 32)?,
                Box::new(self.extract_descr_with_lets(st, env, args[1], next, lets)?),
                Box::new(self.extract_descr_with_lets(st, env, args[2], next, lets)?),
            ));
        }
        if Some(c) == self.d_node && args.len() == 3 {
            return Some(DescrExpr::Node(Box::new(self.extract_descr_with_lets(st, env, args[2], next, lets)?)));
        }
        if Some(c) == self.d_trailing_node && args.len() == 4 {
            return Some(DescrExpr::TrailingNode(Box::new(self.extract_descr_with_lets(st, env, args[3], next, lets)?)));
        }
        if Some(c) == self.d_symbol && args.len() == 1 {
            return Some(DescrExpr::Symbol(self.extract_str_slice(st, args[0])?.to_owned()));
        }
        if Some(c) == self.d_non_reserved_symbol && args.len() == 2 {
            return Some(DescrExpr::NonReservedSymbol(
                self.extract_str_slice(st, args[0])?.to_owned(),
                self.extract_bool(st, args[1])?,
            ));
        }
        if Some(c) == self.d_cat && args.len() == 2 {
            return Some(DescrExpr::Cat(self.extract_name(st, env, args[0], 32)?));
        }
        if Some(c) == self.d_parser && args.len() == 1 {
            return Some(DescrExpr::Parser(self.extract_name(st, env, args[0], 32)?));
        }
        if Some(c) == self.d_node_with_antiquot && args.len() == 3 {
            return Some(DescrExpr::NodeWithAntiquot(Box::new(self.extract_descr_with_lets(st, env, args[2], next, lets)?)));
        }
        if (Some(c) == self.d_sep_by || Some(c) == self.d_sep_by1) && args.len() == 4 {
            let one = Some(c) == self.d_sep_by1;
            let sep = if one {
                Some(self.extract_str_slice(st, args[1])?.to_owned())
            } else {
                None
            };
            return Some(DescrExpr::SepBy {
                one,
                p: Box::new(self.extract_descr_with_lets(st, env, args[0], next, lets)?),
                sep,
                psep: Box::new(self.extract_descr_with_lets(st, env, args[2], next, lets)?),
            });
        }
        if Some(c) == self.d_unicode_symbol && args.len() == 3 {
            return Some(DescrExpr::UnicodeSymbol(
                self.extract_str_slice(st, args[0])?.to_owned(),
                self.extract_str_slice(st, args[1])?.to_owned(),
            ));
        }
        if args.is_empty() {
            return Some(DescrExpr::DescrConst(c));
        }
        None
    }
}

fn collect_alias_tree(
    node: Ref<'_, TreeImpl<Name, Any>>,
    consts: &mut NameMap<Obj>,
    unaries: &mut NameMap<Obj>,
    binaries: &mut NameMap<Obj>,
) {
    let mut stack = vec![node];
    while let Some(cur) = stack.pop() {
        if let TreeImplView::Inner(inner) = cur.view() {
            let k = NameKey::of(inner.k());
            let v = inner.v();
            match v.obj_tag() {
                0 => { consts.insert(k, v.field(0).to_owned()); }
                1 => { unaries.insert(k, v.field(0).to_owned()); }
                2 => { binaries.insert(k, v.field(0).to_owned()); }
                _ => {}
            }
            stack.push(inner.l());
            stack.push(inner.r());
        }
    }
}

pub(super) struct DecodedParser {
    pub(super) leading: bool,
    pub(super) first_tokens: Option<Ft>,
    pub(super) parser: Obj,
    pub(super) used_eval_const: bool,
}

fn make_probe_parser(
    ft: &Ft,
    lazy_parser_fn: u32,
    lazy_collect_tokens_fn: u32,
    lazy_collect_kinds_fn: u32,
) -> Obj {
    let anon = Obj::<Name>::anonymous_impl().erase();
    let ct = Obj::closure_of(lazy_collect_tokens_fn, 2, vec![anon.clone()]);
    let ck = Obj::closure_of(lazy_collect_kinds_fn, 2, vec![anon.clone()]);
    let info = Obj::ctor(0, [ct, ck, ft.to_lean().erase()], 0);
    let fn_obj = Obj::closure_of(lazy_parser_fn, 3, vec![anon]);
    Obj::ctor(0, [info, fn_obj], 0)
}

fn classify_unary_alias<C: Core>(
    rt: &mut Rt<H<C>>,
    f: &Obj,
    probes: &[Obj; 4],
) -> Option<UnaryFt> {
    let mut outs = Vec::with_capacity(4);
    for p in probes {
        let out: Obj = rt.apply_obj(f.clone(), [p.clone()]).ok()?;
        let ft = out.borrow().field(0).field(2).downcast::<FirstTokens>().ok()?;
        outs.push(Ft::from_lean(ft)?);
    }
    let inputs = [
        Ft::Epsilon,
        Ft::single("__p"),
        Ft::OptTokens(smallvec::smallvec!["__p".to_owned()]),
        Ft::Unknown,
    ];
    for rule in [
        UnaryFt::Identity,
        UnaryFt::AlwaysUnknown,
        UnaryFt::ToOptional,
        UnaryFt::Optional,
        UnaryFt::Many1,
        UnaryFt::SepBy1Indent,
    ] {
        if inputs.iter().zip(&outs).all(|(inp, got)| rule.apply(inp.clone()) == *got) {
            return Some(rule);
        }
    }
    if outs.iter().all(|got| *got == outs[0]) {
        return Some(UnaryFt::Const(outs.swap_remove(0)));
    }
    if inputs.iter().zip(&outs).all(|(inp, got)| outs[0].clone().seq(inp.clone()) == *got) {
        return Some(UnaryFt::SeqLeft(outs.swap_remove(0)));
    }
    None
}

fn classify_binary_alias<C: Core>(
    rt: &mut Rt<H<C>>,
    f: &Obj,
    probes_p: &[Obj; 4],
    probes_q: &[Obj; 4],
) -> Option<BinaryFt> {
    let pairs = [
        (0usize, 1usize), // (Eps, Tok q)
        (1, 0),           // (Tok p, Eps)
        (1, 1),           // (Tok p, Tok q)
        (2, 1),           // (Opt p, Tok q)
        (2, 2),           // (Opt p, Opt q)
        (2, 3),           // (Opt p, Unk)
        (1, 3),           // (Tok p, Unk)
        (3, 1),           // (Unk, Tok q)
    ];
    let inputs_p = [
        Ft::Epsilon,
        Ft::single("__p"),
        Ft::OptTokens(smallvec::smallvec!["__p".to_owned()]),
        Ft::Unknown,
    ];
    let inputs_q = [
        Ft::Epsilon,
        Ft::single("__q"),
        Ft::OptTokens(smallvec::smallvec!["__q".to_owned()]),
        Ft::Unknown,
    ];
    let mut outs = Vec::with_capacity(pairs.len());
    for &(i, j) in &pairs {
        let out: Obj = rt.apply_obj(f.clone(), [probes_p[i].clone(), probes_q[j].clone()]).ok()?;
        let ft = out.borrow().field(0).field(2).downcast::<FirstTokens>().ok()?;
        outs.push(Ft::from_lean(ft)?);
    }
    for rule in [BinaryFt::Seq, BinaryFt::Merge, BinaryFt::First, BinaryFt::Second] {
        if pairs
            .iter()
            .zip(&outs)
            .all(|(&(i, j), got)| rule.apply(inputs_p[i].clone(), inputs_q[j].clone()) == *got)
        {
            return Some(rule);
        }
    }
    None
}

impl FastParserDecoder {
    /// Build a decoder over the current `parserAliasesRef` and `@[implemented_by]` set.
    /// In single-module incremental builds `scoped_state` constructs this once per build; in multi-lane
    /// builds `cached_parser_decodes` handles pre-decoded entries before the fast decoder is consulted.
    pub(super) fn new<C: Core>(
        rt: &mut Rt<H<C>>,
        implemented_by: NameSet,
    ) -> R<Option<Self>> {
        if !rt.host.has_elab() {
            return Ok(None);
        }
        let ids = DescrIds::from_names(&rt.elab().m.st_ref().names);
        if ids.parser_descr.is_none() || ids.trailing_parser_descr.is_none() {
            return Ok(None);
        }
        let lazy_parser_fn = rt.fun_id_of(Obj::<Name>::of_str("leap.parser.lazyFn").borrow());
        let lazy_collect_tokens_fn = rt.fun_id_of(Obj::<Name>::of_str("leap.parser.lazyCollectTokens").borrow());
        let lazy_collect_kinds_fn = rt.fun_id_of(Obj::<Name>::of_str("leap.parser.lazyCollectKinds").borrow());

        let cell = lean_rt::calls::parser_aliases_ref(rt)?;
        let map_obj = cell.borrow().get_owned();
        let mut aliases_const = NameMap::default();
        let mut aliases_unary = NameMap::default();
        let mut aliases_binary = NameMap::default();
        collect_alias_tree(map_obj.borrow(), &mut aliases_const, &mut aliases_unary, &mut aliases_binary);

        let mut const_first = NameMap::default();
        for (k, p) in aliases_const {
            if let Ok(ft_ref) = p.borrow().field(0).field(2).downcast::<FirstTokens>()
                && let Some(ft) = Ft::from_lean(ft_ref)
            {
                const_first.insert(k, ft);
            }
        }

        let probes_p = [
            make_probe_parser(&Ft::Epsilon, lazy_parser_fn, lazy_collect_tokens_fn, lazy_collect_kinds_fn),
            make_probe_parser(&Ft::single("__p"), lazy_parser_fn, lazy_collect_tokens_fn, lazy_collect_kinds_fn),
            make_probe_parser(
                &Ft::OptTokens(smallvec::smallvec!["__p".to_owned()]),
                lazy_parser_fn,
                lazy_collect_tokens_fn,
                lazy_collect_kinds_fn,
            ),
            make_probe_parser(&Ft::Unknown, lazy_parser_fn, lazy_collect_tokens_fn, lazy_collect_kinds_fn),
        ];
        let probes_q = [
            make_probe_parser(&Ft::Epsilon, lazy_parser_fn, lazy_collect_tokens_fn, lazy_collect_kinds_fn),
            make_probe_parser(&Ft::single("__q"), lazy_parser_fn, lazy_collect_tokens_fn, lazy_collect_kinds_fn),
            make_probe_parser(
                &Ft::OptTokens(smallvec::smallvec!["__q".to_owned()]),
                lazy_parser_fn,
                lazy_collect_tokens_fn,
                lazy_collect_kinds_fn,
            ),
            make_probe_parser(&Ft::Unknown, lazy_parser_fn, lazy_collect_tokens_fn, lazy_collect_kinds_fn),
        ];

        let mut unary_rules = NameMap::default();
        for (k, f) in aliases_unary {
            if let Some(rule) = classify_unary_alias(rt, &f, &probes_p) {
                unary_rules.insert(k, rule);
            }
        }
        let mut binary_rules = NameMap::default();
        for (k, f) in aliases_binary {
            if let Some(rule) = classify_binary_alias(rt, &f, &probes_p, &probes_q) {
                binary_rules.insert(k, rule);
            }
        }

        let imported_len = rt.elab().m.env().imported_len();
        let cache_key = compute_disk_ft_cache_key(
            imported_len,
            &const_first,
            &unary_rules,
            &binary_rules,
        );
        let cache_path = super::parser_ft_cache_dir().map(|dir| {
            dir.join(format!("parser-ft-{}.bin", lean_rt::native::hex(&cache_key[..8])))
        });
        let disk_cache = cache_path
            .as_ref()
            .and_then(|p| std::fs::read(p).ok())
            .and_then(|raw| decode_disk_ft_cache(&raw, &cache_key))
            .unwrap_or_default();

        Ok(Some(Self {
            const_first,
            unary_rules,
            binary_rules,
            implemented_by,
            decoded_cache: NameMap::default(),
            descr_ft_cache: FxHashMap::default(),
            disk_cache,
            cache_path,
            cache_key,
            disk_dirty: false,
            cat_names: FxHashMap::default(),
            lazy_parser_fn,
            lazy_collect_tokens_fn,
            lazy_collect_kinds_fn,
            ids,
            verify: std::env::var_os("LEAP_VERIFY_FAST_PARSER").is_some(),
            log_stats: std::env::var_os("LEAP_LOG_STARTUP").is_some(),
            stats: VerifyStats::default(),
        }))
    }

    /// Persist newly decoded dependency-snapshot `ParserDescr` `FirstTokens` metadata to `snap/parser-ft-*.bin`.
    pub(super) fn save_disk_cache(&self, lane_mode: bool) {
        if lane_mode || !self.disk_dirty {
            return;
        }
        let Some(path) = self.cache_path.as_ref() else {
            return;
        };
        let bytes = encode_disk_ft_cache(&self.cache_key, &self.disk_cache);
        if let Err(e) = crate::env::replace_parts(path, &[&bytes])
            && e.kind() != std::io::ErrorKind::NotFound
        {
            panic!("{}: {e}", path.display());
        }
    }

    fn is_extern_sorry_or_init<C: Core>(rt: &Rt<H<C>>, decl_name: Ref<'_, Name>) -> bool {
        if let Some(f) = rt.find_name(decl_name) {
            return rt.fns.is_extern(f)
                || rt.fns.quick_sorry_dep(f as usize).is_some()
                || rt.inits.contains_key(&f)
                || rt.uninitialized.contains_key(&f)
                || rt.host.imported_regular_inits.contains(&f);
        }
        false
    }

    fn all_dep_consts_visible<C: Core>(
        implemented_by: &NameSet,
        rt: &mut Rt<H<C>>,
        env_obj: Ref<'_>,
        consts: &[u32],
    ) -> R<bool> {
        for &idx in consts {
            let Some(lean_name) = super::env::check_visible_parser_dep_const_idx(rt, env_obj, idx)? else {
                return Ok(false);
            };
            let name_ref = lean_name.borrow();
            if implemented_by.contains(&NameRef(name_ref)) || Self::is_extern_sorry_or_init(rt, name_ref) {
                return Ok(false);
            }
        }
        Ok(true)
    }

    fn report_verify(&self) {
        if !self.verify && !self.log_stats {
            return;
        }
        let s = &self.stats;
        let compared = s.accepted_descr + s.accepted_parser;
        let fb_total = s.fb_rec_depth
            + s.fb_implemented_by
            + s.fb_extern_sorry_init
            + s.fb_visibility_or_type
            + s.fb_non_literal_descr
            + s.fb_eval_ft_none
            + s.fb_eval_const_err;
        eprintln!(
            "[verify-fast-parser] compared={compared} (descr={}, parser={}) mismatches={} | disk=(hits={}, refused_cat={}, refused_const={}) | fallbacks={fb_total} (implemented_by={}, extern_sorry_init={}, visibility_or_type={}, non_literal_descr={}, eval_ft_none={}, eval_const_err={}, rec_depth={})",
            s.accepted_descr,
            s.accepted_parser,
            s.mismatches,
            s.disk_hits,
            s.disk_refused_cat,
            s.disk_refused_const,
            s.fb_implemented_by,
            s.fb_extern_sorry_init,
            s.fb_visibility_or_type,
            s.fb_non_literal_descr,
            s.fb_eval_ft_none,
            s.fb_eval_const_err,
            s.fb_rec_depth,
        );
    }

    /// When `LEAP_VERIFY_FAST_PARSER=1`, compare an accepted fast-decoded entry's `(leading, first_tokens)`
    /// against Lean's `Lean.Parser.mkParserOfConstant` and panic on any disagreement.
    pub(super) fn verify_against_lean<C: Core>(
        &mut self,
        rt: &mut Rt<H<C>>,
        import_ctx: Ref<'_>,
        categories: Ref<'_, PhmNode<Name, ParserCategory>>,
        decl_name: Ref<'_, Name>,
        decoded: &DecodedParser,
    ) -> R<()> {
        if !self.verify {
            return Ok(());
        }
        if decoded.used_eval_const {
            self.stats.accepted_parser += 1;
        } else {
            self.stats.accepted_descr += 1;
        }
        let mk_parser = rt
            .find_str("Lean.Parser.mkParserOfConstant")
            .ok_or_else(|| Trap("missing Lean.Parser.mkParserOfConstant".into()))?;
        let out = rt.call_objs(
            mk_parser,
            vec![
                categories.to_owned().erase(),
                decl_name.to_owned().erase(),
                import_ctx.to_owned(),
                Obj::scalar(0),
            ],
        )?;
        let pair = super::env::est_value_obj_pub(rt, out, "LEAP_VERIFY_FAST_PARSER")?;
        let lean_leading = pair.borrow().field(0).unbox() != 0;
        let lean_parser = pair.borrow().field(1);
        let lean_ft = lean_parser
            .field(0)
            .field(2)
            .downcast::<FirstTokens>()
            .ok()
            .and_then(Ft::from_lean);
        if decoded.leading != lean_leading || decoded.first_tokens != lean_ft {
            self.stats.mismatches += 1;
            panic!(
                "LEAP_VERIFY_FAST_PARSER mismatch for {}: fast=(leading={}, ft={:?}) vs lean=(leading={}, ft={:?})",
                lean_rt::name::to_string(decl_name),
                decoded.leading,
                decoded.first_tokens,
                lean_leading,
                lean_ft,
            );
        }
        Ok(())
    }

    fn build_lazy_parser(&self, decl_name: Ref<'_, Name>, ft: &Ft) -> Obj {
        let name_obj = decl_name.to_owned().erase();
        let collect_tokens = Obj::closure_of(self.lazy_collect_tokens_fn, 2, vec![name_obj.clone()]);
        let collect_kinds = Obj::closure_of(self.lazy_collect_kinds_fn, 2, vec![name_obj.clone()]);
        let info = Obj::ctor(0, [collect_tokens, collect_kinds, ft.to_lean().erase()], 0);
        let fn_obj = Obj::closure_of(self.lazy_parser_fn, 3, vec![name_obj]);
        Obj::ctor(0, [info, fn_obj], 0)
    }

    /// Try to decode an `OLeanEntry.parser` constant `decl_name` directly from the engine environment.
    /// Returns `Ok(None)` when the constant is non-literal, overridden, or would error so the caller
    /// falls back to Lean's `ParserExtension.OLeanEntry.toEntry`.
    pub(super) fn try_decode_const<C: Core>(
        &mut self,
        rt: &mut Rt<H<C>>,
        env_obj: Ref<'_>,
        categories: Ref<'_, PhmNode<Name, ParserCategory>>,
        decl_name: Ref<'_, Name>,
        rec_depth: u8,
    ) -> R<Option<DecodedParser>> {
        let mut req_cats = SmallVec::new();
        let mut req_consts = SmallVec::new();
        let mut all_in_dep_set = true;
        let mut touched_eval_const = false;
        self.try_decode_const_inner(
            rt,
            env_obj,
            categories,
            decl_name,
            rec_depth,
            &mut req_cats,
            &mut req_consts,
            &mut all_in_dep_set,
            &mut touched_eval_const,
        )
    }

    #[allow(clippy::too_many_arguments)]
    fn try_decode_const_inner<C: Core>(
        &mut self,
        rt: &mut Rt<H<C>>,
        env_obj: Ref<'_>,
        categories: Ref<'_, PhmNode<Name, ParserCategory>>,
        decl_name: Ref<'_, Name>,
        rec_depth: u8,
        req_cats: &mut SmallVec<[EncodedName; 2]>,
        req_consts: &mut SmallVec<[u32; 2]>,
        all_in_dep_set: &mut bool,
        touched_eval_const: &mut bool,
    ) -> R<Option<DecodedParser>> {
        let top = self.verify && rec_depth == MAX_PARSER_REC;
        if rec_depth == 0 {
            if top { self.stats.fb_rec_depth += 1; }
            return Ok(None);
        }
        if let Some(cached) = self.decoded_cache.get(&NameRef(decl_name)) {
            for cat in &cached.required_cats {
                push_req_cat(req_cats, cat.clone());
            }
            for &dep_idx in &cached.required_consts {
                push_req_const(req_consts, dep_idx);
            }
            if !cached.all_in_dep_set {
                *all_in_dep_set = false;
            }
            if cached.used_eval_const {
                *touched_eval_const = true;
            }
            return Ok(Some(DecodedParser {
                leading: cached.leading,
                first_tokens: cached.ft.clone(),
                parser: cached.parser.clone(),
                used_eval_const: cached.used_eval_const,
            }));
        }
        if self.implemented_by.contains(&NameRef(decl_name)) {
            if top { self.stats.fb_implemented_by += 1; }
            return Ok(None);
        }
        if Self::is_extern_sorry_or_init(rt, decl_name) {
            if top { self.stats.fb_extern_sorry_init += 1; }
            return Ok(None);
        }
        if !self.disk_cache.is_empty()
            && let Some(const_idx) = super::env::check_visible_parser_dep_const(rt, env_obj, decl_name)?
            && let Some(entry) = resolve_disk_ft_entry(
                &self.disk_cache,
                const_idx,
                &mut self.stats,
                |cats| cats_present_in(categories, cats, &mut self.cat_names),
                |consts| Self::all_dep_consts_visible(&self.implemented_by, rt, env_obj, consts),
            )?
        {
            for cat in &entry.required_cats {
                push_req_cat(req_cats, cat.clone());
            }
            push_req_const(req_consts, const_idx);
            for &dep_idx in &entry.required_consts {
                push_req_const(req_consts, dep_idx);
            }
            let mut cached_consts = entry.required_consts;
            push_req_const(&mut cached_consts, const_idx);
            let parser = self.build_lazy_parser(decl_name, &entry.ft);
            self.decoded_cache.insert(
                NameKey::of(decl_name),
                DecodedCacheEntry {
                    leading: entry.leading,
                    ft: Some(entry.ft.clone()),
                    parser: parser.clone(),
                    used_eval_const: false,
                    required_cats: entry.required_cats,
                    required_consts: cached_consts,
                    all_in_dep_set: true,
                },
            );
            return Ok(Some(DecodedParser {
                leading: entry.leading,
                first_tokens: Some(entry.ft),
                parser,
                used_eval_const: false,
            }));
        }
        enum ConstKind {
            Descr { leading: bool, descr: DescrExpr },
            Parser { leading: bool },
            NonLiteralDescr,
        }
        let Some((kind, dep_idx)) = super::env::with_visible_parser_const(rt, env_obj, decl_name, |st, env, ci| {
            if !ci.lparams.is_empty() || ci.unsafe_ {
                return None;
            }
            let E::Const(ty_c, ty_lvls) = st.ex.get(self.ids.strip_mdata(st, ci.ty)) else {
                return None;
            };
            if ty_lvls.0 != 0 {
                return None;
            }
            if Some(ty_c) == self.ids.parser_descr || Some(ty_c) == self.ids.trailing_parser_descr {
                let leading = Some(ty_c) == self.ids.parser_descr;
                let Kind::Def { value, partial: false, .. } = &ci.kind else { return Some(ConstKind::NonLiteralDescr) };
                match self.ids.extract_descr(st, env, *value, 256) {
                    Some(descr) => Some(ConstKind::Descr { leading, descr }),
                    None => Some(ConstKind::NonLiteralDescr),
                }
            } else if Some(ty_c) == self.ids.parser_ty || Some(ty_c) == self.ids.trailing_parser_ty {
                Some(ConstKind::Parser { leading: Some(ty_c) == self.ids.parser_ty })
            } else {
                None
            }
        })? else {
            if top { self.stats.fb_visibility_or_type += 1; }
            return Ok(None);
        };
        let mut local_cats: SmallVec<[EncodedName; 2]> = SmallVec::new();
        let mut local_consts: SmallVec<[u32; 2]> = SmallVec::new();
        let mut local_all_in_dep_set = dep_idx.is_some();
        let mut local_eval_const = false;
        let decoded = match kind {
            ConstKind::NonLiteralDescr => {
                if top { self.stats.fb_non_literal_descr += 1; }
                return Ok(None);
            }
            ConstKind::Descr { leading, descr } => {
                let Some(ft) = self.eval_first_tokens(
                    rt,
                    env_obj,
                    categories,
                    descr,
                    rec_depth,
                    &mut local_cats,
                    &mut local_consts,
                    &mut local_all_in_dep_set,
                    &mut local_eval_const,
                )? else {
                    if top { self.stats.fb_eval_ft_none += 1; }
                    return Ok(None);
                };
                if let Some(const_idx) = dep_idx
                    && local_all_in_dep_set
                    && !local_eval_const
                    && self.cache_path.is_some()
                {
                    let mut entry_consts = local_consts.clone();
                    entry_consts.retain(|idx| *idx != const_idx);
                    self.disk_cache.insert(
                        const_idx,
                        DiskFtEntry {
                            leading,
                            ft: ft.clone(),
                            required_cats: local_cats.clone(),
                            required_consts: entry_consts,
                        },
                    );
                    self.disk_dirty = true;
                }
                let parser = self.build_lazy_parser(decl_name, &ft);
                // The lazy `Parser` object only captures `decl_name` and pure `FirstTokens`, so it is
                // always immutable regardless of whether a nested `ParserDescr.parser` touched `eval_const_at`.
                DecodedParser {
                    leading,
                    first_tokens: Some(ft),
                    parser,
                    used_eval_const: false,
                }
            }
            ConstKind::Parser { leading } => {
                local_eval_const = true;
                let out = super::env::eval_const_at(rt, env_obj, decl_name)?;
                if out.borrow().obj_tag() != 1 {
                    if top { self.stats.fb_eval_const_err += 1; }
                    return Ok(None);
                }
                let parser = out.borrow().field(0).to_owned();
                let ft = parser
                    .borrow()
                    .field(0)
                    .field(2)
                    .downcast::<FirstTokens>()
                    .ok()
                    .and_then(Ft::from_lean);
                DecodedParser {
                    leading,
                    first_tokens: ft,
                    parser,
                    used_eval_const: true,
                }
            }
        };
        if let Some(const_idx) = dep_idx {
            push_req_const(&mut local_consts, const_idx);
        }
        if local_eval_const {
            *touched_eval_const = true;
        }
        if !local_all_in_dep_set {
            *all_in_dep_set = false;
        }
        for cat in &local_cats {
            push_req_cat(req_cats, cat.clone());
        }
        for &idx in &local_consts {
            push_req_const(req_consts, idx);
        }
        // Categories are append-only during an import fold, so a successfully compiled parser
        // remains valid for any later `ParserDescr.parser` reference to the same constant.
        self.decoded_cache.insert(
            NameKey::of(decl_name),
            DecodedCacheEntry {
                leading: decoded.leading,
                ft: decoded.first_tokens.clone(),
                parser: decoded.parser.clone(),
                used_eval_const: local_eval_const,
                required_cats: local_cats,
                required_consts: local_consts,
                all_in_dep_set: local_all_in_dep_set,
            },
        );
        Ok(Some(decoded))
    }

    /// Resolve the `FirstTokens` of a direct `E::Const(c, [])` reference to another `ParserDescr`
    /// constant (such as `syntax foo := ...` helpers like `optConfig` or `binderIdent`), caching
    /// by native `Name` so shared helpers are only decoded once across the entire import fold.
    #[allow(clippy::too_many_arguments)]
    fn try_decode_descr_const_ft<C: Core>(
        &mut self,
        rt: &mut Rt<H<C>>,
        env_obj: Ref<'_>,
        categories: Ref<'_, PhmNode<Name, ParserCategory>>,
        native_c: NativeName,
        rec_depth: u8,
        req_cats: &mut SmallVec<[EncodedName; 2]>,
        req_consts: &mut SmallVec<[u32; 2]>,
        all_in_dep_set: &mut bool,
        touched_eval_const: &mut bool,
    ) -> R<Option<Ft>> {
        if rec_depth == 0 {
            return Ok(None);
        }
        if let Some(cached) = self.descr_ft_cache.get(&native_c) {
            for cat in &cached.required_cats {
                push_req_cat(req_cats, cat.clone());
            }
            for &dep_idx in &cached.required_consts {
                push_req_const(req_consts, dep_idx);
            }
            if !cached.all_in_dep_set {
                *all_in_dep_set = false;
            }
            return Ok(Some(cached.ft.clone()));
        }
        let name_obj = super::syntax::lean_name_owned(&mut rt.host, native_c);
        let decl_name = name_obj.borrow();
        if self.implemented_by.contains(&NameRef(decl_name)) || Self::is_extern_sorry_or_init(rt, decl_name) {
            return Ok(None);
        }
        let Some((descr, dep_idx)) = super::env::with_visible_parser_const(rt, env_obj, decl_name, |st, env, ci| {
            if !ci.lparams.is_empty() || ci.unsafe_ {
                return None;
            }
            let E::Const(ty_c, ty_lvls) = st.ex.get(self.ids.strip_mdata(st, ci.ty)) else {
                return None;
            };
            if ty_lvls.0 != 0 {
                return None;
            }
            if Some(ty_c) != self.ids.parser_descr && Some(ty_c) != self.ids.trailing_parser_descr {
                return None;
            }
            let Kind::Def { value, partial: false, .. } = &ci.kind else { return None };
            self.ids.extract_descr(st, env, *value, 256)
        })? else {
            return Ok(None);
        };
        let mut local_cats: SmallVec<[EncodedName; 2]> = SmallVec::new();
        let mut local_consts: SmallVec<[u32; 2]> = SmallVec::new();
        let mut local_all_in_dep_set = dep_idx.is_some();
        let mut local_eval_const = false;
        let Some(ft) = self.eval_first_tokens(
            rt,
            env_obj,
            categories,
            descr,
            rec_depth - 1,
            &mut local_cats,
            &mut local_consts,
            &mut local_all_in_dep_set,
            &mut local_eval_const,
        )? else {
            return Ok(None);
        };
        if let Some(const_idx) = dep_idx {
            push_req_const(&mut local_consts, const_idx);
        }
        if local_eval_const {
            *touched_eval_const = true;
        }
        if !local_all_in_dep_set {
            *all_in_dep_set = false;
        }
        for cat in &local_cats {
            push_req_cat(req_cats, cat.clone());
        }
        for &idx in &local_consts {
            push_req_const(req_consts, idx);
        }
        if !local_eval_const {
            self.descr_ft_cache.insert(
                native_c,
                DescrFtCacheEntry {
                    ft: ft.clone(),
                    required_cats: local_cats,
                    required_consts: local_consts,
                    all_in_dep_set: local_all_in_dep_set,
                },
            );
        }
        Ok(Some(ft))
    }

    #[allow(clippy::too_many_arguments)]
    fn eval_first_tokens<C: Core>(
        &mut self,
        rt: &mut Rt<H<C>>,
        env_obj: Ref<'_>,
        categories: Ref<'_, PhmNode<Name, ParserCategory>>,
        descr: DescrExpr,
        rec_depth: u8,
        req_cats: &mut SmallVec<[EncodedName; 2]>,
        req_consts: &mut SmallVec<[u32; 2]>,
        all_in_dep_set: &mut bool,
        touched_eval_const: &mut bool,
    ) -> R<Option<Ft>> {
        let ft = match descr {
            DescrExpr::Const(n) => {
                let Some(ft) = self.const_first.get(&NameRef(n.borrow())) else { return Ok(None) };
                ft.clone()
            }
            DescrExpr::Unary(n, d) => {
                let Some(rule) = self.unary_rules.get(&NameRef(n.borrow())).cloned() else { return Ok(None) };
                let Some(inner) = self.eval_first_tokens(
                    rt,
                    env_obj,
                    categories,
                    *d,
                    rec_depth,
                    req_cats,
                    req_consts,
                    all_in_dep_set,
                    touched_eval_const,
                )? else {
                    return Ok(None);
                };
                rule.apply(inner)
            }
            DescrExpr::Binary(n, d1, d2) => {
                let Some(&rule) = self.binary_rules.get(&NameRef(n.borrow())) else { return Ok(None) };
                let Some(ft1) = self.eval_first_tokens(
                    rt,
                    env_obj,
                    categories,
                    *d1,
                    rec_depth,
                    req_cats,
                    req_consts,
                    all_in_dep_set,
                    touched_eval_const,
                )? else {
                    return Ok(None);
                };
                let Some(ft2) = self.eval_first_tokens(
                    rt,
                    env_obj,
                    categories,
                    *d2,
                    rec_depth,
                    req_cats,
                    req_consts,
                    all_in_dep_set,
                    touched_eval_const,
                )? else {
                    return Ok(None);
                };
                rule.apply(ft1, ft2)
            }
            DescrExpr::Node(d) | DescrExpr::TrailingNode(d) => {
                let Some(inner) = self.eval_first_tokens(
                    rt,
                    env_obj,
                    categories,
                    *d,
                    rec_depth,
                    req_cats,
                    req_consts,
                    all_in_dep_set,
                    touched_eval_const,
                )? else {
                    return Ok(None);
                };
                inner
            }
            DescrExpr::NodeWithAntiquot(d) => {
                let Some(inner) = self.eval_first_tokens(
                    rt,
                    env_obj,
                    categories,
                    *d,
                    rec_depth,
                    req_cats,
                    req_consts,
                    all_in_dep_set,
                    touched_eval_const,
                )? else {
                    return Ok(None);
                };
                Ft::single("$").merge(inner)
            }
            DescrExpr::SepBy { one, p, sep, psep } => {
                let Some(ftp) = self.eval_first_tokens(
                    rt,
                    env_obj,
                    categories,
                    *p,
                    rec_depth,
                    req_cats,
                    req_consts,
                    all_in_dep_set,
                    touched_eval_const,
                )? else {
                    return Ok(None);
                };
                let Some(_) = self.eval_first_tokens(
                    rt,
                    env_obj,
                    categories,
                    *psep,
                    rec_depth,
                    req_cats,
                    req_consts,
                    all_in_dep_set,
                    touched_eval_const,
                )? else {
                    return Ok(None);
                };
                if one {
                    let sep_str = sep.as_deref().unwrap_or("");
                    let suffix = format!("{}*", trim_lean_whitespace(sep_str));
                    ftp.with_antiquot_splice(&suffix)
                } else {
                    Ft::Unknown
                }
            }
            DescrExpr::Symbol(tk) => Ft::single(trim_lean_whitespace(&tk)),
            DescrExpr::NonReservedSymbol(tk, inc) => {
                let trimmed = trim_lean_whitespace(&tk);
                if inc {
                    Ft::pair(trimmed, "ident")
                } else {
                    Ft::single(trimmed)
                }
            }
            DescrExpr::UnicodeSymbol(tk, ascii) => {
                Ft::pair(trim_lean_whitespace(&tk), trim_lean_whitespace(&ascii))
            }
            DescrExpr::Parser(sub_name) => {
                let Some(sub) = self.try_decode_const_inner(
                    rt,
                    env_obj,
                    categories,
                    sub_name.borrow(),
                    rec_depth - 1,
                    req_cats,
                    req_consts,
                    all_in_dep_set,
                    touched_eval_const,
                )? else {
                    return Ok(None);
                };
                let Some(ft) = sub.first_tokens else { return Ok(None) };
                ft
            }
            DescrExpr::DescrConst(native_c) => {
                let Some(ft) = self.try_decode_descr_const_ft(
                    rt,
                    env_obj,
                    categories,
                    native_c,
                    rec_depth,
                    req_cats,
                    req_consts,
                    all_in_dep_set,
                    touched_eval_const,
                )? else {
                    return Ok(None);
                };
                ft
            }
            DescrExpr::Cat(cat_name) => {
                let h = lean_rt::name::hash(cat_name.borrow());
                let exists = phm::phm_find(categories, h, |k| {
                    Ok::<_, Infallible>(lean_rt::name::eq(cat_name.borrow(), k))
                })
                .unwrap()
                .is_some();
                if !exists {
                    return Ok(None);
                }
                if let Some(enc) = encode_lean_name(cat_name.borrow()) {
                    push_req_cat(req_cats, enc);
                } else {
                    *all_in_dep_set = false;
                }
                Ft::Unknown
            }
        };
        Ok(Some(ft))
    }
}

impl Drop for FastParserDecoder {
    fn drop(&mut self) {
        self.report_verify();
    }
}

fn force_lazy_parser<C: Core>(
    rt: &mut Rt<H<C>>,
    decl_name: Ref<'_, Name>,
    env_opts: Option<(Ref<'_>, Ref<'_>)>,
) -> R<Obj> {
    let aliases_ref = lean_rt::calls::parser_aliases_ref(rt)?;
    let aliases_addr = aliases_ref.borrow().get_owned().borrow().addr();
    if rt.host.exts.lazy_compiled_parsers.0 == aliases_addr {
        if let Some(cached) = rt.host.exts.lazy_compiled_parsers.1.get(&NameRef(decl_name)) {
            return Ok(cached.clone().into_obj());
        }
    } else {
        rt.host.exts.lazy_compiled_parsers.0 = aliases_addr;
        rt.host.exts.lazy_compiled_parsers.1.clear();
    }
    let (env, opts) = match env_opts {
        Some((e, o)) => (e.to_owned(), o.to_owned()),
        None => {
            let module = rt.elab().module;
            (
                super::env::environment(rt, module)?.into_obj(),
                super::options::header(rt)?.erase(),
            )
        }
    };
    let categories = super::env::get_parser_categories(rt, env.borrow())?;
    let mk_parser = rt
        .find_str("Lean.Parser.mkParserOfConstant")
        .ok_or_else(|| Trap("missing Lean.Parser.mkParserOfConstant".into()))?;
    let import_ctx = Obj::ctor(0, [env, opts], 0);
    let out = rt.call_objs(
        mk_parser,
        vec![categories, decl_name.to_owned().erase(), import_ctx, Obj::scalar(0)],
    )?;
    let pair = super::env::est_value_obj_pub(rt, out, "lazy parser compilation")?;
    let real_parser = pair.borrow().field(1).to_owned();
    rt.host.exts.lazy_compiled_parsers.1.insert(NameKey::of(decl_name), State::from(real_parser.clone()));
    Ok(real_parser)
}

lean_rt::prim! {
    /// `leap.parser.lazyFn`: force an on-demand imported `ParserDescr` and run its `ParserFn`.
    fn lazy_parser_fn[C: Core](rt: H<C>, decl_name: Obj, ctx: Obj, st: Obj) -> Obj {
        let decl_name_ref = decl_name.borrow().downcast::<Name>().map_err(Trap)?;
        // `ParserContext` is a 1-field newtype over `ParserContextCore`, whose field 1 is
        // `ParserModuleContext` (`field(0) = env`, `field(1) = options`).
        let mod_ctx = ctx.borrow().field(1);
        let real_parser = force_lazy_parser(rt, decl_name_ref, Some((mod_ctx.field(0), mod_ctx.field(1))))?;
        let real_fn = real_parser.borrow().field(1).to_owned();
        rt.apply_obj(real_fn, [ctx, st])
    }
}

lean_rt::prim! {
    /// `leap.parser.lazyCollectTokens`: force an on-demand imported `ParserDescr` and run `info.collectTokens`.
    fn lazy_collect_tokens[C: Core](rt: H<C>, decl_name: Obj, tks: Obj) -> Obj {
        let decl_name_ref = decl_name.borrow().downcast::<Name>().map_err(Trap)?;
        let real_parser = force_lazy_parser(rt, decl_name_ref, None)?;
        let collect = real_parser.borrow().field(0).field(0).to_owned();
        rt.apply_obj(collect, [tks])
    }
}

lean_rt::prim! {
    /// `leap.parser.lazyCollectKinds`: force an on-demand imported `ParserDescr` and run `info.collectKinds`.
    fn lazy_collect_kinds[C: Core](rt: H<C>, decl_name: Obj, ks: Obj) -> Obj {
        let decl_name_ref = decl_name.borrow().downcast::<Name>().map_err(Trap)?;
        let real_parser = force_lazy_parser(rt, decl_name_ref, None)?;
        let collect = real_parser.borrow().field(0).field(1).to_owned();
        rt.apply_obj(collect, [ks])
    }
}

pub(super) const MAX_PARSER_REC: u8 = 32;

/// Direct `scoped_state` entry point for `Lean.Parser.parserExtension` on an untyped `Obj` accumulator and borrowed
/// `Entry` (or `OLeanEntry` with tag < 3, which shares identical layout).
/// Fast direct `ParserExtension.addEntryImpl` on a typed `ParserExtensionState` during import folding,
/// skipping repeated `ParserExtensionState` shape validation and skipping already-validated persistent
/// duplicate token/kind entries before running `ParserExtensionEntry::shape`.
pub(super) fn add_parser_entry_typed<C: Core>(
    rt: &mut Rt<H<C>>,
    add: &Obj,
    state: Obj<ParserExtensionState>,
    entry: Ref<'_>,
    seen: &mut SeenParserEntries,
) -> R<Obj<ParserExtensionState>> {
    if !entry.is_scalar() && entry.num_objs() == 1 {
        let tag = entry.obj_tag();
        let payload = entry.field(0);
        if payload.is_persistent() {
            if tag == 0 && seen.token_addrs.contains(&payload.addr()) {
                return Ok(state);
            }
            if tag == 1 && seen.kind_addrs.contains(&payload.addr()) {
                return Ok(state);
            }
        }
    }
    let typed_entry = entry.downcast::<ParserExtensionEntry>().map_err(Trap)?;
    match add_entry_core(state, typed_entry, Some(seen))? {
        Ok(next) => Ok(next),
        Err(state) => {
            let next_raw: Obj = rt.apply_obj(add.clone(), [state.erase(), entry.to_owned()])?;
            next_raw.downcast::<ParserExtensionState>().map_err(Trap)
        }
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
    rt.over_typed("leap.parser.lazyFn", lazy_parser_fn::<C>());
    rt.over_typed("leap.parser.lazyCollectTokens", lazy_collect_tokens::<C>());
    rt.over_typed("leap.parser.lazyCollectKinds", lazy_collect_kinds::<C>());
}


#[cfg(test)]
mod tests {
    use super::*;
    use crate::elab::lean_meta::terms::queries::{name_set_insert_obj, name_tree_insert};
    use lean_rt::view::Opt;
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
            let mut seen = SeenParserEntries::default();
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

    #[test]
    fn descr_extractor_covers_all_constructors_and_literals() {
        use crate::env::{Block, Const, Env, Hints, Kind, Store};
        use crate::level::Levels;

        let mut st = Store::empty();
        let mut env = Env::new(Vec::new());
        let c = |st: &mut Store, s: &str| {
            let n = st.names.of(s);
            st.mk(E::Const(n, Levels(0)))
        };
        let app = |st: &mut Store, f: Expr, args: &[Expr]| {
            args.iter().fold(f, |acc, &a| st.mk(E::App(acc, a)))
        };
        let lit_str = |st: &mut Store, s: &str| {
            let id = st.ex.strs.intern(s.into());
            st.mk(E::Str(id))
        };
        let lit_nat = |st: &mut Store, n: u64| st.mk(E::Nat(n));

        let nat_ty = c(&mut st, "Nat");

        // Build names using anonymous, mkStr1, mkStr2, mkStr, str, and num.
        let mk_str1 = c(&mut st, "Lean.Name.mkStr1");
        let mk_str2 = c(&mut st, "Lean.Name.mkStr2");
        let mk_str = c(&mut st, "Lean.Name.mkStr");
        let name_num = c(&mut st, "Lean.Name.num");
        let s_andthen = lit_str(&mut st, "andthen");
        let n_andthen = app(&mut st, mk_str1, &[s_andthen]);
        let s_a = lit_str(&mut st, "A");
        let s_b = lit_str(&mut st, "B");
        let n_ab = app(&mut st, mk_str2, &[s_a, s_b]);
        let s_c = lit_str(&mut st, "C");
        let n_abc = app(&mut st, mk_str, &[n_ab, s_c]);
        let lit_1 = lit_nat(&mut st, 1);
        let n_abc1 = app(&mut st, name_num, &[n_abc, lit_1]);

        // Build OfNat.ofNat Nat 65 dummyInst.
        let of_nat = c(&mut st, "OfNat.ofNat");
        let dummy_inst = c(&mut st, "instOfNatNat");
        let lit_65 = lit_nat(&mut st, 65);
        let nat_65 = app(&mut st, of_nat, &[nat_ty, lit_65, dummy_inst]);
        let prec_expr = lit_nat(&mut st, 1024);
        let b_true = c(&mut st, "Bool.true");
        let b_false = c(&mut st, "Bool.false");

        let d_sym = {
            let f = c(&mut st, "Lean.ParserDescr.symbol");
            let s = lit_str(&mut st, "+");
            app(&mut st, f, &[s])
        };
        let d_nonres = {
            let f = c(&mut st, "Lean.ParserDescr.nonReservedSymbol");
            let s = lit_str(&mut st, "foo");
            app(&mut st, f, &[s, b_true])
        };
        let d_uni = {
            let f = c(&mut st, "Lean.ParserDescr.unicodeSymbol");
            let s1 = lit_str(&mut st, "→");
            let s2 = lit_str(&mut st, "->");
            app(&mut st, f, &[s1, s2, b_false])
        };
        let d_const = {
            let f = c(&mut st, "Lean.ParserDescr.const");
            let s = lit_str(&mut st, "ppSpace");
            let n = app(&mut st, mk_str1, &[s]);
            app(&mut st, f, &[n])
        };
        let d_cat = {
            let f = c(&mut st, "Lean.ParserDescr.cat");
            let s = lit_str(&mut st, "term");
            let n = app(&mut st, mk_str1, &[s]);
            app(&mut st, f, &[n, nat_65])
        };
        let d_parser = {
            let f = c(&mut st, "Lean.ParserDescr.parser");
            app(&mut st, f, &[n_abc1])
        };
        let d_unary = {
            let f = c(&mut st, "Lean.ParserDescr.unary");
            let s = lit_str(&mut st, "group");
            let n = app(&mut st, mk_str1, &[s]);
            app(&mut st, f, &[n, d_sym])
        };
        let d_binary = {
            let f = c(&mut st, "Lean.ParserDescr.binary");
            app(&mut st, f, &[n_andthen, d_unary, d_cat])
        };
        let d_sep = {
            let f = c(&mut st, "Lean.ParserDescr.sepBy1");
            let sep = lit_str(&mut st, ",");
            app(&mut st, f, &[d_nonres, sep, d_uni, b_true])
        };
        let d_nwa = {
            let f = c(&mut st, "Lean.ParserDescr.nodeWithAntiquot");
            let nm = lit_str(&mut st, "myNode");
            app(&mut st, f, &[nm, n_ab, d_sep])
        };
        let d_trailing = {
            let f = c(&mut st, "Lean.ParserDescr.trailingNode");
            app(&mut st, f, &[n_abc, prec_expr, nat_65, d_parser])
        };
        let d_node = {
            let f = c(&mut st, "Lean.ParserDescr.node");
            let pair = {
                let b = c(&mut st, "Lean.ParserDescr.binary");
                app(&mut st, b, &[n_andthen, d_binary, d_nwa])
            };
            let triple = {
                let b = c(&mut st, "Lean.ParserDescr.binary");
                let rhs = {
                    let b2 = c(&mut st, "Lean.ParserDescr.binary");
                    app(&mut st, b2, &[n_andthen, d_const, d_trailing])
                };
                app(&mut st, b, &[n_andthen, pair, rhs])
            };
            app(&mut st, f, &[n_ab, prec_expr, triple])
        };

        // Ensure DescrIds picks up all names seeded above.
        let _ = st.names.of("Lean.ParserDescr");
        let _ = st.names.of("Lean.TrailingParserDescr");
        let ids = DescrIds::from_names(&st.names);
        let parsed = ids.extract_descr(&st, &env, d_node, 64).expect("extract full descr tree");
        assert!(matches!(parsed, DescrExpr::Node(_)), "expected Node");
        // Bare constant references (e.g., `syntax optConfig := ...`) extract as `DescrConst`.
        let helper_ref = c(&mut st, "Lean.Parser.Tactic.optConfig");
        assert!(matches!(ids.extract_descr(&st, &env, helper_ref, 64), Some(DescrExpr::DescrConst(_))));
        // Non-literal expression (unknown function call) must return None for safe fallback.
        let unknown_fn = c(&mut st, "MyUser.dynamicParserDescr");
        let call = app(&mut st, unknown_fn, &[d_sym]);
        assert!(ids.extract_descr(&st, &env, call, 64).is_none());
    }

    #[test]
    fn first_tokens_combinator_rules_and_roundtrip() {
        assert_eq!(trim_lean_whitespace("  + \t\n"), "+");
        assert_eq!(Ft::Epsilon.seq(Ft::single("a")), Ft::single("a"));
        assert_eq!(Ft::single("a").seq(Ft::single("b")), Ft::single("a"));
        assert_eq!(Ft::single("a").seq(Ft::Unknown), Ft::single("a"));
        assert_eq!(
            Ft::single("a").to_optional().seq(Ft::single("b")),
            Ft::pair("a", "b")
        );
        assert_eq!(Ft::single("a").to_optional().seq(Ft::Unknown), Ft::Unknown);
        assert_eq!(
            UnaryFt::Optional.apply(Ft::single("foo")),
            Ft::OptTokens(smallvec::smallvec!["$".to_owned(), "foo".to_owned()])
        );
        assert_eq!(
            UnaryFt::Optional.apply(Ft::Epsilon),
            Ft::OptTokens(smallvec::smallvec!["$".to_owned(), "?".to_owned()])
        );
        assert_eq!(UnaryFt::Optional.apply(Ft::Unknown), Ft::Unknown);
        assert_eq!(UnaryFt::Many1.apply(Ft::single("foo")), Ft::pair("$", "foo"));
        assert_eq!(UnaryFt::Many1.apply(Ft::Epsilon), Ft::pair("$", "*"));
        assert_eq!(UnaryFt::AlwaysUnknown.apply(Ft::single("foo")), Ft::Unknown);
        assert_eq!(
            UnaryFt::SeqLeft(Ft::single(";").to_optional()).apply(Ft::single("foo")),
            Ft::pair(";", "foo")
        );
        assert_eq!(BinaryFt::First.apply(Ft::single("a"), Ft::Unknown), Ft::single("a"));
        assert_eq!(BinaryFt::Second.apply(Ft::Unknown, Ft::single("b")), Ft::single("b"));
        // Round-trip every FirstTokens constructor through Lean's Obj<FirstTokens>.
        for ft in [
            Ft::Epsilon,
            Ft::Unknown,
            Ft::single("foo"),
            Ft::OptTokens(smallvec::smallvec!["$".to_owned(), "bar".to_owned()]),
        ] {
            let lean_ft = ft.to_lean();
            assert_eq!(Ft::from_lean(lean_ft.borrow()), Some(ft));
        }
    }

    #[test]
    fn disk_ft_cache_roundtrip_and_rejection() {
        let mut const_first = NameMap::default();
        const_first.insert(NameKey::of(Obj::<Name>::of_str("ident").borrow()), Ft::single("ident"));
        let mut unary_rules = NameMap::default();
        unary_rules.insert(NameKey::of(Obj::<Name>::of_str("optional").borrow()), UnaryFt::Optional);
        let mut binary_rules = NameMap::default();
        binary_rules.insert(NameKey::of(Obj::<Name>::of_str("andthen").borrow()), BinaryFt::Seq);
        let key = compute_disk_ft_cache_key(12345, &const_first, &unary_rules, &binary_rules);

        // Changing snapshot size or alias tables must change the cache key.
        assert_ne!(key, compute_disk_ft_cache_key(12346, &const_first, &unary_rules, &binary_rules));
        let mut const_first2 = const_first.clone();
        const_first2.insert(NameKey::of(Obj::<Name>::of_str("num").borrow()), Ft::single("num"));
        assert_ne!(key, compute_disk_ft_cache_key(12345, &const_first2, &unary_rules, &binary_rules));

        // Structured name encoding must distinguish dotted strings and numeric components losslessly.
        let priv_cat = lean_rt::name::mk_str(
            lean_rt::name::mk_num(lean_rt::name::mk_str(Obj::<Name>::anonymous_impl(), "_private"), 0),
            "my.cat",
        );
        let priv_enc = encode_lean_name(priv_cat.borrow()).expect("encode private cat");
        let priv_dec = decode_lean_name(&priv_enc);
        assert!(lean_rt::name::eq(priv_cat.borrow(), priv_dec.borrow()));

        let mut entries = FxHashMap::default();
        entries.insert(
            42,
            DiskFtEntry {
                leading: true,
                ft: Ft::pair("$", "foo"),
                required_cats: smallvec::smallvec![
                    encode_lean_name(Obj::<Name>::of_str("term").borrow()).unwrap(),
                    priv_enc,
                ],
                required_consts: smallvec::smallvec![7, 19],
            },
        );
        entries.insert(
            10,
            DiskFtEntry {
                leading: false,
                ft: Ft::OptTokens(smallvec::smallvec!["+".to_owned()]),
                required_cats: SmallVec::new(),
                required_consts: SmallVec::new(),
            },
        );
        entries.insert(
            99,
            DiskFtEntry {
                leading: true,
                ft: Ft::Epsilon,
                required_cats: SmallVec::new(),
                required_consts: smallvec::smallvec![3],
            },
        );
        entries.insert(
            100,
            DiskFtEntry {
                leading: false,
                ft: Ft::Unknown,
                required_cats: smallvec::smallvec![encode_lean_name(Obj::<Name>::of_str("command").borrow()).unwrap()],
                required_consts: SmallVec::new(),
            },
        );

        let raw = encode_disk_ft_cache(&key, &entries);
        let decoded = decode_disk_ft_cache(&raw, &key).expect("valid LPFT0001 round-trip");
        assert_eq!(decoded, entries);

        // Wrong key, tampered payload, bad magic, and truncated inputs must all be rejected.
        let mut wrong_key = key;
        wrong_key[0] ^= 1;
        assert!(decode_disk_ft_cache(&raw, &wrong_key).is_none());

        let mut tampered = raw.clone();
        *tampered.last_mut().unwrap() ^= 1;
        assert!(decode_disk_ft_cache(&tampered, &key).is_none());

        let mut bad_magic = raw.clone();
        bad_magic[7] = b'2';
        assert!(decode_disk_ft_cache(&bad_magic, &key).is_none());

        assert!(decode_disk_ft_cache(&raw[..raw.len() - 1], &key).is_none());

        // Re-hash a payload with an invalid `leading` flag (2) and confirm rejection.
        let mut bad_payload = raw[72..].to_vec();
        // First sorted entry is const_idx 10: 4 (count) + 4 (const_idx) = offset 8.
        assert!(bad_payload[8] <= 1);
        bad_payload[8] = 2;
        let bad_hash = blake3::hash(&bad_payload);
        let mut bad_flag = Vec::new();
        bad_flag.extend_from_slice(PARSER_FT_MAGIC);
        bad_flag.extend_from_slice(&key);
        bad_flag.extend_from_slice(bad_hash.as_bytes());
        bad_flag.extend_from_slice(&bad_payload);
        assert!(decode_disk_ft_cache(&bad_flag, &key).is_none());
    }

    #[test]
    fn seen_parser_entries_dedups_kinds_and_tokens() {
        let mut state = Obj::<ParserExtensionState>::new(
            Obj::<DataTrie<Str>>::leaf(Obj::none()),
            empty_phm(),
            empty_phm(),
        );
        let mut seen = SeenParserEntries::default();
        let tok_entry = Obj::<ParserExtensionEntry>::token(Obj::<Str>::string_of("my_tok"));
        let kind_name = Obj::<Name>::of_str("My.Syntax.Kind");
        let kind_entry = Obj::<ParserExtensionEntry>::kind(kind_name.clone());

        state = add_entry_core(state, tok_entry.borrow(), Some(&mut seen)).unwrap().ok().expect("insert token");
        state = add_entry_core(state, kind_entry.borrow(), Some(&mut seen)).unwrap().ok().expect("insert kind");
        let h = lean_rt::name::hash(kind_name.borrow());
        assert!(phm::phm_find(state.borrow().kinds(), h, |k| Ok::<_, Infallible>(lean_rt::name::eq(kind_name.borrow(), k))).unwrap().is_some());
        assert_eq!(trie_contains(state.borrow().tokens(), b"my_tok"), Some(true));

        // Re-inserting an equal token and an equal kind with a fresh `Name` allocation must keep
        // the `ParserExtensionState` root pointer identical (zero mutation / CoW).
        let state_addr = state.borrow().addr();
        let tok_dup = Obj::<ParserExtensionEntry>::token(Obj::<Str>::string_of("my_tok"));
        let kind_dup = Obj::<ParserExtensionEntry>::kind(Obj::<Name>::of_str("My.Syntax.Kind"));
        state = add_entry_core(state, tok_dup.borrow(), Some(&mut seen)).unwrap().ok().expect("dup token");
        assert_eq!(state.borrow().addr(), state_addr);
        state = add_entry_core(state, kind_dup.borrow(), Some(&mut seen)).unwrap().ok().expect("dup kind");
        assert_eq!(state.borrow().addr(), state_addr);
    }

    #[test]
    fn disk_ft_cache_refuses_missing_category_and_invisible_const() {
        let mut categories: Obj<PhmNode<Name, ParserCategory>> = empty_phm();
        let insert_cat = |cats: Obj<PhmNode<Name, ParserCategory>>, name: Obj<Name>| {
            let h = lean_rt::name::hash(name.borrow());
            let cat = Obj::<ParserCategory>::new(name.clone(), empty_phm(), empty_tables(), 0);
            phm::phm_insert(&mut NamePhmKeys, cats, h, 1, name, cat).unwrap()
        };

        let term_name = Obj::<Name>::of_str("term");
        let missing_name = Obj::<Name>::of_str("myRefusedCat");
        let priv_cat = lean_rt::name::mk_str(
            lean_rt::name::mk_num(lean_rt::name::mk_str(Obj::<Name>::anonymous_impl(), "_private"), 0),
            "my.cat",
        );

        let term_enc = encode_lean_name(term_name.borrow()).unwrap();
        let missing_enc = encode_lean_name(missing_name.borrow()).unwrap();
        let priv_enc = encode_lean_name(priv_cat.borrow()).unwrap();

        categories = insert_cat(categories, term_name);
        let mut cat_cache = FxHashMap::default();
        let mut disk_cache = FxHashMap::default();
        disk_cache.insert(
            10,
            DiskFtEntry {
                leading: true,
                ft: Ft::Epsilon,
                required_cats: smallvec::smallvec![term_enc.clone(), missing_enc.clone()],
                required_consts: smallvec::smallvec![77],
            },
        );
        disk_cache.insert(
            20,
            DiskFtEntry {
                leading: true,
                ft: Ft::Epsilon,
                required_cats: smallvec::smallvec![priv_enc.clone()],
                required_consts: SmallVec::new(),
            },
        );
        let mut stats = VerifyStats::default();

        // Cache miss: neither hit nor refused counter moves.
        let miss: Option<DiskFtEntry> = resolve_disk_ft_entry(
            &disk_cache,
            999,
            &mut stats,
            |cats| cats_present_in(categories.borrow(), cats, &mut cat_cache),
            |_| Ok::<_, Infallible>(true),
        )
        .unwrap();
        assert!(miss.is_none());
        assert_eq!((stats.disk_hits, stats.disk_refused_cat, stats.disk_refused_const), (0, 0, 0));

        // Present entry with a missing category: hit is attempted and refused on category check.
        let mut consts_called = false;
        let refused_cat = resolve_disk_ft_entry(
            &disk_cache,
            10,
            &mut stats,
            |cats| cats_present_in(categories.borrow(), cats, &mut cat_cache),
            |_| {
                consts_called = true;
                Ok::<_, Infallible>(true)
            },
        )
        .unwrap();
        assert!(refused_cat.is_none());
        assert!(!consts_called, "missing category must refuse before checking helper constants");
        assert_eq!((stats.disk_hits, stats.disk_refused_cat, stats.disk_refused_const), (0, 1, 0));

        // Present entry with a missing structured category (`_private.0.my.cat`).
        let refused_priv_cat = resolve_disk_ft_entry(
            &disk_cache,
            20,
            &mut stats,
            |cats| cats_present_in(categories.borrow(), cats, &mut cat_cache),
            |_| Ok::<_, Infallible>(true),
        )
        .unwrap();
        assert!(refused_priv_cat.is_none());
        assert_eq!((stats.disk_hits, stats.disk_refused_cat, stats.disk_refused_const), (0, 2, 0));

        // Once the category exists, an invisible required constant refuses the attempted hit.
        categories = insert_cat(categories, missing_name);
        let refused_const = resolve_disk_ft_entry(
            &disk_cache,
            10,
            &mut stats,
            |cats| cats_present_in(categories.borrow(), cats, &mut cat_cache),
            |consts| Ok::<_, Infallible>(consts != [77]),
        )
        .unwrap();
        assert!(refused_const.is_none());
        assert_eq!((stats.disk_hits, stats.disk_refused_cat, stats.disk_refused_const), (0, 2, 1));

        // When both categories and required constants pass, the hit is accepted.
        let accepted = resolve_disk_ft_entry(
            &disk_cache,
            10,
            &mut stats,
            |cats| cats_present_in(categories.borrow(), cats, &mut cat_cache),
            |consts| Ok::<_, Infallible>(consts == [77]),
        )
        .unwrap();
        assert!(accepted.is_some());
        assert_eq!((stats.disk_hits, stats.disk_refused_cat, stats.disk_refused_const), (1, 2, 1));

        // Adding the structured category lets entry 20 hit as well.
        categories = insert_cat(categories, priv_cat);
        let accepted_priv = resolve_disk_ft_entry(
            &disk_cache,
            20,
            &mut stats,
            |cats| cats_present_in(categories.borrow(), cats, &mut cat_cache),
            |_| Ok::<_, Infallible>(true),
        )
        .unwrap();
        assert!(accepted_priv.is_some());
        assert_eq!((stats.disk_hits, stats.disk_refused_cat, stats.disk_refused_const), (2, 2, 1));
    }
}
