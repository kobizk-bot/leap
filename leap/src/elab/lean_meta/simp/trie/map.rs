//! The simp trie root's `PersistentHashMap.alterAux` specialization.
#![forbid(unsafe_code)]
use super::*;
use lean_rt::views::{PhmEntry, PhmEntryMut, PhmEntryView, PhmNode, PhmNodeMut, PhmNodeView, MetaSimpEntryView, SimpOriginView, SimpOriginMut};
use crate::elab::lean_meta::phm::{self, Keys};
use std::convert::Infallible;

type Entry<K, V> = PhmEntry<K, V, PhmNode<K, V>>;

fn empty<K, V>() -> Obj<PhmNode<K, V>> {
    Obj::<PhmNode<K, V>>::entries(Obj::array_of((0..32).map(|_| Obj::<Entry<K, V>>::null())))
}

trait MapKey {
    type Key;
    fn eq_key(a: Ref<Self::Key>, b: Ref<Self::Key>) -> bool;
    fn hash_key(a: Ref<Self::Key>) -> u64;
}

impl<M: MapKey> Keys<M::Key> for M {
    type Error = Infallible;
    fn equal(&mut self, a: Ref<M::Key>, b: Ref<M::Key>) -> Result<bool, Infallible> { Ok(M::eq_key(a, b)) }
    fn hash(&mut self, a: Ref<M::Key>) -> Result<u64, Infallible> { Ok(M::hash_key(a)) }
}

struct DiscrKeyKey;
impl MapKey for DiscrKeyKey {
    type Key = lean::DiscrKey;
    fn eq_key(a: Ref<Self::Key>, b: Ref<Self::Key>) -> bool {
        key_eq_typed(a, b)
    }
    fn hash_key(a: Ref<Self::Key>) -> u64 {
        use lean_rt::name::mix_hash;
        use lean_rt::views::{DiscrKeyView, LiteralView};
        match a.view() {
            DiscrKeyView::Star => 7883,
            DiscrKeyView::Other => 2411,
            DiscrKeyView::Arrow => 17,
            DiscrKeyView::Lit(k) => mix_hash(1879, match k.field0().view() {
                LiteralView::NatVal(n) => n.val().to_u64_wrapping(),
                LiteralView::StrVal(s) => lean_rt::name::string_hash(s.val().bytes()),
            }),
            DiscrKeyView::Fvar(k) => mix_hash(3541, mix_hash(mix_hash(0, k.field0().hash()), k.field1().to_u64_wrapping())),
            DiscrKeyView::Const(k) => mix_hash(5237, mix_hash(k.field0().hash(), k.field1().to_u64_wrapping())),
            DiscrKeyView::Proj(k) => mix_hash(k.field2().to_u64_wrapping(), mix_hash(k.field0().hash(), k.field1().to_u64_wrapping())),
        }
    }
}

struct NameKey;
impl MapKey for NameKey {
    type Key = lean::Name;
    fn eq_key(a: Ref<Self::Key>, b: Ref<Self::Key>) -> bool { a.eq(b) }
    fn hash_key(a: Ref<Self::Key>) -> u64 { a.hash() }
}

struct OriginKey;
impl OriginKey {
    fn name(origin: Ref<lean::SimpOrigin>) -> Ref<lean::Name> {
        match origin.view() {
            SimpOriginView::Decl(v) => v.decl_name(),
            SimpOriginView::Fvar(v) => v.fvar_id(),
            SimpOriginView::Stx(v) => v.id_(),
            SimpOriginView::Other(v) => v.name(),
        }
    }
}
impl MapKey for OriginKey {
    type Key = lean::SimpOrigin;
    #[inline]
    fn eq_key(a: Ref<Self::Key>, b: Ref<Self::Key>) -> bool {
        if a.same(b) { return true; }
        match (a.view(), b.view()) {
            (SimpOriginView::Decl(a), SimpOriginView::Decl(b)) => a.inv() == b.inv() && a.decl_name().eq(b.decl_name()),
            (SimpOriginView::Decl(_), _) | (_, SimpOriginView::Decl(_)) => false,
            _ => Self::name(a).eq(Self::name(b)),
        }
    }
    fn hash_key(a: Ref<Self::Key>) -> u64 {
        let h = Self::name(a).hash();
        match a.view() {
            SimpOriginView::Decl(v) => lean_rt::name::mix_hash(h, if v.inv() == 0 { 13 } else { 11 }),
            _ => h,
        }
    }
}

/// Whether a simp set's `erased` PHashSet holds `origin`, as `PHashSet.contains` finds it.
pub(in crate::elab::lean_meta) fn origin_in(names: Ref<lean::PersistentHashMap<lean::SimpOrigin, Any>>, origin: Ref<lean::SimpOrigin>) -> bool {
    phm::phm_find(names, OriginKey::hash_key(origin), |k| Ok::<_, Infallible>(OriginKey::eq_key(k, origin)))
        .unwrap_or_else(|never| match never {}).is_some()
}

fn origin_quick_cmp(a: Ref<lean::SimpOrigin>, b: Ref<lean::SimpOrigin>) -> std::cmp::Ordering {
    match (a.view(), b.view()) {
        (SimpOriginView::Decl(a), SimpOriginView::Decl(b)) => {
            name_quick_cmp(a.decl_name(), b.decl_name()).then_with(|| a.inv().cmp(&b.inv()))
        }
        (SimpOriginView::Decl(_), _) => std::cmp::Ordering::Less,
        (_, SimpOriginView::Decl(_)) => std::cmp::Ordering::Greater,
        _ => name_quick_cmp(OriginKey::name(a), OriginKey::name(b)),
    }
}

/// Whether `DeclKeyedMap` `m` (`SimpLemmaNames`) contains `origin`, checking `added`, `removed`, then `imported`.
pub(in crate::elab::lean_meta) fn decl_keyed_origin_contains<C: Core>(
    rt: &mut Rt<H<C>>,
    m: Ref<lean::SimpLemmaNames>,
    origin: Ref<lean::SimpOrigin>,
) -> R<bool> {
    let h = OriginKey::hash_key(origin);
    if phm::phm_find(m.added(), h, |k| Ok::<_, Infallible>(OriginKey::eq_key(k, origin)))
        .unwrap_or_else(|never| match never {})
        .is_some()
    {
        return Ok(true);
    }
    if phm::phm_find(m.removed(), h, |k| Ok::<_, Infallible>(OriginKey::eq_key(k, origin)))
        .unwrap_or_else(|never| match never {})
        .is_some()
    {
        return Ok(false);
    }
    let imp = m.imported();
    if phm::phm_find(imp.foreign(), h, |k| Ok::<_, Infallible>(OriginKey::eq_key(k, origin)))
        .unwrap_or_else(|never| match never {})
        .is_some()
    {
        return Ok(true);
    }
    let owned = imp.owned_keys();
    if owned.is_empty() {
        return Ok(false);
    }
    let Some(i) = super::super::super::env::imported_consts_mod_idx_of(rt, imp.consts(), OriginKey::name(origin))? else {
        return Ok(false);
    };
    let Some(ks) = owned.get(i) else { return Ok(false) };
    let n = ks.len();
    if n == 0 {
        return Ok(false);
    }
    Ok(ks.bin_search(0, n - 1, |k| origin_quick_cmp(k, origin)).is_some())
}

/// Whether `DeclKeyedMap Name InstanceEntry` `m` contains `name`.
pub(in crate::elab::lean_meta) fn decl_keyed_name_contains<C: Core>(
    rt: &mut Rt<H<C>>,
    m: Ref<lean::DeclKeyedMap<lean::Name, lean::MetaInstanceEntry>>,
    name: Ref<lean::Name>,
) -> R<bool> {
    let h = NameKey::hash_key(name);
    if phm::phm_find(m.added(), h, |k| Ok::<_, Infallible>(NameKey::eq_key(k, name)))
        .unwrap_or_else(|never| match never {})
        .is_some()
    {
        return Ok(true);
    }
    if phm::phm_find(m.removed(), h, |k| Ok::<_, Infallible>(NameKey::eq_key(k, name)))
        .unwrap_or_else(|never| match never {})
        .is_some()
    {
        return Ok(false);
    }
    let imp = m.imported();
    if phm::phm_find(imp.foreign(), h, |k| Ok::<_, Infallible>(NameKey::eq_key(k, name)))
        .unwrap_or_else(|never| match never {})
        .is_some()
    {
        return Ok(true);
    }
    let owned = imp.owned_keys();
    if owned.is_empty() {
        return Ok(false);
    }
    let Some(i) = super::super::super::env::imported_consts_mod_idx_of(rt, imp.consts(), name)? else {
        return Ok(false);
    };
    let Some(ks) = owned.get(i) else { return Ok(false) };
    let n = ks.len();
    if n == 0 {
        return Ok(false);
    }
    Ok(ks.bin_search(0, n - 1, |k| name_quick_cmp(k, name)).is_some())
}

#[inline]
fn phm_slot_nonempty<K, V>(node: Ref<PhmNode<K, V>>, hash: u64) -> bool {
    match node.view() {
        PhmNodeView::Entries(e) => !matches!(e.es().get((hash & 31) as usize).expect("32 entries").view(), PhmEntryView::Null),
        PhmNodeView::Collision(c) => !c.ks().is_empty(),
    }
}

fn decl_keyed_insert<M: MapKey, V>(
    mut key_ops: M,
    m: Obj<lean::DeclKeyedMap<M::Key, V>>,
    hash: u64,
    key: Obj<M::Key>,
    val: Obj<V>,
) -> Obj<lean::DeclKeyedMap<M::Key, V>> {
    let mut m = m.into_mut();
    let may_removed = phm_slot_nonempty(m.get().removed(), hash);
    m.update_added(|added| {
        phm::phm_insert(&mut key_ops, added, hash, 1, key.clone(), val)
            .unwrap_or_else(|never| match never {})
    });
    if may_removed {
        m.update_removed(|removed| {
            phm::phm_erase(&mut key_ops, removed, hash, key.borrow())
                .unwrap_or_else(|never| match never {})
        });
    }
    m.into_obj()
}

/// Whether two discrimination keys are equal, as the root map compares them.
pub(in crate::elab::lean_meta) fn same_key(a: Ref<lean::DiscrKey>, b: Ref<lean::DiscrKey>) -> bool { DiscrKeyKey::eq_key(a, b) }

/// The borrowed trie at a discrimination key in a persistent root map.
pub(in crate::elab::lean_meta) fn find_typed<'a, T>(root: Ref<'a, lean::DiscrTree<T>>, key: Ref<lean::DiscrKey>) -> Option<Ref<'a, DiscrTrie<T>>> {
    phm::phm_find(root, DiscrKeyKey::hash_key(key), |other| Ok::<_, Infallible>(DiscrKeyKey::eq_key(key, other)))
        .unwrap_or_else(|never| match never {}).map(|(_, value)| value)
}

/// The subtree under a value's first key with the value inserted, into `child`, the one there before if any: a [`lazy`]
/// subtree with the value appended where the trie defers, else built as Lean's `insertAux` and `createNodes` do.
fn grow<C: Core, V: Value>(rt: &mut Rt<H<C>>, keys: Ref<Array<lean::DiscrKey>>, value: Ref<V::Lean>, child: Option<Obj<DiscrTrie<V::Lean>>>) -> R<Obj<DiscrTrie<V::Lean>>> {
    if V::LAZY && V::defers(rt, child.as_ref().map(|c| c.borrow())) {
        return V::defer(rt, child, keys, value);
    }
    match child {
        Some(child) => insert::<C, V>(rt, keys, value, 1, child),
        None => Ok(create::<C, V>(rt, keys, value, 1)),
    }
}

/// Try appending directly to an already-open lazy subtree in `root` during an import fold without mutating the HAMT.
#[inline]
fn try_append_open_root<C: Core, V: lazy::LazyValue>(
    rt: &mut Rt<H<C>>,
    root: Ref<lean::DiscrTree<V::Lean>>,
    hash: u64,
    key: Ref<lean::DiscrKey>,
    keys: Ref<Array<lean::DiscrKey>>,
    value: Ref<V::Lean>,
) -> bool {
    if !rt.host.exts.lazy_tries.folding || lazy::check_mode(rt) {
        return false;
    }
    if let Some((_, child)) = phm::phm_find_last(root, hash, |other| Ok::<_, Infallible>(DiscrKeyKey::eq_key(key, other)))
        .unwrap_or_else(|never| match never {})
    {
        lazy::try_append_open::<V>(child, keys, value)
    } else {
        false
    }
}

/// The callback's trie update. A collision hit moves its key to the end, as Lean's `alterAux` does.
fn alter<C: Core, V: Value>(rt: &mut Rt<H<C>>, keys: Ref<Array<lean::DiscrKey>>, value: Ref<V::Lean>, node: Obj<lean::DiscrTree<V::Lean>>, hash: u64, depth: u64, key: Ref<lean::DiscrKey>) -> R<Obj<lean::DiscrTree<V::Lean>>> {
    if let PhmNodeView::Collision(c) = node.borrow().view() {
        let found = c.ks().iter().position(|old| DiscrKeyKey::eq_key(key, old));
        if let Some(j) = found {
            let PhmNodeMut::Collision(mut c) = node.into_mut() else { unreachable!("a collision") };
            let (ks, vs) = (c.replace_ks(Obj::empty()), c.replace_vs(Obj::empty()));
            let (ks, old_key) = ks.remove(j);
            let (vs, child) = vs.remove(j);
            drop(old_key);
            let child = grow::<C, V>(rt, keys, value, Some(child))?;
            c.set_ks(ks.push(key.to_owned()));
            c.set_vs(vs.push(child));
            return Ok(c.into_obj());
        }
        let child = grow::<C, V>(rt, keys, value, None)?;
        return Ok(phm::phm_insert(&mut DiscrKeyKey, node, hash, depth, key.to_owned(), child)
            .unwrap_or_else(|never| match never {}));
    }
    let PhmNodeMut::Entries(n) = node.into_mut() else { unreachable!("entries") };
    let j = (hash & 31) as usize;
    n.try_update_es(|entries| entries.try_update(j, |entry| {
        if let PhmEntryView::Entry(old) = entry.borrow().view() && !DiscrKeyKey::eq_key(key, old.key()) {
            let (old_key, child) = (old.key().to_owned(), old.val().to_owned());
            drop(entry);
            return Ok(Obj::<Entry<lean::DiscrKey, DiscrTrie<V::Lean>>>::ref_(Obj::<PhmNode<lean::DiscrKey, DiscrTrie<V::Lean>>>::collision(
                Obj::array_of([old_key, key.to_owned()].into_iter()),
                Obj::array_of([child, grow::<C, V>(rt, keys, value, None)?].into_iter()))));
        }
        Ok(match entry.into_mut() {
            PhmEntryMut::Null => Obj::<Entry<lean::DiscrKey, DiscrTrie<V::Lean>>>::entry(key.to_owned(), grow::<C, V>(rt, keys, value, None)?),
            PhmEntryMut::Entry(e) => {
                let mut e = e.try_update_val(|child| grow::<C, V>(rt, keys, value, Some(child)))?;
                e.set_key(key.to_owned());
                e.into_obj()
            }
            PhmEntryMut::Ref(r) => {
                // `grow` only inserts (never removes), so a `Ref` child can never shrink to unary here.
                r.try_update_node(|node| alter::<C, V>(rt, keys, value, node, hash >> 5, depth + 1, key))?.into_obj()
            }
        })
    })).map(|n| n.into_obj())
}

/// Top-level `alter` wrapper: during a lazy import fold (`!checking`), when `key` maps to an open `LazyTrie` that an
/// insertion leaves in place (`phm_find_last`), append to it without mutating any `PhmNode` / `Array`.
fn alter_root_lazy<C: Core, V: super::lazy::LazyValue>(
    rt: &mut Rt<H<C>>, keys: Ref<Array<lean::DiscrKey>>, value: Ref<V::Lean>,
    node: Obj<lean::DiscrTree<V::Lean>>, hash: u64, key: Ref<lean::DiscrKey>,
) -> R<Obj<lean::DiscrTree<V::Lean>>> {
    if rt.host.exts.lazy_tries.folding && !super::lazy::checking(rt) {
        if let Some((_, child)) = phm::phm_find_last(node.borrow(), hash, |other| Ok::<_, Infallible>(DiscrKeyKey::eq_key(key, other)))
            .unwrap_or_else(|never| match never {})
            && let Some(l) = super::lazy::is_open::<V>(child)
        {
            super::lazy::append_open(l, keys, value);
            return Ok(node);
        }
    }
    alter::<C, V>(rt, keys, value, node, hash, 1, key)
}

macro_rules! alter_prim {
    ($name:ident, $value:ty, $marker:ty, $sig:ident) => {
        lean_rt::prim! {
            /// `PersistentHashMap.alterAux`, specialized to this trie value type.
            fn $name[C: Core](rt: H<C>) for lean_rt::overrides::$sig => (keys, value, node, hash, depth, key) -> Obj<lean::DiscrTree<$value>> {
                alter::<C, $marker>(rt, keys.borrow(), value.borrow(), node, hash as u64, depth as u64, key.borrow())
            }
        }
    };
}
alter_prim!(alter_theorem, lean::MetaSimpTheorem, SimpTheorem, DiscrTreeAlterSimpTheorem);
alter_prim!(alter_simproc, lean::MetaSimpSimprocEntry, Simproc, DiscrTreeAlterSimproc);
alter_prim!(alter_instance, lean::MetaInstanceEntry, InstanceEntry, DiscrTreeAlterInstance);

lean_rt::prim! {
    /// Register the simproc name, clear its erasure, and update its trie.
    fn add_simproc[C: Core](rt: H<C>) for lean_rt::overrides::SimpSimprocsAddCore => (state, keys, name, post, proc) -> Obj<lean::MetaSimpSimprocs> {
        let mut state = state.into_mut();
        let hash = NameKey::hash_key(name.borrow());
        state.update_simproc_names(|names| phm::phm_insert(&mut NameKey, names, hash, 1, name.clone(), Obj::scalar(0))
            .unwrap_or_else(|never| match never {}));
        state.update_erased(|erased| phm::phm_erase(&mut NameKey, erased, hash, name.borrow())
            .unwrap_or_else(|never| match never {}));
        let olean = Obj::<lean::MetaSimpSimprocOLeanEntry>::new(name, post, keys);
        let entry = Obj::<lean::MetaSimpSimprocEntry>::new(olean, proc);
        let keys = entry.borrow().to_simproc_o_lean_entry().keys();
        let add = |root| if let Some(key) = keys.get(0) {
            alter::<C, Simproc>(rt, keys, entry.borrow(), root, DiscrKeyKey::hash_key(key), 1, key)
        } else {
            eprintln!("PANIC: invalid key sequence");
            Ok(empty())
        };
        let state = if post { state.try_update_post(add)? } else { state.try_update_pre(add)? };
        Ok(state.into_obj())
    }
}

pub(in crate::elab::lean_meta::simp) fn add_theorem_ref<C: Core>(
    rt: &mut Rt<H<C>>,
    mut state: Obj<lean::MetaSimpTheorems>,
    theorem: Ref<lean::MetaSimpTheorem>,
    inv1_hashes: Option<&mut rustc_hash::FxHashSet<u64>>,
) -> R<Obj<lean::MetaSimpTheorems>> {
    let origin = theorem.origin();
    let origin_hash = if let SimpOriginView::Decl(decl) = origin.view() {
        let name = decl.decl_name();
        let name_hash = name.hash();
        let inv = decl.inv();
        let need_lookup = match &inv1_hashes {
            Some(set) if inv == 0 => set.contains(&name_hash),
            _ => true,
        };
        if need_lookup {
            let converse = origin.to_owned().into_mut();
            let SimpOriginMut::Decl(mut converse) = converse else { unreachable!("a declaration origin") };
            converse.set_inv(inv ^ 1);
            let converse = converse.into_obj();
            if decl_keyed_origin_contains(rt, state.borrow().lemma_names(), converse.borrow())? {
                let f = rt.typed_fn(rt.find_str("Lean.Meta.SimpTheorems.eraseCore").expect("simp erasure"));
                state = rt.call_fn(f, (state, converse))?;
            }
        }
        if inv != 0 && let Some(set) = inv1_hashes {
            set.insert(name_hash);
        }
        lean_rt::name::mix_hash(name_hash, if inv == 0 { 13 } else { 11 })
    } else {
        OriginKey::hash_key(origin)
    };
    let which = theorem.post();
    let keys = theorem.keys();
    let mut state = state.into_mut();
    let add = |root| if let Some(key) = keys.get(0) {
        alter_root_lazy::<C, SimpTheorem>(rt, keys, theorem, root, DiscrKeyKey::hash_key(key), key)
    } else {
        eprintln!("PANIC: invalid key sequence");
        Ok(empty())
    };
    state = if which { state.try_update_post(add)? } else { state.try_update_pre(add)? };
    state.update_lemma_names(|names| decl_keyed_insert(OriginKey, names, origin_hash, origin.to_owned(), Obj::scalar(0)));
    Ok(state.into_obj())
}

/// Direct Rust entry point for `Lean.Meta.SimpTheorems.addSimpEntry`, borrowing `entry` so immutable
/// `Section::Entries` objects are never copied before inspecting their tag.
pub(in crate::elab::lean_meta) fn add_simp_entry_ref<C: Core>(
    rt: &mut Rt<H<C>>,
    state: Obj<lean::MetaSimpTheorems>,
    entry: Ref<'_, lean::MetaSimpEntry>,
    inv1_hashes: Option<&mut rustc_hash::FxHashSet<u64>>,
) -> R<Obj<lean::MetaSimpTheorems>> {
    match entry.view() {
        MetaSimpEntryView::Thm(thm) => add_theorem_ref(rt, state, thm.field0(), inv1_hashes),
        MetaSimpEntryView::ToUnfold(unfold) => {
            let name = unfold.field0();
            let mut s = state.into_mut();
            let hash = name.hash();
            s.update_to_unfold(|old| phm::phm_insert(&mut NameKey, old, hash, 1, name.to_owned(), Obj::scalar(0))
                .unwrap_or_else(|never| match never {}));
            Ok(s.into_obj())
        }
        MetaSimpEntryView::ToUnfoldThms(unfold) => {
            let (name, names) = (unfold.field0(), unfold.field1());
            let mut s = state.into_mut();
            let hash = name.hash();
            s.update_to_unfold_thms(|old| phm::phm_insert(&mut NameKey, old, hash, 1, name.to_owned(), names.to_owned())
                .unwrap_or_else(|never| match never {}));
            Ok(s.into_obj())
        }
    }
}

/// Direct Rust entry point for `Lean.Meta.addImportedInstanceEntry`, borrowing `entry`.
pub(in crate::elab::lean_meta) fn add_imported_instance_entry_ref<C: Core>(
    rt: &mut Rt<H<C>>,
    state: Obj<lean::MetaInstances>,
    entry: Ref<'_, lean::MetaInstanceEntry>,
) -> R<Obj<lean::MetaInstances>> {
    let keys = entry.keys();
    let state = state.into_mut();
    let mut state = state.try_update_discr_tree(|root| if let Some(key) = keys.get(0) {
        alter_root_lazy::<C, InstanceEntry>(rt, keys, entry, root, DiscrKeyKey::hash_key(key), key)
    } else {
        eprintln!("PANIC: invalid key sequence");
        Ok(empty())
    })?;
    if let Some(name) = entry.global_name().get() {
        let hash = name.hash();
        state.update_instance_names(|names| decl_keyed_insert(NameKey, names, hash, name.to_owned(), entry.to_owned()));
        if phm_slot_nonempty(state.get().erased(), hash) {
            state.update_erased(|erased| phm::phm_erase(&mut NameKey, erased, hash, name)
                .unwrap_or_else(|never| match never {}));
        }
    }
    Ok(state.into_obj())
}

/// Direct Rust entry point for `Lean.Meta.addInstanceEntry` (logs `classChanges`, then adds entry).
pub(in crate::elab::lean_meta) fn add_instance_entry_ref<C: Core>(
    rt: &mut Rt<H<C>>,
    state: Obj<lean::MetaInstances>,
    entry: Ref<'_, lean::MetaInstanceEntry>,
) -> R<Obj<lean::MetaInstances>> {
    let state = if let Some(first) = entry.keys().get(0)
        && let lean_rt::views::DiscrKeyView::Const(c) = first.view()
    {
        let cls = c.field0();
        let cls_hash = cls.hash();
        let change = Obj::<lean::InstanceChange>::add(
            entry.val().to_owned(),
            entry.priority().to_owned(),
            entry.synth_order().to_owned(),
        );
        let mut st = state.into_mut();
        let prev = phm::phm_find(st.get().class_changes(), cls_hash, |k| Ok::<_, Infallible>(k.eq(cls)))
            .unwrap_or_else(|never| match never {})
            .map(|(_, v)| v.to_owned())
            .unwrap_or_else(|| Obj::<lean_rt::view::List<lean::InstanceChange>>::list_of(std::iter::empty()));
        let next_list = Obj::<lean_rt::view::List<lean::InstanceChange>>::cons(change, prev);
        st.update_class_changes(|m| phm::phm_insert(&mut NameKey, m, cls_hash, 1, cls.to_owned(), next_list)
            .unwrap_or_else(|never| match never {}));
        st.into_obj()
    } else {
        eprintln!("PANIC: instance key not rooted at a constant, which `addInstance` rejects");
        state
    };
    add_imported_instance_entry_ref(rt, state, entry)
}

pub(in crate::elab::lean_meta) fn add_simp_entry_direct<C: Core>(
    rt: &mut Rt<H<C>>,
    state: Obj,
    entry: Ref,
    inv1_hashes: Option<&mut rustc_hash::FxHashSet<u64>>,
) -> R<Obj> {
    let state = state.downcast::<lean::MetaSimpTheorems>().map_err(lean_rt::interp::Trap)?;
    let entry = entry.downcast::<lean::MetaSimpEntry>().map_err(lean_rt::interp::Trap)?;
    add_simp_entry_ref(rt, state, entry, inv1_hashes).map(Obj::erase)
}

pub(in crate::elab::lean_meta) fn add_instance_entry_direct<C: Core>(rt: &mut Rt<H<C>>, state: Obj, entry: Ref) -> R<Obj> {
    let state = state.downcast::<lean::MetaInstances>().map_err(lean_rt::interp::Trap)?;
    let entry = entry.downcast::<lean::MetaInstanceEntry>().map_err(lean_rt::interp::Trap)?;
    add_imported_instance_entry_ref(rt, state, entry).map(Obj::erase)
}

lean_rt::prim! {
    /// Erase a converse theorem, update its trie, and register its origin.
    fn add_theorem[C: Core](rt: H<C>) for lean_rt::overrides::SimpTheoremsAddSimpTheorem => (state, theorem) -> Obj<lean::MetaSimpTheorems> {
        add_theorem_ref(rt, state, theorem.borrow(), None)
    }
}

lean_rt::prim! {
    /// Update the theorem trie, unfold set, or equation-name map.
    fn add_entry[C: Core](rt: H<C>) for lean_rt::overrides::SimpTheoremsAddSimpEntry => (state, entry) -> Obj<lean::MetaSimpTheorems> {
        add_simp_entry_ref(rt, state, entry.borrow(), None)
    }
}

lean_rt::prim! {
    /// Insert the instance in the trie, log classChanges, and register and unerase a global name.
    fn add_instance[C: Core](rt: H<C>) for lean_rt::overrides::AddInstanceEntry => (state, entry) -> Obj<lean::MetaInstances> {
        add_instance_entry_ref(rt, state, entry.borrow())
    }
}

lean_rt::prim! {
    /// Insert an imported instance in the trie and register and unerase a global name (no classChanges).
    fn add_imported_instance[C: Core](rt: H<C>) for lean_rt::overrides::AddImportedInstanceEntry => (state, entry) -> Obj<lean::MetaInstances> {
        add_imported_instance_entry_ref(rt, state, entry.borrow())
    }
}

pub(super) fn register<C: Core>(rt: &mut Rt<H<C>>) {
    rt.over_sig(add_instance::<C>());
    rt.over_sig(add_imported_instance::<C>());
    rt.over_sig(add_simproc::<C>());
    rt.over_sig(alter_instance::<C>());
    rt.over_sig(alter_theorem::<C>());
    rt.over_sig(alter_simproc::<C>());
    rt.over_sig(add_theorem::<C>());
    rt.over_sig(add_entry::<C>());
}

#[cfg(test)]
mod tests;
