//! Lazy subtrees of a simp theorem or instance trie's root. An import fold alters the root map at each entry's first
//! key as Lean's `insertKeyValue` does, but the value it stores for the key is a persistent external object
//! ([`LazyTrie`], kind `K_LAZY_TRIE` for simp theorems or `K_LAZY_INST_TRIE` for instances) standing in for that key's
//! subtree: the subtree it continues and the entries to insert into it, in fold order. The subtree is built, by the
//! same insertion, when something reads the object's fields through the host's projection protocol. A module whose Lean
//! code never looks under a key never builds it.
//!
//! A fold appends to the objects it made itself until its state is kept (a checkpoint or the fold's end, [`seal`]);
//! after that, an object stands for a fixed prefix of its entries, and a later fold that adds under the key makes a new
//! object continuing the list. So does an insertion outside a fold under a key whose subtree is not built yet (a
//! module's own theorems/instances, attributes Lean code adds), its object sealed at once; under a built one it inserts
//! into the built subtree. Everything an object refers to is persistent, so reference counts, `reset` and the object
//! walkers never reach into it, and its subtree, once built, lives as long as the process.
use super::{create, insert, InstanceEntry, SimpTheorem, Value};
use super::super::H;
use crate::core::Core;
use lean_rt::containers::{External, ExternalKind, StandIn};
use lean_rt::interp::{R, Rt};
use lean_rt::obj::{Any, Obj, Ref};
use lean_rt::view::Array;
use lean_rt::views::{self as lean, DiscrKey, DiscrTrie};
use std::cell::{Cell, RefCell};
use std::rc::Rc;

/// External objects standing for a lazy subtree of a simp theorem trie's root.
pub(in crate::elab::lean_meta) const K_LAZY_TRIE: usize = 19;
/// External objects standing for a lazy subtree of an instance trie's root.
pub(in crate::elab::lean_meta) const K_LAZY_INST_TRIE: usize = 21;

pub(super) trait LazyValue: Value + Sized {
    const KIND: usize;
    fn push_open(tries: &mut LazyTries, o: Ref<'static, External<LazyTrie<Self>>>);
}

impl LazyValue for SimpTheorem {
    const KIND: usize = K_LAZY_TRIE;
    fn push_open(tries: &mut LazyTries, o: Ref<'static, External<LazyTrie<Self>>>) {
        tries.open_simp.push(o);
    }
}

impl LazyValue for InstanceEntry {
    const KIND: usize = K_LAZY_INST_TRIE;
    fn push_open(tries: &mut LazyTries, o: Ref<'static, External<LazyTrie<Self>>>) {
        tries.open_inst.push(o);
    }
}

type SimpTrie = DiscrTrie<lean::MetaSimpTheorem>;
type Entry<T> = (Ref<'static, Array<DiscrKey>>, Ref<'static, T>);
type Lazy<'a, V> = Ref<'a, External<LazyTrie<V>>>;

/// Entries to insert under one root key, in fold order, shared by the objects standing for its prefixes; with the
/// subtrees built so far, by the number of entries they hold.
struct Pending<T> {
    entries: Vec<Entry<T>>,
    built: Vec<(usize, Ref<'static, DiscrTrie<T>>)>,
}

/// A lazy subtree: the first `len` entries of `pending` inserted into `base`.
pub(super) struct LazyTrie<V: LazyValue> {
    base: Option<Ref<'static, DiscrTrie<V::Lean>>>,
    pending: RefCell<Rc<RefCell<Pending<V::Lean>>>>,
    len: Cell<usize>,
    /// Whether the running fold may still append to this object.
    open: Cell<bool>,
    built: Cell<Option<Ref<'static, DiscrTrie<V::Lean>>>>,
    /// Check mode only: the subtree as the eager fold builds it.
    eager: Cell<Option<Ref<'static, DiscrTrie<V::Lean>>>>,
}

impl<V: LazyValue> ExternalKind for LazyTrie<V> {
    const KIND: usize = V::KIND;
}

impl<V: LazyValue> StandIn for LazyTrie<V> {
    type For = DiscrTrie<V::Lean>;
}

/// The state of the import fold that makes lazy subtrees, and their counts.
#[derive(Default)]
pub(in crate::elab::lean_meta) struct LazyTries {
    open_simp: Vec<Lazy<'static, SimpTheorem>>,
    open_inst: Vec<Lazy<'static, InstanceEntry>>,
    /// Whether the call running is an import fold's `addEntry`, whose root alterations defer.
    pub(in crate::elab::lean_meta) folding: bool,
    // A sealed external is persistent, so its address names the same
    // prefix on every command read by this runtime.
    installed: rustc_hash::FxHashMap<usize, Ref<'static>>,
    made: usize,
    forced: usize,
    /// Check mode (`LEAP_SIMP_VIEW=check`): each object also keeps the eager subtree, and is built and compared with
    /// it once its entries are fixed.
    check: Option<bool>,
}

impl LazyTries {
    /// Lazy subtrees made and built.
    pub(in crate::elab::lean_meta) fn counts(&self) -> (usize, usize) { (self.made, self.forced) }

    fn make<V: LazyValue>(&mut self, lazy: LazyTrie<V>) -> Lazy<'static, V> {
        let open = lazy.open.get();
        let o = Obj::<External<LazyTrie<V>>>::new_persistent(lazy);
        if open { V::push_open(self, o); }
        self.made += 1;
        o
    }
}

#[inline(always)]
fn persist_ref<T>(r: Ref<T>) -> Ref<'static, T> {
    if r.is_persistent() {
        r.lasting()
    } else {
        r.to_owned().persist()
    }
}

/// The immutable part of a trie version. A fold may append to the owner's
/// list after publication. Only the sealed prefix belongs to the reader,
/// and each runtime memoizes evaluation independently.
pub(in crate::elab::lean_meta) struct Prefix {
    id: usize,
    instance: bool,
    base: bool,
}

impl Prefix {
    pub(in crate::elab::lean_meta) fn capture(o: Ref<'_>) -> Result<(Self, Vec<Ref<'static>>), String> {
        fn read<V: LazyValue>(l: Lazy<'_, V>) -> Result<(Prefix, Vec<Ref<'static>>), String> {
            let t = l.get();
            if t.open.get() { return Err("unsealed import fold".into()); }
            let mut values = Vec::new();
            if let Some(base) = t.base { values.push(base.erase()); }
            let list = t.pending.borrow();
            for &(keys, value) in &list.borrow().entries[..t.len.get()] {
                values.push(keys.erase());
                values.push(value.erase());
            }
            Ok((Prefix { id: l.addr(), instance: V::KIND == K_LAZY_INST_TRIE, base: t.base.is_some() }, values))
        }
        if let Some(l) = o.external::<LazyTrie<SimpTheorem>>() {
            read(l)
        } else {
            read(o.external::<LazyTrie<InstanceEntry>>().expect("instance trie"))
        }
    }

    pub(in crate::elab::lean_meta) fn install(&self, tries: &mut LazyTries, mut values: std::vec::IntoIter<Obj>) -> Result<Obj, String> {
        fn make<V: LazyValue>(tries: &mut LazyTries, base: bool, values: &mut std::vec::IntoIter<Obj>) -> Result<Ref<'static>, String>
        where V::Lean: lean_rt::verified::Shape {
            let base = if base {
                Some(values.next().expect("trie base").downcast::<DiscrTrie<V::Lean>>()?.persist())
            } else { None };
            let mut entries = Vec::with_capacity(values.len() / 2);
            while let Some(keys) = values.next() {
                let value = values.next().expect("trie entry");
                entries.push((keys.downcast::<Array<DiscrKey>>()?.persist(), value.downcast::<V::Lean>()?.persist()));
            }
            let len = entries.len();
            let pending = Rc::new(RefCell::new(Pending { entries, built: Vec::new() }));
            let l = LazyTrie::<V> {
                base, pending: RefCell::new(pending), len: Cell::new(len),
                open: Cell::new(false), built: Cell::new(None), eager: Cell::new(None),
            };
            Ok(tries.make(l).stand_in().erase())
        }
        if let Some(&t) = tries.installed.get(&self.id) { return Ok(t.to_owned()); }
        let t = if self.instance { make::<InstanceEntry>(tries, self.base, &mut values)? }
            else { make::<SimpTheorem>(tries, self.base, &mut values)? };
        tries.installed.insert(self.id, t);
        Ok(t.to_owned())
    }
}

/// Fast path during an import fold: if `child` is already an open lazy subtree (not in check mode), append
/// `(keys, value)` directly in place without touching the enclosing HAMT node.
#[inline]
pub(super) fn try_append_open<V: LazyValue>(
    child: Ref<DiscrTrie<V::Lean>>,
    keys: Ref<Array<DiscrKey>>,
    value: Ref<V::Lean>,
) -> bool {
    let Some(l) = child.external::<LazyTrie<V>>() else { return false };
    let t = l.get();
    if !t.open.get() { return false; }
    let entry = (persist_ref(keys), persist_ref(value));
    let len = t.len.get();
    let mut pending_ref = t.pending.borrow_mut();
    if pending_ref.borrow().entries.len() == len {
        pending_ref.borrow_mut().entries.push(entry);
    } else {
        let next = continued(&pending_ref, len);
        next.borrow_mut().entries.push(entry);
        *pending_ref = next;
    }
    t.len.set(len + 1);
    true
}

/// Whether inserting under a root value defers: always in an import fold, else into a lazy subtree not built yet.
pub(super) fn defers<V: LazyValue>(lazy: &LazyTries, child: Option<Ref<DiscrTrie<V::Lean>>>) -> bool {
    lazy.folding || child.and_then(|c| c.external::<LazyTrie<V>>()).is_some_and(|l| l.get().built.get().is_none())
}

/// The root value under the entry's first key after a deferred insertion of it ([`defers`]) into `child`, the value
/// there before (none when the key is new): a lazy subtree with the entry appended, open to further appends only in
/// an import fold.
pub(super) fn defer<C: Core, V: LazyValue>(rt: &mut Rt<H<C>>, child: Option<Obj<DiscrTrie<V::Lean>>>, keys: Ref<Array<DiscrKey>>, value: Ref<V::Lean>) -> R<Obj<DiscrTrie<V::Lean>>> {
    let check = checking(rt);
    let lazy_child = child.as_ref().and_then(|c| c.borrow().external::<LazyTrie<V>>());
    let eager = if check {
        let before = match lazy_child {
            Some(l) => l.get().eager.get(),
            None => child.as_ref().map(|c| c.clone().persist()),
        };
        let folding = std::mem::replace(&mut rt.host.exts.lazy_tries.folding, false);
        let built = match before {
            Some(b) => insert::<C, V>(rt, keys, value, 1, b.to_owned()),
            None => Ok(create::<C, V>(rt, keys, value, 1)),
        };
        rt.host.exts.lazy_tries.folding = folding;
        Some(built?.persist())
    } else { None };
    let entry = (persist_ref(keys), persist_ref(value));
    let open = rt.host.exts.lazy_tries.folding;
    let next = match lazy_child {
        Some(l) => {
            let t = l.get();
            let len = t.len.get();
            if t.open.get() && open {
                let mut pending_ref = t.pending.borrow_mut();
                if pending_ref.borrow().entries.len() == len {
                    pending_ref.borrow_mut().entries.push(entry);
                } else {
                    let next = continued(&pending_ref, len);
                    next.borrow_mut().entries.push(entry);
                    *pending_ref = next;
                }
                t.len.set(len + 1);
                t.eager.set(eager);
                None
            } else {
                let pending = continued(&t.pending.borrow(), len);
                pending.borrow_mut().entries.push(entry);
                Some(LazyTrie { base: t.base, pending: RefCell::new(pending), len: Cell::new(len + 1), open: Cell::new(open), built: Cell::new(None), eager: Cell::new(eager) })
            }
        }
        None => {
            let pending = Rc::new(RefCell::new(Pending { entries: vec![entry], built: Vec::new() }));
            let base = child.as_ref().map(|c| c.clone().persist());
            Some(LazyTrie { base, pending: RefCell::new(pending), len: Cell::new(1), open: Cell::new(open), built: Cell::new(None), eager: Cell::new(eager) })
        }
    };
    let Some(next) = next else {
        return Ok(child.expect("the lazy subtree appended to"));
    };
    let made = rt.host.exts.lazy_tries.make(next);
    if !open && check {
        compare::<C, V>(rt, made)?;
    }
    Ok(made.stand_in().to_owned())
}

/// Fast-path append into an already-open `LazyTrie` during an import fold (`!checking`),
/// avoiding any `PersistentHashMap` / `PhmNode` / `PhmEntry` mutation along the root path.
pub(super) fn append_open<V: LazyValue>(l: Lazy<'_, V>, keys: Ref<Array<DiscrKey>>, value: Ref<V::Lean>) {
    let t = l.get();
    debug_assert!(t.open.get());
    let entry = (keys.to_owned().persist(), value.to_owned().persist());
    let len = t.len.get();
    {
        let rc = t.pending.borrow();
        let mut p = rc.borrow_mut();
        if p.entries.len() == len {
            p.entries.push(entry);
            t.len.set(len + 1);
            return;
        }
    }
    let pending = continued(&t.pending.borrow(), len);
    pending.borrow_mut().entries.push(entry);
    *t.pending.borrow_mut() = pending;
    t.len.set(len + 1);
}

#[inline]
pub(super) fn is_open<V: LazyValue>(child: Ref<DiscrTrie<V::Lean>>) -> Option<Lazy<'_, V>> {
    let l = child.external::<LazyTrie<V>>()?;
    l.get().open.get().then_some(l)
}

pub(super) fn checking<C: Core>(rt: &mut Rt<H<C>>) -> bool {
    *rt.host.exts.lazy_tries.check.get_or_insert_with(|| std::env::var("LEAP_SIMP_VIEW").is_ok_and(|v| v == "check"))
}

/// The entry list to append to for an object of `len` entries: its own when nothing else appended past it, else a
/// copy of its prefix.
fn continued<T>(pending: &Rc<RefCell<Pending<T>>>, len: usize) -> Rc<RefCell<Pending<T>>> {
    if pending.borrow().entries.len() == len { return pending.clone(); }
    let p = pending.borrow();
    let entries = p.entries[..len].to_vec();
    let built = p.built.iter().filter(|(n, _)| *n <= len).copied().collect();
    Rc::new(RefCell::new(Pending { entries, built }))
}

/// The fold's state is kept: the objects it made stand for what they hold now.
pub(in crate::elab::lean_meta) fn seal<C: Core>(rt: &mut Rt<H<C>>) -> R<()> {
    let sealed_simp: Vec<Lazy<'static, SimpTheorem>> = rt.host.exts.lazy_tries.open_simp.drain(..).collect();
    let sealed_inst: Vec<Lazy<'static, InstanceEntry>> = rt.host.exts.lazy_tries.open_inst.drain(..).collect();
    for l in &sealed_simp { l.get().open.set(false); }
    for l in &sealed_inst { l.get().open.set(false); }
    if checking(rt) {
        for l in sealed_simp { compare::<C, SimpTheorem>(rt, l)?; }
        for l in sealed_inst { compare::<C, InstanceEntry>(rt, l)?; }
    }
    Ok(())
}

/// Check mode: build `l`'s entries beside it and compare the subtree with the eager one.
fn compare<C: Core, V: LazyValue>(rt: &mut Rt<H<C>>, l: Lazy<'static, V>) -> R<()> {
    let t = l.get();
    let (len, eager) = (t.len.get(), t.eager.get().expect("check mode's eager subtree"));
    // A fresh object for the same entries, which the check builds without building `l`.
    let probe = LazyTrie::<V> { base: t.base, pending: RefCell::new(t.pending.borrow().clone()), len: Cell::new(len), open: Cell::new(false), built: Cell::new(None), eager: Cell::new(None) };
    let probe = rt.host.exts.lazy_tries.make(probe);
    let built = force::<C, V>(rt, probe)?;
    if let Some(diff) = differ(built, eager) {
        return lean_rt::interp::trap(format!("a lazy trie subtree of {len} entries differs from the eager fold: {diff}"));
    }
    Ok(())
}

/// Where two trie subtrees differ: constructor, values by identity and in order, children by key and in order.
fn differ<T>(a: Ref<DiscrTrie<T>>, b: Ref<DiscrTrie<T>>) -> Option<String> {
    use lean_rt::containers::ConcreteDiscrTrie as C;
    match (a.try_concrete().expect("a concrete trie node"), b.try_concrete().expect("a concrete trie node")) {
        (C::Chain { key: ka, child: ca }, C::Chain { key: kb, child: cb }) => {
            if !super::map::same_key(ka, kb) { return Some("chain key".into()); }
            differ(ca, cb).map(|d| format!("chain: {d}"))
        }
        (C::Node { vs: va, children: ca }, C::Node { vs: vb, children: cb }) => {
            if va.len() != vb.len() || va.iter().zip(vb.iter()).any(|(x, y)| !x.same(y)) {
                return Some(format!("values {} against {}", va.len(), vb.len()));
            }
            if ca.len() != cb.len() { return Some(format!("children {} against {}", ca.len(), cb.len())); }
            for (j, (x, y)) in ca.iter().zip(cb.iter()).enumerate() {
                if !super::map::same_key(x.fst(), y.fst()) { return Some(format!("child {j}'s key")); }
                if let Some(d) = differ(x.snd(), y.snd()) { return Some(format!("child {j}: {d}")); }
            }
            None
        }
        (C::Suffix { keys: ka, i: ia, v: va }, C::Suffix { keys: kb, i: ib, v: vb }) => {
            let (ia, ib) = (ia.to_machine::<usize>(), ib.to_machine::<usize>());
            if ia != ib || !va.same(vb) { return Some("suffix index or value".into()); }
            let ia = ia.unwrap_or(0);
            if ka.len().saturating_sub(ia) != kb.len().saturating_sub(ia) {
                return Some("suffix length".into());
            }
            for j in ia..ka.len() {
                if !super::map::same_key(ka.get(j).unwrap(), kb.get(j).unwrap()) {
                    return Some(format!("suffix key {j}"));
                }
            }
            None
        }
        (C::Lazy { t: ta }, C::Lazy { t: tb }) => {
            if ta.same(tb) { None } else { Some("lazy thunks differ".into()) }
        }
        _ => Some("trie constructors differ".into()),
    }
}

/// The subtree lazy subtree `l` stands for, built on first use: the entries folded by Lean's `insertAux` onto the
/// longest prefix of them built before, else onto its base. Building is import work.
fn force<C: Core, V: LazyValue>(rt: &mut Rt<H<C>>, l: Lazy<'_, V>) -> R<Ref<'static, DiscrTrie<V::Lean>>> {
    let t = l.get();
    if let Some(b) = t.built.get() { return Ok(b); }
    let (len, pending) = (t.len.get(), t.pending.borrow().clone());
    let (from, start) = match pending.borrow().built.iter().filter(|(n, _)| *n <= len).max_by_key(|(n, _)| *n) {
        Some(&(n, b)) => (n, Some(b)),
        None => (0, t.base),
    };
    let entries: Vec<Entry<V::Lean>> = pending.borrow().entries[from..len].to_vec();
    let folding = std::mem::replace(&mut rt.host.exts.lazy_tries.folding, false);
    let built = super::super::super::env::import_work(rt, |rt| -> R<Obj<DiscrTrie<V::Lean>>> {
        let mut node = start.map(|b| b.to_owned());
        for &(keys, value) in &entries {
            node = Some(match node {
                None => create::<C, V>(rt, keys, value, 1),
                Some(n) => insert::<C, V>(rt, keys, value, 1, n)?,
            });
        }
        Ok(node.expect("a lazy subtree's entry"))
    });
    rt.host.exts.lazy_tries.folding = folding;
    let built = built?.persist();
    pending.borrow_mut().built.push((len, built));
    t.built.set(Some(built));
    rt.host.exts.lazy_tries.forced += 1;
    Ok(built)
}

/// A theorem trie's root value as Leap's typed readers take it: the subtree a lazy one stands for, built.
pub(in crate::elab::lean_meta) fn resolved<'a, C: Core>(rt: &mut Rt<H<C>>, t: Ref<'a, SimpTrie>) -> R<Ref<'a, SimpTrie>> {
    match t.external::<LazyTrie<SimpTheorem>>() {
        Some(l) => Ok(force::<C, SimpTheorem>(rt, l)?),
        None => Ok(t),
    }
}

/// An instance trie's root value as Leap's typed readers take it: the subtree a lazy one stands for, built.
pub(in crate::elab::lean_meta) fn resolved_instance<'a, C: Core>(
    rt: &mut Rt<H<C>>,
    t: Ref<'a, DiscrTrie<lean::MetaInstanceEntry>>,
) -> R<Ref<'a, DiscrTrie<lean::MetaInstanceEntry>>> {
    match t.external::<LazyTrie<InstanceEntry>>() {
        Some(l) => Ok(force::<C, InstanceEntry>(rt, l)?),
        None => Ok(t),
    }
}

/// [`resolved`] for a root value read with its values as any values (`getMatchCore`'s override).
pub(in crate::elab::lean_meta) fn resolved_any<'a, C: Core>(rt: &mut Rt<H<C>>, t: Ref<'a, DiscrTrie<Any>>) -> R<Ref<'a, DiscrTrie<Any>>> {
    if let Some(l) = t.external::<LazyTrie<SimpTheorem>>() {
        return Ok(force::<C, SimpTheorem>(rt, l)?.erase_values());
    }
    if let Some(l) = t.external::<LazyTrie<InstanceEntry>>() {
        return Ok(force::<C, InstanceEntry>(rt, l)?.erase_values());
    }
    Ok(t)
}

/// [`resolved`] for an owned root value.
pub(super) fn resolved_owned<C: Core, V: LazyValue>(rt: &mut Rt<H<C>>, t: Obj<DiscrTrie<V::Lean>>) -> R<Obj<DiscrTrie<V::Lean>>> {
    match t.borrow().external::<LazyTrie<V>>() {
        Some(l) => force::<C, V>(rt, l).map(|b| b.to_owned()),
        None => Ok(t),
    }
}

/// The plain value of a lazy subtree, for a compacted region: the subtree built. None for another object.
pub(in crate::elab::lean_meta) fn value<C: Core>(rt: &mut Rt<H<C>>, o: Ref) -> R<Option<Obj>> {
    if let Some(l) = o.external::<LazyTrie<SimpTheorem>>() {
        return Ok(Some(force::<C, SimpTheorem>(rt, l)?.to_owned().erase()));
    }
    if let Some(l) = o.external::<LazyTrie<InstanceEntry>>() {
        return Ok(Some(force::<C, InstanceEntry>(rt, l)?.to_owned().erase()));
    }
    Ok(None)
}

/// Constructor tag of the `DiscrTree.Trie` lazy subtree `o` stands for (0 = `chain`, 1 = `node`).
pub(in crate::elab::lean_meta) fn tag<C: Core>(rt: &mut Rt<H<C>>, o: Ref<'_>) -> R<usize> {
    if let Some(l) = o.external::<LazyTrie<SimpTheorem>>() {
        return Ok(force::<C, SimpTheorem>(rt, l)?.tag() as usize);
    }
    let built = force::<C, InstanceEntry>(rt, o.external::<LazyTrie<InstanceEntry>>().expect("a lazy subtree"))?;
    Ok(built.tag() as usize)
}

/// Field `i` of the `DiscrTree.Trie` lazy subtree `o` stands for, borrowed from it.
pub(in crate::elab::lean_meta) fn field<'a, C: Core>(rt: &mut Rt<H<C>>, o: Ref<'a>, i: usize) -> R<Ref<'a>> {
    fn field_of<'a, T: lean_rt::obj::Erasable>(built: Ref<'a, DiscrTrie<T>>, i: usize) -> R<Ref<'a>> {
        match (built.try_concrete().expect("a forced trie node"), i) {
            (lean_rt::containers::ConcreteDiscrTrie::Chain { key, .. }, 0) => Ok(key.erase()),
            (lean_rt::containers::ConcreteDiscrTrie::Chain { child, .. }, 1) => Ok(child.erase()),
            (lean_rt::containers::ConcreteDiscrTrie::Node { vs, .. }, 0) => Ok(vs.erase()),
            (lean_rt::containers::ConcreteDiscrTrie::Node { children, .. }, 1) => Ok(children.erase()),
            (lean_rt::containers::ConcreteDiscrTrie::Lazy { t }, 0) => Ok(t.erase()),
            (lean_rt::containers::ConcreteDiscrTrie::Suffix { keys, .. }, 0) => Ok(keys.erase()),
            (lean_rt::containers::ConcreteDiscrTrie::Suffix { i, .. }, 1) => Ok(i.erase()),
            (lean_rt::containers::ConcreteDiscrTrie::Suffix { v, .. }, 2) => Ok(v.erase()),
            _ => lean_rt::interp::trap(format!("Trie field {i}")),
        }
    }
    if let Some(l) = o.external::<LazyTrie<SimpTheorem>>() {
        return field_of(force::<C, SimpTheorem>(rt, l)?, i);
    }
    let built = force::<C, InstanceEntry>(rt, o.external::<LazyTrie<InstanceEntry>>().expect("a lazy subtree"))?;
    field_of(built, i)
}

/// A lazy subtree that continues another root value under the same key: its base, its entries, and how many of them
/// the other stands for (with the same base).
struct Continuation<V: LazyValue> {
    base: Option<Ref<'static, DiscrTrie<V::Lean>>>,
    entries: Vec<Entry<V::Lean>>,
    old_len: usize,
}

/// How lazy subtree `new` continues `old`: `old` a lazy subtree of a prefix of its entries over its base, its base
/// itself, or absent when `new` has no base. None when it does not.
fn continuation<V: LazyValue>(old: Option<Ref<DiscrTrie<V::Lean>>>, new: Ref<DiscrTrie<V::Lean>>) -> Option<Continuation<V>> {
    let n = new.external::<LazyTrie<V>>()?.get();
    let pending = n.pending.borrow().clone();
    let p = pending.borrow();
    let new_len = n.len.get();
    let same_base = |b: Option<Ref<'static, DiscrTrie<V::Lean>>>| match (b, n.base) {
        (None, None) => true,
        (Some(a), Some(b)) => a.same(b),
        _ => false,
    };
    let old_len = match old {
        None => {
            if n.base.is_some() { return None; }
            0
        }
        Some(old) => match old.external::<LazyTrie<V>>() {
            Some(o) => {
                let o = o.get();
                let len = o.len.get();
                if !same_base(o.base) || len > new_len { return None; }
                let op = o.pending.borrow().clone();
                if !Rc::ptr_eq(&op, &pending) {
                    let q = op.borrow();
                    if !q.entries[..len].iter().zip(&p.entries[..len]).all(|(a, b)| a.0.same(b.0) && a.1.same(b.1)) { return None; }
                }
                len
            }
            None if n.base.is_some_and(|b| b.same(old)) => 0,
            None => return None,
        },
    };
    Some(Continuation { base: n.base, entries: p.entries[..new_len].to_vec(), old_len })
}

/// A theorem's key path below the root key.
fn path(keys: Ref<'static, Array<DiscrKey>>) -> Vec<Ref<'static, DiscrKey>> {
    keys.iter().skip(1).collect()
}

fn same_path(a: &[Ref<DiscrKey>], b: &[Ref<DiscrKey>]) -> bool {
    a.len() == b.len() && a.iter().zip(b).all(|(x, y)| super::map::same_key(*x, *y))
}

/// The trie's order of nodes: by `Key.lt` at the first differing key, a node before the nodes below it.
fn path_order(a: &[Ref<DiscrKey>], b: &[Ref<DiscrKey>]) -> std::cmp::Ordering {
    for (x, y) in a.iter().zip(b) {
        if super::key_lt_typed(*x, *y) { return std::cmp::Ordering::Less; }
        if super::key_lt_typed(*y, *x) { return std::cmp::Ordering::Greater; }
    }
    a.len().cmp(&b.len())
}

/// The values at `path` below `t`, if `t` has a node/leaf there.
fn descend_values<C: Core, T: lean_rt::verified::Shape + 'static>(
    rt: &mut Rt<H<C>>,
    mut t: Ref<'static, DiscrTrie<T>>,
    path: &[Ref<DiscrKey>],
) -> R<Vec<Ref<'static, T>>> {
    let mut pos = 0;
    loop {
        let Some(concrete) = t.try_concrete() else { return Ok(Vec::new()); };
        match concrete {
            lean_rt::containers::ConcreteDiscrTrie::Lazy { t: thunk } => {
                t = lean_rt::prims::sys::thunk_force(rt, thunk)?
                    .downcast::<DiscrTrie<T>>()
                    .map_err(lean_rt::interp::Trap)?
                    .persist();
            }
            lean_rt::containers::ConcreteDiscrTrie::Suffix { keys, i, v } => {
                let start = i.to_machine::<usize>().unwrap_or(usize::MAX);
                let rem = keys.len().saturating_sub(start);
                if rem == path.len() - pos
                    && (0..rem).all(|j| super::map::same_key(keys.get(start + j).unwrap(), path[pos + j]))
                {
                    return Ok(vec![v]);
                }
                return Ok(Vec::new());
            }
            lean_rt::containers::ConcreteDiscrTrie::Chain { key, child } => {
                if pos == path.len() {
                    return Ok(Vec::new());
                }
                if super::map::same_key(key, path[pos]) {
                    t = child;
                    pos += 1;
                } else {
                    return Ok(Vec::new());
                }
            }
            lean_rt::containers::ConcreteDiscrTrie::Node { vs, children } => {
                if pos == path.len() {
                    return Ok(vs.iter().collect());
                }
                let Some(next) = children.iter().find(|c| super::map::same_key(c.fst(), path[pos])) else {
                    return Ok(Vec::new());
                };
                t = next.snd();
                pos += 1;
            }
        }
    }
}

/// The values of the node at `path` of the subtree `entries` make over `base`, as insertion leaves them: each entry
/// whose keys below the root are `path` replaces the first equal value or is appended.
fn node_values<C: Core, V: LazyValue>(rt: &mut Rt<H<C>>, base: Option<Ref<'static, DiscrTrie<V::Lean>>>, entries: &[Entry<V::Lean>], at: &[Ref<DiscrKey>]) -> R<Vec<Ref<'static, V::Lean>>>
where
    V::Lean: lean_rt::verified::Shape,
{
    let mut vs: Vec<Ref<'static, V::Lean>> = match base {
        Some(b) => descend_values(rt, b, at)?,
        None => Vec::new(),
    };
    for &(keys, value) in entries {
        if !same_path(&path(keys), at) { continue; }
        let mut found = None;
        for (j, &old) in vs.iter().enumerate() {
            if <V as super::Value>::eq(rt, value, old)? { found = Some(j); break; }
        }
        match found { Some(j) => vs[j] = value, None => vs.push(value) }
    }
    Ok(vs)
}

/// The changed leaf paths (below the root key) and their new entries when `new` is a lazy instance subtree continuing
/// `old`, without forcing either subtree. None when `new` does not continue `old`.
pub(in crate::elab::lean_meta) fn instance_leaf_changes_lazy<C: Core>(
    rt: &mut Rt<H<C>>,
    old: Option<Ref<DiscrTrie<lean::MetaInstanceEntry>>>,
    new: Ref<DiscrTrie<lean::MetaInstanceEntry>>,
) -> R<Option<Vec<(Vec<Ref<'static, DiscrKey>>, Vec<Ref<'static, lean::MetaInstanceEntry>>)>>> {
    let Some(c) = continuation::<InstanceEntry>(old, new) else { return Ok(None) };
    let mut paths: Vec<Vec<Ref<'static, DiscrKey>>> = Vec::new();
    for &(keys, _) in &c.entries[c.old_len..] {
        let p = path(keys);
        if !paths.iter().any(|q| same_path(q, &p)) { paths.push(p); }
    }
    paths.sort_by(|a, b| path_order(a, b));
    let mut out = Vec::with_capacity(paths.len());
    for p in paths {
        let after = node_values::<C, InstanceEntry>(rt, c.base, &c.entries, &p)?;
        out.push((p, after));
    }
    Ok(Some(out))
}

/// The theorems the root value `new` has that `old` lacks (by identity), in the tree's order, when `new` is a lazy
/// subtree continuing `old` ([`continuation`]): only the nodes at the added entries' key paths differ, and their values
/// follow from the entries with those paths, so neither subtree is built. None when `new` does not continue `old`.
pub(in crate::elab::lean_meta) fn added_by<C: Core>(rt: &mut Rt<H<C>>, old: Option<Ref<SimpTrie>>, new: Ref<SimpTrie>) -> R<Option<Vec<Ref<'static, lean::MetaSimpTheorem>>>> {
    let Some(c) = continuation::<SimpTheorem>(old, new) else { return Ok(None) };
    let mut paths: Vec<Vec<Ref<'static, DiscrKey>>> = Vec::new();
    for &(keys, _) in &c.entries[c.old_len..] {
        let p = path(keys);
        if !paths.iter().any(|q| same_path(q, &p)) { paths.push(p); }
    }
    paths.sort_by(|a, b| path_order(a, b));
    let mut out = Vec::new();
    for p in &paths {
        let before = node_values::<C, SimpTheorem>(rt, c.base, &c.entries[..c.old_len], p)?;
        let after = node_values::<C, SimpTheorem>(rt, c.base, &c.entries, p)?;
        out.extend(after.into_iter().filter(|v| !before.iter().any(|w| w.same(*v))));
    }
    Ok(Some(out))
}

/// Whether check mode is on ([`LazyTries`]).
pub(in crate::elab::lean_meta) fn check_mode<C: Core>(rt: &mut Rt<H<C>>) -> bool { checking(rt) }

/// The theorems of the nodes `new` does not share with `old` whose origins `names` lacks, in the tree's order, as
/// `Leap.simpTrieAdded` finds them, when `new` is a lazy subtree continuing `old` ([`continuation`]): the nodes at the
/// added entries' key paths and every node above them, whose values follow from the entries with those paths. None
/// when `new` does not continue `old`.
fn origins_added<C: Core>(rt: &mut Rt<H<C>>, old: Ref<SimpTrie>, new: Ref<SimpTrie>, names: Ref<lean::SimpLemmaNames>) -> R<Option<Vec<Ref<'static, lean::MetaSimpTheorem>>>> {
    let Some(c) = continuation::<SimpTheorem>(Some(old), new) else { return Ok(None) };
    let mut nodes: Vec<Vec<Ref<'static, DiscrKey>>> = Vec::new();
    for &(keys, _) in &c.entries[c.old_len..] {
        let p = path(keys);
        for k in 0..=p.len() {
            if !nodes.iter().any(|q| same_path(q, &p[..k])) { nodes.push(p[..k].to_vec()); }
        }
    }
    nodes.sort_by(|a, b| path_order(a, b));
    let mut out = Vec::new();
    for p in &nodes {
        let vs = node_values::<C, SimpTheorem>(rt, c.base, &c.entries, p)?;
        for v in vs {
            if !super::map::decl_keyed_origin_contains(rt, names, v.origin())? {
                out.push(v);
            }
        }
    }
    Ok(Some(out))
}

fn simp_trie_values_concrete<C: Core>(
    rt: &mut Rt<H<C>>,
    names: Ref<'_, lean::SimpLemmaNames>,
    t: Obj<SimpTrie>,
    out: &mut Vec<Obj<lean::MetaSimpTheorem>>,
) -> R<()> {
    let t = resolved(rt, t.borrow())?.to_owned();
    match t.borrow().try_concrete().expect("resolved simp trie") {
        lean_rt::containers::ConcreteDiscrTrie::Lazy { t: thunk } => {
            let forced = lean_rt::prims::sys::thunk_force(rt, thunk)?
                .downcast::<SimpTrie>()
                .map_err(lean_rt::interp::Trap)?;
            simp_trie_values_concrete(rt, names, forced, out)
        }
        lean_rt::containers::ConcreteDiscrTrie::Suffix { v, .. } => {
            if !super::map::decl_keyed_origin_contains(rt, names, v.origin())? {
                out.push(v.to_owned());
            }
            Ok(())
        }
        lean_rt::containers::ConcreteDiscrTrie::Chain { child, .. } => {
            simp_trie_values_concrete(rt, names, child.to_owned(), out)
        }
        lean_rt::containers::ConcreteDiscrTrie::Node { vs, children } => {
            for v in vs.iter() {
                if !super::map::decl_keyed_origin_contains(rt, names, v.origin())? {
                    out.push(v.to_owned());
                }
            }
            for pair in children.iter() {
                simp_trie_values_concrete(rt, names, pair.snd().to_owned(), out)?;
            }
            Ok(())
        }
    }
}

fn unpack_one_step<C: Core>(
    rt: &mut Rt<H<C>>,
    mut node: Obj<SimpTrie>,
) -> R<Obj<SimpTrie>> {
    loop {
        let r = resolved(rt, node.borrow())?;
        match r.try_concrete().expect("resolved simp trie") {
            lean_rt::containers::ConcreteDiscrTrie::Chain { .. }
            | lean_rt::containers::ConcreteDiscrTrie::Node { .. } => return Ok(r.to_owned()),
            lean_rt::containers::ConcreteDiscrTrie::Lazy { t: thunk } => {
                node = lean_rt::prims::sys::thunk_force(rt, thunk)?
                    .downcast::<SimpTrie>()
                    .map_err(lean_rt::interp::Trap)?;
            }
            lean_rt::containers::ConcreteDiscrTrie::Suffix { keys, i, v } => {
                let idx = i.to_machine::<usize>().unwrap_or(usize::MAX);
                return Ok(if idx < keys.len() {
                    let k = keys.get(idx).unwrap().to_owned();
                    let rest = Obj::<SimpTrie>::suffix(
                        keys.to_owned(),
                        Obj::<lean_rt::view::Nat>::of_u64((idx + 1) as u64),
                        v.to_owned(),
                    );
                    Obj::<SimpTrie>::chain(k, rest)
                } else {
                    Obj::<SimpTrie>::node(Obj::array_of([v.to_owned()].into_iter()), Obj::empty())
                });
            }
        }
    }
}

fn simp_trie_added_concrete<C: Core>(
    rt: &mut Rt<H<C>>,
    names: Ref<'_, lean::SimpLemmaNames>,
    old: Obj<SimpTrie>,
    new: Obj<SimpTrie>,
    out: &mut Vec<Obj<lean::MetaSimpTheorem>>,
) -> R<()> {
    if old.borrow().same(new.borrow()) {
        return Ok(());
    }
    let old = unpack_one_step(rt, old)?;
    let new = unpack_one_step(rt, new)?;
    enum OldChildren<'b> {
        Chain(Ref<'b, DiscrKey>, Ref<'b, SimpTrie>),
        Many(Ref<'b, Array<lean_rt::view::Prod<DiscrKey, SimpTrie>>>),
    }
    let old_cs = match old.borrow().try_concrete().expect("unpacked old simp trie") {
        lean_rt::containers::ConcreteDiscrTrie::Chain { key, child } => OldChildren::Chain(key, child),
        lean_rt::containers::ConcreteDiscrTrie::Node { children, .. } => OldChildren::Many(children),
        _ => unreachable!("unpack_one_step yields chain or node"),
    };
    let find_old = |k: Ref<'_, DiscrKey>| -> Option<Obj<SimpTrie>> {
        match old_cs {
            OldChildren::Chain(ok, oc) => super::map::same_key(ok, k).then(|| oc.to_owned()),
            OldChildren::Many(arr) => {
                let n = arr.len();
                if n == 0 {
                    return None;
                }
                let found = arr.bin_search(0, n - 1, |entry| super::key_cmp_typed(entry.fst(), k))?;
                Some(found.snd().to_owned())
            }
        }
    };
    match new.borrow().try_concrete().expect("unpacked new simp trie") {
        lean_rt::containers::ConcreteDiscrTrie::Chain { key, child } => match find_old(key) {
            Some(oc) => simp_trie_added_concrete(rt, names, oc, child.to_owned(), out),
            None => simp_trie_values_concrete(rt, names, child.to_owned(), out),
        },
        lean_rt::containers::ConcreteDiscrTrie::Node { vs, children } => {
            for v in vs.iter() {
                if !super::map::decl_keyed_origin_contains(rt, names, v.origin())? {
                    out.push(v.to_owned());
                }
            }
            for pair in children.iter() {
                let (k, c) = (pair.fst(), pair.snd());
                match find_old(k) {
                    Some(oc) => simp_trie_added_concrete(rt, names, oc, c.to_owned(), out)?,
                    None => simp_trie_values_concrete(rt, names, c.to_owned(), out)?,
                }
            }
            Ok(())
        }
        _ => unreachable!("unpack_one_step yields chain or node"),
    }
}

lean_rt::prim! {
    /// `Leap.simpTrieAdded (names₀) (t₀ t) (out)`: from the lazy entries when `t` continues `t₀`, else a direct
    /// concrete trie walk in Rust without Lean allocations.
    fn simp_trie_added[C: Core](rt: H<C>) for lean_rt::overrides::LeapSimpTrieAdded => (names, old, new, out) -> Obj<Array<lean::MetaSimpTheorem>> {
        if old.borrow().same(new.borrow()) {
            return Ok(out);
        }
        let fast = origins_added(rt, old.borrow(), new.borrow(), names)?;
        let added = match fast {
            Some(added) => {
                if checking(rt) {
                    let from = out.borrow().len();
                    let slow: Obj<Array<lean::MetaSimpTheorem>> = rt.fallback_fn((names, old.clone(), new.clone(), out.clone()))?;
                    let tail: Vec<_> = slow.borrow().iter().skip(from).collect();
                    if tail.len() != added.len() || tail.iter().zip(&added).any(|(a, b)| !a.same(*b)) {
                        return lean_rt::interp::trap(format!("the lazy subtree diff found {} theorems where Leap.simpTrieAdded gives {}", added.len(), tail.len()));
                    }
                }
                added.into_iter().map(|v| v.to_owned()).collect::<Vec<_>>()
            }
            None => {
                let mut found = Vec::new();
                simp_trie_added_concrete(rt, names, old, new, &mut found)?;
                found
            }
        };
        Ok(added.into_iter().fold(out, |out, v| out.push(v)))
    }
}

pub(super) fn register<C: Core>(rt: &mut Rt<H<C>>) {
    rt.over_sig(simp_trie_added::<C>());
}
