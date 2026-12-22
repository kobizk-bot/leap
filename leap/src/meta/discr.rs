//! The discrimination tree of global instances (Lean's `DiscrTree`), with
//! instance keys from the export and query keys computed as Lean does.
#![forbid(unsafe_code)]
use super::{Ex, MKind, Meta, R, Transparency as T};
use crate::expr::{E, Expr};
use crate::name::{Name, Names};
use crate::shared::Shared;
use rustc_hash::FxHashMap;
use std::sync::Arc;

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug, serde::Serialize, serde::Deserialize)]
pub enum Key {
    Star,
    Other,
    Arrow,
    Lit(u64),
    /// A literal beyond `u64`: its index in `Info::big_lits` (`u32::MAX` for one no key has).
    BigLit(u32),
    /// The literal text interned as one name component, including dots and the empty string.
    Str(Name),
    Const(Name, u32),
    FVar(u32, u32),
    Proj(Name, u32, u32),
}

/// A key as stored in a snapshot.
#[repr(C)]
#[derive(Clone, Copy, PartialEq, Eq, bytemuck::Pod, bytemuck::Zeroable)]
pub struct KeyRec {
    tag: u32,
    a: u32,
    b: u32,
    c: u32,
}

impl KeyRec {
    #[inline]
    pub(crate) fn is_valid(self) -> bool {
        self.tag <= 8
    }
}

impl Key {
    pub fn rec(self) -> KeyRec {
        let r = |tag, a, b, c| KeyRec { tag, a, b, c };
        match self {
            Key::Star => r(0, 0, 0, 0),
            Key::Other => r(1, 0, 0, 0),
            Key::Arrow => r(2, 0, 0, 0),
            Key::Lit(k) => r(3, k as u32, (k >> 32) as u32, 0),
            Key::BigLit(i) => r(4, i, 0, 0),
            Key::Str(n) => r(5, n.0, 0, 0),
            Key::Const(n, a) => r(6, n.0, a, 0),
            Key::FVar(x, a) => r(7, x, a, 0),
            Key::Proj(n, i, a) => r(8, n.0, i, a),
        }
    }
    #[inline]
    pub fn of_rec(r: KeyRec) -> Key {
        match r.tag {
            0 => Key::Star,
            1 => Key::Other,
            2 => Key::Arrow,
            3 => Key::Lit(r.a as u64 | (r.b as u64) << 32),
            4 => Key::BigLit(r.a),
            5 => Key::Str(Name(r.a)),
            6 => Key::Const(Name(r.a), r.b),
            7 => Key::FVar(r.a, r.b),
            8 => Key::Proj(Name(r.a), r.b, r.c),
            _ => unreachable!("bad key record"),
        }
    }
    pub fn arity(self) -> u32 {
        match self {
            Key::Const(_, a) | Key::FVar(_, a) => a,
            Key::Arrow => 1,
            Key::Proj(_, _, a) => 1 + a,
            _ => 0,
        }
    }
}

#[derive(Clone, serde::Serialize, serde::Deserialize)]
struct Node {
    #[serde(deserialize_with = "node_values")]
    vals: Arc<Vec<u32>>,
    star: Option<u32>,
    children: Children,
    /// `children` by key, kept for nodes with many children.
    index: Option<Arc<crate::shared::LayeredCopyMap<Key, u32>>>,
    /// Whether this leaf had a repeated insertion (e.g. `insertVal` replacing an equal proof),
    /// which in Lean 4.37 forces its path out of `.suffix` into `.chain`/`.node`.
    #[serde(skip, default)]
    forced: bool,
}

impl Default for Node {
    fn default() -> Self {
        Self { vals: empty_values(), star: None, children: Children::Empty, index: None, forced: false }
    }
}

impl Node {
    /// Clone an inherited zygote node into lane-owned storage without mutating inherited buffers on future edits.
    fn clone_for_lane_edit(&self) -> Self {
        let vals = if self.vals.is_empty() { empty_values() } else { Arc::new((*self.vals).clone()) };
        let children = match &self.children {
            Children::Empty => Children::Empty,
            Children::Small(xs) => Children::Small(Arc::new((**xs).clone())),
            Children::Large(xs) => Children::Large(Arc::new((**xs).clone())),
        };
        let index = self.index.as_ref().map(|idx| {
            let mut copy = (**idx).clone();
            copy.freeze_for_lane();
            Arc::new(copy)
        });
        Self { vals, star: self.star, children, index, forced: self.forced }
    }
}

fn empty_values() -> Arc<Vec<u32>> {
    thread_local! { static EMPTY: Arc<Vec<u32>> = Arc::new(Vec::new()); }
    EMPTY.with(Clone::clone)
}

fn node_values<'de, D: serde::Deserializer<'de>>(deserializer: D) -> Result<Arc<Vec<u32>>, D::Error> {
    let values = <Vec<u32> as serde::Deserialize>::deserialize(deserializer)?;
    Ok(if values.is_empty() { empty_values() } else { Arc::new(values) })
}

/// Short edge lists share one flat allocation. Branching nodes use persistent append storage.
#[derive(Clone, Default)]
enum Children {
    #[default]
    Empty,
    Small(Arc<Vec<(Key, u32)>>),
    Large(Arc<crate::shared::AppendVec<(Key, u32)>>),
}

impl Children {
    fn len(&self) -> usize {
        match self { Self::Empty => 0, Self::Small(xs) => xs.len(), Self::Large(xs) => xs.len() }
    }
    fn is_empty(&self) -> bool { self.len() == 0 }
    fn iter(&self) -> impl Iterator<Item = &(Key, u32)> {
        let (small, large) = match self {
            Self::Empty => (&[][..], None),
            Self::Small(xs) => (xs.as_slice(), None),
            Self::Large(xs) => (&[][..], Some(xs)),
        };
        small.iter().chain(large.into_iter().flat_map(|xs| xs.iter()))
    }
    fn remove(&mut self, key: Key) {
        let edges: Vec<_> = self.iter().copied().filter(|&(current, _)| current != key).collect();
        *self = if edges.is_empty() {
            Self::Empty
        } else if edges.len() < INDEX_MIN {
            Self::Small(Arc::new(edges))
        } else {
            Self::Large(Arc::new(edges.into()))
        };
    }
    fn push(&mut self, value: (Key, u32)) {
        match self {
            Self::Empty => *self = Self::Small(Arc::new(vec![value])),
            Self::Small(xs) if xs.len() + 1 < INDEX_MIN => Arc::make_mut(xs).push(value),
            Self::Small(xs) => {
                let mut edges = crate::shared::AppendVec::from((**xs).clone());
                edges.push(value);
                *self = Self::Large(Arc::new(edges));
            }
            Self::Large(xs) => Arc::make_mut(xs).push(value),
        }
    }
}

impl serde::Serialize for Children {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        use serde::ser::SerializeSeq;
        let mut seq = serializer.serialize_seq(Some(self.len()))?;
        for edge in self.iter() { seq.serialize_element(edge)?; }
        seq.end()
    }
}
impl<'de> serde::Deserialize<'de> for Children {
    fn deserialize<D: serde::Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        let xs = <Vec<(Key, u32)> as serde::Deserialize>::deserialize(deserializer)?;
        Ok(if xs.is_empty() { Self::Empty }
            else if xs.len() < INDEX_MIN { Self::Small(Arc::new(xs)) }
            else { Self::Large(Arc::new(xs.into())) })
    }
}

/// Nodes with at least this many children also index them by key.
const INDEX_MIN: usize = 8;

/// Subtree visibility flags for shared discrimination tries (`InstTrie`, `SimpMatchTree`).
const VIS_COMPUTED: u8 = 1;
const VIS_SUBTREE: u8 = 2;
const VIS_CHILDREN: u8 = 4;

/// Lazy per-node subtree visibility cache for one trie and view.
#[derive(Default)]
struct FlatVisCache<K> {
    key: K,
    states: Vec<u8>,
}

impl<K: PartialEq> FlatVisCache<K> {
    fn prepare(&mut self, key: K, len: usize) -> &mut [u8] {
        if self.key != key || self.states.len() != len {
            self.key = key;
            self.states.clear();
            self.states.resize(len, 0);
        }
        &mut self.states
    }
}

/// Lazy visibility in the imported trees, independent of the current declaration.
/// Instances use the view's immutable bitset. Simp theorems use module access and
/// open namespaces, with a separate tree for each attribute and phase.
#[derive(Default)]
pub(super) struct TrieVisibility {
    inst_base: FlatVisCache<(u64, u64)>,
    inst_added: FlatVisCache<(u64, u64)>,
    view: crate::modules::EntryView,
    active: Vec<Name>,
    image: u64,
    mapped: FxHashMap<(Name, bool), Vec<u8>>,
    added: FxHashMap<(Name, bool), FlatVisCache<u64>>,
}

impl TrieVisibility {
    fn prepare_simp(&mut self, visible: Option<&crate::modules::ModuleSet>, modules: Option<&crate::modules::Modules>, active: &[Name]) {
        if self.view.update(visible, modules) || self.active != active {
            self.mapped.clear();
            self.added.clear();
            self.active.clear();
            self.active.extend_from_slice(active);
        }
    }

    fn mapped_states(&mut self, image: u64, name: Name, post: bool, len: usize) -> &mut [u8] {
        if self.image != image {
            self.mapped.clear();
            self.image = image;
        }
        let states = self.mapped.entry((name, post)).or_insert_with(|| vec![0; len]);
        assert_eq!(states.len(), len);
        states
    }
}

pub(crate) fn next_trie_version() -> u64 {
    static NEXT: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(1);
    NEXT.fetch_add(1, std::sync::atomic::Ordering::Relaxed)
}

/// What the matchers read of a discrimination tree, whose root is node 0: an in-memory [`Trie`] or a
/// [`FlatTrie`] mapped from a snapshot.
pub trait TrieRead {
    fn vals(&self, n: u32) -> &[u32];
    fn star(&self, n: u32) -> Option<u32>;
    /// The children of `n` other than the star, in the order they were inserted.
    fn children(&self, n: u32) -> impl Iterator<Item = (Key, u32)> + '_;
    fn child(&self, n: u32, k: Key) -> Option<u32>;
    /// Whether `n` has no children, the star included.
    fn is_leaf(&self, n: u32) -> bool;
    /// Whether `n` was forced out of Lean 4.37's `.suffix` representation (e.g. by replacing an
    /// equal proof in place).
    fn is_forced(&self, _n: u32) -> bool { false }

    fn may_match_prefix(&self, k: Key) -> bool {
        match k {
            Key::Const(c, a) => (0..a).any(|i| self.child(0, Key::Const(c, i)).is_some()),
            Key::FVar(x, a) => (0..a).any(|i| self.child(0, Key::FVar(x, i)).is_some()),
            Key::Proj(s, j, a) => (0..a).any(|i| self.child(0, Key::Proj(s, j, i)).is_some()),
            _ => false,
        }
    }
}

impl TrieRead for Trie {
    #[inline]
    fn vals(&self, n: u32) -> &[u32] {
        &self.node(n).vals
    }
    #[inline]
    fn star(&self, n: u32) -> Option<u32> {
        self.node(n).star
    }
    fn children(&self, n: u32) -> impl Iterator<Item = (Key, u32)> + '_ {
        self.node(n).children.iter().copied()
    }
    #[inline]
    fn child(&self, n: u32, k: Key) -> Option<u32> {
        Trie::child(self, n, k)
    }
    #[inline]
    fn is_leaf(&self, n: u32) -> bool {
        let node = self.node(n);
        node.star.is_none() && node.children.is_empty()
    }
    #[inline]
    fn is_forced(&self, n: u32) -> bool {
        self.node(n).forced
    }
}

trait InstTrieVis: TrieRead {
    fn node_vis(&self, m: &mut Meta, n: u32) -> u8;
}

impl InstTrieVis for FlatTrie<'_> {
    fn node_vis(&self, m: &mut Meta, n: u32) -> u8 {
        m.flat_inst_vis(*self, n)
    }
}

impl InstTrieVis for Trie {
    fn node_vis(&self, m: &mut Meta, n: u32) -> u8 {
        m.added_inst_vis(self, n)
    }
}

/// Shape of a `MatchTree` node's visible outgoing edges.
#[derive(Clone, Copy)]
pub enum ChildShape<N> {
    None,
    One(Key, N),
    Many,
}

/// The part of a discrimination tree used by `getMatch`, including trees
/// whose nodes and values are stored in several backing indexes.
pub trait MatchTree {
    type Node: Copy;
    type Value;

    fn root(&self) -> Self::Node;
    fn push_values(&self, node: Self::Node, out: &mut Vec<Self::Value>);
    fn edge(&self, m: &mut Meta, node: Self::Node, key: Key) -> Option<Self::Node>;
    fn has_children(&self, m: &mut Meta, node: Self::Node) -> bool;
    /// Visible values stored directly at `node`, capped at `2` (distinguishing `0`, `1`, and `>= 2`).
    fn visible_vals_capped(&self, m: &Meta, node: Self::Node) -> usize;
    /// Whether `node` was forced out of Lean 4.37's `.suffix` representation (e.g. repeated insertion
    /// replacing an equal proof in place).
    fn is_forced(&self, node: Self::Node) -> bool;
    /// Visible outgoing edges of `node`: none, one unique `(key, child)`, or more than one.
    fn unique_child(&self, m: &mut Meta, node: Self::Node) -> ChildShape<Self::Node>;
    fn push_child_keys(&self, m: &mut Meta, node: Self::Node, out: &mut Vec<Key>);

    /// Checks whether `node` is a Lean 4.37 `.suffix` subtree — a linear chain with no intermediate
    /// visible values and a single unforced visible value at its leaf.
    /// On failure, returns `Err(steps)` where `steps` is the number of single-child, valueless nodes
    /// starting at `node` before reaching the disqualifying node, so callers can skip redundant
    /// suffix scans along that unique chain.
    fn check_single_suffix(&self, m: &mut Meta, mut node: Self::Node) -> Result<(), usize> {
        let mut steps = 0usize;
        loop {
            let vals = self.visible_vals_capped(m, node);
            match self.unique_child(m, node) {
                ChildShape::None => {
                    return if vals == 1 && !self.is_forced(node) { Ok(()) } else { Err(steps) };
                }
                ChildShape::One(_, next) => {
                    if vals != 0 {
                        return Err(steps);
                    }
                    steps += 1;
                    node = next;
                }
                ChildShape::Many => return Err(steps),
            }
        }
    }

    fn may_match_prefix(&self, m: &mut Meta, k: Key) -> bool {
        let root = self.root();
        match k {
            Key::Const(c, a) => (0..a).any(|i| self.edge(m, root, Key::Const(c, i)).is_some()),
            Key::FVar(x, a) => (0..a).any(|i| self.edge(m, root, Key::FVar(x, i)).is_some()),
            Key::Proj(s, j, a) => (0..a).any(|i| self.edge(m, root, Key::Proj(s, j, i)).is_some()),
            _ => false,
        }
    }
}

fn match_edge(trie: &(impl TrieRead + ?Sized), node: u32, key: Key) -> Option<u32> {
    if key == Key::Star { trie.star(node) } else { trie.child(node, key) }
}

fn push_child_keys(trie: &(impl TrieRead + ?Sized), node: u32, out: &mut Vec<Key>) {
    out.extend(trie.star(node).map(|_| Key::Star));
    out.extend(trie.children(node).map(|(key, _)| key));
}

impl<Tr: TrieRead + ?Sized> MatchTree for Tr {
    type Node = u32;
    type Value = u32;

    fn root(&self) -> u32 { 0 }
    fn push_values(&self, node: u32, out: &mut Vec<u32>) { out.extend_from_slice(self.vals(node)); }
    fn edge(&self, _m: &mut Meta, node: u32, key: Key) -> Option<u32> { match_edge(self, node, key) }
    fn has_children(&self, _m: &mut Meta, node: u32) -> bool { !self.is_leaf(node) }
    fn visible_vals_capped(&self, _m: &Meta, node: u32) -> usize { self.vals(node).len().min(2) }
    fn is_forced(&self, node: u32) -> bool { TrieRead::is_forced(self, node) }
    fn unique_child(&self, _m: &mut Meta, node: u32) -> ChildShape<u32> {
        let mut only = self.star(node).map(|s| (Key::Star, s));
        for (k, c) in self.children(node) {
            if only.is_some() {
                return ChildShape::Many;
            }
            only = Some((k, c));
        }
        match only {
            None => ChildShape::None,
            Some((k, c)) => ChildShape::One(k, c),
        }
    }
    fn push_child_keys(&self, _m: &mut Meta, node: u32, out: &mut Vec<Key>) { push_child_keys(self, node, out) }
}

#[derive(Clone, Copy)]
pub(crate) enum SimpMatch {
    Set(u32),
    Local(u32),
}

/// A simp theorem tree can contain mapped imports, new entries in that set, and
/// local arguments. Walk their shared visible paths together, in insertion order at a leaf.
pub(crate) struct SimpMatchTree<'a> {
    pub mapped: Option<crate::info::FlatSet<'a>>,
    pub added: Option<(Name, &'a crate::info::SimpSet)>,
    pub local: Option<&'a Trie>,
    pub post: bool,
    pub active: &'a [Name],
}

impl<'a> SimpMatchTree<'a> {
    fn mapped_trie(&self) -> Option<FlatTrie<'a>> {
        self.mapped.map(|f| if self.post { f.post } else { f.pre })
    }
    fn added_trie(&self) -> Option<&'a Trie> {
        self.added.map(|(_, s)| if self.post { &s.post } else { &s.pre }).filter(|t| !t.is_empty())
    }
    fn added_from(&self) -> u32 {
        self.mapped.map_or(0, |f| f.len())
    }
    fn mapped_vis(&self, m: &mut Meta, n: u32) -> u8 {
        let Some(set) = self.mapped else { return VIS_COMPUTED };
        let flat = if self.post { set.post } else { set.pre };
        let active = self.active;
        let visible = &m.visible;
        let modules = &m.modules;
        let names = &m.st.names;
        m.trie_visibility.prepare_simp(visible.as_ref(), modules.as_ref(), active);
        let states = m.trie_visibility.mapped_states(flat.image, set.attr(), self.post, flat.nodes.len());
        fn compute(
            flat: FlatTrie<'_>,
            set: crate::info::FlatSet<'_>,
            n: u32,
            states: &mut [u8],
            active: &[Name],
            visible: &Option<crate::modules::ModuleSet>,
            modules: &Option<crate::modules::Modules>,
            names: &Names,
        ) -> u8 {
            let s = states[n as usize];
            if s != 0 {
                return s;
            }
            let has_child = flat.star(n).is_some_and(|c| compute(flat, set, c, states, active, visible, modules, names) & VIS_SUBTREE != 0)
                || flat.children(n).any(|(_, c)| compute(flat, set, c, states, active, visible, modules, names) & VIS_SUBTREE != 0);
            let has_sub = has_child
                || flat.vals(n).iter().any(|&i| {
                    let t = set.thm(i);
                    t.scope.is_none_or(|ns| active.contains(&ns)) && entry_visible(visible, modules, names, t.module, t.origin)
                });
            let s = VIS_COMPUTED | (if has_sub { VIS_SUBTREE } else { 0 }) | (if has_child { VIS_CHILDREN } else { 0 });
            states[n as usize] = s;
            s
        }
        compute(flat, set, n, states, active, visible, modules, names)
    }
    fn added_vis(&self, m: &mut Meta, n: u32) -> u8 {
        let Some((name, set)) = self.added else { return VIS_COMPUTED };
        let trie = if self.post { &set.post } else { &set.pre };
        if trie.is_empty() {
            return VIS_COMPUTED;
        }
        let active = self.active;
        let visible = &m.visible;
        let modules = &m.modules;
        let names = &m.st.names;
        m.trie_visibility.prepare_simp(visible.as_ref(), modules.as_ref(), active);
        let states = m.trie_visibility.added.entry((name, self.post)).or_default().prepare(trie.version, trie.node_count());
        fn compute(
            trie: &Trie,
            set: &crate::info::SimpSet,
            n: u32,
            states: &mut [u8],
            active: &[Name],
            visible: &Option<crate::modules::ModuleSet>,
            modules: &Option<crate::modules::Modules>,
            names: &Names,
        ) -> u8 {
            let s = states[n as usize];
            if s != 0 {
                return s;
            }
            let node = trie.node(n);
            let has_child = node.star.is_some_and(|c| compute(trie, set, c, states, active, visible, modules, names) & VIS_SUBTREE != 0)
                || node.children.iter().any(|&(_, c)| compute(trie, set, c, states, active, visible, modules, names) & VIS_SUBTREE != 0);
            let has_sub = has_child
                || node.vals.iter().any(|&i| {
                    let t = set.thm(i);
                    t.scope.is_none_or(|ns| active.contains(&ns)) && entry_visible(visible, modules, names, t.module, t.origin)
                });
            let s = VIS_COMPUTED | (if has_sub { VIS_SUBTREE } else { 0 }) | (if has_child { VIS_CHILDREN } else { 0 });
            states[n as usize] = s;
            s
        }
        compute(trie, set, n, states, active, visible, modules, names)
    }
}

#[inline]
fn entry_visible(
    visible: &Option<crate::modules::ModuleSet>,
    modules: &Option<crate::modules::Modules>,
    names: &Names,
    module: u32,
    origin: Name,
) -> bool {
    if module == crate::info::ALWAYS {
        return true;
    }
    let Some(v) = visible.as_ref() else {
        return true;
    };
    let Some(ms) = modules.as_ref() else {
        return v.contains(module);
    };
    ms.sees_entry(v, module, || names.is_private(origin))
}

impl MatchTree for SimpMatchTree<'_> {
    type Node = (Option<u32>, Option<u32>, Option<u32>);
    // The start of the leaf in this lookup's matches distinguishes it from other paths.
    type Value = (SimpMatch, usize);

    fn root(&self) -> Self::Node {
        (self.mapped_trie().map(|_| 0), self.added_trie().map(|_| 0), self.local.map(|_| 0))
    }

    fn push_values(&self, (mapped, added, local): Self::Node, out: &mut Vec<Self::Value>) {
        let leaf = out.len();
        if let Some((trie, node)) = self.mapped_trie().zip(mapped) {
            out.extend(trie.vals(node).iter().map(|&i| (SimpMatch::Set(i), leaf)));
        }
        let added_from = self.added_from();
        if let Some((trie, node)) = self.added_trie().zip(added) {
            out.extend(trie.vals(node).iter().map(|&i| (SimpMatch::Set(added_from + i), leaf)));
        }
        if let Some((trie, node)) = self.local.zip(local) {
            out.extend(trie.vals(node).iter().map(|&i| (SimpMatch::Local(i), leaf)));
        }
    }

    fn edge(&self, m: &mut Meta, (mapped, added, local): Self::Node, key: Key) -> Option<Self::Node> {
        let mapped = self.mapped_trie().zip(mapped).and_then(|(trie, node)| {
            let c = match_edge(&trie, node, key)?;
            (self.mapped_vis(m, c) & VIS_SUBTREE != 0).then_some(c)
        });
        let added = self.added_trie().zip(added).and_then(|(trie, node)| {
            let c = match_edge(trie, node, key)?;
            (self.added_vis(m, c) & VIS_SUBTREE != 0).then_some(c)
        });
        let local = self.local.zip(local).and_then(|(trie, node)| match_edge(trie, node, key));
        (mapped.is_some() || added.is_some() || local.is_some()).then_some((mapped, added, local))
    }

    fn has_children(&self, m: &mut Meta, (mapped, added, local): Self::Node) -> bool {
        mapped.is_some_and(|node| self.mapped_vis(m, node) & VIS_CHILDREN != 0)
            || added.is_some_and(|node| self.added_vis(m, node) & VIS_CHILDREN != 0)
            || self.local.zip(local).is_some_and(|(trie, node)| !trie.is_leaf(node))
    }

    fn visible_vals_capped(&self, m: &Meta, (mapped, added, local): Self::Node) -> usize {
        let mut count = 0usize;
        if let (Some(set), Some(trie), Some(node)) = (self.mapped, self.mapped_trie(), mapped) {
            for &i in trie.vals(node) {
                let t = set.thm(i);
                if t.scope.is_none_or(|ns| self.active.contains(&ns))
                    && entry_visible(&m.visible, &m.modules, &m.st.names, t.module, t.origin)
                {
                    count += 1;
                    if count >= 2 {
                        return 2;
                    }
                }
            }
        }
        if let (Some((_, set)), Some(trie), Some(node)) = (self.added, self.added_trie(), added) {
            for &i in trie.vals(node) {
                let t = set.thm(i);
                if t.scope.is_none_or(|ns| self.active.contains(&ns))
                    && entry_visible(&m.visible, &m.modules, &m.st.names, t.module, t.origin)
                {
                    count += 1;
                    if count >= 2 {
                        return 2;
                    }
                }
            }
        }
        if let Some((trie, node)) = self.local.zip(local) {
            count += trie.vals(node).len();
        }
        count.min(2)
    }

    fn is_forced(&self, (_mapped, _added, local): Self::Node) -> bool {
        self.local.zip(local).is_some_and(|(trie, node)| TrieRead::is_forced(trie, node))
    }

    fn unique_child(&self, m: &mut Meta, (mapped, added, local): Self::Node) -> ChildShape<Self::Node> {
        let mut only: Option<Key> = None;
        let mut see = |k: Key| -> bool {
            match only {
                None => {
                    only = Some(k);
                    true
                }
                Some(prev) => prev == k,
            }
        };
        if let Some((trie, node)) = self.mapped_trie().zip(mapped) {
            if let Some(s) = trie.star(node) && self.mapped_vis(m, s) & VIS_SUBTREE != 0 && !see(Key::Star) {
                return ChildShape::Many;
            }
            for (k, c) in trie.children(node) {
                if self.mapped_vis(m, c) & VIS_SUBTREE != 0 && !see(k) {
                    return ChildShape::Many;
                }
            }
        }
        if let Some((trie, node)) = self.added_trie().zip(added) {
            if let Some(s) = trie.star(node) && self.added_vis(m, s) & VIS_SUBTREE != 0 && !see(Key::Star) {
                return ChildShape::Many;
            }
            for (k, c) in trie.children(node) {
                if self.added_vis(m, c) & VIS_SUBTREE != 0 && !see(k) {
                    return ChildShape::Many;
                }
            }
        }
        if let Some((trie, node)) = self.local.zip(local) {
            if trie.star(node).is_some() && !see(Key::Star) {
                return ChildShape::Many;
            }
            for (k, _) in trie.children(node) {
                if !see(k) {
                    return ChildShape::Many;
                }
            }
        }
        match only {
            None => ChildShape::None,
            Some(k) => ChildShape::One(k, self.edge(m, (mapped, added, local), k).expect("visible child key has edge")),
        }
    }

    fn push_child_keys(&self, m: &mut Meta, (mapped, added, local): Self::Node, out: &mut Vec<Key>) {
        if let Some((trie, node)) = self.mapped_trie().zip(mapped) {
            if let Some(s) = trie.star(node) && self.mapped_vis(m, s) & VIS_SUBTREE != 0 {
                out.push(Key::Star);
            }
            for (k, c) in trie.children(node) {
                if self.mapped_vis(m, c) & VIS_SUBTREE != 0 {
                    out.push(k);
                }
            }
        }
        if let Some((trie, node)) = self.added_trie().zip(added) {
            if let Some(s) = trie.star(node) && self.added_vis(m, s) & VIS_SUBTREE != 0 {
                out.push(Key::Star);
            }
            for (k, c) in trie.children(node) {
                if self.added_vis(m, c) & VIS_SUBTREE != 0 {
                    out.push(k);
                }
            }
        }
        if let Some((trie, node)) = self.local.zip(local) {
            push_child_keys(trie, node, out);
        }
    }
}

/// A node of a [`FlatTrie`]: ranges of its arrays.
#[repr(C)]
#[derive(Clone, Copy, bytemuck::Pod, bytemuck::Zeroable)]
pub struct FlatNode {
    vals_start: u32,
    vals_len: u32,
    /// The star child, or `u32::MAX`.
    star: u32,
    kids_start: u32,
    kids_len: u32,
    /// For nodes with at least [`INDEX_MIN`] children, an open-addressing table of them by key in `table`: its
    /// start and power-of-two length (0 for other nodes).
    table_start: u32,
    table_len: u32,
}

impl KeyRec {
    /// A hash fixed across builds, as the tables are written to disk.
    #[inline]
    fn slot(self, len: u32) -> usize {
        let x = (self.tag as u64 | (self.a as u64) << 32).wrapping_mul(0x9E37_79B9_7F4A_7C15) ^ (self.b as u64 | (self.c as u64) << 32);
        (x.wrapping_mul(0xBF58_476D_1CE4_E5B9) >> 32) as usize & (len as usize - 1)
    }
}

#[repr(C)]
#[derive(Clone, Copy, bytemuck::Pod, bytemuck::Zeroable)]
pub struct Kid {
    key: KeyRec,
    node: u32,
}

/// The arrays of flattened tries, which [`FlatTrie`]s view: written by [`Trie::flatten`] into a snapshot.
#[derive(Default)]
pub struct FlatArrays {
    pub nodes: Vec<FlatNode>,
    pub vals: Vec<u32>,
    pub kids: Vec<Kid>,
    /// Slots of the nodes' tables: one more than the child's position in `kids`, 0 for an empty slot.
    pub table: Vec<u32>,
}

/// A discrimination tree read in place: its nodes (numbered from its root) and the arrays they index.
#[derive(Clone, Copy)]
pub struct FlatTrie<'a> {
    /// Identity of the file mapping shared by all its trees.
    pub(crate) image: u64,
    pub nodes: &'a [FlatNode],
    pub vals: &'a [u32],
    pub kids: &'a [Kid],
    pub table: &'a [u32],
}

impl TrieRead for FlatTrie<'_> {
    #[inline]
    fn vals(&self, n: u32) -> &[u32] {
        let x = &self.nodes[n as usize];
        &self.vals[x.vals_start as usize..(x.vals_start + x.vals_len) as usize]
    }
    #[inline]
    fn star(&self, n: u32) -> Option<u32> {
        let s = self.nodes[n as usize].star;
        (s != u32::MAX).then_some(s)
    }
    fn children(&self, n: u32) -> impl Iterator<Item = (Key, u32)> + '_ {
        let x = &self.nodes[n as usize];
        self.kids[x.kids_start as usize..(x.kids_start + x.kids_len) as usize].iter().map(|k| (Key::of_rec(k.key), k.node))
    }
    #[inline]
    fn child(&self, n: u32, k: Key) -> Option<u32> {
        let x = &self.nodes[n as usize];
        let r = k.rec();
        if x.table_len > 0 {
            let t = &self.table[x.table_start as usize..(x.table_start + x.table_len) as usize];
            let mut i = r.slot(x.table_len);
            loop {
                let s = t[i];
                if s == 0 {
                    return None;
                }
                let kd = &self.kids[s as usize - 1];
                if kd.key == r {
                    return Some(kd.node);
                }
                i = (i + 1) & (t.len() - 1);
            }
        }
        self.kids[x.kids_start as usize..(x.kids_start + x.kids_len) as usize].iter().find(|kd| kd.key == r).map(|kd| kd.node)
    }
    #[inline]
    fn is_leaf(&self, n: u32) -> bool {
        let x = &self.nodes[n as usize];
        x.star == u32::MAX && x.kids_len == 0
    }
}

const PAGE_LEN: usize = 16;
const GROUP_LEN: usize = 64;
const GROUP_NODES: usize = PAGE_LEN * GROUP_LEN;
type NodePage = Shared<Vec<Node>>;
type PageGroup = Shared<Vec<NodePage>>;

/// Trie nodes have stable, consecutive numbers. Only the last page and group can be short.
/// A snapshot shares all three levels. An edit copies the directory, group and page on its path
/// the first time that path is written.
#[derive(Clone, Default)]
struct LaneNodes {
    /// Exact 1-bit-per-node bitmap over inherited nodes (`0..frozen_len`) present in `overrides`.
    /// Frozen tries are the unflushed deltas (`Info::simp_data`, `InstTrie::added`) kept bounded by
    /// zygote restaging (`LEAP_SIMP_RESTAGE_THMS`, `LEAP_INST_RESTAGE_NODES`), with one bit per node
    /// of that delta.
    edited_bits: Shared<Vec<u64>>,
    /// Lane-local copies of edited inherited nodes (`n < frozen_len`).
    overrides: im::HashMap<u32, Arc<Node>, rustc_hash::FxBuildHasher>,
    /// Lane-local appended nodes (`n >= frozen_len`), kept out of inherited `groups`.
    tail: Shared<Vec<NodePage>>,
}

#[derive(Clone, Default)]
struct Nodes {
    groups: Shared<Vec<PageGroup>>,
    len: usize,
    /// Inherited zygote node count kept read-only in a forked lane (`0` outside a lane).
    frozen_len: usize,
    /// Lazily allocated on the first lane mutation so read-only frozen tries pay zero lookup/clone overhead.
    lane: Option<Shared<LaneNodes>>,
}

impl Nodes {
    fn freeze_for_lane(&mut self) {
        if self.frozen_len == 0 {
            self.frozen_len = self.len;
        }
    }

    #[inline]
    fn get(&self, n: u32) -> &Node {
        let i = n as usize;
        if let Some(lane) = &self.lane {
            return self.get_layered(lane, i);
        }
        &self.groups[i / GROUP_NODES][i / PAGE_LEN % GROUP_LEN][i % PAGE_LEN]
    }

    #[inline]
    fn get_layered<'a>(&'a self, lane: &'a LaneNodes, i: usize) -> &'a Node {
        if i < self.frozen_len {
            if let Some(&word) = lane.edited_bits.get(i >> 6)
                && (word & (1u64 << (i & 63))) != 0
            {
                return lane.overrides.get(&(i as u32)).expect("edited_bits matches overrides");
            }
            &self.groups[i / GROUP_NODES][i / PAGE_LEN % GROUP_LEN][i % PAGE_LEN]
        } else {
            let j = i - self.frozen_len;
            &lane.tail[j / PAGE_LEN][j % PAGE_LEN]
        }
    }

    fn get_mut(&mut self, n: u32) -> &mut Node {
        let i = n as usize;
        if self.frozen_len == 0 {
            return &mut self.groups[i / GROUP_NODES][i / PAGE_LEN % GROUP_LEN][i % PAGE_LEN];
        }
        let lane = self.lane.get_or_insert_with(Shared::default);
        if i < self.frozen_len {
            let w = i >> 6;
            let bit = 1u64 << (i & 63);
            let edited = lane.edited_bits.get(w).copied().unwrap_or(0) & bit != 0;
            if !edited {
                let orig = &self.groups[i / GROUP_NODES][i / PAGE_LEN % GROUP_LEN][i % PAGE_LEN];
                let copy = orig.clone_for_lane_edit();
                let words = self.frozen_len.div_ceil(64);
                if lane.edited_bits.len() < words {
                    lane.edited_bits.resize(words, 0);
                }
                lane.edited_bits[w] |= bit;
                lane.overrides.insert(n, Arc::new(copy));
            }
            return Arc::make_mut(lane.overrides.get_mut(&n).expect("override node just inserted"));
        }
        let j = i - self.frozen_len;
        &mut lane.tail[j / PAGE_LEN][j % PAGE_LEN]
    }

    fn push(&mut self, node: Node) {
        if self.frozen_len == 0 {
            if self.len.is_multiple_of(GROUP_NODES) {
                self.groups.push(PageGroup::default());
            }
            let group = self.groups.last_mut().unwrap();
            if self.len.is_multiple_of(PAGE_LEN) {
                group.push(NodePage::default());
            }
            group.last_mut().unwrap().push(node);
            self.len += 1;
            return;
        }
        let lane = self.lane.get_or_insert_with(Shared::default);
        let j = self.len - self.frozen_len;
        if j.is_multiple_of(PAGE_LEN) {
            lane.tail.push(NodePage::default());
        }
        lane.tail.last_mut().unwrap().push(node);
        self.len += 1;
    }

    fn iter(&self) -> impl Iterator<Item = &Node> {
        (0..self.len).map(|i| self.get(i as u32))
    }
}

/// Encode the nodes as one sequence in node-number order, independent of page boundaries.
impl serde::Serialize for Nodes {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        use serde::ser::SerializeSeq;
        let mut seq = serializer.serialize_seq(Some(self.len))?;
        for node in self.iter() {
            seq.serialize_element(node)?;
        }
        seq.end()
    }
}

impl<'de> serde::Deserialize<'de> for Nodes {
    fn deserialize<D: serde::Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        struct Visitor;
        impl<'de> serde::de::Visitor<'de> for Visitor {
            type Value = Nodes;
            fn expecting(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
                f.write_str("a sequence of discrimination tree nodes")
            }
            fn visit_seq<A: serde::de::SeqAccess<'de>>(self, mut seq: A) -> Result<Nodes, A::Error> {
                let mut nodes = Nodes::default();
                while let Some(node) = seq.next_element()? {
                    nodes.push(node);
                }
                Ok(nodes)
            }
        }
        deserializer.deserialize_seq(Visitor)
    }
}

#[derive(Clone, serde::Serialize, serde::Deserialize)]
pub struct Trie {
    nodes: Nodes,
    /// Monotonic version bumped on every mutation (for visibility cache invalidation).
    #[serde(skip, default = "next_trie_version")]
    version: u64,
}

impl Default for Trie {
    fn default() -> Trie {
        Trie::new()
    }
}

/// Parse a name rendered by `Name.toString` (with `«»` escapes).
pub fn parse_name(names: &mut Names, s: &str) -> Name {
    let mut n = Name::ANON;
    let mut cur = String::new();
    let mut esc = false;
    let mut escaped_comp = false;
    for ch in s.chars() {
        match ch {
            '«' => {
                esc = true;
                escaped_comp = true;
            }
            '»' => esc = false,
            '.' if !esc => {
                n = push_comp(names, n, &cur, escaped_comp);
                cur.clear();
                escaped_comp = false;
            }
            c => cur.push(c),
        }
    }
    push_comp(names, n, &cur, escaped_comp)
}

fn push_comp(names: &mut Names, n: Name, c: &str, escaped: bool) -> Name {
    if !escaped && !c.is_empty() && c.bytes().all(|b| b.is_ascii_digit()) {
        names.num(n, c.parse().unwrap())
    } else {
        names.str(n, c)
    }
}

/// Decode the string spelling that Lean's `keyToString` puts after `lit:`.
pub(crate) fn quoted_literal(s: &str) -> Option<String> {
    if s.len() < 2 || !s.starts_with('"') || !s.ends_with('"') { return None; }
    crate::elab::syntax_cmds::decode_str(s)
}

impl Key {
    pub(crate) fn string(names: &mut Names, value: &str) -> Self {
        Key::Str(names.str(Name::ANON, value))
    }

    pub(crate) fn string_expr(st: &mut crate::env::Store, i: u32) -> Self {
        Self::string(&mut st.names, &st.ex.strs[i as usize])
    }
}

pub fn parse_key(names: &mut Names, big_lits: &mut FxHashMap<num_bigint::BigUint, u32>, s: &str) -> Key {
    match s {
        "*" => return Key::Star,
        "other" => return Key::Other,
        "arrow" => return Key::Arrow,
        _ => {}
    }
    if let Some(r) = s.strip_prefix("const:") {
        let (n, a) = r.rsplit_once(':').unwrap();
        return Key::Const(parse_name(names, n), a.parse().unwrap());
    }
    if let Some(r) = s.strip_prefix("proj:") {
        let (r, a) = r.rsplit_once(':').unwrap();
        let (n, i) = r.rsplit_once(':').unwrap();
        return Key::Proj(parse_name(names, n), i.parse().unwrap(), a.parse().unwrap());
    }
    if let Some(r) = s.strip_prefix("lit:") {
        if let Ok(k) = r.parse() {
            return Key::Lit(k);
        }
        return match r.parse::<num_bigint::BigUint>() {
            Ok(b) => {
                let n = big_lits.len() as u32;
                Key::BigLit(*big_lits.entry(b).or_insert(n))
            }
            Err(_) => quoted_literal(r).map_or(Key::Other, |v| Key::string(names, &v)),
        };
    }
    Key::Other
}

impl Trie {
    pub fn new() -> Trie {
        thread_local! {
            static EMPTY: Trie = {
                let mut nodes = Nodes::default();
                nodes.push(Node::default());
                Trie { nodes, version: 0 }
            };
        }
        EMPTY.with(Clone::clone)
    }

    pub fn freeze_for_lane(&mut self) {
        self.nodes.freeze_for_lane();
    }

    #[inline]
    fn node(&self, n: u32) -> &Node {
        self.nodes.get(n)
    }

    fn edit<R>(&mut self, n: u32, f: impl FnOnce(&mut Node) -> R) -> R {
        self.version = next_trie_version();
        f(self.nodes.get_mut(n))
    }

    fn push_node(&mut self) -> u32 {
        let n = self.nodes.len as u32;
        self.version = next_trie_version();
        self.nodes.push(Node::default());
        n
    }
    pub fn insert(&mut self, keys: &[Key], v: u32) {
        let n = self.ensure_leaf(keys);
        self.edit(n, |node| Arc::make_mut(&mut node.vals).push(v));
    }

    pub(crate) fn edit_leaf<V>(&mut self, keys: &[Key], edit: impl FnOnce(&mut Vec<u32>) -> V) -> V {
        let node = self.ensure_leaf(keys);
        self.edit(node, |node| edit(Arc::make_mut(&mut node.vals)))
    }

    /// Replace a caller's changed instance leaf, pruning paths with no values or descendants.
    pub(crate) fn replace_leaf(&mut self, keys: &[Key], values: Vec<u32>) {
        self.replace_leaf_preserving(keys, values, |_| false);
    }

    /// Unlink empty leaf nodes back up `parents` until a kept, branching, or valued node is reached.
    fn prune_empty_path(&mut self, mut node: u32, parents: &[(u32, Key)], keep: impl Fn(u32) -> bool) {
        for &(parent, key) in parents.iter().rev() {
            if keep(node) || !self.is_leaf(node) || !self.vals(node).is_empty() {
                break;
            }
            self.edit(parent, |entry| {
                if key == Key::Star {
                    entry.star = None;
                } else {
                    entry.children.remove(key);
                    if entry.children.len() < INDEX_MIN {
                        entry.index = None;
                    } else if let Some(index) = &mut entry.index {
                        Arc::make_mut(index).remove(&key);
                    }
                }
            });
            node = parent;
        }
    }

    /// Like [`Trie::replace_leaf`], but never unlinks any node for which `keep(node)` is true.
    fn replace_leaf_preserving(&mut self, keys: &[Key], values: Vec<u32>, keep: impl Fn(u32) -> bool) {
        if !values.is_empty() {
            self.edit_leaf(keys, |leaf| *leaf = values);
            return;
        }

        let mut node = 0;
        let mut parents = smallvec::SmallVec::<[(u32, Key); 8]>::new();
        for &key in keys {
            let next = if key == Key::Star { self.star(node) } else { self.child(node, key) };
            let Some(next) = next else { return };
            parents.push((node, key));
            node = next;
        }
        self.edit(node, |leaf| {
            Arc::make_mut(&mut leaf.vals).clear();
            leaf.forced = false;
        });
        self.prune_empty_path(node, &parents, keep);
    }

    fn ensure_leaf(&mut self, keys: &[Key]) -> u32 {
        let mut node = 0;
        for &key in keys {
            node = self.child_or_new(node, key);
        }
        node
    }
    /// Mark the leaf at `keys` as forced out of Lean 4.37's `.suffix` representation (e.g. after
    /// `insertVal` replaces an equal proof in place), so wildcard reduction still runs along its path.
    pub(crate) fn mark_forced(&mut self, keys: &[Key]) {
        let mut n = 0u32;
        for &k in keys {
            let Some(next) = (if k == Key::Star { self.node(n).star } else { self.child(n, k) }) else {
                return;
            };
            n = next;
        }
        self.edit(n, |node| node.forced = true);
    }
    /// Remove `v` from the leaf of `keys`, pruning empty paths left behind.
    pub fn remove(&mut self, keys: &[Key], v: u32) {
        let mut n = 0u32;
        let mut parents = smallvec::SmallVec::<[(u32, Key); 8]>::new();
        for &k in keys {
            let next = if k == Key::Star { self.node(n).star } else { self.child(n, k) }.expect("inserted keys");
            parents.push((n, k));
            n = next;
        }
        self.edit(n, |node| Arc::make_mut(&mut node.vals).retain(|&x| x != v));
        self.prune_empty_path(n, &parents, |_| false);
    }
    /// Remove `v`, the last value inserted at the leaf of `keys`, pruning empty paths left behind.
    pub fn pop(&mut self, keys: &[Key], v: u32) {
        let mut n = 0u32;
        let mut parents = smallvec::SmallVec::<[(u32, Key); 8]>::new();
        for &k in keys {
            let next = if k == Key::Star { self.node(n).star } else { self.child(n, k) }.expect("inserted keys");
            parents.push((n, k));
            n = next;
        }
        assert_eq!(self.edit(n, |node| Arc::make_mut(&mut node.vals).pop()), Some(v));
        self.prune_empty_path(n, &parents, |_| false);
    }
    fn child_or_new(&mut self, n: u32, k: Key) -> u32 {
        if k == Key::Star {
            if let Some(c) = self.node(n).star {
                return c;
            }
            let c = self.push_node();
            self.edit(n, |node| node.star = Some(c));
            return c;
        }
        if let Some(c) = self.child(n, k) {
            return c;
        }
        let c = self.push_node();
        self.edit(n, |node| {
            node.children.push((k, c));
            if node.children.len() == INDEX_MIN {
                node.index = Some(Arc::new(node.children.iter().copied().collect()));
            } else if let Some(index) = &mut node.index {
                Arc::make_mut(index).insert(k, c);
            }
        });
        c
    }
    fn child(&self, n: u32, k: Key) -> Option<u32> {
        let node = self.node(n);
        if let Some(index) = &node.index {
            return index.get(&k).copied();
        }
        node.children.iter().find(|(k2, _)| *k2 == k).map(|&(_, c)| c)
    }
    /// Append the trie to `out`, its root first: the range of `out.nodes` it takes.
    pub fn flatten(&self, out: &mut FlatArrays) -> (u32, u32) {
        let start = out.nodes.len() as u32;
        for node in self.nodes.iter() {
            let kids_start = out.kids.len() as u32;
            out.kids.extend(node.children.iter().map(|&(k, c)| Kid { key: k.rec(), node: c }));
            let table_start = out.table.len() as u32;
            let table_len = if node.children.len() >= INDEX_MIN { (2 * node.children.len()).next_power_of_two() as u32 } else { 0 };
            out.table.resize(out.table.len() + table_len as usize, 0);
            if table_len > 0 {
                let t = &mut out.table[table_start as usize..];
                for (j, &(k, _)) in node.children.iter().enumerate() {
                    let mut i = k.rec().slot(table_len);
                    while t[i] != 0 {
                        i = (i + 1) & (table_len as usize - 1);
                    }
                    t[i] = kids_start + j as u32 + 1;
                }
            }
            out.nodes.push(FlatNode {
                vals_start: out.vals.len() as u32,
                vals_len: node.vals.len() as u32,
                star: node.star.unwrap_or(u32::MAX),
                kids_start,
                kids_len: node.children.len() as u32,
                table_start,
                table_len,
            });
            out.vals.extend_from_slice(&node.vals);
        }
        (start, self.nodes.len as u32)
    }

    pub fn is_empty(&self) -> bool {
        if self.nodes.len == 0 { return true; }
        let root = self.node(0);
        root.vals.is_empty() && root.star.is_none() && root.children.is_empty()
    }

    pub fn node_count(&self) -> usize {
        self.nodes.len
    }
}

const INST_TRIE_MAGIC: &[u8; 8] = b"LEAPINST";

pub(crate) fn validate_flat_trie(nodes: &[FlatNode], vals: &[u32], kids: &[Kid], table: &[u32]) -> Result<(), String> {
    if nodes.is_empty() {
        return Err("flat trie has no root node".into());
    }
    // Track incoming edges across `star` and `kids` so every non-root node has at most one parent
    // and root node 0 has no parent (prevents shared DAG nodes causing exponential merge expansion).
    let mut has_parent = vec![false; nodes.len()];
    for (i, n) in nodes.iter().enumerate() {
        let v_end = (n.vals_start as usize).checked_add(n.vals_len as usize)
            .ok_or_else(|| format!("node {i} vals overflow"))?;
        if v_end > vals.len() {
            return Err(format!("node {i} vals out of bounds"));
        }
        if n.star != u32::MAX {
            let c = n.star as usize;
            if c >= nodes.len() {
                return Err(format!("node {i} star out of bounds"));
            }
            if c == 0 || has_parent[c] {
                return Err(format!("node {i} star shares or re-enters node {c}"));
            }
            has_parent[c] = true;
        }
        let k_start = n.kids_start as usize;
        let k_end = k_start.checked_add(n.kids_len as usize)
            .ok_or_else(|| format!("node {i} kids overflow"))?;
        if k_end > kids.len() {
            return Err(format!("node {i} kids out of bounds"));
        }
        for k in &kids[k_start..k_end] {
            let c = k.node as usize;
            if k.key.tag > 8 || c >= nodes.len() {
                return Err(format!("node {i} invalid kid"));
            }
            if c == 0 || has_parent[c] {
                return Err(format!("node {i} kid shares or re-enters node {c}"));
            }
            has_parent[c] = true;
        }
        if n.table_len > 0 {
            let t_len = n.table_len as usize;
            if !t_len.is_power_of_two() {
                return Err(format!("node {i} table_len not power of two"));
            }
            let t_start = n.table_start as usize;
            let t_end = t_start.checked_add(t_len)
                .ok_or_else(|| format!("node {i} table overflow"))?;
            if t_end > table.len() {
                return Err(format!("node {i} table out of bounds"));
            }
            let t = &table[t_start..t_end];
            let mut has_empty = false;
            let mut occupied = 0usize;
            for &entry in t {
                if entry == 0 {
                    has_empty = true;
                } else {
                    occupied += 1;
                    let kid_idx = (entry - 1) as usize;
                    if kid_idx < k_start || kid_idx >= k_end {
                        return Err(format!("node {i} table entry out of bounds"));
                    }
                }
            }
            if !has_empty {
                return Err(format!("node {i} table has no empty slot"));
            }
            if occupied != n.kids_len as usize {
                return Err(format!("node {i} table occupancy {occupied} != {}", n.kids_len));
            }
            let mask = t_len - 1;
            for kid_idx in k_start..k_end {
                let r = kids[kid_idx].key;
                let mut slot = r.slot(n.table_len);
                loop {
                    let entry = t[slot];
                    if entry == 0 {
                        return Err(format!("node {i} table missing kid {kid_idx}"));
                    }
                    let s_idx = (entry - 1) as usize;
                    if kids[s_idx].key == r {
                        if s_idx != kid_idx {
                            return Err(format!("node {i} duplicate key in table for kid {kid_idx}"));
                        }
                        break;
                    }
                    slot = (slot + 1) & mask;
                }
            }
        }
    }
    // Check acyclicity (rejects self-loops and cycles across `star` and `kids` edges).
    // 0 = unvisited, 1 = on active stack, 2 = finished.
    let mut state = vec![0u8; nodes.len()];
    let mut stack: Vec<(usize, bool)> = Vec::new();
    for start in 0..nodes.len() {
        if state[start] != 0 {
            continue;
        }
        stack.push((start, false));
        while let Some((u, exiting)) = stack.pop() {
            if exiting {
                state[u] = 2;
                continue;
            }
            if state[u] == 2 {
                continue;
            }
            state[u] = 1;
            stack.push((u, true));
            let n = &nodes[u];
            if n.star != u32::MAX {
                let c = n.star as usize;
                if state[c] == 1 {
                    return Err(format!("node {u} star creates a cycle to {c}"));
                }
                if state[c] == 0 {
                    stack.push((c, false));
                }
            }
            let k_start = n.kids_start as usize;
            let k_end = k_start + n.kids_len as usize;
            for k in &kids[k_start..k_end] {
                let c = k.node as usize;
                if state[c] == 1 {
                    return Err(format!("node {u} kid creates a cycle to {c}"));
                }
                if state[c] == 0 {
                    stack.push((c, false));
                }
            }
        }
    }
    Ok(())
}

/// A file-backed flat discrimination tree mapped read-only from disk.
#[derive(Clone)]
struct MappedFlatTrie {
    image: u64,
    nodes: std::ops::Range<usize>,
    vals: std::ops::Range<usize>,
    kids: std::ops::Range<usize>,
    table: std::ops::Range<usize>,
    node_count: usize,
    backing: std::sync::Arc<memmap2::Mmap>,
}

impl MappedFlatTrie {
    #[inline]
    fn flat(&self) -> FlatTrie<'_> {
        let data: &[u8] = &self.backing;
        FlatTrie {
            image: self.image,
            nodes: bytemuck::cast_slice(&data[self.nodes.clone()]),
            vals: bytemuck::cast_slice(&data[self.vals.clone()]),
            kids: bytemuck::cast_slice(&data[self.kids.clone()]),
            table: bytemuck::cast_slice(&data[self.table.clone()]),
        }
    }

    fn save(base: Option<FlatTrie<'_>>, added: &Trie, path: &std::path::Path, stamp: u64, schema: u64) -> std::io::Result<()> {
        use std::io::{Seek, SeekFrom, Write};
        let parent = path.parent().filter(|p| !p.as_os_str().is_empty()).unwrap_or_else(|| std::path::Path::new("."));
        crate::env::replace_with(path, |file| {
            let mut w = std::io::BufWriter::with_capacity(1 << 16, file);
            let mut header = [0u8; 56];
            header[..8].copy_from_slice(INST_TRIE_MAGIC);
            header[8..16].copy_from_slice(&stamp.to_le_bytes());
            header[16..24].copy_from_slice(&schema.to_le_bytes());
            w.write_all(&header)?;
            let mut stream = FlatStream::new(parent, u32::try_from(header.len()).expect("header fits in u32"))?;
            let mut scratch = FlattenScratch::default();
            let (start, len) = flatten_merged_stream(base, Some(added), 0, &mut w, &mut stream, &mut scratch)?;
            debug_assert_eq!(start, 0);
            debug_assert_eq!(len, stream.nodes_len);
            let ranges = stream.finish_into(&mut w)?;
            for (i, (off, slen)) in ranges.into_iter().enumerate() {
                header[24 + 8 * i..28 + 8 * i].copy_from_slice(&off.to_le_bytes());
                header[28 + 8 * i..32 + 8 * i].copy_from_slice(&slen.to_le_bytes());
            }
            w.flush()?;
            w.get_mut().seek(SeekFrom::Start(0))?;
            w.write_all(&header)?;
            w.flush()
        })
    }

    fn try_map(path: &std::path::Path, stamp: u64, schema: u64, validate_contents: bool) -> Result<Self, String> {
        let file = std::fs::File::open(path).map_err(|e| format!("{}: {e}", path.display()))?;
        let mmap = crate::artifact::map_immutable(&file).map_err(|e| format!("{}: {e}", path.display()))?;
        mmap.advise(memmap2::Advice::Random).map_err(|e| format!("{}: {e}", path.display()))?;
        let mmap = std::sync::Arc::new(mmap);
        let data: &[u8] = &mmap;
        if data.len() < 56 || &data[..8] != INST_TRIE_MAGIC {
            return Err(format!("{}: invalid inst trie file", path.display()));
        }
        let saved_stamp = u64::from_le_bytes(data[8..16].try_into().unwrap());
        let saved_schema = u64::from_le_bytes(data[16..24].try_into().unwrap());
        if saved_stamp != stamp {
            return Err(format!("{} was built against another name table; rebuild the snapshot with build-env", path.display()));
        }
        if saved_schema != schema {
            return Err(format!("{} was written by an elaborator with other data types; rebuild it with build-meta", path.display()));
        }
        let array = |i: usize| -> Result<std::ops::Range<usize>, String> {
            let off = u32::from_le_bytes(data[24 + 8 * i..28 + 8 * i].try_into().unwrap()) as usize;
            let len = u32::from_le_bytes(data[28 + 8 * i..32 + 8 * i].try_into().unwrap()) as usize;
            let end = off.checked_add(len).ok_or_else(|| format!("{}: section {i} overflow", path.display()))?;
            if end > data.len() {
                return Err(format!("{}: section {i} out of bounds", path.display()));
            }
            Ok(off..end)
        };
        let nodes = array(0)?;
        let vals = array(1)?;
        let kids = array(2)?;
        let table = array(3)?;
        let nodes_s = bytemuck::try_cast_slice::<u8, FlatNode>(&data[nodes.clone()])
            .map_err(|e| format!("{}: bad nodes alignment/size: {e}", path.display()))?;
        let vals_s = bytemuck::try_cast_slice::<u8, u32>(&data[vals.clone()])
            .map_err(|e| format!("{}: bad vals alignment/size: {e}", path.display()))?;
        let kids_s = bytemuck::try_cast_slice::<u8, Kid>(&data[kids.clone()])
            .map_err(|e| format!("{}: bad kids alignment/size: {e}", path.display()))?;
        let table_s = bytemuck::try_cast_slice::<u8, u32>(&data[table.clone()])
            .map_err(|e| format!("{}: bad table alignment/size: {e}", path.display()))?;
        if validate_contents {
            validate_flat_trie(nodes_s, vals_s, kids_s, table_s)
                .map_err(|e| format!("{}: {e}", path.display()))?;
        }
        let node_count = nodes_s.len();
        Ok(Self { image: next_trie_version(), nodes, vals, kids, table, node_count, backing: mmap })
    }

    fn map(path: &std::path::Path, stamp: u64, schema: u64) -> Self {
        Self::try_map(path, stamp, schema, false).unwrap_or_else(|e| panic!("{e}"))
    }
}

/// The global instance discrimination tree: an optional file-backed immutable [`FlatTrie`] restaged by the zygote,
/// plus a persistent in-memory overlay [`Trie`] for newly installed modules and per-lane local/scoped edits.
#[derive(Clone, Default, serde::Serialize, serde::Deserialize)]
pub struct InstTrie {
    #[serde(skip)]
    base: Option<MappedFlatTrie>,
    added: Trie,
    /// Overlay node indices whose leaf values replace (rather than extend) `base`'s leaf at the same path.
    #[serde(skip)]
    overridden: im::HashSet<u32, rustc_hash::FxBuildHasher>,
}

impl InstTrie {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn freeze_for_lane(&mut self) {
        self.added.freeze_for_lane();
    }

    pub fn node_count(&self) -> usize {
        self.base.as_ref().map_or(0, |b| b.node_count) + self.added.node_count()
    }

    pub fn added_node_count(&self) -> usize {
        self.added.node_count()
    }

    pub fn insert(&mut self, keys: &[Key], v: u32) {
        self.added.insert(keys, v);
    }

    fn base_vals_at(&self, keys: &[Key]) -> Option<&[u32]> {
        let base = self.base.as_ref()?;
        let flat = base.flat();
        let mut node = 0u32;
        for &k in keys {
            node = if k == Key::Star { flat.star(node)? } else { flat.child(node, k)? };
        }
        let x = &flat.nodes[node as usize];
        Some(&flat.vals[x.vals_start as usize..(x.vals_start + x.vals_len) as usize])
    }

    pub(crate) fn edit_leaf<V>(&mut self, keys: &[Key], edit: impl FnOnce(&mut Vec<u32>) -> V) -> V {
        let node = self.added.ensure_leaf(keys);
        if self.base.is_some() && !self.overridden.contains(&node) {
            if let Some(base_vals) = self.base_vals_at(keys) && !base_vals.is_empty() {
                let base_copy = base_vals.to_vec();
                self.added.edit(node, |entry| {
                    let vals = Arc::make_mut(&mut entry.vals);
                    let mut merged = Vec::with_capacity(base_copy.len() + vals.len());
                    merged.extend_from_slice(&base_copy);
                    merged.extend_from_slice(vals);
                    *vals = merged;
                });
                self.overridden.insert(node);
            }
        }
        self.added.edit(node, |entry| edit(Arc::make_mut(&mut entry.vals)))
    }

    pub(crate) fn replace_leaf(&mut self, keys: &[Key], values: Vec<u32>) {
        let has_base = self.base_vals_at(keys).is_some_and(|v| !v.is_empty());
        if has_base {
            let node = self.added.ensure_leaf(keys);
            self.added.edit(node, |entry| *Arc::make_mut(&mut entry.vals) = values);
            self.overridden.insert(node);
        } else if self.overridden.is_empty() {
            self.added.replace_leaf(keys, values);
        } else {
            let overridden = &self.overridden;
            self.added.replace_leaf_preserving(keys, values, |n| overridden.contains(&n));
        }
    }

    /// Save `base` merged with `added` as a flat file at `path`, tagged with `stamp` and `schema`.
    pub fn save(&self, path: &std::path::Path, stamp: u64, schema: u64) -> std::io::Result<()> {
        assert!(self.overridden.is_empty(), "saving InstTrie with local overrides");
        MappedFlatTrie::save(self.base.as_ref().map(MappedFlatTrie::flat), &self.added, path, stamp, schema)
    }

    /// Validate that every node, child, key tag, value range, and open-addressing table in a [`FlatTrie`]
    /// is within bounds and terminates probing.
    pub(crate) fn validate_flat(nodes: &[FlatNode], vals: &[u32], kids: &[Kid], table: &[u32]) -> Result<(), String> {
        validate_flat_trie(nodes, vals, kids, table)
    }

    /// Validate that every leaf value in the mapped base trie is strictly less than `limit`.
    pub(crate) fn validate_vals_lt(&self, limit: usize) -> Result<(), String> {
        let Some(base) = self.base.as_ref() else { return Ok(()) };
        let ft = base.flat();
        for ni in 0..ft.nodes.len() {
            for &v in ft.vals(ni as u32) {
                if (v as usize) >= limit {
                    return Err(format!("instance trie leaf value {v} out of bounds ({limit})"));
                }
            }
        }
        Ok(())
    }

    /// Fallibly map a flat instance trie previously written by [`InstTrie::save`].
    pub fn try_map(path: &std::path::Path, stamp: u64, schema: u64, validate_contents: bool) -> Result<Self, String> {
        Ok(Self {
            base: Some(MappedFlatTrie::try_map(path, stamp, schema, validate_contents)?),
            added: Trie::new(),
            overridden: Default::default(),
        })
    }

    /// Map a flat instance trie previously written by [`InstTrie::save`].
    pub fn map(path: &std::path::Path, stamp: u64, schema: u64) -> Self {
        Self::try_map(path, stamp, schema, false).unwrap_or_else(|e| panic!("{e}"))
    }

    /// Flush `base` merged with `added` into a flat file at `path`, map it as `base`, and clear `added`.
    pub fn restage(&mut self, path: &std::path::Path) -> std::io::Result<usize> {
        assert!(self.overridden.is_empty(), "restage_inst inside a lane with local overrides");
        if self.added.is_empty() {
            return Ok(0);
        }
        let flushed = self.added.node_count();
        MappedFlatTrie::save(self.base.as_ref().map(MappedFlatTrie::flat), &self.added, path, 0, 0)?;
        self.base = None;
        self.added = Trie::new();
        self.base = Some(MappedFlatTrie::map(path, 0, 0));
        Ok(flushed)
    }

    /// Write `base` merged with `added` to a temporary file and atomically rename to `path` (safe from a forked helper).
    pub fn write_restage(&self, path: &std::path::Path) -> std::io::Result<usize> {
        assert!(self.overridden.is_empty(), "restage_inst inside a lane with local overrides");
        if self.added.is_empty() {
            return Ok(0);
        }
        let flushed = self.added.node_count();
        let tmp = path.with_extension("tmp");
        MappedFlatTrie::save(self.base.as_ref().map(MappedFlatTrie::flat), &self.added, &tmp, 0, 0)?;
        std::fs::rename(&tmp, path)?;
        Ok(flushed)
    }

    /// Replace `base` with the mapped file at `path` and clear `added` (replaying any post-snapshot delta afterwards).
    pub fn install_restaged(&mut self, path: &std::path::Path) {
        self.base = None;
        self.added = Trie::new();
        self.base = Some(MappedFlatTrie::map(path, 0, 0));
    }

    /// Values at the 1-key path `[key]` (for tests).
    #[cfg(test)]
    pub(crate) fn child_vals(&self, key: Key) -> Vec<u32> {
        let an = if key == Key::Star { self.added.star(0) } else { self.added.child(0, key) };
        let a_vals = an.map_or(&[][..], |n| self.added.vals(n));
        let b_vals = if an.is_some_and(|n| self.overridden.contains(&n)) {
            &[][..]
        } else {
            self.base_vals_at(&[key]).unwrap_or(&[])
        };
        let mut out = Vec::with_capacity(b_vals.len() + a_vals.len());
        out.extend_from_slice(b_vals);
        out.extend_from_slice(a_vals);
        out
    }
}

/// Flatten `flat` and `added` (whose values are offset by `added_from`) into one contiguous [`FlatTrie`] in `out`,
/// preserving child and leaf value order without constructing an intermediate persistent [`Trie`].
pub fn flatten_merged(flat: Option<FlatTrie<'_>>, added: Option<&Trie>, added_from: u32, out: &mut FlatArrays) -> (u32, u32) {
    let added = added.filter(|a| !a.is_empty());
    match (flat, added) {
        (None, None) => Trie::new().flatten(out),
        (None, Some(a)) => {
            assert_eq!(added_from, 0, "added_from without a mapped base");
            a.flatten(out)
        }
        (Some(f), None) => {
            let start = out.nodes.len() as u32;
            for n in f.nodes {
                let vals_start = out.vals.len() as u32;
                out.vals.extend_from_slice(&f.vals[n.vals_start as usize..(n.vals_start + n.vals_len) as usize]);
                let kids_start = out.kids.len() as u32;
                out.kids.extend_from_slice(&f.kids[n.kids_start as usize..(n.kids_start + n.kids_len) as usize]);
                let table_start = out.table.len() as u32;
                if n.table_len > 0 {
                    out.table.extend(f.table[n.table_start as usize..(n.table_start + n.table_len) as usize].iter().map(|&s| {
                        if s == 0 { 0 } else { (s - 1 - n.kids_start) + kids_start + 1 }
                    }));
                }
                out.nodes.push(FlatNode {
                    vals_start, vals_len: n.vals_len, star: n.star, kids_start, kids_len: n.kids_len, table_start, table_len: n.table_len,
                });
            }
            (start, f.nodes.len() as u32)
        }
        (Some(f), Some(a)) => {
            let start = out.nodes.len() as u32;
            let mut queue: Vec<(Option<u32>, Option<u32>)> = vec![(Some(0), Some(0))];
            let mut cursor = 0;
            let mut merged_kids: Vec<(KeyRec, u32)> = Vec::new();
            while cursor < queue.len() {
                let (fn_opt, an_opt) = queue[cursor];
                cursor += 1;
                let vals_start = out.vals.len() as u32;
                if let Some(fn_id) = fn_opt {
                    out.vals.extend_from_slice(f.vals(fn_id));
                }
                if let Some(an_id) = an_opt {
                    out.vals.extend(a.vals(an_id).iter().map(|&v| added_from + v));
                }
                let vals_len = out.vals.len() as u32 - vals_start;
                let f_star = fn_opt.and_then(|n| f.star(n));
                let a_star = an_opt.and_then(|n| a.star(n));
                let star = if f_star.is_some() || a_star.is_some() {
                    let id = queue.len() as u32;
                    queue.push((f_star, a_star));
                    id
                } else {
                    u32::MAX
                };
                merged_kids.clear();
                if let Some(fn_id) = fn_opt {
                    let fx = &f.nodes[fn_id as usize];
                    for kd in &f.kids[fx.kids_start as usize..(fx.kids_start + fx.kids_len) as usize] {
                        let a_child = an_opt.and_then(|an_id| a.child(an_id, Key::of_rec(kd.key)));
                        let id = queue.len() as u32;
                        queue.push((Some(kd.node), a_child));
                        merged_kids.push((kd.key, id));
                    }
                }
                if let Some(an_id) = an_opt {
                    for (k, a_child) in a.children(an_id) {
                        if fn_opt.is_some_and(|fn_id| f.child(fn_id, k).is_some()) {
                            continue;
                        }
                        let id = queue.len() as u32;
                        queue.push((None, Some(a_child)));
                        merged_kids.push((k.rec(), id));
                    }
                }
                let kids_start = out.kids.len() as u32;
                out.kids.extend(merged_kids.iter().map(|&(key, node)| Kid { key, node }));
                let kids_len = merged_kids.len() as u32;
                let table_start = out.table.len() as u32;
                let table_len = if merged_kids.len() >= INDEX_MIN { (2 * merged_kids.len()).next_power_of_two() as u32 } else { 0 };
                if table_len > 0 {
                    out.table.resize(out.table.len() + table_len as usize, 0);
                    let t = &mut out.table[table_start as usize..];
                    for (j, &(k, _)) in merged_kids.iter().enumerate() {
                        let mut i = k.slot(table_len);
                        while t[i] != 0 {
                            i = (i + 1) & (table_len as usize - 1);
                        }
                        t[i] = kids_start + j as u32 + 1;
                    }
                }
                out.nodes.push(FlatNode { vals_start, vals_len, star, kids_start, kids_len, table_start, table_len });
            }
            (start, queue.len() as u32)
        }
    }
}

/// Create a read-write temporary file in `dir` and unlink it immediately so it leaves no directory entry and
/// releases its page cache as soon as the `File` drops, without using anonymous memory or `shmem`.
fn unlinked_temp(dir: &std::path::Path, tag: &str) -> std::io::Result<std::fs::File> {
    use std::sync::atomic::{AtomicU64, Ordering};
    static NEXT: AtomicU64 = AtomicU64::new(0);
    let pid = std::process::id();
    for _ in 0..64 {
        let seq = NEXT.fetch_add(1, Ordering::Relaxed);
        let p = dir.join(format!(".{tag}.{pid}.{seq}.tmp"));
        match std::fs::OpenOptions::new().read(true).write(true).create_new(true).open(&p) {
            Ok(f) => {
                let _ = std::fs::remove_file(&p);
                return Ok(f);
            }
            Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => continue,
            Err(e) => return Err(e),
        }
    }
    Err(std::io::Error::new(std::io::ErrorKind::AlreadyExists, "could not create temporary stream file"))
}

/// Reusable scratch buffers for [`flatten_merged_stream`], keeping BFS frontier memory bounded across sets.
#[derive(Default)]
pub(crate) struct FlattenScratch {
    queue: std::collections::VecDeque<(u32, u32)>,
    merged_kids: Vec<(KeyRec, u32)>,
    table: Vec<u32>,
}

/// Streams a [`FlatTrie`]'s four arrays (`nodes`, `vals`, `kids`, `table`) straight to disk with bounded heap:
/// `nodes` is written directly into the caller's output file while `vals`, `kids` and `table` stream to three
/// unlinked temporary files in the same directory and are concatenated into the output at [`FlatStream::finish_into`].
pub(crate) struct FlatStream {
    nodes_off: u32,
    pub(crate) nodes_len: u32,
    vals_len: u32,
    kids_len: u32,
    table_len: u32,
    vals: std::io::BufWriter<std::fs::File>,
    kids: std::io::BufWriter<std::fs::File>,
    table: std::io::BufWriter<std::fs::File>,
}

impl FlatStream {
    pub(crate) fn new(dir: &std::path::Path, nodes_off: u32) -> std::io::Result<Self> {
        Ok(Self {
            nodes_off,
            nodes_len: 0,
            vals_len: 0,
            kids_len: 0,
            table_len: 0,
            vals: std::io::BufWriter::with_capacity(1 << 16, unlinked_temp(dir, "trie-vals")?),
            kids: std::io::BufWriter::with_capacity(1 << 16, unlinked_temp(dir, "trie-kids")?),
            table: std::io::BufWriter::with_capacity(1 << 16, unlinked_temp(dir, "trie-table")?),
        })
    }

    #[inline]
    fn push_node<W: std::io::Write>(&mut self, out: &mut W, n: FlatNode) -> std::io::Result<()> {
        out.write_all(bytemuck::bytes_of(&n))?;
        self.nodes_len = self.nodes_len.checked_add(1).expect("flat trie nodes fit in u32");
        Ok(())
    }

    #[inline]
    fn extend_vals(&mut self, xs: &[u32]) -> std::io::Result<()> {
        use std::io::Write;
        if !xs.is_empty() {
            self.vals.write_all(bytemuck::cast_slice(xs))?;
            self.vals_len = self.vals_len.checked_add(xs.len() as u32).expect("flat trie vals fit in u32");
        }
        Ok(())
    }

    #[inline]
    fn push_val(&mut self, x: u32) -> std::io::Result<()> {
        use std::io::Write;
        self.vals.write_all(&x.to_le_bytes())?;
        self.vals_len = self.vals_len.checked_add(1).expect("flat trie vals fit in u32");
        Ok(())
    }

    #[inline]
    fn extend_kids(&mut self, xs: &[Kid]) -> std::io::Result<()> {
        use std::io::Write;
        if !xs.is_empty() {
            self.kids.write_all(bytemuck::cast_slice(xs))?;
            self.kids_len = self.kids_len.checked_add(xs.len() as u32).expect("flat trie kids fit in u32");
        }
        Ok(())
    }

    #[inline]
    fn push_kid(&mut self, k: Kid) -> std::io::Result<()> {
        use std::io::Write;
        self.kids.write_all(bytemuck::bytes_of(&k))?;
        self.kids_len = self.kids_len.checked_add(1).expect("flat trie kids fit in u32");
        Ok(())
    }

    #[inline]
    fn extend_table(&mut self, xs: &[u32]) -> std::io::Result<()> {
        use std::io::Write;
        if !xs.is_empty() {
            self.table.write_all(bytemuck::cast_slice(xs))?;
            self.table_len = self.table_len.checked_add(xs.len() as u32).expect("flat trie table fits in u32");
        }
        Ok(())
    }

    /// Append `vals`, `kids`, and `table` immediately after `nodes` in `out`, returning `(offset, byte_len)` for
    /// `[nodes, vals, kids, table]`.
    pub(crate) fn finish_into<W: std::io::Write>(self, out: &mut W) -> std::io::Result<[(u32, u32); 4]> {
        use std::io::{Seek, SeekFrom};
        let nodes_bytes = u32::try_from(self.nodes_len as usize * std::mem::size_of::<FlatNode>()).expect("nodes bytes fit in u32");
        let vals_bytes = u32::try_from(self.vals_len as usize * std::mem::size_of::<u32>()).expect("vals bytes fit in u32");
        let kids_bytes = u32::try_from(self.kids_len as usize * std::mem::size_of::<Kid>()).expect("kids bytes fit in u32");
        let table_bytes = u32::try_from(self.table_len as usize * std::mem::size_of::<u32>()).expect("table bytes fit in u32");

        let mut at = self.nodes_off.checked_add(nodes_bytes).expect("flat trie offset fits in u32");
        let vals_off = at;
        let mut vf = self.vals.into_inner().map_err(|e| e.into_error())?;
        vf.seek(SeekFrom::Start(0))?;
        let copied = std::io::copy(&mut vf, out)?;
        debug_assert_eq!(copied, vals_bytes as u64);
        drop(vf);
        at = at.checked_add(vals_bytes).expect("flat trie offset fits in u32");

        let kids_off = at;
        let mut kf = self.kids.into_inner().map_err(|e| e.into_error())?;
        kf.seek(SeekFrom::Start(0))?;
        let copied = std::io::copy(&mut kf, out)?;
        debug_assert_eq!(copied, kids_bytes as u64);
        drop(kf);
        at = at.checked_add(kids_bytes).expect("flat trie offset fits in u32");

        let table_off = at;
        let mut tf = self.table.into_inner().map_err(|e| e.into_error())?;
        tf.seek(SeekFrom::Start(0))?;
        let copied = std::io::copy(&mut tf, out)?;
        debug_assert_eq!(copied, table_bytes as u64);
        drop(tf);

        Ok([(self.nodes_off, nodes_bytes), (vals_off, vals_bytes), (kids_off, kids_bytes), (table_off, table_bytes)])
    }
}

/// Streaming version of [`flatten_merged`]: produces identical bytes directly into `out` and `stream` without
/// materializing full-file arrays in heap memory.
pub(crate) fn flatten_merged_stream<W: std::io::Write>(
    flat: Option<FlatTrie<'_>>,
    added: Option<&Trie>,
    added_from: u32,
    out: &mut W,
    stream: &mut FlatStream,
    scratch: &mut FlattenScratch,
) -> std::io::Result<(u32, u32)> {
    let added = added.filter(|a| !a.is_empty());
    match (flat, added) {
        (None, None) => {
            let start = stream.nodes_len;
            stream.push_node(out, FlatNode {
                vals_start: stream.vals_len,
                vals_len: 0,
                star: u32::MAX,
                kids_start: stream.kids_len,
                kids_len: 0,
                table_start: stream.table_len,
                table_len: 0,
            })?;
            Ok((start, 1))
        }
        (None, Some(a)) => {
            assert_eq!(added_from, 0, "added_from without a mapped base");
            let start = stream.nodes_len;
            for node in a.nodes.iter() {
                let kids_start = stream.kids_len;
                for &(k, c) in node.children.iter() {
                    stream.push_kid(Kid { key: k.rec(), node: c })?;
                }
                let table_start = stream.table_len;
                let table_len = if node.children.len() >= INDEX_MIN { (2 * node.children.len()).next_power_of_two() as u32 } else { 0 };
                if table_len > 0 {
                    scratch.table.clear();
                    scratch.table.resize(table_len as usize, 0);
                    for (j, &(k, _)) in node.children.iter().enumerate() {
                        let mut i = k.rec().slot(table_len);
                        while scratch.table[i] != 0 {
                            i = (i + 1) & (table_len as usize - 1);
                        }
                        scratch.table[i] = kids_start + j as u32 + 1;
                    }
                    stream.extend_table(&scratch.table)?;
                }
                let vals_start = stream.vals_len;
                stream.extend_vals(&node.vals)?;
                stream.push_node(out, FlatNode {
                    vals_start,
                    vals_len: node.vals.len() as u32,
                    star: node.star.unwrap_or(u32::MAX),
                    kids_start,
                    kids_len: node.children.len() as u32,
                    table_start,
                    table_len,
                })?;
            }
            Ok((start, a.nodes.len as u32))
        }
        (Some(f), None) => {
            let start = stream.nodes_len;
            for n in f.nodes {
                let vals_start = stream.vals_len;
                stream.extend_vals(&f.vals[n.vals_start as usize..(n.vals_start + n.vals_len) as usize])?;
                let kids_start = stream.kids_len;
                stream.extend_kids(&f.kids[n.kids_start as usize..(n.kids_start + n.kids_len) as usize])?;
                let table_start = stream.table_len;
                if n.table_len > 0 {
                    scratch.table.clear();
                    scratch.table.extend(
                        f.table[n.table_start as usize..(n.table_start + n.table_len) as usize].iter().map(|&s| {
                            if s == 0 { 0 } else { (s - 1 - n.kids_start) + kids_start + 1 }
                        }),
                    );
                    stream.extend_table(&scratch.table)?;
                }
                stream.push_node(out, FlatNode {
                    vals_start, vals_len: n.vals_len, star: n.star, kids_start, kids_len: n.kids_len, table_start, table_len: n.table_len,
                })?;
            }
            Ok((start, f.nodes.len() as u32))
        }
        (Some(f), Some(a)) => {
            const NONE: u32 = u32::MAX;
            let start = stream.nodes_len;
            scratch.queue.clear();
            scratch.queue.push_back((0, 0));
            let mut next_id = 1u32;
            while let Some((fn_raw, an_raw)) = scratch.queue.pop_front() {
                let fn_opt = (fn_raw != NONE).then_some(fn_raw);
                let an_opt = (an_raw != NONE).then_some(an_raw);
                let vals_start = stream.vals_len;
                if let Some(fn_id) = fn_opt {
                    stream.extend_vals(f.vals(fn_id))?;
                }
                if let Some(an_id) = an_opt {
                    for &v in a.vals(an_id) {
                        stream.push_val(added_from + v)?;
                    }
                }
                let vals_len = stream.vals_len - vals_start;
                let f_star = fn_opt.and_then(|n| f.star(n));
                let a_star = an_opt.and_then(|n| a.star(n));
                let star = if f_star.is_some() || a_star.is_some() {
                    let id = next_id;
                    next_id += 1;
                    scratch.queue.push_back((f_star.unwrap_or(NONE), a_star.unwrap_or(NONE)));
                    id
                } else {
                    NONE
                };
                scratch.merged_kids.clear();
                if let Some(fn_id) = fn_opt {
                    let fx = &f.nodes[fn_id as usize];
                    for kd in &f.kids[fx.kids_start as usize..(fx.kids_start + fx.kids_len) as usize] {
                        let a_child = an_opt.and_then(|an_id| a.child(an_id, Key::of_rec(kd.key)));
                        let id = next_id;
                        next_id += 1;
                        scratch.queue.push_back((kd.node, a_child.unwrap_or(NONE)));
                        scratch.merged_kids.push((kd.key, id));
                    }
                }
                if let Some(an_id) = an_opt {
                    for (k, a_child) in a.children(an_id) {
                        if fn_opt.is_some_and(|fn_id| f.child(fn_id, k).is_some()) {
                            continue;
                        }
                        let id = next_id;
                        next_id += 1;
                        scratch.queue.push_back((NONE, a_child));
                        scratch.merged_kids.push((k.rec(), id));
                    }
                }
                let kids_start = stream.kids_len;
                for &(key, node) in &scratch.merged_kids {
                    stream.push_kid(Kid { key, node })?;
                }
                let kids_len = scratch.merged_kids.len() as u32;
                let table_start = stream.table_len;
                let table_len = if scratch.merged_kids.len() >= INDEX_MIN { (2 * scratch.merged_kids.len()).next_power_of_two() as u32 } else { 0 };
                if table_len > 0 {
                    scratch.table.clear();
                    scratch.table.resize(table_len as usize, 0);
                    for (j, &(k, _)) in scratch.merged_kids.iter().enumerate() {
                        let mut i = k.slot(table_len);
                        while scratch.table[i] != 0 {
                            i = (i + 1) & (table_len as usize - 1);
                        }
                        scratch.table[i] = kids_start + j as u32 + 1;
                    }
                    stream.extend_table(&scratch.table)?;
                }
                stream.push_node(out, FlatNode { vals_start, vals_len, star, kids_start, kids_len, table_start, table_len })?;
            }
            Ok((start, next_id))
        }
    }
}

impl Meta {
    /// Lean's `DiscrTree.reduceDT`.
    pub(crate) fn dt_reduce(&mut self, e: Expr, root: bool) -> R<Expr> {
        let mut e = e;
        loop {
            let e1 = self.whnf_core(e)?;
            match self.unfold_definition(e1)? {
                Some(e2) => {
                    if root {
                        let f = self.st.app_fn(e2);
                        let bad = !matches!(self.st.get(f), E::Nat(_) | E::BigNat(_) | E::Str(_) | E::Const(..) | E::FVar(_) | E::Proj(..) | E::Pi(..));
                        if bad {
                            return self.eta_strict_reduce(e1, root);
                        }
                    }
                    e = e2;
                }
                None => return self.eta_strict_reduce(e1, root),
            }
        }
    }
    fn eta_strict_reduce(&mut self, e: Expr, root: bool) -> R<Expr> {
        // `fun xs => f xs` with `f` not mentioning `xs` (Lean's `etaExpandedStrict?`).
        let mut n = 0u32;
        let mut b = e;
        while let E::Lam(_, _, _, body) = self.st.get(b) {
            b = body;
            n += 1;
        }
        if n == 0 {
            return Ok(e);
        }
        let (f, args) = self.st.app_args(b);
        if args.len() < n as usize {
            return Ok(e);
        }
        let k = args.len() - n as usize;
        for (i, &a) in args[k..].iter().enumerate() {
            if self.st.get(a) != E::BVar(n - 1 - i as u32) {
                return Ok(e);
            }
        }
        let g = self.st.apps(f, &args[..k]);
        if self.st.ex.lbr(g) > 0 {
            return Ok(e);
        }
        self.dt_reduce(g, root)
    }

    /// The key of a numeral: a literal, `Nat.zero`, `Nat.succ` of a numeral, or `OfNat.ofNat _ n _`.
    fn numeral_key(&mut self, e: Expr) -> Option<Key> {
        match self.st.get(e) {
            E::Nat(k) => Some(Key::Lit(k)),
            E::BigNat(i) => Some(self.big_lit_key(i)),
            _ => {
                let (f, args) = self.st.app_args(e);
                let c = self.st.const_name(f)?;
                if c == self.k.nat_succ && args.len() == 1 {
                    return match self.numeral_key(args[0])? {
                        Key::Lit(k) => k.checked_add(1).map(Key::Lit),
                        _ => None,
                    };
                }
                if c == self.k.of_nat && args.len() == 3 {
                    return self.numeral_key(args[1]);
                }
                if c == self.k.nat_zero && args.is_empty() {
                    return Some(Key::Lit(0));
                }
                None
            }
        }
    }

    /// The key of a big literal: its index in the literal table, which a literal no key named before joins, so that
    /// the key of a new entry (an instance's) keeps its value.
    fn big_lit_key(&mut self, i: u32) -> Key {
        let v = &self.st.ex.bignats[i as usize];
        if let Some(&k) = self.info.big_lits.get(v) {
            return Key::BigLit(k);
        }
        let (v, n) = (v.clone(), self.info.big_lits.len() as u32);
        self.info.big_lits.insert(v, n);
        Key::BigLit(n)
    }

    /// The key of a query term and its arguments to visit (last first).
    fn dt_key_args(&mut self, e: Expr, root: bool) -> R<(Key, Vec<Expr>)> {
        self.dt_key_args_mode(e, root, false)
    }
    /// The key of `e` and its arguments to visit (last first); in match mode (`getMatch`) a
    /// metavariable is `other`, so that only patterns' wildcards match it.
    fn dt_key_args_mode(&mut self, e: Expr, root: bool, is_match: bool) -> R<(Key, Vec<Expr>)> {
        // Lean reduces each visited discrimination-tree term. Under diagnostics that work contributes
        // to the reduction counters, including traversals of keys seen in an earlier query.
        if self.opts.diagnostics || self.st.ex.has_any_mvar(e) {
            return self.dt_key_args_mode_go(e, root, is_match);
        }
        let mk = (e, root as u32 | (is_match as u32) << 1 | (self.transparency as u32) << 2
            | (!self.opts.reducible_class_field as u32) << 7 | self.cfg.bits() << 8);
        if let Some(r) = self.caches.dt_key.get(&mk) {
            crate::units::unit(crate::units::Path::Traverse);
            return Ok(r.clone());
        }
        let r = self.dt_key_args_mode_go(e, root, is_match)?;
        if self.reduction_complete() {
            self.caches.dt_key.insert(mk, r.clone());
        }
        Ok(r)
    }
    fn dt_key_args_mode_go(&mut self, e: Expr, root: bool, is_match: bool) -> R<(Key, Vec<Expr>)> {
        crate::units::unit(crate::units::Path::Discr);
        let e = self.dt_reduce(e, root)?;
        if !root && let Some(k) = self.numeral_key(e) {
            return Ok((k, Vec::new()));
        }
        let (f, args) = self.st.app_args(e);
        let mut rev: Vec<Expr> = args.iter().rev().copied().collect();
        match self.st.get(f) {
            E::Nat(k) => Ok((Key::Lit(k), Vec::new())),
            E::BigNat(i) => Ok((self.big_lit_key(i), Vec::new())),
            E::Str(i) => Ok((Key::string_expr(&mut self.st, i), Vec::new())),
            E::Const(c, _) => {
                if self.cfg.stuck_ex && self.st.has_mvar(e) {
                    if self.info.red(c) == crate::info::Red::Reducible {
                        return Err(Ex::stuck());
                    }
                    if let Some(mi) = self.info.matchers.get(&c) {
                        let first = (mi.num_params + 1) as usize;
                        let n = mi.num_discrs as usize;
                        if args.iter().skip(first).take(n).any(|&a| self.st.has_mvar(a)) {
                            return Err(Ex::stuck());
                        }
                    } else if self.const_kind_tag(c) == Some(crate::env::Kind::RECURSOR) {
                        return Err(Ex::stuck());
                    }
                }
                Ok((Key::Const(c, args.len() as u32), rev))
            }
            E::FVar(x) => Ok((Key::FVar(self.st.fvar_root(x), args.len() as u32), rev)),
            E::MVar(m) => {
                if is_match {
                    return Ok((Key::Other, Vec::new()));
                }
                if self.cfg.stuck_ex {
                    return Ok((Key::Star, Vec::new()));
                }
                if !self.is_assignable(m) || self.mvars[m as usize].kind == MKind::SyntheticOpaque {
                    Ok((Key::Other, Vec::new()))
                } else {
                    Ok((Key::Star, Vec::new()))
                }
            }
            E::Proj(s, crate::expr::ProjIndex::Small(i), a) => {
                let mut v = vec![a];
                v.append(&mut rev);
                Ok((Key::Proj(s, i, args.len() as u32), v))
            }
            E::Pi(_, _, d, _) => Ok((Key::Arrow, vec![d])),
            _ => Ok((Key::Other, Vec::new())),
        }
    }

    fn flat_inst_vis(&mut self, flat: FlatTrie<'_>, n: u32) -> u8 {
        let key = (flat.image, self.info.instance_view_id());
        let states = self.trie_visibility.inst_base.prepare(key, flat.nodes.len());
        let info = &self.info;
        fn compute(flat: FlatTrie<'_>, n: u32, states: &mut [u8], info: &crate::info::Info) -> u8 {
            let s = states[n as usize];
            if s != 0 {
                return s;
            }
            let has_child = flat.star(n).is_some_and(|c| compute(flat, c, states, info) & VIS_SUBTREE != 0)
                || flat.children(n).any(|(_, c)| compute(flat, c, states, info) & VIS_SUBTREE != 0);
            let has_sub = has_child || flat.vals(n).iter().any(|&v| info.instance_visible(v));
            let s = VIS_COMPUTED | (if has_sub { VIS_SUBTREE } else { 0 }) | (if has_child { VIS_CHILDREN } else { 0 });
            states[n as usize] = s;
            s
        }
        compute(flat, n, states, info)
    }

    fn added_inst_vis(&mut self, trie: &Trie, n: u32) -> u8 {
        let key = (trie.version, self.info.instance_view_id());
        let states = self.trie_visibility.inst_added.prepare(key, trie.node_count());
        let info = &self.info;
        fn compute(trie: &Trie, n: u32, states: &mut [u8], info: &crate::info::Info) -> u8 {
            let s = states[n as usize];
            if s != 0 {
                return s;
            }
            let node = trie.node(n);
            let has_child = node.star.is_some_and(|c| compute(trie, c, states, info) & VIS_SUBTREE != 0)
                || node.children.iter().any(|&(_, c)| compute(trie, c, states, info) & VIS_SUBTREE != 0);
            let has_sub = has_child || node.vals.iter().any(|&v| info.instance_visible(v));
            let s = VIS_COMPUTED | (if has_sub { VIS_SUBTREE } else { 0 }) | (if has_child { VIS_CHILDREN } else { 0 });
            states[n as usize] = s;
            s
        }
        compute(trie, n, states, info)
    }

    fn inst_node_vis(&mut self, trie: &InstTrie, base: FlatTrie<'_>, node: (Option<u32>, Option<u32>)) -> u8 {
        match node {
            (None, None) => VIS_COMPUTED,
            (Some(b), None) => self.flat_inst_vis(base, b),
            (None, Some(a)) => self.added_inst_vis(&trie.added, a),
            // With no replacement leaves, each visibility bit is the union of
            // the two trees' bits. A visible child sets every bit.
            (Some(b), Some(a)) if trie.overridden.is_empty() => {
                let flags = self.flat_inst_vis(base, b);
                if flags & VIS_CHILDREN != 0 { flags } else { flags | self.added_inst_vis(&trie.added, a) }
            }
            (Some(b), Some(a)) => {
                let mut has_child = false;
                let star = (base.star(b), trie.added.star(a));
                if (star.0.is_some() || star.1.is_some()) && self.inst_node_vis(trie, base, star) & VIS_SUBTREE != 0 {
                    has_child = true;
                }
                if !has_child {
                    for (k, ac) in trie.added.children(a) {
                        if self.inst_node_vis(trie, base, (base.child(b, k), Some(ac))) & VIS_SUBTREE != 0 {
                            has_child = true;
                            break;
                        }
                    }
                }
                if !has_child {
                    for (k, bc) in base.children(b) {
                        if trie.added.child(a, k).is_some() {
                            continue;
                        }
                        if self.flat_inst_vis(base, bc) & VIS_SUBTREE != 0 {
                            has_child = true;
                            break;
                        }
                    }
                }
                let has_sub = has_child
                    || trie.added.vals(a).iter().any(|&v| self.info.instance_visible(v))
                    || (!trie.overridden.contains(&a) && base.vals(b).iter().any(|&v| self.info.instance_visible(v)));
                VIS_COMPUTED | (if has_sub { VIS_SUBTREE } else { 0 }) | (if has_child { VIS_CHILDREN } else { 0 })
            }
        }
    }

    /// Candidates of the instance trie (mapped base + overlay) that may unify with `e`, in Lean's traversal order.
    pub fn dt_get_unify_inst(&mut self, trie: &InstTrie, e: Expr) -> R<Vec<u32>> {
        let Some(base) = &trie.base else {
            return self.dt_get_unify_vis(&trie.added, e);
        };
        let flat = base.flat();
        if trie.added.is_empty() && trie.overridden.is_empty() {
            return self.dt_get_unify_vis(&flat, e);
        }
        if self.inst_node_vis(trie, flat, (Some(0), Some(0))) & VIS_SUBTREE == 0 {
            return Ok(Vec::new());
        }
        self.with_transparency(T::Reducible, |m| {
            let (k, args) = m.dt_key_args(e, true)?;
            let mut out = Vec::new();
            if k == Key::Star {
                m.dt_all_inst(trie, flat, (Some(0), Some(0)), &mut out);
                return Ok(out);
            }
            let bs = flat.star(0);
            let as_ = trie.added.star(0);
            if bs.is_some() || as_.is_some() {
                m.dt_push_inst_leaf(trie, flat, (bs, as_), &mut out);
            }
            let bc = flat.child(0, k);
            let ac = trie.added.child(0, k);
            if (bc.is_some() || ac.is_some()) && m.inst_node_vis(trie, flat, (bc, ac)) & VIS_SUBTREE != 0 {
                let mut todo = args;
                m.dt_process_inst(trie, flat, 0, &mut todo, (bc, ac), &mut out)?;
            }
            Ok(out)
        })
    }

    fn dt_push_inst_leaf(&self, trie: &InstTrie, base: FlatTrie<'_>, (bn, an): (Option<u32>, Option<u32>), out: &mut Vec<u32>) {
        let a_vals = an.map_or(&[][..], |n| trie.added.vals(n));
        let b_vals = if an.is_some_and(|n| !trie.overridden.is_empty() && trie.overridden.contains(&n)) {
            &[][..]
        } else {
            bn.map_or(&[][..], |n| base.vals(n))
        };
        self.dt_push_leaf_pair(b_vals, a_vals, out);
    }

    fn dt_sorted_inst_children(&mut self, trie: &InstTrie, base: FlatTrie<'_>, (bn, an): (Option<u32>, Option<u32>)) -> Vec<(Key, (Option<u32>, Option<u32>))> {
        let mut cs: Vec<(Key, (Option<u32>, Option<u32>))> = Vec::new();
        if let Some(b) = bn {
            for (k, bc) in base.children(b) {
                let ac = an.and_then(|a| trie.added.child(a, k));
                if self.inst_node_vis(trie, base, (Some(bc), ac)) & VIS_SUBTREE != 0 {
                    cs.push((k, (Some(bc), ac)));
                }
            }
        }
        if let Some(a) = an {
            for (k, ac) in trie.added.children(a) {
                if bn.is_some_and(|b| base.child(b, k).is_some()) { continue; }
                if self.inst_node_vis(trie, base, (None, Some(ac))) & VIS_SUBTREE != 0 {
                    cs.push((k, (None, Some(ac))));
                }
            }
        }
        cs.sort_by(|x, y| self.dt_key_cmp(x.0, y.0));
        cs
    }

    fn dt_all_inst(&mut self, trie: &InstTrie, base: FlatTrie<'_>, node: (Option<u32>, Option<u32>), out: &mut Vec<u32>) {
        crate::units::unit(crate::units::Path::Traverse);
        self.dt_push_inst_leaf(trie, base, node, out);
        let bs = node.0.and_then(|n| base.star(n));
        let as_ = node.1.and_then(|n| trie.added.star(n));
        if (bs.is_some() || as_.is_some()) && self.inst_node_vis(trie, base, (bs, as_)) & VIS_SUBTREE != 0 {
            self.dt_all_inst(trie, base, (bs, as_), out);
        }
        for (_, c) in self.dt_sorted_inst_children(trie, base, node) {
            self.dt_all_inst(trie, base, c, out);
        }
    }

    fn dt_process_inst(
        &mut self,
        trie: &InstTrie,
        base: FlatTrie<'_>,
        skip: u32,
        todo: &mut Vec<Expr>,
        node: (Option<u32>, Option<u32>),
        out: &mut Vec<u32>,
    ) -> R<()> {
        if skip > 0 {
            crate::units::unit(crate::units::Path::Traverse);
            let bs = node.0.and_then(|n| base.star(n));
            let as_ = node.1.and_then(|n| trie.added.star(n));
            if (bs.is_some() || as_.is_some()) && self.inst_node_vis(trie, base, (bs, as_)) & VIS_SUBTREE != 0 {
                self.dt_process_inst(trie, base, skip - 1, todo, (bs, as_), out)?;
            }
            for (k, c) in self.dt_sorted_inst_children(trie, base, node) {
                self.dt_process_inst(trie, base, skip - 1 + k.arity(), todo, c, out)?;
            }
            return Ok(());
        }
        if todo.is_empty() {
            self.dt_push_inst_leaf(trie, base, node, out);
            return Ok(());
        }
        if self.inst_node_vis(trie, base, node) & VIS_CHILDREN == 0 {
            return Ok(());
        }
        let e = todo.pop().unwrap();
        let (k, args) = self.dt_key_args(e, false)?;
        let bs = node.0.and_then(|n| base.star(n));
        let as_ = node.1.and_then(|n| trie.added.star(n));
        if (bs.is_some() || as_.is_some()) && self.inst_node_vis(trie, base, (bs, as_)) & VIS_SUBTREE != 0 {
            self.dt_process_inst(trie, base, 0, todo, (bs, as_), out)?;
        }
        if k == Key::Star {
            for (k2, c) in self.dt_sorted_inst_children(trie, base, node) {
                self.dt_process_inst(trie, base, k2.arity(), todo, c, out)?;
            }
        } else {
            let bc = node.0.and_then(|n| base.child(n, k));
            let ac = node.1.and_then(|n| trie.added.child(n, k));
            if (bc.is_some() || ac.is_some()) && self.inst_node_vis(trie, base, (bc, ac)) & VIS_SUBTREE != 0 {
                let len = todo.len();
                todo.extend(args);
                self.dt_process_inst(trie, base, 0, todo, (bc, ac), out)?;
                todo.truncate(len);
            }
        }
        todo.push(e);
        Ok(())
    }

    /// Candidates of a single instance trie that may unify with `e`, pruned to visible subtrees.
    fn dt_get_unify_vis<Tr: InstTrieVis>(&mut self, trie: &Tr, e: Expr) -> R<Vec<u32>> {
        if trie.node_vis(self, 0) & VIS_SUBTREE == 0 {
            return Ok(Vec::new());
        }
        self.with_transparency(T::Reducible, |m| {
            let (k, args) = m.dt_key_args(e, true)?;
            let mut out = Vec::new();
            if k == Key::Star {
                // Every visible entry.
                m.dt_all(trie, 0, &mut out);
                return Ok(out);
            }
            if let Some(s) = trie.star(0) {
                m.dt_push_leaf(trie.vals(s), &mut out);
            }
            if let Some(c) = trie.child(0, k) && trie.node_vis(m, c) & VIS_SUBTREE != 0 {
                let mut todo = args;
                m.dt_process(trie, 0, &mut todo, c, &mut out)?;
            }
            Ok(out)
        })
    }
    /// Apply the imported registrations the view sees in module order, with active scope entries at their insertion
    /// positions.
    fn dt_push_leaf(&self, vals: &[u32], out: &mut Vec<u32>) {
        self.dt_push_leaf_pair(vals, &[], out);
    }

    fn dt_push_leaf_pair(&self, a: &[u32], b: &[u32], out: &mut Vec<u32>) {
        let start = out.len();
        out.extend(a.iter().copied().filter(|&index| self.info.instance_visible(index)));
        out.extend(b.iter().copied().filter(|&index| self.info.instance_visible(index)));
        if out.len() - start <= 1 {
            return;
        }
        out[start..].sort_by_key(|&index| self.instance_order(index));
        let mut names = rustc_hash::FxHashMap::default();
        let mut next = start;
        for i in start..out.len() {
            let index = out[i];
            let name = self.info.instances.at(index as usize).name;
            let slot = *names.entry(name).or_insert_with(|| {
                let slot = next;
                next += 1;
                slot
            });
            out[slot] = index;
        }
        out.truncate(next);
    }
    fn dt_all<Tr: InstTrieVis>(&mut self, trie: &Tr, n: u32, out: &mut Vec<u32>) {
        crate::units::unit(crate::units::Path::Traverse);
        self.dt_push_leaf(trie.vals(n), out);
        if let Some(s) = trie.star(n) && trie.node_vis(self, s) & VIS_SUBTREE != 0 {
            self.dt_all(trie, s, out);
        }
        for (_, c) in self.dt_sorted_children(trie, n) {
            self.dt_all(trie, c, out);
        }
    }

    /// The visible children of `n` but the star in the order Lean's trie keeps them (`binInsertM` by `Key.lt`), which
    /// `getUnify` visits when every edge matches.
    fn dt_sorted_children<Tr: InstTrieVis>(&mut self, trie: &Tr, n: u32) -> Vec<(Key, u32)> {
        let mut cs: Vec<(Key, u32)> = trie.children(n).filter(|&(_, c)| trie.node_vis(self, c) & VIS_SUBTREE != 0).collect();
        cs.sort_by(|a, b| self.dt_key_cmp(a.0, b.0));
        cs
    }

    /// Lean's `Key.lt`: by constructor (`star`, `other`, `lit`, `fvar`, `const`, `arrow`, `proj`), constants and
    /// projections by `Name.quickCmp` (hash first), then arity.
    fn dt_key_cmp(&self, a: Key, b: Key) -> std::cmp::Ordering {
        use std::cmp::Ordering;
        fn rank(k: Key) -> u8 {
            match k {
                Key::Star => 0,
                Key::Other => 1,
                Key::Lit(_) | Key::BigLit(_) | Key::Str(_) => 2,
                Key::FVar(..) => 3,
                Key::Const(..) => 4,
                Key::Arrow => 5,
                Key::Proj(..) => 6,
            }
        }
        let names = &self.st.names;
        let quick = |x: Name, y: Name| -> Ordering {
            let (hx, hy) = (crate::elab::hygiene::name_hash(names, x), crate::elab::hygiene::name_hash(names, y));
            hx.cmp(&hy).then_with(|| quick_cmp_aux(names, x, y))
        };
        match (a, b) {
            (Key::Lit(x), Key::Lit(y)) => x.cmp(&y),
            (Key::Str(x), Key::Str(y)) => names.last_str(x).unwrap().cmp(names.last_str(y).unwrap()),
            (Key::Lit(_), Key::BigLit(_) | Key::Str(_)) | (Key::BigLit(_), Key::Str(_)) => Ordering::Less,
            (Key::Str(_) | Key::BigLit(_), Key::Lit(_)) | (Key::Str(_), Key::BigLit(_)) => Ordering::Greater,
            (Key::FVar(x, i), Key::FVar(y, j)) => x.cmp(&y).then(i.cmp(&j)),
            (Key::Const(x, i), Key::Const(y, j)) => quick(x, y).then(i.cmp(&j)),
            (Key::Proj(x, i, k), Key::Proj(y, j, l)) => quick(x, y).then(i.cmp(&j)).then(k.cmp(&l)),
            _ => rank(a).cmp(&rank(b)),
        }
    }
    /// Lean's `getUnify` traversal from node `n`, with `todo` the terms still to match (restored on return).
    fn dt_process<Tr: InstTrieVis>(&mut self, trie: &Tr, skip: u32, todo: &mut Vec<Expr>, n: u32, out: &mut Vec<u32>) -> R<()> {
        if skip > 0 {
            crate::units::unit(crate::units::Path::Traverse);
            if let Some(s) = trie.star(n) && trie.node_vis(self, s) & VIS_SUBTREE != 0 {
                self.dt_process(trie, skip - 1, todo, s, out)?;
            }
            for (k, c) in self.dt_sorted_children(trie, n) {
                self.dt_process(trie, skip - 1 + k.arity(), todo, c, out)?;
            }
            return Ok(());
        }
        if todo.is_empty() {
            self.dt_push_leaf(trie.vals(n), out);
            return Ok(());
        }
        if trie.node_vis(self, n) & VIS_CHILDREN == 0 {
            return Ok(());
        }
        let e = todo.pop().unwrap();
        let (k, args) = self.dt_key_args(e, false)?;
        if let Some(s) = trie.star(n) && trie.node_vis(self, s) & VIS_SUBTREE != 0 {
            self.dt_process(trie, 0, todo, s, out)?;
        }
        if k == Key::Star {
            // The star edge was visited above; now every other visible edge, skipping its arguments.
            for (k2, c) in self.dt_sorted_children(trie, n) {
                self.dt_process(trie, k2.arity(), todo, c, out)?;
            }
        } else if let Some(c) = trie.child(n, k) && trie.node_vis(self, c) & VIS_SUBTREE != 0 {
            let len = todo.len();
            todo.extend(args);
            self.dt_process(trie, 0, todo, c, out)?;
            todo.truncate(len);
        }
        todo.push(e);
        Ok(())
    }

    /// Lean's `getMatch`: the values of patterns that `e` is an instance of, at reducible
    /// transparency.
    pub fn dt_get_match<Tr: TrieRead + ?Sized>(&mut self, trie: &Tr, e: Expr) -> R<Vec<u32>> {
        Ok(self.dt_get_match_core(trie, e)?.1)
    }

    /// Lean's `getMatchLiberal` visits the star root and then every leaf beneath the matching root.
    pub fn dt_get_match_liberal<Tr: MatchTree + ?Sized>(&mut self, trie: &Tr, e: Expr) -> R<Vec<(Tr::Value, u32)>> {
        let root = trie.root();
        if !trie.has_children(self, root) {
            return Ok(Vec::new());
        }
        self.with_transparency(T::Reducible, |m| {
            let reduced = m.dt_reduce(e, true)?;
            let (_, args) = m.st.app_args(reduced);
            let num_args = args.len() as u32;
            let (key, _) = m.dt_key_args_mode(reduced, true, true)?;
            let mut out = Vec::new();
            if let Some(star) = trie.edge(m, root, Key::Star) {
                trie.push_values(star, &mut out);
            }
            if key != Key::Star {
                let mut todo = trie.edge(m, root, key).into_iter().collect::<Vec<_>>();
                let mut keys = Vec::new();
                while let Some(node) = todo.pop() {
                    crate::units::unit(crate::units::Path::Traverse);
                    trie.push_values(node, &mut out);
                    trie.push_child_keys(m, node, &mut keys);
                    keys.sort_unstable_by(|&a, &b| m.dt_key_cmp(a, b));
                    keys.dedup();
                    todo.extend(keys.drain(..).rev().filter_map(|key| trie.edge(m, node, key)));
                }
            }
            Ok(out.into_iter().map(|value| (value, num_args)).collect())
        })
    }
    /// The matches of `e` and the key of `e` (Lean's `getMatchCore`).
    fn dt_get_match_core<Tr: MatchTree + ?Sized>(&mut self, trie: &Tr, e: Expr) -> R<(Key, Vec<Tr::Value>)> {
        let root = trie.root();
        if !trie.has_children(self, root) {
            return Ok((Key::Other, Vec::new()));
        }
        self.with_transparency(T::Reducible, |m| {
            let mut out = Vec::new();
            if let Some(s) = trie.edge(m, root, Key::Star) {
                trie.push_values(s, &mut out);
            }
            let (k, mut args) = m.dt_key_args_mode(e, true, true)?;
            if k != Key::Star && let Some(c) = trie.edge(m, root, k) {
                m.dt_match_loop(trie, &mut args, c, 0, &mut out)?;
            }
            Ok((k, out))
        })
    }

    fn dt_match_suffix<Tr: MatchTree + ?Sized>(&mut self, trie: &Tr, todo: &mut Vec<Expr>, n: Tr::Node, out: &mut Vec<Tr::Value>) -> R<()> {
        let ChildShape::One(key, next) = trie.unique_child(self, n) else {
            if todo.is_empty() {
                trie.push_values(n, out);
            }
            return Ok(());
        };
        let Some(e) = todo.pop() else {
            return Ok(());
        };
        if key == Key::Star {
            self.dt_match_suffix(trie, todo, next, out)?;
        } else {
            let (k, args) = self.dt_key_args_mode(e, false, true)?;
            if k == key {
                let len = todo.len();
                todo.extend(args);
                self.dt_match_suffix(trie, todo, next, out)?;
                todo.truncate(len);
            }
        }
        todo.push(e);
        Ok(())
    }

    fn dt_match_loop<Tr: MatchTree + ?Sized>(
        &mut self,
        trie: &Tr,
        todo: &mut Vec<Expr>,
        n: Tr::Node,
        skip_suffix: usize,
        out: &mut Vec<Tr::Value>,
    ) -> R<()> {
        if todo.is_empty() {
            trie.push_values(n, out);
            return Ok(());
        }
        if !trie.has_children(self, n) {
            return Ok(());
        }
        let mut next_skip = skip_suffix.saturating_sub(1);
        if skip_suffix == 0
            && let ChildShape::One(Key::Star, next) = trie.unique_child(self, n)
            && trie.visible_vals_capped(self, n) == 0
        {
            match trie.check_single_suffix(self, next) {
                Ok(()) => {
                    // Matching Lean 4.37's `DiscrTree.matchesSuffix`: only a single-value `.suffix`
                    // subtree skips `dt_key_args_mode` at `Key::Star` positions (avoiding reducing e.g.
                    // an `Eq.rec` proof cast while still reducing under multi-entry `.chain` nodes like
                    // default `simprocs.pre[ite/5]` = `[reduceIte, dreduceIte]`).
                    let e = todo.pop().unwrap();
                    self.dt_match_suffix(trie, todo, next, out)?;
                    todo.push(e);
                    return Ok(());
                }
                Err(non_suffix_chain) => {
                    // Every remaining single-child, valueless node on this chain fails for the same
                    // reason; skip redundant suffix scans down to the disqualifying node.
                    next_skip = non_suffix_chain;
                }
            }
        }
        let e = todo.pop().unwrap();
        let (k, args) = self.dt_key_args_mode(e, false, true)?;
        if let Some(s) = trie.edge(self, n, Key::Star) {
            self.dt_match_loop(trie, todo, s, next_skip, out)?;
        }
        if k != Key::Star && let Some(c) = trie.edge(self, n, k) {
            let len = todo.len();
            todo.extend(args);
            self.dt_match_loop(trie, todo, c, next_skip, out)?;
            todo.truncate(len);
        }
        todo.push(e);
        Ok(())
    }

    /// Lean's `getMatchWithExtra`: matches of `e` and of its application prefixes, with the number of
    /// arguments left out.
    pub(crate) fn dt_get_match_with_extra<Tr: MatchTree + ?Sized>(&mut self, trie: &Tr, e: Expr) -> R<Vec<(Tr::Value, u32)>> {
        if !trie.has_children(self, trie.root()) {
            return Ok(Vec::new());
        }
        let (k, found) = self.dt_get_match_core(trie, e)?;
        let mut out: Vec<_> = found.into_iter().map(|v| (v, 0)).collect();
        if !matches!(self.st.get(e), E::App(..)) || !trie.may_match_prefix(self, k) {
            return Ok(out);
        }
        let (mut p, mut extra) = (e, 0);
        while let E::App(f, _) = self.st.get(p) {
            (p, extra) = (f, extra + 1);
            out.extend(self.dt_get_match_core(trie, p)?.1.into_iter().map(|v| (v, extra)));
        }
        Ok(out)
    }
    /// Lean's `DiscrTree.mkPath`. Local simp proofs use `noIndexAtArgs`: applications have one
    /// wildcard per argument, and projections and arrows still index their receiver or domain.
    pub fn dt_path(&mut self, e: Expr, no_index_at_args: bool) -> R<Vec<Key>> {
        self.with_transparency(T::Reducible, |m| {
            let mut keys = Vec::new();
            let mut todo = vec![(e, false)];
            let mut root = true;
            while let Some((e, ignore)) = todo.pop() {
                if ignore {
                    keys.push(Key::Star);
                    continue;
                }
                let was_root = root;
                // `pushArgs`: a `no_index` term is a wildcard.
                if has_noindex_annotation(&m.st, e) {
                    root = false;
                    keys.push(Key::Star);
                    continue;
                }
                // `shouldAddAsStar`: a nested offset term is a wildcard, so that `Nat.succ x` and
                // `x + 1` match each other and numerals.
                if !was_root {
                    let r = m.dt_reduce(e, false)?;
                    if m.numeral_key(r).is_none() && m.dt_is_offset(r)? {
                        keys.push(Key::Star);
                        continue;
                    }
                }
                let (k, args) = m.dt_key_args(e, root)?;
                root = false;
                keys.push(k);
                let mut args = args.into_iter();
                let nargs = match k {
                    Key::Const(_, n) | Key::FVar(_, n) => n,
                    Key::Proj(s, _, n) => {
                        // The receiver is visited after the application arguments. Only class receivers are masked.
                        todo.push((args.next().expect("projection receiver"), m.info.is_class(s)));
                        n
                    }
                    _ => {
                        todo.extend(args.map(|a| (a, false)));
                        continue;
                    }
                };
                if nargs == 0 {
                    continue;
                }
                let r = m.dt_reduce(e, was_root)?;
                // Lean's `pushArgs` infers the function type even when it will mask the arguments.
                let infos = m.fun_info(m.st.app_fn(r), nargs as usize)?;
                if no_index_at_args {
                    // `pushArgs` puts these stars ahead of the projection receiver on the work list.
                    keys.extend(std::iter::repeat_n(Key::Star, nargs as usize));
                    continue;
                }
                for (i, a) in (0..nargs as usize).rev().zip(args) {
                    let ign = m.dt_ignore_arg(a, infos.get(i).map(|p| p.bi))?;
                    todo.push((a, ign));
                }
            }
            Ok(keys)
        })
    }

    /// Lean's `DiscrTree.isOffset`: `Nat.succ _`, or `_ + k` for a numeral `k` by `Nat.add`, or by
    /// `Add.add`/`HAdd.hAdd` at `Nat`.
    fn dt_is_offset(&mut self, e: Expr) -> R<bool> {
        let (f, args) = self.st.app_args(e);
        let Some(c) = self.st.const_name(f) else { return Ok(false) };
        let is_nat = |m: &mut Self, t: Expr| -> R<bool> {
            let t = m.whnf(t)?;
            Ok(m.st.is_const_of(t, m.k.nat))
        };
        Ok(if c == self.k.nat_succ {
            args.len() == 1
        } else if c == self.k.nat_add && args.len() == 2 {
            self.numeral_key(args[1]).is_some()
        } else if c == self.k.add_add && args.len() == 4 {
            is_nat(self, args[0])? && self.numeral_key(args[3]).is_some()
        } else if c == self.k.hadd && args.len() == 6 {
            is_nat(self, args[1])? && self.numeral_key(args[5]).is_some()
        } else {
            false
        })
    }

    /// Lean's `DiscrTree.ignoreArg`: instance arguments, implicit arguments that are not types,
    /// and proofs.
    fn dt_ignore_arg(&mut self, a: Expr, bi: Option<crate::expr::BI>) -> R<bool> {
        use crate::expr::BI;
        match bi {
            Some(BI::Inst) => Ok(true),
            Some(BI::Implicit | BI::StrictImplicit) => Ok(!self.is_type(a)?),
            _ => self.dt_ignore(a),
        }
    }

    fn dt_ignore(&mut self, e: Expr) -> R<bool> {
        let e2 = self.instantiate_mvars(e);
        if matches!(self.st.get(e2), E::MVar(_)) {
            return Ok(false);
        }
        self.is_proof(e2)
    }
}

#[cfg(test)]
mod tests {
    #[test]
    fn frozen_trie_isolates_inherited_pages_and_index_on_lane_edits() {
        use super::*;
        let mut t = Trie::new();
        // Create > INDEX_MIN children at root so root gets an `index` map, plus deeper paths.
        for i in 0..12u32 {
            t.insert(&[Key::Const(Name(i + 1), 0), Key::Lit(i as u64)], i);
        }
        let groups_ptr = t.nodes.groups.as_ptr();
        let page0_ptr = t.nodes.groups[0][0].as_ptr();
        let frozen_len = t.node_count();
        t.freeze_for_lane();

        // Snapshot before lane mutations, then edit existing indexed node (root), existing leaf, and add new nodes.
        let snap = t.clone();
        t.insert(&[Key::Const(Name(1), 0), Key::Lit(0)], 999);
        t.insert(&[Key::Const(Name(100), 1), Key::Star], 1000);
        t.insert(&[Key::Const(Name(101), 2)], 1001);

        // Inherited backing pages must stay untouched at the same addresses with original values.
        assert_eq!(t.nodes.groups.as_ptr(), groups_ptr);
        assert_eq!(t.nodes.groups[0][0].as_ptr(), page0_ptr);
        assert_eq!(t.nodes.groups[0][0][0].children.len(), 12);
        assert_eq!(snap.node_count(), frozen_len);
        assert_eq!(snap.child(0, Key::Const(Name(100), 1)), None);

        // Mutated lane trie sees both inherited and new entries, and flattens cleanly.
        assert_eq!(t.child(0, Key::Const(Name(1), 0)).is_some(), true);
        let c1 = t.child(0, Key::Const(Name(1), 0)).unwrap();
        let leaf = t.child(c1, Key::Lit(0)).unwrap();
        assert_eq!(t.vals(leaf), &[0, 999]);
        let c100 = t.child(0, Key::Const(Name(100), 1)).unwrap();
        let star = t.star(c100).unwrap();
        assert_eq!(t.vals(star), &[1000]);
        let c101 = t.child(0, Key::Const(Name(101), 2)).unwrap();
        assert_eq!(t.vals(c101), &[1001]);

        // Snapshot after an inherited node is already overridden, then edit that same node again
        // (exercising `Rc::make_mut` on the shared `Rc<Node>` in `overrides`) and verify snapshot isolation.
        let snap_after_edit = t.clone();
        t.insert(&[Key::Const(Name(1), 0), Key::Lit(0)], 9999);
        t.insert(&[Key::Const(Name(102), 3)], 1002);
        assert_eq!(snap_after_edit.vals(leaf), &[0, 999]);
        assert_eq!(snap_after_edit.child(0, Key::Const(Name(102), 3)), None);
        assert_eq!(t.vals(leaf), &[0, 999, 9999]);
        let c102 = t.child(0, Key::Const(Name(102), 3)).unwrap();
        assert_eq!(t.vals(c102), &[1002]);
        // Inherited pages remain unmodified after repeated post-snapshot overrides.
        assert_eq!(t.nodes.groups[0][0][0].children.len(), 12);

        // Serialized bytes of a frozen/edited trie match an unfrozen trie built with the same operations.
        let mut plain = Trie::new();
        for i in 0..12u32 {
            plain.insert(&[Key::Const(Name(i + 1), 0), Key::Lit(i as u64)], i);
        }
        plain.insert(&[Key::Const(Name(1), 0), Key::Lit(0)], 999);
        plain.insert(&[Key::Const(Name(100), 1), Key::Star], 1000);
        plain.insert(&[Key::Const(Name(101), 2)], 1001);
        plain.insert(&[Key::Const(Name(1), 0), Key::Lit(0)], 9999);
        plain.insert(&[Key::Const(Name(102), 3)], 1002);
        assert_eq!(bincode::serialize(&t).unwrap(), bincode::serialize(&plain).unwrap());

        let mut flat_arr = FlatArrays::default();
        let range = t.flatten(&mut flat_arr);
        assert_eq!((range.1 - range.0) as usize, t.node_count());
    }

    use super::*;

    #[test]
    fn added_simp_visibility_tracks_access_kinds_scopes_and_forks() {
        use crate::info::{Info, SimpSet, SimpThm};
        use crate::modules::Modules;
        let mut m = Meta::new(crate::env::Store::empty(), crate::env::Env::new(Vec::new()), Info::default());
        let attr = m.n("attr");
        let ns = m.n("Hidden");
        let private = m.n("_private.Mod.0.lemma");
        let public = m.n("lemma");
        let graph = [vec![], vec![(0, true, false, false)]];
        let modules = Modules::from_import_graph(&graph, &[true, true]);
        let visible = modules.visible(1);
        assert!(visible.contains(0) && !visible.private(0));
        m.visible = Some(visible.clone());
        m.modules = Some(modules);
        let mut set = SimpSet::default();
        let add = |set: &mut SimpSet, origin, scope| set.add_thm(None, SimpThm {
            origin, inv: false, proof: origin, prio: 1000, post: true, perm: false, rfl: false,
            scope, keys: vec![Key::Star], module: 0,
        });
        let sees = |m: &mut Meta, lemmas: &SimpSet, active: &[Name]| {
            let tree = SimpMatchTree {
                mapped: None, added: Some((attr, lemmas)), local: None, post: true, active,
            };
            tree.added_vis(m, 0) & VIS_CHILDREN != 0
        };
        add(&mut set, private, None);
        assert!(!sees(&mut m, &set, &[]));
        m.reset();
        assert!(!sees(&mut m, &set, &[]));
        let base = set.clone();
        add(&mut set, public, Some(ns));
        assert!(sees(&mut m, &set, &[ns]));
        assert!(!sees(&mut m, &set, &[]));
        assert!(sees(&mut m, &set, &[ns]));
        assert!(!sees(&mut m, &base, &[ns]));
        m.modules = Some(Modules::from_import_graph(&graph, &[false, true]));
        assert!(sees(&mut m, &base, &[ns]));
        m.visible.as_mut().unwrap().remove(0);
        assert!(!sees(&mut m, &base, &[ns]));
        m.visible = Some(visible);
        assert!(sees(&mut m, &base, &[ns]));
        m.visible = None;
        assert!(sees(&mut m, &base, &[]));
    }

    #[test]
    fn instance_visibility_tracks_views_and_restaged_trees() {
        use crate::info::{Info, InstEntry};
        let mut m = Meta::new(crate::env::Store::empty(), crate::env::Env::new(Vec::new()), Info::default());
        let class = m.n("C");
        let path = std::env::temp_dir().join(format!("leap-inst-visibility-{}.bin", std::process::id()));
        let mut trees = Vec::new();
        for (i, label) in ["a", "b"].into_iter().enumerate() {
            let name = m.n(label);
            m.info.instances.push(InstEntry {
                name, class, prio: 1000.into(), synth_order: Arc::new(Vec::new()), scope: None, module: i as u32,
            });
            let mut trie = InstTrie::new();
            trie.insert(&[Key::Star], i as u32);
            let added = trie.added.clone();
            trie.restage(&path).unwrap();
            std::fs::remove_file(&path).unwrap();
            trees.push((added, trie.base.unwrap()));
        }
        let check = |m: &mut Meta, i: usize, expected: bool| {
            let (added, mapped) = &trees[i];
            assert_eq!(m.added_inst_vis(added, 0) & VIS_CHILDREN != 0, expected);
            assert_eq!(m.flat_inst_vis(mapped.flat(), 0) & VIS_CHILDREN != 0, expected);
        };
        m.info.set_instance_view(&m.st.names, |module, _| module == 0);
        check(&mut m, 0, true);
        m.reset();
        assert_ne!(m.trie_visibility.inst_base.states[0], 0);
        assert_ne!(m.trie_visibility.inst_added.states[0], 0);
        check(&mut m, 0, true);
        check(&mut m, 1, false);
        m.info.set_instance_view(&m.st.names, |module, _| module == 1);
        check(&mut m, 1, true);
        check(&mut m, 0, false);

        let mut joint = InstTrie { base: Some(trees[0].1.clone()), ..InstTrie::new() };
        joint.insert(&[Key::Star], 1);
        let visible = |m: &mut Meta, trie: &InstTrie| {
            let base = trie.base.as_ref().unwrap().flat();
            m.inst_node_vis(trie, base, (Some(0), Some(0))) & VIS_CHILDREN != 0
        };
        // One side at a time provides the only visible path.
        assert!(visible(&mut m, &joint));
        m.info.set_instance_view(&m.st.names, |module, _| module == 0);
        assert!(visible(&mut m, &joint));
        // Replacing an imported leaf masks its visible value in this branch.
        let mut masked = joint.clone();
        masked.replace_leaf(&[Key::Star], vec![1]);
        assert!(!visible(&mut m, &masked));
        assert!(visible(&mut m, &joint));
        masked.insert(&[Key::Const(class, 0)], 0);
        assert!(visible(&mut m, &masked));
    }

    #[test]
    fn mapped_simp_visibility_follows_the_image() {
        use crate::info::{Info, SimpSet, SimpThm};
        let mut m = Meta::new(crate::env::Store::empty(), crate::env::Env::new(Vec::new()), Info::default());
        let attr = m.n("attr");
        let other = m.n("other");
        let ns = m.n("Scoped");
        let origin = m.n("lemma");
        let path = std::env::temp_dir().join(format!("leap-simp-visibility-{}.bin", std::process::id()));
        let image = |scope| {
            let mut info = Info::default();
            for (name, scope) in [(attr, scope), (other, None)] {
                let mut lemmas = SimpSet::default();
                lemmas.add_thm(None, SimpThm {
                    origin, inv: false, proof: origin, prio: 1000, post: true, perm: false, rfl: false,
                    scope, keys: vec![Key::Star], module: 0,
                });
                info.simp_data.insert(name, lemmas.into());
            }
            assert_eq!(info.restage_simp(&path).unwrap(), 2);
            std::fs::remove_file(&path).unwrap();
            info.simp_sets
        };
        let open = image(None);
        let scoped = image(Some(ns));
        let mut sees = |sets: &crate::shared::Shared<crate::info::SimpSets>, name, active: &[Name], post| {
            let tree = SimpMatchTree {
                mapped: sets.get(&name), added: None, local: None, post, active,
            };
            tree.mapped_vis(&mut m, 0) & VIS_CHILDREN != 0
        };
        assert!(sees(&open, attr, &[], true));
        assert!(!sees(&open, attr, &[], false));
        assert!(!sees(&scoped, attr, &[], true));
        // The two attributes have identical keys and tree lengths but different scopes.
        assert!(sees(&scoped, other, &[], true));
        assert!(!sees(&scoped, attr, &[], true));
        assert!(sees(&scoped, attr, &[ns], true));
        assert!(!sees(&scoped, attr, &[], true));
        assert!(sees(&open, attr, &[], true));
    }

    #[test]
    fn child_storage_forks_preserve_order_and_sequence_encoding() {
        let mut edges = Children::default();
        for i in 0..2 * INDEX_MIN {
            let saved = edges.clone();
            let before: Vec<_> = saved.iter().copied().collect();
            edges.push((Key::Const(Name(i as u32), 0), i as u32));
            assert_eq!(saved.iter().copied().collect::<Vec<_>>(), before);
            let expected: Vec<_> = (0..=i).map(|j| (Key::Const(Name(j as u32), 0), j as u32)).collect();
            assert_eq!(edges.iter().copied().collect::<Vec<_>>(), expected);
            let bytes = bincode::serialize(&edges).unwrap();
            assert_eq!(bytes, bincode::serialize(&expected).unwrap());
            let restored: Children = bincode::deserialize(&bytes).unwrap();
            assert_eq!(restored.iter().copied().collect::<Vec<_>>(), expected);
        }
    }

    #[test]
    fn literal_string_keys_survive_name_and_trie_snapshots() {
        let mut names = Names::new();
        let start = names.len();
        let mut big = FxHashMap::default();
        let mut trie = Trie::new();
        let cases = [("rawStx", r#"lit:"rawStx""#), ("raw.Stx", r#"lit:"raw.Stx""#),
            ("42", r#"lit:"42""#), ("", r#"lit:"""#), ("\0\n\t\r\\\"λ", r#"lit:"\x00\n\t\x0d\\\"λ""#)];
        for (i, (text, spelling)) in cases.iter().enumerate() {
            let key = parse_key(&mut names, &mut big, spelling);
            assert_eq!(key, Key::string(&mut names, text));
            trie.insert(&[key], i as u32);
        }
        trie.insert(&[Key::Lit(42)], 100);
        for i in 0..INDEX_MIN { trie.insert(&[Key::Lit(i as u64)], 101); }
        let delta = crate::name::NameDelta::capture(&names, start);
        let mut restored = Names::new();
        delta.restore(&mut restored);
        let trie: Trie = bincode::deserialize(&bincode::serialize(&trie).unwrap()).unwrap();
        let mut data = FlatArrays::default();
        trie.flatten(&mut data);
        let flat = FlatTrie { image: next_trie_version(), nodes: &data.nodes, vals: &data.vals, kids: &data.kids, table: &data.table };
        let count = restored.len();
        for (i, (text, _)) in cases.iter().enumerate() {
            let key = Key::string(&mut restored, text);
            assert_eq!(flat.vals(flat.child(0, key).unwrap()), &[i as u32]);
        }
        assert_eq!(count, restored.len());
        assert_eq!(flat.vals(flat.child(0, Key::Lit(42)).unwrap()), &[100]);
        assert!(flat.child(0, Key::string(&mut restored, "missing")).is_none());
    }

    #[test]
    fn trie_snapshots_share_unedited_pages_and_encode_nodes_in_order() {
        let mut original = Trie::new();
        let count = (2 * GROUP_NODES + PAGE_LEN - 1) as u32;
        let key = |n: u32| Key::Lit(u64::from(n));
        for n in 0..count {
            original.insert(&[key(n)], n);
        }
        let bytes = bincode::serialize(&original).unwrap();
        assert_eq!(bytes, bincode::serialize(&original.nodes.iter().collect::<Vec<_>>()).unwrap());
        let mut edited: Trie = bincode::deserialize(&bytes).unwrap();
        assert_eq!(edited.node_count(), original.node_count());
        let saved = edited.clone();
        let middle = GROUP_NODES as u32;
        for n in [0, PAGE_LEN as u32 - 1, middle - 1, count - 1, count] {
            edited.insert(&[key(n)], count + n);
        }
        assert!(Shared::ptr_eq(&saved.nodes.groups[0][2], &edited.nodes.groups[0][2]));
        for n in 0..count {
            let index = saved.child(0, key(n)).unwrap();
            assert_eq!(index, n + 1);
            assert_eq!(saved.vals(index), &[n]);
            assert_eq!(edited.child(0, key(n)), Some(index));
            let changed = [0, PAGE_LEN as u32 - 1, middle - 1, count - 1].contains(&n);
            if changed {
                assert_eq!(edited.vals(index), &[n, count + n]);
            } else {
                assert_eq!(edited.vals(index), &[n]);
            }
        }
        assert!(saved.child(0, key(count)).is_none());
        assert_eq!(edited.vals(edited.child(0, key(count)).unwrap()), &[2 * count]);
        edited.pop(&[key(count)], 2 * count);
        assert!(edited.child(0, key(count)).is_none());
        assert_eq!(bincode::serialize(&saved).unwrap(), bytes);
    }

    #[test]
    fn instance_trie_forks_preserve_children_and_leaf_values() {
        let keys = |i| [Key::Const(Name(i), 0), Key::Star];
        let leaf = |trie: &Trie, i| trie.star(trie.child(0, keys(i)[0]).unwrap()).unwrap();
        let mut base = Trie::new();
        for i in 0..128 { base.insert(&keys(i), i); }
        let mut branch = base.clone();
        branch.insert(&keys(0), 1000);
        branch.insert(&keys(200), 200);
        assert_eq!(base.vals(leaf(&base, 0)), &[0]);
        assert_eq!(branch.vals(leaf(&branch, 0)), &[0, 1000]);
        assert!(base.child(0, keys(200)[0]).is_none());
        assert_eq!(branch.vals(leaf(&branch, 200)), &[200]);
        let restored: Trie = bincode::deserialize(&bincode::serialize(&branch).unwrap()).unwrap();
        assert_eq!(restored.children(0).collect::<Vec<_>>(), branch.children(0).collect::<Vec<_>>());
        assert_eq!(restored.vals(leaf(&restored, 0)), &[0, 1000]);
        branch.pop(&keys(0), 1000);
        assert_eq!(branch.vals(leaf(&branch, 0)), &[0]);
        assert_eq!(restored.vals(leaf(&restored, 0)), &[0, 1000]);
    }

    #[test]
    fn flatten_merged_combines_flat_and_added_tries() {
        let mut base = Trie::new();
        for i in 0..40 {
            base.insert(&[Key::Const(Name(i), 1), Key::Star], i);
        }
        base.insert(&[Key::Star, Key::Lit(7)], 99);
        let mut a1 = FlatArrays::default();
        let (s1, l1) = base.flatten(&mut a1);
        let flat1 = FlatTrie { image: next_trie_version(), nodes: &a1.nodes[s1 as usize..(s1 + l1) as usize], vals: &a1.vals, kids: &a1.kids, table: &a1.table };

        let mut added = Trie::new();
        // Overlap existing key (0), add new keys (40..60), overlap star path.
        added.insert(&[Key::Const(Name(0), 1), Key::Star], 0);
        for i in 40..60 {
            added.insert(&[Key::Const(Name(i), 1), Key::Star], i - 39);
        }
        added.insert(&[Key::Star, Key::Lit(7)], 25);

        let mut a2 = FlatArrays::default();
        let (s2, l2) = flatten_merged(Some(flat1), Some(&added), 100, &mut a2);
        let merged = FlatTrie { image: next_trie_version(), nodes: &a2.nodes[s2 as usize..(s2 + l2) as usize], vals: &a2.vals, kids: &a2.kids, table: &a2.table };

        // Overlap leaf has flat value then offset added value.
        let leaf0 = merged.star(merged.child(0, Key::Const(Name(0), 1)).unwrap()).unwrap();
        assert_eq!(merged.vals(leaf0), &[0, 100]);
        // Existing-only leaf preserved.
        let leaf39 = merged.star(merged.child(0, Key::Const(Name(39), 1)).unwrap()).unwrap();
        assert_eq!(merged.vals(leaf39), &[39]);
        // New-only leaf offset by added_from.
        let leaf59 = merged.star(merged.child(0, Key::Const(Name(59), 1)).unwrap()).unwrap();
        assert_eq!(merged.vals(leaf59), &[120]);
        // Star path merged.
        let star_lit = merged.child(merged.star(0).unwrap(), Key::Lit(7)).unwrap();
        assert_eq!(merged.vals(star_lit), &[99, 125]);
    }

    #[test]
    fn inst_trie_restage_and_overrides_preserve_semantics() {
        let dir = std::env::temp_dir().join(format!("leap-inst-trie-test-{}", std::process::id()));
        let _ = std::fs::create_dir_all(&dir);
        let p1 = dir.join("inst-1.bin");
        let p2 = dir.join("inst-2.bin");

        let mut trie = InstTrie::new();
        for i in 0..20 {
            trie.insert(&[Key::Const(Name(i), 0)], i);
        }
        trie.insert(&[Key::Const(Name(100), 1), Key::Star], 100);
        trie.insert(&[Key::Const(Name(100), 1), Key::Star, Key::Lit(1)], 101);

        let flushed1 = trie.restage(&p1).unwrap();
        assert!(flushed1 > 20);
        assert_eq!(trie.added_node_count(), 1);
        assert_eq!(trie.child_vals(Key::Const(Name(5), 0)), vec![5]);

        // Additive insert after restage merges with base.
        trie.insert(&[Key::Const(Name(5), 0)], 500);
        assert_eq!(trie.child_vals(Key::Const(Name(5), 0)), vec![5, 500]);

        // Second restage merges base + added cleanly.
        let flushed2 = trie.restage(&p2).unwrap();
        assert!(flushed2 > 1);
        assert_eq!(trie.child_vals(Key::Const(Name(5), 0)), vec![5, 500]);

        // Fork a lane copy and edit/replace leaves without affecting the parent.
        let mut lane = trie.clone();
        lane.edit_leaf(&[Key::Const(Name(5), 0)], |vals| {
            assert_eq!(vals.as_slice(), &[5, 500]);
            vals.retain(|&v| v != 5);
            vals.push(555);
        });
        assert_eq!(lane.child_vals(Key::Const(Name(5), 0)), vec![500, 555]);
        assert_eq!(trie.child_vals(Key::Const(Name(5), 0)), vec![5, 500]);

        // Replacing a base leaf with empty masks base values; pruning a descendant must not unmask it.
        lane.replace_leaf(&[Key::Const(Name(100), 1), Key::Star], vec![]);
        lane.insert(&[Key::Const(Name(100), 1), Key::Star, Key::Lit(2)], 102);
        lane.replace_leaf(&[Key::Const(Name(100), 1), Key::Star, Key::Lit(2)], vec![]);
        let parent_n = lane.added.star(lane.added.child(0, Key::Const(Name(100), 1)).unwrap()).unwrap();
        assert!(lane.overridden.contains(&parent_n), "overridden ancestor must not be pruned");
        assert!(lane.added.vals(parent_n).is_empty());

        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn inst_trie_save_and_map_round_trip() {
        let dir = std::env::temp_dir().join(format!("leap-inst-save-test-{}", std::process::id()));
        let _ = std::fs::create_dir_all(&dir);
        let p_empty = dir.join("inst-empty.bin");
        let p_full = dir.join("inst-full.bin");

        let empty = InstTrie::new();
        empty.save(&p_empty, 11, 22).unwrap();
        let mapped_empty = InstTrie::map(&p_empty, 11, 22);
        assert_eq!(mapped_empty.added_node_count(), 1);
        assert!(mapped_empty.child_vals(Key::Const(Name(1), 0)).is_empty());

        let mut trie = InstTrie::new();
        trie.insert(&[Key::Const(Name(7), 0)], 10);
        trie.insert(&[Key::Const(Name(7), 0)], 20);
        trie.insert(&[Key::Star, Key::Lit(3)], 30);
        trie.save(&p_full, 99, 1234).unwrap();

        let mut loaded = InstTrie::map(&p_full, 99, 1234);
        assert_eq!(loaded.added_node_count(), 1);
        assert_eq!(loaded.child_vals(Key::Const(Name(7), 0)), vec![10, 20]);
        loaded.insert(&[Key::Const(Name(7), 0)], 30);
        assert_eq!(loaded.child_vals(Key::Const(Name(7), 0)), vec![10, 20, 30]);

        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn flatten_merged_stream_matches_in_memory_byte_for_byte() {
        let dir = std::env::temp_dir().join(format!("leap-stream-discr-test-{}", std::process::id()));
        let _ = std::fs::create_dir_all(&dir);

        let mut base = Trie::new();
        for i in 0..40 {
            base.insert(&[Key::Const(Name(i), 1), Key::Star], i);
        }
        base.insert(&[Key::Star, Key::Lit(7)], 99);
        base.insert(&[Key::Const(Name(5), 1), Key::Const(Name(200), 0)], 500);
        let mut a1 = FlatArrays::default();
        let (s1, l1) = base.flatten(&mut a1);
        let flat1 = FlatTrie { image: next_trie_version(), nodes: &a1.nodes[s1 as usize..(s1 + l1) as usize], vals: &a1.vals, kids: &a1.kids, table: &a1.table };

        let mut added = Trie::new();
        added.insert(&[Key::Const(Name(0), 1), Key::Star], 0);
        added.insert(&[Key::Const(Name(5), 1), Key::Const(Name(201), 0)], 1);
        for i in 40..65 {
            added.insert(&[Key::Const(Name(i), 1), Key::Star], i - 35);
        }
        added.insert(&[Key::Star, Key::Lit(7)], 30);

        let mut expected = FlatArrays::default();
        let e0 = flatten_merged(None, None, 0, &mut expected);
        let e1 = flatten_merged(None, Some(&added), 0, &mut expected);
        let e2 = flatten_merged(Some(flat1), None, 0, &mut expected);
        let e3 = flatten_merged(Some(flat1), Some(&added), 100, &mut expected);

        let out_path = dir.join("stream-out.bin");
        let ranges = {
            let file = std::fs::OpenOptions::new().read(true).write(true).create(true).truncate(true).open(&out_path).unwrap();
            let mut w = std::io::BufWriter::with_capacity(1 << 16, file);
            let mut stream = FlatStream::new(&dir, 0).unwrap();
            let mut scratch = FlattenScratch::default();
            let r0 = flatten_merged_stream(None, None, 0, &mut w, &mut stream, &mut scratch).unwrap();
            let r1 = flatten_merged_stream(None, Some(&added), 0, &mut w, &mut stream, &mut scratch).unwrap();
            let r2 = flatten_merged_stream(Some(flat1), None, 0, &mut w, &mut stream, &mut scratch).unwrap();
            let r3 = flatten_merged_stream(Some(flat1), Some(&added), 100, &mut w, &mut stream, &mut scratch).unwrap();
            assert_eq!((r0, r1, r2, r3), (e0, e1, e2, e3));
            let ranges = stream.finish_into(&mut w).unwrap();
            std::io::Write::flush(&mut w).unwrap();
            ranges
        };
        let bytes = std::fs::read(&out_path).unwrap();
        let slice = |(off, len): (u32, u32)| &bytes[off as usize..(off + len) as usize];
        assert_eq!(slice(ranges[0]), bytemuck::cast_slice::<FlatNode, u8>(&expected.nodes));
        assert_eq!(slice(ranges[1]), bytemuck::cast_slice::<u32, u8>(&expected.vals));
        assert_eq!(slice(ranges[2]), bytemuck::cast_slice::<Kid, u8>(&expected.kids));
        assert_eq!(slice(ranges[3]), bytemuck::cast_slice::<u32, u8>(&expected.table));

        // Also check MappedFlatTrie::save file matches the exact in-memory header + arrays layout.
        let p_save = dir.join("inst-merged.bin");
        MappedFlatTrie::save(Some(flat1), &added, &p_save, 42, 99).unwrap();
        let mut ref_arrays = FlatArrays::default();
        flatten_merged(Some(flat1), Some(&added), 0, &mut ref_arrays);
        let parts: [&[u8]; 4] = [
            bytemuck::cast_slice(&ref_arrays.nodes),
            bytemuck::cast_slice(&ref_arrays.vals),
            bytemuck::cast_slice(&ref_arrays.kids),
            bytemuck::cast_slice(&ref_arrays.table),
        ];
        let mut expected_file = Vec::new();
        expected_file.extend_from_slice(INST_TRIE_MAGIC);
        expected_file.extend_from_slice(&42u64.to_le_bytes());
        expected_file.extend_from_slice(&99u64.to_le_bytes());
        let mut at = 56u32;
        for p in parts {
            expected_file.extend_from_slice(&at.to_le_bytes());
            expected_file.extend_from_slice(&(p.len() as u32).to_le_bytes());
            at += p.len() as u32;
        }
        for p in parts {
            expected_file.extend_from_slice(p);
        }
        assert_eq!(std::fs::read(&p_save).unwrap(), expected_file);

        let _ = std::fs::remove_dir_all(&dir);
    }
    #[test]
    fn fvar_key_uses_canonical_fvar_root_for_aliased_locals() {
        let st = crate::env::Store::empty();
        let mut m = Meta::new(st, crate::env::Env::new(Vec::new()), crate::info::Info::default());
        let u1 = m.st.lv.succ(crate::level::LevelStore::ZERO);
        let type0 = m.st.sort(u1);
        let a_name = m.st.names.of("A");
        let a_ty = m.push_local(a_name, type0, None, crate::expr::BI::Default, false);
        let x_name = m.st.names.of("x");
        let root_e = m.push_local(x_name, a_ty, None, crate::expr::BI::Default, false);
        let root_id = m.fvar_id(root_e);
        let alias_e = m.push_local(x_name, a_ty, None, crate::expr::BI::Default, false);
        let alias_id = m.fvar_id(alias_e);
        m.st.fvar_alias.insert(alias_id, root_id);

        let f_name = m.st.names.of("f");
        let f_ty = m.st.pi(x_name, crate::expr::BI::Default, a_ty, a_ty);
        let f_e = m.push_local(f_name, f_ty, None, crate::expr::BI::Default, false);
        let root_app = m.st.app(f_e, root_e);
        let alias_app = m.st.app(f_e, alias_e);

        let mut trie = Trie::new();
        let root_keys = m.dt_path(root_app, false).unwrap();
        let alias_keys = m.dt_path(alias_app, false).unwrap();
        assert_eq!(root_keys, alias_keys);
        assert!(root_keys.contains(&Key::FVar(root_id, 0)));

        trie.insert(&root_keys, 7);
        assert_eq!(m.dt_get_match(&trie, alias_app).unwrap(), vec![7]);
        assert_eq!(m.dt_get_match(&trie, root_app).unwrap(), vec![7]);
    }

    #[test]
    fn dt_match_star_skip_matches_lean_437_single_value_suffix() {
        let mut st = crate::env::Store::empty();
        let u1 = st.lv.succ(crate::level::LevelStore::ZERO);
        let type0 = st.sort(u1);
        let nat_n = st.names.of("Nat");
        let f_n = st.names.of("f");
        let g_n = st.names.of("g");
        let h_n = st.names.of("h");
        let x_n = st.names.of("x");
        let y_n = st.names.of("y");
        let nat_ty = st.cnst(nat_n, &[]);
        let inner = st.pi(y_n, crate::expr::BI::Default, nat_ty, nat_ty);
        let f_ty = st.pi(x_n, crate::expr::BI::Default, nat_ty, inner);
        let axiom = |name, ty| crate::env::Const { name, lparams: vec![], ty, kind: crate::env::Kind::Axiom, unsafe_: false };
        let env = crate::env::Env::new(vec![
            axiom(nat_n, type0),
            axiom(f_n, f_ty),
            axiom(g_n, nat_ty),
            axiom(h_n, nat_ty),
        ]);
        let mut m = Meta::new(st, env, crate::info::Info::default());
        let nat_ty = m.st.cnst(nat_n, &[]);
        let f_c = m.st.cnst(f_n, &[]);
        let g_c = m.st.cnst(g_n, &[]);
        let h_c = m.st.cnst(h_n, &[]);
        let s_n = m.st.names.of("s");
        let s_e = m.push_local(s_n, nat_ty, Some(h_c), crate::expr::BI::Default, false);
        let s_id = m.fvar_id(s_e);
        let term = m.st.apps(f_c, &[s_e, g_c]);

        let match_tracking = |m: &mut Meta, trie: &Trie| -> (Vec<u32>, bool) {
            let mut zset = rustc_hash::FxHashSet::default();
            zset.insert(s_id);
            let (res, used) = m.with_zeta_delta(false, zset, |m| {
                m.with_zeta_delta_tracking(|m| m.dt_get_match(trie, term))
            });
            (res.unwrap(), used.contains(&s_id))
        };

        // 1. Single-value `.suffix` (`[f/2, *, *] -> [1]`): skips reducing `s`, does not unfold it.
        let mut single_star = Trie::new();
        single_star.insert(&[Key::Const(f_n, 2), Key::Star, Key::Star], 1);
        assert_eq!(match_tracking(&mut m, &single_star), (vec![1], false));

        // 1b. Popping the last value prunes the dead path so matching does not reduce `s`.
        single_star.pop(&[Key::Const(f_n, 2), Key::Star, Key::Star], 1);
        assert_eq!(match_tracking(&mut m, &single_star), (vec![], false));

        // 2. Multi-value leaf (`[f/2, *, *] -> [1, 2]`): not a `.suffix`, reduces `s` and marks it used.
        let mut multi_star = Trie::new();
        multi_star.insert(&[Key::Const(f_n, 2), Key::Star, Key::Star], 1);
        multi_star.insert(&[Key::Const(f_n, 2), Key::Star, Key::Star], 2);
        assert_eq!(match_tracking(&mut m, &multi_star), (vec![1, 2], true));

        // 3. Single-value `.suffix` with a non-star key after `*` (`[f/2, *, g/0] -> [3]`):
        //    skips reducing `s` at `*` and still matches `g` at position 2.
        let mut star_then_const = Trie::new();
        star_then_const.insert(&[Key::Const(f_n, 2), Key::Star, Key::Const(g_n, 0)], 3);
        assert_eq!(match_tracking(&mut m, &star_then_const), (vec![3], false));

        // 4. Branching below `*` (`[f/2, *, g/0] -> [3]` and `[f/2, *, h/0] -> [4]`):
        //    not a `.suffix` at the shared `*` node, so `s` is reduced and marked used.
        let mut branching = Trie::new();
        branching.insert(&[Key::Const(f_n, 2), Key::Star, Key::Const(g_n, 0)], 3);
        branching.insert(&[Key::Const(f_n, 2), Key::Star, Key::Const(h_n, 0)], 4);
        assert_eq!(match_tracking(&mut m, &branching), (vec![3], true));

        // 5. Branching node whose child IS a `.suffix`: outer `*` reduces `s`, while the inner `.suffix`
        //    below the branch (`k/1 -> *`) still skips reducing a second let-bound argument `t`.
        let k_n = m.st.names.of("k");
        let k_ty = m.st.pi(x_n, crate::expr::BI::Default, nat_ty, nat_ty);
        m.env.push(axiom(k_n, k_ty));
        let k_c = m.st.cnst(k_n, &[]);
        let t_n = m.st.names.of("t");
        let t_e = m.push_local(t_n, nat_ty, Some(g_c), crate::expr::BI::Default, false);
        let t_id = m.fvar_id(t_e);
        let kt = m.st.app(k_c, t_e);
        let nested_term = m.st.apps(f_c, &[s_e, kt]);
        let mut nested = Trie::new();
        nested.insert(&[Key::Const(f_n, 2), Key::Star, Key::Const(k_n, 1), Key::Star], 5);
        nested.insert(&[Key::Const(f_n, 2), Key::Star, Key::Const(h_n, 0)], 6);
        let mut zset = rustc_hash::FxHashSet::default();
        zset.insert(s_id);
        zset.insert(t_id);
        let (res, used) = m.with_zeta_delta(false, zset, |m| {
            m.with_zeta_delta_tracking(|m| m.dt_get_match(&nested, nested_term))
        });
        assert_eq!(res.unwrap(), vec![5]);
        assert!(used.contains(&s_id), "outer non-suffix star should reduce s");
        assert!(!used.contains(&t_id), "inner .suffix star under branch should skip reducing t");
    }
}

/// Whether the metadata `kv` is Lean's `noindex` annotation (`mkNoindexAnnotation`, what `no_index` elaborates to).
pub fn is_noindex(st: &crate::env::Store, kv: crate::expr::KV) -> bool {
    matches!(st.kv_entries(kv), [(k, crate::expr::KVal::Bool(true))]
        if st.names.prefix(*k).is_anon() && st.names.last_str(*k) == Some("noindex"))
}

/// Lean's `DiscrTree.hasNoindexAnnotation`.
pub fn has_noindex_annotation(st: &crate::env::Store, e: Expr) -> bool {
    matches!(st.get(e), E::MData(kv, _) if is_noindex(st, kv))
}

/// Whether `e` has a `noindex` annotation anywhere (`e.find? hasNoindexAnnotation`).
pub fn contains_noindex(st: &crate::env::Store, e: Expr) -> bool {
    let mut todo = vec![e];
    let mut seen = rustc_hash::FxHashSet::default();
    while let Some(x) = todo.pop() {
        if st.ex.flags(x) & crate::expr::F_MDATA == 0 || !seen.insert(x) {
            continue;
        }
        match st.get(x) {
            E::MData(kv, y) => {
                if is_noindex(st, kv) {
                    return true;
                }
                todo.push(y);
            }
            E::App(f, a) => todo.extend([f, a]),
            E::Lam(_, _, t, b) | E::Pi(_, _, t, b) => todo.extend([t, b]),
            E::Let(_, t, v, b, _) => todo.extend([t, v, b]),
            E::Proj(_, _, y) => todo.push(y),
            _ => {}
        }
    }
    false
}

/// Lean's `Name.quickCmpAux`: from the last component, strings and numbers compared by value, numbers first.
fn quick_cmp_aux(names: &Names, x: Name, y: Name) -> std::cmp::Ordering {
    use crate::name::Part;
    use std::cmp::Ordering;
    match (x.is_anon(), y.is_anon()) {
        (true, true) => return Ordering::Equal,
        (true, false) => return Ordering::Less,
        (false, true) => return Ordering::Greater,
        _ => {}
    }
    let o = match (names.part(x), names.part(y)) {
        (Part::Num(a), Part::Num(b)) => a.cmp(&b),
        (Part::Num(_), Part::Str(_)) => return Ordering::Less,
        (Part::Str(_), Part::Num(_)) => return Ordering::Greater,
        (Part::Str(a), Part::Str(b)) => names.sym_str(a).cmp(names.sym_str(b)),
    };
    o.then_with(|| quick_cmp_aux(names, names.prefix(x), names.prefix(y)))
}
